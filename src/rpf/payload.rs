//! Member payloads: CTR-striped decryption followed by zlib inflation.

use std::io::Read;

use flate2::bufread::ZlibDecoder;

use super::cipher::Cipher;
use super::toc::{align, Descriptor, Entry};
use crate::error::{bail, Error, Result};
use crate::program::read_u64;

/// Resources begin with a 16-byte header that is not part of the payload.
const RESOURCE_HEADER: usize = 16;
const PAYLOAD_FAMILY: u16 = 0x11;
const ZLIB_MARKER: u8 = b'x';
const STREAM_ALIGNMENT: usize = 16;

/// Which parts of a payload are encrypted: a head, a tail, and alternating encrypted/clear
/// stripes between them.
#[derive(Clone, Copy, Debug)]
pub struct Stripes {
    pub head: u64,
    pub encrypted: u64,
    pub clear: u64,
    pub tail: u64,
}

impl Stripes {
    /// The encrypted `(begin, end)` byte ranges of a payload of `len` bytes.
    pub fn ranges(&self, len: usize) -> Vec<(usize, usize)> {
        let clamp = |v: u64| usize::try_from(v).unwrap_or(usize::MAX).min(len);
        let head_end = clamp(self.head);
        let tail_begin = head_end.max(len.saturating_sub(clamp(self.tail)));
        let mut ranges = vec![(0, head_end), (tail_begin, len)];
        if self.encrypted != 0 {
            let (encrypted, period) = (clamp(self.encrypted), clamp(self.encrypted + self.clear).max(1));
            ranges.extend((head_end..tail_begin).step_by(period).map(|p| (p, tail_begin.min(p + encrypted))));
        }
        ranges.retain(|(begin, end)| begin < end);
        ranges
    }
}

/// The encryption parameters of an encrypted member.
pub fn crypto_parameters(crypto: &[u8]) -> Result<(Descriptor, Stripes)> {
    let descriptor = Descriptor::parse(crypto, 0)?;
    let stripes = Stripes {
        head: read_u64(crypto, 24)?,
        encrypted: read_u64(crypto, 32)?,
        clear: read_u64(crypto, 40)?,
        tail: read_u64(crypto, 48)?,
    };
    Ok((descriptor, stripes))
}

/// Turn a member's stored bytes into its plain, inflated payload.
pub fn decode(cipher: &Cipher, entry: &Entry, stored: Vec<u8>) -> Result<Vec<u8>> {
    decode_prefix(cipher, entry, stored, usize::MAX)
}

/// Like [`decode`], but stop inflating once `limit` bytes have been produced.
pub fn decode_prefix(cipher: &Cipher, entry: &Entry, mut stored: Vec<u8>, limit: usize) -> Result<Vec<u8>> {
    if entry.resource {
        stored.drain(..RESOURCE_HEADER.min(stored.len()));
    }
    if let Some(crypto) = &entry.crypto {
        let (descriptor, stripes) = crypto_parameters(crypto)?;
        if descriptor.codec != PAYLOAD_FAMILY {
            bail!("unknown payload codec {:#x}", descriptor.codec);
        }
        for (begin, end) in stripes.ranges(stored.len()) {
            cipher.ctr_apply(descriptor.key_id, &descriptor.iv, &mut stored, begin, end)?;
        }
    }
    inflate(stored, limit)
}

/// Inflate a sequence of 16-byte-aligned zlib streams, up to `limit` output bytes; data that is
/// not zlib is returned as is.
pub fn inflate(data: Vec<u8>, limit: usize) -> Result<Vec<u8>> {
    if data.first() != Some(&ZLIB_MARKER) {
        return Ok(data);
    }
    let mut out = Vec::with_capacity(data.len().saturating_mul(3).min(limit));
    let mut position = 0;
    while data.get(position) == Some(&ZLIB_MARKER) && out.len() < limit {
        let mut decoder = ZlibDecoder::new(&data[position..]);
        let remaining = (limit - out.len()) as u64;
        let read = (&mut decoder).take(remaining).read_to_end(&mut out);
        read.map_err(|e| Error::new(format!("zlib stream at {position:#x}: {e}")))?;
        position = align(position + decoder.total_in() as usize, STREAM_ALIGNMENT);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stripes_cover_head_tail_and_period() {
        let stripes = Stripes { head: 16, encrypted: 32, clear: 16, tail: 20 };
        assert_eq!(stripes.ranges(100), vec![(0, 16), (80, 100), (16, 48), (64, 80)]);
    }

    #[test]
    fn inflates_concatenated_streams() {
        use flate2::{write::ZlibEncoder, Compression};
        use std::io::Write;
        let mut data = Vec::new();
        for part in [&b"hello "[..], b"world"] {
            let mut encoder = ZlibEncoder::new(Vec::new(), Compression::default());
            encoder.write_all(part).unwrap();
            data.extend(encoder.finish().unwrap());
            data.resize(align(data.len(), STREAM_ALIGNMENT), 0);
        }
        assert_eq!(inflate(data.clone(), usize::MAX).unwrap(), b"hello world");
        assert_eq!(inflate(data, 3).unwrap(), b"hel");
    }
}
