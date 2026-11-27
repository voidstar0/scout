//! Walking archives, including archives nested inside other archives, and reading members.

use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use rayon::prelude::*;

use super::cipher::Cipher;
use super::payload;
use super::toc::{self, Entry, MAGIC};
use crate::error::{Error, Result};

const MAX_NESTING: usize = 8;

/// Member type of compiled scripts.
pub const SCRIPT_TYPE: u8 = 0x59;
/// Member type of loose (non-resource) files.
pub const LOOSE_FILE_TYPE: u8 = 0xff;

/// An archive file on disk, shared by every member read from it.
pub struct ArchiveFile {
    pub path: PathBuf,
    file: File,
}

impl ArchiveFile {
    pub fn open(path: &Path) -> Result<Arc<Self>> {
        let file = File::open(path).map_err(|e| Error::new(format!("{}: {e}", path.display())))?;
        Ok(Arc::new(ArchiveFile { path: path.to_path_buf(), file }))
    }

    fn read(&self, offset: u64, len: usize) -> Result<Vec<u8>> {
        let mut buffer = vec![0u8; len];
        self.file
            .read_exact_at(&mut buffer, offset)
            .map_err(|e| Error::new(format!("{}: read {len:#x} at {offset:#x}: {e}", self.path.display())))?;
        Ok(buffer)
    }
}

/// One member of an archive or of a nested archive.
pub struct Member {
    pub file: Arc<ArchiveFile>,
    /// `archive.rpf>nested-id>...`, naming the archive that directly contains the member.
    pub container: Arc<str>,
    /// Absolute file offset of the containing archive.
    pub base: u64,
    pub entry: Entry,
    /// Whether the member is itself an archive.
    pub nested: bool,
}

impl Member {
    pub fn absolute_offset(&self) -> u64 {
        self.base + self.entry.offset
    }

    /// The first `len` stored bytes (or fewer, for a shorter member), without decoding.
    pub fn read_head(&self, len: usize) -> Result<Vec<u8>> {
        self.file.read(self.absolute_offset(), len.min(self.entry.stored as usize))
    }

    pub fn read_stored(&self) -> Result<Vec<u8>> {
        self.file.read(self.absolute_offset(), self.entry.stored as usize)
    }

    /// The member's decrypted, inflated payload.
    pub fn read_payload(&self, cipher: &Cipher) -> Result<Vec<u8>> {
        payload::decode(cipher, &self.entry, self.read_stored()?)
    }

    /// The first `limit` bytes of the member's payload.
    pub fn read_payload_prefix(&self, cipher: &Cipher, limit: usize) -> Result<Vec<u8>> {
        payload::decode_prefix(cipher, &self.entry, self.read_stored()?, limit)
    }
}

/// Every `.rpf` file under `root` (or `root` itself), sorted, with labels relative to `root`.
pub fn find_archives(root: &Path) -> Result<Vec<(PathBuf, String)>> {
    if !root.is_dir() {
        let label = root.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        return Ok(vec![(root.to_path_buf(), label)]);
    }
    let mut found = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).map_err(|e| Error::new(format!("{}: {e}", dir.display())))? {
            let path = entry.map_err(|e| Error::new(format!("{}: {e}", dir.display())))?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e.eq_ignore_ascii_case("rpf")) {
                let label = path.strip_prefix(root).unwrap_or(&path).to_string_lossy().into_owned();
                found.push((path, label));
            }
        }
    }
    found.sort();
    Ok(found)
}

/// Every member of the archive at `path`, recursing into nested archives. Nested archives whose
/// table of contents cannot be read are reported in the returned errors.
pub fn members(cipher: &Cipher, path: &Path, label: &str) -> Result<(Vec<Member>, Vec<Error>)> {
    let file = ArchiveFile::open(path)?;
    let mut members = Vec::new();
    let mut errors = Vec::new();
    walk(cipher, &file, Arc::from(label), 0, 0, &mut members, &mut errors)?;
    Ok((members, errors))
}

fn walk(
    cipher: &Cipher,
    file: &Arc<ArchiveFile>,
    container: Arc<str>,
    base: u64,
    depth: usize,
    members: &mut Vec<Member>,
    errors: &mut Vec<Error>,
) -> Result<()> {
    let toc = toc::decrypt(cipher, |offset, len| file.read(base + offset as u64, len))?;
    for entry in toc::entries(&toc)? {
        let absolute = base + entry.offset;
        let nested = !entry.resource && entry.stored >= 4 && file.read(absolute, 4)? == MAGIC;
        let label: Arc<str> = Arc::from(format!("{container}>{}", entry.identifier()));
        members.push(Member { file: Arc::clone(file), container: Arc::clone(&container), base, entry, nested });
        if nested && depth < MAX_NESTING {
            if let Err(error) = walk(cipher, file, Arc::clone(&label), absolute, depth + 1, members, errors) {
                errors.push(Error::new(format!("{label}: {error}")));
            }
        }
    }
    Ok(())
}

/// Every member of every archive under `inputs` (files, or directories searched recursively),
/// walking archives in parallel. Archives or nested archives that cannot be read are reported as
/// warnings on stderr and skipped.
pub fn collect(cipher: &Cipher, inputs: &[PathBuf]) -> Result<Vec<Member>> {
    let mut archives = Vec::new();
    for input in inputs {
        archives.extend(find_archives(input)?);
    }
    let results: Vec<_> = archives.par_iter().map(|(path, label)| (label, members(cipher, path, label))).collect();
    let mut all = Vec::new();
    for (label, result) in results {
        match result {
            Ok((found, errors)) => {
                for error in errors {
                    eprintln!("warning: {error}");
                }
                all.extend(found);
            }
            Err(error) => eprintln!("warning: {label}: {error}"),
        }
    }
    let nested = all.iter().filter(|m| m.nested).count();
    eprintln!("{} members in {} archives ({} nested)", all.len(), archives.len() + nested, nested);
    Ok(all)
}
