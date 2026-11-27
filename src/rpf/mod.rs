//! RPF9 archives: the executable's cipher, table-of-contents decoding and member payloads.

pub mod archive;
pub mod cipher;
pub mod payload;
pub mod pe;
pub mod toc;

use std::path::Path;

use crate::error::{Error, Result};

/// Load the archive cipher from the game executable.
pub fn load_cipher(executable: &Path) -> Result<cipher::Cipher> {
    let data = std::fs::read(executable).map_err(|e| Error::new(format!("{}: {e}", executable.display())))?;
    cipher::Cipher::from_executable(&pe::PeImage::parse(data)?)
}
