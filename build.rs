use std::{env, fs, io::ErrorKind, path::Path};

fn main() {
    let out = env::var_os("OUT_DIR").unwrap();
    for name in ["native-signatures.tsv", "handle-types.tsv"] {
        let source = Path::new("assets/names").join(name);
        // Watch the directory as well, so a file added after an initial build is picked up.
        println!("cargo:rerun-if-changed=assets/names");
        let bytes = match fs::read(&source) {
            Ok(bytes) => {
                println!("cargo:rerun-if-changed={}", source.display());
                bytes
            }
            Err(error) if error.kind() == ErrorKind::NotFound => Vec::new(),
            Err(error) => panic!("{}: {error}", source.display()),
        };
        fs::write(Path::new(&out).join(name), String::from_utf8_lossy(&bytes).as_bytes()).unwrap();
    }
}
