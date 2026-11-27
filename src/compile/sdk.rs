//! Embedded RAGE script SDK declarations and Roslyn (`csc.dll`) frontend driver.
//!
//! Invokes the locally installed .NET SDK's Roslyn C# compiler (`csc.dll`) offline against
//! standard .NET reference assemblies plus the embedded `RageScript` attributes/types so C#
//! source files compile straight to an ECMA-335 `.dll` in a fraction of a second.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::{bail, Error, Result};

/// Built-in C# SDK declarations injected when compiling `.cs` source files via Roslyn.
pub const RAGE_SCRIPT_SDK_CS: &str = r#"
using System;
using System.Runtime.InteropServices;

namespace RageScript
{
    /// Sets the 32-bit script program identifier (JOAAT hash or explicit uint).
    [AttributeUsage(AttributeTargets.Assembly | AttributeTargets.Class | AttributeTargets.Struct)]
    public sealed class ProgramIdAttribute : Attribute
    {
        public ProgramIdAttribute(uint id) { }
        public ProgramIdAttribute(string name) { }
    }

    /// Marks a method as an exported script entry point (`hdr+0x100`).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class ScriptExportAttribute : Attribute
    {
        public ScriptExportAttribute() { }
        public ScriptExportAttribute(string name) { }
        public ScriptExportAttribute(string name, uint flags) { }
        public ScriptExportAttribute(uint hash) { }
        public ScriptExportAttribute(uint hash, uint flags) { }
    }

    /// Marks a method as the program's startup entry (`hdr+0xBC`).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class ScriptMainAttribute : Attribute { }

    /// Binds an extern static method to a native wrapper by executable RVA (`0x08B`).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class NativeAttribute : Attribute
    {
        public NativeAttribute(uint rva) { }
    }

    /// Binds an extern static method to a native wrapper by 64-bit native hash (resolved via `--exe`).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class NativeHashAttribute : Attribute
    {
        public NativeHashAttribute(ulong hash) { }
    }

    /// Binds an extern method to an imported function in another script program (`0x085`).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class ScriptImportAttribute : Attribute
    {
        public ScriptImportAttribute(uint programId, uint pc) { }
    }

    /// Binds a stub class/struct to an imported type from a dependency `.t59` program.
    [AttributeUsage(AttributeTargets.Class | AttributeTargets.Struct | AttributeTargets.Interface)]
    public sealed class ImportedTypeAttribute : Attribute
    {
        public ImportedTypeAttribute(uint programId, uint localTypeIndex) { }
    }

    /// Pins a virtual method override to a specific vtable slot (useful when subclassing imported types).
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class VirtualSlotAttribute : Attribute
    {
        public VirtualSlotAttribute(uint slot) { }
    }

    /// Places a static field in the per-program static block (`hdr+0x128`) instead of globals (`hdr+0x124`).
    [AttributeUsage(AttributeTargets.Field)]
    public sealed class ProgramStaticAttribute : Attribute { }

    /// Binds an extern static method directly to a named v0x6F VM intrinsic opcode.
    [AttributeUsage(AttributeTargets.Method)]
    public sealed class VmIntrinsicAttribute : Attribute
    {
        public VmIntrinsicAttribute(string name) { }
    }

    /// 32-bit RAGE hash value (4 bytes). `HashString.Joaat("...")` folds at compile time.
    [StructLayout(LayoutKind.Sequential, Size = 4)]
    public struct HashString
    {
        public uint Value;
        public HashString(uint value) { Value = value; }
        public static extern uint Joaat(string text);
        public static implicit operator uint(HashString h) => h.Value;
        public static implicit operator HashString(uint v) => new HashString(v);
    }

    [StructLayout(LayoutKind.Sequential, Size = 8)]
    public struct Vector2
    {
        public float X;
        public float Y;
        public Vector2(float x, float y) { X = x; Y = y; }
    }

    /// RAGE 16-byte SIMD-padded 3D vector (matches serialized `Vector3` size of 16 bytes).
    [StructLayout(LayoutKind.Sequential, Size = 16)]
    public struct Vector3
    {
        public float X;
        public float Y;
        public float Z;
        public float W;
        public Vector3(float x, float y, float z) { X = x; Y = y; Z = z; W = 0.0f; }
    }

    [StructLayout(LayoutKind.Sequential, Size = 16)]
    public struct Vector4
    {
        public float X;
        public float Y;
        public float Z;
        public float W;
        public Vector4(float x, float y, float z, float w) { X = x; Y = y; Z = z; W = w; }
    }

    /// Direct bindings to v0x6F scalar and f32x4 vector math opcodes.
    public static class VmMath
    {
        [VmIntrinsic("f32_abs")] public static extern float Abs(float x);
        [VmIntrinsic("f32_sqrt")] public static extern float Sqrt(float x);
        [VmIntrinsic("f32_square")] public static extern float Square(float x);
        [VmIntrinsic("f32_sin")] public static extern float Sin(float x);
        [VmIntrinsic("f32_cos")] public static extern float Cos(float x);
        [VmIntrinsic("f32_tan")] public static extern float Tan(float x);
        [VmIntrinsic("f32_asin")] public static extern float Asin(float x);
        [VmIntrinsic("f32_acos")] public static extern float Acos(float x);
        [VmIntrinsic("f32_atan")] public static extern float Atan(float x);
        [VmIntrinsic("f32_atan2")] public static extern float Atan2(float y, float x);
        [VmIntrinsic("f32_pow")] public static extern float Pow(float x, float y);
        [VmIntrinsic("f32_floor")] public static extern float Floor(float x);
        [VmIntrinsic("f32_ceil")] public static extern float Ceil(float x);
        [VmIntrinsic("f32_clamp")] public static extern float Clamp(float x, float lo, float hi);
        [VmIntrinsic("f32_lerp")] public static extern float Lerp(float a, float b, float t);
        [VmIntrinsic("f32_min")] public static extern float Min(float a, float b);
        [VmIntrinsic("f32_max")] public static extern float Max(float a, float b);
        [VmIntrinsic("i32_abs")] public static extern int Abs(int x);
        [VmIntrinsic("i32_min")] public static extern int Min(int a, int b);
        [VmIntrinsic("i32_max")] public static extern int Max(int a, int b);
        [VmIntrinsic("i32_clamp")] public static extern int Clamp(int x, int lo, int hi);
        [VmIntrinsic("f32x4_add")] public static extern Vector4 Add(Vector4 a, Vector4 b);
        [VmIntrinsic("f32x4_sub")] public static extern Vector4 Sub(Vector4 a, Vector4 b);
        [VmIntrinsic("f32x4_mul")] public static extern Vector4 Mul(Vector4 a, Vector4 b);
        [VmIntrinsic("f32x4_scale")] public static extern Vector4 Scale(float s, Vector4 v);
        [VmIntrinsic("f32x4_dot")] public static extern float Dot(Vector4 a, Vector4 b);
        [VmIntrinsic("f32x3_dot")] public static extern float Dot3(Vector3 a, Vector3 b);
        [VmIntrinsic("f32x4_splat")] public static extern Vector4 Splat(float s);
        [VmIntrinsic("f32x3_from_scalars")] public static extern Vector3 Vec3(float x, float y, float z);
    }
}
"#;

/// Located Roslyn (`csc.dll`) toolchain paths.
#[derive(Clone, Debug)]
pub struct RoslynToolchain {
    pub dotnet: PathBuf,
    pub csc_dll: PathBuf,
    pub ref_assemblies: Vec<PathBuf>,
}

impl RoslynToolchain {
    /// Locate `dotnet`, `csc.dll`, and `.NET` reference assemblies.
    pub fn discover(explicit_dotnet: Option<&Path>) -> Result<Self> {
        let dotnet = if let Some(p) = explicit_dotnet {
            p.to_path_buf()
        } else if let Ok(p) = std::env::var("SC_DOTNET") {
            PathBuf::from(p)
        } else {
            find_dotnet_binary()?
        };

        // Follow symlinks to find the real dotnet root directory (e.g. `.../share/dotnet`).
        let real_dotnet = std::fs::canonicalize(&dotnet).unwrap_or_else(|_| dotnet.clone());
        let mut roots = Vec::new();
        if let Some(parent) = real_dotnet.parent() {
            roots.push(parent.to_path_buf());
            if let Some(grand) = parent.parent() {
                roots.push(grand.join("share/dotnet"));
                roots.push(grand.to_path_buf());
            }
        }
        // Also query `dotnet --list-sdks` to find the exact SDK directory!
        if let Ok(output) = Command::new(&dotnet).arg("--list-sdks").output() {
            if output.status.success() {
                let text = String::from_utf8_lossy(&output.stdout);
                for line in text.lines().rev() {
                    if let (Some(lb), Some(rb)) = (line.find('['), line.rfind(']')) {
                        let sdk_parent = PathBuf::from(&line[lb + 1..rb]);
                        if let Some(root) = sdk_parent.parent() {
                            roots.push(root.to_path_buf());
                        }
                    }
                }
            }
        }

        let mut csc_dll = None;
        let mut ref_dir = None;
        for root in &roots {
            if csc_dll.is_none() {
                csc_dll = find_newest_child_file(&root.join("sdk"), "Roslyn/bincore/csc.dll");
            }
            if ref_dir.is_none() {
                ref_dir = find_newest_ref_dir(&root.join("packs/Microsoft.NETCore.App.Ref"));
            }
            if csc_dll.is_some() && ref_dir.is_some() {
                break;
            }
        }

        let Some(csc_dll) = csc_dll else {
            bail!(
                "Could not locate Roslyn csc.dll under dotnet installation ({}). Pass --dotnet or set SC_DOTNET.",
                dotnet.display()
            );
        };
        let Some(ref_dir) = ref_dir else {
            bail!(
                "Could not locate Microsoft.NETCore.App.Ref assemblies under dotnet installation ({}).",
                dotnet.display()
            );
        };

        let mut ref_assemblies = Vec::new();
        for name in [
            "System.Runtime.dll",
            "System.Runtime.InteropServices.dll",
            "System.Collections.dll",
            "System.Threading.Tasks.dll",
            "System.Linq.dll",
        ] {
            let p = ref_dir.join(name);
            if p.exists() {
                ref_assemblies.push(p);
            }
        }
        if ref_assemblies.is_empty() {
            bail!("No .NET reference assemblies found in {}", ref_dir.display());
        }

        Ok(Self { dotnet, csc_dll, ref_assemblies })
    }

    /// Compile one or more `.cs` files (plus the embedded `RageScriptSdk.cs`) into a `.dll` byte buffer.
    pub fn compile_cs_to_dll(&self, cs_files: &[PathBuf], optimize: bool, include_sdk: bool) -> Result<Vec<u8>> {
        let scratch = std::env::temp_dir().join(format!(
            "sc-compile-{}-{}",
            std::process::id(),
            NEXT_TMP_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&scratch).map_err(|e| Error::new(format!("{}: {e}", scratch.display())))?;

        let result = (|| -> Result<Vec<u8>> {
            let out_dll = scratch.join("script.dll");
            let mut cmd = Command::new(&self.dotnet);
            cmd.arg("exec")
                .arg(&self.csc_dll)
                .arg("-nologo")
                .arg("-target:library")
                .arg("-nostdlib+")
                .arg("-noconfig")
                .arg("-langversion:latest")
                .arg("-nullable:disable")
                .arg(if optimize { "-optimize+" } else { "-optimize-" })
                .arg(format!("-out:{}", out_dll.display()));
            for r in &self.ref_assemblies {
                cmd.arg(format!("-r:{}", r.display()));
            }
            if include_sdk {
                let sdk_path = scratch.join("__RageScriptSdk.cs");
                std::fs::write(&sdk_path, RAGE_SCRIPT_SDK_CS)
                    .map_err(|e| Error::new(format!("{}: {e}", sdk_path.display())))?;
                cmd.arg(&sdk_path);
            }
            for f in cs_files {
                cmd.arg(f);
            }

            let output = cmd.output().map_err(|e| Error::new(format!("Failed to run Roslyn csc.dll: {e}")))?;
            if !output.status.success() {
                let stdout = String::from_utf8_lossy(&output.stdout);
                let stderr = String::from_utf8_lossy(&output.stderr);
                bail!("Roslyn C# compilation failed:\n{stdout}{stderr}");
            }
            std::fs::read(&out_dll).map_err(|e| Error::new(format!("Failed to read compiled DLL: {e}")))
        })();

        let _ = std::fs::remove_dir_all(&scratch);
        result
    }
}

static NEXT_TMP_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn find_dotnet_binary() -> Result<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join("dotnet");
            if cand.is_file() {
                return Ok(cand);
            }
        }
    }
    // Check common Linux / NixOS locations so it works even under stripped PATH.
    for static_cand in ["/usr/bin/dotnet", "/usr/local/bin/dotnet", "/run/current-system/sw/bin/dotnet"] {
        let p = PathBuf::from(static_cand);
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let p = PathBuf::from(home).join(".dotnet/dotnet");
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(entries) = std::fs::read_dir("/nix/store") {
        let mut found: Vec<PathBuf> = entries
            .filter_map(|e| e.ok())
            .filter(|e| {
                let name = e.file_name();
                let s = name.to_string_lossy();
                s.contains("dotnet-sdk") && !s.ends_with(".drv")
            })
            .map(|e| e.path().join("bin/dotnet"))
            .filter(|p| p.is_file())
            .collect();
        found.sort();
        if let Some(p) = found.pop() {
            return Ok(p);
        }
    }
    bail!("Could not find `dotnet` SDK binary. Install .NET SDK or pass --dotnet / set SC_DOTNET.")
}

fn find_newest_child_file(dir: &Path, rel: &str) -> Option<PathBuf> {
    let mut cands: Vec<PathBuf> = std::fs::read_dir(dir)
        .ok()?
        .filter_map(|e| e.ok())
        .map(|e| e.path().join(rel))
        .filter(|p| p.is_file())
        .collect();
    cands.sort();
    cands.pop()
}

fn find_newest_ref_dir(packs_dir: &Path) -> Option<PathBuf> {
    let mut dirs = Vec::new();
    for entry in std::fs::read_dir(packs_dir).ok()?.filter_map(|e| e.ok()) {
        let ref_root = entry.path().join("ref");
        if let Ok(tfms) = std::fs::read_dir(ref_root) {
            for tfm in tfms.filter_map(|e| e.ok()) {
                if tfm.path().join("System.Runtime.dll").is_file() {
                    dirs.push(tfm.path());
                }
            }
        }
    }
    dirs.sort();
    dirs.pop()
}
