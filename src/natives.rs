//! Native hashes recovered from the executable's native wrappers.
//!
//! Script native calls name a wrapper by RVA. Each wrapper checks its call context
//! (`cmp dword ptr [rcx+0x10], 0` / `js`) and, on the error path, loads the native's 64-bit hash
//! with a `movabs`. Following that branch recovers the hash, which is stable across builds.

use crate::rpf::pe::PeImage;

/// `cmp dword ptr [rcx+0x10], 0`
const CONTEXT_CHECK: [u8; 4] = [0x83, 0x79, 0x10, 0x00];
const JS_REL8: u8 = 0x78;
/// Bytes of the wrapper prologue searched for the context check.
const PROLOGUE: usize = 0x20;
/// Bytes after the check searched for its `js`, and after the branch target for the `movabs`.
const WINDOW: usize = 16;

// These version guards cover the researched System.Guid descriptor, method/field writers,
// comparison bindings and bodies. A changed/missing block leaves these builtins unresolved.
const GUID_CONTRACT: &[(u32, usize, u64)] = &[
    (0x03DE_DAE5, 0xC3, 0x53C0_B728_0BE1_06DC),
    (0x05DB_60BA, 0x19A, 0xA8A7_BA98_3C70_D92B),
    (0x05DB_63D1, 0x73, 0xE558_570D_B4A5_7ECB),
    (0x0129_D500, 0x52, 0x830B_9651_7738_B146),
    (0x018E_8FF0, 0x31, 0x44BE_984E_AB4B_B4EE),
    (0x03DF_23D0, 0xBB, 0xADD8_FE9B_DCD8_73E2),
    (0x03DF_2640, 0x18C, 0x49DD_E62C_54DF_D272),
    (0x0509_A2D0, 0x3B, 0x39E8_82B0_0199_411B),
    (0x0509_A310, 0x23, 0x1BAB_7473_3587_8284),
    (0x00F5_BE00, 0x3B, 0x39E8_82B0_0199_411B),
    (0x00F5_BE40, 0x28, 0x7431_A063_824F_B7E9),
];

pub(crate) fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xCBF2_9CE4_8422_2325, |hash, byte| (hash ^ u64::from(*byte)).wrapping_mul(0x100000001B3))
}

/// A descriptive/type-signature version guard, not a cryptographic integrity check.
pub fn verified_guid_contract(pe: &PeImage) -> bool {
    GUID_CONTRACT
        .iter()
        .all(|&(rva, size, expected)| pe.bytes(rva, size).is_ok_and(|bytes| fingerprint(bytes) == expected))
}

/// The native hash for the wrapper at `rva`, if it has the usual wrapper shape.
pub fn wrapper_hash(pe: &PeImage, rva: u32) -> Option<u64> {
    short_wrapper_hash(pe.bytes(rva, PROLOGUE + 2 * WINDOW + 0x80).ok()?)
        .filter(|&hash| hash != 0)
        .or_else(|| long_wrapper_hash(pe, rva))
}

fn short_wrapper_hash(code: &[u8]) -> Option<u64> {
    let check = code[..PROLOGUE + CONTEXT_CHECK.len()].windows(CONTEXT_CHECK.len()).position(|w| w == CONTEXT_CHECK)?;
    let after_check = check + CONTEXT_CHECK.len();
    let js = after_check + code[after_check..after_check + WINDOW].iter().position(|&b| b == JS_REL8)?;
    let target = (js as isize + 2 + isize::from(code[js + 1] as i8)) as usize;
    let window = code.get(target..target + WINDOW + 10)?;
    // movabs r64, imm64: REX.W (0x48 or 0x49) followed by 0xB8..=0xBF.
    let movabs =
        window.windows(2).take(WINDOW).position(|w| matches!(w[0], 0x48 | 0x49) && (0xb8..=0xbf).contains(&w[1]))?;
    let immediate = window.get(movabs + 2..movabs + 10)?;
    Some(u64::from_le_bytes(immediate.try_into().ok()?))
}

fn long_wrapper_hash(pe: &PeImage, rva: u32) -> Option<u64> {
    let prologue = pe.bytes(rva, PROLOGUE + 13).ok()?;
    let check = prologue[..PROLOGUE + CONTEXT_CHECK.len()]
        .windows(CONTEXT_CHECK.len())
        .position(|bytes| bytes == CONTEXT_CHECK)?;
    let after_check = check + CONTEXT_CHECK.len();
    let fallthrough = rva.checked_add(u32::try_from(after_check + 9).ok()?)?;
    let (load, displacement) = long_registration_branch(&prologue[after_check..after_check + 9])?;
    // Registration stubs follow the normal wrapper body. Read the stub directly so
    // long wrappers need no scan of their machine code.
    if !(1..=0x800).contains(&displacement) {
        return None;
    }
    let target = fallthrough.checked_add_signed(displacement)?;
    let stub = pe.bytes(target, 21).ok()?;
    registration_stub(stub, load, target, fallthrough)
}

fn long_registration_branch(bytes: &[u8]) -> Option<([u8; 3], i32)> {
    let [rex, 0x89, register, 0x0f, 0x88, displacement @ ..] = bytes else { return None };
    // mov saved_context, rcx. Require the stub to reload the same saved register.
    let load = match (*rex, *register) {
        (0x48, 0xcb) => [0x48, 0x8b, 0x03], // rbx
        (0x48, 0xce) => [0x48, 0x8b, 0x06], // rsi
        (0x48, 0xcf) => [0x48, 0x8b, 0x07], // rdi
        (0x49, 0xce) => [0x49, 0x8b, 0x06], // r14
        _ => return None,
    };
    Some((load, i32::from_le_bytes(displacement.try_into().ok()?)))
}

fn registration_stub(stub: &[u8], load: [u8; 3], target: u32, fallthrough: u32) -> Option<u64> {
    let [a, b, c, 0x48, 0xb9, hash @ .., 0x48, 0x89, 0x08, 0xe9, d0, d1, d2, d3] = stub else {
        return None;
    };
    let resume = target.checked_add(21)?.checked_add_signed(i32::from_le_bytes([*d0, *d1, *d2, *d3]))?;
    if [*a, *b, *c] != load || resume != fallthrough {
        return None;
    }
    let hash = u64::from_le_bytes(hash.try_into().ok()?);
    (hash != 0).then_some(hash)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_registration_requires_the_saved_context_and_exact_return_edge() {
        let (load, displacement) = long_registration_branch(&[0x48, 0x89, 0xce, 0x0f, 0x88, 0x81, 0, 0, 0]).unwrap();
        let stub = [
            0x48, 0x8b, 0x06, 0x48, 0xb9, 0xf8, 0xb5, 0x11, 0x5c, 0x24, 0x46, 0x64, 0xd8, 0x48, 0x89, 0x08, 0xe9, 0x6a,
            0xff, 0xff, 0xff,
        ];
        let fallthrough = 0x2000u32;
        let target = fallthrough.checked_add_signed(displacement).unwrap();
        assert_eq!(registration_stub(&stub, load, target, fallthrough), Some(0xD864_4624_5C11_B5F8));
        assert_eq!(registration_stub(&stub, [0x48, 0x8b, 0x07], target, fallthrough), None);
        assert_eq!(registration_stub(&stub, load, target, fallthrough + 1), None);
    }

    /// Runs only where the executable is available (`SC_TEST_EXE`).
    #[test]
    fn recovers_known_wrapper_hashes() {
        let Ok(exe) = std::env::var("SC_TEST_EXE") else {
            eprintln!("skipped: set SC_TEST_EXE");
            return;
        };
        let pe = PeImage::parse(std::fs::read(exe).unwrap()).unwrap();
        assert!(verified_guid_contract(&pe));
        for &(rva, size, expected) in GUID_CONTRACT {
            let mut bytes = pe.bytes(rva, size).unwrap().to_vec();
            bytes[size / 2] ^= 1;
            assert_ne!(fingerprint(&bytes), expected);
        }
        assert_eq!(wrapper_hash(&pe, 0x044C_B870), Some(0x49FB_F18A_3B49_9F38));
        assert_eq!(wrapper_hash(&pe, 0x03CD_A370), Some(0xCB9B_2320_262E_3240));
        assert_eq!(wrapper_hash(&pe, 0x03CD_A590), Some(0x3F96_0D8D_8DCA_AD87));
        assert_eq!(wrapper_hash(&pe, 0x03CD_A430), Some(0x889D_0264_BB24_9D8D));
        assert_eq!(wrapper_hash(&pe, 0x04BF_5FA0), Some(0xD864_4624_5C11_B5F8));
        assert_eq!(wrapper_hash(&pe, 0x03C1_0310), Some(0x51AB_EE18_7023_A594));
        assert_eq!(wrapper_hash(&pe, 0x03C1_0210), Some(0x47AD_80BB_81FD_40B6));
        assert_eq!(wrapper_hash(&pe, 0x044C_8540), Some(0xCB50_C32E_B2E0_9E03));
    }
}
