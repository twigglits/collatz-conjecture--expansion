//! Exact finite support for docs/SURVIVOR-BALLOT-BOUNDS.md.
//!
//! Rust only; there is no Python counterpart. Integer arithmetic only, and
//! the JSON output contains integers and strings only.
//!
//! Checks, with G_(s,j) the coefficient survivors of length s with j ones
//! and m(s,j) the largest m with 3^(j+1-m) > 2^(s+1-m):
//! - Theorem 1 for every class with 1 <= j < s <= S_MAX and 3^j > 2^s:
//!   m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j);
//! - the statements about single words behind its proof, for every word of
//!   length 2 <= s <= W_MAX with 3^j > 2^s: the number of good rotations is
//!   at least m (s for the all-ones word), the number of good rotations that
//!   end in a one is at most m - 1 (s for the all-ones word), the heights of
//!   consecutive good indices differ by at most log2(3) - 1 with equality
//!   exactly when they are adjacent, a good index entered by a one has a good
//!   predecessor, and the two double-counting identities;
//! and it records the largest ratios of consecutive class sizes and the
//! extremes of s #G_s / C(s, kmin(s)) over all s <= S_MAX (illustrations of
//! the corollaries, which are written mathematics).
//!
//! The full run also checks lean/SurvivorBallotBounds.lean, the kernel
//! proof of Theorem 1 for all lengths, of the same bounds for the walk
//! read backwards, of the bounds for completions that follow from them, of
//! the zero law for two neighbouring states, of the two-sided bound for
//! the number of survivors of a length, and of the cut formula for
//! completions and the zero law with an absolute constant (Lemmas 1 and 2
//! of docs/SURVIVOR-DECAY-UNIFORM.md), with the shared check of
//! src/lean_kernel.rs. That check
//! accepts only the version of the file whose digest is recorded here,
//! applies static checks to its source, compiles a temporary copy followed
//! by its own commands, and requires the recorded statements, the axioms
//! propext, Classical.choice and Quot.sound at most, and no other output.
//! It is not a defence against an arbitrary hostile Lean file; see the
//! module. The Lean kernel also evaluates `G`, `choose`, `GR`, `GT`, `NC`
//! and `cutSum` at small arguments against the values computed here.
//! `--checks-only` and
//! `--quick` do not run Lean.
//! No Collatz proof.

use collatz_search::lean_kernel::Root;
use num_bigint::BigUint;
use num_traits::{One, Zero};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SELF: &str = "src/bin/verify-survivor-ballot-bounds.rs";
const DOC: &str = "docs/SURVIVOR-BALLOT-BOUNDS.md";
const OUT: &str = "results/survivor-ballot-bounds";
/// The Lean file with the kernel proof of Theorem 1; the SHA-256 digest of the one version of
/// it that this program accepts; and its root theorems with the statements that Lean must
/// report for them (`#check`, white space normalised) and the digests of the statements printed
/// with `pp.all`. A changed Lean file must be read again before these constants are updated.
const LEAN: &str = "lean/SurvivorBallotBounds.lean";
/// The shared program that checks the Lean file.
const LEAN_CHECK: &str = "src/lean_kernel.rs";
/// The challenge file: the definitions and the statements of the root theorems, without
/// proofs; and the digest of the one version of it that this program accepts. The proof file
/// is compared with it as kernel terms (`collatz_search::lean_kernel::compare`).
const CHALLENGE: &str = "lean/challenge/SurvivorBallotBounds.lean";
const CHALLENGE_SHA256: &str = "637ee0022c52245baeaa3b3f9880b426dd8f93c3c746f360b0ffa614bdcbcf0b";
const LEAN_SHA256: &str = "953ef6e528de575fbeb4603b7fec6324e0179c514b4b7f892233ce648747bcbc";
const LEAN_ROOTS: [Root; 57] = [
    Root {
        name: "Walk.good_count_lower",
        statement: "∀ {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}, SurvivorBallot.Walk W up N s p q P Q → 0 < s → 3 * s ≤ N → Q * q ^ SurvivorBallot.cnt (SurvivorBallot.Good W s) 0 s ≤ p ^ SurvivorBallot.cnt (SurvivorBallot.Good W s) 0 s * P",
        explicit_sha256: "90a61a0e1cb1b85bb3d1944e0c261ea58ec9836da56b578f992b1bce4db174bb",
    },
    Root {
        name: "Walk.good1_count_upper",
        statement: "∀ {W : Nat → Nat} {up : Nat → Bool} {N s p q P Q : Nat}, SurvivorBallot.Walk W up N s p q P Q → 0 < s → 3 * s ≤ N → p ^ SurvivorBallot.cnt (SurvivorBallot.Good1 W up s) 0 s * P ≤ Q * q ^ SurvivorBallot.cnt (SurvivorBallot.Good1 W up s) 0 s",
        explicit_sha256: "5e7b2331abb340559391f5f2242f21c2c0f042c9810f1dc30d0cebbea987488d",
    },
    Root {
        name: "goodRot_lower",
        statement: "∀ (w : List Bool), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 3 ^ SurvivorBallot.lones w * 2 ^ SurvivorBallot.goodRot w ≤ 3 ^ SurvivorBallot.goodRot w * 2 ^ w.length",
        explicit_sha256: "05a0535ad2eee3d242771d2bbba69619ff2b8c19f35d1900b2db7581135208d1",
    },
    Root {
        name: "goodRot1_upper",
        statement: "∀ (w : List Bool), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 3 ^ SurvivorBallot.goodRot1 w * 2 ^ w.length ≤ 3 ^ SurvivorBallot.lones w * 2 ^ SurvivorBallot.goodRot1 w",
        explicit_sha256: "0ebd7327bb8cf68ac8ae766e5ab2885ed4c2cd6d9a6feeb3819c267ed85aa217",
    },
    Root {
        name: "goodRot_ge",
        statement: "∀ (w : List Bool) (m : Nat), 0 < w.length → 2 ^ w.length < 3 ^ SurvivorBallot.lones w → 1 ≤ m → 3 ^ (m - 1) * 2 ^ w.length < 3 ^ SurvivorBallot.lones w * 2 ^ (m - 1) → m ≤ SurvivorBallot.goodRot w",
        explicit_sha256: "f6f20e7a8064fa28f9b0c6b74cacf64729e43572ef5298a87eb9e5460f496a00",
    },
    Root {
        name: "goodRot1_le",
        statement: "∀ (w : List Bool) (m s j : Nat), w.length = s + 1 → SurvivorBallot.lones w = j + 1 → 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → SurvivorBallot.goodRot1 w ≤ m",
        explicit_sha256: "91b8c4b5c67aed05f3ecd72cec321b93cb044767066f3bfec0f8172903301945",
    },
    Root {
        name: "ballot_lower",
        statement: "∀ (s j m : Nat), 0 < s → 2 ^ s < 3 ^ j → 1 ≤ m → 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) → m * SurvivorBallot.choose s j ≤ s * SurvivorBallot.G s j",
        explicit_sha256: "855b20f82d5cf16799f24fc37dd2d2d9952ff909bb89d7fb247400f901658d1c",
    },
    Root {
        name: "ballot_upper",
        statement: "∀ (s j m : Nat), 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → (s + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose (s + 1) (j + 1)",
        explicit_sha256: "622942e61130834cf6efe270b9c72f2b8e6465d9ec79494a2e012de8910f9a24",
    },
    Root {
        name: "ballot_upper'",
        statement: "∀ (s j m : Nat), 2 ^ s < 3 ^ j → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → (j + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose s j",
        explicit_sha256: "9d6365efefcb81840aeefadf2614b0b77cdb7c0994a41e11da2a22cf39999adb",
    },
    Root {
        name: "ballot_bounds",
        statement: "∀ (s j : Nat), j < s → 2 ^ s < 3 ^ j → ∃ m, 1 ≤ m ∧ 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) ∧ 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s ∧ m * SurvivorBallot.choose s j ≤ s * SurvivorBallot.G s j ∧ (j + 1) * SurvivorBallot.G s j ≤ m * SurvivorBallot.choose s j",
        explicit_sha256: "2f28476539b39517b16ac9bbdc76eb84988cdbeb50e1bc0c5fcb7716770f5dc1",
    },
    Root {
        name: "m_unique",
        statement: "∀ (s j m m' : Nat), 1 ≤ m → 1 ≤ m' → 3 ^ (m - 1) * 2 ^ s < 3 ^ j * 2 ^ (m - 1) → 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → 3 ^ (m' - 1) * 2 ^ s < 3 ^ j * 2 ^ (m' - 1) → 3 ^ j * 2 ^ m' < 3 ^ m' * 2 ^ s → m = m'",
        explicit_sha256: "f5c419e25999e66acc210a1fd94a54c77a577332e7af13655aba4362da565266",
    },
    Root {
        name: "m_is_largest",
        statement: "∀ (s j m n : Nat), 3 ^ j * 2 ^ m < 3 ^ m * 2 ^ s → 1 ≤ n → 3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) → n ≤ m",
        explicit_sha256: "fa34b725a37f9f694007d1839978c717f0e849a6dac3c33aecdf3f4e4644264a",
    },
    Root {
        name: "m_note_form",
        statement: "∀ (s j n : Nat), 1 ≤ n → n ≤ j + 1 → n ≤ s + 1 → (3 ^ (n - 1) * 2 ^ s < 3 ^ j * 2 ^ (n - 1) ↔ 2 ^ (s + 1 - n) < 3 ^ (j + 1 - n))",
        explicit_sha256: "60bd194c828b5a0aa1be27da57690a34c2094f12b56684771cd82db6eb8c1fd5",
    },
    Root {
        name: "goodRotR_lower",
        statement: "∀ (w : List Bool), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 2 ^ w.length ≤ 2 ^ SurvivorBallot.goodRotR w * 3 ^ SurvivorBallot.lzeros w",
        explicit_sha256: "fb8c234307451fb76b334837a2c3ff28afebc9040510b812816e4a4ed973a7ab",
    },
    Root {
        name: "goodRotR1_upper",
        statement: "∀ (w : List Bool), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 2 ^ SurvivorBallot.goodRotR1 w * 3 ^ SurvivorBallot.lzeros w ≤ 2 ^ w.length",
        explicit_sha256: "a689cef6a919dbe266fc18530ba1d82cfbe59b2c85a863a886821fcd3c2e2e3a",
    },
    Root {
        name: "goodRotR_ge",
        statement: "∀ (w : List Bool) (m : Nat), 0 < w.length → 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → 1 ≤ m → 2 ^ (m - 1) * 3 ^ SurvivorBallot.lzeros w < 2 ^ w.length → m ≤ SurvivorBallot.goodRotR w",
        explicit_sha256: "96c3b2bf75d1f988c3d666f9cbf49f80502eba9e73fcfcef998f65f43b235072",
    },
    Root {
        name: "goodRotR1_le",
        statement: "∀ (w : List Bool) (m n B : Nat), w.length = n + 1 → SurvivorBallot.lzeros w = B → 3 ^ B < 2 ^ n → 2 ^ n < 2 ^ m * 3 ^ B → SurvivorBallot.goodRotR1 w ≤ m",
        explicit_sha256: "dea3c9277b0e2005c9c5805125e08de219a1e701f8a778764c6e5936a5c9ade3",
    },
    Root {
        name: "rballot_lower",
        statement: "∀ (A B m : Nat), 0 < A + B → 3 ^ B < 2 ^ (A + B) → 1 ≤ m → 2 ^ (m - 1) * 3 ^ B < 2 ^ (A + B) → m * SurvivorBallot.choose (A + B) A ≤ (A + B) * SurvivorBallot.GR A B",
        explicit_sha256: "39dab540ffabd250e5509c6af80b16a40bf4de795ab7bf067e1da2446b30681e",
    },
    Root {
        name: "rballot_upper",
        statement: "∀ (A B m : Nat), 3 ^ B < 2 ^ (A + B) → 2 ^ (A + B) < 2 ^ m * 3 ^ B → (A + B + 1) * SurvivorBallot.GR A B ≤ m * SurvivorBallot.choose (A + B + 1) (A + 1)",
        explicit_sha256: "cab2b5560ddb7def5a201904459d49aca78b931dca32a0d80995c29cc9037307",
    },
    Root {
        name: "rballot_upper'",
        statement: "∀ (A B m : Nat), 3 ^ B < 2 ^ (A + B) → 2 ^ (A + B) < 2 ^ m * 3 ^ B → (A + 1) * SurvivorBallot.GR A B ≤ m * SurvivorBallot.choose (A + B) A",
        explicit_sha256: "3d2f8fe23216f57dbbe94431ebeb6fa11f8fddf6f77a40f0b89568ca95a96b20",
    },
    Root {
        name: "choose_symm",
        statement: "∀ (x y : Nat), SurvivorBallot.choose (x + y) x = SurvivorBallot.choose (x + y) y",
        explicit_sha256: "fdf17b354b806421774bdc225dae1e2562c6f03bc875fcd7011bd716703bc8ad",
    },
    Root {
        name: "comp_zero",
        statement: "∀ (w : List Bool), SurvivorBallot.Comp 0 0 w ↔ SurvivorBallot.Surv w",
        explicit_sha256: "d46f4756bac1cb1ca1e072b6e11343c085320ad919dfd078476bf5d05ed56869",
    },
    Root {
        name: "GR_le_NC",
        statement: "∀ (s k a z : Nat), 2 ^ (s + (a + z)) < 3 ^ (k + a) → SurvivorBallot.GR z a ≤ SurvivorBallot.NC s k (a + z) a",
        explicit_sha256: "addce836dfe379c22569cb60b3bf98070d9b97c16c245bad8e2f2c263ba8f506",
    },
    Root {
        name: "NC_le_GR",
        statement: "∀ (s k a z q : Nat), 2 ^ s ≤ 3 ^ k → 3 ^ (k + a) < 2 ^ (s + (a + z) + q) → SurvivorBallot.NC s k (a + z) a ≤ SurvivorBallot.GR (z + q) a",
        explicit_sha256: "1616d078f292ea006d5912b720ffaafad129d45f1eaa81c3169e3864ed5e84d4",
    },
    Root {
        name: "completions_lower",
        statement: "∀ (s k a z m : Nat), 0 < a + z → 2 ^ (s + (a + z)) < 3 ^ (k + a) → 1 ≤ m → 2 ^ (m - 1) * 3 ^ a < 2 ^ (a + z) → m * SurvivorBallot.choose (a + z) a ≤ (a + z) * SurvivorBallot.NC s k (a + z) a",
        explicit_sha256: "cb0c4918dca13d7484a5029daa0bf2a0b0a5c330ca0772e26eac6cb19bbd5d0c",
    },
    Root {
        name: "completions_upper",
        statement: "∀ (s k a z q m : Nat), 2 ^ s ≤ 3 ^ k → 3 ^ (k + a) < 2 ^ (s + (a + z) + q) → 2 ^ (a + z + q) < 2 ^ m * 3 ^ a → (z + q + 1) * SurvivorBallot.NC s k (a + z) a ≤ m * SurvivorBallot.choose (a + z + q) a",
        explicit_sha256: "e43fa292006392a82399aebcf4dd9c14413c348d9e2e7a918769aef04713c61e",
    },
    Root {
        name: "comp_cons",
        statement: "∀ (s k : Nat) (b : Bool) (t : List Bool), SurvivorBallot.Comp s k (b :: t) ↔ 2 ^ (s + 1) < 3 ^ (k + if b = true then 1 else 0) ∧ SurvivorBallot.Comp (s + 1) (k + if b = true then 1 else 0) t",
        explicit_sha256: "54593c5bb2a012eb4340cb2c5b39c643c9dc07706f445ad776626c03e4bb7810",
    },
    Root {
        name: "NC_succ_zero",
        statement: "∀ (s k n : Nat), SurvivorBallot.NC s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then SurvivorBallot.NC (s + 1) k n 0 else 0",
        explicit_sha256: "8d44aa093cafda20ef849d99be6f12ef8bca88bb93ada857773b08ae24401d84",
    },
    Root {
        name: "NC_succ_succ",
        statement: "∀ (s k n a : Nat), SurvivorBallot.NC s k (n + 1) (a + 1) = (if 2 ^ (s + 1) < 3 ^ (k + 1) then SurvivorBallot.NC (s + 1) (k + 1) n a else 0) + if 2 ^ (s + 1) < 3 ^ k then SurvivorBallot.NC (s + 1) k n (a + 1) else 0",
        explicit_sha256: "a837410d84c0fd9edb7b4d01edf77462bba5f3dc30f9c48e647c73328bbedd5e",
    },
    Root {
        name: "leading_ones",
        statement: "∀ (a z s k : Nat), 2 ^ (s + 1) < 3 ^ k → SurvivorBallot.NC s k (a + z + 1) a = SurvivorBallot.gsum (fun i => SurvivorBallot.NC (s + i + 1) (k + i) (a - i + z) (a - i)) (a + 1)",
        explicit_sha256: "8f85983068033c98d879cb23de911c8a4b024aebd7596b4962ab709616490bf2",
    },
    Root {
        name: "NC_ones_le",
        statement: "∀ (j s k n a : Nat), 2 ^ (s + 1) < 3 ^ (k + 1) → SurvivorBallot.NC (s + j) (k + j) n a ≤ SurvivorBallot.NC s k (n + j) (a + j)",
        explicit_sha256: "a0562588f462235ea244b65173d0f81c28800aa6c5f610fadeb88d207ac5ace2",
    },
    Root {
        name: "choose_up_pow",
        statement: "∀ (q N Z : Nat), (Z + 1) ^ q * SurvivorBallot.choose (N + q) (Z + q) ≤ (N + q) ^ q * SurvivorBallot.choose N Z",
        explicit_sha256: "96c1f1e14fe417a67df160b78eb42541ab6d5de9407e6cae86aeb1598493b138",
    },
    Root {
        name: "choose_ratio_pow",
        statement: "∀ (j b z : Nat), (j + b + z) ^ j * SurvivorBallot.choose (b + z) z ≤ (j + b) ^ j * SurvivorBallot.choose (j + b + z) z",
        explicit_sha256: "5547276c39009e53b20c922f7deb950d1aafbc7041d6f1f8d11d31977fa8ece4",
    },
    Root {
        name: "tail_bound",
        statement: "∀ (S k j b z q m : Nat), 0 < j + b + z → 2 ^ (S + (j + b + z)) < 3 ^ (k + (j + b)) → 3 ^ (k + (j + b)) < 2 ^ (S + (j + b + z) + q) → 1 ≤ m → 2 ^ (m - 1) * 3 ^ (j + b) < 2 ^ (j + b + z) → 2 ^ (j + b + z) < 2 ^ m * 3 ^ (j + b) → 3 ^ j * SurvivorBallot.NC (S + j) (k + j) (b + z) b ≤ 3 * (1 + j + q) * (3 * (1 + q)) ^ q * 2 ^ j * SurvivorBallot.NC S k (j + b + z) (j + b)",
        explicit_sha256: "348e697d2d2ac20b3d35d0502623a93f5a1815be4c529c086f02501bb9ef5177",
    },
    Root {
        name: "zero_law",
        statement: "∀ (S k a z q j0 : Nat), 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)) → 3 ^ (k + (a + 1)) < 2 ^ (S + (a + 1 + z) + q) → 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z) → (3 * (1 + q)) ^ q * 2 ^ j0 ≤ 3 ^ j0 → SurvivorBallot.NC S (k + 1) (a + 1 + z) a ≤ (7 * j0 + 6 * q + 25) * SurvivorBallot.NC S k (a + 1 + z) (a + 1)",
        explicit_sha256: "53f69c5e18a56eecc9c3c7b0d249bd5fe5c3e51b595e641461578eb7bc23fe71",
    },
    Root {
        name: "mem_allWords",
        statement: "∀ (n : Nat) (w : List Bool), w ∈ SurvivorBallot.allWords n ↔ w.length = n",
        explicit_sha256: "d8b3771c89cfec03eebe0d33577534b874458d659cd2888266a8ee00b34b2773",
    },
    Root {
        name: "nodup_allWords",
        statement: "∀ (n : Nat), (SurvivorBallot.allWords n).Nodup",
        explicit_sha256: "4bb321ff995fdd8c04ff096cd932bf2f4f8b2f1588335c117669296cfca9c5a9",
    },
    Root {
        name: "GT_eq",
        statement: "∀ (s : Nat), SurvivorBallot.GT s = List.countP (fun w => decide (SurvivorBallot.Surv w)) (SurvivorBallot.allWords s)",
        explicit_sha256: "c90f77fe22941741096fab0f11e59ea816fd4e5499befe4efc25fbc499415cb5",
    },
    Root {
        name: "G_eq_zero",
        statement: "∀ (s j : Nat), 0 < s → ¬2 ^ s < 3 ^ j → SurvivorBallot.G s j = 0",
        explicit_sha256: "c4592d92d690ab41ec732b5bf6eebfd5fe707f77a3c0f00d5626256302f5a274",
    },
    Root {
        name: "five_lt_eight",
        statement: "∀ (s j : Nat), 2 ^ s < 3 ^ j → 5 * s < 8 * j",
        explicit_sha256: "74368108da31f3968a8ce20c65a0095651c9c0acf5be6ba89ae63bc6489ff8c4",
    },
    Root {
        name: "choose_decay",
        statement: "∀ (s K : Nat), 5 * s < 8 * K → ∀ (i : Nat), 5 ^ i * SurvivorBallot.choose s (K + i) ≤ 3 ^ i * SurvivorBallot.choose s K",
        explicit_sha256: "2f4910fe0dbd8389132ceaed5ca8e4d2f084c96da3ce5ba857353003eb5be3e4",
    },
    Root {
        name: "class_bound",
        statement: "∀ (s K i : Nat), 2 ^ s < 3 ^ K → 3 ^ K ≤ 3 * 2 ^ s → K + i ≤ s → 5 ^ i * (5 * s * SurvivorBallot.G s (K + i)) ≤ 24 * (3 ^ i * SurvivorBallot.choose s K * i) + 24 * (3 ^ i * SurvivorBallot.choose s K)",
        explicit_sha256: "9945477ab4c0d814dfb369a5be842836a88de7bc7adf5f9ab016f547faa91d13",
    },
    Root {
        name: "survivor_count",
        statement: "∀ (s : Nat), 0 < s → ∃ K, 2 ^ s < 3 ^ K ∧ (∀ (k : Nat), k < K → ¬2 ^ s < 3 ^ k) ∧ SurvivorBallot.choose s K ≤ s * SurvivorBallot.GT s ∧ s * SurvivorBallot.GT s ≤ 30 * SurvivorBallot.choose s K",
        explicit_sha256: "4f5007d5b8c464597987a62da9fbfe312c2df762dd1cac04f52afa2a0fd03333",
    },
    Root {
        name: "desc_take_iff",
        statement: "∀ (c : List Bool) (i : Nat), i ≤ c.length → (SurvivorBallot.RSurv (SurvivorBallot.flipRev (List.take i c)) ↔ SurvivorBallot.DescAt c i)",
        explicit_sha256: "d0cad80bcecc13d42ed4486fab2b7dbb8fab8af13801c826bd53453b74254bdc",
    },
    Root {
        name: "surv_drop_iff",
        statement: "∀ (c : List Bool) (i : Nat), i ≤ c.length → (SurvivorBallot.Surv (List.drop i c) ↔ SurvivorBallot.SurvAt c i)",
        explicit_sha256: "fad29374ee189569b229c2083f110404e347a0a08bc433c5d2a3fc6c29f3b966",
    },
    Root {
        name: "exists_cut",
        statement: "∀ (c : List Bool), ∃ i, i ≤ c.length ∧ SurvivorBallot.DescAt c i ∧ SurvivorBallot.SurvAt c i",
        explicit_sha256: "77248315f5b42b38b86a593a0875be5084a6e0a420bf8f9530c5a44d8de2b195",
    },
    Root {
        name: "cut_unique",
        statement: "∀ (c : List Bool) (i j : Nat), j ≤ c.length → SurvivorBallot.SurvAt c i → SurvivorBallot.DescAt c j → i < j → False",
        explicit_sha256: "853254cc4f530462793540a6ac03f659a75e6aca334b874e8cbb7b85fbea87eb",
    },
    Root {
        name: "comp_of_cut",
        statement: "∀ (s k : Nat) (c : List Bool) (i : Nat), SurvivorBallot.DescAt c i → SurvivorBallot.SurvAt c i → 2 ^ (s + i) < 3 ^ (k + SurvivorBallot.lones (List.take i c)) → SurvivorBallot.Comp s k c",
        explicit_sha256: "93f69d5720e775e2d80ea14e380da215166161abdf2a4d6a6becb3f9ed4f1c21",
    },
    Root {
        name: "cut_of_comp",
        statement: "∀ (s k : Nat) (c : List Bool), 2 ^ s < 3 ^ k → SurvivorBallot.Comp s k c → ∃ i, i ≤ c.length ∧ SurvivorBallot.DescAt c i ∧ SurvivorBallot.SurvAt c i ∧ 2 ^ (s + i) < 3 ^ (k + SurvivorBallot.lones (List.take i c))",
        explicit_sha256: "16f11b9eeaa50c5fc39605e03aaf2647abb97a4d936250868819b169b0a687fe",
    },
    Root {
        name: "countP_split",
        statement: "∀ (i m a : Nat) (P Q : List Bool → Bool), List.countP (fun c => P (List.take i c) && Q (List.drop i c)) (SurvivorBallot.wordsK (i + m) a) = SurvivorBallot.gsum (fun j => List.countP P (SurvivorBallot.wordsK i j) * List.countP Q (SurvivorBallot.wordsK m (a - j))) (a + 1)",
        explicit_sha256: "f425e50331f83fb3430b523f946863f8c0c1bf171d859aa75a4dffb70c0607d3",
    },
    Root {
        name: "desc_count",
        statement: "∀ (i j : Nat), j ≤ i → List.countP (fun u => decide (SurvivorBallot.RSurv (SurvivorBallot.flipRev u))) (SurvivorBallot.wordsK i j) = SurvivorBallot.GR (i - j) j",
        explicit_sha256: "c01bb8b73ff420c2a178c75cd0ae0caf42ed17060fcc1e5ec63a5d82b9adaf1d",
    },
    Root {
        name: "NC_eq_cutSum",
        statement: "∀ (s k n a : Nat), 2 ^ s < 3 ^ k → SurvivorBallot.NC s k n a = SurvivorBallot.cutSum s k n a",
        explicit_sha256: "1b51ef22fc0fe34500a54fa4415d4c01e519c6e3bf31b76176685e892d2afb0c",
    },
    Root {
        name: "twelve_nineteen",
        statement: "∀ (x y : Nat), 2 * 3 ^ y < 2 ^ x → 12 + 19 * y < 12 * x",
        explicit_sha256: "72da0279266d3f4d67b3038f7c6f0a5c5b134a6f7f29dc0e1e573d4f8dd16fba",
    },
    Root {
        name: "GR_shift",
        statement: "∀ (A B : Nat), 2 * 3 ^ (B + 1) < 2 ^ (A + 1 + B) → 49 * SurvivorBallot.GR (A + 1) B ≤ 456 * SurvivorBallot.GR A (B + 1)",
        explicit_sha256: "7fa9f7ded2941cb8f0924231b27ad3208a57b53d8a3775c9370341b5145f21d3",
    },
    Root {
        name: "zero_law_uniform",
        statement: "∀ (S k a z : Nat), 2 ^ (S + (a + 1 + z)) < 3 ^ (k + (a + 1)) → 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z) → 49 * SurvivorBallot.NC S (k + 1) (a + 1 + z) a ≤ 456 * SurvivorBallot.NC S k (a + 1 + z) (a + 1)",
        explicit_sha256: "8f5b6720ed910b3ab97c329751cbe0cf95d8c3b9b30eab5679c62d5fc43a8dd0",
    },
    Root {
        name: "NC_begin_zero",
        statement: "∀ (s k n a : Nat), List.countP (fun c => decide (SurvivorBallot.Comp s k c ∧ c.head? = some false)) (SurvivorBallot.wordsK (n + 1) (a + 1)) = if 2 ^ (s + 1) < 3 ^ k then SurvivorBallot.NC (s + 1) k n (a + 1) else 0",
        explicit_sha256: "a6321ba4702af49715fc5c8086c94bec64b135ac2cc1931451efc8d4a93b09a0",
    },
    Root {
        name: "zero_probability_uniform",
        statement: "∀ (s k a z : Nat), 2 ^ (s + 1 + (a + 1 + z)) < 3 ^ (k + (a + 1)) → 2 * 3 ^ (a + 1) < 2 ^ (a + 1 + z) → 0 < List.countP (fun c => decide (SurvivorBallot.Comp s k c ∧ c.head? = some false)) (SurvivorBallot.wordsK (a + 1 + z + 1) (a + 1)) ∧ 49 * SurvivorBallot.NC s k (a + 1 + z + 1) (a + 1) ≤ 505 * List.countP (fun c => decide (SurvivorBallot.Comp s k c ∧ c.head? = some false)) (SurvivorBallot.wordsK (a + 1 + z + 1) (a + 1))",
        explicit_sha256: "ca904241c7598d63ceca515388879ee1295de84330bdba904f86935df1bd285d",
    },
];
/// `G s j`, `choose s j` and `GR A B` are evaluated by the Lean kernel for all 0 <= j <= s <=
/// LEAN_SPOT_MAX and all A, B >= 0 with A + B <= LEAN_SPOT_MAX, and `GT s` for all
/// 0 <= s <= LEAN_SPOT_MAX, and compared with the values computed here.
const LEAN_SPOT_MAX: usize = 9;
/// `NC s k n a` is evaluated by the Lean kernel once for every class (t, K) with
/// 1 <= t <= LEAN_SPOT_COMPLETIONS_MAX, 0 <= K <= t and 2^t < 3^K and every pair (s, k) with
/// 0 <= s <= t, 0 <= k <= K, K - k <= t - s, and (s, k) = (0, 0) or 3^k > 2^s; there
/// n = t - s and a = K - k. These pairs are the states of the class in the sense of Section 3
/// of the decay note that leave room for the remaining ones; k may exceed s, in which case no
/// survivor path passes through the pair. The same pair occurs once for each of its classes.
/// `cutSum s k n a` is evaluated by the Lean kernel at the same arguments, and compared with
/// `cut_sum` below.
const LEAN_SPOT_COMPLETIONS_MAX: usize = 8;

const S_MAX: usize = 2000;
const W_MAX: usize = 22;
const QUICK_S_MAX: usize = 200;
const QUICK_W_MAX: usize = 14;

static QUICK: AtomicBool = AtomicBool::new(false);

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sha(path: &Path) -> String {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn threads() -> usize {
    std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1)
}

fn parallel_indexed<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..threads().min(n.max(1)) {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                *slots[i].lock().unwrap() = Some(f(i));
            });
        }
    });
    slots.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
}

/// len3[a] = bit length of 3^a, so that for a >= 1 and b >= 0: 3^a > 2^b iff len3[a] > b.
fn len3_table(max_a: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_a + 1);
    let mut p = BigUint::one();
    for _ in 0..=max_a {
        out.push(p.bits() as usize);
        p *= 3u32;
    }
    out
}

/// 3^a > 2^b for integers a, b >= 0.
fn pow3_gt_pow2(len3: &[usize], a: usize, b: usize) -> bool {
    if a == 0 { false } else { len3[a] > b }
}

/// 3^a >= 2^b for integers a, b >= 0 (equality only at a = b = 0).
fn pow3_ge_pow2(len3: &[usize], a: usize, b: usize) -> bool {
    if a == 0 { b == 0 } else { len3[a] > b }
}

/// kmin[s]: least k with 3^k > 2^s.
fn kmin_table(len3: &[usize], max_s: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(max_s + 1);
    let mut k = 0usize;
    for s in 0..=max_s {
        while !pow3_gt_pow2(len3, k, s) {
            k += 1;
        }
        out.push(k);
    }
    out
}

/// The largest m >= 1 with 3^(j+1-m) > 2^(s+1-m), for 1 <= j < s with 3^j > 2^s.
/// The condition is monotone in m: it is (m-1)(log2(3)-1) < j log2(3) - s.
fn m_of(len3: &[usize], s: usize, j: usize) -> usize {
    assert!(j < s && pow3_gt_pow2(len3, j, s));
    let holds = |m: usize| m <= j && pow3_gt_pow2(len3, j + 1 - m, s + 1 - m);
    assert!(holds(1));
    let (mut lo, mut hi) = (1usize, j + 1); // holds(lo), !holds(hi)
    assert!(!holds(hi));
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if holds(mid) { lo = mid } else { hi = mid }
    }
    lo
}

/// Theorem 1 for every class of every length up to s_max, and the total-count ratios.
fn check_classes(s_max: usize, len3: &[usize], kmin: &[usize]) -> Value {
    let mut prev_g: Vec<BigUint> = vec![BigUint::one()]; // #G_(0,0) = 1
    let mut prev_c: Vec<BigUint> = vec![BigUint::one()]; // C(0,0)
    let mut classes = 0u64;
    let mut eq_lower = 0u64;
    let mut eq_upper = 0u64;
    // Equalities in classes with j < s - 1 (for j = s - 1 the two bounds coincide).
    let mut eq_lower_inner = 0u64;
    let mut eq_upper_inner = 0u64;
    // Extremes of s #G_(s,j) / (m C(s,j)) in parts per million (it lies in [1, s/(j+1)]).
    let mut max_low_ppm = 0u64;
    // Extremes of s #G_s / C(s, kmin(s)) in parts per thousand, over all s >= 8.
    let (mut min_total_ppt, mut max_total_ppt) = (u64::MAX, 0u64);
    let mut total_rows = Vec::new();
    // Largest #G_(s,j+1) / #G_(s,j) for consecutive classes, by r = j - kmin(s), in ppm (r < 12, s >= 64).
    let mut max_ratio_ppm = vec![0u64; 12];
    let samples = [50usize, 100, 200, 500, 1000, 2000];
    for s in 1..=s_max {
        let mut g = vec![BigUint::zero(); s + 1];
        let mut c = vec![BigUint::zero(); s + 1];
        for j in 0..=s {
            c[j] = (if j < s { prev_c[j].clone() } else { BigUint::zero() }) + (if j >= 1 { prev_c[j - 1].clone() } else { BigUint::zero() });
            if j >= kmin[s] {
                let mut x = if j < s { prev_g[j].clone() } else { BigUint::zero() };
                if j >= 1 {
                    x += &prev_g[j - 1];
                }
                g[j] = x;
            }
        }
        assert!(g[s].is_one(), "the all-ones word is the only survivor with s ones");
        let sb = BigUint::from(s);
        for j in kmin[s]..s {
            let m = BigUint::from(m_of(len3, s, j));
            let lower = &m * &c[j]; // m C(s,j) <= s #G
            let mid_low = &sb * &g[j];
            assert!(lower <= mid_low, "Theorem 1, lower bound");
            let upper = &m * &c[j]; // (j+1) #G <= m C(s,j)
            let mid_up = BigUint::from(j + 1) * &g[j];
            assert!(mid_up <= upper, "Theorem 1, upper bound");
            classes += 1;
            if lower == mid_low {
                eq_lower += 1;
                if j + 1 < s {
                    eq_lower_inner += 1;
                }
            }
            if mid_up == upper {
                eq_upper += 1;
                if j + 1 < s {
                    eq_upper_inner += 1;
                }
            }
            let ppm = (&mid_low * BigUint::from(1_000_000u32) / &lower).iter_u64_digits().next().unwrap_or(0);
            max_low_ppm = max_low_ppm.max(ppm);
            if s >= 64 && j + 1 <= s && j - kmin[s] < 12 && !g[j].is_zero() {
                let r = j - kmin[s];
                let ratio = (&g[j + 1] * BigUint::from(1_000_000u32) / &g[j]).iter_u64_digits().next().unwrap_or(0);
                max_ratio_ppm[r] = max_ratio_ppm[r].max(ratio);
            }
        }
        let total: BigUint = g.iter().sum();
        if s >= 2 {
            // Corollary 4: C(s,kmin) <= s #G_s < 97 C(s,kmin).
            assert!(c[kmin[s]] <= &sb * &total && &sb * &total < BigUint::from(97u32) * &c[kmin[s]], "Corollary 4");
        }
        if s >= 8 {
            let ppt = (&sb * &total * BigUint::from(1000u32) / &c[kmin[s]]).iter_u64_digits().next().unwrap_or(0);
            min_total_ppt = min_total_ppt.min(ppt);
            max_total_ppt = max_total_ppt.max(ppt);
            if samples.contains(&s) {
                total_rows.push(json!([s, kmin[s], total.bits(), ppt]));
            }
        }
        prev_g = g;
        prev_c = c;
    }
    json!({"lengths_up_to": s_max, "classes_checked": classes,
        "equalities_in_the_lower_bound": eq_lower, "equalities_in_the_upper_bound": eq_upper,
        "equalities_in_the_lower_bound_with_j_below_s_minus_1": eq_lower_inner,
        "equalities_in_the_upper_bound_with_j_below_s_minus_1": eq_upper_inner,
        "corollary_4_checked_for_s_from_2_to": s_max,
        "largest_s_G_over_m_C_ppm_rounded_down": max_low_ppm,
        "s_times_G_s_over_C(s,kmin)_parts_per_thousand": {"min_over_s_from_8": min_total_ppt, "max_over_s_from_8": max_total_ppt,
            "columns": ["s", "kmin", "bits_of_G_s", "ratio_ppt_rounded_down"], "rows": total_rows},
        "largest_ratio_of_consecutive_classes_ppm_by_r_for_s_from_64": max_ratio_ppm})
}

/// The statements about single words, for every word of one length s.
fn check_words(s: usize, len3: &[usize], kmin: &[usize]) -> Value {
    // survivors by class, and survivors ending in a one, from the recursion on prefixes
    let mut by_class = vec![0u64; s + 1]; // number of survivor words of length s with j ones
    let mut by_class_end1 = vec![0u64; s + 1];
    let mut sum_good = vec![0u64; s + 1];
    let mut sum_good1 = vec![0u64; s + 1];
    let mut words = vec![0u64; s + 1];
    for bits in 0u32..(1u32 << s) {
        let j = bits.count_ones() as usize;
        if !pow3_gt_pow2(len3, j, s) {
            continue;
        }
        words[j] += 1;
        let letter = |i: usize| (bits >> (i % s)) & 1; // v_(i+1) in the notation of the note is letter(i)
        // good[g]: the rotation letter(g), letter(g+1), ..., letter(g+s-1) is a survivor.
        // In the note's indexing this is the index g, and the step into g is letter(g-1).
        let mut good = vec![false; s];
        for g in 0..s {
            let mut k = 0usize;
            let mut ok = true;
            for i in 1..=s {
                k += letter(g + i - 1) as usize;
                if k < kmin[i] {
                    ok = false;
                    break;
                }
            }
            good[g] = ok;
        }
        let n_good = good.iter().filter(|&&x| x).count();
        let n_good1 = (0..s).filter(|&g| good[g] && letter(g + s - 1) == 1).count();
        let (m, m_minus) = if j == s { (s, s) } else { let m = m_of(len3, s, j); (m, m - 1) };
        assert!(n_good >= m, "every word has at least m good rotations");
        assert!(n_good1 <= m_minus, "at most m - 1 good rotations end in a one");
        // gaps between consecutive good indices: a ones in b letters, (a-1) log2 3 <= b - 1, equality iff b = 1
        let first = (0..s).find(|&g| good[g]).unwrap();
        let mut g = first;
        loop {
            let mut h = g + 1;
            let mut a = letter(g) as usize; // ones among letters g .. h-1
            while !good[h % s] {
                a += letter(h) as usize;
                h += 1;
            }
            let b = h - g;
            assert!(pow3_gt_pow2(len3, a, b), "heights increase along good indices");
            assert!(letter(g) == 1, "the step after a good index is a one");
            // (a - 1) log2(3) <= b - 1, i.e. not 3^(a-1) > 2^(b-1), with equality (a = b = 1) iff adjacent
            assert!(!pow3_gt_pow2(len3, a - 1, b - 1), "a gap is at most log2(3) - 1");
            if b > 1 {
                assert!(!pow3_ge_pow2(len3, a - 1, b - 1), "a gap between non-adjacent good indices is below log2(3) - 1");
            } else {
                assert_eq!(a, 1, "adjacent good indices are joined by a one");
            }
            // a good index entered by a one has a good predecessor
            if letter(h - 1) == 1 {
                assert!(b == 1, "a good index entered by a one has a good predecessor");
            }
            g = h % s;
            if g == first {
                break;
            }
        }
        sum_good[j] += n_good as u64;
        sum_good1[j] += n_good1 as u64;
        if good[0] {
            by_class[j] += 1;
            if letter(s - 1) == 1 {
                by_class_end1[j] += 1;
            }
        }
    }
    let mut total_words = 0u64;
    for j in 0..=s {
        // double counting: the sum of good rotations over all words is s times the number of survivors
        assert_eq!(sum_good[j], s as u64 * by_class[j], "sum of good rotations");
        assert_eq!(sum_good1[j], s as u64 * by_class_end1[j], "sum of good rotations ending in a one");
        total_words += words[j];
    }
    json!([s, total_words, by_class.iter().sum::<u64>()])
}

/// #G_(s,j) for j <= s <= max_s, by the recursion on prefixes with machine integers.
fn small_survivor_counts(max_s: usize) -> Vec<Vec<u64>> {
    let mut rows: Vec<Vec<u64>> = vec![vec![1]];
    for s in 1..=max_s {
        let prev = &rows[s - 1];
        let mut cur = vec![0u64; s + 1];
        for (k, slot) in cur.iter_mut().enumerate() {
            if 3u128.pow(k as u32) > 2u128.pow(s as u32) {
                *slot = (if k < prev.len() { prev[k] } else { 0 }) + (if k >= 1 { prev[k - 1] } else { 0 });
            }
        }
        rows.push(cur);
    }
    rows
}

/// The number of words with A ones and B zeros all of whose nonempty prefixes, of length i with
/// b zeros, have 3^b < 2^i: entry [A + B][B], for A + B <= max_n.
fn small_reverse_counts(max_n: usize) -> Vec<Vec<u64>> {
    let mut rows: Vec<Vec<u64>> = vec![vec![1]];
    for n in 1..=max_n {
        let prev = &rows[n - 1];
        let mut cur = vec![0u64; n + 1];
        for (b, slot) in cur.iter_mut().enumerate() {
            if 3u128.pow(b as u32) < 2u128.pow(n as u32) {
                *slot = (if b < prev.len() { prev[b] } else { 0 }) + (if b >= 1 { prev[b - 1] } else { 0 });
            }
        }
        rows.push(cur);
    }
    rows
}

/// The number of ways to continue a path of length s with k ones to length t with big_k ones
/// such that after each further letter the length s' and the number of ones k' have 2^s' < 3^k'.
fn completion_count(s: usize, k: usize, t: usize, big_k: usize) -> u64 {
    if s == t {
        return u64::from(k == big_k);
    }
    let mut total = 0;
    for b in 0..=1usize {
        if k + b <= big_k && 3u128.pow((k + b) as u32) > 2u128.pow((s + 1) as u32) {
            total += completion_count(s + 1, k + b, t, big_k);
        }
    }
    total
}

/// For all classes (t, K) with 1 <= t <= max_t, 0 <= K <= t and 2^t < 3^K: the pairs (s, k)
/// with 0 <= s <= t, 0 <= k <= K, K - k <= t - s and ((s, k) = (0, 0) or 3^k > 2^s), as
/// (s, k, n, a) with n = t - s and a = K - k, and their numbers of completions.
fn small_completion_counts(max_t: usize) -> Vec<(usize, usize, usize, usize, u64)> {
    let mut out = Vec::new();
    for t in 1..=max_t {
        for big_k in 0..=t {
            if 3u128.pow(big_k as u32) <= 2u128.pow(t as u32) {
                continue;
            }
            for s in 0..=t {
                for k in 0..=big_k {
                    let state = (s, k) == (0, 0) || 3u128.pow(k as u32) > 2u128.pow(s as u32);
                    if state && big_k - k <= t - s {
                        out.push((s, k, t - s, big_k - k, completion_count(s, k, t, big_k)));
                    }
                }
            }
        }
    }
    out
}

/// The cut formula, as `cutSum` of the Lean file defines it: the sum over i <= n and j <= a of
/// [2^(s+i) < 3^(k+j)] * D(i, j) * #G_(n-i, a-j), where D(i, j) is the number of words with j
/// ones of length i that, read backwards with the letters exchanged, are positive for the walk
/// read backwards; D(i, j) is `reverse[i][j]` for j <= i and zero otherwise.
fn cut_sum(s: usize, k: usize, n: usize, a: usize, counts: &[Vec<u64>], reverse: &[Vec<u64>]) -> u64 {
    let mut total = 0;
    for i in 0..=n {
        for j in 0..=a.min(i) {
            if 2u128.pow((s + i) as u32) < 3u128.pow((k + j) as u32) && a - j <= n - i {
                total += reverse[i][j] * counts[n - i][a - j];
            }
        }
    }
    total
}

fn small_binomial(n: usize, k: usize) -> u64 {
    let mut x = 1u64;
    for i in 0..k {
        x = x * (n - i) as u64 / (i + 1) as u64;
    }
    x
}

/// The kernel proof is checked by `collatz_search::lean_kernel::kernel_check`; see that module
/// for what the check does and does not establish. In addition the Lean kernel evaluates
/// `G s j`, `choose s j`, `GR A B`, `GT s`, `NC s k n a` and `cutSum s k n a` at small
/// arguments, and the values must be the ones computed here.
fn kernel_check(root: &Path, out: &Path) -> Value {
    let counts = small_survivor_counts(LEAN_SPOT_MAX);
    let mut extra = String::new();
    let mut spots = 0u64;
    for (s, row) in counts.iter().enumerate() {
        for (j, value) in row.iter().enumerate() {
            extra.push_str(&format!("example : SurvivorBallot.G {s} {j} = {value} := by decide +kernel\n"));
            extra.push_str(&format!("example : SurvivorBallot.choose {s} {j} = {} := by decide +kernel\n", small_binomial(s, j)));
            spots += 2;
        }
    }
    let reverse = small_reverse_counts(LEAN_SPOT_MAX);
    for (n, row) in reverse.iter().enumerate() {
        for (b, value) in row.iter().enumerate() {
            extra.push_str(&format!("example : SurvivorBallot.GR {} {b} = {value} := by decide +kernel\n", n - b));
            spots += 1;
        }
    }
    for (s, row) in counts.iter().enumerate() {
        let total: u64 = row.iter().sum();
        extra.push_str(&format!("example : SurvivorBallot.GT {s} = {total} := by decide +kernel\n"));
    }
    let completions = small_completion_counts(LEAN_SPOT_COMPLETIONS_MAX);
    let mut cut_differs = 0u64;
    for (s, k, n, a, value) in &completions {
        extra.push_str(&format!("example : SurvivorBallot.NC {s} {k} {n} {a} = {value} := by decide +kernel\n"));
        // The cut formula equals the number of completions at the pairs with 2^s < 3^k. At
        // (0, 0) its value is zero: its term for the empty left part asks for 2^0 < 3^0, and
        // its other terms vanish, because a word that is positive for the walk read backwards
        // after flipRev has 3^ones < 2^length.
        let cut = cut_sum(*s, *k, *n, *a, &counts, &reverse);
        if (*s, *k) == (0, 0) {
            assert_eq!(cut, 0);
            cut_differs += u64::from(cut != *value);
        } else {
            assert_eq!(cut, *value, "the cut formula at ({s}, {k}, {n}, {a})");
        }
        extra.push_str(&format!("example : SurvivorBallot.cutSum {s} {k} {n} {a} = {cut} := by decide +kernel\n"));
    }
    let mut kernel = collatz_search::lean_kernel::kernel_check(root, LEAN, LEAN_SHA256, "SurvivorBallot", &LEAN_ROOTS, &extra, &out.join("axioms.txt"));
    kernel["values_of_G_choose_and_GR_evaluated_by_the_kernel"] = json!(spots);
    kernel["for_lengths_up_to"] = json!(LEAN_SPOT_MAX);
    kernel["values_of_GT_evaluated_by_the_kernel"] = json!(counts.len());
    kernel["values_of_NC_evaluated_by_the_kernel"] = json!(completions.len());
    kernel["values_of_cutSum_evaluated_by_the_kernel"] = json!(completions.len());
    let names: Vec<&str> = LEAN_ROOTS.iter().map(|r| r.name).collect();
    kernel["comparison_with_the_challenge"] = collatz_search::lean_kernel::compare(root, LEAN, CHALLENGE, CHALLENGE_SHA256, "SurvivorBallot", &names);
    kernel["of_which_at_the_pair_(0,0)_where_cutSum_is_zero_and_NC_is_not"] = json!(cut_differs);
    kernel["for_classes_of_length_up_to"] = json!(LEAN_SPOT_COMPLETIONS_MAX);
    kernel
}

fn utc_now() -> String {
    let t = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let secs = t.as_secs() as i64;
    let micros = t.subsec_micros();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}.{micros:06}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

fn pretty(v: &Value) -> String {
    serde_json::to_string_pretty(v).unwrap() + "\n"
}

fn self_test(len3: &[usize], kmin: &[usize]) {
    assert!(pow3_gt_pow2(len3, 2, 3) && !pow3_gt_pow2(len3, 1, 2) && !pow3_gt_pow2(len3, 0, 0));
    assert_eq!(&kmin[..9], &[1, 1, 2, 2, 3, 4, 4, 5, 6][..]);
    // Hand cases: (s,j) = (3,2): m = 1; (4,3): m = 2; (5,4): m = 3; (6,4): m = 1.
    assert_eq!(m_of(len3, 3, 2), 1);
    assert_eq!(m_of(len3, 4, 3), 2);
    assert_eq!(m_of(len3, 5, 4), 3);
    assert_eq!(m_of(len3, 6, 4), 1);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--lean-constants" {
        // After a changed Lean file has been read again: print the constants to paste above.
        let names: Vec<&str> = LEAN_ROOTS.iter().map(|r| r.name).collect();
        print!("{}", collatz_search::lean_kernel::constants(&root(), LEAN, "SurvivorBallot", &names));
        return;
    }
    if args.len() == 3 && args[1] == "--quick" {
        QUICK.store(true, Ordering::Relaxed);
    }
    let quick = QUICK.load(Ordering::Relaxed);
    let (s_max, w_max) = if quick { (QUICK_S_MAX, QUICK_W_MAX) } else { (S_MAX, W_MAX) };
    let len3 = len3_table(s_max + 4);
    let kmin = kmin_table(&len3, s_max + 2);
    self_test(&len3, &kmin);
    let classes = check_classes(s_max, &len3, &kmin);
    let word_rows = parallel_indexed(w_max - 1, |i| check_words(i + 2, &len3, &kmin));
    let checks = json!({"classes": classes,
        "words": {"lengths": [2, w_max], "columns": ["s", "words_with_3^j_above_2^s", "survivors"], "rows": word_rows}});
    if args.len() == 3 && (args[1] == "--checks-only" || args[1] == "--quick") {
        std::fs::write(&args[2], pretty(&checks)).unwrap();
        return;
    }
    let root = root();
    let out = root.join(OUT);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join("finite-checks.json"), pretty(&checks)).unwrap();
    let kernel = kernel_check(&root, &out);
    let mut hashes = Map::new();
    for f in [DOC, SELF, LEAN, CHALLENGE, LEAN_CHECK, collatz_search::lean_kernel::COMPARE_PROGRAM, &format!("{OUT}/axioms.txt"), &format!("{OUT}/finite-checks.json")] {
        hashes.insert(f.to_string(), Value::from(sha(&root.join(f))));
    }
    let summary = json!({"lengths_up_to": s_max, "classes_checked": checks["classes"]["classes_checked"],
        "word_lengths": [2, w_max]});
    let rec = json!({
        "status": "passed", "verified_at_utc": utc_now(),
        "conjecture_status": "unresolved", "kernel": kernel,
        "finite_summary": summary,
        "comparison_claim": "The proof file passes the comparison program tools/lean-compare/Compare.lean against the challenge file lean/challenge/SurvivorBallotBounds.lean, with its two self-tests: the program built every term of both compiled files again from its parts; in this run the Lean kernel then accepted every declaration of the proof file that is not marked unsafe or partial; every root theorem has the same statement in the challenge and in the proof file, as terms; every other declaration of the challenge that is not marked unsafe or partial is the same in the proof file; and the axioms that the roots depend on are among propext, Classical.choice and Quot.sound. The record of the run is under kernel.comparison_with_the_challenge. This is not a defence against a proof file that runs code of its own while it is compiled: such a file can put another compiled file in the place of its own, the sandbox named in the record does not prevent that, and a referee obtained a pass for false statements in that way from an earlier version of the program",
        "kernel_checked_claims": [
            "The bounds of Theorem 1 in integers, for all 1 <= j < s (ballot_bounds, m_unique, m_is_largest, m_note_form): for j < s with 2^s < 3^j there is exactly one m >= 1 with (3/2)^(m-1) < 3^j / 2^s < (3/2)^m; it is the largest n >= 1 with (3/2)^(n-1) < 3^j / 2^s (m_is_largest); for 1 <= n <= j + 1 and n <= s + 1 that inequality is 2^(s+1-n) < 3^(j+1-n), the condition of the note (m_note_form); and m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j)",
            "The cycle lemma for a periodic walk in natural-number weights with one up-step ratio p/q and period ratio Q/P (Walk.good_count_lower, Walk.good1_count_upper)",
            "The same bounds for the walk read backwards, steps 1 and log2(3) - 1 (rballot_lower, rballot_upper, rballot_upper', and for single words goodRotR_lower, goodRotR1_upper, goodRotR_ge, goodRotR1_le): with W the number of words with A ones and B zeros all of whose nonempty prefixes have 3^(zeros) < 2^(length), and 2^(m-1) 3^B < 2^(A+B) < 2^m 3^B, m C(A+B,A) <= (A+B) W and (A+1) W <= m C(A+B,A)",
            "The cycle lemma for every word of every length (goodRot_lower, goodRot1_upper, goodRot_ge, goodRot1_le): with 2^s < 3^j, among the s rotation positions at least m give a survivor, and the number n of those whose rotation ends in a one satisfies (3/2)^n <= 3^j / 2^s",
            "The completions of a survivor path between two counts for the walk read backwards (GR_le_NC, NC_le_GR, completions_lower, completions_upper, comp_zero, choose_symm): with N the number of completions from (s, k) with a ones and z zeros, n = a + z, m C(n,a) <= n N if the end state has 2^(s+n) < 3^(k+a) and 2^(m-1) 3^a < 2^n with m >= 1; and (z+q+1) N <= m C(n+q,a) if 2^s <= 3^k, 3^(k+a) < 2^(s+n+q) and 2^(n+q) < 2^m 3^a. This is Lemma 6 of docs/SURVIVOR-DECAY-EVERY-LENGTH.md in integers",
            "The zero law for two neighbouring states (zero_law, with comp_cons, NC_succ_zero, NC_succ_succ, leading_ones, NC_ones_le, choose_up_pow, choose_ratio_pow, tail_bound): if 2^(S+a+1+z) < 3^(k+a+1) < 2^(S+a+1+z+q), 2 * 3^(a+1) < 2^(a+1+z) and (3(1+q))^q 2^j0 <= 3^j0, then the number of completions from (S, k+1) with a ones and z+1 zeros is at most 7 j0 + 6 q + 25 times the number from (S, k) with a+1 ones and z zeros. This is Lemma 5 of docs/SURVIVOR-DECAY-EFFECTIVE.md in integers",
            "The number of survivors of every length s >= 1 (survivor_count, with mem_allWords, nodup_allWords, GT_eq, G_eq_zero, five_lt_eight, choose_decay, class_bound): with K the least K with 2^s < 3^K and #G_s the number of words of length s that are coefficient survivors, C(s,K) <= s #G_s <= 30 C(s,K). This is Corollary 4 of the note in integers, for s >= 1 and with 30 in place of 97",
            "The cut of a word and the cut formula for completions (desc_take_iff, surv_drop_iff, exists_cut, cut_unique, comp_of_cut, cut_of_comp, countP_split, desc_count, NC_eq_cutSum): every word c has an index i <= |c| with DescAt c i and SurvAt c i, and there are no i < j <= |c| with SurvAt c i and DescAt c j; for i <= |c|, DescAt c i holds exactly when the first i letters of c, read backwards with the letters exchanged, are positive for the walk read backwards, and SurvAt c i exactly when the other letters form a survivor; a word with both at i and 2^(s+i) < 3^(k+o), o the number of ones among its first i letters, satisfies Comp s k, and a word that satisfies Comp s k, where 2^s < 3^k, has such an index i <= |c| (comp_of_cut, cut_of_comp); and for 2^s < 3^k the number NC s k n a of completions is cutSum s k n a, the sum over i <= n and j <= a of the number of words with j ones of length i that are positive for the walk read backwards after flipRev (it is GR (i-j) j for j <= i), if 2^(s+i) < 3^(k+j), times G (n-i) (a-j). This is Lemma 1 of docs/SURVIVOR-DECAY-UNIFORM.md for states with 2^s < 3^k",
            "The zero law with an absolute constant (GR_shift, twelve_nineteen, zero_law_uniform): if 2 * 3^(B+1) < 2^(A+1+B), then 49 GR (A+1) B <= 456 GR A (B+1); and if 2^(S+a+1+z) < 3^(k+a+1) and 2 * 3^(a+1) < 2^(a+1+z), then 49 NC S (k+1) (a+1+z) a <= 456 NC S k (a+1+z) (a+1). This is Lemma 2 of docs/SURVIVOR-DECAY-UNIFORM.md in integers; that the hypotheses say that the end height is positive and that the height of (S, k) exceeds it by more than one is not formalised",
            "The zero step as a proportion (NC_begin_zero, zero_probability_uniform): the words of length n+1 with a+1 ones that are completions from (s, k) and begin with a zero number NC (s+1) k n (a+1) if 2^(s+1) < 3^k and zero otherwise; and if 2^(s+1+a+1+z) < 3^(k+a+1) and 2 * 3^(a+1) < 2^(a+1+z), then among the words of length a+z+2 with a+1 ones the completions from (s, k) that begin with a zero number at least one, and 505 times their number is at least 49 times the number of all completions from (s, k). This is the probability 49/505 for a zero of docs/SURVIVOR-DECAY-UNIFORM.md, as a count",
            "The values of G s j, choose s j and GR A B for all 0 <= j <= s <= LEAN_SPOT_MAX and all A + B <= LEAN_SPOT_MAX, of GT s for all s <= LEAN_SPOT_MAX, and the values of NC and of cutSum described at LEAN_SPOT_COMPLETIONS_MAX in the source, evaluated by the Lean kernel and equal to the values computed natively"],
        "certified_finite_claims": [
            "Theorem 1, m C(s,j) <= s #G_(s,j) and (j+1) #G_(s,j) <= m C(s,j), for every class with 1 <= j < s <= S_MAX and 3^j > 2^s, in exact integers",
            "For every word of length 2 <= s <= W_MAX with 3^j > 2^s: at least m good rotations, at most m - 1 good rotations ending in a one, the step after a good index is a one, the gap between consecutive good indices is at most log2(3) - 1 with equality exactly for adjacent indices, a good index entered by a one has a good predecessor, and the two double-counting identities class by class",
            "The recorded extremes of s #G_s / C(s,kmin(s)) and of ratios of consecutive class sizes"],
        "written_claims": ["Theorem 1 and its corollaries for all lengths"],
        "external_dependencies": [],
        "not_kernel_formalized": ["For Lemmas 1 and 2 of docs/SURVIVOR-DECAY-UNIFORM.md: the state (0, 0) in the cut formula, where cutSum is zero and differs from NC; the translation of the hypotheses of zero_law_uniform and zero_probability_uniform into heights; and the bound with real numbers", "Corollaries 2 and 3 of the note", "For Corollary 4: that the K of the Lean statement is the ceiling of s log_3(2), and the written proof with the constant 97", "The sentence of Theorem 1 about the all-ones class j = s", "The description of m as floor(eta / (log2(3) - 1)) + 1 with real numbers", "The version for arbitrary real steps u, d (Theorem 5 of docs/SURVIVOR-DECAY-EVERY-LENGTH.md); the Lean file covers the two walks that are used", "For the walk read backwards: that the m of the Lean statements exists, is unique and equals the ceiling of A - B (log2(3) - 1)", "For the completions: that the m and q of the Lean statements are the ceilings used in Lemma 6 of the decay note", "For the zero law: that the hypotheses of the Lean statement are those of Lemma 5 of the effective note (H >= eta + 2, q = ceil(eta), j0 = j0(q)), and its reading as a probability", "The correspondence between the Lean definitions and the notes, which rests on reading the definitions", "The finite checks of this computation, which are native"],
        "not_proved": ["Any statement about individual Collatz trajectories, cycles or divergence", "Decay of the survivor coefficients at every length"],
        "commands": ["cargo run --release --locked --bin verify-survivor-ballot-bounds", "lean lean/SurvivorBallotBounds.lean"],
        "sha256": Value::Object(hashes)});
    std::fs::write(out.join("verification.json"), pretty(&rec)).unwrap();
    print!("{}", pretty(&json!({"status": "passed", "finite_summary": summary, "kernel_roots": LEAN_ROOTS.len(), "conjecture_status": "unresolved"})));
}
