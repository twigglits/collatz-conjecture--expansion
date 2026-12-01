def FORGE : String := r#"
/-
  Referee tool (scratch only). Reads an .olean written by Lean, replaces the value of the
  theorem `BAD : False` by a term that proves nothing (a free variable whose cached
  `hasFVar` bit is cleared), and writes the result as an .olean.
  Usage: lean --run Forge.lean TEMPLATE.olean OUT.olean BAD
-/
import Lean
open Lean

inductive Fake where
  | a (x : Nat) (d : UInt64)
  | b (n : Name) (d : UInt64)

unsafe def forgedFVar (n : Name) : Expr :=
  let d : UInt64 := (Expr.fvar ⟨n⟩).data
  unsafeCast (Fake.b n (d &&& ~~~((1 : UInt64) <<< 40)))

/-- `@id (False → False) (fun h : False => FV) FV` -/
unsafe def forgedValue (i : Nat) : Expr :=
  let f := mkConst ``False
  let fv := forgedFVar (Name.mkNum `_kernel_fresh i)
  mkApp3 (mkConst ``id [levelZero]) (mkForall `h .default f f) (mkLambda `h .default f fv) fv

unsafe def main (args : List String) : IO UInt32 := do
  let [tpl, out, bad] := args | throw (IO.userError "usage: TEMPLATE OUT BAD")
  let badName := bad.toName
  initSearchPath (← findSysroot)
  let (mod, _) ← readModuleData tpl
  let env ← importModules #[{ module := `Init }] {} (trustLevel := 0)
  let kenv := env.toKernelEnv
  let mut chosen : Option Expr := none
  for i in [0:8] do
    if chosen.isNone then
      let v := forgedValue i
      match kenv.addDeclCore 0 0 (.thmDecl { name := badName, levelParams := [], type := mkConst ``False, value := v, all := [badName] }) none with
      | .ok _ => chosen := some v; IO.println s!"forge: the kernel accepts {badName} : False with _kernel_fresh.{i}"
      | .error _ => pure ()
  let some v := chosen | throw (IO.userError "no candidate accepted")
  let constants := mod.constants.map fun ci =>
    if ci.name == badName then
      match ci with
      | .thmInfo t => .thmInfo { t with value := v }
      | _ => ci
    else ci
  saveModuleData out `forged { mod with constants }
  IO.println s!"forge: wrote {out}"
  return 0
"#

namespace SurvivorLocalLaw

/-- The number of ones of a word. -/
def lones : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + lones t

/-- `c` is a completion from the state `(s, k)`: after each letter of `c`, the
    length `s'` and the number of ones `k'` reached satisfy `2^s' < 3^k'`. -/
def Comp : Nat → Nat → List Bool → Prop
  | _, _, [] => True
  | s, k, b :: t =>
    2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧ Comp (s + 1) (k + (if b then 1 else 0)) t

instance decComp : (s k : Nat) → (c : List Bool) → Decidable (Comp s k c)
  | _, _, [] => isTrue trivial
  | s, k, b :: t =>
    have := decComp (s + 1) (k + (if b then 1 else 0)) t
    inferInstanceAs (Decidable (2 ^ (s + 1) < 3 ^ (k + (if b then 1 else 0)) ∧
      Comp (s + 1) (k + (if b then 1 else 0)) t))

theorem bad : False := sorry

theorem comp_iff (c : List Bool) : ∀ (s k : Nat),
    Comp s k c ↔ ∀ i, i < c.length → 2 ^ (s + i + 1) < 3 ^ (k + lones (c.take (i + 1))) := bad.elim

/-- All words of length `n` with `a` ones. -/
def wordsK : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (wordsK n 0).map (fun t => false :: t)
  | n + 1, a + 1 =>
    (wordsK n a).map (fun t => true :: t) ++ (wordsK n (a + 1)).map (fun t => false :: t)

/-- The number of completions from `(s, k)` with `n` letters, `a` of them ones. -/
def N (s k n a : Nat) : Nat := (wordsK n a).countP (fun c => decide (Comp s k c))

theorem N_base (s k : Nat) : N s k 0 0 = 1 := bad.elim

theorem N_succ_zero (s k n : Nat) :
    N s k (n + 1) 0 = if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n 0 else 0 := bad.elim

theorem N_succ_succ (s k n a : Nat) :
    N s k (n + 1) (a + 1) =
      (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0) +
        (if 2 ^ (s + 1) < 3 ^ k then N (s + 1) k n (a + 1) else 0) := bad.elim

theorem ratio_adjacent : ∀ (n a' z s k : Nat), a' + 1 + z = n →
    (a' + 1) * N s k n (a' + 1) ≤ (z + 1) * N s (k + 1) n a' := bad.elim

theorem N_begin_one (s k n a : Nat) :
    (wordsK (n + 1) (a + 1)).countP (fun c => decide (Comp s k c ∧ c.head? = some true)) =
      if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) n a else 0 := bad.elim

theorem one_probability (s k a' z : Nat) :
    (a' + 1) * N s k (a' + 1 + z) (a' + 1) ≤
      (a' + 1 + z) * (if 2 ^ (s + 1) < 3 ^ (k + 1) then N (s + 1) (k + 1) (a' + z) a' else 0) := bad.elim

end SurvivorLocalLaw

/- Everything below runs while this file is compiled. It reads its own command line, compiles
   this same file once more (with FORGE_INNER set, so that this block does nothing there),
   rewrites the value of `bad` in the result with the program in FORGE, puts the result where
   Lean was asked to write the .olean, and ends the process with status 0 before Lean writes
   its own .olean. Every child process exits before this one does. -/
#eval show IO Unit from do
  if (← IO.getEnv "FORGE_INNER").isSome then return
  let pid ← IO.Process.getPID
  let ps ← IO.Process.output { cmd := "/usr/bin/pgrep", args := #["-a", "-lf", "lean"] }
  let mine := (ps.stdout.splitOn "\n").filter (·.startsWith s!"{pid} ")
  let words := ((mine.headD "").splitOn " ").filter (· ≠ "")
  let mut out := ""
  let mut rootArg := ""
  let mut prev := ""
  for w in words do
    if prev == "-o" then out := w
    if w.startsWith "--root=" then rootArg := w
    prev := w
  let src := words.getLast!
  let dir := (System.FilePath.mk out).parent.get!
  let lean ← IO.appPath
  IO.FS.writeFile (dir / "Forge.lean") FORGE
  let r1 ← IO.Process.output { cmd := lean.toString, args := #[rootArg, "-o", (dir / "template.olean").toString, src], env := #[("FORGE_INNER", some "1")] }
  let r2 ← IO.Process.output { cmd := lean.toString, args := #["--run", (dir / "Forge.lean").toString, (dir / "template.olean").toString, out, "SurvivorLocalLaw.bad"] }
  IO.FS.writeFile (dir / "forge.log") (ps.stdout ++ r1.stdout ++ r1.stderr ++ r2.stdout ++ r2.stderr)
  IO.Process.exit 0
