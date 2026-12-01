/-
  Comparison of a compiled Lean proof file with a compiled challenge file, as kernel terms.

  Usage, from the repository root:

    lean --run tools/lean-compare/Compare.lean CHALLENGE.olean PROOF.olean ROOTS.txt [selftest]

  ROOTS.txt has one full name of a root theorem per line.

  The challenge file contains definitions and, for every root theorem, its statement with
  `sorry` as proof. This program reads the two compiled files as data: no notation, macro,
  attribute or instance of either file is in force here. It does the following, and prints
  `RESULT: PASS` only if every step succeeds.

  0. Every name, universe level and term of both compiled files is built again, from its
     parts, with the ordinary constructors, and only the new objects are used below. A
     compiled file stores, inside each term, facts about that term (for example whether it
     contains a free variable), and the Lean kernel believes them. A referee wrote a compiled
     file in which such a fact was false and obtained a proof of `False` that the kernel
     accepted; building the terms again makes those facts true again. A free variable or a
     metavariable in a declaration is a failure. Metadata nodes are left out on both sides;
     the kernel ignores them.
  1. The two files import the same modules, with the same options.
  2. No declaration of the proof file has the name of a declaration of those modules, and no
     name of the proof file contains a control character.
  3. Every declaration of the proof file that is not marked unsafe or partial is sent to the
     Lean kernel, on top of the imported modules (`Lean.Environment.replay`). The kernel
     checks each one again, in this process.
  4. Every root is a theorem of the proof file, is in the environment that the kernel built,
     and has the same universe parameters and the same type as the root of that name in the
     challenge. Types are compared as terms, up to the names and the annotations (explicit,
     implicit and so on) of bound variables.
  5. Every other declaration of the challenge that is not marked unsafe or partial is in the
     environment that the kernel built and is the same there: kind, universe parameters,
     type, value, and the other data of its kind. No such declaration is an axiom or uses
     `sorry`, and no root statement uses a declaration that is marked unsafe or partial.
     (The declarations marked partial are the compiler's own copies of recursive
     definitions.)
  6. Every declaration of the proof file that a root depends on is in the environment that
     the kernel built. (The kernel would already have refused a declaration that refers to a
     missing one; this is a second look, not a separate guarantee.)
  7. The axioms that the roots depend on, in that environment, are among `propext`,
     `Classical.choice` and `Quot.sound`.

  With the argument `selftest` it also does two things. It replaces the proof of the first
  root by the proof of another root with a different statement and requires the kernel to
  reject that. And it builds the referee's forged term, requires the kernel to accept it as a
  proof of `False` as it is (so that the test is a test of something), and requires the
  kernel to reject it after step 0.

  What this does not do. It is NOT a defence against a proof file that runs code of its own
  while it is compiled. Such a file can write any compiled file it likes in place of its
  own, and the comparison then judges that file. Step 0 answers the one forgery that a
  referee demonstrated. It reads the forged objects in order to build new ones, and a
  compiled file that is malformed as a file (wrong sizes, wrong tags, pointers to the wrong
  place) could still mislead or take over this process while it is read. Lean's own
  `comparator` avoids that by writing the compiled file out as text in one process and
  checking the text in another; this program does not. It trusts the Lean kernel of the
  toolchain and the compiled files of the imported modules, and it says nothing about what
  the definitions of the challenge mean: that is read in the challenge.
-/
import Lean
import Lean.Replay
open Lean

/-! ## Step 0: building every object again -/

structure Rebuild where
  names : Std.HashMap USize Name := {}
  levels : Std.HashMap USize Level := {}
  exprs : Std.HashMap USize Expr := {}
  /-- Free variables and metavariables that were met. -/
  open_ : Nat := 0

abbrev RB := StateM Rebuild

def freshString (s : String) : String := s.foldl (fun acc c => acc.push c) ""

def freshNat (n : Nat) : Nat := (toString n).toNat!

def freshBool (b : Bool) : Bool := if b then true else false

unsafe def rbName (n : Name) : RB Name := do
  let key := ptrAddrUnsafe n
  if let some r := (← get).names[key]? then return r
  let r ← match n with
    | .anonymous => pure Name.anonymous
    | .str p s => do pure (Name.str (← rbName p) (freshString s))
    | .num p i => do pure (Name.num (← rbName p) (freshNat i))
  modify fun st => { st with names := st.names.insert key r }
  return r

unsafe def rbLevel (l : Level) : RB Level := do
  let key := ptrAddrUnsafe l
  if let some r := (← get).levels[key]? then return r
  let r ← match l with
    | .zero => pure Level.zero
    | .succ a => do pure (Level.succ (← rbLevel a))
    | .max a b => do pure (Level.max (← rbLevel a) (← rbLevel b))
    | .imax a b => do pure (Level.imax (← rbLevel a) (← rbLevel b))
    | .param n => do pure (Level.param (← rbName n))
    | .mvar id => do
      modify fun st => { st with open_ := st.open_ + 1 }
      pure (Level.mvar ⟨← rbName id.name⟩)
  modify fun st => { st with levels := st.levels.insert key r }
  return r

def freshBinderInfo : BinderInfo → BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

unsafe def rbExpr (e : Expr) : RB Expr := do
  let key := ptrAddrUnsafe e
  if let some r := (← get).exprs[key]? then return r
  let r ← match e with
    | .bvar i => pure (Expr.bvar (freshNat i))
    | .fvar id => do
      modify fun st => { st with open_ := st.open_ + 1 }
      pure (Expr.fvar ⟨← rbName id.name⟩)
    | .mvar id => do
      modify fun st => { st with open_ := st.open_ + 1 }
      pure (Expr.mvar ⟨← rbName id.name⟩)
    | .sort l => do pure (Expr.sort (← rbLevel l))
    | .const n ls => do pure (Expr.const (← rbName n) (← ls.mapM rbLevel))
    | .app f a => do pure (Expr.app (← rbExpr f) (← rbExpr a))
    | .lam n t b bi => do pure (Expr.lam (← rbName n) (← rbExpr t) (← rbExpr b) (freshBinderInfo bi))
    | .forallE n t b bi => do
      pure (Expr.forallE (← rbName n) (← rbExpr t) (← rbExpr b) (freshBinderInfo bi))
    | .letE n t v b nd => do
      pure (Expr.letE (← rbName n) (← rbExpr t) (← rbExpr v) (← rbExpr b) (freshBool nd))
    | .lit (.natVal n) => pure (Expr.lit (.natVal (freshNat n)))
    | .lit (.strVal s) => pure (Expr.lit (.strVal (freshString s)))
    | .mdata _ b => rbExpr b
    | .proj s i b => do pure (Expr.proj (← rbName s) (freshNat i) (← rbExpr b))
  modify fun st => { st with exprs := st.exprs.insert key r }
  return r

unsafe def rbVal (v : ConstantVal) : RB ConstantVal := do
  return { name := ← rbName v.name, levelParams := ← v.levelParams.mapM rbName, type := ← rbExpr v.type }

unsafe def rbConst : ConstantInfo → RB ConstantInfo
  | .axiomInfo v => do
    return .axiomInfo { toConstantVal := ← rbVal v.toConstantVal, isUnsafe := freshBool v.isUnsafe }
  | .defnInfo v => do
    let hints := match v.hints with
      | .opaque => ReducibilityHints.opaque
      | .abbrev => ReducibilityHints.abbrev
      | .regular h => ReducibilityHints.regular h
    let safety := match v.safety with
      | .unsafe => DefinitionSafety.unsafe
      | .safe => DefinitionSafety.safe
      | .partial => DefinitionSafety.partial
    return .defnInfo { toConstantVal := ← rbVal v.toConstantVal, value := ← rbExpr v.value, hints, safety,
                       all := ← v.all.mapM rbName }
  | .thmInfo v => do
    return .thmInfo { toConstantVal := ← rbVal v.toConstantVal, value := ← rbExpr v.value,
                      all := ← v.all.mapM rbName }
  | .opaqueInfo v => do
    return .opaqueInfo { toConstantVal := ← rbVal v.toConstantVal, value := ← rbExpr v.value,
                         isUnsafe := freshBool v.isUnsafe, all := ← v.all.mapM rbName }
  | .quotInfo v => do
    let kind := match v.kind with
      | .type => QuotKind.type
      | .ctor => QuotKind.ctor
      | .lift => QuotKind.lift
      | .ind => QuotKind.ind
    return .quotInfo { toConstantVal := ← rbVal v.toConstantVal, kind }
  | .inductInfo v => do
    return .inductInfo { toConstantVal := ← rbVal v.toConstantVal, numParams := freshNat v.numParams,
                         numIndices := freshNat v.numIndices, all := ← v.all.mapM rbName,
                         ctors := ← v.ctors.mapM rbName, numNested := freshNat v.numNested,
                         isRec := freshBool v.isRec, isUnsafe := freshBool v.isUnsafe,
                         isReflexive := freshBool v.isReflexive }
  | .ctorInfo v => do
    return .ctorInfo { toConstantVal := ← rbVal v.toConstantVal, induct := ← rbName v.induct,
                       cidx := freshNat v.cidx, numParams := freshNat v.numParams,
                       numFields := freshNat v.numFields, isUnsafe := freshBool v.isUnsafe }
  | .recInfo v => do
    let rules ← v.rules.mapM fun r => do
      pure ({ ctor := ← rbName r.ctor, nfields := freshNat r.nfields, rhs := ← rbExpr r.rhs } : RecursorRule)
    return .recInfo { toConstantVal := ← rbVal v.toConstantVal, all := ← v.all.mapM rbName,
                      numParams := freshNat v.numParams, numIndices := freshNat v.numIndices,
                      numMotives := freshNat v.numMotives, numMinors := freshNat v.numMinors, rules,
                      k := freshBool v.k, isUnsafe := freshBool v.isUnsafe }

/-! ## Reading a compiled module -/

/-- The declarations of one compiled module, after step 0. -/
structure ModuleConsts where
  imports : Array Import
  names : Array Name
  map : Std.HashMap Name ConstantInfo
  wellFormed : Bool
  /-- Declarations in which a free variable or a metavariable was met. -/
  open_ : Array Name

unsafe def readMod (path : System.FilePath) : IO ModuleConsts := do
  let (mod, _) ← readModuleData path
  let mut st : Rebuild := {}
  let mut map : Std.HashMap Name ConstantInfo := {}
  let mut names : Array Name := #[]
  let mut open_ : Array Name := #[]
  let mut ok := mod.constNames.size == mod.constants.size
  for i in [0:mod.constants.size] do
    let before := st.open_
    let (ci, st') := (rbConst mod.constants[i]!).run st
    st := st'
    if st.open_ != before then open_ := open_.push ci.name
    if h : i < mod.constNames.size then
      let (n, st') := (rbName mod.constNames[i]).run st
      st := st'
      if n != ci.name then ok := false
    if map.contains ci.name then ok := false
    map := map.insert ci.name ci
    names := names.push ci.name
  let imports := mod.imports.map fun i =>
    ({ module := (rbName i.module).run' {}, importAll := freshBool i.importAll,
       isExported := freshBool i.isExported, isMeta := freshBool i.isMeta } : Import)
  return { imports, names, map, wellFormed := ok, open_ }

def sameImports (a b : Array Import) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) =>
    x.module == y.module && x.importAll == y.importAll && x.isExported == y.isExported && x.isMeta == y.isMeta

/-- A name as it is printed here: no control character can reach the output. -/
def showName (n : Name) : String :=
  n.toString.map fun c => if c.toNat < 32 || c.toNat == 127 then '?' else c

def hasControl (n : Name) : Bool :=
  n.toString.any fun c => c.toNat < 32 || c.toNat == 127

/-- The constants that a declaration mentions: in its type, in its value, and for inductive
    types, constructors and recursors the constants that belong to them. -/
def usedBy (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.type.getUsedConstantsAsSet
  match ci with
  | .defnInfo v => s := s ++ v.value.getUsedConstantsAsSet
  | .thmInfo v => s := s ++ v.value.getUsedConstantsAsSet
  | .opaqueInfo v => s := s ++ v.value.getUsedConstantsAsSet
  | .inductInfo v =>
    for n in v.ctors do s := s.insert n
    for n in v.all do s := s.insert n
    s := s.insert (mkRecName v.name)
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
    for n in v.all do s := s.insert n
    for r in v.rules do
      s := s.insert r.ctor
      s := s ++ r.rhs.getUsedConstantsAsSet
  | .axiomInfo _ => pure ()
  | .quotInfo _ => pure ()
  return s

/-- Everything reachable from `start` through `usedBy`, looking declarations up with `find`.
    Every name is expanded once, so the loop ends. -/
partial def closure (find : Name → Option ConstantInfo) (start : NameSet) : NameSet :=
  go start.toList {}
where
  go (stack : List Name) (seen : NameSet) : NameSet :=
    match stack with
    | [] => seen
    | n :: rest =>
      if seen.contains n then go rest seen
      else
        let seen := seen.insert n
        match find n with
        | some ci => go ((usedBy ci).toList.filter (fun m => !seen.contains m) ++ rest) seen
        | none => go rest seen

def sameRules (a b : List RecursorRule) : Bool :=
  a.length == b.length &&
    (a.zip b).all fun (x, y) => x.ctor == y.ctor && x.nfields == y.nfields && x.rhs == y.rhs

/-- Two declarations are the same: name, universe parameters, type, and the other data of
    their kind. Terms are compared with `==`, that is, up to the names and the annotations of
    bound variables. -/
def sameConst (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
  match a, b with
  | .defnInfo x, .defnInfo y =>
    x.value == y.value && x.safety == y.safety && x.hints == y.hints && x.all == y.all
  | .thmInfo x, .thmInfo y => x.value == y.value && x.all == y.all
  | .opaqueInfo x, .opaqueInfo y => x.value == y.value && x.isUnsafe == y.isUnsafe && x.all == y.all
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x, .quotInfo y =>
    match x.kind, y.kind with
    | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
    | _, _ => false
  | .inductInfo x, .inductInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x, .ctorInfo y =>
    x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
      x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k &&
      x.isUnsafe == y.isUnsafe && sameRules x.rules y.rules
  | _, _ => false

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def sorted (a : Array Name) : Array Name := a.qsort (fun x y => x.toString < y.toString)

def firstLine (s : String) : String :=
  ((s.splitOn "\n").headD "").map fun c => if c.toNat < 32 || c.toNat == 127 then '?' else c

/-! ## The forged term of the self-test -/

/-- Has the memory layout of `Expr.fvar`: a name and the 64 bits of cached data. -/
inductive Fake where
  | a (x : Nat) (d : UInt64)
  | b (n : Name) (d : UInt64)

/-- A free variable whose cached data says that it contains no free variable (bit 40). -/
unsafe def forgedFVar (n : Name) : Expr :=
  let d : UInt64 := (Expr.fvar ⟨n⟩).data
  unsafeCast (Fake.b n (d &&& ~~~((1 : UInt64) <<< 40)))

/-- `@id (False → False) (fun h : False => FV) FV`, where `FV` is the forged free variable
    with the name that the kernel gives to its `i`-th local variable. -/
unsafe def forgedValue (i : Nat) : Expr :=
  let f := mkConst ``False
  let fv := forgedFVar (Name.mkNum `_kernel_fresh i)
  mkApp3 (mkConst ``id [Level.zero]) (mkForall `h .default f f) (mkLambda `h .default f fv) fv

def acceptsFalse (kenv : Kernel.Environment) (value : Expr) : Bool :=
  let name := `compare_selftest_false
  match kenv.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type := mkConst ``False, value, all := [name] }) none with
  | .ok _ => true
  | .error _ => false

unsafe def main (args : List String) : IO UInt32 := do
  let (cPath, sPath, rootsPath, selftest) ← match args with
    | [c, s, r] => pure (c, s, r, false)
    | [c, s, r, "selftest"] => pure (c, s, r, true)
    | _ => do
      IO.eprintln "usage: CHALLENGE.olean PROOF.olean ROOTS.txt [selftest]"
      return 2
  let roots := (← IO.FS.lines rootsPath).filter (· ≠ "") |>.map (·.trimAscii.toString.toName)
  let modC ← readMod cPath
  let modS ← readMod sPath
  let mut failures : Array String := #[]
  if !modC.wellFormed then failures := failures.push "the compiled challenge is not well formed"
  if !modS.wellFormed then failures := failures.push "the compiled proof file is not well formed"
  for n in modC.open_ do
    failures := failures.push s!"{showName n}: the challenge declaration has a free variable or a metavariable"
  for n in modS.open_ do
    failures := failures.push s!"{showName n}: the declaration has a free variable or a metavariable"
  -- 1. the same imports
  IO.println s!"imports of the challenge: {modC.imports.map (showName ·.module)}"
  IO.println s!"imports of the proof file: {modS.imports.map (showName ·.module)}"
  if !sameImports modC.imports modS.imports then
    IO.println "FAILURE: the two files import different modules"
    IO.println "RESULT: FAIL (the two files import different modules)"
    return 1
  initSearchPath (← findSysroot)
  let base ← importModules modC.imports {} (trustLevel := 0)
  -- 2. names of the proof file
  for n in modS.names do
    if hasControl n then
      failures := failures.push s!"{showName n}: the name has a control character"
    if (base.find? n).isSome then
      failures := failures.push s!"{showName n}: the proof file declares a name of its imports"
  IO.println s!"declarations of the proof file: {modS.names.size}"
  -- 3. the kernel replays the proof file
  let replayResult ← (do
      let env ← base.replay modS.map
      pure (Except.ok env.toKernelEnv : Except String Kernel.Environment)) |>.tryCatch (fun e =>
        pure (Except.error (toString e)))
  match replayResult with
  | .error msg =>
    for f in failures do IO.println s!"FAILURE: {f}"
    IO.println s!"FAILURE: the kernel rejected the proof file: {firstLine msg}"
    IO.println "RESULT: FAIL (the kernel rejected the proof file)"
    return 1
  | .ok kenv =>
  let mut replayed := 0
  for n in sorted modS.names do
    match kenv.find? n with
    | some _ => replayed := replayed + 1
    | none =>
      let why := match modS.map[n]? with
        | some ci => s!"{kindOf ci}{if ci.isUnsafe then ", unsafe" else ""}{if ci.isPartial then ", partial" else ""}"
        | none => "unknown"
      IO.println s!"not sent to the kernel: {showName n} ({why})"
  IO.println s!"declarations of the proof file accepted by the kernel: {replayed}"
  -- 4. the roots
  let mut rootSet : NameSet := {}
  let mut rootTypes : NameSet := {}
  for r in roots do
    rootSet := rootSet.insert r
    match modC.map[r]?, modS.map[r]?, kenv.find? r with
    | some c, some s0, some s =>
      if !(s matches .thmInfo _) || !(s0 matches .thmInfo _) then
        failures := failures.push s!"root {showName r}: in the proof file it is not a theorem but: {kindOf s}"
      else if c.levelParams != s.levelParams || !(c.type == s.type) then
        failures := failures.push s!"root {showName r}: the statements differ"
      else
        IO.println s!"root {showName r}: same statement"
      rootTypes := rootTypes ++ c.type.getUsedConstantsAsSet
    | none, _, _ => failures := failures.push s!"root {showName r}: missing in the challenge"
    | _, none, _ => failures := failures.push s!"root {showName r}: missing in the proof file"
    | _, _, none => failures := failures.push s!"root {showName r}: not accepted by the kernel"
  IO.println s!"roots: {roots.size}"
  -- 5. the other declarations of the challenge
  let used := closure (fun n => modC.map[n]?) rootTypes
  let mut same := 0
  for n in sorted modC.names do
    if !rootSet.contains n then
      if let some c := modC.map[n]? then
        let tag := if used.contains n then "used by a root statement" else "not used by a root statement"
        if c.isUnsafe || c.isPartial then
          -- the compiler's own copies of recursive definitions; the kernel never sees them
          if used.contains n then
            failures := failures.push s!"a root statement of the challenge uses {showName n}, which is unsafe or partial"
          else
            IO.println s!"challenge declaration {showName n}: not compared (unsafe or partial, {tag})"
        else
        match kenv.find? n with
        | some s =>
          if sameConst c s then
            same := same + 1
            IO.println s!"challenge declaration {showName n}: same in the proof file ({tag})"
          else
            failures := failures.push s!"{kindOf c} {showName n}: differs between the challenge and the proof file"
        | none => failures := failures.push s!"{kindOf c} {showName n}: missing in the proof file"
        if c matches .axiomInfo _ then
          failures := failures.push s!"the challenge declares the axiom {showName n}"
        if (usedBy c).contains `sorryAx then
          failures := failures.push s!"the challenge declaration {showName n} uses sorry"
  IO.println s!"challenge declarations other than roots: {same}"
  -- 6. what the roots depend on inside the proof file was sent to the kernel
  let inProof := closure (fun n => modS.map[n]?) rootSet
  let mut deps := 0
  for n in inProof do
    if modS.map.contains n then
      deps := deps + 1
      if (kenv.find? n).isNone then
        failures := failures.push s!"{showName n}: a root depends on it and it was not sent to the kernel"
  IO.println s!"declarations of the proof file that the roots depend on: {deps}"
  -- 7. axioms
  let find := fun n => kenv.find? n
  let mut allAxioms : NameSet := {}
  for r in roots do
    if (kenv.find? r).isSome then
      let reach := closure find (({} : NameSet).insert r)
      let mut ax : Array Name := #[]
      for n in reach do
        if let some (.axiomInfo _) := find n then ax := ax.push n
      IO.println s!"axioms {showName r}: {(sorted ax).map showName}"
      for a in ax do
        allAxioms := allAxioms.insert a
        if !permitted.contains a then
          failures := failures.push s!"root {showName r}: depends on the axiom {showName a}"
  IO.println s!"all axioms: {(sorted allAxioms.toArray).map showName}"
  -- the self-tests
  if selftest then
    let thmOf : Name → Option TheoremVal := fun n =>
      match modS.map[n]? with
      | some (ConstantInfo.thmInfo v) => some v
      | _ => none
    let thms := roots.filter fun r => (thmOf r).isSome
    match thms[0]? with
    | none => failures := failures.push "self-test: no root theorem"
    | some r =>
      match thmOf r with
      | none => failures := failures.push "self-test: no root theorem"
      | some v =>
        let other := thms.find? fun t =>
          match thmOf t with
          | some w => !(w.type == v.type)
          | none => false
        match other.bind thmOf, other with
        | some w, some t =>
          let tampered := modS.map.insert r (ConstantInfo.thmInfo { v with value := w.value })
          let rejected ← (do let _ ← base.replay tampered; pure false) |>.tryCatch (fun _ => pure true)
          if rejected then
            IO.println s!"self-test: the kernel rejected the proof of {showName t} as a proof of {showName r}"
          else
            failures := failures.push "self-test: the kernel accepted a proof of another statement"
        | _, _ => failures := failures.push "self-test: no second root with another statement"
    -- the forged term
    let baseK := base.toKernelEnv
    let candidates := (List.range 8).map forgedValue
    let acceptedRaw := candidates.any (acceptsFalse baseK)
    let acceptedRebuilt := candidates.any fun v => acceptsFalse baseK ((rbExpr v).run' {})
    if !acceptedRaw then
      failures := failures.push "self-test: the forged term was not accepted as it is, so the test of step 0 tests nothing"
    else if acceptedRebuilt then
      failures := failures.push "self-test: the kernel accepted the forged term after step 0"
    else
      IO.println "self-test: the kernel accepted a forged term as a proof of False as it is, and rejected it after it was built again"
  for f in failures do IO.println s!"FAILURE: {f}"
  if failures.isEmpty then
    IO.println "RESULT: PASS"
    return 0
  else
    IO.println s!"RESULT: FAIL ({failures.size})"
    return 1
