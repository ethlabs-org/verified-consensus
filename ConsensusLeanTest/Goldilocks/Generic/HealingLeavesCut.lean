module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HeldSafetyAt

public section

/-! # Cut guard: the generic healing leaves and edges use no Goldilocks AC

`Lemmas/Generic/HealingLeaves`, `Lemmas/Generic/HealingRounds` and `Lemmas/Generic/HealingEdges`
reach AC-generic run modules under an exception (`scripts/boundaries.toml`) whose closure reaches
`Lemmas.AC`, so the import boundaries do not keep Goldilocks content out of the leaves and edges.
This build-time check does: for every constant declared in the module
`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves`, and separately in
`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds`,
`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges` and
`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges` (theorems,
definitions and auxiliary constants alike), it walks the constants of its type and value, and of
the type and value of every constant reached,
with the constructors and the inductive of every inductive, constructor and recursor reached, to a
fixpoint. It does not go past a constant of a package, such as Mathlib, since a package cannot use a
constant of this project. It fails if a reached constant is a Goldilocks-AC constant: one under
`Consensus.Goldilocks.AC` or `Consensus.Goldilocks.AsChainShape`, or whose name contains
`goldilocksNode`, `GoldilocksTrace` or `GoldilocksRun`, outside `allowed`. It also fails on a
reached name that is not in the environment, on a module that declares no theorem, and on an
unused `allowed` entry or one whose own cone holds another Goldilocks-AC constant.

Controls, so that a broken walk cannot pass:
* The walk stopped nowhere early and left out no proof. For every project constant that it reached,
  a second pass collects the constants of its type and value with Lean's own
  `ConstantInfo.getUsedConstantsAsSet`, and each of them must be reached too.
* The environment holds the proofs. Without them, imported theorems are axioms, and this project has
  none, so the guard fails on a project axiom that it reaches.
* The cone of every theorem of the module whose name is not internal (auxiliary and private
  theorems are skipped) must be strictly larger than its cone without theorem values. The one
  exception is `VoteLatencyAt.attests`: it is a field of a structure, so its value adds no project
  constant, and its two cones must differ with the constants below the packages included. The
  guard fails if the exception is not needed.
* The Goldilocks instance `held_atts_safe_at` must reach Goldilocks-AC constants. -/

open Lean Meta

namespace Consensus.Goldilocks.Generic.Test.HealingLeavesCut

/-- A Goldilocks-AC constant. -/
meta def isGoldilocksACConst (n : Name) : Bool :=
  let s := n.toString
  (`Consensus.Goldilocks.AC).isPrefixOf n || (`Consensus.Goldilocks.AsChainShape).isPrefixOf n ||
    (s.splitOn "goldilocksNode").length > 1 ||
    (s.splitOn "GoldilocksTrace").length > 1 || (s.splitOn "GoldilocksRun").length > 1

/-- The constants reached from `root`, each with the constant it was reached from; with
`proofs := false`, the values of theorems are not walked. A constant of a package is reached but
not walked, unless `packages` is set. -/
meta def cone (env : Environment) (root : Name) (proofs := true) (packages := false) :
    Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut todo := #[root]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    unless packages || (env.getModuleIdxFor? c).any fun i =>
      (`ConsensusLean).isPrefixOf env.header.moduleNames[i]! do continue
    let mut next : Array Name := #[]
    if let some ci := env.find? c then
      next := next ++ ci.type.getUsedConstants
      if proofs || !ci.isTheorem then
        if let some v := ci.value? (allowOpaque := true) then next := next ++ v.getUsedConstants
      match ci with
      | .inductInfo i => next := next ++ i.ctors.toArray
      | .ctorInfo i => next := next.push i.induct
      | .recInfo i => next := next.push i.getMajorInduct
      | _ => pure ()
    for d in next do
      unless parent.contains d do
        parent := parent.insert d c
        todo := todo.push d
  return parent

/-- The path from `root` to `n` in a cone. -/
meta partial def path (parent : Std.HashMap Name Name) (root n : Name) : List Name :=
  if n == root then [root] else
    match parent.get? n with
    | some p => path parent root p ++ [n]
    | none => [n]

/-- Makes the project's modules findable by name for `importModules`. `lake build` runs Lean with
`LEAN_PATH`; a bare `lean --setup` run (`scripts/lint-syntax.py`) resolves its imports from the
setup file only, so the search path then gets the project's and its packages' build directories,
relative to the repository root, as `lake env` would set them. -/
meta def ensureSearchPath (mod : Name) : IO Unit := do
  try discard <| findOLean mod
  catch _ =>
    let root ← IO.currentDir
    let mut sp : SearchPath := [root / ".lake" / "build" / "lib" / "lean"]
    let pkgs := root / ".lake" / "packages"
    if ← pkgs.isDir then
      for e in ← pkgs.readDir do sp := sp ++ [e.path / ".lake" / "build" / "lib" / "lean"]
    initSearchPath (← findSysroot) sp

/-- The guard: see the module docstring. -/
meta def check (mod : Name) (allowed : List Name) (control : Name × Name) : MetaM Unit := do
  -- A `module` sees only the exported part of its imports, without theorem values, so the walk
  -- runs in an environment imported at the private level, which has them (as `ConstDump`).
  ensureSearchPath mod
  let env ← importModules #[{ module := mod }, { module := control.1 }] {} (trustLevel := 1024)
    (leakEnv := true)
  let some idx := env.getModuleIdx? mod | throwError "module {mod} is not imported"
  let roots := env.constants.fold (init := #[]) fun acc c _ =>
    if env.getModuleIdxFor? c == some idx then acc.push c else acc
  let theorems := roots.filter fun c => !c.isInternal && (env.find? c).any (·.isTheorem)
  if theorems.isEmpty then throwError "no theorem declared in {mod}"
  let mut used : NameSet := {}
  for t in roots do
    let parent := cone env t
    for (n, _) in parent.toList do
      unless env.contains n do
        throwError "{t}: reached {n}, which is not in the environment: {path parent t n}"
      if isGoldilocksACConst n then
        if allowed.contains n then used := used.insert n
        else throwError "{t} reaches the Goldilocks-AC constant {n}: {path parent t n}"
      let some i := env.getModuleIdxFor? n | continue
      unless env.header.moduleNames[i]!.getRoot == `ConsensusLean do continue
      let some ci := env.find? n | continue
      if let .axiomInfo _ := ci then throwError "control: the proof or value of {n} is not loaded"
      for d in ci.getUsedConstantsAsSet do
        unless parent.contains d do
          throwError "control: the walk from {t} reached {n} but not {d}, which {n} uses"
  for a in allowed do
    unless used.contains a do throwError "allowed entry {a} is reached by no leaf: remove it"
    let parent := cone env a
    for (n, _) in parent.toList do
      if n != a && isGoldilocksACConst n then
        throwError "allowed entry {a} reaches the Goldilocks-AC constant {n}: {path parent a n}"
  unless (cone env control.2).toList.any (isGoldilocksACConst ·.1) do
    throwError "control {control.2} reaches no Goldilocks-AC constant: the walk is broken"
  for t in theorems do
    let grows (packages : Bool) :=
      (cone env t (packages := packages)).size > (cone env t false packages).size
    let field := t == ``Consensus.Goldilocks.Generic.VoteLatencyAt.attests
    if field && grows false then throwError "control: {t} needs no exception: remove it"
    unless grows field do
      throwError "control: the cone of {t} is its cone without theorem values: \
        proofs are not walked"

run_meta do
  -- `AC.gbar g = max g 0` is in `AC` by placement only; the generic statements open it.
  let allowed := [``Consensus.Goldilocks.AC.gbar]
  for mod in [`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves,
      `ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds,
      `ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges,
      `ConsensusLean.Instances.Goldilocks.Lemmas.Generic.ClaimReductionEdges] do
    check mod allowed
      (`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HeldSafetyAt,
        ``Consensus.Goldilocks.Healing.Growing.held_atts_safe_at)

end Consensus.Goldilocks.Generic.Test.HealingLeavesCut

end
