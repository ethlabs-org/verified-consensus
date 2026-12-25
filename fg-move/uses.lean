import Lean
open Lean
/-! usage: lake env lean --run uses.lean <all|types> <out.tsv>. One line per constant of the project: name, module,
kind, internal?, private?, instance?, first line, last line, the project constants that it uses (`types`: only in its
statement, for a theorem). -/
def refs (types : Bool) (ci : ConstantInfo) : NameSet := Id.run do
  let mut s : NameSet := {}
  for n in ci.type.getUsedConstants do s := s.insert n
  if let some v := (match ci with | .thmInfo _ => (if types then none else ci.value? (allowOpaque := true)) | _ => ci.value? (allowOpaque := true)) then for n in v.getUsedConstants do s := s.insert n
  match ci with
  | .inductInfo i => for n in i.ctors do s := s.insert n
  | .ctorInfo c => s := s.insert c.induct
  | .recInfo r => for n in r.all do s := s.insert n
  | _ => pure ()
  return s
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `ConsensusLean},{module := `ConsensusLeanTest},{module := `Solution}] {} (loadExts := true) (level := .private)
  let proj (m : Name) := (`ConsensusLean).isPrefixOf m || (`ConsensusLeanTest).isPrefixOf m || m == `Solution
  let h ← IO.FS.Handle.mk args[1]! .write
  let isProj (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => proj env.header.moduleNames[i.toNat]! | none => false
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if proj mod then
      for ci in data.constants do
        let n := ci.name
        let r := declRangeExt.find? (level := .server) env n
        let (a,b) := match r with | some r => (r.range.pos.line, r.range.endPos.line) | none => (0,0)
        let k := match ci with | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | _ => "quot"
        let inst := if Meta.isInstanceCore env n then "inst" else "-"
        let deps := (refs (args[0]! == "types") ci).toList.filter isProj |>.map toString
        h.putStrLn s!"{n}\t{mod}\t{k}\t{n.isInternalDetail}\t{isPrivateName n}\t{inst}\t{a}\t{b}\t{" ".intercalate deps}"
