import Lean
open Lean Elab

/-! Elaborate one file as `lean` does, and write its `.olean` even if it has errors, so that the modules that import it can
be checked too. Lean keeps a declaration with a broken proof, with its statement and `sorry`; a declaration with a broken
statement is missing. Errors go to stdout as JSON. Only for scripts/broken-proofs.py, which compiles this file.

Usage: <file> <module> <package> <out.olean> [<option>=<value>]... -/

unsafe def main : List String → IO UInt32
  | file :: module :: package :: out :: options => do
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let mut opts : Options := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
    -- as strings: Lean parses them once the imports are loaded, and only then checks a `weak.` option
    for o in options do
      if let name :: value := o.splitOn "=" then opts := opts.insert name.toName (.ofString ("=".intercalate value))
    let context := Parser.mkInputContext (← IO.FS.readFile file) file
    let setup (header : HeaderSyntax) :
        Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) := return .ok {
      imports := header.imports, isModule := header.isModule, mainModuleName := module.toName, package? := some package, opts }
    let snapshot ← Language.Lean.process setup none { context with }
    let mut broken := false
    for s in (Language.toSnapshotTree snapshot).getAll do
      for m in s.diagnostics.msgLog.toList do
        if m.severity == .error then
          broken := true
          IO.println (← m.toJson).compress
    let some state := Language.Lean.waitForFinalCmdState? snapshot | return 2 -- the imports failed
    writeModule state.env out
    return if broken then 1 else 0
  | _ => return 3
