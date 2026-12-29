import Lean
open Lean Parser

/-! Edits that only pass something on, for a change that a person makes elsewhere (docs/change-a-rule.md, step 3).

The tool reads the compiled library: the declarations from the `.olean` files, and from the `.ilean` files every
resolved reference with its position. It parses the sources with Lean's parser and inserts or removes text at exact
positions, so comments and layout stay. It proves nothing: Lean checks the result. It lists each place that it leaves to a
person. The operations are described in `usage`, at the end. Self-test: scripts/test_refactor.py. -/

namespace Refactor

/-! ## Sources -/

def slice (s : String) (a b : Nat) : String := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩
def startOf (s : Syntax) : Nat := (s.getPos?.map (·.byteIdx)).getD 0
def stopOf (s : Syntax) : Nat := (s.getTailPos?.map (·.byteIdx)).getD 0
/-- The source folder of a library, as in the lakefile. -/
def srcDir (lib : String) : String := if lib == "ConsensusLeanLayers" then "layers/" else ""
def modFile (m : Name) : String := srcDir m.getRoot.toString ++ "/".intercalate (m.components.map toString) ++ ".lean"

/-- One command of a file. -/
structure Cmd where
  stx : Syntax
  /-- The `namespace` and `section` commands around it, outermost first, each as its start. -/
  frames : List Nat
  ns : Name
  opens : List OpenDecl
  deriving Inhabited

def Cmd.start (c : Cmd) : Nat := startOf c.stx
def Cmd.is (c : Cmd) (k : Name) : Bool := c.stx.getKind == k

structure Src where
  file : String
  text : String
  map : FileMap
  cmds : Array Cmd
  deriving Inhabited

/-- Parse all commands; of these, elaborate only what changes parsing or scopes. -/
def parseFile (env : Environment) (file : String) : IO Src := do
  let text ← IO.FS.readFile file
  let ictx := mkInputContext text file
  let (_, st, _) ← parseHeader ictx
  let mut st := st
  let mut cs := Elab.Command.mkState env {} {}
  let mut cmds := #[]
  let mut frames : List Nat := []
  let cctx : Elab.Command.Context :=
    { fileName := file, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  repeat
    let sc := cs.scopes.head!
    let pm := { env := cs.env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls }
    let (stx, st', msgs) := parseCommand ictx pm st {}
    if msgs.hasErrors then
      for m in msgs.toList do IO.eprintln (← m.toString)
      throw <| .userError s!"parse error in {file}"
    st := st'
    if isTerminalCommand stx then break
    if stx.getRange?.isNone then continue
    cmds := cmds.push { stx, frames := frames.reverse, ns := sc.currNamespace, opens := sc.openDecls }
    let k := stx.getKind
    if k == ``Command.namespace || k == ``Command.section then frames := startOf stx :: frames
    if k == ``Command.end then frames := frames.drop (max 1 (stx[1].getArgs.size))
    if [``Command.namespace, ``Command.section, ``Command.end, ``Command.open, ``Command.notation,
        ``Command.mixfix, ``Command.syntax, ``Command.macro, ``Command.set_option].contains k then
      let ((), s) ← EIO.toIO (fun _ => IO.userError s!"{file}: cannot elaborate {stx}")
        ((Elab.Command.elabCommandTopLevel stx).run cctx |>.run cs)
      cs := s
  return { file, text, map := ictx.fileMap, cmds }

def Src.pos (s : Src) (line char : Nat) : Nat := (s.map.lspPosToUtf8Pos ⟨line, char⟩).byteIdx
def Src.line (s : Src) (p : Nat) : Nat := (s.map.toPosition ⟨p⟩).line
def Src.cmdAt? (s : Src) (p : Nat) : Option Cmd := s.cmds.find? fun c => c.start ≤ p && p < stopOf c.stx

/-- `p` without the blanks before it. -/
partial def Src.trim (s : Src) (p : Nat) : Nat :=
  if p > 0 && [" ", "\n"].contains (slice s.text (p - 1) p) then s.trim (p - 1) else p

partial def findKind (stx : Syntax) (ks : List Name) : Option Syntax :=
  if ks.contains stx.getKind then some stx else stx.getArgs.findSome? (findKind · ks)

/-- The identifiers in `stx` with their positions. -/
partial def idents (stx : Syntax) : List (Name × Nat) := match stx with
  | .ident _ _ v _ => [(v.eraseMacroScopes, startOf stx)]
  | .node _ _ as => as.toList.flatMap idents
  | _ => []

/-- The bracketed binders of a declaration's header. -/
def binders (cmd : Syntax) : Array Syntax :=
  match findKind cmd [``Command.declSig, ``Command.optDeclSig] with
  | some sig => sig[0].getArgs
  | none => #[]

/-- The names that the header of a declaration, or a `variable` in its file, binds. -/
def Src.bound (s : Src) (cmd : Cmd) : List Name :=
  let vs := s.cmds.filter (·.is ``Command.variable) |>.flatMap (·.stx[1].getArgs)
  (binders cmd.stx ++ vs).toList.flatMap fun b => (idents b[1]).map (·.1)

/-- The path from the leaf that contains `p` up to the root. -/
partial def leafAt (p : Nat) (stx : Syntax) (up : List Syntax := []) : Option (List Syntax) :=
  if stx.getRange?.isNone || p < startOf stx || stopOf stx ≤ p then none else match stx with
    | .node _ _ as => as.findSome? (leafAt p · (stx :: up))
    | _ => some (stx :: up)

/-! ## Declarations and their uses -/

structure Param where
  name : Name
  bi : BinderInfo
  /-- Its type, in the context of the parameters before it. -/
  type : Expr
  deriving Inhabited

def Param.optional (p : Param) : Bool := p.type.isOptParam || p.type.isAutoParam

/-- All parameters of a type, and what remains. -/
partial def paramsOf (t : Expr) (acc : Array Param := #[]) : Array Param × Expr := match t with
  | .forallE n d b bi => paramsOf b (acc.push ⟨n.eraseMacroScopes, bi, d⟩)
  | .mdata _ e => paramsOf e acc
  | e => (acc, e)

/-- The indices of the explicit parameters. -/
def explicit (ps : Array Param) : List Nat := (List.range ps.size).filter (ps[·]!.bi.isExplicit)

/-- One use of the declaration `name` in the text. -/
structure Use where
  name : Name
  src : Src
  cmd : Cmd
  start : Nat
  stop : Nat
  /-- The declaration that contains the use. -/
  user : Name
  deriving Inhabited

structure Edit where
  start : Nat
  stop : Nat
  text : String

/-- The library, and what an operation has decided so far. -/
structure Work where
  env : Environment
  /-- The module of each declaration of the library, and where it is. -/
  decls : NameMap (Name × Lsp.DeclInfo)
  refs : Std.HashMap Name (Array (Name × Lsp.RefInfo.Location))
  srcs : IO.Ref (NameMap Src)
  edits : IO.Ref (Std.HashMap String (Array Edit))
  edited : IO.Ref NameSet
  left : IO.Ref (Std.TreeMap String (Array (Name × String)))
  /-- Why nothing may be written. -/
  refused : IO.Ref (Array String)

def oleanDir : System.FilePath := ".lake/build/lib/lean"

/-- Load the library `lib`: every module with a source file in the folder of that name. -/
def load (lib : String) : IO Work := do
  initSearchPath (← findSysroot)
  let files := (← System.FilePath.walkDir (srcDir lib ++ lib)).map toString |>.filter (·.endsWith ".lean") |>.qsort (· < ·)
  let mods := files.map fun f => ((((f.drop (srcDir lib).length).toString.dropEnd 5).toString.replace "/" ".")).toName
  let fresh ← IO.Process.output { cmd := "lake", args := #["build", "--no-build", lib] }
  let built ← mods.allM fun m => (modToFilePath oleanDir m "olean").pathExists
  unless fresh.exitCode == 0 && built do
    throw <| .userError s!"{lib} is not built from the present sources: run `LAKE_RESTORE_ARTIFACTS=true lake build {lib}`"
  let env ← importModules (mods.map fun m => { module := m }) {} (leakEnv := true) (loadExts := true)
  let tasks ← mods.mapM fun m => return (m, ← IO.asTask do Server.Ilean.load (modToFilePath oleanDir m "ilean"))
  let mut decls := {}
  let mut refs : Std.HashMap Name (Array (Name × Lsp.RefInfo.Location)) := {}
  for (m, t) in tasks do
    let il ← IO.ofExcept t.get
    let ds : Std.TreeMap String Lsp.DeclInfo := il.decls
    for (n, d) in ds do decls := decls.insert n.toName (m, d)
    for (id, info) in il.references do
      if let .const _ n := id then
        refs := refs.alter n.toName fun o => some (o.getD #[] ++ info.usages.map (m, ·))
  return { env, decls, refs, srcs := ← IO.mkRef {}, edits := ← IO.mkRef {}, edited := ← IO.mkRef {}, left := ← IO.mkRef {},
           refused := ← IO.mkRef #[] }

variable (w : Work)

def Work.type (n : Name) : IO Expr := do
  let some ci := w.env.find? n | throw <| .userError s!"no declaration {n}"
  return ci.type

def Work.params (n : Name) : IO (Array Param) := return (paramsOf (← w.type n)).1

def Work.value? (n : Name) : Option Expr := (w.env.find? n).bind (·.value? (allowOpaque := true))
def Work.isTheorem (n : Name) : Bool := (w.env.find? n).any (· matches .thmInfo _)

def Work.src (m : Name) : IO Src := do
  if let some s := (← w.srcs.get).find? m then return s
  let s ← parseFile w.env (modFile m)
  w.srcs.modify (·.insert m s)
  return s

/-- The source of a declaration of the library, and the position of its name. -/
def Work.decl? (n : Name) : IO (Option (Src × Cmd × Nat)) := do
  let some (m, d) := w.decls.find? n | return none
  let s ← w.src m
  let p := s.pos d.selectionRange.start.line d.selectionRange.start.character
  return (s.cmdAt? p).map (s, ·, p)

/-- The uses of `n` in the text, without `open`. -/
def Work.uses (n : Name) : IO (Array Use) := do
  let mut r := #[]
  for (m, u) in w.refs.getD n #[] do
    let s ← w.src m
    let p := s.pos u.startPosLine u.startPosCharacter
    let some cmd := s.cmdAt? p | continue
    unless cmd.is ``Command.open do
      r := r.push { name := n, src := s, cmd, start := p, stop := s.pos u.endPosLine u.endPosCharacter,
                    user := (u.parentDecl?.map (·.toName)).getD .anonymous }
  return r

def Work.edit (s : Src) (start stop : Nat) (text : String) : IO Unit :=
  w.edits.modify (·.alter s.file fun o => some ((o.getD #[]).push { start, stop, text }))

def Work.insert (s : Src) (p : Nat) (text : String) : IO Unit := w.edit s p p text
def Work.mark (n : Name) : IO Unit := unless n.isAnonymous do w.edited.modify (·.insert n)

def Work.leave (why : String) (n : Name) (file : String) (line : Nat) (note := "") : IO Unit :=
  let x := (n, s!"{file}:{line}: {privateToUserName n} {note}")
  w.left.modify (·.alter why fun o => let xs := o.getD #[]; some (if xs.contains x then xs else xs.push x))

def Work.leaveUse (why : String) (u : Use) (note := "") : IO Unit :=
  w.leave why u.user u.src.file (u.src.line u.start) s!"({u.name}{note})"

def Work.leaveDecl (why : String) (n : Name) (note := "") : IO Unit := do
  let some (m, d) := w.decls.find? n | return
  w.leave why n (modFile m) (d.selectionRange.start.line + 1) note

def Work.refuse (why : String) : IO Unit :=
  w.refused.modify fun l => if l.contains why then l else l.push why

/-- Refuse a new name that this command, or a `variable` of its file, uses already: one of the two would capture the other. -/
def Work.checkFree (s : Src) (cmd : Cmd) (name : String) : IO Unit := do
  let taken (stx : Syntax) := (idents stx).find? (·.1.getRoot == name.toName)
  let vars := s.cmds.filter (·.is ``Command.variable) |>.flatMap (·.stx[1].getArgs) |>.map (·[1])
  if let some (_, p) := (#[cmd.stx] ++ vars).findSome? taken then w.refuse s!"{s.file}:{s.line p}: the name `{name}` is in use here"

/-- Refuse to edit at a use that does not name the declaration in the text, such as a notation. -/
def Use.check (u : Use) : IO Unit := do
  let t := slice u.src.text u.start u.stop
  let last := (privateToUserName u.name).getString!
  unless t.endsWith last || last.isPrefixOf ((t.splitOn ".").getLast!) do
    throw <| .userError s!"{u.src.file}:{u.src.line u.start} uses {u.name} without naming it"

/-- How a use applies its declaration: the application, if any, and the explicit parameters in the order of its
positional arguments. Those given by name are missing from the order. So is `x` in `x.f a`: it takes the first explicit
parameter whose type belongs to the namespace of `f`. -/
structure Site where
  app? : Option Syntax
  order : List Nat
  self? : Option Nat
  /-- The order is another one: after `@`, or with `..`. -/
  unclear : Bool := false

def Use.site (u : Use) (ps : Array Param) : Site := Id.run do
  let expl := explicit ps
  let some (l :: up) := leafAt u.start u.cmd.stx | return { app? := none, order := expl, self? := none, unclear := true }
  let user := privateToUserName u.name
  let proj := (up.find? (·.getKind != nullKind)).filter fun x => x.getKind == ``Term.proj && startOf x != u.start
  let start := startOf (proj.getD l)
  let dotted := proj.isSome || !(slice u.src.text (startOf l) u.stop).toName.isSuffixOf user
  let self? := if !dotted then none else expl.find? fun i => ps[i]!.type.getAppFn.constName? == some user.getPrefix
  let app? := up.find? fun x => x.getKind == ``Term.app && startOf x[0] == start && stopOf x[0] == u.stop
  let args := (app?.map (·[1].getArgs)).getD #[]
  let names := (args.filter (·.getKind == ``Term.namedArgument)).map (·[1].getId)
  let named := (List.range ps.size).filter fun i => names.contains ps[i]!.name
  let order := expl.filter fun i => some i != self? && !named.contains i
  let unclear := slice u.src.text (start - 1) start == "@" || args.any (·.getKind == ``Term.ellipsis)
  return { app?, order, self?, unclear }

def Site.args (s : Site) : Array Syntax := match s.app? with
  | some x => x[1].getArgs.filter (·.getKind != ``Term.namedArgument)
  | none => #[]

/-! ## Writing -/

/-- Does a string in `stx` go over several lines? -/
partial def longString (text : String) (stx : Syntax) : Bool :=
  ([strLitKind, interpolatedStrKind].contains stx.getKind && (slice text (startOf stx) (stopOf stx)).contains '\n') ||
    stx.getArgs.any (longString text)

/-- Break the lines over 100 columns that an edit made long, at the last space before column 100, but never at or after the
start of a comment, a string or a quoted name on that line. -/
def rewrap (old new : String) : String := Id.run do
  let had : Std.HashSet String := Std.HashSet.ofList (old.splitOn "\n")
  let mut out : Array String := #[]
  let mut todo := new.splitOn "\n"
  while !todo.isEmpty do
    let l := todo.head!
    todo := todo.tail
    if l.length ≤ 100 || had.contains l then out := out.push l; continue
    let cs := l.toList.toArray
    -- after a bullet the tactic block starts at the text, not at the bullet
    let ind := (l.toList.takeWhile fun c => c == ' ' || c == '·').length
    let mut depth := 0
    let mut best : Option (Nat × Nat) := none
    for i in [ind:cs.size] do
      let c := cs[i]!
      if c == '"' || c == '«' || [['-', '-'], ['/', '-'], ['-', '/']].contains (cs.toList.drop i |>.take 2) then break
      if "([{⟨".contains c then depth := depth + 1
      if ")]}⟩".contains c then depth := depth - 1
      if c == ' ' && i ≤ 100 && i > ind + 20 && best.all (fun (d, _) => depth ≤ d) then best := some (depth, i)
    let some (_, i) := best | out := out.push l; continue
    let decl := ["theorem", "private theorem", "lemma", "def", "noncomputable def", "abbrev", "structure"].any
      ((l.drop ind).toString.startsWith ·)
    -- a line of binders goes on at the same column, everything else further in
    let extra := if decl then 4 else if ind == 4 && "([{".contains cs[ind]! && "([{".contains cs[i+1]! then 0 else 2
    out := out.push (String.ofList (cs.toList.take i))
    todo := (String.ofList (List.replicate (ind + extra) ' ') ++ String.ofList (cs.toList.drop (i + 1))) :: todo
  return "\n".intercalate out.toList

/-- The text of a file after its edits. An edit inside a deletion goes with it; any other overlap is refused. -/
def Work.apply (s : Src) (es : Array Edit) : IO String := do
  let sorted := es.toList.mergeSort fun a b => a.start < b.start || (a.start == b.start && a.stop ≤ b.stop)
  let mut out := ""
  let mut p := 0
  for e in sorted do
    let inside (d : Edit) := d.start ≤ e.start && e.stop ≤ d.stop && d.stop - d.start > e.stop - e.start
    if e.text.isEmpty && sorted.any fun d => d.text.isEmpty && inside d then continue
    if e.text.isEmpty && e.stop ≤ p && sorted.any (fun d => d.text.isEmpty && d.start == e.start && d.stop == e.stop) then
      continue -- the same deletion twice
    if e.start < p then w.refuse s!"{s.file}:{s.line e.start}: two edits overlap"; continue
    out := out ++ slice s.text p e.start ++ e.text
    p := e.stop
  let new := out ++ slice s.text p s.text.utf8ByteSize
  return if s.cmds.any fun c => longString s.text c.stx then new else rewrap s.text new

/-- Write the files, each to a new one next to it first. If that fails, put back what was replaced. This does not help if the
tool is interrupted, or if putting back fails too. -/
def writeAll (files : Array (Src × String)) : IO Unit := do
  let new (s : Src) := s.file ++ ".refactor-new"
  let staged ← IO.mkRef #[]
  let replaced ← IO.mkRef #[]
  try
    for (s, text) in files do
      if (← IO.FS.readFile s.file) != s.text then throw <| .userError s!"{s.file} has changed since the tool read it"
      if ← System.FilePath.pathExists (new s) then throw <| .userError s!"{new s} exists"
      staged.modify (·.push s)
      IO.FS.writeFile (new s) text
    for s in ← staged.get do
      IO.FS.rename (new s) s.file
      replaced.modify (·.push s)
  catch e =>
    let bad ← IO.mkRef #[]
    for s in ← replaced.get do
      try IO.FS.writeFile s.file s.text catch _ => bad.modify (·.push s.file)
    for s in ← staged.get do
      try if ← System.FilePath.pathExists (new s) then IO.FS.removeFile (new s) catch _ => bad.modify (·.push (new s))
    let bad ← bad.get
    throw <| .userError <| if bad.isEmpty then s!"nothing is edited: {e}" else s!"{e}; restore or remove by hand: {bad}"

/-- Say what is edited, in which files, and what is left; then write, unless something is refused. -/
def Work.finish (dry : Bool) : IO Unit := do
  let edits ← w.edits.get
  let mut files := #[]
  for (_, s) in ← w.srcs.get do
    if let some es := edits[s.file]? then files := files.push (s, ← w.apply s es)
  for (why, ls) in ← w.left.get do
    IO.println s!"{why} ({(ls.foldl (fun s (n, _) => s.insert n) ({} : NameSet)).size} declarations):"
    for (_, l) in ls do IO.println s!"  {l}"
    IO.println ""
  let refused ← w.refused.get
  unless refused.isEmpty do
    IO.println "refused:"
    for l in refused do IO.println s!"  {l}"
    throw <| .userError "nothing is edited: see `refused`"
  unless dry do writeAll files
  IO.println s!"{if dry then "would edit" else "edited"} {(← w.edited.get).size} declarations in {files.size} files:"
  for (s, _) in files do IO.println s!"  {s.file}"

/-- `text` as one argument: in parentheses, unless Lean reads it as one between two others. -/
def Work.arg (text : String) : IO String := do
  let stx ← IO.ofExcept (runParserCategory w.env `term s!"f {text} f")
  return if stx.getKind == ``Term.app && startOf stx[0] == 0 && stopOf stx[0] == 1 && stx[1].getArgs.size == 2 then text
    else s!"({text})"

/-! ## A structure or definition gets a parameter -/

inductive Kind
  /-- Its uses name the parameter. -/
  | explicit
  /-- It has the parameter as an implicit variable. -/
  | implicit

/-- Insert `variable {name : type}` for these commands of one file: in the innermost section that contains them all and where
the type makes sense, before the first command that needs it; otherwise once in each inner section. -/
def Work.addVariable (s : Src) (cmds : Array Cmd) (name type : String) : IO Unit := do
  let names := (idents (← IO.ofExcept (runParserCategory w.env `term type))).map (·.1)
  let mut todo := [(0, cmds.toList)]
  while !todo.isEmpty do
    let (depth, cs) := todo.head!
    todo := todo.tail
    let some first := (cs.toArray.qsort (·.start < ·.start))[0]? | continue
    let mut depth := depth
    while depth < first.frames.length && cs.all (·.frames.take (depth + 1) == first.frames.take (depth + 1)) do
      depth := depth + 1
    let at_ := (first.frames.drop depth).head?.getD first.start
    let here := (s.cmdAt? at_).getD first
    let known (x : Name) := !(ResolveName.resolveGlobalName w.env {} here.ns here.opens x).isEmpty ||
      s.cmds.any fun c => c.start < at_ && c.is ``Command.variable && c.frames.isPrefixOf here.frames &&
        c.stx[1].getArgs.any fun b => (idents b[1]).any (·.1 == x.getRoot)
    if depth < first.frames.length && !names.all known then
      for k in (cs.map (·.frames[depth]?)).eraseDups do
        todo := todo ++ [(depth + 1, cs.filter (·.frames[depth]? == k))]
    else
      let blank := if first.is ``Command.variable && at_ == first.start then "" else "\n"
      w.insert s at_ s!"variable \{{name} : {type}}\n{blank}"

/-- Where a structure or definition gets its new parameter: after how many of its explicit parameters, and the position in
its header. That is after the parameter `after`, or else before the optional ones at the end. -/
def Work.slot (n : Name) (after : Option Name) : IO (Nat × Nat) := do
  let some (s, cmd, _) ← w.decl? n | throw (IO.userError s!"no source for {n}")
  let ps : Array Param := (← w.params n).filter (·.bi.isExplicit)
  let bs : Array Syntax := (binders cmd.stx).filter (·.getKind == ``Term.explicitBinder)
  let last (b : Syntax) : Name := (b[1].getArgs.back?.map Syntax.getId).getD Name.anonymous
  let place? : Option Syntax := match after with
    | some x => bs.find? fun (b : Syntax) => last b == x
    | none => bs.reverse.find? fun (b : Syntax) => b[3].getNumArgs == 0
  if let some b := place? then
    let at_ : List Nat := (List.range ps.size).filter fun i => ps[i]!.name == last b
    if at_.length != 1 then
      throw (IO.userError s!"{n}: the parameter goes after `{last b}`, which does not name one explicit parameter: name it first")
    return (at_.head! + 1, stopOf b)
  if let some x := after then
    throw (IO.userError s!"{n}: `{x}` does not end an explicit binder of the header: choose another, or split the binder")
  let some id := findKind cmd.stx [``Command.declId] | throw (IO.userError s!"{n}: no header")
  -- those before the header come from `variable`
  let vs : Array Syntax := (s.cmds.filter (·.is ``Command.variable)).flatMap fun (c : Cmd) => c.stx[1].getArgs
  let names : List Name := vs.toList.flatMap fun (b : Syntax) => (idents b[1]).map (·.1)
  return ((ps.toList.takeWhile fun (p : Param) => names.contains p.name).length, stopOf id)

/-- `targets`: the structures or definitions, each with the binder that the parameter goes after. `values`: what to write in
declarations that supply a target instead of taking it. -/
def param (targets : List (Name × Option Name)) (name type : String) (values : NameMap String) : IO Unit := do
  -- 1. The declarations that carry the parameter: a fixed point over the compiled declarations.
  let constants : List (Name × ConstantInfo × NameSet) := w.decls.toList.filterMap fun (n, _) => (w.env.find? n).map fun ci =>
    let es : List Expr := match ci with
      | .inductInfo i => ci.type :: (i.ctors.filterMap w.env.find?).map (·.type)
      | .defnInfo d => [ci.type, d.value]
      | _ => [ci.type]
    (n, ci, es.foldl (fun s e => s.append e.getUsedConstantsAsSet) ({} : NameSet))
  let mut kinds : NameMap Kind := {}
  for (t, _) in targets do kinds := kinds.insert t .explicit
  let mentions (kinds : NameMap Kind) (c : Name) := kinds.find? c matches some .explicit
  let takes (kinds : NameMap Kind) (t : Expr) := (paramsOf t).1.any fun p =>
    p.type.getUsedConstantsAsSet.any (mentions kinds)
  -- definitions first: whether a theorem takes or supplies the parameter depends on all of them
  repeat
    let now := kinds
    for (n, ci, us) in constants do
      if w.isTheorem n || kinds.contains n || values.contains n || !us.any (mentions now) then continue
      kinds := kinds.insert n <|
        if takes now ci.type then .implicit else .explicit
    if kinds.size == now.size then break
  let definitions := kinds
  let mut suppliers : NameSet := {}
  for (n, ci, us) in constants do
    if !w.isTheorem n || values.contains n || !us.any (mentions definitions) then continue
    -- an equivalence about the definitions themselves takes it too; other conclusions supply it
    if takes definitions ci.type || ci.type.getForallBody.isAppOf ``Iff then kinds := kinds.insert n .implicit
    else suppliers := suppliers.insert n
  -- 2. Uses: `P x y` becomes `P x y new`.
  let mut variables : NameMap (Src × Array Cmd) := {}
  let need (vs : NameMap (Src × Array Cmd)) (s : Src) (c : Cmd) :=
    vs.insert (.mkSimple s.file) (s, ((vs.find? (.mkSimple s.file)).map (·.2)).getD #[] |>.push c)
  for (n, k) in definitions do
    let .explicit := k | continue
    let ps ← w.params n
    let (k, header) ← w.slot n ((targets.find? (·.1 == n)).bind (·.2))
    let before := (explicit ps).take k
    if let some (s, _) ← w.decl? n then w.insert s header s!" ({name} : {type})"
    for u in ← w.uses n do
      let isVar := u.cmd.is ``Command.variable
      let value? := values.find? u.user
      unless isVar || kinds.contains u.user || value?.isSome do
        w.leaveUse (if suppliers.contains u.user then "supplies it: choose a value (--value)"
          else "uses it only in the proof: choose a value (--value)") u
        continue
      u.check
      let site := u.site ps
      if site.unclear then w.leaveUse "arguments in an unclear order: place the argument" u; continue
      -- the argument goes after the positional ones for the parameters before it
      let place? := match (site.order.filter before.contains).length with
        | 0 => some u.stop
        | j + 1 => site.args[j]?.map stopOf
      let some p := place? | w.leaveUse "partial application: place the argument" u; continue
      if value?.isNone then w.checkFree u.src u.cmd name
      w.insert u.src p (" " ++ (← match value? with | some t => w.arg t | none => pure name))
      if value?.isSome then w.mark u.user
      if isVar then variables := need variables u.src u.cmd
  -- 3. What takes the parameter without naming it in its header gets a variable.
  for (n, k) in kinds do
    let some (s, cmd, _) ← w.decl? n | continue
    w.mark n
    w.checkFree s cmd name
    if k matches .implicit then variables := need variables s cmd
  for (_, s, cs) in variables do w.addVariable s cs name type
  -- 4. What needs a person although no text is missing.
  for (n, _) in w.decls do
    let some v := w.value? n | continue
    let us := v.getUsedConstantsAsSet
    let reads := us.toList.filter fun c => targets.any (·.1 == c.getPrefix) && w.env.isProjectionFn c
    unless reads.isEmpty do w.leaveDecl "reads a field: check the meaning" n (toString reads)
    if kinds.contains n && us.any fun c => values.contains c || suppliers.contains c then
      w.leaveDecl "takes the parameter, and also gets one with a chosen value: is it the same?" n
    if targets.any fun (t, _) => us.contains (t ++ `mk) then w.leaveDecl "builds the structure: check the fields" n

/-! ## A theorem gets a premise, passed on through its callers -/

/-- Run `x` with names as a reader of the file sees them at the command. -/
def Work.runMeta (cmd : Cmd) (x : MetaM α) : IO α := do
  let options := ({} : Options).set `pp.unicode.fun true |>.set `pp.proofs true
  let ctx := { fileName := "", fileMap := default, currNamespace := cmd.ns, openDecls := cmd.opens, options, maxHeartbeats := 0 }
  Prod.fst <$> (x.run').toIO ctx { env := w.env }

/-- Elaborate `text`: as a term of this type, or as a type. -/
def elab? (env : Environment) (text : String) (type? : Option Expr) : MetaM Expr := do
  let stx ← ofExcept (runParserCategory env `term text)
  let e ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
    let e ← match type? with
      | some t => Elab.Term.elabTermEnsuringType stx t
      | none => Elab.Term.elabType stx
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if e.hasSorry then throwError "it contains `sorry`"
  if e.hasMVar then throwError "does not elaborate fully: {e}"
  return e

/-- Insert `ins` right after the use, with parentheses where a bare name was an argument. -/
def Work.insertArg (u : Use) (ins : String) : IO Unit := do
  let some (l :: up) := leafAt u.start u.cmd.stx | return
  let some x := up.find? (·.getKind != nullKind) | return
  let a := startOf l
  let isFn := x.getKind == ``Term.app && startOf x[0] == a && stopOf l == u.stop
  let tight := [``Term.app, ``Term.proj, ``Term.explicit, ``Term.arrow, `«term_▸_», ``Term.pipeProj].contains x.getKind
  if isFn || (!tight && stopOf l == u.stop) || (x.getKind == ``Term.proj && a != startOf x) then w.insert u.src u.stop ins
  else w.insert u.src a "("; w.insert u.src u.stop (ins ++ ")")

def Work.isModule (m : Name) : Bool := (w.env.getModuleIdx? m).any (w.env.header.moduleData[·]!.isModule)

/-- The modules of the library that the module `m` cannot see, although `e` uses them: in a proof, or in a statement. -/
def Work.unseen (m : Name) (inProof : Bool) (e : Expr) : List Name := Id.run do
  let header := w.env.header
  let imports (m : Name) (all : Bool) := match w.env.getModuleIdx? m with
    | some i => header.moduleData[i]!.imports.toList.filterMap fun (x : Import) =>
      if x.isExported || all then some x.module else none
    | none => []
  let mut seen : NameSet := NameSet.insert {} m
  let mut todo := imports m (inProof || !w.isModule m)
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail
    unless seen.contains x do
      seen := seen.insert x
      todo := imports x false ++ todo
  let used := e.getUsedConstants.toList.filterMap fun c => (w.decls.find? c).map (·.1)
  return used.eraseDups.filter (!seen.contains ·)

/-- Import what `e` uses and the file of the module `m` cannot see. `done` holds the imports that are there already. -/
def Work.needs (done : NameSet) (s : Src) (m : Name) (inProof : Bool) (e : Expr) : IO NameSet := do
  let mut done := done
  for x in w.unseen m inProof e do
    if done.contains (m ++ x) then continue
    done := done.insert (m ++ x)
    let word := if inProof || !w.isModule m then "import " else "public import "
    let before (word : String) := ((s.text.splitOn s!"\n{word}").head!).utf8ByteSize
    let p := if before word < s.text.utf8ByteSize then before word else before "public import "
    w.insert s (p + 1) s!"{word}{x}\n"
  return done

/-- A premise of one declaration. -/
structure Prem where
  /-- The premise as a function of the first `arity` parameters. -/
  fn : Expr
  arity : Nat
  /-- The parameters that it is about. It is passed on only where these are parameters of the caller too. -/
  subjects : List Nat
  deriving Inhabited

/-- `y` as a premise over the parameters `xs`. -/
def Prem.of (xs : Array Expr) (y : Expr) (subjects : List Nat) : MetaM Prem := do
  let arity := (xs.toList.zipIdx.map fun (x, i) => if y.containsFVar x.fvarId! then i + 1 else 0).foldl max 0
  return { fn := ← Meta.mkLambdaFVars (xs.extract 0 arity) y, arity, subjects }

/-- What a caller can give for the premise: a term, a premise of its own, or nothing. -/
inductive Has | term (text : String) | instance_ (e : Expr) | own (p : Prem) | nothing (goal : String)

/-- `targets`: the theorems that need the premise themselves, each with its form of it. With the name `[]` it is an instance
premise, which Lean finds at each use, so that nothing is written there.
`common`: what to write where the premise is about a particular object, if Lean accepts it there.
`values`: the same for one caller, unchecked. -/
def premise (name : String) (targets : List (Name × String)) (common : Option String) (values : NameMap String) : IO Unit := do
  let inst := name == "[]"
  let mut prems : NameMap Prem := {}
  let mut texts : NameMap String := {}
  for (target, type) in targets do
    let some (_, cmd, _) ← w.decl? target | throw <| .userError s!"no source for {target}"
    let names := (idents (← IO.ofExcept (runParserCategory w.env `term type))).map (·.1.getRoot)
    let subjects := ((← w.params target).toList.zipIdx.filter (names.contains ·.1.name)).map (·.2)
    let prem ← w.runMeta cmd <| Meta.forallTelescope (← w.type target) fun xs _ => do Prem.of xs (← elab? w.env type none) subjects
    prems := prems.insert target prem
    texts := texts.insert target type
  let mut todo := targets.map (·.1)
  let mut inProofs : Array (Src × Name × Expr) := #[]
  while !todo.isEmpty do
    let d := todo.head!
    todo := todo.tail
    let pr := (prems.find? d).get!
    let mut callers : NameMap (Array Use) := {}
    for u in ← w.uses d do
      if u.user != d then callers := callers.insert u.user ((callers.getD u.user #[]).push u)
    for (c, us) in callers do
      let u := us[0]!
      let some v := w.value? c | w.leaveUse "no proof term here: decide" u; continue
      -- a premise can only be about parameters before the colon
      let bound := u.src.bound u.cmd
      let late := (← w.params c).toList.zipIdx.filterMap fun (p, i) =>
        if p.bi.isInstImplicit || bound.contains p.name then none else some i
      let found : Array Has ← w.runMeta u.cmd do
        let n := (← Meta.forallTelescope (← w.type c) fun xs _ => pure xs.size)
        Meta.lambdaBoundedTelescope v n fun xs body => do
          -- Lean stores the proofs inside a definition as theorems of their own
          let stored (e : Expr) := match e with
            | .const p us => if (privateToUserName p).isInternalDetail && w.isTheorem p then
                (w.value? p).map (·.instantiateLevelParams (w.env.find? p).get!.levelParams us) else none
            | _ => none
          let body ← Core.betaReduce (body.replace stored)
          let acc ← IO.mkRef (#[] : Array Has)
          -- the statement can need an instance too
          let statement ← if inst then Meta.instantiateForall (← w.type c) xs else pure (mkConst ``True)
          for e in [body, statement] do Meta.forEachExpr e fun e => do
            if !e.getAppFn.isConstOf d || e.getAppNumArgs < pr.arity then return
            let y := (pr.fn.beta (e.getAppArgs.extract 0 pr.arity)).headBeta
            if inst then if let some i ← Meta.synthInstance? y then acc.modify (·.push (.instance_ i)); return
            for ld in ← getLCtx do
              if ld.isImplementationDetail || ld.userName.hasMacroScopes || ld.userName.isAnonymous then continue
              if ← Meta.withReducible (Meta.isDefEq ld.type y) then
                acc.modify (·.push (.term ld.userName.toString)); return
            let subjects := pr.subjects.map fun i => xs.idxOf? e.getAppArgs[i]!
            let own ← Prem.of xs y (subjects.filterMap id)
            let early := !late.any (xs[·]?.any (y.containsFVar ·.fvarId!))
            -- an instance is passed on for anything made from parameters, such as `P.fg`
            if (inst || subjects.all (·.isSome)) && !own.fn.hasFVar && early then acc.modify (·.push (.own own)); return
            let fits (t : String) : MetaM Bool := try discard <| elab? w.env t y; return true catch _ => return false
            if let some t := values.find? c then acc.modify (·.push (.term s!"({t})")); return
            if let some t := common then if ← fits t then acc.modify (·.push (.term s!"({t})")); return
            let goal := (← Meta.ppExpr y).pretty 1000
            acc.modify (·.push (.nothing goal))
          acc.get
      if let some (.nothing g) := found.find? (· matches .nothing _) then
        w.leaveUse "about a particular object: prove it, then --value" u s!", {g}"; continue
      if let some (m, _) := w.decls.find? c then for h in found do
        if let .instance_ i := h then inProofs := inProofs.push (u.src, m, i)
      let terms := found.filterMap fun | .term h => some h | _ => none
      let owns := found.filterMap fun | .own p => some p | _ => none
      let old? := (prems.find? c).map (·.fn)
      let same := terms.all (· == terms[0]!) && owns.all (·.fn == old?.getD owns[0]!.fn)
      if found.isEmpty || !same || (!terms.isEmpty && !owns.isEmpty) then
        w.leaveUse "needs it for several objects, or not in the proof term: decide" u; continue
      if let some own := owns[0]? then if old?.isNone then
        unless inst || w.isTheorem c do w.leaveUse "a definition needs it: decide" u; continue
        let text ← w.runMeta u.cmd do Meta.forallTelescope (← w.type c) fun xs _ => do
          return (← Meta.ppExpr (own.fn.beta (xs.extract 0 own.arity)).headBeta).pretty 1000
        prems := prems.insert c own
        texts := texts.insert c text
        todo := todo ++ [c]
      if inst then continue
      w.mark c
      for u in us do
        u.check
        w.insertArg u s!" ({name} := {terms[0]?.getD name})"
  let mut imports : NameSet := {}
  for (n, t) in texts do
    let some (s, cmd, _) ← w.decl? n | continue
    let some (m, _) := w.decls.find? n | continue
    unless inst do w.checkFree s cmd name
    if (← w.params n).any (·.name == name.toName) then w.refuse s!"{privateToUserName n} already has a parameter `{name}`"
    imports ← w.needs imports s m false (prems.find? n).get!.fn
    -- an instance goes right after what it is about, a named premise to the end
    let about := (idents (← IO.ofExcept (runParserCategory w.env `term t))).map (·.1.getRoot)
    let place? := (binders cmd.stx).reverse.find? fun b => !inst || (idents b[1]).any (about.contains ·.1)
    let some b := place? <|> findKind cmd.stx [``Command.declId] | continue
    w.mark n
    w.insert s (stopOf b) (if inst then s!" [{t}]" else s!" ({name} : {t})")
  for (s, m, e) in inProofs do imports ← w.needs imports s m true e

/-! ## Parameters go, with those of declarations that only passed them on -/

abbrev Gone := NameMap (Std.HashSet Nat)
def Gone.add (g : Gone) (n : Name) (i : Nat) : Gone := g.insert n ((g.getD n {}).insert i)

/-- The parameter `i` of `n` goes, also from the constants that Lean makes for a structure `n`. -/
def Work.lose (g : Gone) (n : Name) (i : Nat) : Gone := Id.run do
  let some (.inductInfo ci) := w.env.find? n | return g.add n i
  let fields := (getStructureFields w.env n).toList.map (n ++ ·)
  return (n :: ci.ctors ++ fields ++ [`rec, `recOn, `casesOn].map (n ++ ·)).foldl (·.add · i) g

/-- Replace every dropped argument by a constant. With `haves`, a local fact that nothing uses any more goes too. Proof terms
share subterms, so the walk remembers its results. -/
partial def blank (gone : Gone) (haves : Bool) (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if !e.hasLooseBVars then return e -- parameters and local facts are loose variables here, so there is nothing to see
  if let some r := (← get)[e]? then return r
  let go := blank gone haves
  let nothing := Expr.const `dropped []
  let r ← match e with
    | .app .. =>
      let f := e.getAppFn
      let is := match f with | .const c _ => gone.getD c {} | _ => {}
      let f' ← if f.isConst then pure f else go f
      let as ← e.getAppArgs.mapIdxM fun i a => if is.contains i then pure nothing else go a
      pure (mkAppN f' (if haves && f'.isLambda && !f'.bindingBody!.hasLooseBVar 0 then as.set! 0 nothing else as))
    | .lam n t b bi => return .lam n (← go t) (← go b) bi
    | .forallE n t b bi => return .forallE n (← go t) (← go b) bi
    | .letE n t v b nd =>
      let b ← go b
      return .letE n (← go t) (← if haves && !b.hasLooseBVar 0 then pure nothing else go v) b nd
    | .mdata m e => return .mdata m (← go e)
    | .proj s i e => return .proj s i (← go e)
    | e => pure e
  modify (·.insert e r)
  return r

/-- The local facts of a proof that only fed dropped arguments. -/
partial def idle (gone : Gone) (e : Expr) : StateM (Std.HashSet Expr × Std.HashMap Expr Expr × Array Name) Unit := do
  if (← get).1.contains e then return
  modify fun (s, r) => (s.insert e, r)
  let fact (n : Name) (b : Expr) := do
    if b.hasLooseBVar 0 && !n.hasMacroScopes then
      let (s, m, r) ← get
      let (b', m) := (blank gone true b).run m
      set (s, m, if b'.hasLooseBVar 0 then r else r.push n)
  match e with
  | .letE n t v b _ => fact n b; idle gone t; idle gone v; idle gone b
  | .app f a =>
    if let .lam n _ b _ := f then fact n b
    idle gone f
    idle gone a
  | .lam _ t b _ | .forallE _ t b _ => idle gone t; idle gone b
  | .mdata _ e | .proj _ _ e => idle gone e
  | _ => return

/-- The parameters of `c` that go with `gone`. They only fed it; or a hypothesis named them for `gone` alone, so that Lean finds
them again wherever the text does not name them. Second, those that a hypothesis named for `gone`, but another part still names. -/
def Work.goesWith (gone : Gone) (c : Name) : List Nat × List Nat := Id.run do
  let some ci := w.env.find? c | return ([], [])
  let (ps, concl) := paramsOf ci.type
  let mut body := (w.value? c).getD (mkConst `none)
  let mut taken := 0 -- a proof need not start with all its parameters
  for _ in ps do if body.isLambda then
    body := body.bindingBody!
    taken := taken + 1
  -- what the declaration says, each part after this many binders
  let types := ps.toList.zipIdx.map fun (p, j) => (j, p.type)
  let rest := match ci with
    | .inductInfo i => i.ctors.flatMap fun k => (paramsOf ((w.env.find? k).get!.type)).1.toList.zipIdx.drop i.numParams |>.map
        fun (p, j) => (j, p.type)
    | _ => [(ps.size, concl), (taken, body)]
  let says (i : Nat) (part : Nat × Expr) := part.1 > i && part.2.hasLooseBVar (part.1 - 1 - i)
  let ((types', rest'), _) := (do
    let now (l : List (Nat × Expr)) := l.mapM fun (j, e) => return (j, ← blank gone false e)
    return (← now types, ← now rest) : StateM _ _).run {}
  let mut is := gone.getD c {}
  let mut new := []
  let mut torn := []
  for i in (List.range ps.size).reverse do
    if is.contains i || ps[i]!.bi.isInstImplicit then continue
    let kept := (if ci matches .inductInfo _ then types' ++ rest' else types').filter (!is.contains ·.1)
    let fed := (types ++ rest).any (says i) && !rest'.any (says i)
    let named := (types.zip types').any fun (t, t') => says i t && !says i t'
    if kept.any (says i) then if named then torn := i :: torn
    else if fed || named then
      is := is.insert i
      new := i :: new
  return (new, torn)

/-- Remove these names from a list of binders of one bracket. -/
def Work.cut (s : Src) (b : Syntax) (names : List Name) : IO Unit := do
  let ids := b[1].getArgs
  let hit := ids.filter (names.contains ·.getId)
  if hit.isEmpty then return
  if hit.size == ids.size then w.edit s (s.trim (startOf b)) (stopOf b) ""
  else for h in hit do
    if startOf h == startOf ids[0]! then w.edit s (startOf h) (startOf ((ids.find? (!hit.contains ·)).getD h)) ""
    else w.edit s (s.trim (startOf h)) (stopOf h) ""

def drop (start : List (Name × Name)) : IO Unit := do
  let mut gone : Gone := {}
  for (d, x) in start do
    let some i := (← w.params d).findIdx? (·.name == x) | throw <| .userError s!"{d} has no parameter {x}"
    gone := w.lose gone d i
  let mut frontier := start.map (·.1)
  let usersOf (ns : List Name) : NameSet := ns.foldl (init := {}) fun s n => (w.refs.getD n #[]).foldl (init := s) fun s (_, u) =>
    s.insert ((u.parentDecl?.map (·.toName)).getD .anonymous)
  while !frontier.isEmpty do
    let users := usersOf frontier
    frontier := []
    for c in users do
      for i in (w.goesWith gone c).1 do
        gone := w.lose gone c i
        frontier := c :: frontier
  for c in usersOf (gone.toList.map (·.1)) do
    for i in (w.goesWith gone c).2 do
      w.leaveDecl "the statement still names a parameter that it also passed to a dropped one: check" c
        (toString (← w.params c)[i]!.name)
  let mut elsewhere : NameMap (List (Name × Name × Nat)) := {}
  for (n, is) in gone do
    let ps ← w.params n
    let some (s, cmd, p) ← w.decl? n | continue
    w.mark n
    let names := is.toList.map (ps[·]!.name)
    IO.println s!"{privateToUserName n} loses {names}"
    let header := (binders cmd.stx).toList.flatMap fun b => (idents b[1]).map (·.1)
    for b in binders cmd.stx do w.cut s b names
    for x in names do unless header.contains x do
      let some (m, _) := w.decls.find? n | continue
      elsewhere := elsewhere.insert m ((n, x, s.line p) :: elsewhere.getD m [])
    -- does the type of parameter `j` mention parameter `i`?
    let mentions (j i : Nat) := j > i && ps[j]!.type.hasLooseBVar (j - 1 - i)
    let lost := (List.range ps.size).filter fun i => !is.contains i && ps[i]!.bi.isImplicit &&
      is.toList.any (mentions · i) && !(explicit ps).any fun j => !is.contains j && mentions j i
    for u in ← w.uses n do
      u.check
      unless lost.isEmpty do
        w.leaveUse "may need an implicit argument by name: only the dropped one determined it" u s!", {lost.map (ps[·]!.name)}"
      let site := u.site ps
      if site.app?.isSome then w.mark u.user
      if site.unclear then w.leaveUse "arguments in an unclear order: remove the argument" u; continue
      for i in is.toList do
        if site.app?.isNone || some i == site.self? then
          if ps[i]!.bi.isExplicit then w.leaveUse "passed without its arguments, or before the dot: check" u s!", {ps[i]!.name}"
          continue
        let named := site.app?.bind fun app => app[1].getArgs.find? fun a =>
          a.getKind == ``Term.namedArgument && a[1].getId == ps[i]!.name
        match named <|> (site.order.idxOf? i).bind (site.args[·]?) with
        | some a => w.edit u.src (u.src.trim (startOf a)) (stopOf a) ""
        | none => if ps[i]!.bi.isExplicit then
          w.leaveUse "passed without its arguments, or before the dot: check" u s!", {ps[i]!.name}"
  -- a `variable` goes when nothing in the file names it any more
  for (m, ls) in elsewhere do
    let s ← w.src m
    let cs := s.cmds.filter (·.is ``Command.variable)
    let es := (← w.edits.get).getD s.file #[]
    let named := s.cmds.toList.flatMap fun c => (idents c.stx).filter fun (_, p) => !es.any fun e => e.start ≤ p && p < e.stop
    let binds := cs.toList.flatMap fun c => c.stx[1].getArgs.toList.flatMap fun b => (idents b[1]).map (·.2)
    let free := (ls.map (·.2.1)).eraseDups.filter fun x => !named.any fun (y, p) => y.getRoot == x && !binds.contains p
    for c in cs do
      let bs := c.stx[1].getArgs
      if bs.all fun b => (idents b[1]).all fun (x, _) => free.contains x then w.edit s (s.trim c.start) (stopOf c.stx) ""
      else for b in bs do w.cut s b free
    for (n, x, line) in ls do unless free.contains x do
      w.leave "the parameter is not in the header: it comes from `variable`, or after the colon" n s.file line (toString x)
  -- what the text of a proof still says about a dropped parameter
  for (n, is) in gone do
    let ps ← w.params n
    let some (s, cmd, _) ← w.decl? n | continue
    let es := (← w.edits.get).getD s.file #[]
    for (x, p) in idents cmd.stx do
      if is.toList.any (ps[·]!.name == x.getRoot) && !es.any fun e => e.start ≤ p && p < e.stop then
        w.leave "the proof still names a dropped parameter" n s.file (s.line p) (toString x)
  for n in ← w.edited.get do
    let some v := w.value? n | continue
    let facts := ((idle gone v).run ({}, {}, #[])).2.2.2
    unless facts.isEmpty do w.leaveDecl "a fact only fed a dropped argument: remove it" n (toString facts)

end Refactor

def usage : String := "Run in a tree whose library is built from the present sources (LAKE_RESTORE_ARTIFACTS=true lake build):
  lake env lean --run scripts/Refactor.lean <operation> [--dry] [--lib=ConsensusLean]

  param <Decl[@binder],..> <name> <type>   Structures or definitions get a parameter (after `binder`), and so does each
                                           declaration that passes them on.
      [--value=Decl:term]..                what to write in a declaration that supplies one instead of taking it
  premise <name> <Theorem:type>..          Theorems get a premise. Callers give it from what they have, or take it too.
                                           With the name `[]` it is an instance: Lean finds it at each use.
                                           Files that cannot see what the premise names get an import.
      [--else=term]                        what to write where it is about a particular object, if Lean accepts it
      [--value=Decl:term]..                the same for one caller, unchecked
  drop <Decl@parameter>..                  Parameters go, with those of other declarations that only passed them on.

It lists what it leaves to a person and every file that it edits; with --dry it writes nothing. The lists are best effort:
Lean checks the result, so build next, and review the diff, above all in files of the trusted surface.
Start from a clean checkout. It writes nothing if it finds a conflict, and if writing fails it puts back what it replaced.
But if it is interrupted, or cannot put a file back, some files stay edited: then use Git to restore them.
--lib=ConsensusLeanLayers edits the layered model."

/-- Does a term leave a gap in a proof? -/
partial def gap : Syntax → Bool
  | .atom _ v => v == "sorry" || v == "admit"
  | .ident _ _ v _ => v == ``sorryAx
  | stx => stx.getArgs.any gap

open Refactor in
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  let (flags, ops) := args.partition (·.startsWith "--")
  let get (k : String) := flags.filterMap fun f => (f.dropPrefix? s!"--{k}=").map (·.toString)
  let split (s sep : String) : Name × String := match s.splitOn sep with
    | n :: rest => (n.toName, sep.intercalate rest)
    | [] => (.anonymous, "")
  let values := (get "value").foldl (init := {}) fun m x => let (n, t) := split x ":"; m.insert n t
  let after (t : String) := (split t ":").2
  let terms := (get "value").map after ++ get "else" ++ match ops with
    | ["param", _, _, type] => [type]
    | "premise" :: _ :: ts => ts.map after
    | _ => []
  let names := match ops with
    | ["param", _, name, _] => [name]
    | "premise" :: name :: _ => if name == "[]" then [] else [name]
    | _ => []
  let known := ["--value=", "--else=", "--lib="]
  if flags.any fun f => f != "--dry" && !known.any fun k => f.startsWith k then IO.eprintln usage; return 2
  let run (op : Work → IO Unit) : IO UInt32 := do
    let w ← load ((get "lib").head?.getD "ConsensusLean")
    for x in names do
      let stx ← IO.ofExcept (runParserCategory w.env `term x)
      unless stx.isIdent && stx.getId.isAtomic do throw <| .userError s!"`{x}` is not a name for a parameter"
    for t in terms do
      if ["--", "/-"].any fun c => (t.splitOn c).length > 1 then throw <| .userError s!"`{t}` contains a comment"
      let stx ← IO.ofExcept (runParserCategory w.env `term t)
      if gap stx then throw <| .userError s!"`{t}` contains `sorry` or `admit`"
    op w
    w.finish (flags.contains "--dry")
    return 0
  match ops with
  | ["param", targets, name, type] =>
    run (param · ((targets.splitOn ",").map fun t => let (n, b) := split t "@"; (n, if b == "" then none else some b.toName))
      name type values)
  | "premise" :: name :: t :: ts => run (premise · name ((t :: ts).map (split · ":")) (get "else").head? values)
  | "drop" :: t :: ts => run (drop · ((t :: ts).map fun t => let (n, x) := split t "@"; (n, x.toName)))
  | _ => IO.eprintln usage; return 2
