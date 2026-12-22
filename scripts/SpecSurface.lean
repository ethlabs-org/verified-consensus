/- Persisted Spec surface only; imports never execute checked-module initializers.
   Snapshot headers (pins/options) are supplied by check.sh. -/
import Lean
open Lean Meta
namespace SpecSurface

def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let opts := (((({} : Options).setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false).set `pp.width (120 : Nat)
  (x.run' {} {}).toIO' { fileName := "SpecSurface", fileMap := default, options := opts } { env }

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"

def flat (s : String) : String :=
  " ".intercalate (s.splitOn "\n" |>.flatMap (·.splitOn " ") |>.filter (· != ""))

def pretty (e : Expr) : MetaM String := do
  try return flat (toString (← PrettyPrinter.ppExpr e))
  catch _ => return flat (toString e)

/-- The declaration an unranged auxiliary constant was generated for: the nearest proper prefix of its name
that is a ranged constant, as written or as the user name of a private prefix. -/
partial def auxOwner (env : Environment) (n : Name) : MetaM (Option Name) := do
  let q := n.getPrefix
  if q.isAnonymous then return none
  for c in [q, (privateToUserName? q).getD q] do
    if env.contains c && (← findDeclarationRanges? c).isSome then return some c
  auxOwner env q

/-- An auxiliary proof of a theorem's proof (a `Prop`-typed unranged constant generated for a theorem whose
statement does not name it): proof content, omitted from the snapshot like the theorem's own proof. -/
def isTheoremProofAux (env : Environment) (n : Name) : MetaM Bool := do
  let some o ← auxOwner env n | return false
  let some (.thmInfo t) := env.find? o | return false
  return !t.type.getUsedConstants.contains n

/-- The field `S.f` of a field default `S.f._default` (also a child's override of an inherited field) or
`S.f._inherited_default`. -/
def defaultField? : Name → Option Name
  | .str p@(.str _ _) "_default" | .str p@(.str _ _) "_inherited_default" => some p
  | _ => none

/-- Whether `S.f` names a `Prop` field of structure `S` (as in ConstDump.lean): the projection of the structure
that declares `f` (`S` itself, or a parent for an inherited field) is a theorem. -/
def isPropField (env : Environment) : Name → Bool
  | .str s f =>
    let decl := (findField? env s (.mkSimple f)).getD s
    (env.find? (decl ++ .mkSimple f) matches some (.thmInfo _))
  | _ => false

/-- The manifest row a reached constant belongs to: a field default is its own row; a constructor, recursor,
auxiliary recursor, `noConfusion` or projection belongs to its type; a ranged constant is its own row; another
auxiliary constant (`match_N`, `eq_N`, `_proof_N`, `_auxLemma`, …) belongs to the row of its `auxOwner`.
`none`: no ranged owner. -/
partial def rowOwner (env : Environment) (n : Name) : MetaM (Option Name) := do
  if (defaultField? n).isSome then return some n
  match env.find? n with
  | some (.ctorInfo v) => return some v.induct
  | some (.recInfo _) => return some n.getPrefix
  | _ => pure ()
  if isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n then return some n.getPrefix
  if (← findDeclarationRangesCore? n).isSome then return some n
  match ← auxOwner env n with
  | some o => rowOwner env o
  | none => return none

/-- The review manifest (`manifest`, report only): for each root module, the declarations under `within` that its
statements (the `Prop` definitions it owns) reach. The walk follows a non-`Prop` definition's (or instance's,
opaque's) type and body, a theorem's or `Prop`-typed definition's type only, an inductive's constructors and
mutual block, and a reached structure's non-`Prop` field defaults; it stops at constants of other modules (core,
Mathlib), which are only counted. Rows (`decl`): name, module, `file:L1-L2`, span, kind, roots; auxiliary constants
are folded into their owner (`rowOwner`); a theorem gets a row (its statement) only in a `protectedMods` module,
and an auxiliary proof of a theorem's proof none. Totals (`root`): declarations, files, the sum of spans (field
defaults excluded: their lines are inside their structure's), modules under `within` in the static import closure,
external constants. Reverse map (`module`): module, roots, rows. -/
def manifest (env : Environment) (roots : Array Name) (within : Name) (protectedMods : NameSet) :
    IO (Array String) := do
  let modName (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)
  let inside (n : Name) : Bool := match modName n with | some m => within.isPrefixOf m | none => false
  let label (m : Name) : String := if m == within then m.toString else (m.replacePrefix within .anonymous).toString
  let mut idxOf : Std.HashMap Name Nat := {}
  let mut instances₀ : NameSet := {}
  let mut defaults₀ : Std.HashMap Name (Array Name) := {}  -- structure ↦ its non-`Prop` field defaults
  for i in [:env.header.moduleNames.size] do
    idxOf := idxOf.insert env.header.moduleNames[i]! i
    unless within.isPrefixOf env.header.moduleNames[i]! do continue
    for e in instanceExtension.ext.getModuleEntries env i do
      match e with
      | .global x | .scoped _ x => if let some g := x.globalName? then instances₀ := instances₀.insert g
    for n in env.header.moduleData[i]!.constNames do
      if let some f := defaultField? n then
        unless isPropField env f do
          defaults₀ := defaults₀.insert f.getPrefix ((defaults₀.getD f.getPrefix #[]).push n)
  let instances := instances₀
  let defaults := defaults₀
  runMeta env do
    let mut rows : Std.HashMap Name (Array String) := {}  -- row ↦ root labels
    let mut totals : Array String := #[]
    for m in roots do
      let some idx := idxOf[m]? | throwError "module not loaded: {m}"
      let mut seeds : Array Name := #[]
      for n in env.header.moduleData[idx]!.constNames do
        if env.getModuleIdxFor? n == some idx then
          if let some (.defnInfo d) := env.find? n then
            if d.type == .sort .zero then seeds := seeds.push n
      if seeds.isEmpty then throwError "no statement in {m}"
      let mut visited : NameSet := {}
      let mut order : Array Name := #[]
      let mut external : NameSet := {}
      let mut todo := seeds.toList
      while let n :: ns := todo do
        todo := ns
        if visited.contains n then continue
        visited := visited.insert n
        order := order.push n
        let some ci := env.find? n | continue
        let mut deps := ci.type.getUsedConstants
        match ci with
        | .defnInfo d => if !(← isProp ci.type) then deps := deps ++ d.value.getUsedConstants
        | .opaqueInfo d => if !(← isProp ci.type) then deps := deps ++ d.value.getUsedConstants
        | .inductInfo v => deps := deps ++ v.all.toArray ++ v.ctors.toArray ++ defaults.getD n #[]
        | .ctorInfo v => deps := deps.push v.induct
        | .recInfo v => deps := deps ++ v.all.toArray
        | _ => pure ()
        for d in deps do
          if inside d then todo := d :: todo else external := external.insert d
      let mut mine : NameSet := {}
      for n in order do
        let o := (← rowOwner env n).getD n
        if mine.contains o || (← isTheoremProofAux env n) then continue
        let some oci := env.find? o | continue
        if oci matches .thmInfo _ then
          unless (modName o).any protectedMods.contains do continue
        mine := mine.insert o
        rows := rows.insert o ((rows.getD o #[]).push (label m))
      -- the static import closure of the root module
      let mut closure : Std.HashSet Nat := {}
      let mut stack := [idx]
      while let i :: is := stack do
        stack := is
        if closure.contains i then continue
        closure := closure.insert i
        for imp in env.header.moduleData[i]!.imports do
          if let some j := idxOf[imp.module]? then stack := j :: stack
      let nMods := closure.fold (init := 0) fun k i =>
        if within.isPrefixOf env.header.moduleNames[i]! then k + 1 else k
      totals := totals.push s!"{label m}\t{nMods}\t{external.size}"
    let mut declLines : Array String := #[]
    let mut perRoot : Std.HashMap String (Nat × Std.HashSet String × Nat) := {}  -- rows, files, span
    let mut perModule : Std.HashMap Name (Array String × Nat) := {}  -- roots, rows
    for (o, rs) in rows.toList do
      let some ci := env.find? o | continue
      let mod := (modName o).getD .anonymous
      let file := "/".intercalate (mod.components.map toString) ++ ".lean"
      let kindName := if (defaultField? o).isSome then "field-default"
        else if instances.contains o then "instance"
        else match ci with
          | .defnInfo d => if d.hints matches .abbrev then "abbrev" else "def"
          | .inductInfo _ => if isStructure env o then "structure" else "inductive"
          | .thmInfo _ => "theorem"
          | ci => kind ci
      -- a field default has no range of its own: its field's, else its structure's
      let mut r ← findDeclarationRangesCore? o
      if let some f := defaultField? o then
        if r.isNone then r ← findDeclarationRangesCore? f
        if r.isNone then r ← findDeclarationRangesCore? f.getPrefix
      let (where_, span) := match r with
        | some r => (s!"{file}:{r.range.pos.line}-{r.range.endPos.line}", r.range.endPos.line + 1 - r.range.pos.line)
        | none => (s!"{file}:-", 0)
      declLines := declLines.push s!"decl\t{o}\t{mod}\t{where_}\t{span}\t{kindName}\t{",".intercalate rs.toList}"
      for l in rs do
        let (k, fs, s) := perRoot.getD l (0, {}, 0)
        perRoot := perRoot.insert l (k + 1, fs.insert file, if kindName == "field-default" then s else s + span)
      let (mrs, k) := perModule.getD mod (#[], 0)
      perModule := perModule.insert mod (rs.foldl (fun a l => if a.contains l then a else a.push l) mrs, k + 1)
    let mut lines := declLines
    for t in totals do
      let l := (t.splitOn "\t").head!
      let (k, fs, s) := perRoot.getD l (0, {}, 0)
      lines := lines.push s!"root\t{l}\t{k}\t{fs.size}\t{s}\t{"\t".intercalate ((t.splitOn "\t").drop 1)}"
    for (mod, (rs, k)) in perModule.toList do
      lines := lines.push s!"module\t{mod}\t{",".intercalate (rs.qsort (· < ·)).toList}\t{k}"
    return #["# review manifest (scripts/SpecSurface.lean manifest; report only), sorted rows:",
      "# decl\tname\tmodule\tfile:L1-L2\tspan\tkind\troots",
      "# module\tmodule\troots\trows",
      "# root\tlabel\tdeclarations\tfiles\tspan\timport-closure modules\texternal constants"] ++
      lines.qsort (· < ·)

def allow (path : String) : IO (List String) := do
  return (← IO.FS.readFile path).splitOn "\n" |>.map (fun s =>
    (s.splitOn "#").head!.trimAscii.toString) |>.filter (· != "")

def run (args : List String) : IO UInt32 := do
  let cmd :: rest := args | throw (IO.userError "missing subcommand")
  unless ["extensions", "snapshot", "theorems", "noconst", "statements", "reach", "dependencies",
      "manifest", "solution"].contains cmd do
    throw (IO.userError s!"unknown subcommand: {cmd}")
  let mut rest := rest
  let mut allowPath : Option String := none
  let mut out : Option String := none
  let mut report := false
  let mut seeds : List Name := []
  let mut within : Name := `ConsensusLean
  let mut protectedPath : Option String := none
  let mut pairsPath : Option String := none
  while rest.head? != some "--modules" do
    match rest with
    | "--allow" :: p :: xs =>
      unless cmd == "extensions" || cmd == "theorems" do throw (IO.userError "unexpected --allow")
      if p.startsWith "--" then throw (IO.userError "missing --allow argument")
      allowPath := some p; rest := xs
    | "--out" :: p :: xs =>
      unless cmd == "snapshot" do throw (IO.userError "unexpected --out")
      if p.startsWith "--" then throw (IO.userError "missing --out argument")
      out := some p; rest := xs
    | "--from" :: xs =>
      unless cmd == "reach" || cmd == "dependencies" do throw (IO.userError "unexpected --from")
      let names := xs.takeWhile (· != "--modules")
      if names.isEmpty then throw (IO.userError "empty --from")
      seeds := names.map String.toName; rest := xs.drop names.length
    | "--within" :: p :: xs =>
      unless cmd == "manifest" do throw (IO.userError "unexpected --within")
      if p.startsWith "--" then throw (IO.userError "missing --within argument")
      within := p.toName; rest := xs
    | "--protected" :: p :: xs =>
      unless cmd == "manifest" do throw (IO.userError "unexpected --protected")
      if p.startsWith "--" then throw (IO.userError "missing --protected argument")
      protectedPath := some p; rest := xs
    | "--pairs" :: p :: xs =>
      unless cmd == "solution" do throw (IO.userError "unexpected --pairs")
      if p.startsWith "--" then throw (IO.userError "missing --pairs argument")
      pairsPath := some p; rest := xs
    | "--report" :: xs =>
      unless cmd == "theorems" do throw (IO.userError "unexpected --report")
      report := true; rest := xs
    | _ => throw (IO.userError "invalid options or missing --modules")
  let mods := rest.tail!.toArray.map String.toName
  if mods.isEmpty || mods.any (fun m => m.toString.startsWith "--") then
    throw (IO.userError "--modules requires module names")
  let allowed ← if cmd == "extensions" || cmd == "theorems" then do
    let some p := allowPath | throw (IO.userError "missing --allow")
    allow p
    else pure []
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map ({module := ·})) {} (loadExts := false) (level := .private)
  if cmd == "dependencies" then
    if seeds.isEmpty then throw (IO.userError "missing --from")
    let mut visited : NameSet := {}
    let mut todo := seeds
    while let n :: ns := todo do
      todo := ns
      if visited.contains n then continue
      visited := visited.insert n
      let some ci := env.find? n | do
        IO.println (Json.mkObj [("missing", toJson n.toString)]).compress
        continue
      let deps := ci.getUsedConstantsAsSet.toList
      todo := deps ++ todo
      let owner := (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!.toString)
      IO.println (Json.mkObj [
        ("declaration", toJson n.toString), ("module", toJson owner),
        ("dependencies", toJson (deps.map Name.toString |>.mergeSort (· < ·))) ]).compress
    return 0
  let mut failed := false
  let mut lines : Array String := #[]
  let mut seen : List String := []
  -- The constants a module owns (`getModuleIdxFor?`), in name order: read from the module's own
  -- `constNames` instead of filtering and sorting the whole environment once per call.
  let ownedBy (idxs : Array Nat) : Array (Name × ConstantInfo) :=
    (idxs.foldl (init := #[]) fun acc i => env.header.moduleData[i]!.constNames.foldl (init := acc) fun acc n =>
      if env.getModuleIdxFor? n == some i then
        match env.constants.find?' n with | some ci => acc.push (n, ci) | none => acc
      else acc).qsort (fun a b => a.1.toString < b.1.toString)
  if cmd == "manifest" then
    let mut prot : NameSet := {}
    if let some p := protectedPath then
      for m in (← allow p) do prot := prot.insert m.toName
    for line in (← manifest env mods within prot) do IO.println line
    return 0
  if cmd == "reach" then
    if seeds.isEmpty then throw (IO.userError "missing --from")
    for n in seeds do
      unless env.contains n do throw (IO.userError s!"unknown declaration: {n}")
    let mut reached : NameSet := {}
    let mut todo := seeds
    while let n :: ns := todo do
      todo := ns
      if reached.contains n then continue
      reached := reached.insert n
      if let some ci := env.find? n then todo := ci.getUsedConstantsAsSet.toList ++ todo
    let idxs := (List.range env.header.moduleNames.size).toArray.filter (mods.contains env.header.moduleNames[·]!)
    let result ← runMeta env do
      let mut result : Array String := #[]
      for (n, ci) in ownedBy idxs do
        if reached.contains n then result := result.push n.toString
        else if ci matches .defnInfo _ then
          if (← findDeclarationRanges? n).isSome then result := result.push s!"UNREACHED {n}"
      return result
    for line in result do IO.println line
    return 0
  if cmd == "solution" then
    -- each line `<theorem> <statement>` (the challenge's theorems, from check.sh step 9): the solution has that
    -- theorem, and its type is the constant `<statement>` itself, not only something that implies or mentions it
    let some p := pairsPath | throw (IO.userError "missing --pairs")
    let pairs := (← IO.FS.lines p).filter (!·.isEmpty)
    if pairs.isEmpty then throw (IO.userError "no theorem to compare")
    for line in pairs do
      let [t, s] := line.splitOn " " | throw (IO.userError s!"not `<theorem> <statement>`: {line}")
      match env.find? t.toName with
      | some (.thmInfo v) =>
        unless v.type == .const s.toName [] do
          IO.println s!"FAIL[solution] the type of {t} is not {s}"; failed := true
      | _ => IO.println s!"FAIL[solution] no theorem {t} for the statement {s}"; failed := true
    return if failed then 1 else 0
  for m in mods do
    let some idx := env.header.moduleNames.idxOf? m | throw (IO.userError s!"module not loaded: {m}")
    if cmd == "extensions" then
      for (ext, entries) in env.header.moduleData[idx]!.entries do
        unless entries.isEmpty do
          seen := ext.toString :: seen
          unless allowed.contains ext.toString do
            lines := lines.push s!"FAIL[ext] {m} {ext}"; failed := true
      continue
    let owned := ownedBy #[idx]
    if cmd == "noconst" then
      unless owned.isEmpty do
        lines := lines.push s!"FAIL[noconst] {m} {owned.size} {String.intercalate " " (owned.toList.take 5 |>.map (·.1.toString))}"
        failed := true
      continue
    if cmd == "snapshot" then lines := lines.push s!"## {m}"
    let more ← runMeta env do
      let mut result := #[]
      for (n, ci) in owned do
        let ranged := (← findDeclarationRanges? n).isSome
        if cmd == "theorems" then
          if ci matches .thmInfo _ then
            if ranged && !env.isProjectionFn n && !allowed.contains n.toString then
              result := result.push s!"{if report then "REPORT" else "FAIL"}[theorem] {m} {n}"
          continue
        if cmd == "statements" then
          if ci matches .defnInfo _ then
            if ci.type == .sort .zero then result := result.push n.toString
          continue
        let prop ← isProp ci.type
        let value := if prop then none else ci.value? (allowOpaque := true)
        let hashes := s!"{ci.type.hash}/{value.map (fun v => toString v.hash) |>.getD "-"}"
        if ranged || (ci matches .ctorInfo _) || env.isProjectionFn n then
          let mut line := s!"{kind ci} {n} : {← pretty ci.type}"
          if let .defnInfo d := ci then
            unless prop do line := line ++ s!" := {← pretty d.value}"
          result := result.push line |>.push s!"  #{hashes}"
        else if !prop || !(← isTheoremProofAux env n) then
          result := result.push s!"{kind ci} {n} #{hashes}"
      return result
    if cmd == "theorems" && !report && !more.isEmpty then failed := true
    lines := lines ++ more
  if cmd == "extensions" then
    for ext in allowed do
      unless seen.contains ext do lines := lines.push s!"WARN[ext] unused {ext}"
  if cmd == "statements" then lines := lines.qsort (· < ·)
  let text := if lines.isEmpty then "" else "\n".intercalate lines.toList ++ "\n"
  if let some path := out then IO.FS.writeFile path text else IO.print text
  return if failed then 1 else 0
end SpecSurface

def main (args : List String) : IO UInt32 := do
  try SpecSurface.run args
  catch e => IO.eprintln s!"error: {e}"; return 2
