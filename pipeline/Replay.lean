import Lean
open Lean

structure Item where
  id : String
  source : String
  isCandidate : Bool
  candidate : String
  deriving FromJson

abbrev CollectM := StateM Environment
instance : MonadEnv CollectM where
  getEnv := get
  modifyEnv := modify
def emit (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush
partial def levelKey (us : List Name) : Level → String
  | .zero => "0"
  | .succ l => "(s " ++ levelKey us l ++ ")"
  | .max a b => "(max " ++ levelKey us a ++ " " ++ levelKey us b ++ ")"
  | .imax a b => "(imax " ++ levelKey us a ++ " " ++ levelKey us b ++ ")"
  | .param n => "u" ++ toString (us.idxOf n)
  | .mvar n => "M" ++ toString n.name

-- Structural alpha-normal form, not definitional-equivalence normalization.
-- Bound-variable and universe-parameter names, binder hints, and metadata are ignored.
structure KeyState where
  seen : Std.HashMap Expr Nat := {}
  interned : Std.HashMap String Nat := {}
  nodes : Array String := #[]

partial def exprIndex (us : List Name) (e : Expr) : StateM KeyState Nat := do
  if let some i := (← get).seen[e]? then return i
  if let .mdata _ b := e then
    let i ← exprIndex us b
    modify fun s => {s with seen := s.seen.insert e i}
    return i
  let key ← match e with
    | .bvar n => pure <| "b" ++ toString n
    | .fvar n => pure <| "F" ++ toString n.name
    | .mvar n => pure <| "M" ++ toString n.name
    | .sort l => pure <| "(sort " ++ levelKey us l ++ ")"
    | .const n ls => pure <| "(const " ++ (toJson (toString n)).compress ++ " " ++
        String.intercalate " " (ls.map (levelKey us)) ++ ")"
    | .app f a => pure s!"(app {← exprIndex us f} {← exprIndex us a})"
    | .lam _ t b _ => pure s!"(lam {← exprIndex us t} {← exprIndex us b})"
    | .forallE _ t b _ => pure s!"(forall {← exprIndex us t} {← exprIndex us b})"
    | .letE _ t v b _ => pure s!"(let {← exprIndex us t} {← exprIndex us v} {← exprIndex us b})"
    | .lit (.natVal n) => pure s!"(nat {n})"
    | .lit (.strVal s) => pure <| "(str " ++ (toJson s).compress ++ ")"
    | .proj n i b => pure <| "(proj " ++ (toJson (toString n)).compress ++ s!" {i} {← exprIndex us b})"
    | .mdata .. => unreachable!
  let s ← get
  if let some i := s.interned[key]? then
    set {s with seen := s.seen.insert e i}
    return i
  let i := s.nodes.size
  set {s with seen := s.seen.insert e i, interned := s.interned.insert key i, nodes := s.nodes.push key}
  return i

def exprKey (us : List Name) (e : Expr) : String :=
  let (root, s) := (exprIndex us e).run {}
  "dag1:" ++ (Json.mkObj [("nodes", toJson s.nodes), ("root", toJson root)]).compress

def opts : Options := Options.empty |>.set `Elab.async false |>.set `autoImplicit false |>.set `maxHeartbeats (350000 : Nat)

def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i]!

def hintEligible (n : Name) : Bool :=
  if n.isInternal || isPrivateName n then false else
  let s := toString n
  s.length < 105 && !s.contains "«" && !s.contains "_proof_" && !s.contains ".match_" &&
    !s.contains ".eq_" && !s.contains ".inst" && !s.contains ".rec" && !s.contains "._" &&
    !s.contains ".casesOn" && !s.contains ".noConfusion" && !s.contains ".brecOn"

def mkSig (env : Environment) (n : Name) (used : Bool) : MetaM (Option Json) := do
  let some (.thmInfo th) := env.find? n | return none
  let some m := moduleOf? env n | return none
  let fmt ← Meta.ppExpr th.type
  let s := fmt.pretty 106
  if s.length > 720 || s.contains "⋯" || s.contains "✝" || s.contains "..." then return none
  return some <| Json.mkObj [("name",toJson (toString n)), ("used",toJson used),("module",toJson (toString m)),
    ("signature", toJson ("theorem " ++ toString n ++ " : " ++ s))]

def makeHints (env : Environment) (ci : TheoremVal) (src : String) : MetaM (Array Json) := do
  let mut result := #[]
  let mut checked : NameSet := {}
  let mut mods := #[]
  let used := ci.value.getUsedConstants
  for n in used do
    if let some m := moduleOf? env n then
      if ((`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Std).isPrefixOf m) && hintEligible n && result.size < 8 then
        if let some hint ← mkSig env n true then
          result := result.push hint
          checked := checked.insert n
          if let some ix := env.getModuleIdxFor? n then
            if !mods.contains ix then mods := mods.push ix
  if result.size > 0 then
    for i in [:120] do
      if result.size >= 24 then break
      for m in mods do
        let ns := env.header.moduleData[m]!.constNames
        if ns.size > 0 then
          let n := ns[((hash (m,src)).toNat + i) % ns.size]!
          unless checked.contains n || used.contains n || !hintEligible n do
            checked := checked.insert n
            if let some hint ← mkSig env n false then
              result := result.push hint
  return result


/-- Replay one isolated theorem. Each request starts from the same immutable
    imports. A previous successful proof is never in the next environment. -/
def check (base : Environment) (imports : Array Import) (it : Item) : IO Json := do
  let ctx := Parser.mkInputContext it.source "exercise.lean"
  let (header, ps, msgs) ← Parser.parseHeader ctx
  if msgs.hasErrors || Elab.HeaderSyntax.isModule header || Elab.HeaderSyntax.imports header != imports then
    throw <| IO.userError "the import header changed or is not supported"
  let env := base.setMainModule `ReplayTrial
  if it.isCandidate then
    match Parser.runParserCategory env `term it.candidate "<candidate>" with
    | .error msg => throw <| IO.userError ("expected one proof term: " ++ msg)
    | .ok _ => pure ()
  let st ← Elab.IO.processCommands ctx ps (Elab.Command.mkState env msgs opts)
  if st.commandState.messages.hasErrors then
    for m in st.commandState.messages.toList do
      if m.severity == .error then
        return Json.mkObj [("error", toJson ((← m.toString).take 900).toString)]
    return Json.mkObj [("error",toJson "elaboration failed")]
  let mut goals : Json := Json.null
  for msg in st.commandState.messages.toList do
    if msg.severity == .information then
      let s ← msg.data.toString
      if s.startsWith "P2_CAPTURE " then
        goals ← IO.ofExcept (Json.parse (s.drop 11).toString)
  let mut ranges := #[]
  for cmd in st.commands do
    if cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.theorem then
      let rhs := cmd[1][3]
      unless rhs.isOfKind ``Parser.Command.declValSimple do throw <| IO.userError "use a := proof term"
      let some r := rhs[1].getRange? | throw <| IO.userError "missing proof range"
      ranges := ranges.push (cmd[1][1][0].getId, r.start.byteIdx, r.stop.byteIdx)
    else if !Parser.isTerminalCommand cmd && !cmd.isOfKind ``Parser.Command.open &&
            !cmd.isOfKind ``Parser.Command.variable && !cmd.isOfKind ``Parser.Command.universe then
      throw <| IO.userError s!"unexpected command: {cmd.getKind}"
  unless ranges.size == 1 do throw <| IO.userError "expected one top-level theorem"
  let (name, start, stop) := ranges[0]!
  let e := st.commandState.env
  if base.contains name then throw <| IO.userError "target already in the imports"
  let some (.thmInfo ci) := e.find? name | throw <| IO.userError s!"no public theorem {name}"
  let axs := ((collectAxioms name : CollectM (Array Name)).run e).1
  unless axs.all (fun ax => #[`Classical.choice, `propext, `Quot.sound].contains ax) do
    throw <| IO.userError s!"unexpected axiom: {axs}"
  let mut hints := #[]
  if it.id == "reference" then
    let ctx' : Core.Context := { fileName := "hints", fileMap := FileMap.ofString "", options := opts }
    let st' : Core.State := {env := e}
    let (a, _, _) ← (makeHints e ci it.id).toIO ctx' st'
    hints := a
  return Json.mkObj [("goals", goals),("hints",toJson hints),
    ("axioms",toJson (axs.map toString)),("start",toJson start),("stop",toJson stop),
    ("name",toJson (toString name)),("type",toJson (exprKey ci.levelParams ci.type))]

unsafe def main (args : List String) : IO Unit := do
  let [sourcePath, guardPath] := args | throw <| IO.userError "expected source and guard files"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let source ← if sourcePath == "-" then do
      let raw ← (← IO.getStdin).getLine
      IO.ofExcept ((Json.parse raw).bind (fromJson? (α := String)))
    else IO.FS.readFile sourcePath
  let ctx := Parser.mkInputContext source "source.lean"
  let (h, _, errors) ← Parser.parseHeader ctx
  if errors.hasErrors then throw <| IO.userError "invalid header"
  let imports := Elab.HeaderSyntax.imports h
  let base ← importModules imports opts (loadExts := true) (leakEnv := true)
  let guardCtx := Parser.mkInputContext (← IO.FS.readFile guardPath) "Guard.lean"
  let (_, guardPos, guardMessages) ← Parser.parseHeader guardCtx
  let guardState ← Elab.IO.processCommands guardCtx guardPos (Elab.Command.mkState base guardMessages opts)
  for msg in guardState.commandState.messages.toList do
    if msg.severity == .error then throw <| IO.userError (← msg.toString)
  let base := guardState.commandState.env
  emit <| Json.mkObj [("ready",toJson true)]
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let it : Item ← IO.ofExcept <| (Json.parse s).bind fromJson?
    let result ← try check base imports it catch ex => pure (Json.mkObj [("error",toJson (toString ex))])
    emit <| Json.mkObj [("id",toJson it.id),("verdict",result)]
