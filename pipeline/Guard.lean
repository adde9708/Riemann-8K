import Lean
namespace ProofToRLProcessGuard
open Lean Elab Tactic Meta
elab "p2rl_guard_use " h:ident " => " seq:tacticSeq : tactic => withMainContext do
  let ref ← getFVarId h
  let goal ← getMainGoal
  evalTactic seq
  let e ← instantiateMVars (mkMVar goal)
  unless e.containsFVar ref do
    throwError "continuation proof does not use the proposed local lemma"
end ProofToRLProcessGuard
namespace ProofToRLProcessGuard
open Lean Elab Tactic Meta
elab "p2rl_assert_goals " expected:str : tactic => do
  let goals ← getUnsolvedGoals
  let actual ← withOptions (fun opts => opts.setBool `pp.unicode.fun false) do
    goals.mapM fun g => do return (← Meta.ppGoal g).pretty
  let values ← match (Json.parse expected.getString).bind (fromJson? (α := List String)) with
    | .ok values => pure values
    | .error e => throwError "invalid trusted goal-state contract: {e}"
  unless actual == values do
    throwError "displayed goal state differs from replay: {(toJson actual).compress}"
end ProofToRLProcessGuard
namespace ProofToRLProcessGuard
open Lean Elab Term
syntax (name := p2rlGuardTerm) "p2rl_term%" str : term
@[term_elab p2rlGuardTerm] def elabGuardTerm : TermElab := fun stx expectedType => do
  let some input := stx[1].isStrLit? | throwError "expected a protected term literal"
  match Parser.runParserCategory (← getEnv) `term input "<process-term>" with
  | .error message => throwError "{message}"
  | .ok term => Term.elabTermEnsuringType term expectedType
end ProofToRLProcessGuard
namespace ProofToRLProcessGuard
open Lean Elab Tactic Meta
elab "p2rl_capture_goals" : tactic => do
  let goals ← getUnsolvedGoals
  let actual ← withOptions (fun opts => opts.setBool `pp.unicode.fun false) do
    goals.mapM fun g => do return (← Meta.ppGoal g).pretty
  logInfo ("P2_CAPTURE " ++ (toJson actual).compress)
end ProofToRLProcessGuard
