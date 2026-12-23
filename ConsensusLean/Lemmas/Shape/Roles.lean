module
public import ConsensusLean.Milestones.Shape.Run

public section

/-! # What a compiled shape sends, before its signing roles

A duty of a compiled shape returns each message with the role it is signed in. That role depends
only on the duty and the message (`sendRole`), so proofs read the messages alone (`send`) and the
candidates that the engine signs from them (`signedSends`). -/

namespace Consensus.Shape

open Blocks
open Consensus.Model (pubOf protoOf Obj Msg Public)

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

section Compile

variable {pub : Public} {Out : Type}

/-- The role a shape signs message `m` of duty `d` in. -/
abbrev sendRole (S : ChainShape pub Out Info) (d : ShapeDuty S.skel.Kind)
    (m : Msg (Header Info) S.Body) : ShapeRole S.skel.Kind :=
  (S.candidateRole d m).getD (S.skel.role d)

/-- A duty's state and its messages, without the roles they are signed in. -/
abbrev send (S : ChainShape pub Out Info) (st : (compile S).State) (d : (compile S).Duty) :
    (compile S).State × List (Msg (Header Info) S.Body × List (compile S).Object) :=
  match d with
  | .propose s _ => withMempool st.2 (fun (par, info, cs) =>
      (.item ⟨par, s, encodeTxs st.2, info⟩, cs)) (S.propose st.1 s)
  | .act s k => withMempool st.2 (fun (b, cs) => (.data b, cs)) (S.act st.1 s k)
  | .pollPropose t => withMempool st.2 (fun (par, pos, info, cs) =>
      (.item ⟨par, pos, encodeTxs st.2, info⟩, cs)) (S.pollPropose st.1 (t : Time))
  | .poll t =>
    let r := S.pollBatch st.1 (t : Time)
    ((r.1, st.2), r.2.map fun (b, cs) => (.data b, cs))

theorem compile_act (S : ChainShape pub Out Info) (st : (compile S).State)
    (d : (compile S).Duty) : (compile S).act st d = withRoles (sendRole S d) (send S st d) := by
  rfl

end Compile

end Consensus.Shape

namespace Consensus.Model.Run

open Consensus.Shape Consensus.Blocks

variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {V : Type} [Fintype V] {E : Env V} (rho : Run (compiled F) E)

/-- The messages `a` of duty `d`, each signed in its role when that role and the duty's both select
the key. -/
def signedSends (v : V) (d : (protoOf (compiled F) E).Duty)
    (a : List (Msg (Header Info) (F (pubOf E)).Body × List (protoOf (compiled F) E).Object)) :
    List (protoOf (compiled F) E).Object :=
  rho.signedCandidate v d (a.map fun (m, cs) => (sendRole (F (pubOf E)) d m, m, cs))

theorem signedSends_eq (v : V) (d : (protoOf (compiled F) E).Duty)
    (a : List (Msg (Header Info) (F (pubOf E)).Body × List (protoOf (compiled F) E).Object)) :
    rho.signedSends v d a = if rho.ownKey v ∈ rho.sel ((protoOf (compiled F) E).role d) then
        a.filterMap fun (m, cs) =>
          let r := sendRole (F (pubOf E)) d m
          if rho.ownKey v ∈ rho.sel r then some (.mk (.signed (rho.ownKey v) r) m cs) else none
      else [] := by
  exact ite_congr rfl (fun _ => List.filterMap_map) fun _ => rfl

/-- The candidates the engine signs for a duty of a compiled shape. -/
theorem signedCandidate_act (v : V) (st : (protoOf (compiled F) E).State)
    (d : (protoOf (compiled F) E).Duty) :
    rho.signedCandidate v d ((protoOf (compiled F) E).act st d).2 =
      rho.signedSends v d (send (F (pubOf E)) st d).2 := by
  rfl

theorem signedSends_nil (v : V) (d : (protoOf (compiled F) E).Duty) :
    rho.signedSends v d [] = [] := by
  rw [signedSends_eq]
  exact ite_self _

theorem mem_signedSends {v : V} {d : (protoOf (compiled F) E).Duty}
    {a : List (Msg (Header Info) (F (pubOf E)).Body × List (protoOf (compiled F) E).Object)}
    {o : (protoOf (compiled F) E).Object} :
    o ∈ rho.signedSends v d a ↔
      ∃ m cs, (m, cs) ∈ a ∧ rho.ownKey v ∈ rho.sel ((protoOf (compiled F) E).role d) ∧
        rho.ownKey v ∈ rho.sel (sendRole (F (pubOf E)) d m) ∧
        o = .mk (.signed (rho.ownKey v) (sendRole (F (pubOf E)) d m)) m cs := by
  rw [signedSends_eq]
  by_cases hk : rho.ownKey v ∈ rho.sel ((protoOf (compiled F) E).role d)
  · simp [hk, eq_comm]
  · simp [hk]

theorem mem_signedCandidate_act {v : V} {st : (protoOf (compiled F) E).State}
    {d : (protoOf (compiled F) E).Duty} {o : (protoOf (compiled F) E).Object} :
    o ∈ rho.signedCandidate v d ((protoOf (compiled F) E).act st d).2 ↔
      ∃ m cs, (m, cs) ∈ (send (F (pubOf E)) st d).2 ∧
        rho.ownKey v ∈ rho.sel ((protoOf (compiled F) E).role d) ∧
        rho.ownKey v ∈ rho.sel (sendRole (F (pubOf E)) d m) ∧
        o = .mk (.signed (rho.ownKey v) (sendRole (F (pubOf E)) d m)) m cs := by
  rw [signedCandidate_act]
  exact rho.mem_signedSends

theorem signedSends_length_le (v : V) (d : (protoOf (compiled F) E).Duty)
    (a : List (Msg (Header Info) (F (pubOf E)).Body × List (protoOf (compiled F) E).Object)) :
    (rho.signedSends v d a).length ≤ a.length := by
  rw [signedSends_eq]
  split
  · exact List.length_filterMap_le _ _
  · exact Nat.zero_le _

/-- One duty of a compiled shape, over `send`. -/
theorem dutyStep_send (v : V) (nd : Node (protoOf (compiled F) E))
    (d : (protoOf (compiled F) E).Duty) :
    rho.dutyStep v nd d =
      if rho.ownKey v ∈ rho.sel ((protoOf (compiled F) E).role d) then
        releaseAll (protoOf (compiled F) E) rho.hash (rho.ownKey v)
          ⟨(send (F (pubOf E)) nd.st d).1, nd.seen⟩
          (rho.signedSends v d (send (F (pubOf E)) nd.st d).2)
      else (nd, []) := by
  rw [← signedCandidate_act]
  rfl

end Consensus.Model.Run

end
