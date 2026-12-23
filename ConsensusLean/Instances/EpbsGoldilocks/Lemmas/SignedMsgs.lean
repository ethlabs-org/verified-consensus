module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # What an ePBS duty sends, before its signing roles

`Family.act` returns messages; the family adds to each the role it is signed in, which depends only
on the message (`Wire.signRole`). Proofs read the messages alone and the candidates that the engine
signs from them (`signedMsgs`). -/

namespace Consensus.EpbsGoldilocks.Wire

/-- The role a message is signed in. -/
abbrev signRole {n : Nat} (m : Model.Msg (Item n) (Body n)) : Role := (withRole (m, [])).1

end Consensus.EpbsGoldilocks.Wire

namespace Consensus.Model.Run

open Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (rho : Run (epbsFamily ep) E)

/-- The messages `a` of duty `d`, each signed in its role when that role and the duty's both select
the key. -/
noncomputable def signedMsgs (v : V) (d : Duty)
    (a : List (Msg (Wire.Item (pubOf E).n) (Wire.Body (pubOf E).n) ×
      List (protoOf (epbsFamily ep) E).Object)) : List (protoOf (epbsFamily ep) E).Object :=
  rho.signedCandidate v d (a.map Wire.withRole)

theorem signedCandidate_withRole (v : V) (d : Duty)
    (a : List (Msg (Wire.Item (pubOf E).n) (Wire.Body (pubOf E).n) ×
      List (protoOf (epbsFamily ep) E).Object)) :
    rho.signedCandidate v d (a.map Wire.withRole) = rho.signedMsgs v d a := by
  rfl

theorem signedMsgs_eq (v : V) (d : Duty)
    (a : List (Msg (Wire.Item (pubOf E).n) (Wire.Body (pubOf E).n) ×
      List (protoOf (epbsFamily ep) E).Object)) :
    rho.signedMsgs v d a = if rho.ownKey v ∈ rho.sel ((protoOf (epbsFamily ep) E).role d) then
        a.filterMap fun (m, cs) =>
          let r := Wire.signRole m
          if rho.ownKey v ∈ rho.sel r then some (.mk (.signed (rho.ownKey v) r) m cs) else none
      else [] := by
  exact ite_congr rfl (fun _ => List.filterMap_map) fun _ => rfl

theorem mem_signedMsgs {v : V} {d : Duty}
    {a : List (Msg (Wire.Item (pubOf E).n) (Wire.Body (pubOf E).n) ×
      List (protoOf (epbsFamily ep) E).Object)} {o : (protoOf (epbsFamily ep) E).Object} :
    o ∈ rho.signedMsgs v d a ↔
      ∃ m cs, (m, cs) ∈ a ∧ rho.ownKey v ∈ rho.sel ((protoOf (epbsFamily ep) E).role d) ∧
        rho.ownKey v ∈ rho.sel (Wire.signRole m) ∧
        o = .mk (.signed (rho.ownKey v) (Wire.signRole m)) m cs := by
  rw [signedMsgs_eq]
  by_cases hk : rho.ownKey v ∈ rho.sel ((protoOf (epbsFamily ep) E).role d)
  · simp [hk, eq_comm]
  · simp [hk]

/-- The candidates the engine signs for an ePBS duty. -/
theorem mem_signedCandidate_msgs {v : V} {d : Duty} {st : Family.Local ep (pubOf E)}
    {o : (protoOf (epbsFamily ep) E).Object} :
    o ∈ rho.signedCandidate v d ((protoOf (epbsFamily ep) E).act st d).2 ↔
      ∃ m cs, (m, cs) ∈ (Family.act st d).2 ∧
        rho.ownKey v ∈ rho.sel ((protoOf (epbsFamily ep) E).role d) ∧
        rho.ownKey v ∈ rho.sel (Wire.signRole m) ∧
        o = .mk (.signed (rho.ownKey v) (Wire.signRole m)) m cs := by
  exact (Eq.to_iff (congrArg (o ∈ ·) (rho.signedCandidate_withRole v d (Family.act st d).2))).trans
    rho.mem_signedMsgs

/-- One duty of an ePBS node, over `Family.act`. -/
theorem dutyStep_msgs (v : V) (nd : Node (protoOf (epbsFamily ep) E)) (d : Duty) :
    rho.dutyStep v nd d =
      if rho.ownKey v ∈ rho.sel ((protoOf (epbsFamily ep) E).role d) then
        releaseAll (protoOf (epbsFamily ep) E) rho.hash (rho.ownKey v)
          ⟨(Family.act nd.st d).1, nd.seen⟩ (rho.signedMsgs v d (Family.act nd.st d).2)
      else (nd, []) := by
  exact ite_congr rfl (fun _ => congrArg (releaseAll (protoOf (epbsFamily ep) E) rho.hash
    (rho.ownKey v) ⟨(Family.act nd.st d).1, nd.seen⟩)
      (rho.signedCandidate_withRole v d (Family.act nd.st d).2)) fun _ => rfl

end Consensus.Model.Run

namespace Consensus.EpbsGoldilocks.CallLog

open Family

/-- `dutyStepLog` over `signedMsgs`. -/
theorem dutyStepLog_msgs {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (y : V) (nd : EngineNode ep E) (d : Duty) :
    dutyStepLog ρ y nd d =
      if ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role d) then
        let a := actLog nd.st d
        let b := releaseAllLog ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedMsgs y d a.1.2)
        (b.1, a.2 ++ b.2)
      else ((nd, []), []) := by
  exact ite_congr rfl (fun _ => congrArg (fun cs =>
    let b := releaseAllLog ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ cs
    (b.1, (actLog nd.st d).2 ++ b.2)) (ρ.signedCandidate_withRole y d (actLog nd.st d).1.2))
    fun _ => rfl

end Consensus.EpbsGoldilocks.CallLog

end
