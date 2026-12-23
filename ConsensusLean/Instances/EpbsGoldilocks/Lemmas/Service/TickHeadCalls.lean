module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # A tick processes only the node's own HEAD ballots

A tick ingests no delivered object: its delivery queue is empty (deliveries run their own events),
its retries are of queued block items (only an item can miss a dependency), and its own records are
objects the node signs or leaves unsigned. A HEAD message call needs an object authentic for the
ballot, signed by the ballot's signer, so every HEAD message call of a tick is on a ballot of the
node's own key (`eventLog_tick_head_own`). -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every queued entry is a block item. -/
def PendItems (L : Local ep p) : Prop := ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i

/-- Every HEAD message call of `log` is on a ballot signed by `k`. -/
def HeadOwn {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (log : List (LogEntry sp)) : Prop :=
  ∀ e ∈ log, ∀ ℓ b, e.cut = .ac ℓ → ℓ.call = .message (.head b) → b.signer = k

/-- Logged cuts with no HEAD message call. -/
theorem HeadOwn.entries {k : Fin p.n} (L : Local ep p) (o : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ ℓ, .ac ℓ ∈ r.2 → ∀ b, ℓ.call ≠ .message (.head b)) : HeadOwn k (entries L o r) := by
  intro e he ℓ b hc hm
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
  cases c with
  | fg _ => cases hc
  | ac ℓ' =>
    cases hc
    exact (hr _ hcm b hm).elim

/-- An object signed by `k` or unsigned. -/
def OwnSigned (k : Fin p.n) (o : Object p.n) : Prop := ∀ k' ro, o.auth = .signed k' ro → k' = k

/-- A node without deliveries queues block items only, and records only objects that it signs or
leaves unsigned, so it calls no HEAD message of another signer. -/
private theorem headOwn_inv (k : Fin p.n) (L₀ : Local ep p) : LogDutyInv L₀ (fun _ => True)
    (fun o _ => (∃ i, o.msg = .item i) ∨ OwnSigned k o)
    fun U ℓ => (PendItems U ∧ U.inbox = []) ∧ HeadOwn (sp := params L₀) k ℓ where
  pending h e he := .inl (h.1.1 e he)
  inbox h e he := by rw [h.1.2] at he; cases he
  drain h := h
  start _ _ h := ⟨⟨h.1.1, rfl⟩, h.2⟩
  step {L _ _ _} s h := by
    classical
    refine ⟨?_, List.forall_mem_append.mpr ⟨h.2, ?_⟩⟩
    · cases s with
      | defer o ds pd _ _ hpd hm =>
        refine ⟨fun e he => ((hpd e).mp he).elim (h.1.1 e) fun he => ?_, h.1.2⟩
        obtain ⟨i, _, _, _, hi, _⟩ := hm
        exact he ▸ ⟨i, hi⟩
      | drop e => exact ⟨fun x hx => h.1.1 x (List.erase_subset hx), h.1.2⟩
      | take o ds pd _ _ hpd => exact ⟨fun x hx => h.1.1 x (hpd hx), h.1.2⟩
      | _ => exact h.1
    · cases s with
      | message o m h g =>
        obtain ⟨o, _, -, hm, ha, -, -, ho⟩ := h.object
        intro e he ℓ b hc hb
        cases List.mem_singleton.mp he
        cases hc
        cases hb
        rcases ho with ⟨i, hi⟩ | ho
        · cases hi.symm.trans hm
        · exact ho b.signer _ ha
      | attestation o a =>
        intro e he ℓ b hc hb
        cases List.mem_singleton.mp he
        cases hc
      | block o ds B d _ _ _ _ hs =>
        refine HeadOwn.entries (declared L d) _ _ ?_
        rcases onBlock_cases (S := declared L d) hs with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
          simp [h, Goldilocks.Node.acCall]
      | _ => exact List.forall_mem_nil _
  own {L _ _ _ _} s _ h := by
    refine ⟨by cases s <;> exact h.1, List.forall_mem_append.mpr ⟨h.2, ?_⟩⟩
    cases s with
    | offer => exact List.forall_mem_nil _
    | _ =>
      intro e he ℓ b hc hb
      cases List.mem_singleton.mp he
      cases hc
      try cases hb

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem signedMsgs_ownSigned (y : V) (d : Duty) (cands) :
    ∀ c ∈ ρ.signedMsgs y d cands, OwnSigned (ρ.ownKey y) c := by
  intro c hc k' ro ha
  rw (config := {transparency := .default}) [Model.Run.signedMsgs_eq] at hc
  split at hc
  · obtain ⟨⟨m, cs⟩, -, hm⟩ := List.mem_filterMap.mp hc
    dsimp only at hm
    split at hm
    · cases hm
      cases ha
      rfl
    · cases hm
  · cases hc

theorem tickLog_headOwn (nd : EngineNode ep E) (y : V) (t : Time)
    (h : PendItems nd.st) (hin : nd.st.inbox = []) :
    HeadOwn (ρ.ownKey y) (tickLog ρ nd y t).2 := by
  have hI := headOwn_inv (ρ.ownKey y) nd.st
  have hE : EventInd ρ y (fun _ => True) nd fun u _ ℓ cs => ((PendItems u.st ∧ u.st.inbox = []) ∧
      HeadOwn (sp := params nd.st) (ρ.ownKey y) ℓ) ∧ ∀ c ∈ cs, OwnSigned (ρ.ownKey y) c :=
    { record := fun _ _ _ c _ d h => ⟨hI.recordOwn h.1 d (.inr (h.2 c List.mem_cons_self)),
        fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
      skip := fun _ _ _ _ _ _ h => ⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
      act := fun _ _ _ d _ h => ⟨hI.act h.1 trivial, by
        erw [ρ.signedCandidate_withRole]
        exact signedMsgs_ownSigned ρ y d _⟩
      gossip := fun _ _ _ t h => ⟨h.1, fun c hc k' ro ha => by
        obtain ⟨mc, -, rfl⟩ := List.mem_map.mp hc
        cases ha⟩ }
  by_cases hw : E.awake y t = true
  · exact (hE.tick hw (fun _ _ => trivial) ⟨⟨⟨h, hin⟩, List.forall_mem_nil _⟩,
      List.forall_mem_nil _⟩).1.2
  · rw [tickLog_of_asleep hw]
    exact List.forall_mem_nil _

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Every HEAD message call of a tick is on one of the node's own ballots.** -/
theorem eventLog_tick_head_own {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick y t))
    {e : LogEntry (params (Reads.atCut r y j))} (hej : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {b : HeadVote (Fintype.card V)} (hm : ℓ.call = .message (.head b)) :
    b.signer = r.2.ownKey y := by
  have hP : PendItems (Reads.atCut r y j) := by
    intro q hq
    rcases (pendingOK_iff _).mp (pendingOK_atCut hv y j).1 q hq with ⟨i, _, _, _, hi, -⟩ | hs
    · exact ⟨i, hi⟩
    · obtain ⟨i, -, hi, -, -⟩ := (stale_iff _ _).mp hs
      exact ⟨i, hi⟩
  have hin : (Reads.atCut r y j).inbox = [] :=
    ((FGProjection.RunCuts.queues_iff r.2).mp (FGProjection.RunCuts.runQueues r.2 j y)).2
      (localDuty_selected hv y)
  unfold eventLog at hej
  rw [he] at hej
  simp only [ite_true] at hej
  exact tickLog_headOwn r.2 _ y t hP hin e hej ℓ b hc hm

end Consensus.EpbsGoldilocks

end
