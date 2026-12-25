module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledEvent
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledForward
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # Final events

A delivery ends final (`deliver_final`): its receive duty drains, and so does its release. A tick
ends final too (`tick_final`): after the release, only the records of drained candidates, of an own
attestation and of the gossip follow. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public} {V : Type} [Fintype V] [DecidableEq V]

/-- Every validator has the roles that all have. -/
private theorem selected {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {ro : Role} (h : selection ep (Fintype.card V) ro = .fixed Finset.univ) :
    r.2.ownKey v ∈ r.2.sel ro := by
  have := hv.selValid ro
  change (selection ep (Fintype.card V) ro).Admits (r.2.sel ro) at this
  rw [h] at this
  rw [show r.2.sel ro = Finset.univ from this]
  exact Finset.mem_univ _

/-- **A delivery ends final** from a node that is idle at the delivery's time. -/
theorem deliver_final {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (o : (protoOf (epbsFamily ep) r.1).Object)
    {t : Time} {s : Nat} (h : Idle s { nd.st with time := t }) (hin : nd.st.inbox = []) :
    Final s (r.2.deliver nd v o t).1.st := by
  rw (config := { transparency := .default }) [r.2.deliver_eq]
  apply gossip_final
  change Final s (r.2.runDuties v _ [.receive t, .release]).1.st
  rw (config := { transparency := .default }) [r.2.runDuties_cons, r.2.runDuties_cons,
    r.2.runDuties_nil]
  have h₁ := (duty_final r v (nd := ⟨(protoOf (epbsFamily ep) r.1).process nd.st o
    (digests r.2.hash o), nd.seen ++ [o]⟩) (selected hv v rfl) (receive_final (o := o)
      (ds := digests r.2.hash o) ⟨⟨⟨h.chain, h.headers.keep⟩, h.slot, h.locks, h.items⟩, h.outbox,
        SameReads.quiet {} h.quiet, h.forwards⟩ (by change nd.st.inbox ++ _ = _; rw [hin]; rfl))).1
  exact (duty_final r v (selected hv v rfl) (release_final h₁.toInSlot h₁.good h₁.blocked)).1

/-! ## Ticks -/

/-- **The draining tail of a tick ends final.** -/
private theorem tail_final {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {s : Nat} {t : Time} {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (h : Pre s t nd.st) :
    Final s (r.2.runDuties v nd [.receive t, .release, .attest, .retry]).1.st := by
  rw (config := { transparency := .default }) [r.2.runDuties_cons, r.2.runDuties_cons,
    r.2.runDuties_cons, r.2.runDuties_cons, r.2.runDuties_nil]
  have h₁ := h.duty r v h.receive
  obtain ⟨h₂, a₂⟩ := duty_final r v (d := .release) (selected hv v rfl)
    (release_final h₁.toInSlot h₁.good fun ha => by rw [h₁.atTick] at ha; cases ha)
  replace a₂ := a₂.trans ((release_fields _).2.2.2.trans h₁.atTick)
  have h₃ : Final s (r.2.dutyStep v (r.2.dutyStep v (r.2.dutyStep v nd (.receive t)).1
      .release).1 .attest).1.st := by
    by_cases hk : r.2.ownKey v ∈ r.2.sel ((protoOf (epbsFamily ep) r.1).role .attest)
    · exact (duty_final r v hk (attest_final h₂ a₂).1).1
    · rw (config := { transparency := .default }) [r.2.dutyStep_msgs, ite_eq_right hk]
      exact h₂
  exact (duty_final r v (selected hv v rfl) (retry_final h₃ h₃.good)).1

/-- The start of the slot of a time from `0` on. -/
private theorem ts_slot (L : Local ep p) {t : Time} (ht : 0 ≤ t) :
    (params L).ts ((params L).slot t) = t - t % (4 * p.ΔAC) := by
  have he := ProtocolBlocks.slot_eq (params L) ht
  change 4 * p.ΔAC * ((params L).slot t : Int) = _
  rw [he, Int.emod_def, Int.sub_sub_self]
  rfl

/-- At the start of a slot the AC tick changes nothing. -/
theorem tick_slotStart {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) {t : Time}
    (self : Fin sp.n) (ht : sp.ts (sp.slot t) = t) : AC.tick sp A Φ t self = (A, []) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have h1 : t ≠ sp.ts (sp.slot t) + sp.Δ := by rw [ht]; exact (lt_add_of_pos_right _ hΔ).ne
  have h2 : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := by
    rw [ht]; exact (lt_add_of_pos_right _ (mul_pos two_pos hΔ)).ne
  exact AC.tick_ind sp (Q := (· = (A, []))) rfl (absurd · h1) (absurd · h2) (absurd · h2)

/-- **A tick duty at a slot start on a final node** leaves a final node with safe candidates. -/
private theorem tick_slotStart_final {s : Nat} {t : Time} {L : Local ep p} (h : Final s L)
    (hp : Pre s t L) (hts : (params L).ts ((params L).slot t) = t) :
    Final s (act L (.tick t)).1 ∧ ∀ c ∈ (act L (.tick t)).2, FinalCand (act L (.tick t)).1 c.1 := by
  have he := tick_slotStart (sp := params L) (eraseState L.node.ac) (acFrame L) L.key hts
  let U := publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
    [(Goldilocks.Node.acCall L.key L.node t .tick).2])
  have hac : U.node.ac = L.node.ac := (congrArg Prod.fst he).trans h.headers.eraseState_eq
  have hU : SameReads L U := { ac := hac ▸ AC.walkAgree_refl _ }
  have ho : U.outbox ⊆ L.outbox := fun c hc => (mem_publish_outbox hc).resolve_right
    fun ⟨l, hl, e, hel, _⟩ => by
      obtain rfl := Goldilocks.Cut.ac.inj (List.mem_singleton.mp hl)
      change e ∈ (AC.tick (params L) (eraseState L.node.ac) (acFrame L) t L.key).2 at hel
      rw [he] at hel
      cases hel
  exact drain_final (U := U) (hp.good.same hU ho)
    ⟨stored_inv.own (.tick L t) h.toStored, h.slot,
      AC.lockSlot_acCall h.chain h.locks _ (hp.time ▸ h.slot.le) _, h.items⟩ (hU.quiet h.quiet)
    fun ha => by cases ha.symm.trans hp.atTick

/-- **The proposal duty at a slot start** and its record keep the state before the release. -/
private theorem propose_pre (r : (epbsSystem ep V).Run) (v : V) {s : Nat} {t : Time}
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (s' : Nat) (h : Pre s t nd.st)
    (hF : Final s nd.st) : Pre s t (r.2.dutyStep v nd (.propose s')).1.st := by
  obtain ⟨hP, hq, ho⟩ := h.propose hF s'
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  split
  · have hl : (r.2.signedMsgs v (.propose s') (Family.act nd.st (.propose s')).2).length ≤ 1 := by
      rw (config := { transparency := .default }) [Model.Run.signedMsgs_eq]
      split <;>
        exact (List.length_filterMap_le _ _).trans (FGProjection.Calls.act_propose_length nd.st s')
    revert hl
    generalize r.2.signedMsgs v (.propose s') (Family.act nd.st (.propose s')).2 = cs
    intro hl
    match cs, hl with
    | [], _ => exact hP
    | [o], _ =>
      simp only [releaseAll]
      split
      · exact hP.record o _ (good_note hq ho _ _)
      · exact hP
  · exact h

/-- **A tick ends final** from a node that is idle at the tick's time. -/
theorem tick_final {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} {t : Time} {s : Nat} (ht0 : 0 ≤ t)
    (h : Idle s { nd.st with time := t }) (hin : nd.st.inbox = []) :
    Final s (r.2.tick nd v t).1.st := by
  set nd₀ : Model.Node (protoOf (epbsFamily ep) r.1) :=
    ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩ with hnd
  have hF₀ : Final s nd₀.st := ⟨⟨⟨⟨AC.nodeChain_keep h.chain rfl rfl, h.headers.keep⟩, h.slot,
    AC.lockSlot_keep h.locks rfl rfl, h.items⟩, h.outbox,
    h.quiet.of_inputs rfl rfl rfl rfl rfl rfl rfl, h.forwards⟩, nofun⟩
  cases hw : r.1.awake v t
  · rw [r.2.tick_of_asleep nd v t hw]
    exact hF₀
  have hP₀ : Pre s t nd₀.st := ⟨hF₀.toInSlot, hF₀.good, rfl, hin, rfl⟩
  rw [r.2.tick_of_awake nd v t hw]
  apply gossip_final
  have hΔ := (Model.pubOf r.1).ΔAC_pos
  change Final s (r.2.runDuties v nd₀ ([.tick t] ++
    (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
    (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
    [.receive t, .release, .attest, .retry])).1.st
  have htick := hP₀.duty r v hP₀.tick
  split_ifs with hp ho ho
  · rw [hp.2] at ho
    linarith
  · change Final s (r.2.runDuties v nd₀ (.tick t :: .propose _ ::
      [.receive t, .release, .attest, .retry])).1.st
    rw (config := { transparency := .default }) [r.2.runDuties_cons, r.2.runDuties_cons]
    exact tail_final hv v (propose_pre r v _ htick (duty_final r v (selected hv v rfl)
      (tick_slotStart_final hF₀ hP₀ (by rw [ts_slot nd₀.st ht0, hp.2, sub_zero]))).1)
  · change Final s (r.2.runDuties v nd₀ (.tick t :: .offer _ ::
      [.receive t, .release, .attest, .retry])).1.st
    rw (config := { transparency := .default }) [r.2.runDuties_cons, r.2.runDuties_cons]
    refine tail_final hv v (htick.duty r v (htick.offer ?_ _))
    change (params nd₀.st).ts ((params nd₀.st).slot t) + r.1.ΔAC < t
    rw [ts_slot nd₀.st ht0, ho]
    linarith
  · change Final s (r.2.runDuties v nd₀ (.tick t :: [.receive t, .release, .attest, .retry])).1.st
    rw (config := { transparency := .default }) [r.2.runDuties_cons]
    exact tail_final hv v htick

end Consensus.EpbsGoldilocks.Family

end
