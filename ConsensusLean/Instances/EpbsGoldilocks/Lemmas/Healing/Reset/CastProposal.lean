module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

/-! # The honest proposal at the deadline casts of its slot, in a frame window

In a healthy run with a frame window around an honest proposal `Q`'s slot start and its deadline
cast, the proposer's own acceptance of `Q` puts it at height at least `M − 1`, above the
justified height (`own_proposal_height_index_of_healthy`), so `Q` is viable in the proposer's store
(`proposal_post_viable`). Hence every honest call store of the window has its finalized block below
`Q` (`proposal_floor_of_window`, from the proposer's store after the acceptance), and at an honest
deadline cast of `Q`'s slot `Q` is a viable head of the cast frame (`proposal_cast_viableHead`).
Every FULL edge below `Q` in such a cast frame is ready in the cast's input, with a sample strictly
before the cast (`cast_fullLine_ready`): the caster accepted `Q` strictly before the deadline, and
its store then held the FULL child of each such edge, whose parent is ready there
(`full_parent_ready`). Only the window's pinned top height and justification are used; no HEAD
unanimity. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks FGProjection.RunCuts

/-- **The proposer's store after accepting its own proposal**: in a frame window around the slot
start, it holds `Q`, and `Q` is viable there. -/
private theorem proposal_post_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : RunHealthy r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot ≤ hi) :
    r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) ∧ lo ≤ evtTime r i ∧ evtTime r i ≤ hi ∧
      ∃ q < (eventLog r (r.2.key Q.proposer) i).length,
        Q ∈ (fgBeforeCall r (r.2.key Q.proposer) i q).tree ∧
          (fgBeforeCall r (r.2.key Q.proposer) i q).IsViable Q := by
  obtain ⟨q, e, ht, he, hc, hn, hh1, hh2⟩ := own_proposal_height_index_of_healthy hh hQ
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (ht.trans_le (le_add_of_nonneg_right r.1.ΔAC_pos.le)) hf)
  have hl : lo ≤ evtTime r i := ht ▸ hlo
  have hih : evtTime r i ≤ hi := ht ▸ hhi
  obtain ⟨hM, htop, -⟩ := hW _ i q (by omega) hyi hl hih
  have hQpost : Q ∈ (fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).tree := by
    obtain ⟨-, -, -, -, -, -, hb, -, -⟩ :=
      Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
    change (fgBeforeCall r (r.2.key Q.proposer) i (q + 1)).blocks Q.root = some Q
    rw [hb, Function.update_self]
    rfl
  exact ⟨hyi, hl, hih, q + 1, hn, hQpost, isViable_of_frameWindow hW hh.clean hn hyi hl hih hQpost
    (by omega) fun ht' hEq => by have := htop.2 ht'; omega⟩

/-- **The finalized block of every honest call store of the window is below the honest
proposal** (`floor_anc_of_frameWindow` from the proposer's store after the acceptance, where `Q`
is viable). -/
theorem proposal_floor_of_window {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : RunHealthy r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot ≤ hi)
    {y : V} {j p : Nat} (hp : p < (eventLog r y j).length)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hyl : lo ≤ evtTime r j) (hyh : evtTime r j ≤ hi) :
    Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
  obtain ⟨hyi, hl, hih, q, hn, hQpost, hV⟩ := proposal_post_viable hW hh hQ hlo hhi
  exact floor_anc_of_frameWindow hW hh.clean hn hp hyi hy hl hih hyl hyh hQpost hV
    hh.healthy.certsAgree

/-- **The floor of the deadline cast**: at an honest deadline cast of `Q`'s slot inside the window,
every call store of the cast event has its finalized block below `Q`. -/
theorem cast_floor_below_proposal {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : RunHealthy r g)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length, Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
  intro y j q h hq hh' _ ht hy p hp
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjt := (head_cast_sends hh.clean.1 hq hh').2.1
  exact proposal_floor_of_window hW hh hQ hlo (by linarith only [hhi, hΔ]) hp (hjt ▸ hy)
    (by linarith only [hjt, ht, hlo, hΔ]) (hjt.trans ht ▸ hhi)

/-- **The honest proposal is a viable head of an honest deadline cast frame of its slot**
(D1's viability conjunct): in a healthy run served through the cast, with a frame window around
the slot start and the cast. -/
theorem proposal_cast_viableHead {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : RunHealthy r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) :
    Q ∈ q.frame.viableHeads := by
  have hv := hh.clean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmem := proposal_mem_cast_frame hh hnet hQ hs0 hg hq hh' ht hy hz
    (cast_floor_below_proposal hW hh hQ hlo hhi y j q h hq hh' hhs ht hy)
  have hjt := (head_cast_sends hv hq hh').2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  obtain ⟨hyi, hl, hih, q₀, hn, hQpost, hV⟩ :=
    proposal_post_viable hW hh hQ hlo (by linarith only [hhi, hΔ])
  obtain ⟨p, hp, hf, hfg⟩ := fgAtCast_of_frameWindow hv hW hh.clean
    (lineHeight_of_viable hW hh.clean hn hyi hl hih hQpost hV) hh.healthy.certsAgree hq hh' hyj
    (by linarith only [hjt, ht, hlo, hΔ]) (hjt.trans ht ▸ hhi)
  rw [hf] at hmem ⊢
  obtain ⟨X, ⟨hX, hFX⟩, hXe⟩ := hmem
  -- `X` is `Q`: both are held, with one root
  obtain rfl : X = Q := (honestBlocks_coherent hh.clean).1
    (fgBeforeCall_honestBlocks hv (isCall_of_log_index hp).1 hyj hX)
    (fgBeforeCall_honestBlocks hv (isCall_of_log_index hn).1 hyi hQpost)
    (congrArg Block.root hXe : (eraseBlock X).root = Q.root)
  exact ⟨X, ⟨hX, hFX, (hfg hX).1⟩, hXe⟩

/-- **`hReady` at one deadline cast, from its floors** (no frame window): when every call
store of this honest deadline cast of `Q`'s slot has its finalized block below `Q` (`hfloor`),
every FULL edge `⟨C, FULL⟩` below `⟨Q, PENDING⟩` in the cast frame is ready in every state keeping
the cut's envelopes and observations, with a sample
strictly before the cast. The caster accepted `Q` strictly before the deadline
(`proposal_accepted_before_deadline`); its store after that acceptance holds `Q`'s line, so the
FULL child of `C` on it, and a stored FULL child makes its parent ready (`full_parent_ready`), with
the sample stamped by that earlier cut. -/
theorem cast_fullLine_ready_of_floor_at {g z : Time} (hh : RunHealthy r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hfloor : ∀ p < (eventLog r y j).length, Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q) :
    let L := (Reads.atCut r y j).node.ac
    ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ L.observations, x ∈ A.observations) →
      ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id := by
  intro L A hEnv hObs C hC hpath
  have hv := hh.clean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  have hjt := (head_cast_sends hv hq hh').2.1
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hc := isCall_of_log_index hp
  have hjl : j < r.2.events.length := hc.1
  -- the caster accepted `Q` strictly before the deadline
  obtain ⟨-, hF0⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p)
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) hjl hjy
  have hfl0 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F Q :=
    (Goldilocks.Anc.mono hsubH hF0).trans (hfloor p hp)
  obtain ⟨hacc, -⟩ := proposal_own_accept hv hh.clean.2 hQ hs0
  obtain ⟨a, haj, hA, hat⟩ := proposal_accepted_before_deadline hh hnet hQ (Or.inl hacc) hg hjy
    hc (by rw [hjt, ht]; exact hzQ) (by rw [hjt, ht]) hfl0
  have haj' : a < j := haj.lt_of_ne fun h => hat.ne (h ▸ hjt.trans ht)
  have hal : a < r.2.events.length := by omega
  have hmq : r.2.cutTime (a + 1) < q.time := ht ▸ hat
  have hym : r.2.point.HonestAt y (r.2.cutTime (a + 1)) := fun hf' =>
    hy (r.2.point.faultyAt_mono hmq.le hf')
  have hQm := Family.accept_tree hv hA
  have hsubm := store_subset_honestBlocks hv (by omega : a + 1 ≤ r.2.events.length) hym
  have hcoh := honestBlocks_coherent hh.clean
  -- the FULL child of `C` on `Q`'s line in the cast frame
  have hΦH : (fgBeforeCall r y j p).toFrame.tree ⊆ HonestBlocks r := fun X hX => hsubH hX.1
  have hroot : Set.InjOn Goldilocks.Block.root (fgBeforeCall r y j p).toFrame.tree :=
    hcoh.1.mono hΦH
  have hQq := proposal_mem_cast_frame hh hnet hQ hs0 hg hq hh' ht hy (ht ▸ hzQ) hfloor
  rw [hf] at hC hpath hQq
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨Q₀, hQ₀, hQe⟩ := hQq
  rcases hpath.cases_head with heq | ⟨x, ⟨B', ⟨B, hB, rfl⟩, hBr, hst | ⟨-, D', ⟨D, hD, rfl⟩,
    hDr, hbind⟩⟩, htail⟩
  · cases congrArg Node.status heq
  · cases hst.1
  have hQr : Q₀.root = Q.root :=
    (congrArg Goldilocks.Block.root hQe : (eraseBlock Q₀).root = Q.root)
  have hDQ := anc_of_erased_extends hroot hD hQ₀ hDr hQr htail
  have hBQ : (fgBeforeCall r y j p).toFrame.Anc B Q₀ :=
    ((show (fgBeforeCall r y j p).toFrame.Anc B B from .refl).tail ⟨hB, hD, hbind.1⟩).trans hDQ
  obtain rfl : Q₀ = Q := hcoh.1 (hΦH hQ₀) (hsubm hQm) hQr
  -- the caster's store after the acceptance holds that edge
  have hBm := anc_mem_left (store_anc_of_honest_anc hcoh hsubm (hBQ.mono hΦH) hQm) hQm
  have hDm := anc_mem_left (store_anc_of_honest_anc hcoh hsubm (hDQ.mono hΦH) hQm) hQm
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := full_parent_ready hv (by omega : a + 1 ≤ r.2.events.length)
    hDm hbind.1 hBm hbind.2.2
  have hBC : B = C₀ := hroot hB hC₀ hBr
  subst hBC
  have hwq : w < q.time := (sample_time_le_cut r.2 hv y (by omega) hw).trans_lt hmq
  exact ⟨P, ⟨u, hEnv _ (envelope_mono r.2 hv y (by omega : a + 1 ≤ j) hjl.le hu)⟩, hb, w, hwq,
    hObs _ (samples_mono r.2 y (by omega : a + 1 ≤ j) hw)⟩

/-- **The readiness of the deadline cast**: at an honest deadline cast of `Q`'s slot inside the
window, every FULL edge below `⟨Q, PENDING⟩` in the cast frame is ready in every state keeping the
cut's envelopes and observations, with a sample strictly before the cast
(`cast_fullLine_ready_of_floor_at` with `cast_floor_below_proposal`). -/
theorem cast_fullLine_ready {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hh : RunHealthy r g)
    (hnet : NetService r g z) {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q)
    (hs0 : 0 < Q.slot) (hg : max g 0 ≤ slotStart r Q.slot)
    (hlo : lo ≤ slotStart r Q.slot) (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi)
    (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id :=
  fun y j q h hq hh' hhs ht hy => cast_fullLine_ready_of_floor_at hh hnet hQ hs0 hg hzQ hq hh'
    hhs ht hy (cast_floor_below_proposal hW hh hQ hlo hhi y j q h hq hh' hhs ht hy)

end Consensus.EpbsGoldilocks

end
