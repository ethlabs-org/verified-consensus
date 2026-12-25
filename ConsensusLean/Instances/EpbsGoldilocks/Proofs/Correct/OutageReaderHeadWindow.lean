module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageHolderCastResolved
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The in-window outage reader head

The raw head at a post-recovery read cut extends the source read `a` when the scored declaration's
voting deadline is inside the arming window: the walk follows a strict, unique, resolved majority
above `a` (`headReadAtCut_extends_of_majority`). Every honest ballot of the scored slot is cast by
its deadline and served, with its block, strictly before the support cutoff, so it is held and
resolved at the cut; counting at the read time, the participants are ready holders or outage
opponents with fewer opponents than holders, and each holder's cast extends `a` by the slot-indexed
carry (at the first restored slot through its awake clause, from readiness at the cast deadline).
The anchor comparison, the domain along the anchor-to-`a` path and the split clause are the named
input `OutageReaderHeadDomain`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A strict unique resolved majority above `a` from the holders' votes.** In a slot-`σ` ⊤
view of a reader's pool at cut `k`, when the participants are holders `H` (honest at the cut) or
opponents `O`, fewer opponents than holders, and every holder has a resolved vote above `a`,
the holders are a strict majority, each with a unique held ballot, resolved and above `a`. -/
private theorem head_majority_of_resolved_holders {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {k σ : Nat} (hk : k ≤ r.2.events.length)
    {Φ : Frame (Fintype.card V)} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    (hcount : O.card < H.card)
    (honest : ∀ q ∈ H, r.2.point.HonestAt (r.2.key q) (r.2.cutTime k))
    (hcover : ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).participants ⊆ H ∪ O)
    (votes : ∀ q ∈ H, ∃ v ∈ ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).support,
      v.signer = q ∧ Extends Φ a v.target) :
    let W := (Reads.atCut r y k).node.ac.headView Φ σ ⊤
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ W.participants ∧
      W.participants.card < 2 * S.card ∧
      ∀ q ∈ S, ∃ c ∈ W.held, c.signer = q ∧ c ∈ W.support ∧ Extends Φ a c.target ∧
        ∀ d ∈ W.held, d.signer = q → d = c := by
  intro W
  have held {v} (hv : v ∈ W.support) : v ∈ W.held := (AC.mem_read_support.mp hv).1
  have hsub : H ⊆ W.participants := fun q hq =>
    let ⟨v, hvs, hvq, _⟩ := votes q hq
    Finset.mem_image.mpr ⟨v, held hvs, hvq⟩
  refine ⟨H, hsub, ?_, fun q hq => ?_⟩
  · have h1 : W.participants.card ≤ (H ∪ O).card := Finset.card_le_card hcover
    have h2 := Finset.card_union_le H O
    omega
  · obtain ⟨v, hvs, hvq, hva⟩ := votes q hq
    refine ⟨v, held hvs, hvq, hvs, hva, fun w hw hwq => ?_⟩
    obtain ⟨u, hu, hws⟩ := AC.mem_headView_held hw
    obtain ⟨u', hu', hvs'⟩ := AC.mem_headView_held (held hvs)
    obtain ⟨i, -, hi⟩ := pool_ballot_emitted hv hk hu (hwq.symm ▸ honest q hq)
    obtain ⟨i', -, hi'⟩ := pool_ballot_emitted hv hk hu' (hvq.symm ▸ honest q hq)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) w v i i' hi hi'
      (hwq.trans hvq.symm) (hws.trans hvs'.symm)

open Classical in
/-- **The outage raw head extends the source read at one post-recovery read** (run-local). Let
`m` be the last slot whose update time is by the read, so the scored slot is `m + 1`, after the
first restored one. The participants of its ⊤ view are ready holders at the read time or outage
opponents, fewer than the holders. Each holder cast by its deadline, above `a`, and post-stop
service resolved that ballot before the support cutoff (`holder_cast_resolved_at_read`). The
anchor and domain conditions at this read are the triple `domain`. -/
theorem outageReaderHead_at_read {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} {x y : V} {t : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    let j₁ := outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i → j₁ < v.slot →
      RunExtends r a v.target) →
    (Extends Φ ⟨Φ.F.root, .pending⟩ a →
      (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))) →
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k) := by
  intro hn' j₁ k a L sp Φ s an hcarry domain hfloor
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨hT, hlag, hstop, budget⟩ := outage_times hout
  have hb₁ : 0 ≤ b₁ := by
    have : 0 ≤ (4 * (ep.k : Time) + 6) * r.1.ΔAC := by positivity
    linarith
  -- the last update by the read
  have h6 : 0 ≤ t - 6 * r.1.ΔAC := by linarith
  let m := sp.slot (t - 6 * r.1.ΔAC)
  have hm₁ : 4 * r.1.ΔAC * (m : Int) ≤ t - 6 * r.1.ΔAC :=
    (ProtocolBlocks.ts_le_iff_le_slot sp h6 (m : Int)).mpr le_rfl
  have hm₂ : t - 6 * r.1.ΔAC < 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) := lt_of_not_ge fun hc => by
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp h6 ((m + 1 : Nat) : Int)).mp hc
    change ((m + 1 : Nat) : Int) ≤ (m : Int) at h
    omega
  have hmS : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) = 4 * r.1.ΔAC * (m : Int) + 4 * r.1.ΔAC := by
    push_cast; ring
  have hdu : updateTime r m ≤ t := by unfold updateTime; linarith
  have hud : t < updateTime r m + 4 * r.1.ΔAC := by unfold updateTime; linarith
  have hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := by linarith
  have hj : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ m :=
    (outageRestoredLabel_spec (sp := clock ep (Model.pubOf r.1) hn) hT hlag hstop budget).2 m hb
  have above {v : HeadVote (Fintype.card V)} {i : Nat} (hE : EmittedAt r v i)
      (hvm : v.slot = m + 1) : RunExtends r a v.target := hcarry v i hE (by
    rw [hvm]; exact Nat.lt_succ_of_le hj)
  -- the raw head scores slot `m + 1`
  obtain ⟨g, hg, -⟩ := update_tick hv hy hdu hud.le
  obtain ⟨hc₁, hc₂⟩ := readClock hv hg hdu hud
  unfold updateTime at hc₁ hc₂
  have hW := (scoreView_eq (sp := sp) L.node.ac Φ (t := L.time) (m := m)
    (show 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ L.time by
      rw [hmS]; exact (by linarith : _ ≤ _ + 6 * r.1.ΔAC).trans hc₁)
    (show L.time < 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) + 2 * r.1.ΔAC from
      hc₂.trans_le (by push_cast; linarith))).1
  have hk : HonestCut r y k := honestCut_endCut hv hy.1 hy.2.2.1
  have hkt : r.2.cutTime k ≤ t := cutTime_endCut_le hv hy.1
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  have hη : 31 * r.1.ΔAC ≤ η := by
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    change 31 * r.1.ΔAC ≤ (12 * (ep.k : Time) + 7) * r.1.ΔAC
    nlinarith
  have hm₀ : 0 ≤ 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) := by positivity
  obtain ⟨hcover, -⟩ := outage_declaration_signers (z := t) hv hk.1
    (D := L.node.ac.headView Φ (m + 1) ⊤) (fun a ha => by
      obtain ⟨u, hu, hs⟩ := AC.mem_headView_held ha
      exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)⟩)
    (max_le hm₀ (by linarith)) hkt
  have hne : (r.2.sel (.c1 (m + 1))).Nonempty := Finset.card_pos.mp
    (Compat.headCommittee_card hv (m + 1) ▸
      lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos)
  obtain ⟨hcount, -⟩ := outage_vote_signer_counts hout (m + 1) t hy.2.1 hne
    ⟨max_le (by linarith) (by linarith), by linarith⟩
  obtain ⟨d1, d2, d3⟩ := domain hfloor
  refine headReadAtCut_extends_of_majority ⟨d1, d2, d3, ?_⟩
  rw [hW]
  have ready {q} (hq : q ∈ (r.2.sel (.c1 (m + 1))).filter fun q => r.2.key q ∈
      (r.2.point.retain t).readyAt (max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)) t) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2
  refine head_majority_of_resolved_holders hv hk.1 hcount
    (fun q hq hf => (ready hq).1 (r.2.point.faultyAt_mono hkt hf)) hcover fun q hq => ?_
  have honest (u : Time) (hu : u ≤ t) : r.2.point.HonestAt (r.2.key q) u :=
    fun hf => (ready hq).1 (r.2.point.faultyAt_mono hu hf)
  have hvote : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC ≤ t := by linarith
  obtain ⟨v, i, hE, hvq, hvm, hsupp⟩ := holder_cast_resolved_at_read clean post hb hy hdu hud.le
    (a := a) hfloor (Finset.mem_filter.mp hq).1
    ⟨honest _ hvote, fun u hu hu' => (ready hq).2 u ((max_le_max_left 0 (by
      change _ ≤ 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC - 19 * r.1.ΔAC - 1
      have := le_max_right ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      have := Int.add_one_le_iff.mpr hΔ
      linarith)).trans hu) (hu'.trans hvote)⟩
    (honest _ hdu) fun v i hE _ hvm => above hE hvm
  obtain ⟨B, hB, hBr, -⟩ := (AC.headStamp_lt_iff.mp (AC.mem_read_support.mp hsupp).2).1
  have hFΦ : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  exact ⟨v, hsupp, hvq, extends_of_eraseFrame (runExtends_to_frame hv clean.2
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
    (store_subset_honestBlocks hv hk.1 hk.2) (root_of_extends ⟨Φ.F, hFΦ, rfl⟩ hfloor)
    ⟨B, hB, hBr⟩ (above hE hvm))⟩

end Consensus.EpbsGoldilocks.Correct

end
