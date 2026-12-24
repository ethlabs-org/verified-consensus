module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Regular confirmation and the first successor

The regular read counts a seat only if it holds a single ballot from that seat. If the
successor view's held names relay back to the reader (as themselves or equivocations),
that seat cannot equivocate in the successor view either. This matters because a wildcard
scores for the competing branch too: preserving just the score for the majority branch
does not suffice. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family in
/-- The freeze of a cast of slot `s + 1` is `ts(s) + 3Δ`. -/
private theorem freeze_successor {ep : EpbsParams} {p : Model.Public} {L : Local ep p} {t : Time}
    {s : Nat} (hs : (params L).slot t = s + 1) :
    Goldilocks.AC.freeze (params L) ((params L).slot t) = 4 * p.ΔAC * s + 3 * p.ΔAC := by
  rw [hs]
  unfold Goldilocks.AC.freeze
  rw [show ((s + 1 : Nat) : Int) - 1 = s by omega]
  rfl

open Family in
/-- The event of a cast of slot `s + 1` is an honest call at or after `ts(s) + 4Δ`, with no restart
of the caster after `ts(s)`. -/
private theorem successor_cast_call {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {b : HeadVote (Fintype.card V)}
    {j s : Nat} (hb : EmittedAt r b j) (hbs : b.slot = s + 1) :
    r.2.point.HonestAt (r.2.key b.signer) (evtTime r j) ∧ IsCall r (r.2.key b.signer) j ∧
      (∀ k ≤ j, RestartAt r (r.2.key b.signer) k → evtTime r k ≤ 4 * r.1.ΔAC * s) ∧
      4 * r.1.ΔAC * s + 4 * r.1.ΔAC ≤ evtTime r j := by
  obtain ⟨q, hq, hqb, hh⟩ := emittedAt_iff.mp hb
  obtain ⟨⟨-, hjl, c, hc, -⟩, ht, hlow, -⟩ := head_cast_sends hv hq hqb
  have hrs := head_cast_restarts hv hq hqb
  rw [hbs, Nat.add_sub_cancel] at hrs
  rw [hbs] at hlow
  push_cast at hlow
  exact ⟨ht ▸ hh, ⟨hjl, List.ne_nil_of_mem hc⟩, hrs, by linarith⟩

open Family Model in
/-- A ballot pooled by an honest successor by its cast reaches a bounded regular read as
itself or a capped equivocation. The ordinary freeze relay does not cover these late names. -/
theorem regularRead_holds_of_admitted_by_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hi : r.2.point.HonestAt w (evtTime r i)) (hs : SendOrAdmitAt r w i (.head a))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC) :
    HoldsOrEquivocates q.heads a := by
  obtain ⟨-, hj, hq, hk, hslot, -⟩ := regularRead_iff.mp hR
  obtain ⟨hjl, hjcall, -, hqt, A, hreg, hpool, -, -, -⟩ := regular_event hv v hq hk
  obtain ⟨hqtime, -, hheld, -⟩ := AC.regTally_iff.mp hreg
  have hΔ := r.1.ΔAC_pos
  have h6 : 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC ≤ evtTime r j := by
    rw [hslot] at hqtime
    change q.time = 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hqtime
    push_cast at hqtime
    linarith
  have held {c : HeadVote (Fintype.card V)} {u : Time}
      (hc : (c, u) ∈ (Reads.atCut r v j).node.ac.heads) (hcs : c.slot = a.slot) :
      c ∈ q.heads.held := hheld c u (hpool _ hc) (hcs.trans hslot.symm)
  have hdead : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤
      4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC := by
    linarith [max_le (max_le ht (show g ≤ _ by linarith))
      (show 4 * r.1.ΔAC * a.slot ≤ _ by linarith)]
  rcases head_held_before_call hv hnet hi hs (T := 4 * r.1.ΔAC * a.slot + 6 * r.1.ΔAC)
      hdead le_rfl hj ⟨hjl, hjcall⟩ hjz h6 hrs with
    ⟨u, -, h⟩ | ⟨c, d, hcd, hca, hda, hck, hdk, hcs, hds, ⟨u, -, hc⟩, w, -, hd⟩
  · exact holdsOrEquivocates_iff.mpr (.inl (held h rfl))
  · exact holdsOrEquivocates_iff.mpr
      (.inr ⟨c, held hc hcs, d, held hd hds, hcd, hca, hda, hck, hdk, hcs, hds⟩)

open Family Model in
/-- Reverse relay for any successor-view name backed by the voter's pool. A declaration can
name an absent ballot backed by two signatures; both backing signatures relay instead. -/
theorem regularRead_holds_of_successor_counts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w v : V} {i j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r v j q a.slot x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * a.slot)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hil : i < r.2.events.length) (hi : r.2.point.HonestAt w (evtTime r i))
    (ht : evtTime r i ≤ 4 * r.1.ΔAC * a.slot + 5 * r.1.ΔAC)
    (ha : (Reads.atCut r w (i + 1)).node.ac.heads.counts a) : HoldsOrEquivocates q.heads a := by
  have relay {b : HeadVote (Fintype.card V)} (hbs : b.slot = a.slot)
      (hb : b ∈ (Reads.atCut r w (i + 1)).node.ac.heads.map Prod.fst) :
      HoldsOrEquivocates q.heads b := by
    obtain ⟨⟨c, t⟩, hpool, rfl⟩ := List.mem_map.mp hb
    obtain ⟨e, hei, he, het⟩ := pool_head_admitted hv hpool
    have htime := evtTime_mono hv (Nat.lt_succ_iff.mp hei) hil
    exact regularRead_holds_of_admitted_by_successor hv hnet (hbs ▸ hR) hjz (hbs ▸ hg) (hbs ▸ hrs)
      (fun hf => hi (r.2.point.faultyAt_mono htime hf)) he (hbs ▸ htime.trans ht)
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hbs, hcs, hbk, hck⟩
  · exact relay rfl ha
  apply holdsOrEquivocates_iff.mpr
  by_cases h : a ∈ q.heads.held
  · exact Or.inl h
  right
  rcases holdsOrEquivocates_iff.mp (relay hbs hb) with hb' |
    ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
  · rcases holdsOrEquivocates_iff.mp (relay hcs hc) with hc' |
      ⟨d, hd, e, he, hde, -, -, hdk, hek, hds, hes⟩
    · exact ⟨b, hb', c, hc', hbc, fun he => h (he ▸ hb'), fun he => h (he ▸ hc'),
        hbk, hck, hbs, hcs⟩
    · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hck,
        hek.trans hck, hds.trans hcs, hes.trans hcs⟩
  · exact ⟨d, hd, e, he, hde, fun he => h (he ▸ hd), fun eq => h (eq ▸ he), hdk.trans hbk,
      hek.trans hbk, hds.trans hbs, hes.trans hbs⟩

open Family in
/-- Reverse relay for the actual merged view of a first-successor cast, from network service
and the regular reader's restart bound. -/
theorem regularRead_holds_castView_of_service {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z)
    {v : V} {i j s : Nat} {q w : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)}
    {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r v j q s x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hrs : ∀ k ≤ j, RestartAt r v k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b i) (hbs : b.slot = s + 1)
    (has : b.slot = (params (Reads.atCut r (r.2.key b.signer) i)).slot w.time)
    (hsub : A.heads ⊆ (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads) :
    ∀ a ∈ (AC.views (params (Reads.atCut r (r.2.key b.signer) i)) A w.frame w.time false).held,
      HoldsOrEquivocates q.heads a := by
  have hhi : evtTime r i ≤ 4 * r.1.ΔAC * s + 5 * r.1.ΔAC := by
    have h : evtTime r i ≤ _ := (emittedAt_time hv hb).2
    rw [hbs] at h
    push_cast at h
    linarith only [h]
  intro a ha
  obtain ⟨haSlot, haPool⟩ := AC.views_held_counts ha
  rw [← has, hbs, Nat.add_sub_cancel] at haSlot
  have hmap : A.heads.map Prod.fst ⊆
      (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads.map Prod.fst :=
    List.map_subset _ hsub
  apply regularRead_holds_of_successor_counts hv hnet (haSlot.symm ▸ hR) hjz (haSlot.symm ▸ hg)
    (haSlot.symm ▸ hrs) (emittedAt_lt_length hv hb)
    (successor_cast_call hv hb hbs).1 (haSlot.symm ▸ hhi)
  rcases haPool with h | ⟨c, hc, d, hd, rest⟩
  · exact Or.inl (hmap h)
  · exact Or.inr ⟨c, hmap hc, d, hmap hd, rest⟩

open Family in
/-- Reverse relay for the actual merged view of a first-successor cast in a drained run. -/
theorem regularRead_holds_castView {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g aR z : Time} {u : Nat} (hD : DrainedFrom r g rh aR u z)
    {v : V} {i j s : Nat} {q w : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)}
    {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r v j q s x) (hjz : evtTime r j ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hb : EmittedAt r b i) (hbs : b.slot = s + 1)
    (has : b.slot = (params (Reads.atCut r (r.2.key b.signer) i)).slot w.time)
    (hsub : A.heads ⊆ (Reads.atCut r (r.2.key b.signer) (i + 1)).node.ac.heads) :
    ∀ a ∈ (AC.views (params (Reads.atCut r (r.2.key b.signer) i)) A w.frame w.time false).held,
      HoldsOrEquivocates q.heads a := by
  have hjl := (regularRead_iff.mp hR).1
  have hΔ := r.1.ΔAC_pos
  refine regularRead_holds_castView_of_service hv hD.reset.net hR hjz hg ?_ hb hbs has hsub
  intro k hkj hk
  have hle := evtTime_mono hv hkj hjl
  have hh : r.2.point.HonestAt v (evtTime r k) :=
    fun hf => (regularRead_iff.mp hR).2.1 (r.2.point.faultyAt_mono hle hf)
  obtain ⟨-, -, -, -, -, hrestart⟩ := hD.reset
  exact (hrestart v k hh hk (hle.trans hjz)).trans (max_le hg (by positivity))

open Family Model in
/-- An early pooled HEAD reaches the first successor's frozen pool as itself or
as a capped equivocation. Neither the tally kind nor the ballot signer's honesty
is needed; target resolution is separate. -/
theorem readPool_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j : Nat} {s : Nat} {u : Time}
    {a b : HeadVote (Fintype.card V)} (hil : i < r.2.events.length)
    (hi : r.2.point.HonestAt w (evtTime r i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (has : a.slot = s) (hau : (a, u) ∈ (Reads.atCut r w (i + 1)).node.ac.heads)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    let F := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
    let H := (Reads.atCut r (r.2.key b.signer) j).node.ac.heads
    a.slot = s ∧ ((∃ u < F, (a, u) ∈ H) ∨ ∃ a₁ a₂ : HeadVote (Fintype.card V),
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = s ∧ a₂.slot = s ∧ (∃ u < F, (a₁, u) ∈ H) ∧ ∃ u < F, (a₂, u) ∈ H) := by
  subst has
  obtain ⟨e, he, hsend, rfl⟩ := pool_head_admitted hv hau
  obtain ⟨hHon, hCall, hrs, hlow⟩ := successor_cast_call hv hb hbs
  have hΔ := r.1.ΔAC_pos
  have hEarly : max (evtTime r e) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC :=
    max_lt hu (by linarith)
  have hdead := deadline_le (r := r) (y := r.2.key b.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  exact ⟨rfl, head_held_before_freeze_of_max hv hnet
    (fun hf => hi (r.2.point.faultyAt_mono (evtTime_mono hv (by omega) hil) hf)) hsend hEarly hHon
    hCall hjz
    (by linarith [max_lt hEarly (show 4 * r.1.ΔAC * a.slot < _ by linarith)]) (by linarith) hrs⟩

open Family Model in
/-- Regular support supplies the pooled receipt needed by `readPool_before_successor`. -/
theorem regularRead_pool_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j : Nat} {s : Nat}
    {R : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (ha : a ∈ R.heads.support) :
    let F := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC
    let H := (Reads.atCut r (r.2.key b.signer) j).node.ac.heads
    a.slot = s ∧ ((∃ u < F, (a, u) ∈ H) ∨ ∃ a₁ a₂ : HeadVote (Fintype.card V),
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = s ∧ a₂.slot = s ∧ (∃ u < F, (a₁, u) ∈ H) ∧ ∃ u < F, (a₂, u) ∈ H) := by
  obtain ⟨hil, hi, hq, hk, hqs, -⟩ := regularRead_iff.mp hR
  obtain ⟨-, -, -, -, A, hReg, -, hPool, -, -⟩ := regular_event hv w hq hk
  obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hReg).2.2.2.1 a ha
  rw [hqs] at hu has
  exact readPool_before_successor hv hnet hil hi hg hb hbs hjz has (hPool _ hau) hu

open Classical Goldilocks.AC in
/-- Frozen pool entries survive the declaration merge even without target evidence. -/
private theorem AC.views_held_of_frozen {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t u : Time} {a : HeadVote sp.n} (hs0 : sp.slot t ≠ 0) (hs : a.slot = sp.slot t - 1)
    (hu : u < freeze sp (sp.slot t)) (ha : (a, u) ∈ A.heads) :
    a ∈ (views sp A Φ t false).held := by
  have h : a ∈ (A.headView Φ (sp.slot t - 1) (ETime.of (freeze sp (sp.slot t)))).held := by
    unfold State.headView Pool.read
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(a, u), ⟨ha, decide_eq_true ⟨hs,
      WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr hu)⟩⟩, rfl⟩
  unfold views
  simp only [hs0, ↓reduceIte, Bool.false_eq_true]
  exact (merge_base _ _ _ _ _).1 h

open Family in
/-- All supporters of the regular read are held or represented by a conflicting pair
in the actual merged successor view. Resolution is not needed to count held names. -/
theorem regularRead_relayed_to_castView {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    {A : State (Fintype.card V)} (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hslot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hPool : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads) :
    ∀ a ∈ R.heads.support, HoldsOrEquivocates
      (AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false) a := by
  let sp := params (Reads.atCut r (r.2.key b.signer) j)
  have hs : sp.slot Q.time = s + 1 := hslot.symm.trans hbs
  have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    freeze_successor hs
  have held {a : HeadVote (Fintype.card V)} (ha : a.slot = s)
      (h : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
        (a, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.heads) :
      a ∈ (AC.views sp A Q.frame Q.time false).held := by
    obtain ⟨t, ht, h⟩ := h
    apply AC.views_held_of_frozen (u := t) (hs0 := hs ▸ Nat.succ_ne_zero s)
    · rw [hs, Nat.add_sub_cancel]; exact ha
    · rw [hF]; exact ht
    · exact hPool h
  intro a ha
  obtain ⟨hsa, h | ⟨a₁, a₂, h12, h1, h2, hk1, hk2, hs1, hs2, hu1, hu2⟩⟩ :=
    regularRead_pool_before_successor hv hnet hR hg hb hbs hjz ha
  · exact holdsOrEquivocates_iff.mpr (Or.inl (held hsa h))
  · exact holdsOrEquivocates_iff.mpr (Or.inr ⟨a₁, held hs1 hu1, a₂, held hs2 hu2,
      h12, h1, h2, hk1, hk2, hs1.trans hsa.symm, hs2.trans hsa.symm⟩)

open Goldilocks.AC in
/-- The exact frozen read supplies the receipts used to resolve a target. This converse to
`honest_votes_in_early_view` does not assume the signer of the supported name is honest. -/
theorem AC.early_support_receipts {n : Nat} {A : State n} {Φ : Frame n} {s : Nat} {c : Time}
    {a : HeadVote n} (ha : a ∈ (A.headView Φ s (ETime.of c)).support) :
    (∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending)) ∧
    (∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c) ∧
    (a.target.status = .full → ∃ E u, (E, u) ∈ A.envelopes ∧ u < c ∧
      ∃ B w, (B, w) ∈ A.blocks ∧ B.root = a.target.root ∧ E.Binds B id) := by
  classical
  have h : A.headStamp Φ a < ETime.of c := by
    unfold State.headView Pool.read at ha
    exact (Finset.mem_filter.mp ha).2
  unfold State.headStamp State.targetStamp at h
  split at h
  · rename_i hRoot
    refine ⟨hRoot, ?_, ?_⟩
    · have hB : State.stamp A.blocks (fun B => B.root = a.target.root) < ETime.of c := by
        split at h
        · exact (max_lt_iff.mp h).1
        · exact h
      obtain ⟨⟨B, u⟩, hB, hBr, hu⟩ := AC.stamp_lt_iff.mp hB
      exact ⟨B, u, hB, hBr, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hu)⟩
    · intro hf
      rw [ite_eq_left hf] at h
      obtain ⟨⟨E, u⟩, hE, hBind, hu⟩ := AC.stamp_lt_iff.mp (max_lt_iff.mp h).2
      exact ⟨E, u, hE, WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hu), hBind⟩
  · exact (not_top_lt h).elim

open Family in
/-- Relay an early target envelope from an honest reader, not necessarily from
the signer of the ballot it resolves. The actual successor cast is after the freeze. -/
theorem readEnvelope_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {b : HeadVote (Fintype.card V)} (hil : i ≤ r.2.events.length)
    (hi : r.2.point.HonestAt w (r.2.cutTime i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {P : Envelope (Fintype.card V)} {u : Time}
    (hP : (P, u) ∈ (Reads.atCut r w i).node.ac.envelopes)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (P, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes := by
  obtain ⟨m, hm, hmu, hmP⟩ := envelope_receipt_cut r.2 hv w hil hP
  obtain ⟨e, he, heP⟩ := envelope_admitted hv w ⟨u, hmP⟩
  have heu : evtTime r e ≤ u :=
    (cutTime_le hv (Nat.succ_le_of_lt he) (hm.trans hil)).trans_eq hmu
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hil) hf)
  obtain ⟨hHonb, hCall, hrs, hlow⟩ := successor_cast_call hv hb hbs
  have hΔ := r.1.ΔAC_pos
  have hD := deadline_le (r := r) (y := r.2.key b.signer) (k := j)
    (τ := max (evtTime r e) g) (δ := r.1.ΔAC) hrs
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) <
      4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt (max_lt (heu.trans_lt hu) (by linarith)) (by linarith)
  exact envelope_held_before_of_max hv hnet hHon heP hHonb hCall hjz
    (by linarith) (by linarith)

open Family in
/-- Relay an early acceptance by an honest reader to the successor cast. The
acceptance can precede GST: network service then starts at GST, still before freeze. -/
theorem readBlock_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {b : HeadVote (Fintype.card V)} (hil : i ≤ r.2.events.length)
    (hi : r.2.point.HonestAt w (r.2.cutTime i)) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    {B : Beacon (Fintype.card V)} {e : Nat} (he : e < i) (hB : AcceptAt r w e B)
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B) :
    (∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  have hHon : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hil) hf)
  obtain ⟨hHonb, hCall, hrs, hlow⟩ := successor_cast_call hv hb hbs
  have hΔ := r.1.ΔAC_pos
  have hEarly : max (max (evtTime r e) g) (4 * r.1.ΔAC * s) + r.1.ΔAC <
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have := max_lt (max_lt hearly (show g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith))
      (show 4 * r.1.ΔAC * s < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC by linarith)
    linarith
  obtain ⟨k, hkj, hkB, hkt⟩ := hnet.block w e B hHon (Or.inl hB) _ j hHonb hCall hjz
    ((deadline_le (r := r) hrs).trans (by linarith)) ha
  have hkt' : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    hkt.trans_le ((deadline_le (r := r)
      (fun l hl hRst => hrs l (hl.trans hkj) hRst)).trans hEarly.le)
  have hk : k < j := lt_of_le_of_ne hkj fun h => by subst k; linarith
  obtain ⟨t, hB, htime⟩ := stored_block_entry hv _ hkB.1 hk (accept_tree hv hkB)
  exact ⟨⟨k + 1, hk, accept_tree hv hkB, hkt'⟩, t, htime.trans_lt hkt', hB⟩

open Family in
/-- The two target receipts and the ballot stamp survive the successor's actual walk.
Frame membership is separate: a block in the AC pool need not belong to the walk frame. -/
theorem regularRead_support_of_cast_receipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {j s : Nat}
    {Q : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)}
    {A : State (Fintype.card V)}
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hbs : b.slot = s + 1) (has : a.slot = s)
    (hVote : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (a, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.heads)
    {B : Beacon (Fintype.card V)} (hB : B ∈ Q.frame.tree) (hBr : B.root = a.target.root)
    (hBslot : B.slot ≤ a.slot) (hStatus : B.slot = a.slot → a.target.status = .pending)
    (hBlock : ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks)
    (hFull : a.target.status = .full → ∃ P t,
      (P, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ∧
      t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧ P.Binds B id) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    a ∈ (AC.views sp A Q.frame Q.time false).support := by
  intro sp
  have hs : sp.slot Q.time = s + 1 := hSlot.symm.trans hbs
  have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    freeze_successor hs
  obtain ⟨t, ht, hBt⟩ := hBlock
  have hBtA : (B, t) ∈ A.blocks := by
    rcases hBlocks _ hBt with h | h
    · exact h
    · change (eraseBlock B, t) ∈ A.blocks at h
      have hEq : B = eraseBlock B := hKeyed _ _ h _ hB rfl
      rwa [← hEq] at h
  refine (AC.views_mem_of_pool (hs ▸ Nat.succ_ne_zero s) ?_ ?_ ⟨B, hB, hBr, hBslot, hStatus⟩
    ⟨B, t, hBtA, hBr, hF.symm ▸ ht⟩ ?_).2
  · rw [hs, Nat.add_sub_cancel]; exact has
  · obtain ⟨u, hu, ha⟩ := hVote
    exact ⟨u, hF.symm ▸ hu, hHeads ha⟩
  · intro hf
    obtain ⟨P, u, hP, hu, hPB⟩ := hFull hf
    exact ⟨P, u, B, t, hEnv hP, hF.symm ▸ hu, hBtA, hBr, hPB⟩

open Family in
/-- A relayed block held before the event lies in the actual cast frame if it is still
above the cast's finalized tip. The FG store retains blocks outside this frame. -/
theorem relayedBlock_mem_castFrame {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {v : V} {j : Nat}
    {Q : Tally (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j)
    {b : HeadVote (Fintype.card V)} (hb : Q.emittedHead = some b)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v j).node.fg.tree)
    (hAbove : ∀ F ∈ (Reads.atCut r v (j + 1)).node.fg.tree, F.root = Q.frame.F.root →
      (Reads.atCut r v (j + 1)).node.fg.Anc F B) :
    eraseBlock B ∈ Q.frame.tree := by
  obtain ⟨st, hr, -, hf, hlo, hhi, -⟩ := castStore_in_cut hQ hb
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hpost := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
  have hFB := Store.anc_of_sub hr hpost hhi (hlo hB) (hAbove _ (hhi hF) (by rw [hf]; rfl))
  exact hf ▸ ⟨B, ⟨hlo hB, hFB⟩, rfl⟩

open Family in
/-- A refined path between cast-frame blocks transports from the honest run to the
cast. The cast store need not include all other descendants seen by the run. -/
theorem runExtends_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j : Nat} {Q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j) (hQa : Q.emittedHead = some a)
    (hj : j + 1 ≤ r.2.events.length) (hHon : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {x y : Node} (h : RunExtends r x y)
    (hx : ∃ X ∈ Q.frame.tree, X.root = x.root) (hy : ∃ Y ∈ Q.frame.tree, Y.root = y.root) :
    Extends Q.frame x y := by
  obtain ⟨st, hr, -, hf, -, hhi, -⟩ := castStore_in_cut hQ hQa
  rw [hf] at hx hy ⊢
  obtain ⟨_, ⟨X, hX, rfl⟩, hx⟩ := hx
  obtain ⟨_, ⟨Y, hY, rfl⟩, hy⟩ := hy
  exact runExtends_to_frame hv hnc hr (hhi.trans (store_subset_honestBlocks hv hj hHon))
    ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩ h

open Family in
/-- Once the cast-time finalized block is below the confirmation, each rooted
supporter extending that confirmation is eligible for block relay and frame transport. -/
theorem regularSupport_above_castFinalized {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w v : V} {i j s : Nat}
    {R Q : Tally (Fintype.card V)} {a b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hQ : Q ∈ Reads.talliesAt r v j) (hQb : Q.emittedHead = some b)
    (hj : j + 1 ≤ r.2.events.length) (hHon' : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {X B : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hB : B ∈ HonestBlocks r) (hBr : B.root = a.target.root)
    (hXB : Extends R.frame x a.target)
    (hF : ∀ F ∈ (Reads.atCut r v (j + 1)).node.fg.tree, F.root = Q.frame.F.root →
      Goldilocks.Anc (HonestBlocks r) F X) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F B ∧
      (B ∈ (Reads.atCut r v (j + 1)).node.fg.tree →
        ∀ F ∈ (Reads.atCut r v (j + 1)).node.fg.tree, F.root = Q.frame.F.root →
          (Reads.atCut r v (j + 1)).node.fg.Anc F B) := by
  obtain ⟨hi, hHon, hRead, -, -, -⟩ := regularRead_iff.mp hR
  have hcoh := heldBlocks_coherent hv hnc
  have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
  have hXD := honest_anc_of_runExtends hv hnc (runExtends_of_tally hv hi hHon hRead hXB) hX hXr hB
    hBr
  obtain ⟨_, _, _, hAbove⟩ := mem_talliesAt hv hQ hQb
  obtain ⟨st, hf, hsub, hpre, -⟩ := frameAbove_iff.mp hAbove
  have hFmem := cast_frame_F_mem r hv hQ hQb
  rw [hf] at hFmem
  obtain ⟨G, hG, -⟩ := hFmem
  have hFpost : st.F ∈ (Reads.atCut r v (j + 1)).node.fg.tree := by
    by_cases he : st.F = G
    · exact he ▸ hsub G hG.1
    · exact hsub _ (Goldilocks.Anc.mem hG.2 he).1
  have hFr : st.F.root = Q.frame.F.root := by rw [hf]; rfl
  refine ⟨(Goldilocks.Anc.mono (store_subset_honestBlocks hv hj hHon') hpre).trans
    ((hF st.F hFpost hFr).trans hXD), ?_⟩
  intro hBpost F hFmem hFr'
  exact store_anc_of_held_anc hcoh
    (Goldilocks.Anc.mono honestBlocks_subset_held ((hF F hFmem hFr').trans hXD)) hBpost

open Family in
/-- A non-genesis early block receipt of the reader can be used at the successor cast.
`hStamp` is the AC block-entry provenance: the stamp is the accepting event's time. -/
theorem regularRead_relayed_block_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {w : V} {i j s : Nat}
    {R Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)} {x : Node}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    {B : Beacon (Fintype.card V)} {u : Time}
    (hEntry : (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks)
    (hu : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hStamp : (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks →
      ∃ e < i, AcceptAt r w e B ∧ evtTime r e = u)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B)
    (hAbove : let L := Reads.atCut r (r.2.key b.signer) (j + 1)
      B ∈ L.node.fg.tree → ∀ F ∈ L.node.fg.tree, F.root = Q.frame.F.root → L.node.fg.Anc F B) :
    eraseBlock B ∈ Q.frame.tree ∧
    (∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  obtain ⟨e, he, hAcc, ht⟩ := hStamp hEntry
  obtain ⟨hil, hi, -⟩ := regularRead_iff.mp hR
  obtain ⟨⟨k, hkj, hBk, hkt⟩, hPool⟩ :=
    readBlock_before_successor hv hnet hil.le
      (fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hil) hf)) hg hb hbs hjz
      he hAcc (ht ▸ hu) ha
  have hBj := fg_blocks_mono hv _ hkj hBk
  have hBpost := fg_blocks_mono hv _ (Nat.le_succ j) hBj
  exact ⟨relayedBlock_mem_castFrame hQ hQb hBj (hAbove hBpost), ⟨k, hkj, hBk, hkt⟩, hPool⟩

open Family in
/-- The early block and envelope receipts of a regular supporter refer to the same
beacon. Resolve both in the reader's pre-cut store before transporting its line. -/
theorem regularSupport_early_receipts {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : let L := Reads.atCut r w i
      a ∈ ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support) :
    let L := Reads.atCut r w i
    let c := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
    ∃ B ∈ L.node.fg.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending) ∧
      (∃ u < c, (eraseBlock B, u) ∈ L.node.ac.blocks) ∧
      (a.target.status = .full → ∃ P u, (P, u) ∈ L.node.ac.envelopes ∧
        u < c ∧ P.Binds (eraseBlock B) id) := by
  intro L c
  obtain ⟨⟨D, hD, hDr, hDs, hDstatus⟩, ⟨E, u, hE, hEr, hu⟩, hFull⟩ :=
    AC.early_support_receipts ha
  obtain ⟨B, ⟨hB, -⟩, rfl⟩ := hD
  have hcorr := blockCorrespondence_atCut r w i
  have hsame (Z : Beacon (Fintype.card V)) (v : Time) (hZ : (Z, v) ∈ L.node.ac.blocks)
      (hZr : Z.root = a.target.root) : Z = eraseBlock B := by
    obtain ⟨T, hT, rfl⟩ := (blockCorrespondence_iff.mp hcorr).2.1 Z v hZ
    have hcoh := (heldBlocks_coherent hv hnc).1
    have hEq : T = B := hcoh (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hT⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) (hZr.trans hDr.symm)
    rw [hEq]
  rw [hcorr.erase] at hE
  have hEq := hsame E u hE hEr
  refine ⟨B, hB, hDr, hDs, hDstatus, ⟨u, hu, hEq ▸ hE⟩, fun hf => ?_⟩
  obtain ⟨P, v, hP, hvEarly, Z, vz, hZ, hZr, hBind⟩ := hFull hf
  rw [hcorr.erase] at hZ
  exact ⟨P, v, hP, hvEarly, hsame Z vz hZ hZr ▸ hBind⟩

open Family in
/-- **The genesis case of `regularRead_relayed_block_in_cast`**: a block of the genesis root is the
genesis block, in every store from cut `0` with AC entry time `0`, so it is in the cast store
before the freeze, and in the cast frame when the frame's finalized block is below it. -/
theorem regularRead_genesis_block_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i j s : Nat}
    {Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hBg : B.root = (Family.params (Reads.atCut r w i)).toParams.genesisRoot)
    (hAbove : let L := Reads.atCut r (r.2.key b.signer) (j + 1)
      B ∈ L.node.fg.tree → ∀ F ∈ L.node.fg.tree, F.root = Q.frame.F.root → L.node.fg.Anc F B) :
    eraseBlock B ∈ Q.frame.tree ∧
    (∃ k ≤ j, B ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) ∧
    ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
      (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
  have hΔ := r.1.ΔAC_pos
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key b.signer) 0)).1
  obtain ⟨-, -, hG, -⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  have hcoh := heldBlocks_coherent hv hnc
  have hGB : ∀ G ∈ (Reads.atCut r (r.2.key b.signer) 0).node.fg.tree,
      G.root = (Family.params (Reads.atCut r w i)).toParams.genesisRoot → G = B :=
    fun G hG' hr => hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, 0, hG'⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) (hr.trans hBg.symm)
  obtain rfl := hGB _ hG rfl
  have hc0 : r.2.cutTime 0 ≤ 0 := by simp [Model.Run.cutTime]
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  have hBj := fg_blocks_mono hv _ (Nat.zero_le j) hG
  have hBpost := fg_blocks_mono hv _ (Nat.le_succ j) hBj
  refine ⟨relayedBlock_mem_castFrame hQ hQb hBj (hAbove hBpost),
    ⟨0, Nat.zero_le j, hG, by linarith⟩,
    0, by linarith, blocks_persist hv _ (Nat.zero_le j) ?_⟩
  change _ ∈ [((Family.params (Reads.atCut r (r.2.key b.signer) 0)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r (r.2.key b.signer) 0))).genesisPayload, (0 : Time))]
  exact List.mem_singleton.mpr rfl

open Family in
/-- A unique successor-held supporter keeps its support whenever its reader target descends from
both finalized roots and, off genesis, has acceptance provenance; a genesis-root target is the
genesis block, stored from cut `0` (`regularRead_genesis_block_in_cast`). The capped relay case
would put two distinct ballots into the successor view and contradict uniqueness. -/
theorem regularSupport_in_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {a b : HeadVote (Fintype.card V)} {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r w i R s x) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hb : EmittedAt r b j) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (haR : a ∈ R.heads.support)
    (haEarly : let L := Reads.atCut r w i
      a ∈ ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    (hUnique : let sp := params (Reads.atCut r (r.2.key b.signer) j)
      ∀ c ∈ (AC.views sp A Q.frame Q.time false).held, c.signer = a.signer → c = a)
    (hStamp : ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      B.root ≠ (Family.params (Reads.atCut r w i)).toParams.genesisRoot →
      ∀ u, (eraseBlock B, u) ∈ (Reads.atCut r w i).node.ac.blocks →
        ∃ e < i, AcceptAt r w e B ∧ evtTime r e = u)
    (hLine : ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key b.signer) j).node.fg.F B ∧
      (B ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree →
        ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
          F.root = Q.frame.F.root → (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.Anc F B)) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    a ∈ (AC.views sp A Q.frame Q.time false).support ∧
      ∃ B ∈ Q.frame.tree, B.root = a.target.root := by
  intro sp
  obtain ⟨has, hVote | ⟨c, d, hcd, hca, -, hck, -, hcs, -, hc, -⟩⟩ :=
    regularRead_pool_before_successor hv hnet hR hg hb hbs hjz haR
  · obtain ⟨B, hB, hBr, hBs, hStatus, ⟨u, hu, hEntry⟩, hFull⟩ :=
      regularSupport_early_receipts hv hnc haEarly
    obtain ⟨hPre, hCast⟩ := hLine B hB hBr
    obtain ⟨hFrame, -, hBlock⟩ : eraseBlock B ∈ Q.frame.tree ∧ _ ∧
        ∃ t < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC,
          (eraseBlock B, t) ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks := by
      by_cases hBg : B.root = (Family.params (Reads.atCut r w i)).toParams.genesisRoot
      · exact regularRead_genesis_block_in_cast hv hnc hQ hQb hB hBg hCast
      · exact regularRead_relayed_block_in_cast hv hnet hR hg hb hbs hjz
          hQ hQb hEntry hu (hStamp B hB hBr hBg u) hPre hCast
    refine ⟨?_, eraseBlock B, hFrame, hBr⟩
    apply regularRead_support_of_cast_receipts hHeads hBlocks hEnv hKeyed hSlot hbs has
      hVote hFrame hBr hBs hStatus hBlock
    intro hf
    obtain ⟨P, t, hP, ht, hBind⟩ := hFull hf
    obtain ⟨hil, hi, -⟩ := regularRead_iff.mp hR
    obtain ⟨t', ht', hP'⟩ := readEnvelope_before_successor hv hnet hil.le
      (fun hf => hi (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hil) hf)) hg hb hbs hjz
      hP ht
    exact ⟨P, t', hP', ht', hBind⟩
  · have hs : sp.slot Q.time = s + 1 := hSlot.symm.trans hbs
    have hF : Goldilocks.AC.freeze sp (sp.slot Q.time) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
      freeze_successor hs
    obtain ⟨t, ht, hc⟩ := hc
    have hHeld : c ∈ (AC.views sp A Q.frame Q.time false).held :=
      AC.views_held_of_frozen (hs ▸ Nat.succ_ne_zero s) (by rwa [hs, Nat.add_sub_cancel])
        (hF.symm ▸ ht) (hHeads hc)
    exact (hca (hUnique c hHeld hck)).elim

open Classical in
/-- The supporters of a regular majority give a strict majority of unique supporters in
the successor view, no smaller than the read's score at `p`. The backward relay accounts for all
held names, including merged ones. `p` is evaluated in the reader's frame and `q` in the voter's. -/
theorem regular_score_cover {n : Nat} {α : Type} (R M : Declaration n α)
    (p q : α → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → (∀ b ∈ M.held, b.signer = a.signer → b = a) →
      a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧ R.score p ≤ S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n α} {a : Ballot n α} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  have hscore : R.score p ≤ S.card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact hk
  refine ⟨S, (Finset.card_le_card hpart).trans_lt (hR.trans_le (by omega)), hscore,
    fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa huniq
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

open Classical in
/-- `regular_score_cover` without the size of the cover. -/
theorem regularMajority_successor_cover {n : Nat} {α : Type} (R M : Declaration n α)
    (p q : α → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → (∀ b ∈ M.held, b.signer = a.signer → b = a) →
      a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  obtain ⟨S, h, -, hS⟩ := regular_score_cover R M p q hRM hMR hSupport hR
  exact ⟨S, h, hS⟩

open Family in
/-- The first successor inherits a strict majority above the confirmation. The line
premise separates the geometry of the cast from the two pool relays. -/
theorem regularMajority_in_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedFrom r g rh aR u z) {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} {x : Node} {A : State (Fintype.card V)}
    (hR : RegularRead r w i R s x) (hiz : r.2.cutTime (i + 1) ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hb : EmittedAt r b j) (hbs : b.slot = s + 1)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hQb : Q.emittedHead = some b)
    (hHeads : (Reads.atCut r (r.2.key b.signer) j).node.ac.heads ⊆ A.heads)
    (hHeads' : A.heads ⊆ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.ac.heads)
    (hBlocks : ∀ e ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes ⊆ A.envelopes)
    (hKeyed : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ Q.frame.tree, D.root = B.root → D = B)
    (hSlot : b.slot = (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time)
    (hEarly : let L := Reads.atCut r w i
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      R.heads.support ⊆ ((eraseState L.node.ac).headView Φ s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    (hStamp : ∀ a ∈ R.heads.support, Extends R.frame x a.target →
      ∀ B ∈ (Reads.atCut r w i).node.fg.tree, B.root = a.target.root →
      ∀ t, (eraseBlock B, t) ∈ (Reads.atCut r w i).node.ac.blocks →
        ∃ e < i, AcceptAt r w e B ∧ evtTime r e = t)
    {X : Beacon (Fintype.card V)} (hXH : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hLine : ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
      F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F X)
    {y : Node} (hyx : RunExtends r y x) (hY : ∃ Y ∈ Q.frame.tree, Y.root = y.root) :
    let M := AC.views (params (Reads.atCut r (r.2.key b.signer) j)) A Q.frame Q.time false
    ∃ S : Finset (Fin (Fintype.card V)), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧
        Extends Q.frame y a.target ∧
        ∀ c ∈ M.held, c.signer = k → c = a := by
  intro M
  have hnet := hD.reset.net
  obtain ⟨hi, hHon, hRead, -, -, hConfirm⟩ := regularRead_iff.mp hR
  have hHon' : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)) :=
    (successor_cast_call hv hb hbs).1
  refine regularMajority_successor_cover R.heads M (Extends R.frame x)
    (Extends Q.frame y)
    (regularRead_relayed_to_castView hv hnet hR hg hb hbs hjz hSlot hHeads)
    (regularRead_holds_castView hv hD hR hiz hg hb hbs hSlot hHeads')
    ?_ (Confirmation.deepest_spec hConfirm).1.2
  intro a ha hx hu
  obtain ⟨hSupport, hA⟩ := regularSupport_in_successor hv hnc hnet hR hg hb hbs hjz hQ hQb
    hHeads hBlocks hEnv hKeyed hSlot ha (hEarly ha) hu (fun B hB hBr _ => hStamp a ha hx B hB hBr)
    (fun B hB hBr => regularSupport_above_castFinalized hv hnc hR hQ hQb
      (emittedAt_lt_length hv hb) hHon' hXH hXr
      (store_subset_honestBlocks hv hi hHon (fg_blocks_mono hv w (Nat.le_succ i) hB)) hBr hx hLine)
  have hPath := runExtends_in_cast hv hnc hQ hQb (emittedAt_lt_length hv hb) hHon'
    (runExtends_trans hyx (runExtends_of_tally hv hi hHon hRead hx)) hY hA
  exact ⟨hSupport, hPath⟩

end Consensus.EpbsGoldilocks

end
