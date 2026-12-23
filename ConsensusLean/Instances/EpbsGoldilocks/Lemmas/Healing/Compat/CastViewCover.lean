module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The cast-view cover above a frame block

The voter-view support of honest casts (`voter_view_supports_honest_cast`, RegularSupport.lean)
with the finalized-ancestry premise taken relative to an emitting cast's own frame instead of the
post-event finalized block. Used for the later-slot status cover, whose source beacon is in the
cast frame. -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest cast's views hold and support an honest cast of their slot, above a frame
block.** `voter_view_supports_honest_cast` for an emitting cast `q₂`, with the finalized-ancestry
premise relative to the cast's own frame: the cast `a`'s target is above every honest block of
the root of some block `R` of `q₂`'s frame. `R` is above the cast store's finalized block, so the
relayed target block is too, and in the cast store (`reachable_anc_of_honest_anc`); the post-event
finalized block, which may advance after the cast, is not used. -/
theorem cast_view_supports_honest_cast_above (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (haE : EmittedAt r a j)
    (haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) {s : Nat} (hs1 : 1 ≤ s)
    (has : a.slot = s) (hg : g ≤ 4 * r.1.ΔAC * s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .voter)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    {c₂ : HeadVote (Fintype.card V)} (hq₂e : q₂.emittedHead = some c₂)
    (hAbove : ∃ R ∈ q₂.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B)
    (hShape : ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    a ∈ q₂.heads.held ∧ a ∈ q₂.heads.support ∧ ∃ X ∈ q₂.frame.tree, X.root = a.target.root := by
  obtain ⟨hl₂, -⟩ := voter_event hv v₂ hq₂ hk₂
  have hyH := store_subset_honestBlocks hv hl₂ hh₂
  obtain ⟨st, hstr, -, hst, hlo, hhi, -⟩ := Family.castStore_in_cut hq₂ hq₂e
  have hstH : st.tree ⊆ HonestBlocks r := fun _ h => hyH (hhi h)
  obtain ⟨R, hR, hRB⟩ := hAbove
  rw [hst] at hR
  obtain ⟨R₀, ⟨hR₀, hFR₀⟩, rfl⟩ := hR
  refine voter_view_supports_cast_in_frame hv hnet haE haH hs1 has hg hq₂ hk₂ hs₂ hh₂ hdz
    (fun B hB hr => ((Goldilocks.Anc.mono hyH (cast_pre_finalized_anc hv hq₂ hq₂e hstr hst
      hhi)).trans (Goldilocks.Anc.mono hstH hFR₀)).trans (hRB R₀ (hstH hR₀) rfl B hB hr))
    (fun B hB hr hBL => ?_) hShape
  rw [hst]
  exact ⟨B, ⟨hlo hBL, hFR₀.trans (reachable_anc_of_honest_anc
    ((heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held) hstr hstH
    (hRB R₀ (hstH hR₀) rfl B hB hr) (hlo hBL))⟩, rfl⟩

/-- **The honest seats are a strict majority of an honest cast's views, above a frame block**
(`honestViewMajorityH_of_casts` for an emitting cast, with the finalized-ancestry premise relative
to the cast's frame, `cast_view_supports_honest_cast_above`). -/
theorem castViewMajority_above_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : HealthyFor r g)
    (hnet : NetService r g z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s)
    (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat) (hi : i < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (i + 1))) (hq : q ∈ Reads.talliesAt r v i)
    (hk : q.kind = .voter) (hs : q.slot = s) (hs1 : 1 ≤ s) (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    {c₂ : HeadVote (Fintype.card V)} (hqe : q.emittedHead = some c₂)
    (hAbove : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B)
    (hShape : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j := by
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le s 1) (by linarith [r.1.ΔAC_pos]))
  exact voterView_majority_of_supports hv hHl hi hq hk hs hs1 hgs (hcast s hs1 hg hdz)
    fun a j ha has hh => cast_view_supports_honest_cast_above hv hnc hnet ha hh hs1 has hgs hq hk hs
      hvh hdz hqe (hAbove a j ha has hh) (hShape a j ha has hh)

/-- **The later-slot status cover in a drained run** (`StatusCoverInput` past the first successor,
`L.slot + 1 < c.slot`). The source's beacon `R` is in the cast frame (the clause's hypothesis), and
every honest seat ballot of slot `c.slot − 1` is above it (`hBA`), so its target is above a frame
block (no post-event finalized ancestry): the honest seats are a strict majority of the cast's
views, each holding one supported ballot that extends the source (prior carry), in the cast frame
too (`frame_extends_of_runExtends`). -/
theorem statusCoverLater_of_prior (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : HealthyFor r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop} {L : Lock}
    {n : Nat} (hL : Q L n) (hgL : g ≤ 4 * r.1.ΔAC * L.slot) (hst : L.target.status ≠ .pending)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hs : L.slot + 1 < c.slot)
    (hprev : ∀ b j', j' < j → EmittedAt r b j' → L.slot < b.slot →
      BallotAbove r L.target.root b)
    (hprior : StatusPrior r Q z j) :
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  classical
  intro q hq hqe hBf
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨q₀, hq₀, hq₀e, hhon⟩ := emittedAt_iff.mp hc
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hi : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hqt := (tally_frame_retained r.2 hv' _ j hi q hq).1
  have hvj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    (tally_frame_retained r.2 hv' _ j hi q₀ hq₀).1 ▸ hhon
  obtain ⟨A, hk, hslot, -, -, -, hWI, -⟩ := walkInput_of_head_cast r hv hq hqe
  obtain ⟨q', hq', -, hq's, -⟩ := walk_head_fields A q.frame q.time
  rw [hWI] at hq'
  obtain rfl := (Option.some.inj hq').symm
  have hqs : q.slot = c.slot - 1 := by rw [hslot]; exact hq's
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT0 : 0 ≤ r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hi]
    exact (hv'.in_horizon _ (List.getElem_mem hi)).1
  have hts := (ProtocolBlocks.ts_le_iff_le_slot
    (Family.params (Reads.atCut r (r.2.key c.signer) j)) (hqt ▸ hT0) _).mpr le_rfl
  change 4 * r.1.ΔAC * (((Family.params (Reads.atCut r (r.2.key c.signer) j)).slot q.time : Nat) :
    Int) ≤ q.time at hts
  rw [← hslot, hqt] at hts
  have hz : 4 * r.1.ΔAC * ((c.slot - 1 : Nat) : Int) + 3 * r.1.ΔAC ≤ z := by
    have : ((c.slot - 1 : Nat) : Int) + 1 = (c.slot : Int) := by omega
    nlinarith
  have hg : g ≤ 4 * r.1.ΔAC * ((c.slot - 1 - 1 : Nat) : Int) :=
    hgL.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by linarith))
  -- every honest seat ballot of the previous slot is above the source's frame block
  have hAbove : ∀ a j', EmittedAt r a j' → a.slot = c.slot - 1 →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∃ R ∈ q.frame.tree, ∀ R₀ ∈ HonestBlocks r, R₀.root = R.root →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root → Goldilocks.Anc (HonestBlocks r) R₀ B := by
    intro a j' ha has _
    obtain ⟨R, hR, hRr⟩ := hBf
    refine ⟨R, hR, fun R₀ hR₀ hR₀r B hB hBr => ?_⟩
    have hjj : j' < j := by
      by_contra hn
      have h1 := emittedAt_time_lt hv ha hc (by omega)
      have h2 := cutTime_le hv (show j + 1 ≤ j' + 1 by omega) (emittedAt_lt_length hv ha)
      linarith
    obtain ⟨R', hR', hR'r, T, hT, hTr, hRT⟩ :=
      ballotAbove_iff.mp (hprev a j' hjj ha (by omega))
    obtain rfl : R₀ = R' := hinj hR₀ hR' (hR₀r.trans (hRr.trans hR'r.symm))
    obtain rfl : B = T := hinj hB hT (hBr.trans hTr.symm)
    exact hRT
  obtain ⟨H, hH, hHc, -, hHa⟩ := castViewMajority_above_of_service hv hnc hHl hnet
    (honest_seat_casts hv hzH hHl.awake) _ j q (c.slot - 1) hi hvj hq hk hqs
    (by omega) hg hz hqe hAbove
    fun a j' ha _ _ => honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hnc) a j' ha
  obtain ⟨st, hr, -, hsub, hfr⟩ :=
    castFrameStore_iff.mp (castFrameStore_of_run hv) _ j q c hq hqe hvj
  obtain ⟨B, hB, hBr⟩ := hBf
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  refine Or.inl ⟨H, q.heads.participants, hH, fun _ h => h, fun k hk' => ?_, ?_⟩
  · obtain ⟨-, -, a, ha, hak, has, hsup, -, ⟨X, hX, hXr⟩, j', hj', hem⟩ := hHa k hk'
    have htime : r.2.cutTime (j' + 1) ≤ z := (hmono (j' + 1) (j + 1) (by omega) hi).trans hjz
    have hla : L.slot < a.slot := by omega
    have hrun := statusPrior_iff.mp hprior L n hL hst a j' hj' hem htime hla
      (hprev a j' hj' hem hla)
    refine Or.inr ⟨a, ha, hak, hsup, ?_⟩
    rw [hfr] at hB hX ⊢
    exact frame_extends_of_runExtends hinj hr hsub ⟨B, hB, hBr⟩ ⟨X, hX, hXr⟩ hrun
  · have hempty : (H.filter fun i =>
        1 < (q.heads.held.filter fun v => v.signer = i).card) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk' hlt' => ?_
      obtain ⟨-, -, a, -, -, -, -, huniq, -⟩ := hHa k hk'
      have : (q.heads.held.filter fun v => v.signer = k).card ≤ 1 :=
        Finset.card_le_one.mpr fun x hx y hy =>
          (huniq x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).trans
            (huniq y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).symm
      omega
    rw [hempty, Finset.card_empty, Nat.add_zero]
    exact hHc

/-- `statusCoverLater_of_prior` for every source, with every later ballot above it. -/
theorem statusCoverLater_of_service (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hHl : HealthyFor r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) {Q : Lock → Nat → Prop}
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot + 1 < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
            ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := by
  intro L n hL hst c j hc hjz hs _ hprior
  exact statusCoverLater_of_prior hv hnc hHl hnet hzH hL (hQg L n hL) hst hc hjz hs
    (fun b j' _ hb hlt => hBA L n hL (hQz L n hL) b j' hb
      ((cutTime_le hv (by omega) (emittedAt_lt_length hv hc)).trans hjz) hlt) hprior

/-- `statusCoverLater_of_service` in a drained run. -/
theorem statusCoverLater_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot + 1 < c.slot →
      BallotAbove r L.target.root c →
      StatusPrior r Q z j →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
            ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  statusCoverLater_of_service hv hnc hD.healthy hD.reset.net hD.le_horizon hQg hQz hBA

end Consensus.EpbsGoldilocks

end
