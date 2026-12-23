module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Confirmations
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.CompatibleSides
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Confirmations of one slot, across a compromise

A confirmation of slot `s` is a result (regular: the update at `t_s + 6Δ`) or an optimistic lock
(before `t_s + 2Δ`). `SlotConfirmation` says what both have: the votes they count, which the
confirming node had by `t_s + 2Δ`. The counting is `ProtocolBlocks.AC.Confirms`, where a vote's
signer is its validator and the committee is the slot's:

* `SlotConfirmation.compatible`: two confirmations of one slot are compatible, since a vote that
  both count has its head above both blocks;
* `SlotConfirmation.supporter`: a confirmation counts a vote that an honest validator cast.

Each node is honest at its confirmation, and possibly not later. Service is the growing
`ServiceWindowBefore` from `a ≤ t_s`: a vote that an honest node had by `t_s + 2Δ` reaches the
others by `t_s + 3Δ`, so before their update. -/

namespace Consensus.Goldilocks.AC.Growing

open ProtocolBlocks.AC (Held Confirms)

variable {FGP : Type} {sp : ACParams} {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
  {c : Nat} {K : CommitteeDict sp.n} {s : Nat} {x y : Fin sp.n} {i j : Nat}
  {D E : Blk sp.n FGP} {CV T T' : Set (Vote sp.n)} {p p' : Option (Set (Vote sp.n))}

/-- `x` sent or admitted the slot-`s` vote `v` in `[t_s, t_s + 2Δ)`, while honest. -/
def Early (tr : GTrace sp FGP) (H : Time → Set (Fin sp.n)) (x : Fin sp.n) (s : Nat)
    (v : Vote sp.n) : Prop :=
  v.slot = s ∧ ∃ k, x ∈ H (tr.time k) ∧ tr.SendOrAdmit x k v ∧
    sp.ts s ≤ tr.time k ∧ tr.time k < sp.ts s + 2 * sp.Δ

theorem Early.slot {v : Vote sp.n} (h : Early tr H x s v) : v.slot = s := h.1

/-- **A confirmation of `D` in slot `s`** by `x`, honest at the cut `i`: it counts the votes `T`,
from the pool `p` if it is regular. The slot's committee has `c` members. -/
structure SlotConfirmation (tr : GTrace sp FGP) (H : Time → Set (Fin sp.n))
    (U : Set (Blk sp.n FGP)) (c s : Nat) (D : Blk sp.n FGP) (x : Fin sp.n)
    (i : Nat) (T : Set (Vote sp.n)) (p : Option (Set (Vote sp.n))) : Prop where
  honest : x ∈ H (tr.time i)
  confirms : Confirms Vote.val c T p
  regular : ∀ P ∈ p, tr.time i = sp.ts s + 6 * sp.Δ
  optimistic : p = none → sp.ts s ≤ tr.time i ∧ tr.time i < sp.ts s + 2 * sp.Δ
  above : ∀ v ∈ T, VoteExtends U v D
  early : ∀ v ∈ T, Early tr H x s v
  pooled : ∀ v ∈ T, ∃ m ≤ i + 1, v ∈ (tr.state x m).pool s
  /-- The pool of a regular confirmation has every early vote of an honest node. -/
  held : ∀ P ∈ p, ∀ y v, Early tr H y s v → Held Vote.val P v

/-- A result is a regular confirmation. -/
theorem ResultAt.confirmation (hrun : ACRun proposer tr H U ini) {a b : Time}
    (hsvc : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s) (hx : x ∈ H (tr.time i))
    (hR : ResultAt tr x i s D CV) (hb : tr.time i ≤ b)
    (hc : (voters {v | v ∈ (tr.state x i).pool s}).ncard ≤ c) :
    SlotConfirmation tr H U c s D x i CV (some {v | v ∈ (tr.state x i).pool s}) := by
  have hm := hrun.localRun.time_mono
  have hr := hrun.upTo (hrun.localRun.time_nonneg i)
  have hs : (tr.upTo (tr.time i)).state x i = tr.state x i :=
    Trace.upTo_state tr x fun _ hk => hm hk.le
  have hΔ := sp.toParams.hΔ
  have hmaj := result_majority hR
  obtain ⟨ℓ, hu, -, rfl⟩ := hR
  have hu' := (upTo_updateAt hm).mpr ⟨le_rfl, hu⟩
  have hΦU := (frameIn_of_call hr.localRun hx hu'.1).2
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  refine ⟨hx, .regular hc (fun v hv => ⟨hv.1, ?_⟩) hmaj, fun _ _ => ht, nofun,
    fun v ⟨_, _, _, R, hR, hRr, hDR⟩ => ⟨R, hΦU hR, hRr, hDR.mono hΦU⟩, fun v hv => ?_,
    fun v hv => ⟨i, i.le_succ, hv.1⟩, ?_⟩
  · exact fun w hw hwv => by_contra fun hne => hv.2.1 ⟨w, hw, v, hv.1, hne, hwv, rfl⟩
  · have hv' : v ∈ ((tr.upTo (tr.time i)).state x i).pool s := hs.symm ▸ hv.1
    have hvs := state_pool_slot sp hr.localRun hrun.vstart hx i s v hv'
    obtain ⟨k, hk, h⟩ := admitted_of_held hr.localRun hrun.vstart hx hvs hv' fun k _ hst => by
      have h := (resolutionTime_elim hv.2.2.1).2.2.1
      rw [← hs, hst] at h
      exact WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 h)
    obtain ⟨hki, hk⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hk
    exact ⟨hvs, k, hrun.localRun.antitone hki hx, hk, h⟩
  · rintro _ ⟨⟩ y v ⟨rfl, k, hy, hk, h1, h2⟩
    exact sync_window_before_forward hrun.localRun hsvc hy hk (ha.trans h1) (by linarith) hx hu.1
      (fun q hq hqr => (Compose.update_restarts hr.localRun hx hu' q hq
        ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hq, hqr⟩)).trans h1)
      (by linarith) fun t ht₁ ht₂ => by
        rw [CompatibleSides.slot_of_lt (h1.trans ht₁) (by linarith)]; omega

/-- An optimistic lock is an optimistic confirmation. -/
theorem OptimisticLockAt.confirmation (hrun : ACRun proposer tr H U ini) (hx : x ∈ H (tr.time i))
    (hO : OptimisticLockAt tr x i s D CV) :
    SlotConfirmation tr H U sp.committeeSize s D x i CV none := by
  have hm := hrun.localRun.time_mono
  have hr := hrun.upTo (hrun.localRun.time_nonneg i)
  obtain ⟨ℓ, A, hp, hsl, hsel, rfl⟩ := (upTo_optimisticLockAt hm).mpr ⟨le_rfl, hO⟩
  have h34 := optimisticSelect_pass hsel
  rw [hsl] at h34
  have hΦU := (frameIn_of_call hr.localRun hx hp.1).2
  have ht : tr.time i < sp.ts s + 2 * sp.Δ := hsl ▸ optimisticSelect_time_lt hsel
  have hpost := optimisticPoint_pool_post hr.localRun hx hp s
  refine ⟨hx, .optimistic (h34.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard
      fun _ ⟨v, hv, hvu, h⟩ => ⟨v, ⟨hv, h⟩, hvu⟩))), nofun, fun _ => ⟨?_, ht⟩,
    fun v ⟨_, R, hR, hRr, hDR⟩ => ⟨R, hΦU hR, hRr, hDR.mono hΦU⟩, fun v hv => ?_,
    fun v hv => ⟨i + 1, le_rfl, ?_⟩, nofun⟩
  · exact (ts_le_iff_le_slot sp (hrun.localRun.time_nonneg i) _).2 (by exact_mod_cast hsl.ge)
  · have hvs := optimisticPoint_pool_slot hr.localRun hrun.vstart hx hp hv.1
    obtain ⟨k, hk, h⟩ := admitted_of_held hr.localRun hrun.vstart hx hvs (hpost hv.1) fun k hk _ =>
      (hm (Nat.lt_succ_iff.1 hk)).trans_lt ht
    obtain ⟨hki, hk⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hk
    exact ⟨hvs, k, hrun.localRun.antitone hki hx, hk, h⟩
  · rw [← Trace.upTo_state tr x fun _ hk => hm (Nat.lt_succ_iff.1 hk)]
    exact hpost hv.1

/-- The counted votes of honest validators were cast, by the confirmation. -/
theorem SlotConfirmation.cast (hrun : ACRun proposer tr H U ini)
    (h : SlotConfirmation tr H U c s D x i T p) {v : Vote sp.n} (hv : v ∈ T)
    (hH : v.val ∈ H (tr.time i)) : ∃ q ≤ i, ∃ e, VoteAt tr v.val q e ∧ e.msg = v := by
  obtain ⟨m, _, hvp⟩ := h.pooled v hv
  rw [← Trace.upTo_state tr x fun k hk => hrun.localRun.time_mono (show k ≤ i by omega)] at hvp
  obtain ⟨q, hq, e, he, hev⟩ := (hrun.upTo (hrun.localRun.time_nonneg i)).honest.pool_vote x
    h.honest m s v hvp hH
  exact ⟨q, by omega, e, (upTo_voteAt.mp he).2, hev⟩

/-- The counted votes are of committee members. -/
theorem SlotConfirmation.seats (hrun : ACRun proposer tr H U ini) (hP : CommitteePAt K tr H)
    (h : SlotConfirmation tr H U c s D x i T p) : Vote.val '' T ⊆ K.committee s := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨m, _, hvp⟩ := h.pooled v hv
  exact hP.1 _ x h.honest m (fun k hk => hrun.localRun.time_mono (show k ≤ i by omega)) s v hvp

/-- Blocks below the head of one vote are compatible. -/
theorem compatible_of_voteExtends (hU : Coherent U) {v : Vote sp.n} (h : VoteExtends U v D)
    (h' : VoteExtends U v E) : Compatible U D E :=
  let ⟨_, hR, hRr, hD⟩ := h; let ⟨_, hR', hRr', hE⟩ := h'
  anc_total hU hD (hU.1 hR hR' (hRr.trans hRr'.symm) ▸ hE)

/-- **Two confirmations of one slot are compatible**: they count a common vote. For two optimistic
ones, fewer than half of the committee is faulty at some time `d` no earlier than both. -/
theorem SlotConfirmation.compatible (hrun : ACRun proposer tr H U ini)
    (h : SlotConfirmation tr H U c s D x i T p) (h' : SlotConfirmation tr H U c s E y j T' p')
    (one : p = none → p' = none → CommitteePAt K tr H ∧ (K.committee s).ncard = c ∧
      ∃ d, tr.time i ≤ d ∧ tr.time j ≤ d ∧ 2 * (K.committee s ∩ (H d)ᶜ).ncard < c) :
    Compatible U D E := by
  obtain ⟨v, hv, hv'⟩ := h.confirms.meet h'.confirms
    (fun P hP v hv => h'.held P hP x v (h.early v hv))
    (fun P hP v hv => h.held P hP y v (h'.early v hv)) fun hp hp' => by
      obtain ⟨hP, hc, d, hi, hj, hF⟩ := one hp hp'
      refine ⟨h.seats hrun hP, h'.seats hrun hP, hc, _, hF, fun v hv w hw hvw hh => ?_⟩
      have hm := hrun.localRun.time_mono
      have anti := hrun.localRun.antitone
      have hh := not_not.mp hh
      obtain ⟨q, hq, e, he, rfl⟩ := h.cast hrun hv (anti hi hh)
      obtain ⟨q', hq', e', he', rfl⟩ := h'.cast hrun hw (anti hj (hvw ▸ hh))
      exact congrArg _ (AC.one_vote_per_slot sp _ _ _ _
        (hrun.upTo ((hrun.localRun.time_nonneg i).trans hi)).localRun _ hh q q' e e'
        (upTo_voteAt.mpr ⟨(hm hq).trans hi, he⟩)
        (hvw ▸ upTo_voteAt.mpr ⟨(hm hq').trans hj, he'⟩)
        ((h.early _ hv).slot.trans (h'.early _ hw).slot.symm)).2
  exact compatible_of_voteExtends hrun.localRun.coherent (h.above v hv) (h'.above v hv')

/-- A result or an optimistic lock is a confirmation. -/
theorem confirmation_of_origin (hrun : ACRun proposer tr H U ini) {a b : Time}
    (hsvc : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s) (hP : CommitteePAt K tr H)
    (hsize : (K.committee s).ncard = sp.committeeSize) (hx : x ∈ H (tr.time i))
    (h : ResultAt tr x i s D CV ∨ OptimisticLockAt tr x i s D CV) (hb : tr.time i ≤ b) :
    ∃ p, SlotConfirmation tr H U sp.committeeSize s D x i CV p := by
  rcases h with h | h
  · refine ⟨_, ResultAt.confirmation hrun hsvc ha hx h hb (hsize ▸ Set.ncard_le_ncard ?_)⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hP.1 _ x hx i (fun _ hk => hrun.localRun.time_mono hk.le) s v hv
  · exact ⟨none, OptimisticLockAt.confirmation hrun hx h⟩

/-- **Results and optimistic locks of one slot are compatible**, if fewer than half of the
committee is faulty at each time by `b` at which a node can confirm optimistically. -/
theorem origins_compatible (hrun : ACRun proposer tr H U ini) {a b : Time}
    (hsvc : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s) (hP : CommitteePAt K tr H)
    (hsize : (K.committee s).ncard = sp.committeeSize)
    (hf : ∀ d, sp.ts s ≤ d → d ≤ b → d ≤ sp.ts s + 2 * sp.Δ →
      2 * (K.committee s ∩ (H d)ᶜ).ncard < sp.committeeSize)
    (hx : x ∈ H (tr.time i)) (hy : y ∈ H (tr.time j))
    (hD : ResultAt tr x i s D T ∨ OptimisticLockAt tr x i s D T)
    (hE : ResultAt tr y j s E T' ∨ OptimisticLockAt tr y j s E T')
    (hi : tr.time i ≤ b) (hj : tr.time j ≤ b) : Compatible U D E := by
  obtain ⟨p, h⟩ := confirmation_of_origin hrun hsvc ha hP hsize hx hD hi
  obtain ⟨p', h'⟩ := confirmation_of_origin hrun hsvc ha hP hsize hy hE hj
  exact h.compatible hrun h' fun e e' => ⟨hP, hsize, _, le_max_left _ _, le_max_right _ _,
    hf _ ((h.optimistic e).1.trans (le_max_left _ _)) (max_le hi hj)
      (max_le (h.optimistic e).2.le (h'.optimistic e').2.le)⟩

/-- An honest vote of the slot, cast by `t_s + Δ`, makes its validator a voter of the pool of a
regular confirmation. -/
theorem SlotConfirmation.voter (hrun : ACRun proposer tr H U ini) {P : Set (Vote sp.n)}
    (h : SlotConfirmation tr H U c s D x i T (some P)) {e : Em sp FGP} (hy : y ∈ H (tr.time j))
    (hv : VoteAt tr y j e) (hs : e.msg.slot = s) (hj : tr.time j ≤ sp.ts s + sp.Δ) :
    y ∈ voters P := by
  have h0 := hrun.localRun.time_nonneg j
  obtain ⟨ℓ, hc, he⟩ := hv
  obtain ⟨hval, hslot, -⟩ :=
    castAt_spec (hrun.upTo h0).localRun hy (upTo_castAt.mpr ⟨le_rfl, hc, he⟩)
  rcases h.held P rfl y e.msg ⟨hs, j, hy, ⟨ℓ, hc, .inl ⟨e, he, rfl⟩⟩,
    (ts_le_iff_le_slot sp h0 s).mpr (by exact_mod_cast (hs.symm.trans hslot).le),
    by linarith [sp.toParams.hΔ]⟩ with h | ⟨a, ha, -, -, -, hav, -⟩
  · exact ⟨_, h, hval⟩
  · exact ⟨a, ha, hav.trans hval⟩

/-- **A confirmation counts a vote that an honest validator cast**, if the honest voters of a
regular one outnumber the faulty committee members, or if those are fewer than half of the
committee at an optimistic one. -/
theorem SlotConfirmation.supporter (hrun : ACRun proposer tr H U ini) (hP : CommitteePAt K tr H)
    (h : SlotConfirmation tr H U sp.committeeSize s D x i T p)
    (opt : p = none → 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (reg : ∀ P ∈ p,
      (K.committee s ∩ (H (tr.time i))ᶜ).ncard < (Vote.val '' P ∩ H (tr.time i)).ncard) :
    ∃ q ≤ i, ∃ e, VoteAt tr e.msg.val q e ∧ e.msg.val ∈ H (tr.time i) ∧ e.msg ∈ T ∧
      e.msg.slot = s ∧ VoteExtends U e.msg D := by
  obtain ⟨v, hv, hH⟩ := h.confirms.honest (F := (H (tr.time i))ᶜ) (h.seats hrun hP)
    (by simpa only [Set.sdiff_compl] using reg) opt
  obtain ⟨q, hq, e, he, rfl⟩ := h.cast hrun hv (not_not.mp hH)
  exact ⟨q, hq, e, he, not_not.mp hH, hv, (h.early _ hv).slot, h.above _ hv⟩

/-- Same-slot results of writers honest at their writes are compatible, using only service
through their observation cutoff. -/
theorem result_result_compatible_window_before_at {ini} (hrun : ACRun proposer tr H U ini)
    {a b : Time} {s : Nat} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s)
    {x x' : Fin sp.n} {i i' : Nat} (hx : x ∈ H (tr.time i)) (hx' : x' ∈ H (tr.time i'))
    {C C' : Blk sp.n FGP} {CV CV' : Set (Vote sp.n)}
    (hR : ResultAt tr x i s C CV) (hR' : ResultAt tr x' i' s C' CV')
    (hi : tr.time i ≤ b) (hi' : tr.time i' ≤ b)
    (_hreset : ∀ q ≤ i, tr.RestartAt x q → tr.time q ≤ sp.ts s)
    (_hreset' : ∀ q ≤ i', tr.RestartAt x' q → tr.time q ≤ sp.ts s) :
    Compatible U C C' :=
  (ResultAt.confirmation hrun hsync ha hx hR hi (le_max_left _ _)).compatible (K := .full _) hrun
    (ResultAt.confirmation hrun hsync ha hx' hR' hi' (le_max_right _ _)) nofun

/-- A result and an optimistic lock of one slot, by writers honest at their writes, agree. -/
theorem result_optimistic_compatible_window_before_at {ini}
    (hrun : ACRun proposer tr H U ini) {K : CommitteeDict sp.n}
    {a b : Time} {s : Nat} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s)
    {x x' : Fin sp.n} {i i' : Nat} (hx : x ∈ H (tr.time i)) (hx' : x' ∈ H (tr.time i'))
    {C O : Blk sp.n FGP} {CV CV' : Set (Vote sp.n)}
    (hR : ResultAt tr x i s C CV) (hO : OptimisticLockAt tr x' i' s O CV')
    (hi : tr.time i ≤ b) (_hi' : tr.time i' ≤ b)
    (_hreset : ∀ q ≤ i, tr.RestartAt x q → tr.time q ≤ sp.ts s)
    (hP : ∀ v ∈ (tr.state x i).pool s, v.val ∈ K.committee s)
    (hsize : (K.committee s).ncard = sp.committeeSize) : Compatible U C O :=
  (ResultAt.confirmation hrun hsync ha hx hR hi (hsize ▸ Set.ncard_le_ncard
    (by rintro _ ⟨v, hv, rfl⟩; exact hP v hv))).compatible (K := K) hrun
      (OptimisticLockAt.confirmation hrun hx' hO) nofun

end Consensus.Goldilocks.AC.Growing

end
