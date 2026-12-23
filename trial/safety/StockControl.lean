
namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams} {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
  {C : Set (Fin sp.n)} {a b : Time} {s : Nat} {x y : Fin sp.n} {i j : Nat} {D E : Blk sp.n FGP}

/-- `x` sent or admitted `v` of slot `s` in `[t_s, t_s + 2Δ)`, while honest. -/
def Early (tr : GTrace sp FGP) (H : Time → Set (Fin sp.n)) (x : Fin sp.n) (s : Nat)
    (v : Vote sp.n) : Prop :=
  v.slot = s ∧ ∃ k, x ∈ H (tr.time k) ∧ tr.SendOrAdmit x k v ∧ sp.ts s ≤ tr.time k ∧
    tr.time k < sp.ts s + 2 * sp.Δ

/-- The pool has the vote, or two votes of its validator. -/
def Held (P : Set (Vote sp.n)) (v : Vote sp.n) : Prop := v ∈ P ∨ v.val ∈ equivocators P

/-- The votes `T` confirm: those of a regular confirmation are in its pool `P`, by validators that do
not equivocate there, and a majority of the voters; an optimistic one has three quarters. -/
def Confirm (sp : ACParams) (T : Set (Vote sp.n)) : Option (Set (Vote sp.n)) → Prop
  | some P => (∀ v ∈ T, v ∈ P ∧ v.val ∉ equivocators P) ∧
      (voters P).ncard < 2 * (Vote.val '' T).ncard
  | none => 3 * sp.committeeSize ≤ 4 * (Vote.val '' T).ncard

/-- An honest confirmation of `D` in slot `s`: reader, cut, the votes `T` it counts, and the pool
of a regular one. -/
structure Source (tr : GTrace sp FGP) (H : Time → Set (Fin sp.n)) (U : Set (Blk sp.n FGP))
    (s : Nat) (D : Blk sp.n FGP) (x : Fin sp.n) (i : Nat)
    (T : Set (Vote sp.n)) (pool : Option (Set (Vote sp.n))) : Prop where
  confirm : Confirm sp T pool
  above : ∀ v ∈ T, VoteExtends U v D
  early : ∀ v ∈ T, Early tr H x s v
  emitted : ∀ v ∈ T, v.val ∈ H (tr.time i) → ∃ q ≤ i, ∃ e, VoteAt tr v.val q e ∧ e.msg = v

/-- The votes behind a regular confirmation. -/
theorem source_regular (hrun : ACRun proposer tr H U ini) (hx : x ∈ H (tr.time i))
    {CV : Set (Vote sp.n)} (hR : ResultAt tr x i s D CV) :
    Source tr H U s D x i CV (some {v | v ∈ (tr.state x i).pool s}) := by
  have hm := hrun.localRun.time_mono
  have hr := hrun.upTo (hrun.localRun.time_nonneg i)
  have hs : (tr.upTo (tr.time i)).state x i = tr.state x i :=
    Trace.upTo_state tr x fun _ hk => hm hk.le
  have hmaj := result_majority hR
  obtain ⟨ℓ, hu, -, rfl⟩ := hR
  have hΦU := (frameIn_of_call hr.localRun hx ((upTo_updateAt hm).mpr ⟨le_rfl, hu⟩).1).2
  refine ⟨⟨fun v hv => ⟨hv.1, hv.2.1⟩, hmaj⟩,
    fun v ⟨_, _, _, R, hR, hRr, hDR⟩ => ⟨R, hΦU hR, hRr, hDR.mono hΦU⟩, fun v hv => ?_,
    fun v hv hvH => ?_⟩
  · have hv' : v ∈ ((tr.upTo (tr.time i)).state x i).pool s := hs.symm ▸ hv.1
    have hvs := state_pool_slot sp hr.localRun hrun.vstart hx i s v hv'
    obtain ⟨k, hsend, h1, h2⟩ := admitted_of_held hr.localRun hrun.vstart hx hvs hv' le_rfl
      fun k _ hst => by
        rw [hs] at hst
        have h := (resolutionTime_elim hv.2.2.1).2.2.1
        rw [hst] at h
        exact WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 h)
    obtain ⟨hkc, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    exact ⟨hvs, k, hrun.localRun.antitone hkc hx, hsend, h1, h2⟩
  · obtain ⟨q, hq, e, he, hev⟩ := hr.honest.pool_vote x hx i s v (hs.symm ▸ hv.1) hvH
    exact ⟨q, hq.le, e, (upTo_voteAt.mp he).2, hev⟩

/-- The votes behind an optimistic confirmation. -/
theorem source_optimistic (hrun : ACRun proposer tr H U ini) (hx : x ∈ H (tr.time i))
    {CV : Set (Vote sp.n)} (hO : OptimisticLockAt tr x i s D CV) :
    ∃ T, Source tr H U s D x i T none ∧ ∀ C : Set (Fin sp.n), ((∀ ℓ A, OptimisticPoint tr x i ℓ A → ∀ v ∈ A.pool s, v.val ∈ C) → Vote.val '' T ⊆ C) := by
  have hm := hrun.localRun.time_mono
  have hr := hrun.upTo (hrun.localRun.time_nonneg i)
  obtain ⟨ℓ, A, hp, hsl, hsel, -⟩ := (upTo_optimisticLockAt hm).mpr ⟨le_rfl, hO⟩
  have h34 := optimisticSelect_pass hsel
  rw [hsl] at h34
  have hΦU := (frameIn_of_call hr.localRun hx hp.1).2
  refine ⟨{v | v ∈ A.pool s ∧ AncR ℓ.frame D v.head},
    ⟨?_, fun v ⟨_, R, hR, hRr, hDR⟩ => ⟨R, hΦU hR, hRr, hDR.mono hΦU⟩, fun v hv => ?_,
    fun v hv hvH => ?_⟩, by
      rintro C hC _ ⟨v, hv, rfl⟩
      exact hC ℓ A ((upTo_optimisticPoint hm).mp hp).2 v hv.1⟩
  · exact h34.trans (Nat.mul_le_mul_left 4 (Set.ncard_le_ncard
      fun _ ⟨v, hv, hvu, h⟩ => ⟨v, ⟨hv, h⟩, hvu⟩))
  · have hvs := optimisticPoint_pool_slot hr.localRun hrun.vstart hx hp hv.1
    obtain ⟨k, hsend, h1, h2⟩ := admitted_of_held hr.localRun hrun.vstart hx hvs
      (optimisticPoint_pool_post hr.localRun hx hp s hv.1) le_rfl fun k hk _ =>
        (hm (Nat.lt_succ_iff.1 hk)).trans_lt (hsl ▸ optimisticSelect_time_lt hsel)
    obtain ⟨hkc, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    exact ⟨hvs, k, hrun.localRun.antitone hkc hx, hsend, h1, h2⟩
  · obtain ⟨-, q, hq, e, he, hev⟩ := optimisticPoint_pool_vote hr hx hp hv.1 hvH
    exact ⟨q, hq, e, (upTo_voteAt.mp he).2, hev⟩

/-- A regular confirmation holds every early vote of an honest node. -/
theorem held_of_early (hrun : ACRun proposer tr H U ini) (hsvc : ServiceWindowBefore H U a b tr)
    (ha : a ≤ sp.ts s) (hy : y ∈ H (tr.time j)) {CV : Set (Vote sp.n)}
    (hR : ResultAt tr y j s D CV) (hb : tr.time j ≤ b) {v : Vote sp.n} (hv : Early tr H x s v) :
    Held {v | v ∈ (tr.state y j).pool s} v := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨_, _, hc, ht, hrs, -⟩ := result_side hrun hy hR
  obtain ⟨rfl, k, hx, hsend, h1, h2⟩ := hv
  exact sync_window_before_forward hrun.localRun hsvc hx hsend (ha.trans h1) (by linarith) hy hc
    (fun q hq hqr => (hrs q hq hqr).trans h1) (by linarith) fun t ht₁ ht₂ => by
      rw [CompatibleSides.slot_of_lt (h1.trans ht₁) (by linarith)]; omega

/-- Early votes of one confirmation and the counted votes of a regular one for an incompatible block
have different validators. -/
theorem Source.count (hrun : ACRun proposer tr H U ini) {T T' p} {P : Set (Vote sp.n)}
    (h : Source tr H U s D x i T p) (h' : Source tr H U s E y j T' (some P))
    (forth : ∀ v, Early tr H x s v → Held P v) (hnc : ¬ Compatible U D E) :
    (Vote.val '' T).ncard + (Vote.val '' T').ncard ≤ (voters P).ncard :=
  side_count hrun.localRun.coherent
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(h'.confirm.1 v hv).2, v, (h'.confirm.1 v hv).1, rfl, h'.above v hv⟩)
    (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, rfl, h.above v hv, forth v (h.early v hv)⟩) hnc

/-- **Two confirmations of one slot agree.** -/
theorem Source.compatible (hrun : ACRun proposer tr H U ini) {T T' p p'}
    (h : Source tr H U s D x i T p) (h' : Source tr H U s E y j T' p')
    (forth : ∀ P ∈ p', ∀ v, Early tr H x s v → Held P v)
    (back : ∀ P ∈ p, ∀ v, Early tr H y s v → Held P v)
    (seats : ∀ P, p = some P ∧ p' = none ∨ p = none ∧ p' = some P →
      (voters P).ncard ≤ sp.committeeSize)
    (faults : p = none → p' = none → Vote.val '' T ⊆ C ∧ Vote.val '' T' ⊆ C ∧
      C.ncard = sp.committeeSize ∧
      2 * (C ∩ (H (max (tr.time i) (tr.time j)))ᶜ).ncard < C.ncard) : Compatible U D E := by
  by_contra hnc
  have hnc' : ¬ Compatible U E D := fun h => hnc h.symm
  rcases p with _ | P <;> rcases p' with _ | P'
  · obtain ⟨hC, hC', hc, hF⟩ := faults rfl rfl
    obtain ⟨_, ⟨⟨v, hv, rfl⟩, w, hw, hvw⟩, hF⟩ := quorums_meet C hc hC hC' h.confirm h'.confirm hF
    have hh := not_not.mp hF
    have hm := hrun.localRun.time_mono
    obtain ⟨q, hq, e, he, rfl⟩ := h.emitted v hv (hrun.localRun.antitone (le_max_left _ _) hh)
    obtain ⟨q', hq', e', he', rfl⟩ := h'.emitted w hw
      (hrun.localRun.antitone (le_max_right _ _) (hvw ▸ hh))
    have hd := (hrun.localRun.time_nonneg i).trans (le_max_left _ (tr.time j))
    obtain ⟨-, rfl⟩ := one_vote_per_slot sp _ _ _ _ (hrun.upTo hd).localRun _ hh q q' e e'
      (upTo_voteAt.mpr ⟨(hm hq).trans (le_max_left _ _), he⟩)
      (hvw ▸ upTo_voteAt.mpr ⟨(hm hq').trans (le_max_right _ _), he'⟩)
      ((h.early _ hv).1.trans (h'.early _ hw).1.symm)
    obtain ⟨R, hR, hRr, hD⟩ := h.above _ hv
    obtain ⟨R', hR', hRr', hE⟩ := h'.above _ hw
    obtain rfl := hrun.localRun.coherent.1 hR hR' (hRr.trans hRr'.symm)
    exact hnc (anc_total hrun.localRun.coherent hD hE)
  · have := h.count hrun h' (forth P' rfl) hnc
    have := seats P' (.inr ⟨rfl, rfl⟩)
    have := h'.confirm.2
    have h := h.confirm
    change 3 * _ ≤ _ at h
    omega
  · have := h'.count hrun h (back P rfl) hnc'
    have := seats P (.inl ⟨rfl, rfl⟩)
    have := h.confirm.2
    have h := h'.confirm
    change 3 * _ ≤ _ at h
    omega
  · have := h.count hrun h' (forth P' rfl) hnc
    have := h'.count hrun h (back P rfl) hnc'
    have := h.confirm.2
    have := h'.confirm.2
    omega

/-- A confirmation counts a vote of an honest validator. -/
theorem Source.honest {T p} (h : Source tr H U s D x i T p) {F : Set (Fin sp.n)}
    (reg : ∀ P ∈ p, voters P ⊆ C ∧ (C ∩ F).ncard < (voters P \ F).ncard)
    (opt : p = none → Vote.val '' T ⊆ C ∧ 2 * (C ∩ F).ncard < sp.committeeSize) :
    ∃ v ∈ T, v.val ∉ F := by
  by_contra! hn
  have h := h.confirm
  rcases p with _ | P
  · obtain ⟨hC, _⟩ := opt rfl
    change 3 * _ ≤ _ at h
    have := Set.ncard_le_ncard (s := Vote.val '' T) (t := C ∩ F)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hC ⟨w, hw, rfl⟩, hn w hw⟩)
    omega
  · obtain ⟨hC, _⟩ := reg P rfl
    have := h.2
    have := Set.ncard_le_ncard (s := Vote.val '' T) (t := voters P ∩ F)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, (h.1 w hw).1, rfl⟩, hn w hw⟩)
    have := Set.ncard_le_ncard (Set.inter_subset_inter_left F hC)
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (voters P) F (Set.toFinite _)
    omega

theorem result_result_compatible_window_before_at' (hrun : ACRun proposer tr H U ini)
    {a b : Time} {s : Nat} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s)
    {x x' : Fin sp.n} {i i' : Nat} (hx : x ∈ H (tr.time i)) (hx' : x' ∈ H (tr.time i'))
    {C C' : Blk sp.n FGP} {CV CV' : Set (Vote sp.n)}
    (hR : ResultAt tr x i s C CV) (hR' : ResultAt tr x' i' s C' CV')
    (hi : tr.time i ≤ b) (hi' : tr.time i' ≤ b)
    (_hreset : ∀ q ≤ i, tr.RestartAt x q → tr.time q ≤ sp.ts s)
    (_hreset' : ∀ q ≤ i', tr.RestartAt x' q → tr.time q ≤ sp.ts s) :
    Compatible U C C' :=
  (source_regular hrun hx hR).compatible (C := ∅) hrun (source_regular hrun hx' hR')
    (by rintro _ ⟨⟩ v hv; exact held_of_early hrun hsync ha hx' hR' hi' hv)
    (by rintro _ ⟨⟩ v hv; exact held_of_early hrun hsync ha hx hR hi hv) (by simp) nofun

theorem result_optimistic_compatible_window_before_at'
    (hrun : ACRun proposer tr H U ini) {K : CommitteeDict sp.n}
    {a b : Time} {s : Nat} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s)
    {x x' : Fin sp.n} {i i' : Nat} (hx : x ∈ H (tr.time i)) (hx' : x' ∈ H (tr.time i'))
    {C O : Blk sp.n FGP} {CV CV' : Set (Vote sp.n)}
    (hR : ResultAt tr x i s C CV) (hO : OptimisticLockAt tr x' i' s O CV')
    (hi : tr.time i ≤ b) (_hi' : tr.time i' ≤ b)
    (_hreset : ∀ q ≤ i, tr.RestartAt x q → tr.time q ≤ sp.ts s)
    (hP : ∀ v ∈ (tr.state x i).pool s, v.val ∈ K.committee s)
    (hsize : (K.committee s).ncard = sp.committeeSize) : Compatible U C O :=
  let ⟨_, h, _⟩ := source_optimistic hrun hx' hO
  (source_regular hrun hx hR).compatible (C := ∅) hrun h nofun
    (by rintro _ ⟨⟩ v hv; exact held_of_early hrun hsync ha hx hR hi hv) (by
      rintro P (⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩)
      exact hsize ▸ Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hP v hv)) nofun

end Consensus.Goldilocks.AC.Growing

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)
open AC.Growing (Source source_regular source_optimistic held_of_early)
variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}

/-- An optimistic confirmation of slot `s` is in `[t_s, t_s + 2Δ)`. -/
theorem optimistic_time (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {x : Fin sp.n} {q s : Nat} {B : (goldilocksNode sp).Blk} {BV : Set (Vote sp.n)}
    (h : AC.OptimisticLockAt tr.projAC x q s B BV) :
    sp.ts s ≤ tr.time q ∧ tr.time q < sp.ts s + 2 * sp.Δ := by
  obtain ⟨ell, A, _, rfl, hsel, _⟩ := h
  exact ⟨(AC.ts_le_iff_le_slot sp (run.time_nonneg q) _).2 le_rfl, AC.optimisticSelect_time_lt hsel⟩

theorem pool_seats (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K) {x : Fin sp.n} {i s : Nat}
    (hx : x ∈ H (tr.time i)) :
    AC.voters {v | v ∈ (tr.projAC.state x i).pool s} ⊆ K.committee s := by
  rintro _ ⟨v, hv, rfl⟩
  exact hKB.hP.1 _ x hx i (fun _ h => run.time_mono h.le) s v hv

theorem compatible_of_voteExtends' (coherent : Coherent (tr.HonestBlocksAt H)) {v : Vote sp.n}
    {C C' : (goldilocksNode sp).Blk} (h : AC.VoteExtends (tr.HonestBlocksAt H) v C)
    (h' : AC.VoteExtends (tr.HonestBlocksAt H) v C') : Compatible (tr.HonestBlocksAt H) C C' :=
  let ⟨_, hR, hRr, hC⟩ := h; let ⟨_, hR', hRr', hC'⟩ := h'
  Anc.total coherent hC (coherent.1 hR hR' (hRr.trans hRr'.symm) ▸ hC')

theorem same_label_compatible_at'
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C C' : (goldilocksNode sp).Blk} {s : Nat}
    (hs₀ : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b)
    (hC' : OriginWithin tr H C' s b) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have src : ∀ {C}, OriginWithin tr H C s b → ∃ x i T pool, tr.time i ≤ b ∧
      Source tr.projAC H (tr.HonestBlocksAt H) s C x i T pool ∧
      (∀ P ∈ pool, AC.voters P ⊆ K.committee s ∧
        ∀ y v, AC.Growing.Early tr.projAC H y s v → AC.Growing.Held P v) ∧
      (pool = none → Vote.val '' T ⊆ K.committee s ∧ sp.ts s ≤ tr.time i ∧
        tr.time i < sp.ts s + 2 * sp.Δ) := by
    intro C hC
    obtain ⟨x, i, CV, hx, hi, hR | hO⟩ := originWithin_iff.1 hC
    · refine ⟨x, i, CV, _, hi, source_regular hac hx hR, ?_, nofun⟩
      rintro _ ⟨⟩
      refine ⟨pool_seats run hKB hx, fun y v hv => ?_⟩
      exact held_of_early hac ⟨hsync.message, hsync.acRelay⟩ ha hx hR hi hv
    · obtain ⟨T, hT, hTC⟩ := source_optimistic hac hx hO
      exact ⟨x, i, T, none, hi, hT, nofun, fun _ => ⟨hTC _ fun ℓ A h => hKB.hP.2 x i ℓ A hx h s,
        optimistic_time run hO⟩⟩
  obtain ⟨x, i, T, p, hi, h, hold, hopt⟩ := src hC
  obtain ⟨y, j, T', p', hj, h', hold', hopt'⟩ := src hC'
  refine h.compatible (C := K.committee s) hac h' (fun P hP => (hold' P hP).2 x)
    (fun P hP => (hold P hP).2 y) (fun P hP => hKB.hsize s ▸ Set.ncard_le_ncard ?_) fun hp hp' => ?_
  · rcases hP with ⟨h, -⟩ | ⟨-, h⟩
    exacts [(hold P h).1, (hold' P h).1]
  obtain ⟨hTC, h0, h2⟩ := hopt hp
  obtain ⟨hTC', -, h2'⟩ := hopt' hp'
  exact ⟨hTC, hTC', hKB.hsize s, hBK.twoK s _ hs₀ (h0.trans (le_max_left _ _)) (max_le hi hj)
    (max_le h2.le h2'.le)⟩

theorem honest_supporter_at'
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ b ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b) :
    ∃ x j e, HVoteAt tr H x j e ∧ tr.time j ≤ b ∧ e.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  have hΔ := sp.toParams.hΔ
  have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC :=
    ⟨hsync.message, hsync.acRelay⟩
  obtain ⟨X, r, CV, hX, hrb, hO⟩ := originWithin_iff.1 hC
  have fin : ∀ {T p}, Source tr.projAC H (tr.HonestBlocksAt H) s C X r T p →
      (∃ v ∈ T, v.val ∉ (H (tr.time r))ᶜ) → ∃ x j e, HVoteAt tr H x j e ∧ tr.time j ≤ b ∧
        e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
    rintro T p h ⟨v, hv, hvH⟩
    obtain ⟨q, hq, e, he, rfl⟩ := h.emitted v hv (not_not.mp hvH)
    exact ⟨_, q, e, hVoteAt_iff.mpr ⟨run.antitone (run.time_mono hq) (not_not.mp hvH), he⟩,
      (run.time_mono hq).trans hrb, (h.early _ hv).1, h.above _ hv⟩
  rcases hO with hR | hO
  · have hC := pool_seats run hKB hX (s := s)
    have h := source_regular hac hX hR
    refine fin h (h.honest (C := K.committee s) ?_ nofun)
    rintro _ ⟨⟩
    refine ⟨hC, ?_⟩
    obtain ⟨ell, hu, -, -⟩ := hR
    have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
    have hsr : sp.ts s + sp.Δ ≤ tr.time r := by linarith
    have h0 : 0 ≤ sp.ts s + sp.Δ := by simp only [ACParams.ts]; positivity
    refine (hBK.slotK s (tr.time r) hs hsr hrb ht.le).trans_le (Set.ncard_le_ncard ?_)
    rintro y ⟨hyK, hy, hw, hj⟩
    have hyd := run.antitone hsr hy
    obtain ⟨k, e, hv, hes, hk⟩ := vote_of_awake_joined_at run calendar hac hyd
      (fun i hi => (hKB.hGate _ h0 y hyd i hi s).mpr hyK) hw
      ((projAC_joinedAt_iff run.time_nonneg y _).mpr hj)
    have hp := participant_of_vote (hac.upTo (run.time_nonneg r)).localRun
      (hsvc.retain hac.localRun) ha hX ((AC.upTo_updateAt run.time_mono).mpr ⟨le_rfl, hu⟩) hrb hy
      (AC.upTo_voteAt.mpr ⟨hk.trans hsr, (hVoteAt_iff.mp hv).2⟩) hes hk
    rw [Trace.upTo_state tr.projAC X (fun _ h => run.time_mono h.le)] at hp
    exact ⟨hp, not_not.mpr hy⟩
  · obtain ⟨T, h, hTC⟩ := source_optimistic hac hX hO
    obtain ⟨h0, h2⟩ := optimistic_time run hO
    exact fin h (h.honest nofun fun _ => ⟨hTC _ fun ℓ A h => hKB.hP.2 X r ℓ A hX h s,
      hKB.hsize s ▸ hBK.twoK s _ hs h0 hrb h2.le⟩)

theorem origins_below_succ_at'
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs : σ₀ ≤ s)
    (ha : a ≤ sp.ts s)
    (hP : HealedOriginsBelow tr H g rL rO s b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedOriginsBelow tr H g rL rO (s + 1) b := by
  rw [healedOriginsBelow_iff] at hP ⊢
  have hnew : ∀ C C' j, j < s → HealedOrigin tr H g rL rO C s b →
      HealedOrigin tr H g rL rO C' j b → Compatible (tr.HonestBlocksAt H) C C' := by
    intro C C' j hj hC hC'
    obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨x, i, e, hv, hib, hes, Hd, hHd, hHdr, hOH⟩ :=
      honest_supporter_at' run calendar hac hKB hsync hBK hs ha hO
    exact compatible_of_voteExtends' coherent ⟨Hd, hHd, hHdr, hCO.trans hOH⟩
      (healedVotesBelow_iff.1 hV C' j hC' x i e hv hib (by omega) (by omega))
  intro C j C' j' hj hj' hC hC'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hP C j C' j' hj hj' hC hC'
  · exact Or.symm (hnew C' C j hj hC' hC)
  · exact hnew C C' j' hj' hC hC'
  · obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨O', hO', hC'O'⟩ := healed_below_origin_at run hac hC'
    rcases same_label_compatible_at' run hac hKB hsync hBK hs ha hO hO' with h | h
    · exact Anc.total coherent (hCO.trans h) hC'O'
    · exact Anc.total coherent hCO (hC'O'.trans h)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
#print axioms Consensus.Goldilocks.Compose.Growing.SleepyKernel.same_label_compatible_at'
#print axioms Consensus.Goldilocks.Compose.Growing.SleepyKernel.honest_supporter_at'
#print axioms Consensus.Goldilocks.Compose.Growing.SleepyKernel.origins_below_succ_at'
#print axioms Consensus.Goldilocks.AC.Growing.result_optimistic_compatible_window_before_at'
