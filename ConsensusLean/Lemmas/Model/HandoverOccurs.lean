module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Runs that hand over exist

`HandoverOccurs.of_causal`: the hand-over regime occurs among at least five validators, for every
protocol with one leader per slot and one kind of committee, if no validator is slashable on what
honest nodes saw in a run where nobody signs outside the protocol (`Run.Causal`).

Both witnesses are canonical runs from GST `g` (`canonical_run_from_causal`) with one leader `q` in
every slot. Everyone is honest and awake up to the heal point `T`. From `T + 1` on either one
validator sleeps, or `⌈n/3⌉` are compromised, taken from outside the committee as far as possible
(`exists_handover_faults`). The leader and a second validator stay honest and awake: they are the
readers of both claims. -/

namespace Consensus

open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]

/-! ### Selections -/

open Classical in
/-- An admissible selection for each specification, with `{q}` for one key. -/
private noncomputable def pick {n : Nat} (q : Fin n) (s : SelSpec n) : Finset (Fin n) :=
  if s = .sized 1 then {q} else Classical.choose s.admits_exists

private theorem pick_admits {n : Nat} (q : Fin n) (s : SelSpec n) : s.Admits (pick q s) := by
  unfold pick
  split_ifs with h
  · subst h
    change ({q} : Finset (Fin n)).card = min 1 n
    rw [Finset.card_singleton, min_eq_left (by have := q.isLt; omega)]
  · exact Classical.choose_spec s.admits_exists

private theorem pick_one {n : Nat} (q : Fin n) : pick q (.sized 1) = {q} := ite_eq_left rfl

/-- **The compromised set**: for at least five keys and every specification `s`, a set of
`(N + 2) / 3` keys and two keys `q`, `b` outside it, such that fewer than half of a nonempty
`pick q s` are in the set. It takes the keys outside the committee first; the rest is fewer than
half of the committee since `2 · (N + 2) / 3 < N`. -/
private theorem exists_handover_faults {N : Nat} (hn : 5 ≤ N) (s : SelSpec N) :
    ∃ (B : Finset (Fin N)) (q b : Fin N), B.card = (N + 2) / 3 ∧ q ≠ b ∧ q ∉ B ∧ b ∉ B ∧
      ((pick q s).Nonempty → 2 * (B ∩ pick q s).card < (pick q s).card) := by
  classical
  let C := Classical.choose s.admits_exists
  have hD : Cᶜ.card + C.card = N := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := C.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨B, hBc, hBC⟩ : ∃ B : Finset (Fin N), B.card = (N + 2) / 3 ∧
      (C.Nonempty → 2 * (B ∩ C).card < C.card) := by
    rcases le_or_gt ((N + 2) / 3) Cᶜ.card with h | h
    · obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq h
      refine ⟨B, hBc, fun hne => ?_⟩
      have h0 : B ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left hB disjoint_compl_left)
      rw [h0, Finset.card_empty]
      have := hne.card_pos
      omega
    · obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq (s := C)
        (n := (N + 2) / 3 - Cᶜ.card) (by omega)
      have hdisj : Disjoint Cᶜ G := Finset.disjoint_of_subset_right hG disjoint_compl_left
      refine ⟨Cᶜ ∪ G, by rw [Finset.card_union_of_disjoint hdisj]; omega, fun _ => ?_⟩
      have hGC : (Cᶜ ∪ G) ∩ C = G := by
        rw [Finset.union_inter_distrib_right, Finset.inter_comm Cᶜ, Finset.inter_compl,
          Finset.empty_union, Finset.inter_eq_left.mpr hG]
      rw [hGC, hGc]
      omega
  have h2 : 1 < Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨q, hq, b, hb, hqb⟩ := Finset.one_lt_card.mp h2
  refine ⟨B, q, b, hBc, hqb, Finset.mem_compl.mp hq, Finset.mem_compl.mp hb, ?_⟩
  unfold pick
  split_ifs with h
  · intro _
    rw [Finset.inter_singleton_of_notMem (Finset.mem_compl.mp hq)]
    simp
  · exact hBC

/-- **The sleeper**: for at least three keys, a key `z` and two other keys `q`, `b`, such that a
nonempty `pick q s` has a member other than `z`. -/
private theorem exists_handover_sleeper {N : Nat} (hn : 3 ≤ N) (s : SelSpec N) :
    ∃ z q b : Fin N, q ≠ b ∧ q ≠ z ∧ b ≠ z ∧
      ((pick q s).Nonempty → (pick q s \ {z}).Nonempty) := by
  classical
  let q : Fin N := ⟨0, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, (pick q s).Nonempty → c ∈ pick q s := by
    by_cases h : (pick q s).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨q, fun h' => (h h').elim⟩
  have other (x y : Fin N) : ∃ z, z ≠ x ∧ z ≠ y := by
    have h : 0 < ({x, y} : Finset (Fin N))ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_two (a := x) (b := y)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h
    exact ⟨z, by simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      not_or] using hz⟩
  obtain ⟨z, hzq, hzc⟩ := other q c
  obtain ⟨b, hbq, hbz⟩ := other q z
  exact ⟨z, q, b, hbq.symm, hzq.symm, hbz, fun h =>
    ⟨c, Finset.mem_sdiff.mpr ⟨hc h, Finset.mem_singleton.not.mpr hzc.symm⟩⟩⟩

/-! ### The point -/

/-- From `κ` on the validators of `B` are compromised and those of `Z` asleep; transaction `42` is
submitted to `src` at `0`. -/
private def witnessPoint (B Z : Finset V) (src : V) (Δ : Time) (hΔ : 0 < Δ) (H κ : Time) :
    EnvPoint V :=
  ⟨⟨Δ, hΔ, fun v t => decide (¬ (κ ≤ t ∧ v ∈ Z))⟩, fun t => if κ ≤ t then B else ∅, by
    intro a b hab
    dsimp only
    split_ifs with ha hb
    · exact Finset.Subset.refl _
    · exact (hb (ha.trans hab)).elim
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _, H, fun v t => if v = src ∧ t = 0 then [42] else []⟩

section Point

variable {B Z : Finset V} {src : V} {Δ : Time} {hΔ : 0 < Δ} {H κ : Time}

omit [Fintype V] in
private theorem faulty_subset (t : Time) : (witnessPoint B Z src Δ hΔ H κ).faultyAt t ⊆ B := by
  change (if κ ≤ t then B else ∅) ⊆ B
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

omit [Fintype V] in
private theorem faulty_before {t : Time} (h : t < κ) :
    (witnessPoint B Z src Δ hΔ H κ).faultyAt t = ∅ := ite_eq_right (not_le.mpr h)

omit [Fintype V] in
private theorem awake_good {v : V} (hv : v ∉ Z) (t : Time) :
    (witnessPoint B Z src Δ hΔ H κ).env.awake v t = true := decide_eq_true fun h => hv h.2

omit [Fintype V] in
private theorem honest_good {v : V} (hv : v ∉ B) (t : Time) :
    (witnessPoint B Z src Δ hΔ H κ).HonestAt v t := fun h => hv (faulty_subset t h)

omit [Fintype V] in
private theorem ready_good {v : V} (hv : v ∉ B) (hz : v ∉ Z) (c t : Time) :
    (witnessPoint B Z src Δ hΔ H κ).Ready c v t :=
  ⟨honest_good hv t, fun u _ _ => awake_good hz u⟩

/-- In a set `C` where the members outside `B` and `Z` outnumber those in `B`, the ready members
outnumber the compromised ones on every retained view. -/
private theorem fault_lt_ready {C : Finset V} (h : (B ∩ C).card < (C \ (B ∪ Z)).card)
    (c t d : Time) :
    ((witnessPoint B Z src Δ hΔ H κ).faultyAt d ∩ C).card <
      (((witnessPoint B Z src Δ hΔ H κ).retain d).readyAt c t ∩ C).card := by
  classical
  refine lt_of_le_of_lt (Finset.card_le_card
    (Finset.inter_subset_inter_right (faulty_subset d))) (h.trans_le (Finset.card_le_card ?_))
  intro v hv
  obtain ⟨hvC, hv⟩ := Finset.mem_sdiff.mp hv
  rw [Finset.mem_union, not_or] at hv
  unfold EnvPoint.readyAt
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    honest_good (Z := Z) (src := src) (hΔ := hΔ) (H := H) (κ := κ) hv.1 d,
    fun u _ _ => awake_good (B := B) (src := src) (hΔ := hΔ) (H := H) (κ := κ) hv.2 u⟩, hvC⟩

end Point

private theorem half_of_lt {θ : ℚ} (hθ : θ ≤ 1 / 2) {f a : Nat} (h : f < a) :
    θ * ((a : ℚ) + f) < a := by
  have h' : (f : ℚ) < a := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right hθ (by positivity : (0 : ℚ) ≤ (a : ℚ) + f)
  linarith

/-! ### The runs -/

/-- One canonical run that hands over at its heal point `T`: from `T + 1` on the validators of `B`
are compromised and those of `Z` sleep. Among all validators, and in the committee, those outside
`B` and `Z` outnumber those in `B`. -/
private theorem exists_handover_run {L : Leaders F} {K : Advert}
    (hK : K.params.OptimalFaultTolerance)
    (hα : 0 < K.params.α) (role : ∀ pub s, (F pub).selSpec (L.role pub s) = .sized 1)
    (safe : ∀ {E : Env V} (rho : Run F E), rho.ExecutionValid → rho.Causal →
      ∀ x, ¬ rho.Slashable rho.Observed x)
    (key : Fin (Fintype.card V) ≃ V) (spec : (pub : Public) → SelSpec pub.n)
    (committee_spec : ∀ pub t,
      (((F pub).participationRole t).map (F pub).selSpec).getD (.fixed .univ) = spec pub)
    (cap : Capability) (i : K.Idx) {Δ : Time} (hΔ : 1 < Δ) (g : Time)
    {B Z : Finset V} {q b : Fin (Fintype.card V)} (hqb : q ≠ b)
    (hq : key q ∉ B ∧ key q ∉ Z) (hb : key b ∉ B ∧ key b ∉ Z)
    (hall : B.card < (Finset.univ \ (B ∪ Z)).card)
    (hcom : let C := (pick q (spec ⟨Fintype.card V, Δ, zero_lt_one.trans hΔ⟩)).map key.toEmbedding
      C.Nonempty → (B ∩ C).card < (C \ (B ∪ Z)).card) :
    ∃ (E : Env V) (rho : Run F E) (T : Time), CleanAt Δ rho ∧ Handover K rho g T ∧
      healFrom K rho cap i g ≤ T ∧ LedOn L K rho cap i (readyFrom K rho g) rho.horizon ∧
      (∀ t, T < t → rho.faultyAt t = B ∧ ∀ v ∈ Z, E.awake v t = false) ∧
      ∀ a ≤ T + 1,
        rho.point.TxLiveActive (delays rho K.params.catchUp) a
          (delays rho (K.params.latency cap i)) ∧
        SafeActive (delays rho K.params.catchUp) a rho.point := by
  classical
  have hΔ0 := zero_lt_one.trans hΔ
  let T := max g 0 + (K.params.heal cap i : Time) * Δ
  let κ := T + 1
  let H := κ + Δ + (K.params.latency cap i : Time) * Δ + 2
  have hheal : 0 ≤ (K.params.heal cap i : Time) * Δ := mul_nonneg (by positivity) hΔ0.le
  have hlat : 0 ≤ (K.params.latency cap i : Time) * Δ := mul_nonneg (by positivity) hΔ0.le
  have hT0 : 0 ≤ T := add_nonneg (le_max_right _ _) hheal
  have hTκ : T < κ := lt_add_one T
  have hH : 0 ≤ H := by dsimp only [H, κ]; linarith
  let p := witnessPoint B Z (key q) Δ hΔ0 H κ
  let sel : (protoOf F p.env).Role → Finset (Fin (Fintype.card V)) :=
    fun r => pick q ((F (pubOf p.env)).selSpec r)
  obtain ⟨hash, hinj⟩ := Countable.exists_injective_nat (protoOf F p.env).Item
  obtain ⟨relay, events, hv, he, hc⟩ := canonical_run_from_causal O F V p.env p.faultyAt
    p.faultyAt_mono H hH key sel (fun r => pick_admits q _) p.submit hash g
  let rho : Run F p.env := Run.mk p.faultyAt p.faultyAt_mono H events key sel p.submit relay hash
  have hnc : ¬ rho.HashCollision :=
    Run.not_hashCollision_of_injective (Run.injectiveHash_iff.mpr hinj)
  have hC (t : Time) : committee rho t =
      (pick q (spec ⟨Fintype.card V, Δ, hΔ0⟩)).map key.toEmbedding := by
    have h := committee_spec (pubOf p.env) t
    change _ = (pick q (spec (pubOf p.env))).map key.toEmbedding
    rw [← h]
    unfold committee
    cases (F (pubOf p.env)).participationRole t with
    | none =>
      change Finset.univ = (pick q (.fixed .univ)).map key.toEmbedding
      rw [show pick q (.fixed Finset.univ) = .univ from pick_admits q (.fixed .univ)]
      ext v
      simp
    | some r => rfl
  have hhalf (t d : Time) (hne : (committee rho t).Nonempty) :
      2 * (p.faultyAt d ∩ committee rho t).card < (committee rho t).card := by
    rw [hC] at hne ⊢
    have h := hcom hne
    have h1 := Finset.card_le_card (Finset.inter_subset_inter_right (faulty_subset (B := B)
      (Z := Z) (src := key q) (hΔ := hΔ0) (H := H) (κ := κ) d)
      (u := (pick q (spec ⟨Fintype.card V, Δ, hΔ0⟩)).map key.toEmbedding))
    have h2 := Finset.card_sdiff_add_card_inter
      ((pick q (spec ⟨Fintype.card V, Δ, hΔ0⟩)).map key.toEmbedding) B
    have h3 := Finset.card_le_card (Finset.sdiff_subset_sdiff
      (Finset.Subset.refl ((pick q (spec ⟨Fintype.card V, Δ, hΔ0⟩)).map key.toEmbedding))
      (Finset.subset_union_left (s₁ := B) (s₂ := Z)))
    rw [Finset.inter_comm _ B] at h2
    change (p.faultyAt d ∩ _).card ≤ _ at h1
    omega
  have hn : (0 : ℚ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨key q⟩
  have hf : p.faultyAt T = ∅ := faulty_before hTκ
  obtain ⟨hθ, hβ, hβK⟩ := hK
  have led : LedOn L K rho cap i (readyFrom K rho g) rho.horizon := by
    refine patternRecurrence_of_all fun s j _ => ?_
    have hs : rho.sel (L.role (pubOf p.env) (s + j)) = {q} := by
      change pick q ((F (pubOf p.env)).selSpec _) = _
      rw [role, pick_one]
    change (rho.sel (L.role (pubOf p.env) (s + j))).Nonempty ∧
      ∀ k ∈ rho.sel (L.role (pubOf p.env) (s + j)), _
    rw [hs]
    refine ⟨Finset.singleton_nonempty _, fun k hk => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hk
    exact ⟨ready_good hq.1 hq.2 _ _, honest_good hq.1 _⟩
  refine ⟨p.env, rho, T, ⟨rfl, hv.toStructuralValid, hv.unforged, hnc⟩, ?_, le_rfl, led, ?_, ?_⟩
  · refine ⟨he.psync le_rfl hΔ, (he.slowWithin (n := K.params.slowDelay) le_rfl hΔ).reindex
      (f := id) (fun _ => le_rfl) (fun _ => rfl) (by
        change T ≤ H; dsimp only [H, κ]; linarith),
      ⟨?_, ?_⟩, ?_, ?_, ?_, fun t _ _ hne => hhalf t _ hne, ?_⟩
    · change ((p.faultyAt T).card : ℚ) < _
      rw [hf, hβ, Finset.card_empty, Nat.cast_zero]
      positivity
    · exact fun v t _ ht _ => decide_eq_true fun h => (h.1.trans ht).not_gt hTκ
    · intro t _ _ hne
      change ((p.faultyAt T ∩ _).card : ℚ) < _
      rw [hf, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
      exact mul_pos (by rw [hβK]; norm_num) (by exact_mod_cast hne.card_pos)
    · intro t _ _
      have h := fault_lt_ready (src := key q) (hΔ := hΔ0) (H := H) (κ := κ) (C := .univ)
        (by rwa [Finset.inter_univ]) (delays rho K.params.catchUp) t
        (p.lookAhead (delays rho K.params.ahead) t)
      rw [Finset.inter_univ, Finset.inter_univ] at h
      exact half_of_lt hθ.le h
    · intro t _ _ hne
      rw [hC] at hne ⊢
      have h := fault_lt_ready (src := key q) (hΔ := hΔ0) (H := H) (κ := κ) (hcom hne)
        (delays rho K.params.catchUp) t (p.lookAhead (delays rho K.params.committeeAhead) t)
      change (if (0 : Time) ≤ 0 then _ else _)
      simp only [le_refl, ↓reduceIte, Nat.cast_add]
      exact half_of_lt hθ.le h
    · intro u v m n hm hn' hu hw
      have h0 : convicted rho.Slashable (rho.ViewIdx u m ∪ rho.ViewIdx v n) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => safe rho hv hc x ?_
        simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨o, ho, o', ho', h⟩ := hx
        have seen {o} (ho : o ∈ rho.ViewIdx u m ∪ rho.ViewIdx v n) : o ∈ rho.Observed :=
          ho.elim (fun h => ⟨u, m, hm, hu, h⟩) fun h => ⟨v, n, hn', hw, h⟩
        exact ⟨o, seen ho, o', seen ho', h⟩
      rw [h0, Finset.card_empty, Nat.cast_zero]
      positivity
  · exact fun t ht => ⟨ite_eq_left ht, fun v hv => decide_eq_false (not_not.mpr ⟨ht, hv⟩)⟩
  · intro a ha
    have hne : key b ≠ key q := fun h => hqb (key.injective h).symm
    refine ⟨⟨42, 0, H, key q, key b, le_rfl, honest_good hq.1 _, awake_good hq.2 _, ?_, hne, ?_, ?_,
      le_rfl, ready_good hb.1 hb.2 _ _⟩, key q, key b, κ + 1, κ + 2, hne.symm,
      ha.trans_lt (lt_add_one κ), by linarith, ?_, ready_good hq.1 hq.2 _ _,
      ready_good hb.1 hb.2 _ _, ready_good hq.1 hq.2 _ _⟩
    · change 42 ∈ (if key q = key q ∧ (0 : Time) = 0 then [42] else [])
      simp
    · intro τ
      change 42 ∉ (if key b = key q ∧ τ = 0 then [42] else [])
      simp [hne]
    · change max 0 a + Δ + (K.params.latency cap i : Time) * Δ ≤ H
      have : max 0 a ≤ κ := max_le (hT0.trans hTκ.le) ha
      dsimp only [H]; linarith
    · change κ + 2 ≤ H
      dsimp only [H]; linarith

/-- **The hand-over regime occurs** among at least five validators, at the optimal fractions, for
every protocol with one leader per slot and committees of one specification (everyone, if it names
none), in which causal runs give no slashing evidence. -/
theorem HandoverOccurs.of_causal {L : Leaders F} {K : Advert}
    (hK : K.params.OptimalFaultTolerance) (hα : 0 < K.params.α)
    (role : ∀ pub s, (F pub).selSpec (L.role pub s) = .sized 1)
    (spec : (pub : Public) → SelSpec pub.n)
    (committee_spec : ∀ pub t,
      (((F pub).participationRole t).map (F pub).selSpec).getD (.fixed .univ) = spec pub)
    (safe : ∀ {E : Env V} (rho : Run F E), rho.ExecutionValid → rho.Causal →
      ∀ x, ¬ rho.Slashable rho.Observed x)
    (hn : 5 ≤ Fintype.card V) : HandoverOccurs L K V := by
  classical
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have mem {x : Fin (Fintype.card V)} {S : Finset (Fin (Fintype.card V))} :
      key x ∈ S.map key.toEmbedding ↔ x ∈ S := Finset.mem_map' key.toEmbedding
  constructor
  · intro cap i Δ g _ hΔ _
    obtain ⟨z, q, b, hqb, hqz, hbz, hC⟩ := exists_handover_sleeper (by omega : 3 ≤ Fintype.card V)
      (spec ⟨Fintype.card V, Δ, zero_lt_one.trans hΔ⟩)
    have hz {x : Fin (Fintype.card V)} (h : x ≠ z) : key x ∉ ({key z} : Finset V) :=
      fun h' => h (key.injective (Finset.mem_singleton.mp h'))
    obtain ⟨E, rho, T, hcl, hh, hheal, hled, hafter, hact⟩ := exists_handover_run hK hα role safe
      key spec committee_spec cap i hΔ g (B := ∅) (Z := {key z}) hqb
      ⟨Finset.notMem_empty _, hz hqz⟩ ⟨Finset.notMem_empty _, hz hbz⟩
      (by
        rw [Finset.card_empty, Finset.card_pos]
        exact ⟨key q, by simpa using fun h => hqz (key.injective h)⟩)
      (by
        intro C hne
        rw [Finset.empty_inter, Finset.card_empty, Finset.card_pos]
        obtain ⟨x, hx⟩ := hC (Finset.map_nonempty.mp hne)
        obtain ⟨hx, hxz⟩ := Finset.mem_sdiff.mp hx
        exact ⟨key x, Finset.mem_sdiff.mpr ⟨mem.mpr hx, by
          simpa using fun h => hxz (Finset.mem_singleton.mpr (key.injective h))⟩⟩)
    refine ⟨E, rho, T, key z, hcl, hh, hheal, hled, fun t ht _ => ⟨?_, ?_⟩, hact T (by linarith)⟩
    · intro hf
      change key z ∈ rho.faultyAt t at hf
      rw [(hafter t ht).1] at hf
      exact Finset.notMem_empty _ hf
    · exact (hafter t ht).2 _ (Finset.mem_singleton_self _)
  · intro cap i Δ g _ hΔ _
    obtain ⟨S, q, b, hS, hqb, hq, hb, hC⟩ := exists_handover_faults hn
      (spec ⟨Fintype.card V, Δ, zero_lt_one.trans hΔ⟩)
    have hSc : (S.map key.toEmbedding).card = (Fintype.card V + 2) / 3 := by
      rw [Finset.card_map, hS]
    obtain ⟨E, rho, T, hcl, hh, hheal, hled, hafter, hact⟩ := exists_handover_run hK hα role safe
      key spec committee_spec cap i hΔ g (B := S.map key.toEmbedding) (Z := ∅) hqb
      ⟨fun h => hq (mem.mp h), Finset.notMem_empty _⟩
      ⟨fun h => hb (mem.mp h), Finset.notMem_empty _⟩
      (by rw [Finset.union_empty, Finset.card_univ_sdiff]; omega)
      (by
        intro C hne
        have h := hC (Finset.map_nonempty.mp hne)
        have h1 : (S.map key.toEmbedding ∩ C).card = (S ∩ pick q
          (spec ⟨Fintype.card V, Δ, zero_lt_one.trans hΔ⟩)).card := by
          rw [← Finset.map_inter, Finset.card_map]
        have h2 := Finset.card_sdiff_add_card_inter C (S.map key.toEmbedding)
        have h3 : C.card = (pick q (spec ⟨Fintype.card V, Δ, zero_lt_one.trans hΔ⟩)).card :=
          Finset.card_map _
        rw [Finset.inter_comm C] at h2
        rw [Finset.union_empty]
        omega)
    refine ⟨E, rho, T, T + 1, hcl, hh, hheal, hled, ?_, hact _ le_rfl⟩
    change K.params.β * Fintype.card V ≤ ((rho.faultyAt (T + 1)).card : ℚ)
    rw [(hafter _ (lt_add_one T)).1, hSc, hK.β_eq]
    have h3 : (Fintype.card V : ℚ) ≤ 3 * (((Fintype.card V + 2) / 3 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : Fintype.card V ≤ 3 * ((Fintype.card V + 2) / 3))
    linarith

end Consensus

end
