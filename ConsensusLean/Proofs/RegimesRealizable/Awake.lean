module
public import ConsensusLean.Proofs.RegimesRealizable.Growth
public import ConsensusLean.Proofs.RegimesRealizable.Placement
public import ConsensusLean.Lemmas.Model.OneRun
public import ConsensusLean.Lemmas.Model.Truncate
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Problem.SleepyIn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Runs with chosen submissions on which a group turns faulty together

`exists_awakeRun_of`: for every group size below half of the validators there is a group `X` such
that, for every time `κ` and every list of submissions, a run exists on which everybody is always
awake, the network is synchronous, one validator outside `X` proposes every block, and exactly `X`
turns faulty, at `κ`. Its committees and participation are healthy, sleepy, and in an outage, at any
outage times. In that outage no message is late.

A protocol whose blocks can change its validator set shows its changes on these runs. The size is
all that the committees need: `X` avoids the committee as far as it can. `exists_awakeRun` is the
form for chain-shape protocols. -/

namespace Consensus.Shape
open Blocks Model

variable {O : OutputSchema} {V : Type} [Fintype V] [DecidableEq V]

/-- A synchronous run without a hash collision on which everybody is always awake, what validators
release is all that arrives, the leader of every slot is honest and ready, and the validators `X`
turn faulty at `κ`. `led` and `led_until` give the leader patterns of the final output on the run
and on its beginnings. -/
structure AwakeRun {F : ProtocolFamily O} {E : Env V} (L : Leaders F) (K : Advert)
    (rho : Model.Run F E) (X : Finset V) (κ : Time) : Prop where
  valid : rho.ExecutionValid
  clean : ¬ rho.HashCollision
  causal : rho.Causal
  relay : rho.relay = Model.eagerRelay E rho.faultyAt rho.submit
  eager : rho.log.EagerFrom rho.point 0
  served : rho.TicksServed
  awake : ∀ v t, E.awake v t = true
  faulty : ∀ t, rho.faultyAt t = if κ ≤ t then X else ∅
  committee : ∀ a b, rho.point.CommitteeHealthyOn (committee rho) K.params.βK a b
  sleepy : Sleepy K rho
  outage : ∀ T b₀ b₁, OutageTimes K.params E.ΔAC T b₀ b₁ → Outage K rho T b₀ b₁
  led : ∀ i a b, LedOn L K rho .final i a b
  led_until : ∀ t i a b, LedOn L K (rho.truncate t) .final i a b

/-- A group of `m` validators, fewer than half of all, that holds fewer than half of `C`, and a
validator outside it. -/
private theorem exists_group (C : Finset V) {m : Nat} (hm : 2 * m < Fintype.card V) :
    ∃ (q : V) (X : Finset V), X.card = m ∧ q ∉ X ∧ (C.Nonempty → 2 * (X ∩ C).card < C.card) := by
  have hc : Cᶜ.card + C.card = Fintype.card V := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ C
    omega
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · obtain ⟨q⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨X, hX, hXm⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase q) (n := m) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]; omega)
    exact ⟨q, X, hXm, fun h => Finset.notMem_erase q _ (hX h), fun h => absurd rfl h.ne_empty⟩
  by_cases h : m ≤ Cᶜ.card
  · obtain ⟨X, hX, hXm⟩ := Finset.exists_subset_card_eq h
    refine ⟨q, X, hXm, fun h => Finset.mem_compl.1 (hX h) hq, fun hC => ?_⟩
    have : X ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_left.2 fun v hv => Finset.mem_compl.1 (hX hv))
    rw [this, Finset.card_empty]
    exact Finset.card_pos.2 hC
  · obtain ⟨B, hB, hBm⟩ := Finset.exists_subset_card_eq (s := C.erase q) (n := m - Cᶜ.card) (by
      rw [Finset.card_erase_of_mem hq]; omega)
    have hBC : B ⊆ C := hB.trans (Finset.erase_subset _ _)
    have hd : Disjoint Cᶜ B := Finset.disjoint_left.2 fun v h1 h2 => Finset.mem_compl.1 h1 (hBC h2)
    refine ⟨q, Cᶜ ∪ B, ?_, fun h => ?_, fun _ => ?_⟩
    · rw [Finset.card_union_of_disjoint hd]; omega
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_compl.1 h hq
      · exact Finset.notMem_erase q C (hB h)
    · have : (Cᶜ ∪ B) ∩ C = B := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hBC,
          Finset.inter_comm, Finset.inter_compl, Finset.empty_union]
      rw [this]; omega

section Point
variable (E : Env V) (X : Finset V) (κ H : Time) (submit : V → Time → List Tx)

/-- The environment of an `AwakeRun`. -/
private def awakePoint : EnvPoint V :=
  ⟨E, fun t => if κ ≤ t then X else ∅, by
    intro a b hab
    dsimp only
    split_ifs with ha hb
    · exact Finset.Subset.refl _
    · exact absurd (ha.trans hab) hb
    · exact Finset.empty_subset _
    · exact Finset.Subset.refl _, H, submit⟩

variable {E X κ H submit}

omit [Fintype V] [DecidableEq V] in
private theorem faulty_sub (t : Time) : (awakePoint E X κ H submit).faultyAt t ⊆ X := by
  change (if κ ≤ t then X else ∅) ⊆ X
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

variable (haw : ∀ v t, E.awake v t = true)
include haw

private theorem readyAt_retain (c d t : Time) :
    ((awakePoint E X κ H submit).retain d).readyAt c t =
      ((awakePoint E X κ H submit).faultyAt d)ᶜ := by
  classical
  ext v
  rw [Finset.mem_compl]
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2.1
  · intro h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, fun _ _ _ => haw _ _⟩

omit [DecidableEq V] in
private theorem ready_card (hX : 2 * X.card < Fintype.card V) (c d t : Time) :
    (1 / 2 : ℚ) * Fintype.card V <
      ((((awakePoint E X κ H submit).retain d).readyAt c t).card : ℚ) := by
  classical
  rw [readyAt_retain haw, Finset.card_compl]
  have h1 := Finset.card_le_card (faulty_sub (E := E) (X := X) (κ := κ) (H := H)
    (submit := submit) d)
  have h2 : Fintype.card V < 2 * (Fintype.card V -
      ((awakePoint E X κ H submit).faultyAt d).card) := by omega
  have h3 : (Fintype.card V : ℚ) < 2 * ((Fintype.card V -
      ((awakePoint E X κ H submit).faultyAt d).card : Nat) : ℚ) := by exact_mod_cast h2
  linarith

omit [DecidableEq V] in
private theorem point_sleepy (hX : 2 * X.card < Fintype.card V) (c W a b : Time) :
    (awakePoint E X κ H submit).SleepyOn (1 / 2) c W a b := by
  classical
  intro t _ _
  rw [EnvPoint.readyAbove_iff_union]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ _) (by norm_num)).trans_lt
    (ready_card haw hX c _ t)

private theorem point_eta (hX : 2 * X.card < Fintype.card V) (η c W a b : Time) :
    (awakePoint E X κ H submit).EtaSleepyOn (1 / 2) η c W a b := by
  intro t _ _
  have key : ∀ A : Finset V, (1 / 2 : ℚ) * A.card <
      ((((awakePoint E X κ H submit).retain ((awakePoint E X κ H submit).lookAhead W t)).readyAt
        c t).card : ℚ) := fun A =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ _) (by norm_num)).trans_lt
      (ready_card haw hX c _ t)
  unfold EnvPoint.EtaReadyAbove
  split_ifs
  · exact (EnvPoint.readyAbove_iff_union ..).mpr (key _)
  · exact key _

private theorem point_committee {C : Finset V} (hC : C.Nonempty → 2 * (X ∩ C).card < C.card)
    (η c W : Time) (hc : 0 ≤ c) :
    (awakePoint E X κ H submit).CommitteeSleepyOn (fun _ => C) (1 / 2) η c W 0 H := by
  refine committee_of_constant_awake (awakePoint E X κ H submit) C _ η c W (by norm_num) hc
    (fun v t u => (haw v t).trans (haw v u).symm) fun d hne => ?_
  have e : ((awakePoint E X κ H submit).retain d).awakeAt 0 ∩ C =
      C \ ((awakePoint E X κ H submit).faultyAt d) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun h => ⟨h.2, ?_⟩, fun h => ⟨Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
      ⟨Finset.mem_univ _, h.2⟩, haw _ _⟩, h.1⟩⟩
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h.1).1).2
  have h1 := Finset.card_sdiff_add_card_inter C ((awakePoint E X κ H submit).faultyAt d)
  rw [Finset.inter_comm] at h1
  have h2 := Finset.card_le_card (Finset.inter_subset_inter (faulty_sub (E := E) (X := X) (κ := κ)
    (H := H) (submit := submit) d) (Finset.Subset.refl C))
  have h3 := hC hne
  rw [e]
  have h4 : ((C \ ((awakePoint E X κ H submit).faultyAt d)).card : ℚ) +
      (((awakePoint E X κ H submit).faultyAt d ∩ C).card : ℚ) = C.card := by exact_mod_cast h1
  have h5 : 2 * (((awakePoint E X κ H submit).faultyAt d ∩ C).card : ℚ) < C.card := by
    exact_mod_cast (by omega : 2 * ((awakePoint E X κ H submit).faultyAt d ∩ C).card < C.card)
  linarith

end Point

/-- **Runs with chosen submissions**, for every group size below half of the validators, of any
protocol whose selections can name every validator the proposer of all slots, with one committee `D`
at all times. -/
theorem exists_awakeRun_of {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    (hK : K.params.OptimalFaultTolerance) {E : Env V} (haw : ∀ v t, E.awake v t = true)
    (hΔ : 1 < E.ΔAC) (D : Finset (Fin (Fintype.card V)))
    (hsel : ∀ q, ∃ sel, (protoOf F E).SelAdmits sel ∧ (∀ s, sel (L.role (pubOf E) s) = {q}) ∧
      ∀ t, ((protoOf F E).participationRole t).elim Finset.univ sel = D) {m : Nat}
    (hm : 2 * m < Fintype.card V) : ∃ (key : Fin (Fintype.card V) ≃ V) (q : V) (X : Finset V),
      X.card = m ∧ q ∉ X ∧ ∀ (κ H : Time) (submit : V → Time → List Tx), 0 ≤ H →
        ∃ rho : Model.Run F E, AwakeRun L K rho X κ ∧ rho.key = key ∧
          rho.horizon = H ∧ rho.submit = submit := by
  let key : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let C := D.map key.toEmbedding
  obtain ⟨q, X, hXm, hq, hXC⟩ := exists_group C hm
  obtain ⟨sel, hadm, hlead, hC⟩ := hsel (key.symm q)
  refine ⟨key, q, X, hXm, hq, fun κ H submit hH => ?_⟩
  let p := awakePoint E X κ H submit
  obtain ⟨hash, hinj⟩ := Countable.exists_injective_nat (protoOf F E).Item
  obtain ⟨events, hv, he, hcau, hser⟩ := Model.canonical_run_eager O F V E p.faultyAt
    p.faultyAt_mono H hH
    key sel hadm submit hash 0
  let rho := Model.Run.mk (F := F) (E := E) p.faultyAt p.faultyAt_mono H events key sel
    submit (Model.eagerRelay E p.faultyAt submit) hash
  have hnc : ¬ rho.HashCollision :=
    Model.Run.not_hashCollision_of_injective (Model.Run.injectiveHash_iff.mpr hinj)
  have hcom : committee rho = fun _ => C := by
    funext t
    have h := hC t
    unfold committee
    cases hr : (protoOf F E).participationRole t with
    | none =>
      rw [hr] at h
      change _ = D.map key.toEmbedding
      rw [← show Finset.univ = D from h]
      exact (Finset.map_univ_equiv key).symm
    | some r =>
      rw [hr] at h
      exact congrArg (Finset.map key.toEmbedding) h
  have honest : ∀ t, q ∉ p.faultyAt t := fun t h => hq (faulty_sub (E := E) (H := H)
    (submit := submit) t h)
  have led : ∀ i a b, LedOn L K rho .final i a b := fun i a b =>
    patternRecurrence_of_all fun s j _ => by
      unfold HonestReadyIn
      change ((sel (L.role (pubOf E) (s + j))).Nonempty ∧ ∀ k ∈ sel (L.role (pubOf E) (s + j)), _)
      rw [hlead]
      refine ⟨Finset.singleton_nonempty _, fun k hk => ?_⟩
      obtain rfl := Finset.mem_singleton.1 hk
      change p.Ready _ (key (key.symm q)) _ ∧ p.HonestAt (key (key.symm q)) _
      rw [Equiv.apply_symm_apply]
      exact ⟨⟨honest _, fun u _ _ => haw _ _⟩, honest _⟩
  refine ⟨rho, ⟨hv, hnc, hcau, rfl, he, hser rfl, haw, fun _ => rfl, fun a b => ?_,
    ⟨he.psync le_rfl hΔ,
    ?_, ?_⟩, fun T b₀ b₁ hT => ⟨hT, ⟨he.syncUntil (Model.Run.log_sendsFromZero rho hv) le_rfl hΔ
      b₀, he.psync ?_ hΔ⟩, ?_, fun δ _ _ => ?_⟩, led, fun t i a b => ?_⟩, rfl, rfl, rfl⟩
  · rw [hcom, hK.βK_eq]
    intro t _ _ hC
    have h1 := Finset.card_le_card (Finset.inter_subset_inter (faulty_sub (E := E) (X := X) (κ := κ)
      (H := H) (submit := submit) b) (Finset.Subset.refl C))
    have h2 := hXC hC
    have : 2 * ((rho.point.faultyAt b ∩ C).card : ℚ) < C.card := by
      exact_mod_cast (lt_of_le_of_lt (Nat.mul_le_mul_left 2 h1) h2)
    linarith
  · rw [hK.θ_eq]
    exact (point_sleepy haw (by omega) _ _ _ _).sleepyIn
  · rw [hcom, hK.θ_eq]
    exact EnvPoint.sleepyIn_iff_committee.2 <| point_committee haw hXC _ _ _
      (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le)
  · have := mul_nonneg (Int.natCast_nonneg K.params.lag) E.ΔAC_pos.le
    linarith [hT.1, hT.2.1, hT.2.2.1]
  · rw [hK.θ_eq]
    exact (point_eta haw (by omega) _ _ _ _ _).sleepyIn
  · rw [hcom, hK.θ_eq]
    exact EnvPoint.sleepyIn_iff_committee.2 <| point_committee haw hXC _ _ _
      (le_max_of_le_left (mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le))
  · rw [Model.Run.truncate_eq]
    exact patternRecurrence_of_all fun s j _ => by
      unfold HonestReadyIn
      change ((sel (L.role (pubOf E) (s + j))).Nonempty ∧ ∀ k ∈ sel (L.role (pubOf E) (s + j)), _)
      rw [hlead]
      refine ⟨Finset.singleton_nonempty _, fun k hk => ?_⟩
      obtain rfl := Finset.mem_singleton.1 hk
      change (key (key.symm q) ∉ p.faultyAt _ ∧ _) ∧ key (key.symm q) ∉ p.faultyAt _
      rw [Equiv.apply_symm_apply]
      exact ⟨⟨honest _, fun u _ _ => haw _ _⟩, honest _⟩

private theorem selected_elim {F : ProtocolFamily O} (E : Env V)
    (x : (sysExternal O F V).Ext E) (t : Time) : (sysExternal O F V).selected E x t =
      (((F (pubOf E)).participationRole t).elim Finset.univ x.2).map x.1.toEmbedding := by
  change _ = (((protoOf F E).participationRole t).elim Finset.univ x.2).map x.1.toEmbedding
  cases h : (protoOf F E).participationRole t with
  | none =>
    simp only [sysExternal, h, Option.elim_none]
    exact (Finset.map_univ_equiv x.1).symm
  | some r => simp only [sysExternal, h, Option.elim_some]

omit [DecidableEq V] in
/-- A chain-shape protocol can have one committee at all times and any validator as the proposer of
all slots. -/
theorem exists_lead_selection {Info : Type} [DecidableEq Info] [Countable Info]
    (F : ChainShapeFamily O Info) {L : Leaders (compiled F)}
    (hR : ∀ pub s, L.role pub s = ShapeRole.proposer s) (E : Env V)
    (hF : ∀ s, (F (pubOf E)).skel.proposerSel s = .sized 1) (hV : 0 < Fintype.card V) :
    ∃ D : Finset (Fin (Fintype.card V)), ∀ q, ∃ sel, (protoOf (compiled F) E).SelAdmits sel ∧
      (∀ s, sel (L.role (pubOf E) s) = {q}) ∧
      ∀ t, ((protoOf (compiled F) E).participationRole t).elim Finset.univ sel = D := by
  classical
  let z : Fin (Fintype.card V) := ⟨0, hV⟩
  refine ⟨placedCommittee F E z, fun q =>
    ⟨placeSel F E (fun _ => false) z q, placeSel_admits F _ _ _ _ hF, fun s => ?_, fun t => ?_⟩⟩
  · rw [hR, placeSel_proposer]; rfl
  · exact Finset.map_injective (Fintype.equivFin V).symm.toEmbedding
      ((selected_elim (F := compiled F) E (_, placeSel F E (fun _ => false) z q) t).symm.trans
        (placeSel_selected F E (fun _ => false) z q (Fintype.equivFin V).symm t))

/-- `exists_awakeRun_of` for chain-shape protocols. -/
theorem exists_awakeRun {Info : Type} [DecidableEq Info] [Countable Info]
    (F : ChainShapeFamily O Info) {L : Leaders (compiled F)}
    (hR : ∀ pub s, L.role pub s = ShapeRole.proposer s) {K : Advert}
    (hK : K.params.OptimalFaultTolerance) (hf : ProgressFits K.contract F) {E : Env V}
    (haw : ∀ v t, E.awake v t = true) (hΔ : 1 < E.ΔAC) {m : Nat}
    (hm : 2 * m < Fintype.card V) : ∃ (key : Fin (Fintype.card V) ≃ V) (q : V) (X : Finset V),
      X.card = m ∧ q ∉ X ∧ ∀ (κ H : Time) (submit : V → Time → List Tx), 0 ≤ H →
        ∃ rho : Model.Run (compiled F) E, AwakeRun L K rho X κ ∧ rho.key = key ∧
          rho.horizon = H ∧ rho.submit = submit := by
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨D, hD⟩ := exists_lead_selection F hR E (hf .final i (pubOf E)) (by omega)
  exact exists_awakeRun_of hK haw hΔ D hD hm

end Consensus.Shape
end
