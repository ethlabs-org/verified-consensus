module
public import ConsensusLean.Milestones.Continuation
public import ConsensusLeanTest.Model.Basic
import ConsensusLean.Lemmas.Model.HandoverOccurs
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
@[expose] public section

/-! # Tests of the continuation side property

* `HandoverOccurs` rejects protocols without a run to speak about: `no_valid_run_not_occurs` (no
  structurally valid run), `failure_not_occurs` (a forged signature or a hash collision on every
  run) and `no_leader_not_occurs` (nobody is selected to lead a slot, so the leader pattern never
  recurs on a window that holds a whole pattern).
* `handover_of_full_selection`: if the regimes watch no committee, the clauses about all validators
  supply the three committee clauses of `Handover`, given `β ≤ βK`, `β ≤ ½`, `θ ≥ ½`, equal
  look-aheads and a look-ahead of at least five delays. The bound on crossing committees at a time
  up to `T` comes from the fault bound at `T`; past `T`, from the sleepy bound at `min (T + Δ)
  horizon`, which is the horizon if `T + Δ` passes it. With `T` past the horizon every charge time
  is at most `T`.
* `handover_witness`: the hand-over regime and both ways to leave the healthy regime are jointly
  satisfiable among five validators, for a protocol whose nodes only sign one constant message. -/

namespace Consensus.Shape.Tests.Continuation

open Blocks

section Rejected

variable {O : OutputSchema} {F : Model.ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {L : Model.Leaders F} {K : Advert}

/-- No structurally valid run: the regime does not occur. -/
theorem no_valid_run_not_occurs
    (h : ∀ (E : Env V) (rho : Model.Run F E), ¬ rho.StructuralValid) : ¬ HandoverOccurs L K V := by
  intro ho
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨E, rho, -, -, ⟨-, hs, -⟩, -⟩ := ho.asleep .available i 2 0 (by decide) (by decide) le_rfl
  exact h E rho hs

/-- A forgery or a hash collision on every run: the regime does not occur. -/
theorem failure_not_occurs
    (h : ∀ (E : Env V) (rho : Model.Run F E), rho.Forgery ∨ rho.HashCollision) :
    ¬ HandoverOccurs L K V := by
  intro ho
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨E, rho, -, -, ⟨-, -, hf, hc⟩, -⟩ :=
    ho.asleep .available i 2 0 (by decide) (by decide) le_rfl
  exact (h E rho).elim hf hc

/-- Nobody leads a slot: the regime does not occur, if a whole pattern fits into the latency and
readers are ready by the heal point. -/
theorem no_leader_not_occurs (h : ∀ pub s, (F pub).selSpec (L.role pub s) = .fixed ∅) {i : K.Idx}
    (hcatch : K.params.catchUp < K.params.heal .available i)
    (hfit : ∀ pub, ((K.progress .available i).len : Time) * (L.grid pub).slotLen ≤
      (K.params.latency .available i : Time) * pub.ΔAC) : ¬ HandoverOccurs L K V := by
  intro ho
  obtain ⟨E, rho, T, -, ⟨-, hs, -⟩, -, hT, hled, -, hact, -⟩ :=
    ho.asleep .available i 2 0 (by decide) (by decide) le_rfl
  have hΔ := E.ΔAC_pos
  obtain ⟨-, t, t', -, -, -, -, -, -, -, -, hd, hH, -⟩ := hact
  change max t T + E.ΔAC + (K.params.latency .available i : Time) * E.ΔAC ≤ t' at hd
  have h1 := le_max_right t T
  have hready : max (readyFrom K rho 0) 0 ≤ T := by
    refine le_trans ?_ hT
    have h2 := mul_le_mul_of_nonneg_right
      (show ((K.params.catchUp : Time) + 1) ≤ K.params.heal .available i by exact_mod_cast hcatch)
      hΔ.le
    have h3 : (0 : Time) ≤ (K.params.catchUp : Time) * E.ΔAC := by positivity
    have h4 : (1 : Time) ≤ E.ΔAC := hΔ
    refine max_le ?_ ?_
    · change max 0 0 + (K.params.catchUp : Time) * E.ΔAC + 1 ≤
        max 0 0 + (K.params.heal .available i : Time) * E.ΔAC
      linarith
    · change 0 ≤ max 0 0 + (K.params.heal .available i : Time) * E.ΔAC
      rw [max_self]
      linarith
  have hw : T + ((K.progress .available i).len : Time) * (L.grid (Model.pubOf E)).slotLen ≤
      rho.horizon := by
    have := hfit (Model.pubOf E)
    change _ ≤ (K.params.latency .available i : Time) * E.ΔAC at this
    change t' ≤ rho.horizon at hH
    linarith
  obtain ⟨s, -, -, hlead⟩ := hled T hready hw hw
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ (K.progress .available i).pattern.nonempty
  obtain ⟨k, hk⟩ := (hlead j hj).1
  have hsel := hs.selValid (L.role (Model.pubOf E) (s + j))
  change ((F (Model.pubOf E)).selSpec _).Admits _ at hsel
  rw [h] at hsel
  change k ∈ rho.sel (L.role (Model.pubOf E) (s + j)) at hk
  rw [show rho.sel (L.role (Model.pubOf E) (s + j)) = ∅ from hsel] at hk
  exact Finset.notMem_empty _ hk

end Rejected

section FullSelection

variable {O : OutputSchema} {F : Model.ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run F E}

/-- **Without a committee to watch, the clauses about all validators supply the committee clauses**
of `Handover`. -/
theorem handover_of_full_selection {L : Model.Leaders F} {K : Advert} {g T : Time}
    (hX : ∀ pub t, (F pub).participationRole t = none)
    (hβ : K.params.β ≤ K.params.βK) (hβ2 : K.params.β ≤ 1 / 2) (hθ : 1 / 2 ≤ K.params.θ)
    (hW : K.params.committeeAhead = K.params.ahead) (h5 : 5 ≤ K.params.ahead)
    (hps : rho.log.PSync rho.point g)
    (hslow : rho.log.Arrives rho.point rho.log.slow
      (fun a => max a g + delays rho K.params.slowDelay - 1) T)
    (hhe : rho.point.HealthyOn K.params.β g T)
    (hsl : rho.point.SleepyOn K.params.θ (delays rho K.params.catchUp) (delays rho K.params.ahead)
      T rho.horizon)
    (hcb : ConvictedBelow K.params.α rho) : Handover K rho g T := by
  have hC (t : Time) : committee rho t = Finset.univ := by
    unfold committee
    rw [hX]
  classical
  set p := rho.point
  have hn : (0 : ℚ) ≤ Fintype.card V := Nat.cast_nonneg _
  -- fewer than half compromised by `T`
  have hT2 : ∀ d, d ≤ T → 2 * (p.faultyAt d).card < Fintype.card V := by
    intro d hd
    have h1 : ((p.faultyAt d).card : ℚ) < 1 / 2 * Fintype.card V :=
      lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (p.faultyAt_mono hd))
        (hhe.1.trans_le (mul_le_mul_of_nonneg_right hβ2 hn))
    have h2 : (2 * (p.faultyAt d).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  -- fewer than half compromised by the look-ahead of a time of the sleepy window
  have hS2 : ∀ t, T ≤ t → t ≤ p.horizon →
      2 * (p.faultyAt (p.lookAhead (delays rho K.params.ahead) t)).card < Fintype.card V := by
    intro t ht htb
    set d := p.lookAhead (delays rho K.params.ahead) t
    have hA := hsl t ht htb
    unfold EnvPoint.ReadyAbove EnvPoint.faultCount at hA
    have hsub : (p.retain d).readyAt (delays rho K.params.catchUp) t ⊆ Finset.univ \
      p.faultyAt d := by
      intro v hv
      simp only [EnvPoint.readyAt, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv.1⟩
    have hR := Finset.card_le_card hsub
    rw [Finset.card_univ_sdiff] at hR
    change K.params.θ * (((p.retain d).readyAt (delays rho K.params.catchUp) t).card +
      (p.faultyAt d).card : ℚ) <
      _ at hA
    have hR' : (((p.retain d).readyAt (delays rho K.params.catchUp) t).card : ℚ) ≤
        Fintype.card V - (p.faultyAt d).card := by
      have := Finset.card_le_univ (p.faultyAt d)
      rw [le_sub_iff_add_le]
      exact_mod_cast (by omega : ((p.retain d).readyAt (delays rho K.params.catchUp) t).card +
        (p.faultyAt d).card ≤ Fintype.card V)
    have hpos : (0 : ℚ) ≤ ((p.retain d).readyAt (delays rho K.params.catchUp) t).card +
      (p.faultyAt d).card := by
      positivity
    have hlt : ((p.faultyAt d).card : ℚ) < ((p.retain d).readyAt (delays rho K.params.catchUp)
      t).card := by
      nlinarith [mul_le_mul_of_nonneg_right hθ hpos]
    have h2 : (2 * (p.faultyAt d).card : ℚ) < Fintype.card V := by linarith
    exact_mod_cast h2
  refine ⟨hps, hslow, hhe, ?_, hsl, ?_, ?_, hcb⟩
  · intro t _ _ _
    rw [hC, Finset.inter_univ, Finset.card_univ]
    exact lt_of_lt_of_le hhe.1 (mul_le_mul_of_nonneg_right hβ hn)
  · intro t ht htb _
    rw [hC, hW]
    have hA := hsl t ht htb
    simpa only [le_refl, ↓reduceIte, Finset.inter_univ, EnvPoint.ReadyAbove, EnvPoint.faultCount,
      Nat.cast_add] using hA
  · intro u hu huT _
    rw [hC, Finset.inter_univ, Finset.card_univ]
    set m := min (u + delays rho 6) rho.horizon
    have huT' : u ≤ T := huT.trans (min_le_left _ _)
    rcases le_or_gt m T with hmT | hmT
    · exact hT2 m hmT
    · have hTh : T < p.horizon := hmT.trans_le (min_le_right _ _)
      have hΔ := E.ΔAC_pos
      have h5' : (5 : Time) * E.ΔAC ≤ delays rho K.params.ahead :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hΔ.le
      have h6 : delays rho 6 = 6 * E.ΔAC := rfl
      set t := min (T + E.ΔAC) p.horizon
      have htT : T ≤ t := le_min (by linarith) hTh.le
      have htb : t ≤ p.horizon := min_le_right _ _
      have hmd : m ≤ p.lookAhead (delays rho K.params.ahead) t := by
        unfold EnvPoint.lookAhead
        rcases le_total (T + E.ΔAC) p.horizon with h1 | h1
        · rw [show t = T + E.ΔAC from min_eq_left h1]
          exact min_le_min_right _ (by linarith)
        · rw [show t = p.horizon from min_eq_right h1]
          exact le_min ((min_le_right _ _).trans (le_add_of_nonneg_right (by linarith)))
            (min_le_right _ _)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card (p.faultyAt_mono hmd)))
        (hS2 t htT htb)

end FullSelection

section Witness

/-- One leader in every slot of four delays, and no committee, for the test family. -/
def testLeaders : Model.Leaders Model.family where
  grid pub := ⟨4 * pub.ΔAC, mul_pos (by decide) pub.ΔAC_pos⟩
  role _ _ := true
  committee _ _ := none

/-- The standard thresholds with lag `2` and budget `3`, one index, and one leader per pattern. -/
def testAdvert : Advert where
  Idx := Unit
  idx_nonempty := ⟨()⟩
  params := Params.standard 1 2 3 (fun _ _ => 2) (fun _ _ => 4)
  progress _ _ := ⟨Pattern.single, 1, 1⟩

/-- The hand-over regime is satisfiable, with a sleeping validator and with a third of the
validators compromised, while both claims are at stake (`HandoverOccurs`). -/
theorem handover_witness : HandoverOccurs testLeaders testAdvert (Fin 5) :=
  .of_causal ⟨rfl, rfl, rfl⟩ (by change (0 : ℚ) < 1 / 3; norm_num) (fun _ _ => rfl)
    (fun _ => .fixed .univ) (fun _ _ => rfl)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, h⟩ => Bool.false_ne_true h) (by decide)

end Witness

end Consensus.Shape.Tests.Continuation

end
