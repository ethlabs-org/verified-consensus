module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Count
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Simpler bounds on the faults, while the validator set changes

`Correct.with_horizon_charge`: the guarantees under simpler and stronger fault bounds. Every block
that an honest node holds is charged, not only its first acceptance, and with the faults at the end
of the run (healthy) or a look-ahead later (sleepy and outage). -/

namespace Consensus.Goldilocks.TableRule
open Model FG

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)} {rho : Run F E}

/-- The faults at the end of the run weigh less than `β` in every table that tested a block held by
an honest node. -/
def ChargedAtHorizon (K : Advert) (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) : Prop :=
  ∀ v i c b, HonestCut rho v i → Accepted (nodeAt N rho v i) (c ++ [b]) → ∀ H ∈ tablesOf M N c,
    0 < weightIn rho H Finset.univ ∧
      (weightIn rho H (rho.faultyAt rho.horizon) : ℚ) < K.params.β * weightIn rho H Finset.univ

/-- The faults a time `ahead` later are short of two thirds in one of the tables that tested a block
held by an honest node. -/
def ChargedAhead (M : Mechanism) (N : Host F (pubOf E)) (rho : Run F E) (ahead : Time) : Prop :=
  ∀ v i c b, HonestCut rho v i → Accepted (nodeAt N rho v i) (c ++ [b]) →
    ∃ H ∈ tablesOf M N c, 3 * weightIn rho H (rho.faultyAt (rho.point.lookAhead ahead
      (rho.cutTime i))) < 2 * weightIn rho H Finset.univ

omit [DecidableEq V] in
private theorem weightIn_mono (H : List Tx) {X Y : Finset V} (h : X ⊆ Y) :
    weightIn rho H X ≤ weightIn rho H Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem ChargedAtHorizon.faultsBelow (hv : rho.ExecutionValid)
    (h : ChargedAtHorizon K M N rho) : FaultsBelow K M N rho := by
  intro v i c b hf H hH
  obtain ⟨h1, h2⟩ := h v (i + 1) c b hf.1 hf.2.1 H hH
  have ht : rho.cutTime (i + 1) ≤ rho.horizon :=
    ((sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_le_horizon _ hf.1.1
  exact ⟨h1, lt_of_le_of_lt
    (by exact_mod_cast weightIn_mono H (rho.faultyAt_mono ht)) h2⟩

theorem ChargedAhead.noFaultyQuorum (hv : rho.ExecutionValid) {ahead : Time} (h0 : 0 ≤ ahead)
    (h : ChargedAhead M N rho ahead) : NoFaultyQuorum M N rho := by
  intro v i c b hf
  obtain ⟨H, hH, h1⟩ := h v (i + 1) c b hf.1 hf.2.1
  have ht : rho.cutTime (i + 1) ≤ rho.horizon :=
    ((sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_le_horizon _ hf.1.1
  have hle : rho.cutTime (i + 1) ≤ rho.point.lookAhead ahead (rho.cutTime (i + 1)) :=
    le_min (by linarith) ht
  exact Or.inr ⟨H, hH, Or.inr (lt_of_le_of_lt
    (Nat.mul_le_mul_left 3 (weightIn_mono H (rho.faultyAt_mono hle))) h1)⟩

end Run

section Correct
variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert} {M : Mechanism}
  {D : K.Idx → Nat → Nat} {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}

/-- **The guarantees under the simpler bounds**, on a clean run: fewer than `β` of all validators
faulty and `ChargedAtHorizon` in the healthy case, and `ChargedAhead` in the sleepy and outage
cases. -/
theorem Correct.with_horizon_charge (H : Correct L K M D N) {V : Type} [Fintype V]
    [DecidableEq V] (hn : 1 ≤ Fintype.card V) {E : Env V} {rho : Run F E} (hr : Clean rho) :
    SleepyRun L K rho
        (Sleepy L K rho ∧ ChargedAhead M (N (pubOf E) hn) rho (delays rho K.params.ahead))
        (fun T b₀ b₁ => Outage L K rho T b₀ b₁ ∧
          ChargedAhead M (N (pubOf E) hn) rho (delays rho K.params.ahead)) ∧
      HealthyRun L K rho
        (fun g => Healthy L K rho g ∧ ChargedAtHorizon K M (N (pubOf E) hn) rho) := by
  have hv : rho.ExecutionValid := ⟨hr.1, hr.2.1⟩
  obtain ⟨T, T', -⟩ := H.regimes hn hr
  have h0 : 0 ≤ delays rho K.params.ahead := mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  exact ⟨{
    sleepySafe := fun cap g hc hg h =>
      T.sleepySafe cap g hc hg ⟨h.1, fun _ => h.2.noFaultyQuorum hv h0⟩
    sleepyLive := fun cap g hc hg i h =>
      T.sleepyLive cap g hc hg i ⟨h.1, fun _ => h.2.noFaultyQuorum hv h0⟩
    persists := fun g hg T' b₀ b₁ h =>
      T.persists g hg T' b₀ b₁ ⟨h.1, fun _ => h.2.noFaultyQuorum hv h0⟩ },
    healthy_mono T' fun _ ⟨⟨a, b, c, d⟩, e⟩ => ⟨⟨a, b.2, c, d⟩, fun _ => e.faultsBelow hv⟩⟩

end Correct
end Consensus.Goldilocks.TableRule
end
