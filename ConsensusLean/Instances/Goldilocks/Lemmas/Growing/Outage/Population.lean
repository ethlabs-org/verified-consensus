module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Layer1Proofs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Population
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.PopulationCounts
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # The outage population at an explicit retained window end -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams)
open Consensus.Goldilocks.Generic

variable {sp : ACParams}

section

variable {A : NodeAC sp.toParams} {tr : RunTrace A}
  {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}

/-- The ready validators retained through the outage window end. -/
def outageHolders (p : EnvPoint (Fin sp.n)) (c z : Time) : Set (Fin sp.n) :=
  ProtocolBlocks.outageHolders p c z

/-- The other validators seen awake in the retained look-back window. -/
def outageOpponents (p : EnvPoint (Fin sp.n)) (η c z : Time) : Set (Fin sp.n) :=
  ProtocolBlocks.outageOpponents p η c z

section Keyed

variable {V : Type} [Fintype V] [DecidableEq V] (q : EnvPoint V) (key : Fin sp.n ≃ V)
  {H : Time → Set (Fin sp.n)}

end Keyed

theorem outageHolders_subset (hb : RunPointBinding tr H p) {c z : Time} :
    outageHolders p c z ⊆ H z :=
  ProtocolBlocks.outageHolders_subset hb

theorem outageOpponents_subset (hb : RunPointBinding tr H p) {η c z : Time} :
    outageOpponents p η c z ⊆ H z :=
  ProtocolBlocks.outageOpponents_subset hb

theorem outageHolders_disjoint {η c z : Time} :
    Disjoint (outageHolders p c z) (outageOpponents p η c z) :=
  ProtocolBlocks.outageHolders_disjoint

theorem outage_classify (hb : RunPointBinding tr H p) {η c z a : Time}
    (ha : max 0 (z - η) ≤ a) {x : Fin sp.n} {t : Time}
    (hat : a ≤ t) (htz : t ≤ z) (hx : x ∈ H z) (haw : tr.awake x t) :
    x ∈ outageHolders p c z ∪ outageOpponents p η c z :=
  ProtocolBlocks.outage_classify hb ha hat htz hx haw

theorem outage_holder_awake (hb : RunPointBinding tr H p) {c z a : Time}
    (ha : max 0 (z - c - 1) ≤ a) {x : Fin sp.n} (hx : x ∈ outageHolders p c z)
    {t : Time} (hat : a ≤ t) (htz : t ≤ z) : tr.awake x t :=
  ProtocolBlocks.outage_holder_awake hb ha hx hat htz

/-- At a slot start the shifted selection is exactly the run dictionary's committee. -/
theorem outage_opponents_lt_committee (hb : RunPointBinding tr H p)
    {cm : Time → Finset (Fin sp.n)} {η c L z : Time} (hη : 0 < η) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hzh : z ≤ p.horizon)
    (hc : ∀ δ, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) η c L 0 p.horizon)
    {s : Nat} (hne : (cm (sp.ts s)).Nonempty)
    (ha : max 0 (z - η) ≤ sp.ts s) (hsz : sp.ts s ≤ z) :
    ((dictOfTime sp cm).committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)).ncard <
      ((dictOfTime sp cm).committee s ∩ outageHolders p c z).ncard :=
  ProtocolBlocks.outage_opponents_lt_committee hb hη hL hz hzh hc hne ha hsz

/-- Holders honest at `z` and disjoint from the opponents turn the opponent comparison into a
strict half-committee bound, for any holder and opponent sets. -/
theorem two_mul_opponents_lt_of_disjoint
    {K : AC.CommitteeDict sp.n} {z : Time} {s : Nat} {A₀ W : Set (Fin sp.n)}
    (hA₀ : A₀ ⊆ H z) (hdisj : Disjoint A₀ W)
    (h : (K.committee s ∩ ((H z)ᶜ ∪ W)).ncard < (K.committee s ∩ A₀).ncard) :
    2 * (K.committee s ∩ ((H z)ᶜ ∪ W)).ncard < (K.committee s).ncard := by
  have hd : Disjoint (K.committee s ∩ A₀) (K.committee s ∩ ((H z)ᶜ ∪ W)) := by
    apply Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.2 fun _ hx hf => hf (hA₀ hx), hdisj⟩
  have hsum := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have hle : (K.committee s ∩ A₀ ∪ K.committee s ∩ ((H z)ᶜ ∪ W)).ncard ≤
      (K.committee s).ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  omega

end

variable {tr : GoldilocksTrace sp}
  {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}

/-- The shifted outage family supplies the ordinary population and slot-committee bounds.
No constancy of the time-indexed committee inside a slot is assumed. -/
theorem outage_bounds {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hb : RunPointBinding tr H p)
    {cm : Time → Finset (Fin sp.n)} (hpos : 0 < sp.committeeSize)
    (hsize : ∀ s, ((dictOfTime sp cm).committee s).ncard = sp.committeeSize)
    {η c : Time} (hη : sp.Δ ≤ η) (hc : Regimes.catchUp sp ≤ c)
    (hp : p.EtaSleepyOn (1 / 2) η c (5 * sp.Δ) 0 p.horizon)
    (hK : ∀ δ, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) η c
        (5 * sp.Δ) 0 p.horizon)
    {b : Time} (hbh : b ≤ p.horizon) :
    SleepyBoundsFrom tr H 0 b ∧ CommitteeBoundsFrom tr H (dictOfTime sp cm) 0 b := by
  classical
  have hΔ := sp.toParams.hΔ
  have hpop : ∀ t d, 0 ≤ t → t ≤ d → d ≤ b → d ≤ t + 5 * sp.Δ →
      tr.FaultBoundAt H t d := by
    intro t d ht htd hdb hdl
    have h := ((hp t ht (htd.trans (hdb.trans hbh))).readyAbove (by norm_num)).retain_mono
      (le_min hdl (hdb.trans hbh)) (by norm_num) (by norm_num)
    have h' := SleepyLayer1.retained_count hrun hb hc ht htd Finset.univ
      (by simpa only [Finset.inter_univ, EnvPoint.ReadyAbove, EnvPoint.faultCount,
        EnvPoint.retain, Nat.cast_add] using h)
    simpa only [RunTrace.FaultBoundAt, Finset.coe_univ, Set.univ_inter] using h'
  have hB : SleepyBoundsFrom tr H 0 b := by
    apply Obligations.Growing.sleepyBoundsFrom_of_faultBoundAt hrun.antitone
      (a := 0) (add_nonneg (ts_natCast_nonneg (sp := sp) 0) hΔ.le) (le_max_right b 0)
    intro t ht _ htb
    exact hpop t (min (t + 5 * sp.Δ) b) ht
      (le_min (by linarith) htb) (min_le_right _ _) (min_le_left _ _)
  have hne : ∀ s : Nat, (cm (sp.ts s)).Nonempty := by
    intro s
    have hs : (cm (sp.ts s) : Set (Fin sp.n)).ncard = sp.committeeSize := by
      simpa only [dictOfTime, sp.slotTime_eq, AC.ACParams.ts] using hsize s
    exact Finset.card_pos.mp (by simpa using (hpos.trans_eq hs.symm))
  have hjoin : ∀ y t, y ∈ H t → 0 ≤ t →
      (∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) →
      tr.awake y t ∧ tr.JoinedAt y t := fun _ _ hy ht hw =>
    Obligations.Growing.ready_implies_joined_at hrun.toLocalRun hy ht
      (SleepyLayer1.join_le_of_catchUp hc) hw
  have hη0 : 0 < η := by linarith
  refine ⟨hB, ?_, ?_⟩
  · intro s d _ htd hdb h6
    have h := ProtocolBlocks.outage_committee_count hrun.antitone hb hη0 hjoin hK hbh (hne s)
      hΔ.le hη htd hdb
      (by linarith)
    simp only [AC.FaultBoundK, dictOfTime, sp.slotTime_eq]
    simp only [AC.ACParams.ts] at h
    apply h.trans_le
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    intro y hy
    exact ⟨hy.1, hy.2.1, (mem_awakeJoined_projAC hrun).mpr hy.2.2⟩
  · intro s d _ htd hdb h2
    have h := ProtocolBlocks.outage_committee_count hrun.antitone hb hη0 hjoin hK hbh (hne s)
      le_rfl hη0.le
      (by simpa using htd) hdb (by linarith)
    simp only [add_zero] at h
    simp only [dictOfTime, sp.slotTime_eq]
    exact ProtocolBlocks.AC.cs2_of_cs _ (fun _ hy => hy.1) h

/-- Population bounds from precisely the local supplier's L9 participation premises. -/
theorem outage_bounds_of_local
    {fgHold : Time} {C : ACCorrectLocal (goldilocksNode sp) (fun v => v.val) fgHold}
    {sign : Fin sp.n → Time → Bool} {G : Nat}
    {Rg : Nat} (hC : GoldilocksLocalData sp C sign G Rg) {cm : Time → Finset (Fin sp.n)}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    (hrun : C.run.Run cm proposer dg H tr) (hb : RunPointBinding tr H p)
    (hp : p.EtaSleepyOn C.θ C.outageEta (max C.catchUp (C.outageEta - 1))
      C.look 0 p.horizon)
    (hK : ∀ δ, 0 ≤ δ → δ ≤ C.outageEta →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) C.θ C.outageEta
        (max C.catchUp (C.outageEta - 1)) C.committeeLook 0 p.horizon)
    {b : Time} (hbh : b ≤ p.horizon) :
    SleepyBoundsFrom tr H 0 b ∧ CommitteeBoundsFrom tr H (dictOfTime sp cm) 0 b := by
  have hdata := hC.healing.1.1
  rw [hdata] at hrun
  obtain ⟨hrun, hpos, hsize, -⟩ := hrun
  have hη : sp.Δ ≤ C.outageEta := by
    rw [hC.outageEta]
    have hcoeff : (1 : Time) ≤ ((12 * sp.k + 7 : Nat) : Time) := by
      have : 1 ≤ 12 * sp.k + 7 := by omega
      exact_mod_cast this
    linarith [mul_le_mul_of_nonneg_right hcoeff sp.toParams.hΔ.le]
  have hcatch : Regimes.catchUp sp ≤ C.catchUp := by
    rw [hC.catchUp]
    exact le_refl _
  apply outage_bounds hrun hb hpos hsize hη
    (hcatch.trans (le_max_left _ _))
    (by simpa only [hC.θ, hC.look] using hp)
    (by simpa only [hC.θ, hC.committeeLook] using hK) hbh

end Consensus.Goldilocks.Compose.Growing

end
