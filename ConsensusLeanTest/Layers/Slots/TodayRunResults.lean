module
public import ConsensusLeanTest.Layers.Slots.TodayRunHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.ProtocolBlocks.Lemmas.Frame

public section

/-! # From the same votes both nodes find the same result

When it counts slot `j`, a node here looks for the greatest block at or above its root with a
majority (`State.count`), and today's node for the deepest one (`getConfirmation`). Blocks with a
majority share a supporter, so they lie on one chain, and both find the same block (`count_result`).

The votes are those that the node has when it counts, and support is what it could resolve within
two delays (`countView`). `SameView` is assumed of these two. -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool} [Ordered S rho hn]
  {c Y η : Time} {n : NodeState (goldilocksNode (par E S hn))}
  {m : TodayCalls.State (protocol S rho hn c Y η on)} {j : Nat}

/-- What a node here counts for slot `j`: all votes that it has, and in time those of them that it
could resolve within two delays. -/
@[expose] def countLook (m : TodayCalls.State (protocol S rho hn c Y η on)) (j : Nat) :
    Look V (Name S rho hn) :=
  { all := Node.by' (m.votes j) (4 * j + 6)
    resolved := (m.had j 2 (4 * j + 6)).resolved
    time := 4 * j + 6 }

/-- What today's node counts. -/
@[expose] def countView (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (j : Nat) :
    AC.View (par E S hn).n :=
  ⟨{v | v ∈ A.pool j}, {v | v ∈ A.pool j ∧
    AC.resolutionTime A Φ v < AC.ETime.of ((par E S hn).ts j + 2 * (par E S hn).Δ)}⟩

omit [Ordered S rho hn] [DecidableEq V] in
theorem resolved_countView (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (j : Nat) :
    Resolved Φ (countView A Φ j) := by
  rintro y ⟨-, hy⟩
  unfold AC.resolutionTime at hy
  cases h : AC.lookup Φ y.head with
  | none => rw [h] at hy; exact absurd hy not_top_lt
  | some H =>
    unfold AC.lookup at h
    split_ifs at h with hd
    exact hd

/-- As many validators support a block. -/
theorem support_card (hs : Sees S rho hn n.fg.toFrame m.known)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j)) {B : TBlock E S hn}
    (hB : B ∈ n.fg.toFrame.tree) :
    (support (countLook m j).resolved (countLook m j).all (⟨B.root⟩ : Name S rho hn)).ncard =
      AC.confirmationScore (par E S hn) n.ac n.fg.toFrame j B := by
  rw [← ncard_keys (rho := rho)]
  refine congrArg Set.ncard (Set.ext fun i => ?_)
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hv.supports hs (resolved_countView n.ac n.fg.toFrame j) hB x).1 hx
  · intro hi
    have e : rho.ownKey (rho.key i) = i := rho.key.symm_apply_apply i
    exact ⟨rho.key i,
      (hv.supports hs (resolved_countView n.ac n.fg.toFrame j) hB _).2 (e.symm ▸ hi), e⟩

/-- **Blocks with a majority are the same.** -/
theorem majority_iff (hs : Sees S rho hn n.fg.toFrame m.known)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j)) (D : Name S rho hn) :
    (m.known.root ≤ D ∧ Majority (fun _ A => A.ncard) j (countLook m j).resolved
        (countLook m j).all D) ↔
      ∃ B ∈ n.fg.toFrame.tree, B.root = D.root ∧ (AC.voters {v | v ∈ n.ac.pool j}).ncard <
        2 * AC.confirmationScore (par E S hn) n.ac n.fg.toFrame j B := by
  have key {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      Majority (fun _ A => A.ncard) j (countLook m j).resolved (countLook m j).all
        (⟨B.root⟩ : Name S rho hn) ↔ (AC.voters {v | v ∈ n.ac.pool j}).ncard <
          2 * AC.confirmationScore (par E S hn) n.ac n.fg.toFrame j B := by
    change (heard _).ncard < 2 * (support _ _ _).ncard ↔ _
    rw [support_card hs hv hB, hv.heard_card]
    rfl
  constructor
  · rintro ⟨hK, hD⟩
    obtain ⟨x, ⟨X, hX, hDX⟩, -⟩ :
        (support (countLook m j).resolved (countLook m j).all D).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero fun h => ?_
      change (heard _).ncard < 2 * (support _ _ _).ncard at hD
      omega
    obtain ⟨H, hH, e⟩ := resolved_countView n.ac n.fg.toFrame j _ ((hv.resolved x X).1 hX)
    obtain rfl : (⟨H.root⟩ : Name S rho hn) = X := Name.ext e
    obtain ⟨B, hB, e⟩ := hs.below hH hK hDX
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = D := Name.ext e
    exact ⟨B, hB, rfl, (key hB).1 hD⟩
  · rintro ⟨B, hB, e, h⟩
    obtain rfl : (⟨B.root⟩ : Name S rho hn) = D := Name.ext e
    exact ⟨((hs.chains _).2 ⟨B, hB, rfl⟩).2, (key hB).2 h⟩

/-- Today's result, by name. -/
noncomputable abbrev resultOf (n : NodeState (goldilocksNode (par E S hn))) (j : Nat) :
    Option (Name S rho hn) :=
  (AC.getConfirmation (par E S hn) n.ac n.fg.toFrame j).map fun B => ⟨B.root⟩

/-- **The count finds today's result**, and writes its locks with it. -/
theorem count_eq (hs : Sees S rho hn n.fg.toFrame m.known)
    (hv : SameView j (countLook m j) (countView n.ac n.fg.toFrame j)) :
    m.count j = { m with
      result := resultOf n j
      locks := (protocol S rho hn c Y η on).keeper.write m.locks m.limits j
        ⟨(countLook m j).resolved, (countLook m j).all, resultOf n j⟩ } := by
  classical
  have hF : ∀ B ∈ n.fg.toFrame.tree, n.fg.toFrame.Anc n.fg.toFrame.F B := hs.ok.rooted.2
  have hR : ∀ R, IsGreatest {D | m.known.root ≤ D ∧ Majority (fun _ A => A.ncard) j
      (countLook m j).resolved (countLook m j).all D} R ↔ resultOf n j = some R := by
    intro R
    constructor
    · rintro ⟨hR, hmax⟩
      obtain ⟨B, hB, e, h⟩ := (majority_iff hs hv R).1 hR
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = R := Name.ext e
      obtain ⟨D, hD, hBD, h'⟩ :=
        Compose.getConfirmation_extends_of_majority hs.ok hB (hF B hB) h
      have hDt := AC.deepest_mem hD
      have := hmax ((majority_iff hs hv ⟨D.root⟩).2 ⟨D, hDt.1.1, rfl, h'⟩)
      rw [resultOf, hD]
      exact congrArg some (le_antisymm this ((hs.le B hB D hDt.1.1).2 hBD))
    · intro h
      obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 h
      have hDt := AC.deepest_mem hD
      refine ⟨(majority_iff hs hv _).2 ⟨D, hDt.1.1, rfl, hDt.1.2.2⟩, fun X hX => ?_⟩
      obtain ⟨B, hB, e, h⟩ := (majority_iff hs hv X).1 hX
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = X := Name.ext e
      obtain ⟨D', hD', hBD, -⟩ :=
        Compose.getConfirmation_extends_of_majority hs.ok hB (hF B hB) h
      obtain rfl := Option.some.inj (hD.symm.trans hD')
      exact (hs.le B hB D hDt.1.1).2 hBD
  have e : (if h : ∃ R, IsGreatest {D | m.known.root ≤ D ∧ Majority (fun _ A => A.ncard) j
      (countLook m j).resolved (countLook m j).all D} R then some h.choose else none) =
        resultOf n j := by
    split_ifs with h
    · exact ((hR _).1 h.choose_spec).symm
    · cases h' : resultOf (rho := rho) n j with
      | none => rfl
      | some R => exact absurd ⟨R, (hR R).2 h'⟩ h
  rw [← e]
  rfl

end Consensus.Layers.Slots.TodayRun
end
