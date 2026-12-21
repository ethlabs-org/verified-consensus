module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.BatchMajority

/-! # Signers in a healthy HEAD batch -/

public section

namespace Consensus.EpbsGoldilocks

open Model

private theorem signer_of_participants {n : Nat} {D : Declaration n Node} {k : Fin n}
    (hk : k ∈ D.participants) : ∃ a ∈ D.held, a.signer = k := by
  classical
  exact Finset.mem_image.mp hk

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Authentic HEAD objects in the observed log have an assigned signer. This is the
wire-to-tally boundary: the adapter supplies a signed witness for each held ballot. -/
theorem participants_subset_seats {r : (epbsSystem ep V).Run} (hv : r.2.ExecutionValid)
    {s : Nat} {D : Declaration (Fintype.card V) Node}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ ∃ o ∈ r.2.Observed,
      o.msg = .data (.ac (.head a)) ∧ Wire.authentic o (.head a)) :
    D.participants ⊆ r.2.sel (.c1 s) := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := signer_of_participants hk
  obtain ⟨hs, o, ho, hm, hab⟩ := backed a ha
  have hauth : o.auth = .signed a.signer (.c1 a.slot) := hab
  rw [← hs]
  apply r.2.selected_of_observed hv ho (Obj.Contains.refl _) hauth
  intro b hb
  rw [hm] at hb
  cases hb
  rfl

private theorem stamp_le_of_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {a : α} {u : Time} (hm : (a, u) ∈ entries) (ha : ok a) :
    State.stamp entries ok ≤ Goldilocks.AC.ETime.of u := by
  classical
  unfold State.stamp
  suffices ∀ init : Goldilocks.AC.ETime,
      entries.foldl (fun v e => if ok e.1 then min v (Goldilocks.AC.ETime.of e.2) else v)
        init ≤ Goldilocks.AC.ETime.of u from this ⊤
  intro init
  induction entries generalizing init with
  | nil => simp at hm
  | cons e es ih =>
    simp only [List.mem_cons] at hm
    rw [List.foldl_cons]
    rcases hm with rfl | hm
    · rw [ite_eq_left ha]
      exact (List.foldlRecOn (motive := fun v => v ≤ Goldilocks.AC.ETime.of u) es
        _ (min_le_right _ _) fun v hv _ _ => by
          split
          · exact (min_le_left _ _).trans hv
          · exact hv)
    · exact ih hm _

/-- A retained ballot is in early support when its target also resolves
before the cut. For a FULL target the envelope needs its own strict stamp bound. -/
theorem honest_votes_in_early_view {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} {c : Time} (hs : a.slot = s)
    (hVote : ∃ u < c, (a, u) ∈ A.heads)
    (hRoot : ∃ B ∈ Φ.tree, B.root = a.target.root ∧ B.slot ≤ a.slot ∧
      (B.slot = a.slot → a.target.status = .pending))
    (hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ u < c)
    (hFull : a.target.status = .full → ∃ P p B u, (P, p) ∈ A.envelopes ∧
      p < c ∧ (B, u) ∈ A.blocks ∧ B.root = a.target.root ∧ P.Binds B id) :
    a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of c)).support := by
  classical
  obtain ⟨u, huc, hu⟩ := hVote
  obtain ⟨B, b, hb, hr, hbc⟩ := hBlock
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
  have hlt : ∀ {u : Time}, u < c → Goldilocks.AC.ETime.of u < Goldilocks.AC.ETime.of c :=
    fun h => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
  refine ⟨⟨(a, u), ⟨hu, decide_eq_true ⟨hs, ?_⟩⟩, rfl⟩, ?_⟩
  · exact hlt huc
  unfold State.headStamp State.targetStamp
  rw [ite_eq_left hRoot]
  have hB := (stamp_le_of_entry (ok := fun C => C.root = a.target.root) hb hr).trans_lt (hlt hbc)
  split
  · rename_i hf
    obtain ⟨P, p, C, v, hP, hpc, hC, hCr, hBind⟩ := hFull hf
    refine max_lt hB (lt_of_le_of_lt ?_ (hlt hpc))
    exact stamp_le_of_entry hP ⟨C, v, hC, hCr, hBind⟩
  · exact hB

end Consensus.EpbsGoldilocks

end
