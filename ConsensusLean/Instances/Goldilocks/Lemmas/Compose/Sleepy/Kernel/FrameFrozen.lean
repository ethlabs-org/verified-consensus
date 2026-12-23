module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen voter geometry from the native AC execution -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote)

variable {sp : ACParams} {FGP : Type} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP} {ini}

theorem honest_vote_restarts
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini) {s : Nat}
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  obtain ⟨-, hslot, hjoin, -⟩ := AC.castAt_spec hr hy hc
  have hti : sp.slot (tr.time i) = s + 1 := hslot ▸ hs
  have hjp : AC.joined sp (tr.post i) (tr.time i) := by
    unfold AC.joined; rw [AC.restartTime_of_castAt hr hy hc]; exact hjoin
  refine ⟨fun c hc' hrc => ?_, ?_⟩
  · have h := (AC.joined_awake sp _ H _ tr hr y hy i ℓ hc.1 hjp).2 c hc' hrc
    rw [hti, show (((s + 1 : Nat) : Int) - 1) = (s : Int) by push_cast; ring] at h
    exact h
  · have h := (AC.ts_le_iff_le_slot sp (hr.time_nonneg i) ((s : Int) + 1)).2
      (by rw [hti]; push_cast; rfl)
    have e4 : sp.ts ((s : Int) + 1) = sp.ts s + 4 * sp.Δ := by simp only [ACParams.ts]; ring
    rw [e4] at h
    exact h

theorem honest_vote_call
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) :
    (ℓ.call = .tick → tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ) ∧ ℓ.call ≠ .proposal ∧
      ℓ.call ≠ .toFG ∧ ℓ.call ≠ .restart := by
  have hΦ := (AC.frameIn_of_callAt hr hy hc.1).1
  have hx := hr.exec i ℓ hc.1.2 (hc.1.1 ▸ hy)
  rw [hc.1.1] at hx
  have he' : e ∈ ((AC.goldilocksAC sp _).step y (tr.state y i) ℓ.frame
      (tr.time i) ℓ.call).2 := by rw [hx]; exact hc.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at he'
  · exact (AC.acOnTick_vote_phase (List.ne_nil_of_mem he')).2
  · simp [ACInterface.step] at he'
  · simp [ACInterface.step] at he'
  · change e ∈ (AC.acRestart sp y _ ℓ.frame _).2 at he'
    rw [((AC.restart_state sp) _ y _ ℓ.frame _ hΦ (hr.time_nonneg i)).1] at he'
    simp at he'

theorem accepted_voter_tree
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (vstart : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    {X : AC.Blk sp.n FGP} (hXU : X ∈ U)
    (hacc : AC.AcceptedBefore tr y X (sp.ts s + 3 * sp.Δ)) (hFX : Anc U ℓ.frame.F X) :
    X ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hU := hr.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hΦ := (AC.frameIn_of_callAt hr hy hc.1).1
  obtain ⟨hrs, hti⟩ := honest_vote_restarts hr hy hc hs
  have hT : sp.ts s + 3 * sp.Δ < tr.time i := by linarith only [hti, hΔ]
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hr hy _ _ hc.1
  have hXt : X ∈ ℓ.frame.tree := by
    rcases hacc with hg | ⟨k, hk, hkt⟩
    · obtain rfl : X = G := hU.1 hXU hGU (hg.trans hGr.symm)
      obtain h | ⟨c, -, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hFX
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
    · have hki : k ≤ i := by
        by_contra h
        have := hr.time_mono (le_of_not_ge h)
        exact lt_irrefl _ (hT.trans (this.trans_lt hkt))
      exact AC.mem_tree_of_acceptAt sp hr hy hk hki hc.1 hFX
  refine ⟨hXt, Or.inl ?_⟩
  -- the stamp of `X` is that of its acceptance or of a restart, both before the freeze
  rw [AC.readPoint_blockStamp_eq hr hy hc,
    show AC.freeze sp (s + 1) = sp.ts s + 3 * sp.Δ by simp [AC.freeze]]
  rcases AC.stamp_cases sp hr vstart hy i ℓ hc.1 X hXt with
    h | ⟨k', -, hk', h⟩ | ⟨r, hri, hrr, h⟩ <;> rw [h]
  · exact WithBot.bot_lt_coe _
  · refine AC.etime_of_lt_of.2 ?_
    rcases hacc with hg | ⟨k, hk, hkt⟩
    · exact absurd hg (AC.accept_ne_genesis sp hr hy hk')
    · exact AC.accept_unique sp hr hy hk hk' ▸ hkt
  · exact AC.etime_of_lt_of.2 (by linarith only [hrs r hri hrr, hΔ])

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
