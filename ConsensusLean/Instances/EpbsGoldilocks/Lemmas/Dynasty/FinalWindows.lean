module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Dynasty.AnchorWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Fresh
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.SeedCandidacy
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import Mathlib.Tactic.Ring
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

public section

/-! # Final windows and chained proposals of ePBS

`FinalWindows` and `Chained` at the ePBS node, from `AnchorWindow` and `HealedFrom` on one run. With
dynasties, `FreshFinal` and `effective` follow (`TraceLink.freshFinal_of_windows`). -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A proposal of the honest proposer of its slot, honest until its votes are cast. -/
def HonestBlock (rho : Model.Run (epbsFamily ep) E) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ i, HonestProposal (ep := ep) ⟨E, rho⟩ i B

section Run
variable (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
  (hc : ¬ rho.HashCollision)
include hv hc

/-- Honest cuts hold one tree of blocks: equal roots are equal blocks. -/
private theorem coherent : Coherent (HonestBlocks (ep := ep) ⟨E, rho⟩) :=
  FGProjection.RunCuts.held_coherent (ep := ep) ⟨E, rho⟩ hv hc fun _ ⟨v, i, _, _, _, _, _, h⟩ =>
    FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, i, h⟩

/-- Two honest nodes give a block that both hold the same state. -/
private theorem state_eq {u v : V} {i j : Nat}
    (hu : EpbsGoldilocks.HonestCut (ep := ep) ⟨E, rho⟩ u i)
    (hw : EpbsGoldilocks.HonestCut (ep := ep) ⟨E, rho⟩ v j) {B : Beacon (Fintype.card V)}
    (h1 : B ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho u i).fg.tree)
    (h2 : B ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho v j).fg.tree) :
    (nodeAt (epbsHost ep (pubOf E) hn) rho u i).fg.σ B.root =
      (nodeAt (epbsHost ep (pubOf E) hn) rho v j).fg.σ B.root :=
  ProtocolBlocks.σ_eq_of_mem (reachable_atCut (ep := ep) (r := ⟨E, rho⟩) u i)
    (reachable_atCut (ep := ep) (r := ⟨E, rho⟩) v j) (coherent rho hv hc).1
    (fun _ h => honestBlocks_of_cut (ep := ep) (r := ⟨E, rho⟩) hv hu h)
    (fun _ h => honestBlocks_of_cut (ep := ep) (r := ⟨E, rho⟩) hv hw h) h1 h2

/-- **The final windows of a healthy run.** -/
theorem epbs_finalWindows (ht : 3 * ep.fgSlots ≤ ep.timeout) {X : ℕ+} {g : Time}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) (fin : AnchorWindow (ep := ep) ⟨E, rho⟩ g X) :
    FinalWindows (delays rho (epbsAdvert ep).params.catchUp) (epbsHost ep (pubOf E) hn) rho
      (healFrom (epbsAdvert ep) rho .final X g) ((epbsAdvert ep).params.latency .final X)
      (HonestBlock rho) := by
  refine finalWindows_iff.2 fun q hq hh _ => ?_
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hΔ := E.ΔAC_pos
  obtain ⟨h0, s, hslot, hgt, hlast, hgood⟩ := anchor_slot rho led hq hh
  obtain ⟨i, B, l, D, hB, hBs, hD, hDs, -, -, ⟨u, k, hu, hDt, hBD, hheight⟩, hread⟩ :=
    anchorWindow_iff.1 fin s hslot (hq.trans_lt hgt) (hlast.trans hh) hgood
  have hr := reachable_atCut (ep := ep) (r := r) u k
  have hBt : B ∈ (Reads.atCut r u k).node.fg.tree := by
    by_cases e : B = D
    · exact e ▸ hDt
    · exact (Anc.mem hBD e).1
  have hf := ep.two_le_fgSlots
  have e4 : slotStart r (s + 3 * ep.fgSlots) =
      slotStart r s + 12 * (ep.fgSlots : Time) * E.ΔAC := by
    unfold slotStart; push_cast; ring
  have h6 : (2 : Time) * E.ΔAC ≤ (ep.fgSlots : Time) * E.ΔAC :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf) hΔ.le
  refine ⟨u, k, hu, B, hBt, D, hDt, ⟨i, hB⟩, ⟨l, hD⟩, hBD, by omega, ?_, hheight, ?_, ?_, ?_,
    fun v hv' => ?_⟩
  · change D.slot ≤ B.slot + ep.timeout
    omega
  · change q < slotStart r B.slot
    rw [hBs]; exact hgt
  · change slotStart r B.slot + _ ≤ _
    rw [hBs]
    linarith
  · change slotStart r D.slot + _ ≤ _
    rw [hDs]; exact hlast
  · have hT0 : 0 ≤ q + delays rho ((epbsAdvert ep).params.latency .final X) :=
      h0.trans (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
    obtain ⟨status, hm⟩ := hread _ hlast hh v ⟨hT0, hh, hv'⟩
    obtain ⟨C, hC, he, ha⟩ := onChain_held hm
    have hcv := honestCut_endCut (rho := rho) hT0 hv'.1
    obtain rfl : C = B := (coherent rho hv hc).1 (honestBlocks_of_cut (ep := ep) (r := r) hv hcv hC)
      (honestBlocks_of_cut (ep := ep) (r := r) hv hu hBt) (congrArg (·.root) he)
    have p := held_anc_prefix (reachable_atCut (ep := ep) (r := r) v
      ((reads rho).endCut (q + delays rho ((epbsAdvert ep).params.latency .final X)))) ha
    have e := state_eq rho hn hv hc hu hcv hBt hC
    change ((nodeAt (epbsHost ep (pubOf E) hn) rho u k).fg.σ C.root).chain <+: _
    rw [e]
    exact p

/-- **The honest proposals of a healthy run are on one chain**, from the healing of the available
chain. -/
theorem epbs_chained {heal : Time}
    (healed : ∀ s : Nat, heal ≤ slotStart (ep := ep) (V := V) ⟨E, rho⟩ s →
      HealedFrom (ep := ep) ⟨E, rho⟩ s rho.horizon) :
    Chained (epbsHost ep (pubOf E) hn) rho heal (HonestBlock rho) := by
  refine chained_iff.2 fun u k X w j Y hu hw hX hY ⟨i, gX⟩ ⟨l, gY⟩ hs hlt h6 => ?_
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hr := reachable_atCut (ep := ep) (r := r) w j
  have ha := Goldilocks.Store.anc_of_anc_universe hr (coherent rho hv hc)
    (fun _ h => honestBlocks_of_cut (ep := ep) (r := r) hv hw h)
    (healed X.slot hs i l X Y gX gY le_rfl hlt h6) hY
  have hXw : X ∈ (Reads.atCut r w j).node.fg.tree :=
    (Anc.mem ha fun e => absurd (congrArg (·.slot) e) hlt.ne).1
  have p := held_anc_prefix hr ha
  rw [state_eq rho hn hv hc hu hw hX hXw]
  exact p

end Run
end Consensus.EpbsGoldilocks
end
