module
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.AnchorWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Fresh
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import Mathlib.Tactic.Ring
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability

public section

/-! # Final windows and chained proposals of ePBS

`FinalWindows` and `Chained` at the ePBS node, from `AnchorWindow` and `HealedFrom` on one run. For
a policy, `FreshFinal` and `effective` follow (`TraceLink.freshFinal_of_windows`). -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- A proposal of the honest proposer of its slot, honest until its votes are cast. -/
def HonestBlock (rho : Model.Run (epbsFamily ep) E) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ i, HonestProposal (ep := ep) ⟨E, rho⟩ i B

section Run
variable (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n) (hv : rho.ExecutionValid)
  (hc : ¬ rho.HashCollision)
include hv hc

/-- Every block that an honest node of the run held is one of the trace. -/
private theorem honestBlocks_sub : HonestBlocks (ep := ep) ⟨E, rho⟩ ⊆
    (runTrace rho hn).HonestBlocksAt (honestAt rho) := by
  have L := epbs_link rho hn hv hc
  rintro B ⟨y, i, t, hi, h0, hk, hy, hB⟩
  refine ⟨ownOf rho rfl y, offs rho hn i, t, h0, fun k h => (L.before i hi k h).trans ?_,
    (iff_of_eq (congrArg (· ∈ honestAt rho t) (ownOf_rfl rho y))).2 ((mem_honestAt rho).2 ?_),
    (congrArg (fun s => B ∈ s.tree) (L.state i hi y)).mpr hB⟩
  · cases i with
    | zero => exact h0
    | succ i => exact hk i (Nat.lt_succ_self i)
  · rwa [show rho.key (rho.ownKey y) = y from rho.key.apply_symm_apply y]

/-- A node that holds a block holds every honest ancestor, on the block's chain. -/
private theorem ancestor_held {v : V} {i : Nat} (hw : Goldilocks.TableRule.HonestCut rho v i)
    {X Y : Beacon (Fintype.card V)}
    (ha : Anc (HonestBlocks (ep := ep) ⟨E, rho⟩) X Y)
    (hY : Y ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho v i).fg.tree) :
    X ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho v i).fg.tree ∧
      (nodeAt (epbsHost ep (pubOf E) hn) rho v i).fg.Anc X Y := by
  have L := epbs_link rho hn hv hc
  obtain ⟨r, s⟩ := L.holds hv hw
  have h := ProtocolBlocks.anc_of_anc_universe r L.local_.coherent s
    (ha.mono (honestBlocks_sub rho hn hv hc)) hY
  by_cases e : X = Y
  · exact ⟨e ▸ hY, h⟩
  · exact ⟨(Anc.mem h e).1, h⟩

/-- Two honest nodes give a block that both hold the same state. -/
private theorem state_eq {u v : V} {i j : Nat} (hu : Goldilocks.TableRule.HonestCut rho u i)
    (hw : Goldilocks.TableRule.HonestCut rho v j) {B : Beacon (Fintype.card V)}
    (h1 : B ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho u i).fg.tree)
    (h2 : B ∈ (nodeAt (epbsHost ep (pubOf E) hn) rho v j).fg.tree) :
    (nodeAt (epbsHost ep (pubOf E) hn) rho u i).fg.σ B.root =
      (nodeAt (epbsHost ep (pubOf E) hn) rho v j).fg.σ B.root := by
  have L := epbs_link rho hn hv hc
  obtain ⟨r1, s1⟩ := L.holds hv hu
  obtain ⟨r2, s2⟩ := L.holds hv hw
  exact ProtocolBlocks.σ_eq_of_mem r1 r2 L.local_.coherent.1 s1 s2 h1 h2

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
  have L := epbs_link rho hn hv hc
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
  refine ⟨u, k, hu, B, hBt, D, hDt, ⟨i, hB⟩, ⟨l, hD⟩, hBD, by omega,
    ProtocolBlocks.finalizesAt_of_anchor_window (L.holds hv hu).1 hheight ?_, ?_, ?_, ?_,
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
    obtain rfl : C = B := L.local_.coherent.1 ((L.holds hv hcv).2 hC) ((L.holds hv hu).2 hBt)
      (congrArg (·.root) he)
    have p := held_anc_prefix (L.holds hv hcv).1 ha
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
  obtain ⟨hXw, ha⟩ := ancestor_held rho hn hv hc hw
    (healed X.slot hs i l X Y gX gY le_rfl hlt h6) hY
  have p := held_anc_prefix ((epbs_link rho hn hv hc).holds hv hw).1 ha
  rw [state_eq rho hn hv hc hu hw hX hXw]
  exact p

end Run
end Consensus.EpbsGoldilocks
end
