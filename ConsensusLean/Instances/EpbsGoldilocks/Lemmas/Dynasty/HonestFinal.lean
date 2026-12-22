module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Requests
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Held
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Recent blocks of honest proposers are finalized, for ePBS

`HonestFinal`, which `requested` needs for ePBS, from `AnchorFinalized`: the claim about a window of
four anchors that `HealthyReadPoint.finalized` makes, on one run. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule Goldilocks.DynastyRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **What the ePBS healthy proofs owe to dynasties for `requested`**, on one run: with four ready
honest proposers one FG gap apart, the first one's proposal is on the finalized chain of every ready
reader from one delay after the last. This is the conclusion of `HealthyReadPoint.finalized`. -/
def AnchorFinalized (r : (epbsSystem ep V).Run) (g : Time) (X : ℕ+) : Prop :=
  ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
    (∀ j ∈ [0, ep.fgSlots, 2*ep.fgSlots, 3*ep.fgSlots],
      Blocks.HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s+j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s+j)) r.1.ΔAC) →
    ∀ T, slotStart r (s+3*ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
      ∃ i B, Proposed ep r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
        ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
        ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status

/-- A block of a refined path is an ancestor of its tip. -/
private theorem path_anc (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {x} :
    let L := Reads.atCut r v i
    ∀ k, ∀ X ∈ L.node.fg.tree, ∀ s,
      x ∈ refinedPath.collect (L.node.ac.blocks.map Prod.fst) k ⟨X.root, s⟩ →
        ∃ C ∈ L.node.fg.tree, eraseBlock C = x.1 ∧ L.node.fg.Anc C X := by
  intro L k
  obtain ⟨-, back, -, -⟩ := blockCorrespondence_iff.mp (blockCorrespondence_atCut r v i)
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r v i)
  have inj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have named : ∀ {test : Beacon (Fintype.card V) → Bool} {D},
      (L.node.ac.blocks.map Prod.fst).find? test = some D →
      test D = true ∧ ∃ Y ∈ L.node.fg.tree, eraseBlock Y = D := by
    intro test D hD
    obtain ⟨⟨D', t⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hD)
    exact ⟨List.find?_some hD, back _ t hm⟩
  induction k with
  | zero => intro X _ s h; simp [refinedPath.collect] at h
  | succ k ih =>
    intro X hX s h
    simp only [refinedPath.collect] at h
    cases hD : (L.node.ac.blocks.map Prod.fst).find? (fun B => B.root == X.root) with
    | none => rw [hD] at h; simp at h
    | some D =>
      obtain ⟨ht, Y, hY, rfl⟩ := named hD
      obtain rfl : Y = X := inj hY hX (beq_iff_eq.mp ht)
      rw [hD] at h
      rcases List.mem_append.mp h with h | h
      · cases hp : (eraseBlock Y).parent.bind (fun p => (L.node.ac.blocks.map Prod.fst).find?
            (fun C => C.root == p && C.slot < (eraseBlock Y).slot)) with
        | none => simp only [hp] at h; simp at h
        | some E =>
          simp only [hp] at h
          obtain ⟨p, hpar, hE⟩ := Option.bind_eq_some_iff.mp hp
          obtain ⟨ht', Z, hZ, rfl⟩ := named hE
          have hz : Z.root = p := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht').1
          obtain ⟨C, hC, he, ha⟩ := ih Z hZ _ h
          exact ⟨C, hC, he, ha.tail ⟨hZ, hY, hz ▸ hpar⟩⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨Y, hY, rfl, .refl⟩

/-- **`HonestFinal` for ePBS**, from the claim about four anchors and the leaders of the final
pattern. -/
theorem epbs_honestFinal {E : Env V} (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ (pubOf E).n)
    {X : ℕ+} {g : Time}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon)
    (fin : AnchorFinalized (ep := ep) ⟨E, rho⟩ g X) :
    HonestFinal (epbsAdvert ep) (epbsHost ep (pubOf E) hn) rho X g := by
  refine honestFinal_iff.mpr fun q t' hq hle hh v hv => ?_
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hΔ := E.ΔAC_pos
  let G : TimeGrid := ⟨4 * E.ΔAC, Int.mul_pos (by decide) hΔ⟩
  let p : Pattern := ⟨[0, ep.fgSlots, 2*ep.fgSlots, 3*ep.fgSlots], by simp⟩
  have led : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s)) G
      ⟨p, X, 1⟩ (delays rho (epbsContract ep).params.catchUp)
      (readyFrom (epbsAdvert ep) rho g) rho.horizon := led
  have hgrid (j : Nat) : G.slotTime j = slotStart r j := by
    simp only [TimeGrid.slotTime, G, slotStart, mul_comm (↑j : Time) (4 * E.ΔAC)]; rfl
  have hlen : (⟨p, X, 1⟩ : Recurrence).len = (X : Nat) + 3*ep.fgSlots := by
    simp only [Recurrence.len, Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  have hready : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .final X g := by
    change max g 0 + (19 : Time) * E.ΔAC + 1 ≤ max g 0 +
      (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) * E.ΔAC
    have hΔ1 : (1 : Time) ≤ E.ΔAC := hΔ
    have hcoef : (20 : Time) ≤ (↑(40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75) : Time) :=
      Int.ofNat_le.mpr (show (20 : Nat) ≤ 40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 by
        omega)
    linarith [mul_le_mul_of_nonneg_right hcoef hΔ.le]
  have hheal : 0 ≤ healFrom (epbsAdvert ep) rho .final X g :=
    (le_max_right g 0).trans (le_add_of_nonneg_right
      (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
  have h0 : 0 ≤ q := hheal.trans hq
  have hbound : q + (↑((X : Nat) + 3*ep.fgSlots) : Time) * (4 * E.ΔAC) + E.ΔAC ≤ t' := by
    change q + (↑(4*((X : Nat) + 3*ep.fgSlots) + 1) : Time) * E.ΔAC ≤ t' at hle
    push_cast at hle ⊢
    linarith only [hle]
  have hfit : q + (↑(⟨p, X, 1⟩ : Recurrence).len : Time) * G.slotLen ≤ rho.horizon := by
    rw [hlen]; change _ + _ * (4 * E.ΔAC) ≤ _; linarith
  obtain ⟨s, hgt, hs, hgood⟩ := led q ((max_le (hready.trans hq) h0)) hfit hfit
  have hslot : 0 < s := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [hgrid, slotStart, Nat.cast_zero, mul_zero] at hgt
    exact absurd hgt (not_lt.mpr h0)
  have hlast : slotStart r (s + 3*ep.fgSlots) + E.ΔAC ≤ t' := by
    change (s : Time) * (4 * E.ΔAC) ≤ q + ((X : Nat) : Time) * (4 * E.ΔAC) at hs
    change 4 * E.ΔAC * ((s + 3*ep.fgSlots : Nat) : Time) + E.ΔAC ≤ t'
    push_cast at hbound ⊢
    linarith only [hs, hbound]
  rw [hgrid] at hgt
  obtain ⟨i, B, hB, hBs, -, hrB, hread⟩ := fin s hslot (hq.trans_lt hgt)
    (fun j hj => by
      have h := hgood j hj
      rw [hgrid, Nat.cast_one, one_mul] at h
      exact h) t' hlast hh
  have ht0 : 0 ≤ t' := h0.trans (by
    have : (0 : Time) ≤ (↑((X : Nat) + 3*ep.fgSlots) : Time) * (4 * E.ΔAC) :=
      mul_nonneg (Int.natCast_nonneg _) (by linarith)
    linarith)
  obtain ⟨status, hm⟩ := hread v ⟨ht0, hh, hv⟩
  let c := (reads rho).endCut t'
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r v c)
  obtain ⟨C, hC, he, ha⟩ := path_anc r v c _ _ (Store.cache_invariants _ _ _ _ hr).1 _ hm
  have hpos : 0 < B.slot := hBs ▸ hslot
  have hCs : C.slot = B.slot := congrArg (·.slot) he
  have hCi : C.input = B.input := congrArg (·.input) he
  obtain ⟨A, -, -, hch⟩ := held_snoc hr hC (by
    intro h
    have h : C.slot = 0 := congrArg (·.slot) h
    omega)
  refine ⟨C.fgView, (held_anc_prefix hr ha).subset (by rw [hch]; simp), B.proposer,
    slotStart r s, hgt, ?_, hrB.2.2, ?_⟩
  · exact hrB.2.1
  · change Blocks.decodeTxs C.input = _
    rw [hCi, proposed_input hB hpos, proposed_time hB, hBs]
    rfl

end Consensus.EpbsGoldilocks

end
