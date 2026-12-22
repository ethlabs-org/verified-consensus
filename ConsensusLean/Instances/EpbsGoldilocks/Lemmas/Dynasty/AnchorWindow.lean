module
public import ConsensusLean.Instances.EpbsGoldilocks.DynastyHost
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The final window of ePBS, as dynasties need it

`AnchorWindow` is what a healthy proof of ePBS has to show about four anchors, on one run and for
any quorum rule. `anchor_slot` finds the slot of the first anchor after a query. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks Goldilocks.TableRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **What the ePBS healthy proofs owe to dynasties for finality**, on one run healthy from `g`. If
four ready honest proposers lead slots one FG gap apart, the first of them after the heal point,
then the first one proposes `B` and the last one `D`; an honest node holds `D` above `B`, three
heights higher; and `B` is on the finalized chain of every reader that is ready one delay after
`D` or later. -/
def AnchorWindow (r : (epbsSystem ep V).Run) (g : Time) (X : ℕ+) : Prop :=
  ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
    slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
    (∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
      HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC) →
    ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
      EpbsGoldilocks.HonestProposal r l D ∧ D.slot = s + 3 * ep.fgSlots ∧
      B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
      (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
        D ∈ st.tree ∧ st.Anc B D ∧ (st.σ B.root).h + 3 ≤ (st.σ D.root).h) ∧
      ∀ T, slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
        ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status

theorem anchorWindow_iff {r : (epbsSystem ep V).Run} {g : Time} {X : ℕ+} : AnchorWindow r g X ↔
    ∀ s, 0 < s → (epbsSystem ep V).heal (epbsContract ep) .final X g r < slotStart r s →
      slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
      (∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
        HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
          (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC) →
      ∃ i B l D, EpbsGoldilocks.HonestProposal r i B ∧ B.slot = s ∧
        EpbsGoldilocks.HonestProposal r l D ∧ D.slot = s + 3 * ep.fgSlots ∧
        B.root ≠ ep.genesisRoot ∧ ReadyRead ep r (r.2.key B.proposer) (slotStart r s) ∧
        (∃ u k, EpbsGoldilocks.HonestCut r u k ∧ let st := (Reads.atCut r u k).node.fg
          D ∈ st.tree ∧ st.Anc B D ∧ (st.σ B.root).h + 3 ≤ (st.σ D.root).h) ∧
        ∀ T, slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ T → T ≤ r.2.horizon →
          ∀ y, ReadyRead ep r y T → ∃ status, OnChain ep r .finalized y T (eraseBlock B) status :=
  Iff.rfl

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

/-- A block on a reader's finalized chain is held by the reader, below its finalized block. -/
theorem onChain_held {r : (epbsSystem ep V).Run} {y : V} {T : Time}
    {B : Beacon (Fintype.card V)} {status : Status}
    (h : OnChain ep r .finalized y T (eraseBlock B) status) :
    let st := (Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)).node.fg
    ∃ C ∈ st.tree, eraseBlock C = eraseBlock B ∧ st.Anc C st.F := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut (ep := ep) r y
    (((epbsSystem ep V).trace r).endCut T))
  exact path_anc r y _ _ _ (Store.cache_invariants _ _ _ _ hr).1 _ h

/-- **The first anchor after a query**: a query `q` from the heal point on, with a final latency left
in the run, is followed by a slot whose four anchors are led by ready honest proposers, the last one
delay before the deadline. -/
theorem anchor_slot {E : Env V} (rho : Model.Run (epbsFamily ep) E) {X : ℕ+} {g q : Time}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) (hq : healFrom (epbsAdvert ep) rho .final X g ≤ q)
    (hh : q + delays rho ((epbsAdvert ep).params.latency .final X) ≤ rho.horizon) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    0 ≤ q ∧ ∃ s, 0 < s ∧ q < slotStart r s ∧
      slotStart r (s + 3 * ep.fgSlots) + E.ΔAC ≤
        q + delays rho ((epbsAdvert ep).params.latency .final X) ∧
      ∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
        HonestReadyIn rho.point rho.key (fun u => rho.sel (.proposer u)) (s + j)
          ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) E.ΔAC := by
  intro r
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
  have hbound : q + (↑((X : Nat) + 3*ep.fgSlots) : Time) * (4 * E.ΔAC) + E.ΔAC ≤
      q + delays rho ((epbsAdvert ep).params.latency .final X) := by
    change _ ≤ q + (↑(4*((X : Nat) + 3*ep.fgSlots) + 1) : Time) * E.ΔAC
    push_cast
    linarith only
  have hfit : q + (↑(⟨p, X, 1⟩ : Recurrence).len : Time) * G.slotLen ≤ rho.horizon := by
    rw [hlen]; change _ + _ * (4 * E.ΔAC) ≤ _; linarith
  obtain ⟨s, hgt, hs, hgood⟩ := led q ((max_le (hready.trans hq) h0)) hfit hfit
  have hslot : 0 < s := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [hgrid, slotStart, Nat.cast_zero, mul_zero] at hgt
    exact absurd hgt (not_lt.mpr h0)
  have hlast : slotStart r (s + 3*ep.fgSlots) + E.ΔAC ≤
      q + delays rho ((epbsAdvert ep).params.latency .final X) := by
    change (s : Time) * (4 * E.ΔAC) ≤ q + ((X : Nat) : Time) * (4 * E.ΔAC) at hs
    change 4 * E.ΔAC * ((s + 3*ep.fgSlots : Nat) : Time) + E.ΔAC ≤ _
    push_cast at hbound ⊢
    linarith only [hs, hbound]
  rw [hgrid] at hgt
  exact ⟨h0, s, hslot, hgt, hlast, fun j hj => by
    have h := hgood j hj
    rw [hgrid, Nat.cast_one, one_mul] at h
    exact h⟩

end Consensus.EpbsGoldilocks
end
