module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Contract
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.HealthyFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters

public section

/-! # The final window of ePBS

`AnchorWindow` is what the healthy proofs show about a window of anchors, for any quorum rule.
`anchor_slot` finds the slot of the first anchor after a query. -/

namespace Consensus.EpbsGoldilocks
open Model Blocks Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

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

/-- A window whose leaders come in time has two slots or more after its first one. -/
theorem two_le_window {L : Nat} {R : Nat → Prop}
    (h : ProtocolBlocks.TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧ R j} ep.fgSlots ep.timeout) :
    2 ≤ L := by
  have hf := ep.two_le_fgSlots
  obtain ⟨-, m₁, -, m₂, hm₂, h1, h2, -⟩ := h
  have := hm₂.1.1
  omega

/-- **The four leaders of the certified pattern come in time** for a timeout of two FG gaps, so a
run that they lead again and again is led in time, for windows of `3 * fgSlots` slots. -/
theorem ledInTime_of_led {E : Env V} (rho : Model.Run (epbsFamily ep) E)
    (h2 : 2 * ep.fgSlots ≤ ep.timeout) {g : Time} {X : ℕ+}
    (led : LedOn (epbsLeaders ep) (epbsAdvert ep) rho .final X (readyFrom (epbsAdvert ep) rho g)
      rho.horizon) :
    RunLedInTime (ep := ep) ⟨E, rho⟩ (3 * ep.fgSlots) X g := by
  have hf := ep.two_le_fgSlots
  have hΔ := E.ΔAC_pos
  let p : Pattern := ⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩
  have hp : p.span = 3 * ep.fgSlots := by
    simp only [Pattern.span, p, List.foldr_cons, List.foldr_nil]
    omega
  have led : PatternRecurrence rho.point rho.key (fun s => rho.sel (.proposer s))
      ⟨4 * E.ΔAC, Int.mul_pos (by decide) hΔ⟩ ⟨p, X, 1⟩ (delays rho (epbsAdvert ep).params.catchUp)
      (readyFrom (epbsAdvert ep) rho g) rho.horizon := led
  have h := led.ledInTime (c := ep.fgSlots) (δ := ep.timeout)
    ((ProtocolBlocks.timelyLeaders_four (by omega) h2).mono fun j hj => ⟨hj, by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hj
      change j + 1 ≠ p.span
      omega⟩)
  change LedInTime _ _ _ _ _ _ p.span _ _ _ _ _ at h
  rw [hp] at h
  exact h

omit [DecidableEq V] in
/-- The deadline of a final query pays for its whole window and one delay more. -/
private theorem delays_window {E : Env V} (rho : Model.Run (epbsFamily ep) E) (X : ℕ+) (L : Nat) :
    delays rho (4 * ((X : Nat) + L) + 1) =
      (((X : Nat) + L : Nat) : Time) * (4 * E.ΔAC) + E.ΔAC := by
  change (↑(4 * ((X : Nat) + L) + 1) : Time) * E.ΔAC = _
  push_cast
  ring

/-- A run that is led in time has the leaders that the available output asks for, once a final query
fits in the run. -/
theorem led_available {E : Env V} (rho : Model.Run (epbsFamily ep) E) {g : Time} {X : ℕ+} {L : Nat}
    (led : RunLedInTime (ep := ep) ⟨E, rho⟩ L X g)
    (hb : healFrom (epbsAdvert ep) rho .final X g + delays rho (4 * ((X : Nat) + L) + 1) ≤
      rho.horizon) :
    LedOn (epbsLeaders ep) (epbsAdvert ep) rho .available X (readyFrom (epbsAdvert ep) rho g)
      (healFrom (epbsAdvert ep) rho .available X g) := by
  have hΔ := E.ΔAC_pos
  rw [delays_window] at hb
  push_cast at hb
  have h0 : (0 : Time) ≤ ((X : Nat) : Time) * E.ΔAC := mul_nonneg (Int.natCast_nonneg _) hΔ.le
  refine available_of_ledInTime (r := (⟨E, rho⟩ : (epbsSystem ep V).Run))
    (stop := healFrom (epbsAdvert ep) rho .final X g) led ?_
  change healFrom (epbsAdvert ep) rho .final X g + (L : Time) * (4 * E.ΔAC) ≤ rho.horizon
  linarith

/-- **The first anchor after a query**: a query `q` from the heal point on, with a final latency
left in the run, is followed by a slot whose window is led in time, and the window ends one delay
before the deadline. -/
theorem anchor_slot {E : Env V} (rho : Model.Run (epbsFamily ep) E) {X : ℕ+} {L : Nat} {g q : Time}
    (led : RunLedInTime (ep := ep) ⟨E, rho⟩ L X g)
    (hq : healFrom (epbsAdvert ep) rho .final X g ≤ q)
    (hh : q + delays rho (4 * ((X : Nat) + L) + 1) ≤ rho.horizon) :
    let r : (epbsSystem ep V).Run := ⟨E, rho⟩
    0 ≤ q ∧ ∃ s, 0 < s ∧ q < slotStart r s ∧
      slotStart r (s + L) + E.ΔAC ≤ q + delays rho (4 * ((X : Nat) + L) + 1) ∧
      ProtocolBlocks.TimelyLeaders {j | (j ≤ L ∧ j + 1 ≠ L) ∧
        HonestReadyIn rho.point rho.key (fun u => rho.sel (.proposer u)) (s + j)
          ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) E.ΔAC}
        ep.fgSlots ep.timeout := by
  intro r
  have hΔ := E.ΔAC_pos
  let G : TimeGrid := ⟨4 * E.ΔAC, Int.mul_pos (by decide) hΔ⟩
  have led : LedInTime rho.point rho.key (fun s => rho.sel (.proposer s)) G ep.fgSlots ep.timeout L
      X 1 (delays rho (epbsContract ep).params.catchUp) (readyFrom (epbsAdvert ep) rho g)
      rho.horizon := led
  have hgrid (j : Nat) : G.slotTime j = slotStart r j := by
    simp only [TimeGrid.slotTime, G, slotStart, mul_comm (↑j : Time) (4 * E.ΔAC)]; rfl
  have hready : readyFrom (epbsAdvert ep) rho g ≤ healFrom (epbsAdvert ep) rho .final X g :=
    ProtocolBlocks.ready_le_heal hΔ (catchUp_lt_healCoeff ep X .final)
  have hheal : 0 ≤ healFrom (epbsAdvert ep) rho .final X g :=
    (le_max_right g 0).trans (le_add_of_nonneg_right
      (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
  have h0 : 0 ≤ q := hheal.trans hq
  have hfit : q + (((X : Nat) + L : Nat) : Time) * G.slotLen ≤ rho.horizon := by
    rw [delays_window] at hh
    change q + _ * (4 * E.ΔAC) ≤ _
    linarith
  obtain ⟨s, hgt, hs, hgood⟩ := led q ((max_le (hready.trans hq) h0)) hfit hfit
  have hslot : 0 < s := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [hgrid, slotStart, Nat.cast_zero, mul_zero] at hgt
    exact absurd hgt (not_lt.mpr h0)
  have hlast : slotStart r (s + L) + E.ΔAC ≤ q + delays rho (4 * ((X : Nat) + L) + 1) := by
    rw [delays_window]
    change (s : Time) * (4 * E.ΔAC) ≤ q + ((X : Nat) : Time) * (4 * E.ΔAC) at hs
    change 4 * E.ΔAC * ((s + L : Nat) : Time) + E.ΔAC ≤ _
    push_cast
    linarith only [hs]
  rw [hgrid] at hgt
  refine ⟨h0, s, hslot, hgt, hlast, hgood.mono fun j hj => ⟨hj.1, ?_⟩⟩
  have h := hj.2
  rw [hgrid, Nat.cast_one, one_mul] at h
  exact h

end Consensus.EpbsGoldilocks
end
