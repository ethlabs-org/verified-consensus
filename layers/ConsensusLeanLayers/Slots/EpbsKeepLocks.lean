module
public import ConsensusLeanLayers.Slots.EpbsViews
public import ConsensusLeanLayers.Slots.EpbsWrites
public import ConsensusLeanLayers.Slots.EpbsStock
public import ConsensusLeanLayers.Slots.EpbsCheck
public import ConsensusLeanLayers.Slots.EpbsGenuine
import ConsensusLeanLayers.Slots.EpbsCounts
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node at a moment of a run

`Tracks` says that the node and the level hold the same locks at a moment. A check (`Good.check`), a
vote (`Good.settle`) and a count (`Good.count`) keep this. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

variable [Nonempty V]

/-- The blocks that the node has. -/
@[expose] def Moment.blocks (m : Moment r) : Set (Name r) := {a | ∃ A ∈ m.fg.tree, A.root = a.root}

variable [Ordered r]

namespace Good

variable {t : Time} {m : Moment r}

/-- The frame has the blocks of the node from the root on. -/
theorem inFrame (hc : Faithful r) (h : Good t m) : InFrame (sp := params r) Slots.Name.root m.fg.toFrame m.blocks (m.known.limits (record r)).root := by
  have hF : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  intro X
  constructor
  · rintro ⟨C, hC, e⟩
    refine ⟨⟨C, hC.1, e⟩, open_le.2 ?_⟩
    have := (h.isStore.le_iff (sound hc) hF hC.1).2 hC.2
    rwa [show (⟨C.root⟩ : Name r) = X.block from Slots.Name.ext e] at this
  · rintro ⟨⟨C, hC, e⟩, hR⟩
    refine ⟨C, ⟨hC, (h.isStore.le_iff (sound hc) hF hC).1 ?_⟩, e⟩
    rw [show (⟨C.root⟩ : Name r) = X.block from Slots.Name.ext e]
    exact open_le.1 hR

/-- The root may be crossed: a viable block is above it. -/
theorem root_cross (hc : Faithful r) (h : Good t m) : (m.known.limits (record r)).root ∈ (m.known.limits (record r)).cross := by
  have hF : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ h.fine.reach).1
  obtain ⟨B, hB, h1, h2⟩ := TodayRun.root_viable h.fine.reach
  refine ⟨le_rfl, ⟨⟨B.root⟩, .open⟩, (h.stop_iff hc _).2 ⟨B, ⟨hB, h1, h2⟩, rfl, nofun⟩, open_le.2 ((h.isStore.le_iff (sound hc) hF hB).2 h1)⟩

end Good

/-- **The node and the level hold the same locks** at this moment of slot `s + 1`, and those of the level are on one chain. -/
@[expose] def Tracks (m : Moment r) (s : Nat) (S : Stock (Spot r)) : Prop := Stocked Slots.Name.root m.blocks m.root m.ac.locks s (s + 1) S ∧ Chained S

/-- Each vote of the node is of a member of the committee of its slot. -/
@[expose] def Seated (c W η : Time) (m : Moment r) : Prop := ∀ y u, (y, u) ∈ m.ac.heads → r.2.key y.signer ∈ committee r c W η y.slot

omit [Ordered r] in
/-- Every committee has a member. -/
theorem seats_pos : 0 < (params r).committeeSize := lt_min Fintype.card_pos ep.headSeats_pos

omit [Nonempty V] [Ordered r] in
theorem committee_card (hv : (epbsSystem ep V).Valid r) [Nonempty V] (c W η : Time) (s : Nat) : (committee r c W η s).ncard = (params r).committeeSize := by
  have hΔ := r.1.ΔAC_pos
  have e : ((((4 * s + 2 : Nat) : Time) * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat = s := by
    rw [show ((4 * s + 2 : Nat) : Time) * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * (s : Time) by push_cast; ring, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
    exact Int.toNat_natCast s
  change ((((r.2.sel (.c1 ((((4 * s + 2 : Nat) : Time) * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat)).map r.2.key.toEmbedding : Finset V) : Set V)).ncard = _
  rw [e, Set.ncard_coe_finset, Finset.card_map]
  exact ((show r.2.ExecutionValid from hv).selValid (.c1 s)).trans (min_comm _ _)

variable {t : Time} {m : Moment r} {s : Nat} {S : Stock (Spot r)} {c W η : Time}

omit [Ordered r] in
theorem Seated.heads (h : Seated c W η m) (s : Nat) : ∀ x X, (x, X) ∈ m.heads s → x ∈ committee r c W η s := by
  rintro x X ⟨y, u, hy, -, hs, e⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  exact hs ▸ h y u hy

/-- **A check** writes what the level writes, and this is allowed. -/
theorem Good.check (hc : Faithful r) (h : Good t m) (hm : Seated c W η m) (ht : (params r).slot t = s + 1) (hlt : t < time r (4 * (s + 1) + 6)) (K : Tracks m s S) (d : Nat) :
    let ws := (finds t m).toList.map (write m (s + 1) d)
    S.AllowsAll (fun _ A => A.ncard) (committee r c W η) (TodayEpbsQuick.fresh ep.k ep.c) (s + 1) ws ∧
      Tracks { m with ac := AC.optimistic (params r) m.ac m.fg.toFrame t } s (ws.foldl (Stock.write (TodayEpbsQuick.fresh ep.k ep.c) (s + 1)) S) := by
  obtain ⟨T, one⟩ := K
  have e : finds t m = found (params r) m.ac m.fg.toFrame t := by
    unfold finds
    rw [show eraseFrame m.fg.toFrame = m.fg.toFrame from h.fine.frame]
    rfl
  intro ws
  have v : EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨m.heads (s + 1), {x ∈ m.heads (s + 1) | x.2 ∈ m.has ∧ m.root ≤ x.2}, 4 * (s + 1) + d⟩ (m.ac.headView m.fg.toFrame ((params r).slot t) ⊤) (target r (s + 1)) := by
    rw [ht]; exact h.sameHeads hc hlt _
  have key := Stocked.check (sp := params r) (A := m.ac) (t := t) (committee := committee r c W η) (S := S) (h.sees hc) (h.inFrame hc) (h.root_cross hc) (ht.symm ▸ T) one ht v
    (fun x Y hY => hm.heads (s + 1) x Y hY.1) (committee_card hc.exec c W η (s + 1)) (mk := write m (s + 1) d) fun X => by
      unfold write; rw [spot_node]
  rw [← e, ht] at key
  exact key

/-- **A vote** moves the locks as the level does, with the votes `L` that the node uses. -/
theorem Good.settle (hc : Faithful r) (h : Good t m) (ht : (params r).slot t = s + 1) (K : Tracks m s S) {L : Look V (Spot r)}
    (v : EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame L (AC.views (params r) m.ac m.fg.toFrame t false) (target r s)) (hL : heard L.all ⊆ committee r c W η s)
    {U : State (Fintype.card V)} (hU : Settled (params r) m.ac m.fg.toFrame t U) : Tracks { m with ac := U } s (given (m.known.limits (record r)) (committee r c W η) s L S) := by
  obtain ⟨T, one⟩ := K
  obtain ⟨q, rfl⟩ := hU
  have key := Stocked.unlock (sp := params r) (A := m.ac) (t := t) (h.sees hc) (h.inFrame hc) (h.root_cross hc) v hL (committee_card hc.exec c W η s) (finite_below hc) (ht.symm ▸ T)
  refine ⟨?_, one.given (Reading.tree (sound hc)) _ _ _ _⟩
  rw [ht] at key
  unfold Moment.blocks Moment.root
  dsimp only
  rw [ht]
  exact key

/-- The same once slot `s` is counted. -/
@[expose] def Counted (m : Moment r) (s : Nat) (S : Stock (Spot r)) : Prop := Stocked Slots.Name.root m.blocks m.root m.ac.locks (s + 1) (s + 1) S ∧ Chained S

/-- Without a result the locks stay, and become older. -/
theorem Tracks.skip (K : Tracks m s S) : Counted m s ⟨S.older ∪ S.recent, S.new, ∅⟩ := by
  obtain ⟨T, one⟩ := K
  have lt : ∀ {i}, i ≤ s → compare i (s + 1) = .lt := fun hi => Nat.compare_eq_lt.2 (Nat.lt_succ_of_le hi)
  refine ⟨⟨fun L hL => ?_, fun L hL hk X e hX => ?_, fun o M hM hR => ?_, fun o M hM => ?_⟩, fun A hA B hB => one A (hA.elim (fun h => h.elim .inl .inr) nofun) B (hB.elim (fun h => h.elim .inl .inr) nofun)⟩
  · obtain ⟨h1, h2⟩ := T.known L hL
    exact ⟨h1.trans (Nat.le_succ _), h2⟩
  · obtain ⟨M, hM, h1⟩ := T.here L hL hk X e hX
    have h2 := (T.known L hL).1
    refine ⟨M, ?_, h1⟩
    rcases ho : compare L.slot s <;> rw [ho] at hM
    · rw [lt (Nat.compare_eq_lt.1 ho).le]; exact .inl hM
    · rw [lt (Nat.compare_eq_eq.1 ho).le]; exact .inr hM
    · rw [Nat.compare_eq_eq.2 (show L.slot = s + 1 by have := Nat.compare_eq_gt.1 ho; omega)]; exact hM
  · obtain ⟨o', hM', h1⟩ : ∃ o', M ∈ part S o' ∧ ∀ i, i ≤ s + 1 → compare i s = o' → compare i (s + 1) = o := by
      rcases o with _ | _ | _
      · rcases hM with hM | hM
        · exact ⟨.lt, hM, fun i _ h => lt (Nat.compare_eq_lt.1 h).le⟩
        · exact ⟨.eq, hM, fun i _ h => lt (Nat.compare_eq_eq.1 h).le⟩
      · exact ⟨.gt, hM, fun i h2 h => Nat.compare_eq_eq.2 (by have := Nat.compare_eq_gt.1 h; omega)⟩
      · exact hM.elim
    obtain ⟨L, hL, X, ho, h2⟩ := T.there o' M hM' hR
    exact ⟨L, hL, X, h1 _ (T.known L hL).1 ho, h2⟩
  · rcases o with _ | _ | _
    · rcases hM with hM | hM
      · exact T.last .lt M hM
      · exact T.last .eq M hM
    · exact T.last .gt M hM
    · exact hM.elim

/-- **A count with a result** writes the locks of the level. `p` are the notes of the node. -/
theorem Good.count (hc : Faithful r) (h : Good t m) (ht : (params r).slot t = s + 1) (K : Tracks m s S) {L : Look V (Spot r)}
    (v : EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame L (EpbsRules.counts (params r) m.ac m.fg.toFrame s) (target r s)) {x : Node}
    (e : Confirmation.getConfirmation m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s) = some x) (p : Past V (Spot r) s) (hp : p s le_rfl = ⟨L.resolved, L.all, some (spot r x)⟩)
    (none' : ∀ j : Int, j < 0 → m.ac.saved j = none) (same : ∀ j, ∀ hj : j < s, (p j hj.le).result = (m.ac.saved (j : Int)).map (spot r))
    (here : ∀ j : Nat, ∀ w, m.ac.saved (j : Int) = some w → ∃ A ∈ m.fg.tree, A.root = w.root) :
    Counted { m with ac := AC.regular (params r) m.ac m.fg.toFrame t s } s (tallied (params r) (m.known.limits (record r)) (committee r c W η) s p S) ∧
      ∀ M ∈ newly (params r) (m.known.limits (record r)) (committee r c W η) s p S, M.kind = "fast" → m.root ≤ M.block → ∃ L ∈ (AC.regular (params r) m.ac m.fg.toFrame t s).locks, L.slot = s ∧ L.fast = true ∧ node Slots.Name.root M.block = L.target ∧ M.last = L.expiry ∧ L.expiry = AC.fastExpiry (params r) m.ac m.fg.toFrame t s := by
  obtain ⟨T, one⟩ := K
  have ex : node Slots.Name.root (spot r x) = x := node_spot x
  have hf : Fit m.fg.toFrame s (EpbsRules.counts (params r) m.ac m.fg.toFrame s) := fit_view (sp := params r) (Φ := m.fg.toFrame) m.ac s (Goldilocks.AC.ETime.of ((params r).ts s + 2 * (params r).Δ)) (h.sees hc).ok.coherent.1
  have one' : Chained (S.stored (m.known.limits (record r))) := one.stored (Reading.tree (sound hc)) _
  have some' : ∀ j, ∀ hj : j < s, ∀ w, m.ac.saved (j : Int) = some w → ∃ Y, (p j hj.le).result = some Y ∧ node Slots.Name.root Y = w := fun j hj w hw => ⟨spot r w, by rw [same j hj, hw]; rfl, node_spot w⟩
  have some'' : ∀ j, ∀ hj : j < s, ∀ Y, (p j hj.le).result = some Y → m.ac.saved (j : Int) = some (node Slots.Name.root Y) ∧ Y.block ∈ m.blocks := fun j hj Y hY => by
    rw [same j hj] at hY
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hY
    exact ⟨hw.trans (congrArg some (node_spot w).symm), here j w hw⟩
  have two : Chained (tallied (params r) (m.known.limits (record r)) (committee r c W η) s p S) := one.tallied (Reading.tree (sound hc)) (congrArg Note.result hp)
  have gen : node Slots.Name.root (⊥ : Spot r) = ⟨(params r).genesisRoot, .pending⟩ := rfl
  have key := Stocked.regular (sp := params r) (A := m.ac) (t := t) (committee := committee r c W η) (h.sees hc) (h.inFrame hc) (h.root_cross hc) (finite_below hc) (ht.symm ▸ T) one' ht v
    hf (committee_card hc.exec c W η s) gen (X₀ := spot r x) (e.trans (congrArg some ex.symm)) p hp none' some' some''
  rw [ht] at key
  exact ⟨⟨key.1, two⟩, key.2⟩

end Consensus.Layers.Slots.EpbsRun
end
