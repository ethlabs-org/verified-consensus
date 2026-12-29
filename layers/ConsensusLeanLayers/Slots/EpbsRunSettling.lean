module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsRunRecovery
public import ConsensusLeanLayers.Slots.ChainFinalized
public import ConsensusLeanLayers.Slots.EpbsFinality
import ConsensusLeanLayers.Slots.EpbsBlocks
import ConsensusLeanLayers.Slots.EpbsMoves
import ConsensusLeanLayers.Slots.EpbsSignRules
import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLeanLayers.Slots.EpbsViews
import ConsensusLeanLayers.Slots.StorePairs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.NonFraming
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.EpbsCatchUp

public section

/-! # What the renewal in time asks of today's ePBS engine

`Before.stayed`, `Settling.finalized`, `Settling.counted` and `Settling.pairs` for the run, for any
quorum rule. None of them uses today's recovery proof. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus Model EpbsGoldilocks Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

/-- **What a chain has finalized, one of its blocks has justified.** -/
theorem finalized (hc : Faithful r) (ho : (honest r).Nonempty) (b : Spot r) (p : Nat × Spot r) (h : (record r).final b = some p) : ∃ a ≤ b, justified a = some p :=
  (stepped hc ho).finalized readsStates b p h

/-- **Who is up in a healthy run was up since the network is good**: nobody honest sleeps. At a vote (`e = 5`) who has voted early counts as up too. -/
theorem stays {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) {i d s e : Nat} (hi : s₀ ≤ i) (he : e ≠ 5) (ht : 4 * i + d ≤ 4 * s + e) (hz : time r (4 * i + d) ≤ till) :
    ∀ v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up s e, v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up i d := by
  have hΔ := r.1.ΔAC_pos
  have mono : ∀ {a b : Nat}, a ≤ b → time r a ≤ time r b := fun h => Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) hΔ.le
  have ready : max gst 0 + catchUp r + 1 ≤ time r (4 * s₀) := h.ready
  have c12 := catchUp_ge (r := r)
  rintro v (⟨⟨h1, -⟩, h2⟩ | ⟨h1, -⟩)
  swap; · exact absurd h1 he
  have hd : time r (4 * i + d) ≤ time r (4 * s + e) := mono ht
  refine .inl ⟨⟨fun hf => h1 (r.2.point.faultyAt_mono hd hf), fun u a b => ?_⟩, hd.trans h2⟩
  have b' : u ≤ time r (4 * i + d) := b
  have b : u ≤ time r (4 * s + e) := le_trans b hd
  have a : time r (4 * i + 0) ≤ u := a
  exact h.service.awake v u (by linarith [mono (show 4 * s₀ ≤ 4 * i + 0 by omega)]) (b'.trans hz) fun hf => h1 (r.2.point.faultyAt_mono b hf)

/-- **Who is up 4 delays into a slot was up until the count of the slot before.** -/
theorem counted {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) (i : Nat) (hi : s₀ ≤ i) (hz : time r (4 * i + 6) ≤ till) :
    ∀ v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up (i + 1) 4, v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up i 6 := stays h hi (by decide) (by omega) hz

/-- **`Before.stayed`**: who is up 4 delays into a slot was up for every vote before. -/
theorem stayed {X : ℕ+} {gst till : Time} {s₀ : Nat} (h : ServiceRun r X gst s₀ till) (s : Nat) :
    ∀ v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up s 4, ∀ i, s₀ ≤ i → i < s → time r (4 * i + 5) ≤ till → v ∈ (heardRun r (catchUp r) (lookAhead r) 0).up i 5 := fun v hv _ hi hs hz => stays h hi (by decide) (by omega) hz v hv

/-- What `Settling.pairs` asks, for one node. -/
@[expose] def Paired (K : Known (Spot r)) : Prop := ∀ b ∈ K.chains, ∀ p, justified b = some p → K.root ≤ p.2 →
  ∃ q, K.justified = some q ∧ (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2.block.root ≤ q.2.block.root)

private theorem paired_store (hc : Faithful r) {m : Moment r} (g : (reading r).IsStore m.fg) : Paired m.known := by
  rintro b ⟨A, hA, e, -⟩ p hp hroot
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [show b.block = (⟨A.root⟩ : Name r) from (Slots.Name.ext e).symm] at hq
  obtain ⟨h0, h⟩ := Reading.newest_pair (sound hc) g.reachable g.sub A hA q hq (open_le.1 hroot)
  exact ⟨onSpot (m.fg.hj, ⟨m.fg.J.root⟩), congrArg (Option.map onSpot) (ite_eq_left h0), h⟩

/-- **Nodes go by the newest pair** that they know of, when they act and when they sign. -/
theorem pairs (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) (t : Nat) : Paired (knows r v t) ∧ Paired ((votes r).knows v t) := by
  obtain ⟨_, g⟩ := good_any hc ho v t
  refine ⟨paired_store hc g.isStore, ?_⟩
  change Paired (knowing r v t)
  by_cases h : ∃ k j e ℓ, LooksAt r v t k j e ℓ
  · obtain ⟨k, j, e, ℓ, L⟩ := h
    obtain ⟨-, -, -, -, -, hy⟩ := call_event hc.exec L.entry
    have hk := (List.getElem?_eq_some_iff.1 L.event).1
    rw [knowing_eq hc L]
    exact fun b hb => paired_store (m := before r v k j) hc (isStore_before hc hk hy j) b hb.1
  · unfold knowing
    rw [dite_eq_right fun ⟨_, k, j, e, ℓ, L, _⟩ => h ⟨k, j, e, ℓ, L⟩]
    exact paired_store hc g.isStore

omit [Nonempty V] [Ordered r] in
set_option linter.unusedSectionVars false in
/-- Two slashable votes for finality conflict. -/
private theorem conflicts_of {x x' : (Model.protoOf (epbsFamily ep) r.1).Object} {y y' : Goldilocks.FG.Att (Model.pubOf r.1).n} (hx : x.msg = .data (.fg y)) (hx' : x'.msg = .data (.fg y')) (hs : Goldilocks.FG.slashable y y') :
    (Model.protoOf (epbsFamily ep) r.1).conflicts x x' = true := by
  obtain ⟨a, m, cs⟩ := x
  obtain ⟨a', m', cs'⟩ := x'
  obtain rfl : m = _ := hx
  obtain rfl : m' = _ := hx'
  exact decide_eq_true hs

omit [Nonempty V] [Ordered r] in
/-- **An honest validator signs no slashable pair**, on any two blocks that nodes had while they were honest. -/
theorem sign_safe (hc : Faithful r) {A B : Beacon (Fintype.card V)} (hA : A ∈ HonestBlocks r) (hB : B ∈ HonestBlocks r) {a b : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ A.fgPayload) (hb : b ∈ B.fgPayload) (hh : r.2.key a.val ∉ r.2.faultyAt r.2.horizon) : ¬ Goldilocks.FG.slashable a b := fun hs => by
  have rel : ∀ {A : Beacon (Fintype.card V)} {a : Goldilocks.FG.Att (Fintype.card V)}, A ∈ HonestBlocks r → a ∈ A.fgPayload → r.2.key a.val ∉ r.2.faultyAt r.2.horizon → ∃ j, ∃ x ∈ r.2.releasesAt j, x.msg = .data (.fg a) := by
    rintro A a ⟨w, i, t, hi, -, -, -, hA⟩ ha hu
    obtain ⟨-, -, -, -, -, -, l, -, -, x, -, hx, hm⟩ := att_from hc.exec hi hA ha fun l hl ev he _ _ =>
      fun hf => hu (r.2.faultyAt_mono ((show r.2.ExecutionValid from hc.exec).in_horizon ev (List.mem_of_getElem? he)).2 hf)
    exact ⟨l, x, hx, hm⟩
  obtain ⟨j, x, hx, hm⟩ := rel hA ha hh
  obtain ⟨j', x', hx', hm'⟩ := rel hB hb (by rw [← hs.1]; exact hh)
  exact Correct.releases_not_conflict r.2 hc.exec hx hx' (conflicts_of hm hm' hs)

end Consensus.Layers.Slots.EpbsRun
end
