module
public import ConsensusLeanLayers.Slots.EpbsRunObligations
public import ConsensusLeanLayers.Slots.EpbsProposing
public import ConsensusLeanLayers.Slots.EpbsReporting
public import ConsensusLeanLayers.Slots.EpbsProg
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsKnows
import ConsensusLeanLayers.Slots.EpbsLockChain
import ConsensusLeanLayers.Slots.EpbsWrites
import ConsensusLeanLayers.Slots.NamesProof

public section

/-! # A run of today's ePBS engine is a run of the paper level

`engineRuns_of` puts the clauses of `EngineRuns` together, from facts about locks. `EpbsEngine` puts
these in. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

section Parts
variable (r) [Ordered r] (c W η : Time)

/-- The protocol of the level, for this run. -/
noncomputable abbrev level : Parts V (Spot r) :=
  TodayEpbsQuick.protocol slot Slots.Name.root ep.k ep.c (committee r c W η) (limitsAt r) (run r c W η) (mail r) (quick r)

/-- What binds a member of the payload committee. -/
noncomputable abbrev bindsMember : V → Nat → Look V (Spot r) → Set (Spot r) :=
  TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) (limitsAt r) (level r c W η).ballot (run r c W η) (quick r)
end Parts

omit [Nonempty V] in
theorem honest_nonempty (h : 3 * (honest r)ᶜ.ncard < 2 * Nat.card V) : (honest r).Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.1 hn, Set.compl_empty, Set.ncard_univ] at h
  omega

/-- **In slot 0 all vote for genesis**: there is no other block of this slot. -/
theorem votes_start [Ordered r] (hc : Faithful r) (ho : (honest r).Nonempty) (c W η : Time) (hW : 4 * r.1.ΔAC ≤ W) {v : V} (hv : v ∈ (run r c W η).voters 0) : (run r c W η).vote 0 v = ⊥ := by
  obtain ⟨k, y, hcast, hs⟩ := voter_cast hc c W η hW hv
  have hy : (epbsToday r c W η).vote y.slot v = y.target := released_head hc.exec hcast
  have hfit := cast_fits hc hcast
  rw [hs] at hfit hy
  change target r 0 ((epbsToday r c W η).vote 0 v) = _
  rw [hy, target_fits hfit]
  obtain ⟨A, hA, e, h0, hp⟩ := hfit
  have h0 : A.slot = 0 := Nat.le_zero.1 h0
  refine Place.ext ?_ (by change payload y.target.status = .open; rw [hp h0]; rfl)
  change (⟨y.target.root⟩ : Name r) = ⊥
  by_contra hne
  have h := slot_mono hc ho (bot_lt_iff_ne_bot.2 hne)
  rw [slot_eq hc (a := (⟨y.target.root⟩ : Name r)) ⟨hA, e⟩, h0] at h
  exact absurd h (Nat.not_lt_zero _)

section Run
variable [Ordered r] {c W η : Time}

/-- **The chain follows the rules**, given that today's locks and those of the level start each walk at the same place. -/
theorem follows (hc : Faithful r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (voter : ∀ v s t A x y k, v ∈ (run r c W η).up s 5 → CastAt r v s t A x y k → let Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame
      ∃ X, IsGreatest (insert (limitsAt r v (4 * s + 5)).root ((level r c W η).binds (run r c W η) v s ((run r c W η).view (level r c W η).ballot v s))) X ∧
        nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) A Φ t (AC.views (params r) A Φ t false) s) Φ t)
    (proposer : ∀ v s, v ∈ (run r c W η).up s 4 → let m := atTick r v (4 * (s + 1))
      let Φ := m.fg.toFrame
      let t := time r (4 * (s + 1))
      ∃ X, IsGreatest (insert (limitsAt r v (4 * s + 4)).root ((level r c W η).binds (run r c W η) v s ((run r c W η).look v s 4 (4 * s + 4)))) X ∧
        nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) m.ac Φ t (AC.views (params r) m.ac Φ t true) s) Φ t) :
    (run r c W η).Follows (level r c W η) where
  tree := TodayEpbs.tree (Reading.tree (sound hc))
  start v hv := votes_start hc ho c W η hW hv
  genuine := seen_genuine c W η hc hW hη
  before s d d' h := up_mono c W η hc.exec s h
  keeps s d' h6 v hu d hd := (seen_keeps c W η hc.exec h6 hu hd).1
  stores v t t' h := stores hc v h
  roots _ _ := rfl
  climbs v t t' h := climbs hc ho v h
  joined s := voter_up c W η hc hW s
  results s v hu C := results c W η hc hu C
  asleep s v hu := asleep c W η hc.exec hu
  onParent s v Q hQ := (onParent c W η hc ho s v Q hQ).imp_left CovBy.lt
  votes s v hv := by
    obtain ⟨t, A, x, y, k, C⟩ := cast_at hc c W η hW hv
    obtain ⟨X, hX, start⟩ := voter v s t A x y k (voter_up c W η hc hW s hv) C
    obtain ⟨H, h1, h2, h3, -⟩ := voter_votes c W η hc ho hW hv C hX start
    have hd : forHead (limitsAt r) (domain (run r c W η)) v s (4 * s + 5) = (limitsAt r v (4 * s + 5)).inside (domain (run r c W η) v s) := ite_eq_left rfl
    refine ⟨H, ?_, ?_, h3⟩
    · change (guide slot Slots.Name.root (TodayEpbs.ready (run r c W η) (mail r)) v (forHead (limitsAt r) (domain (run r c W η)) v s (4 * s + 5)).cross
        (forHead (limitsAt r) (domain (run r c W η)) v s (4 * s + 5)).stop s _).IsEnd (insert (forHead (limitsAt r) (domain (run r c W η)) v s (4 * s + 5)).root _) H
      rw [hd]
      exact h1
    · have e : (run r c W η).open (level r c W η) v s = {Q ∈ (run r c W η).received (s + 1) v | Q.block ∈ ((limitsAt r v (4 * s + 5)).inside (domain (run r c W η) v s)).cross} := by
        rw [← hd]
        rfl
      rw [e]
      exact h2
  proposes s p Q hQ := by
    obtain ⟨h1, h2, h3, h4⟩ := proposer_builds c W η hc ho hQ
    obtain ⟨X, hX, start⟩ := proposer p s h1
    refine ⟨h1, h2, h3, Q.parent, ?_, rfl⟩
    rw [← h3] at hX
    have h := h4 _ X hX start
    have hd : forHead (limitsAt r) (domain (run r c W η)) p s (4 * s + 4) = limitsAt r p (4 * s + 4) := ite_eq_right (by omega)
    have ht : Q.votes.time = 4 * s + 4 := by rw [h3]; rfl
    change (guide slot Slots.Name.root (TodayEpbs.ready (run r c W η) (mail r)) p (forHead (limitsAt r) (domain (run r c W η)) p s Q.votes.time).cross
      (forHead (limitsAt r) (domain (run r c W η)) p s Q.votes.time).stop s Q.votes).IsEnd (insert (forHead (limitsAt r) (domain (run r c W η)) p s Q.votes.time).root _) Q.parent
    rw [ht, hd]
    exact h

/-- A vote behind an early confirmation fits its slot. -/
theorem quick_fits (hc : Faithful r) (ho : (honest r).Nonempty) (v : V) (s : Nat) : ∀ w ∈ (quick r).all v s, ∀ x X, (x, X) ∈ w.votes.all → (∃ u t, X ∈ (run r c W η).has u t) → X.Fits slot s := by
  rintro w hw x X hX ⟨u, t, A, hA, e, -⟩
  obtain ⟨d, k, m, z, -, -, -, -, -, -, rfl⟩ := quick_facts hw
  obtain ⟨y, t', -, -, -, e'⟩ := hX
  obtain rfl := (Prod.mk.inj e').2
  obtain ⟨_, h⟩ := good_any hc ho u t
  exact fits_of hc (h.honest hA) e

/-- **The rules for early confirmations hold**, given that a block is confirmed early when it has to be. -/
theorem quick_rule (hc : Faithful r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η)
    (must : ∀ v s, v ∈ (run r c W η).awake s → v ∈ (run r c W η).up (s + 1) 2 → ∀ C, (limitsAt r v (4 * (s + 1) + 2)).root ≤ C →
      ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)) C →
        (∀ M ∈ (first r c W η v s).all, OneChain C M.block) → (∀ w ∈ (quick r).all v (s + 1), OneChain C w.block) → ∃ w ∈ (quick r).all v (s + 1), C ≤ w.block) :
    (quick r).Rule (lockRule r c W η) (limitsAt r) (TodayEpbsQuick.fresh ep.k ep.c) (fun _ A => A.ncard) (committee r c W η) (level r c W η).ballot (run r c W η) where
  members := in_committee c W η
  direct s v Q hQ := (onParent c W η hc ho s v Q hQ).1
  start := quick_start
  genuine := quick_genuine hc c W η hW hη
  own _ _ _ hu := quick_own hc c W η hu
  may := quick_may hc c W η
  must := must
  order := quick_order hc c W η hW hη
end Run

/-- **A run of today's ePBS engine is a run of the level**, given these facts about locks. -/
theorem engineRuns_of
    (voter : ∀ [Ordered r] (c W η : Time), Faithful r → ∀ v s t A x y k, v ∈ (run r c W η).up s 5 → CastAt r v s t A x y k → let Φ := (EpbsRun.at r v (4 * s + 5)).fg.toFrame
      ∃ X, IsGreatest (insert (limitsAt r v (4 * s + 5)).root ((level r c W η).binds (run r c W η) v s ((run r c W η).view (level r c W η).ballot v s))) X ∧
        nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) A Φ t (AC.views (params r) A Φ t false) s) Φ t)
    (proposer : ∀ [Ordered r] (c W η : Time), Faithful r → ∀ v s, v ∈ (run r c W η).up s 4 → let m := atTick r v (4 * (s + 1))
      let Φ := m.fg.toFrame
      let t := time r (4 * (s + 1))
      ∃ X, IsGreatest (insert (limitsAt r v (4 * s + 4)).root ((level r c W η).binds (run r c W η) v s ((run r c W η).look v s 4 (4 * s + 4)))) X ∧
        nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) m.ac Φ t (AC.views (params r) m.ac Φ t true) s) Φ t)
    (member : ∀ [Ordered r] (c W η : Time), Faithful r → ∀ v s, v ∈ (members r c W η).honest (s + 1) → let m := atTick r v (4 * s + 6)
      let Φ := m.fg.toFrame
      let t := time r (4 * s + 6)
      ∀ i, let U := AC.regular (params r) { m.ac with input := i } Φ t s
        ∃ X, IsGreatest (insert (limitsAt r v (4 * (s + 1) + 2)).root (bindsMember r c W η v (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)))) X ∧
          nodeOfSpot X = AC.anchor (params r) (AC.unlock (params r) U Φ t (U.headView Φ (s + 1) ⊤) (s + 1)) Φ t)
    (must : ∀ [Ordered r] (c W η : Time), Faithful r → ∀ v s, v ∈ (run r c W η).awake s → v ∈ (run r c W η).up (s + 1) 2 → ∀ C, (limitsAt r v (4 * (s + 1) + 2)).root ≤ C →
      ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) ((run r c W η).look v (s + 1) 2 (4 * (s + 1) + 2)) C →
        (∀ M ∈ (first r c W η v s).all, OneChain C M.block) → (∀ w ∈ (quick r).all v (s + 1), OneChain C w.block) → ∃ w ∈ (quick r).all v (s + 1), C ≤ w.block)
    (signed : ∀ [Ordered r] (c W η : Time), Faithful r → (honest r).Nonempty → ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).leaving b →
      ∃ t' < t, ∃ w, (quick r).signs (level r c W η) (run r c W η) w t' T ∨ T ≤ (knows r w t').root)
    (timed : ∀ [Ordered r] (c W η : Time), Clean r → (honest r).Nonempty →
      Optimistic.Timed (committee r c W η) (level r c W η) (quick r) (run r c W η) (record r) justified (knows r) (honest r)) :
    EngineRuns r := by
  intro c W η hc hW hη hn
  have hc' := hc.toFaithful
  have := ordered hc'
  have ho := honest_nonempty hn
  refine ⟨this, ⟨?_, quick_rule hc' ho hW hη (must c W η hc'), timed c W η hc ho, quick_fits hc' ho⟩, ⟨member_up c W η hc', fun s v hv => ?_, payloads_genuine c W η hc' hW⟩,
    fun s => (committee_card hc'.exec c W η s).symm⟩
  · exact
      { ranks := fun a b h => Slots.Name.ext h
        chain := follows hc' ho hW hη (voter c W η hc') (proposer c W η hc')
        placed := placed c W η hc' ho
        keeps := fun s d' h5 v hu d hd => (seen_keeps c W η hc'.exec (h5.trans (by omega)) hu hd).2
        finality := finality_rules hc
        tied := tied_of c W η hc ho (signed c W η hc' ho)
        enough := hn }
  · exact member_reports c W η hc' ho hv _ (member c W η hc' v s hv)

end Consensus.Layers.Slots.EpbsRun
end
