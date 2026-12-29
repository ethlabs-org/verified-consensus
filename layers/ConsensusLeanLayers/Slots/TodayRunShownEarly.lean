module
public import ConsensusLeanLayers.Check.NodesTrim
public import ConsensusLeanLayers.Slots.TodayRunRecord
public import ConsensusLeanLayers.Slots.TodayRunShownRead
import ConsensusLeanLayers.Slots.TodayRunCalls
import ConsensusLeanLayers.Slots.TodayRunGood
import ConsensusLeanLayers.Slots.TodayRunRecoveryProof
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What today's node shows, with optimistic confirmation

As `TodayRunShownRead`, for nodes that confirm early. The output is the common part of the head and
of the record that counts. Today's record is that of the node here (`TodayRunRecord`), and today's
head has what the claims about nodes ask of a head (`head_leads`). So what `Check/NodesShown` says
of single reads holds of today's output (`Early.steady`, `Early.served`).

The claims about nodes need that the others are few in every slot. They are applied to the run with
only those others whose vote reaches somebody (`Check/NodesTrim`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Optimistic.Link

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn]
  {c W η : Time} {v u : V} {τ τ' : Time} {t j k i t' j' k' i' : Nat}

/-! ## One read -/

/-- **The run of nodes** that confirm early, with only those others whose vote reaches somebody. -/
noncomputable abbrev trimmed (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) :
    TodayCalls.Run (Optimistic.nodes S.k S.c (fun s => ↑((today S rho c W η).committee s))
      (text S rho hn)) :=
  trim (run S rho hn c W η true)

namespace Asks

variable (R : Asks S rho hn c W η v τ t j k i true) (hc : Faithful S rho true)
include R hc

/-- **Today's record counts as here.** -/
theorem kept_early : keptOf S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
    ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame =
      Optimistic.Link.kept (trimmed S rho hn c W η) v t i := by
  classical
  have hs := R.read.sees hc
  have hrec := record_at hc R.read
  have e : Optimistic.Link.kept (trimmed S rho hn c W η) =
      Optimistic.Link.kept (run S rho hn c W η true) := trim_kept
  rw [e]
  have hs' : Sees S rho hn _ ((run S rho hn c W η true).within v t i).known := hs
  change _ = orRoot ((run S rho hn c W η true).within v t i).known.chains
    ((run S rho hn c W η true).within v t i).known.root (memoAt S rho hn c W η v t i)
  rw [← hrec]
  unfold orRoot
  cases hl : AC.lookup ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame
      ((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed with
  | none =>
    unfold keptOf
    rw [hl, ite_eq_right]
    · exact hs'.root.symm
    · intro h
      obtain ⟨B, hB, e⟩ := (hs'.chains _).1 h
      exact AC.lookup_eq_none hl ⟨B, hB, e⟩
  | some D =>
    unfold keptOf
    rw [hl]
    obtain ⟨hD, e⟩ := AC.lookup_eq_some hl
    have e : (⟨D.root⟩ : Name S rho hn) =
        ⟨((simTraceAt S rho hn).state (rho.ownKey v) k).ac.latestConfirmed⟩ := Name.ext e
    rw [ite_eq_left (e ▸ (hs'.chains _).2 ⟨D, hD, rfl⟩)]
    exact e

/-- What the output is made of. -/
theorem tip_early (C : Name S rho hn) : C ≤ tip S rho hn v k τ ↔
    C ≤ Optimistic.Link.kept (trimmed S rho hn c W η) v t i ∧
      C ≤ headOf S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
        ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame τ := by
  rw [← R.kept_early hc]
  exact tip_le_iff hc R.read τ C

omit hc in
theorem reader_early : TodayCalls.Reader (trimmed S rho hn c W η) v t i j := trim_reader R.reader

/-- Today's head is one that the claims about nodes allow. -/
theorem leads_early (hV : (text S rho hn).Valid (counts S rho hn)) :
    TodayCalls.Leads (trimmed S rho hn c W η) v t i j
      (headOf S rho hn ((simTraceAt S rho hn).state (rho.ownKey v) k).ac
        ((simTraceAt S rho hn).state (rho.ownKey v) k).fg.toFrame τ) :=
  trim_leads (head_leads hc hV R.low R.high R.read R.reader.slot)

/-- A later cut is a later moment. -/
theorem later_early (hkk : k ≤ k') (R' : Asks S rho hn c W η v τ' t' j' k' i' true) :
    t < t' ∨ t' = t ∧ i ≤ i' := by
  rcases (R.step_le hc hkk R').lt_or_eq with h | rfl
  · exact .inl h
  · obtain ⟨l, hl⟩ := upToCut_prefix (S := S) (rho := rho) (hn := hn) (v := v) (T := t + 1) hkk
    refine .inr ⟨rfl, ?_⟩
    rw [R.read.calls, R'.read.calls, hl, List.length_append]
    omega

end Asks

/-! ## Two reads -/

/-- **What a run with optimistic confirmation gives** to all who ask in slot `p` or later. The
slots are good from `g` on, and the others are few from slot `lo` on. -/
structure Early (S : Setup) (rho : Run (compiled (goldilocks S)) E)
    (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (c W η : Time) (life g h p : Nat)
    (lo : Nat := 0) : Prop where
  clean : Faithful S rho true
  valid : (text S rho hn).Valid (counts S rho hn)
  sure : Optimistic.Link.Sure (trimmed S rho hn c W η) life g h lo
  near : h ≤ p ∧ g ≤ p
  /-- The slots up to the one that gives the head are settled. -/
  settled : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i true → ∀ n ≥ g, n ≤ j →
    (Oc (trimmed S rho hn c W η)).Settled life g n
  /-- What is shown comes from settled slots. -/
  source : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i true → p ≤ j →
    Source (trimmed S rho hn c W η) v t i j (tip S rho hn v k τ)

namespace Early

variable {life g h p lo : Nat} (H : Early S rho hn c W η life g h p lo)
include H

/-- **Outputs are on one chain and only grow.** -/
theorem steady : Steady S rho hn c W η p true where
  clean := H.clean
  compatible {v u τ τ' t j k i t' j' k' i'} R hj R' hj' := by
    have g0 := H.sure.rounds.near
    have s1 := H.settled R j (by have := H.near; omega) le_rfl
    have s2 := H.settled R' j' (by have := H.near; omega) le_rfl
    exact H.sure.rounds.kn_one s1 s2 (H.sure.source_known s1 R.reader.slot.2 (H.source R hj))
      (H.sure.source_known s2 R'.reader.slot.2 (H.source R' hj'))
  grows {v τ τ' t j k i t' j' k' i'} R hj hkk R' := by
    have g0 := H.sure.rounds.near
    have hl := R.later_early H.clean hkk R'
    have := R.reader.slot
    have := R'.reader.slot
    have := H.near
    exact (R'.tip_early H.clean _).2 (H.sure.grows (H.near.1.trans hj)
      (H.settled R j (by omega) le_rfl) R.reader_early ((R.tip_early H.clean _).1 le_rfl).1
        (H.source R hj) hl (H.settled R' j' (by omega) le_rfl) R'.reader_early
          (R'.leads_early H.clean H.valid))
  spreads {v u τ τ' t j k i t' j' k' i'} R hj R' h' := by
    have g0 := H.sure.rounds.near
    have h' : t / 4 + 1 < j' := h'
    have := R.reader.slot
    have := H.near
    exact (R'.tip_early H.clean _).2 (H.sure.spreads (H.settled R j (by omega) le_rfl)
      R.reader_early (H.source R hj) h' (H.settled R' j' (by omega) le_rfl) R'.reader_early
        (R'.leads_early H.clean H.valid))

/-- **All nodes show the blocks of leaders.** -/
theorem served : Served S rho hn c W η g true where
  clean := H.clean
  led {v τ t j k i} R n h1 h2 p Q hQ := by
    have h1 : g ≤ n := h1
    have hQ : (Oc (trimmed S rho hn c W η)).onlyLeader n p Q := by
      have e : (trimmed S rho hn c W η).paper = _ := trim_paper
      change (trimmed S rho hn c W η).paper.OnlyLeader n p Q
      rw [e]
      exact hQ
    exact (R.tip_early H.clean _).2 (H.sure.shows_led (H.settled R n h1 (by omega)) hQ h2
      (H.settled R j (by omega) le_rfl) R.reader_early (R.leads_early H.clean H.valid))

end Early

/-! ## From a good start -/

/-- **A run whose slots are all good** gives this from its start. -/
theorem early_start (hc : Faithful S rho true) (hV : (text S rho hn).Valid (counts S rho hn))
    (hf : (run S rho hn c W η true).Follows)
    (ha : Optimistic.Assumed (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) (finals S rho hn) (counts S rho hn))
    {honest : Nat → Set V} (hq : Optimistic.NodesBacked (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) honest (counts S rho hn))
    (few : ∀ s, 2 * (reached (run S rho hn c W η true) s).ncard <
      (↑((today S rho c W η).committee s) : Set V).ncard)
    (good : ∀ s, time E (4 * s + 2) ≤ rho.horizon →
      (outcomeOf true (run S rho hn c W η true)).good s) :
    Early S rho hn c W η S.k 0 0 0 := by
  have D := sure_start (params (E := E) S hn).two_le_k (params (E := E) S hn).two_le_c hV
    (trim_follows hf) (trim_assumed ha) (trim_backed hq) fun s _ => few s
  have st : ∀ {v τ t j k i}, Asks S rho hn c W η v τ t j k i true → ∀ n, n ≤ j →
      (Oc (trimmed S rho hn c W η)).Settled S.k 0 n := fun R n hn' =>
    ⟨fun i _ hi => trim_good (good i (((time_le (by
      have := R.reader.slot
      omega)).trans R.low).trans R.reached)), Nat.zero_le _, .inl rfl⟩
  exact ⟨hc, hV, D, ⟨le_rfl, le_rfl⟩, fun R n _ => st R n, fun R _ => D.source_of (st R _ le_rfl)
    R.reader.slot.2 ((R.tip_early hc _).1 le_rfl).1 fun _ s hs _ => st R s hs⟩

end Consensus.Layers.Slots.TodayRun
end
