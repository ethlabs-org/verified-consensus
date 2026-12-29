module
public import ConsensusLeanLayers.Slots.TodayRunAlways
import ConsensusLeanLayers.Check.Small
import ConsensusLeanLayers.Check.TodayCalls
import ConsensusLeanLayers.Finality.Glue
import ConsensusLeanLayers.Slots.TodayBlocks
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunHeads
import ConsensusLeanLayers.Slots.TodayRunKnown
import ConsensusLeanLayers.Slots.TodayRunLedger
import ConsensusLeanLayers.Slots.TodayRunShownHead
import ConsensusLeanLayers.Slots.TodayRunShownRead
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Rules
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What today's engine guarantees on every run: the proof

What an honest node knows of finality at a cut is what a node of the model knows (`known_at`). Its
root is the block of the final ledger.

* **Nested:** the output is the common part of the record that counts and of the head, and both
  extend the root (`shown_iff`).
* **Monotone:** taking a block never moves the root back (`TodayCalls.learn_ok`).
* **Accountable:** two roots that conflict were finalized on chains that the two readers have. By
  the finality level a third of the validators has offended on these chains (`accountable_on`), and
  the readers have seen all votes on them (`rules_att_in_view`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

private theorem learn_chains {V B : Type} [PartialOrder B] [OrderBot B] (x : TodayCalls.Text V B)
    (K : Framed.Known B) (b : B) : (TodayCalls.learn x K b).chains = insert b K.chains := by
  classical
  unfold TodayCalls.learn
  dsimp only
  split
  · rfl
  · exact (apply_ite Framed.Known.chains _ _ _).trans (ite_self _)

section
variable [Ordered S rho hn]

/-- **What a node knows at a cut**, in the words of the model, and that this only grows. -/
private theorem known_later (hc : Faithful S rho on) {v : V} {k : Nat}
    {K : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) K)
    (hs : TodayCalls.Sane (text S rho hn) K) {k' : Nat} (hk : k ≤ k') :
    ∃ K', SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k') K' ∧
      TodayCalls.Sane (text S rho hn) K' ∧ TodayCalls.Grows K K' := by
  induction k', hk using Nat.le_induction with
  | base => exact ⟨K, h, hs, .refl K⟩
  | succ k' _ ih =>
    obtain ⟨K', h1, h2, h3⟩ := ih
    by_cases ha : ∃ B, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k' B
    swap
    · exact ⟨K', known_quiet hc (fun B hB => ha ⟨B, hB⟩) h1, h2, h3⟩
    obtain ⟨B, hB⟩ := ha
    have h4 := known_learn hc hB h1
    have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
    have hh := (call_up S rho hn hv ⟨_, hB⟩).1
    have hle : ∀ j < k' + 1, (simTraceAt S rho hn).time j ≤ (simTraceAt S rho hn).time k' :=
      fun j hj => simTraceAt_time_mono S rho hn hc.valid (Nat.lt_succ_iff.1 hj)
    have below : ∀ a < (⟨B.root⟩ : Name S rho hn), a ∈ K'.chains := by
      intro a hlt
      obtain ⟨A, hA, e, -⟩ := (below_iff hc (simTraceAt_time_nonneg S rho hn hc.valid k') hle
        (mem_honest S rho hh) (accepted_tree S rho hn hv hh hB le_rfl).1).1 hlt.le
      have := (h4.chains a).2 ⟨A, hA, e⟩
      rw [learn_chains] at this
      exact this.resolve_left hlt.ne
    obtain ⟨h5, h6, -⟩ := TodayCalls.learn_ok (text S rho hn) h2 below
    exact ⟨_, h4, h5, h3.trans h6⟩

private theorem known_at (hc : Faithful S rho on) (v : V) (k : Nat) :
    ∃ K, SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) k) K ∧
      TodayCalls.Sane (text S rho hn) K :=
  let ⟨K, h1, h2, _⟩ := known_later hc (known_start 0 0 0 hc v)
    (TodayCalls.fine (r := run S rho hn 0 0 0 on) v 0).1.sane (Nat.zero_le k)
  ⟨K, h1, h2⟩

/-- **A user reads the final ledger at the root of the node.** -/
private theorem final_mono (hc : Faithful S rho on) {u v : V} {i j : Nat}
    (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : rho.point.HonestAt u (rho.cutTime i)) (hv : rho.point.HonestAt v (rho.cutTime j))
    {K K' : Framed.Known (Name S rho hn)}
    (h : SameKnown ((simTraceAt S rho hn).state (rho.ownKey u) (cutMap S rho hn i)) K)
    (h' : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn j)) K')
    (hle : K.root ≤ K'.root) :
    (reads rho).read .finalized u i <+: (reads rho).read .finalized v j := by
  have mem : ∀ {v i}, i ≤ rho.events.length → rho.point.HonestAt v (rho.cutTime i) →
      (Simulation.stateAt S rho hn v i).node.fg.F ∈
        (Simulation.stateAt S rho hn v i).node.fg.tree := fun {v i} hi hh => by
    obtain ⟨e, b, z, -⟩ := output_mem (hn := hn) hc hi hh
    have hr := reachable hc z b (mem_honest S rho hh)
    rw [← e] at hr
    exact (Store.cache_invariants _ _ _ _ hr).1
  rw [read_final (hn := hn), read_final (hn := hn)]
  refine ledger_mono hc hi hj hu hv (mem hi hu) (mem hj hv) ?_
  rw [simTraceAt_state_all S rho hn hc.valid u i hi, simTraceAt_state_all S rho hn hc.valid v j hj]
  exact h.root ▸ h'.root ▸ hle

/-- The final ledger is a prefix of the confirmed one. -/
private theorem final_nested (hn : 1 ≤ Fintype.card V) [Ordered S rho hn] (hc : Faithful S rho on) :
    (reads rho).Nested .finalized .confirmed := by
  intro v i hi hh
  obtain ⟨K, hK, -⟩ := known_at hc v (cutMap S rho hn i)
  obtain ⟨e, b, z, m⟩ := output_mem (hn := hn) hc hi hh
  have hs := sees hc z b (mem_honest S rho hh) hK
  have hr := reachable hc z b (mem_honest S rho hh)
  rw [read_final (hn := hn), read_eq (hn := hn)]
  refine ledger_mono hc hi hi hh hh (by
    rw [e]
    exact (Store.cache_invariants _ _ _ _ hr).1) m ?_
  have hF : (⟨(Simulation.stateAt S rho hn v i).node.fg.F.root⟩ : Name S rho hn) = K.root := by
    rw [e]
    exact hK.root.symm
  rw [hF, outputAt_eq]
  dsimp only
  rw [e]
  exact (shown_iff hs _).2 ⟨root_le_kept hs _, root_le_head hs _ _⟩

/-- An honest node takes nothing back from its final ledger. -/
private theorem final_monotone (hn : 1 ≤ Fintype.card V) [Ordered S rho hn]
    (hc : Faithful S rho on) :
    (reads rho).Monotone .finalized 0 := by
  intro v i j hi hij hj hh hh'
  obtain ⟨K, h1, h2⟩ := known_at hc v (cutMap S rho hn i)
  obtain ⟨K', h3, -, h4⟩ := known_later hc h1 h2 (cutMap_mono S rho hn hij)
  exact final_mono hc hi.1 hj.1 hh hh' h1 h3 h4.2

/-- A reader has seen all votes on the chains that its node knows. -/
private theorem seen_votes (hc : Faithful S rho on) {v : V} {i : Nat} (hi : i ≤ rho.events.length)
    (hh : rho.point.HonestAt v (rho.cutTime i)) {K : Framed.Known (Name S rho hn)}
    (hK : SameKnown ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)) K)
    (hs : TodayCalls.Sane (text S rho hn) K) {c : Name S rho hn} (hcK : c ∈ K.chains)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ onChain S rho hn c) : attObj a ∈ rho.ViewIdx v i := by
  obtain ⟨b, B, hb, ⟨hB, hBb⟩, ha⟩ := ha
  obtain ⟨-, h1, h0, -⟩ := output_mem (hn := hn) hc hi hh
  obtain ⟨A, hA, e⟩ := (hK.chains b).1 (hs.below c hcK b hb)
  obtain rfl := (coherent hc).1 (⟨_, _, _, h0, h1, mem_honest S rho hh, hA⟩ : A ∈ held S rho hn) hB
    (e.trans hBb.symm)
  exact rules_att_in_view S rho hn hc.valid (honest_start S rho hc.valid hh) hA ha

/-- **Two final ledgers that conflict convict a third of the validators.** -/
private theorem final_accountable (hc : Faithful S rho on) (hV : (text S rho hn).Valid) :
    Accountable (1 / 3) rho .finalized := by
  intro u v i j hi hj hu hv
  obtain ⟨K, k1, k2⟩ := known_at hc u (cutMap S rho hn i)
  obtain ⟨K', k3, k4⟩ := known_at hc v (cutMap S rho hn j)
  by_cases one : OneChain K.root K'.root
  · exact .inl (one.imp (final_mono hc hi.1 hj.1 hu hv k1 k3)
      (final_mono hc hj.1 hi.1 hv hu k3 k1))
  right
  -- both roots were finalized on chains that the readers have
  obtain ⟨b, hb, h, hf⟩ := k2.root.resolve_left fun e => one (.inl (e.le.trans bot_le))
  obtain ⟨b', hb', h', hf'⟩ := k4.root.resolve_left fun e => one (.inr (e.le.trans bot_le))
  have key := Finality.accountable_on Finality.conflictShows Finality.twoThirdsMeet hV.rules
    (A := K.chains ∪ K'.chains) (fun b hb a ha => hb.imp (k2.below b · a ha) (k4.below b · a ha))
    (.inl hb) (.inr hb') hf hf' one
  have seen : ∀ c ∈ K.chains ∪ K'.chains, ∀ a ∈ onChain S rho hn c,
      attObj a ∈ rho.ViewIdx u i ∪ rho.ViewIdx v j := fun c hcK a ha =>
    hcK.imp (seen_votes hc hi.1 hu k1 k2 · ha) (seen_votes hc hj.1 hv k3 k4 · ha)
  have h3 : Fintype.card V ≤
      3 * (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card := by
    rw [Nat.card_eq_fintype_card] at key
    refine key.trans (Nat.mul_le_mul_left 3 ?_)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x ⟨c, hcK, c', hcK', n, T, T', hne, ⟨a, ha, p, hp, e⟩, a', ha', e'⟩
    cases e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    refine attObj_convicts S rho (seen _ hcK _ ha) (seen _ hcK' _ ha')
      ⟨rho.key.injective e1, .inl ⟨p, by rw [hp]; exact List.mem_singleton_self _, e2.symm, ?_⟩⟩
    rintro e
    exact hne (e3 ▸ e ▸ rfl)
  have h3' : (Fintype.card V : ℚ) ≤ 3 * ((convicted rho.Slashable
      (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card : ℚ) := by exact_mod_cast h3
  rw [mul_one_div, div_le_iff₀ (by norm_num)]
  exact h3'.trans_eq (mul_comm _ _)

end

/-- **What today's engine guarantees on every clean run**, with either setting of optimistic
confirmation. -/
theorem engineAlways (hc : Clean S rho on) : EngineAlways rho := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ _ _ _ _ _ v => (hV.false v).elim, fun _ _ v => (hV.false v).elim,
      fun _ _ v => (hV.false v).elim⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨_, hval⟩ := blocksValid (hn := hn) hc
  replace hc := hc.toFaithful
  refine ⟨fun c₁ c₂ g₁ g₂ hr h₁ h₂ => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · cases c₁ <;> cases c₂ <;> cases h₁ <;> cases h₂ <;>
      first | exact final_nested hn hc | exact fun _ _ _ _ => List.prefix_rfl |
        exact absurd hr (by decide)
  · cases hg
    exact final_monotone hn hc
  · cases hg
    exact final_accountable hc hval

end Consensus.Layers.Slots.TodayRun

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Slots.TodayRun.engineAlways' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Slots.TodayRun.engineAlways
end
