module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress

/-! # Honest HEAD targets are presented walk heads

`tryHead` (Spec/AC.lean) emits `present x`, where `x` is the walk head `H` when every FULL edge
below `H` is sampled before the slot's deadline, and otherwise the deepest such ancestor (or the
floor). `HonestHeadPresented` states that the fallback never fires: for every honest emitted HEAD
there is a state `A` on which `tryHead` emits the ballot, whose walk head `H` is ready in that
sense, and the ballot targets `present H`. `HonestHeadWalkHead` adds, for casts in a
fixed-viability window, that `H`'s beacon is a viable head of the cast frame or has a viable
current-slot child. Both assume a run healthy from `g`, with `g` before the cast's previous slot
(the deadline cast is then the tick's, `deadline_cast_is_tick`). Both are named inputs here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

namespace AC

open Classical in
/-- **An emitted EMPTY HEAD is in its walk's recorded domain or is the walk's anchor**: an EMPTY
target is the walk head (a deepest ready retreat strictly below the head is not EMPTY,
`deepest_ready_not_empty`), and an EMPTY walk head is in the recorded domain or is the walk's
start node (`walk_head_emptyOk`). -/
theorem tryHead_empty_emptyOk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {e : Em sp} {v : HeadVote sp.n}
    (hF : Φ.F ∈ Φ.tree) (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v)
    (hs : v.target.status = .empty) :
    ∃ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) ∧
      (d v.target ∨ a = v.target) := by
  have hH : v.target = (walk sp A Φ t false).2.1 := by
    unfold tryHead at he
    dsimp only at he
    split at he
    · simp at he
    generalize hw : walk sp A Φ t false = w at he ⊢
    obtain ⟨U, H, d⟩ := w
    dsimp only at he ⊢
    split at he
    · simp at he
    split at he
    · simp at he
    obtain rfl := List.mem_singleton.mp he
    rw [← congrArg Ballot.target (Message.head.inj hv)] at hs ⊢
    dsimp only at hs ⊢
    split
    · rfl
    rename_i hnr
    split at hs
    · contradiction
    unfold Option.getD at hs ⊢
    split at hs
    · rename_i m hD
      exact deepest_ready_not_empty hTree hRoot hD hs
    · cases hs
  obtain ⟨a, d, hq, hd⟩ := walk_head_emptyOk hF (hH ▸ hs)
  refine ⟨a, d, hq, ?_⟩
  have hx : v.target = ⟨(walk sp A Φ t false).2.1.root, .empty⟩ := by
    rw [← hH, ← hs]
  rw [hx]
  exact hd

end AC

variable {r : (epbsSystem ep V).Run}

/-- **An honest EMPTY HEAD ballot is in its cast tally's recorded domain or is the tally's walk
anchor** (run level of `AC.tryHead_empty_emptyOk`). -/
theorem emitted_empty_emptyOk (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hs : a.target.status = .empty) :
    ∃ aq dq, q.walkDomain = some (aq, dq) ∧ (dq a.target ∨ aq = a.target) := by
  obtain ⟨A, -, -, -, -, -, hinj, hW, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  obtain ⟨st, hr, -, hf, -⟩ := Family.castStore_in_cut hq hqa
  have hTree : q.frame.tree.Finite := hf ▸ AC.erase_finite hr
  obtain ⟨aq, dq, hb, hd⟩ :=
    AC.tryHead_empty_emptyOk (cast_frame_F_mem r hv hq hqa) hTree hinj hem hm hs
  rw [hW] at hb
  exact ⟨aq, dq, by simpa using hb, hd⟩

end Consensus.EpbsGoldilocks

end
