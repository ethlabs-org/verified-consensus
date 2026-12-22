module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeenKnown
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A ready proposer proposes its mempool

At the start of a positive slot, a proposer ready then ticks, has joined (its last
restart is more than a catch-up before), and releases an item. The released beacon
carries the mempool read by that tick's clock: no handler before the proposal duty
rewrites the AC input. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

section Input

variable {ep : EpbsParams} {p : Model.Public}

private theorem input_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).input = A.input := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try rfl) <;> simp only [AC.record] <;> split <;> rfl

private theorem input_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.input = A.input := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [input_optimistic]
  unfold AC.receive
  rfl

private theorem input_message (L : Family.Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.input = L.node.ac.input := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.input = _
  rw (config := {transparency := .default}) [input_tryHead, input_optimistic]
  cases m <;> simp only [AC.receive] <;> (first | rfl | split <;> rfl)

private theorem input_block (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.input = L.node.ac.input := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.input = _
  rw (config := {transparency := .default}) [input_tryHead, input_optimistic]
  split <;> rfl

private theorem input_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.input = A.input := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).input = A.input := by
    unfold AC.regular
    dsimp only
    split <;> (try rfl)
    split <;> (try rfl)
    unfold AC.record
    split <;> rfl
  unfold AC.tick
  dsimp only
  split <;> try rfl
  split
  · exact input_tryHead ..
  split <;> try rfl
  split <;> dsimp only [AC.receive] <;> split <;> first | rfl | exact hr _

private def localInput (L : Family.Local ep p) : Nat := L.node.ac.input

set_option backward.isDefEq.respectTransparency false in
private theorem input_ingest (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localInput (Family.ingest L o ds) = localInput L := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next =>
    split
    · exact input_message ..
    · rfl
  next => split <;> rfl
  next => rfl
  next =>
    rename_i i _
    split
    next =>
      rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let W : Family.Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        generalize hU :
          Family.publish W (some o) (Goldilocks.Node.onBlock W.key W.node W.time B) = U
        have he : localInput U = localInput L := by
          rw [← hU]
          exact input_block W B
        split <;> exact he
      · rfl
    next => rfl

private theorem input_release (L : Family.Local ep p) :
    localInput (Family.release L) = localInput L := by
  simp only [Family.release]
  split <;> rfl

private theorem input_retry (L : Family.Local ep p) (k : Nat) :
    localInput (Family.retry k L) = localInput L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, input_release, input_ingest]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem input_recordOwn (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.recordOwn L o ds).node.ac.input = L.node.ac.input := by
  change localInput _ = localInput L
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  let U := Family.retry (if L.atTick then 0 else R.pending.length) R
  have hR : localInput U = localInput L := by
    unfold U
    rw [input_retry, input_release, input_ingest]
    rfl
  simp only [Family.recordOwn]
  exact hR

private theorem input_act_tick (L : Family.Local ep p) (t : Time) :
    (Family.act L (.tick t)).1.node.ac.input = L.node.ac.input :=
  input_tick (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) t L.key

end Input

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

theorem Proposed.evtTime_eq {i : Nat} {B : Beacon (Fintype.card V)} (h : Proposed ep r i B) :
    evtTime r i = 4 * r.1.ΔAC * B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

private theorem slot_at_start (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) (s : Nat) :
    (clock ep p hn).slot (4 * p.ΔAC * s) = s := by
  change Nat.findGreatest (fun j => 4 * p.ΔAC * j ≤ 4 * p.ΔAC * s)
    (4 * p.ΔAC * (s : Int)).toNat = s
  have hpos : 0 < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_rfl, fun j hj _ h => ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4 * p.ΔAC from hpos)
      (Int.natCast_nonneg s)
    exact (Int.le_toNat (Int.mul_nonneg hpos.le (Int.natCast_nonneg s))).2 (by simpa using h)
  · exact (Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hj) hpos).not_ge h

omit [DecidableEq V] in
private theorem duties_at_slot (E : Env V) (s : Nat) (hs : 0 < s) :
    (protoOf (epbsFamily ep) E).duties (4 * E.ΔAC * s) =
      [.tick (4 * E.ΔAC * s), .propose s, .receive (4 * E.ΔAC * s), .release, .attest,
        .retry] := by
  have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
  have ht := Int.mul_pos hΔ (show 0 < (s : Int) by omega)
  have h₂ : (0 : Int) ≠ 2 * E.ΔAC := ne_of_lt (Int.mul_pos (by decide) E.ΔAC_pos)
  change [.tick (4 * E.ΔAC * s)] ++
      (if 4 * E.ΔAC * s > 0 ∧ (4 * E.ΔAC * s) % (4 * E.ΔAC) = 0 then
        [Duty.propose ((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat] else []) ++
      (if (4 * E.ΔAC * s) % (4 * E.ΔAC) = 2 * E.ΔAC then
        [Duty.offer (((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat + 1)] else []) ++ _ = _
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hΔ.ne', ht, h₂]
  rfl

/-- **A ready proposer proposes at its slot start**, with its mempool as input. -/
theorem ready_proposer_proposes (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.proposer s))
    (hready : ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * s)) :
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s ∧
      B.input = Blocks.encodeTxs (Model.mempool r.2.inbox (r.2.key k) (4 * r.1.ΔAC * s)) := by
  -- STUB M3
  sorry

end Consensus.EpbsGoldilocks

end
