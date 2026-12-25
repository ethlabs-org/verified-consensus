module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

/-! # Lock slots at the proposer's read

The A1.1 proposer reads its AC state at the proposal duty (`proposalRead`): after the clock and the
slot-start tick duty. The outbox is empty at the cut and the AC tick at a slot start does nothing,
so that duty sends only queued forwards, whose records change neither the held blocks nor the locks.
So the read has the held blocks and the locks of the cut, and the lock-slot bound of the cut holds
at the read. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The AC tick at the first instant of a slot does nothing. -/
theorem tick_slotStart (A : State sp.n) (Φ : Frame sp.n) {t : Time} (self : Fin sp.n)
    (ht : t = sp.ts (sp.slot t)) : tick sp A Φ t self = (A, []) :=
  Family.tick_slotStart A Φ self ht.symm

end AC

namespace Family

open Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The first instant of slot `s + 1` is in slot `s + 1`. -/
theorem slot_slotStart (L : Local ep p) (s : Nat) :
    (params L).slot (4 * p.ΔAC * (s + 1 : Nat)) = s + 1 := by
  refine le_antisymm (slot_le_of_lt L ?_) ?_
  · have h4 : (0 : Int) < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
    exact Int.mul_lt_mul_of_pos_left (by push_cast; omega) h4
  · refine Nat.le_findGreatest ?_ (le_refl _)
    have h4 : (1 : Int) ≤ 4 * p.ΔAC :=
      (Int.add_one_le_iff.mpr p.ΔAC_pos).trans (le_mul_of_one_le_left p.ΔAC_pos.le (by decide))
    have hs : ((s + 1 : Nat) : Int) ≤ 4 * p.ΔAC * (s + 1 : Nat) :=
      le_mul_of_one_le_left (by positivity) h4
    exact_mod_cast (Int.toNat_le_toNat hs).trans_eq' (by simp)

/-- Recording an own forwarding wrapper at a tick keeps the node: admission skips the wrapper. -/
private theorem recordOwn_forwarding_node {L : Local ep p} (ha : L.atTick = true) {o : Object p.n}
    (hw : Forwarding o) (ds : List (Item p.n × Nat)) :
    (recordOwn L o ds).node = L.node ∧ (recordOwn L o ds).atTick = true := by
  have hi : ∀ i, o.msg ≠ .item i := by
    obtain ⟨_, h | ⟨_, h⟩⟩ := hw <;> rw [h] <;> exact fun _ h => nomatch h
  rw [recordOwn_of_atTick ha, noteProposals_of_not_item L o ds hi, ingest_of_forwarding L ds hw]
  exact ⟨(release_fields L).2.1, (release_fields L).2.2.2.trans ha⟩

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The proposer's read has the held blocks and the locks of the cut before its event.** -/
theorem proposalRead_fg_locks (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat)) :
    (proposalRead ep r i v t).node.fg = (Reads.atCut r v i).node.fg ∧
      (proposalRead ep r i v t).node.ac.locks = (Reads.atCut r v i).node.ac.locks := by
  let nd := r.2.stateBefore i v
  let P : Local ep (pubOf r.1) :=
    (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hout : P.outbox = [] := outbox_nil_atCut r hv v i
  have hts : t = (params P).ts ((params P).slot t) := by
    rw [show (params P).slot t = s + 1 from ht ▸ slot_slotStart P s]; exact ht
  have hem : (epbsAC (params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t .tick =
      (eraseState P.node.ac, []) := AC.tick_slotStart _ _ _ hts
  let Q (L : Local ep (pubOf r.1)) : Prop :=
    (L.node.fg = nd.st.node.fg ∧ L.node.ac.locks = nd.st.node.ac.locks) ∧ L.atTick = true
  have hact : Q (act P (.tick t)).1 := ⟨⟨rfl, congrArg (fun x => x.1.locks) hem⟩, rfl⟩
  suffices h : Q (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st from h.1
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  split
  swap
  · exact ⟨⟨rfl, rfl⟩, rfl⟩
  refine releaseAll_invariant Q _ _ ⟨(act P (.tick t)).1, nd.seen⟩ _ (fun L o ds ho hL => ?_) hact
  obtain ⟨m, cs, hc, -, -, rfl⟩ := r.2.mem_signedMsgs.mp (mem_releaseAll ho)
  obtain ⟨f, -, hf⟩ : ∃ f ∈ _, forwardCandidate f = (m, cs) := by
    refine List.mem_map.mp ((List.mem_append.mp hc).resolve_left fun hc => ?_)
    change _ ∈ P.outbox ++ _ at hc
    simp only [hout, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
    change _ ∈ List.map _ ((epbsAC (params P)).step P.key P.node.ac
      (Goldilocks.Node.frame P.node) t .tick).2 at hc
    rw [hem] at hc
    cases hc
  have hw := forwardCandidate_msg f
  rw [hf] at hw
  obtain ⟨hn, ha⟩ := recordOwn_forwarding_node hL.2 (o := .mk _ m cs) hw ds
  exact ⟨hn ▸ hL.1, ha⟩

/-- **The lock-slot bound at the A1.1 proposer read.** At node `v`'s tick at the start of slot
`s + 1`, the state the proposal duty reads (after the clock, the slot-start tick and the recording
of the carried outbox) holds blocks of slot at most `s` and locks of slot at most `s` whose refined
targets are named by held blocks of slot below `s`, together with the node chain. -/
theorem lockSlot_proposalRead (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    AC.LockSlot (sp := params (proposalRead ep r i v t)) s (proposalRead ep r i v t).node ∧
      AC.NodeChain (sp := params (proposalRead ep r i v t)) (proposalRead ep r i v t).node := by
  obtain ⟨hf, hl⟩ := proposalRead_fg_locks r hv (v := v) (i := i) ht
  exact ⟨AC.lockSlot_keep (lockSlot_before_slotStart r hv ht he) (congrArg _ hf) hl,
    AC.nodeChain_keep (nodeChain_atCut r v i) hf hl⟩

end Run

end Family

end Consensus.EpbsGoldilocks

end
