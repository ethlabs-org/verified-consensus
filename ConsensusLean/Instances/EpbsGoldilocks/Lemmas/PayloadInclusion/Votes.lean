module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Member
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OwnEmission
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot

public section

/-! # Ready payload committee members vote YES for an honest block whose payload is out

Two delays into the slot of an honest block `B`, a ready committee member's walk ends at `B`
(`ptc_head_eq`), and it holds the payload that was sent by `t_s + Δ` (`envelope_by_update`). It has
not voted in the slot before (`sampledSlot_ne`), so its tick emits the YES ballot
(`ready_member_votes_yes`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-! ### The member has not voted in the slot before -/

section Sampled

variable {sp : ACParams}

theorem step_sampledSlot (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    ((epbsAC sp).step self A Ψ t c).1.sampledSlot = A.sampledSlot ∨
      (c = .tick ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
        ((epbsAC sp).step self A Ψ t c).1.sampledSlot = sp.slot t) := by
  classical
  have hreceive (U : State sp.n) (m : Message sp.n) :
      (AC.receive sp U t m).sampledSlot = U.sampledSlot := by
    cases m <;> simp only [AC.receive] <;> (try split) <;> rfl
  have hopt (U : State sp.n) (Φ : Frame sp.n) :
      (AC.optimistic sp U Φ t).sampledSlot = U.sampledSlot := by
    unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> rfl
  have hhead (U : State sp.n) (Φ : Frame sp.n) :
      (AC.tryHead sp U Φ t self).1.sampledSlot = U.sampledSlot := by
    unfold AC.tryHead
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rw [hopt, hreceive]
    rfl
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.sampledSlot = A.sampledSlot ∨ _ ∧ _ ∧
      (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.sampledSlot = _
    unfold AC.tick
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact Or.inl (hhead _ _)
    split
    · rename_i ht
      have hU : (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).sampledSlot =
            A.sampledSlot := by
        split
        · rfl
        · exact (AC.regular_keeps _).2.2.2.2.2
      generalize (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · exact Or.inr ⟨rfl, ht, rfl⟩
      · exact Or.inl hU
    · exact Or.inl rfl
  | proposal =>
    refine Or.inl ?_
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.sampledSlot = A.sampledSlot
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => exact Or.inl rfl
  | restart => exact Or.inl rfl
  | message m => exact Or.inl ((hhead _ _).trans ((hopt _ _).trans (hreceive _ _)))
  | block B =>
    refine Or.inl ((hhead _ _).trans ((hopt _ _).trans ?_))
    split <;> rfl

open Family in
theorem sampledSlot_step {p : Model.Public} (s : Nat) (T : Time) (ok : Wire.Object p.n → Prop)
    (hT : ∀ (L : Local ep p) t, (params L).slot t = s →
      t = (params L).ts ((params L).slot t) + 2 * (params L).Δ → t = T) :
    NodeStepOn ok (fun t => t ≠ T) (fun L : Local ep p => L.node.ac.sampledSlot ≠ s) := by
  have call : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (t : Time)
      (c : (epbsAC (params L)).Call), nd.ac.sampledSlot ≠ s → t ≠ T →
      (Goldilocks.Node.acCall L.key nd t c).1.ac.sampledSlot ≠ s := by
    intro L nd t c h ht
    rcases step_sampledSlot (sp := params L) nd.ac (Goldilocks.Node.frame nd) t L.key c with
      h' | ⟨-, h1, h'⟩
    · exact fun he => h (h'.symm.trans he)
    · exact fun he => ht (hT L t (by exact_mod_cast h'.symm.trans he) h1)
  refine ⟨fun L U _ _ hq _ hn => by rw [hn]; exact hq, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => call L L.node L.time (.message m) hq hG,
    fun L B' _ _ hq hG _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => call L L.node t .tick hq hG⟩
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    rw [ha]; exact hq
  · rcases Compat.onBlock_ac L.key L.node L.time B' with h | ⟨fg', h⟩
    · change (Goldilocks.Node.onBlock L.key L.node L.time B').1.ac.sampledSlot ≠ s
      rw [h]; exact hq
    · change (Goldilocks.Node.onBlock L.key L.node L.time B').1.ac.sampledSlot ≠ s
      rw [h]; exact call L { L.node with fg := fg' } L.time (.block B') hq hG

/-- **The tick two delays into a slot emits the member's payload ballot** for the beacon at which
the payload walk ends, after the regular update of the previous slot. -/
theorem tick_ptc {A : State sp.n} {Φ : Frame sp.n} {t : Time} (self : Fin sp.n) {m : Nat}
    (hj : AC.joined sp A t) (hs : sp.slot t = m + 1) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (hmay : A.mayPtc (m + 1)) (hsamp : A.sampledSlot ≠ ((m + 1 : Nat) : Int)) :
    let U := AC.regular sp A Φ t m
    ∃ em ∈ (AC.tick sp A Φ t self).2, em.msg = Message.ptc (payloadBallot self (m + 1)
      (AC.walk sp U Φ t false true).2.2.head U.holds U.sampled id) := by
  classical
  intro U
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hne : t ≠ sp.ts (sp.slot t) + sp.Δ := fun h => by linarith
  have hk := AC.regular_keeps (sp := sp) (A := A) (Φ := Φ) (t := t) m
  have hguard : U.mayPtc (m + 1) = true ∧ U.sampledSlot ≠ ((m + 1 : Nat) : Int) :=
    ⟨hk.2.2.2.2.1 ▸ hmay, hk.2.2.2.2.2 ▸ hsamp⟩
  unfold AC.tick
  rw [ite_eq_right (not_not_intro hj), ite_eq_right hne, ite_eq_left ht, hs]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [ite_eq_left hguard]
  exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩

end Sampled

/-- **Before its tick at `t_{m+1} + 2Δ` a node has not voted on the payload of slot `m + 1`.** -/
theorem sampledSlot_ne (hv : (epbsSystem ep V).Valid r) {y : V} {g m : Nat}
    (hg : r.2.events[g]? = some (.tick y (updateTime r m))) :
    (Reads.atCut r y g).node.ac.sampledSlot ≠ ((m + 1 : Nat) : Int) := by
  have hgl := (List.getElem?_eq_some_iff.mp hg).1
  suffices ∀ i ≤ g, (Reads.atCut r y i).node.ac.sampledSlot ≠ ((m + 1 : Nat) : Int) from
    this g le_rfl
  intro i
  induction i with
  | zero =>
    intro _ h
    change (-1 : Int) = _ at h
    omega
  | succ i ih =>
    intro hi
    by_cases hr : ∃ t, r.2.events[i]? = some (.restart y t)
    · obtain ⟨t, he⟩ := hr
      rw [(Compat.atCut_succ_restart he).2]
      exact ih (by omega)
    refine Family.nodeStepOn_succ_exact r hv (sampledSlot_step (m + 1) (updateTime r m) _ ?_) y i
      (fun e he hn => ?_) (fun t h => hr ⟨t, h⟩) (ih (by omega))
    · intro L t hs ht
      rw [ht, hs]
      unfold updateTime
      change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
      push_cast; linarith
    -- an event of `y` before the tick at the time of the tick would be a restart
    intro het
    have hil : i < r.2.events.length := by omega
    have e2 : r.2.events[g] = _ := (List.getElem?_eq_some_iff.mp hg).2
    have e1 : r.2.events[i] = _ := (List.getElem?_eq_some_iff.mp he).2
    have hkey := List.pairwise_iff_getElem.mp hv.sorted i g hil hgl (by omega)
    rw [e1, e2] at hkey
    rcases hkey with h | ⟨-, h⟩
    · exact absurd het (ne_of_lt h)
    cases e with
    | restart w t =>
      exact hr ⟨t, by rw [he]; exact congrArg some (by rw [show w = y from hn])⟩
    | deliver w o t => exact absurd h (by simp [Model.Event.phase])
    | tick w t =>
      have : r.2.events[i] = r.2.events[g] := by
        rw [e1, e2, show w = y from hn, show t = updateTime r m from het]
      have := (List.Nodup.getElem_inj_iff hv.nodup).mp this
      omega

end Consensus.EpbsGoldilocks

end
