module
public import ConsensusLeanTest.Refinement.Simplest
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferLater
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Certificates
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # Today's model runs the simplest level

An experiment, not used by any other module. For a run of today's node model with a working network
(the premises of `sleepy_invariant_at`), `level` reads off a run of `Simplest`, and `level_good`
proves that it obeys all rules there.

What this does and does not give:

* The proof uses the safety invariant of today's model (`Healthy.inv`). It shows that the simplest
  level is a true summary of today's model, and is not a second proof of today's safety.
* The counts are fuller than what a node holds: they include every vote that some honest node passed
  on in time (`Passed`), and an equivocator counts as voting for every block.
* Confirmations go one way: what a node confirms at the end of a slot is confirmed at the level
  (`confirmed_of_result`), not the reverse. So agreement carries over (`results_agree`), and
  progress carries over for votes (`votes_extend_proposal`), not for confirmations.
* Confirmations before the end of a slot are not confirmations of the level. -/

namespace Consensus.Goldilocks.Test.SimplestLink

open AC (ACParams Vote Payload)
open Compose Compose.Growing Simplest

/-! ## Blocks named by their roots -/

section Names

variable {n : Nat} {FGP ACP : Type} {U : Set (Block n FGP ACP)}

/-- A block of `U`, or an unknown one, by its root. -/
def Name (_ : Coherent U) : Type := Nat

/-- A known block's root lies below the roots of its descendants. -/
instance (hU : Coherent U) : PartialOrder (Name hU) where
  le a b := (a : Nat) = b ∨ ∃ A B, A.root = a ∧ B.root = b ∧ A ∈ U ∧ B ∈ U ∧ Anc U A B
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (rfl | ⟨A, B, rfl, rfl, hA, hB, h⟩) (rfl | ⟨B', C, hb, rfl, hB', hC, h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨B', C, hb, rfl, hB', hC, h'⟩
    · exact Or.inr ⟨A, B, rfl, rfl, hA, hB, h⟩
    · obtain rfl := hU.1 hB' hB hb
      exact Or.inr ⟨A, C, rfl, rfl, hA, hC, h.trans h'⟩
  le_antisymm := by
    rintro a b (h | ⟨A, B, rfl, rfl, hA, hB, h⟩) (h' | ⟨B', A', hb, ha, hB', hA', h'⟩)
    · exact h
    · exact h
    · exact h'.symm
    · obtain rfl := hU.1 hB' hB hb
      obtain rfl := hU.1 hA' hA ha
      exact congrArg Block.root (h.antisymm hU h')

theorem name_le {hU : Coherent U} {A B : Block n FGP ACP} (hA : A ∈ U) (hB : B ∈ U) :
    @LE.le (Name hU) _ A.root B.root ↔ Anc U A B := by
  refine ⟨?_, fun h => Or.inr ⟨A, B, rfl, rfl, hA, hB, h⟩⟩
  rintro (h | ⟨A', B', ha, hb, hA', hB', h⟩)
  · exact hU.1 hA hB h ▸ .refl
  · exact hU.1 hA' hA ha ▸ hU.1 hB' hB hb ▸ h

theorem name_tree {hU : Coherent U} (a b c : Name hU) (h : a ≤ c) (h' : b ≤ c) :
    a ≤ b ∨ b ≤ a := by
  rcases h with rfl | ⟨A, C, rfl, rfl, hA, hC, h⟩
  · exact Or.inr h'
  rcases h' with rfl | ⟨B, C', rfl, hc, hB, hC', h'⟩
  · exact Or.inl (Or.inr ⟨A, C, rfl, rfl, hA, hC, h⟩)
  obtain rfl := hU.1 hC' hC hc
  exact (h.total hU h').imp (name_le hA hB).2 (name_le hB hA).2

end Names

/-! ## Counts of real votes -/

section Counts

variable {n : Nat}

/-- What a set of votes shows: its votes, and that its equivocators voted for several blocks. -/
def heard (S : Set (Vote n)) : Set (Fin n × Nat) :=
  {p | (∃ v ∈ S, v.val = p.1 ∧ v.head = p.2) ∨ p.1 ∈ AC.equivocators S}

/-- The votes of a set by validator and block. -/
def cast (S : Set (Vote n)) : Set (Fin n × Nat) := {p | ∃ v ∈ S, v.val = p.1 ∧ v.head = p.2}

theorem heard_subset {S P : Set (Vote n)} (h : ∀ v ∈ S, v ∈ P ∨ v.val ∈ AC.equivocators P) :
    heard S ⊆ heard P := by
  rintro ⟨w, X⟩ (⟨v, hv, rfl, rfl⟩ | ⟨x, hx, y, hy, hne, hxw, hyw⟩)
  · exact (h v hv).imp (fun h => ⟨v, h, rfl, rfl⟩) id
  · refine Or.inr ?_
    rcases h x hx with h1 | h1
    · rcases h y hy with h2 | h2
      · exact ⟨x, h1, y, h2, hne, hxw, hyw⟩
      · exact (show y.val = w from hyw) ▸ h2
    · exact (show x.val = w from hxw) ▸ h1

variable {T S : Set (Vote n)}

theorem voters_heard : Count.voters ⟨cast T, heard S⟩ = AC.voters S := by
  ext w
  constructor
  · rintro ⟨X, ⟨v, hv, h, -⟩ | ⟨v, hv, -, -, -, h, -⟩⟩ <;> exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.head, Or.inl ⟨v, hv, rfl, rfl⟩⟩

theorem doubled_heard : Count.doubled ⟨cast T, heard S⟩ = AC.equivocators S := by
  ext w
  constructor
  · rintro ⟨X, Y, ⟨v, hv, hw, hX⟩ | h, ⟨v', hv', hw', hY⟩ | h', hne⟩
    · exact ⟨v, hv, v', hv', fun e => hne (hX.symm.trans ((congrArg _ e).trans hY)), hw, hw'⟩
    all_goals assumption
  · exact fun h => ⟨0, 1, Or.inr h, Or.inr h, Nat.zero_ne_one⟩

/-- Two blocks with majorities in one count share a voter, whose one vote extends both. -/
theorem common_vote {B : Type} [PartialOrder B] {V : Type} [Finite V] {c : Count V B}
    (hsub : c.inTime ⊆ c.all) {C D : B} {S : Set V} (hS : S ⊆ c.voters)
    (hSD : ∀ v ∈ S, v ∉ c.doubled → ∃ X, (v, X) ∈ c.inTime ∧ D ≤ X) (hC : c.Majority C)
    (h : c.voters.ncard ≤ 2 * S.ncard) : ∃ X, C ≤ X ∧ D ≤ X := by
  have hCv : c.supporters C ⊆ c.voters := fun _ ⟨_, X, hX, _⟩ => ⟨X, hsub hX⟩
  obtain ⟨v, ⟨hd, X, hX, hCX⟩, hvS⟩ : (c.supporters C ∩ S).Nonempty := by
    by_contra hne
    have h0 := Set.not_nonempty_iff_eq_empty.1 hne
    have h1 := Set.ncard_union_add_ncard_inter (c.supporters C) S
    have h2 := Set.ncard_le_ncard (Set.union_subset hCv hS) (Set.toFinite _)
    rw [h0, Set.ncard_empty] at h1
    unfold Count.Majority at hC
    omega
  obtain ⟨Y, hY, hDY⟩ := hSD v hvS hd
  obtain rfl : X = Y := by_contra fun hne => hd ⟨X, Y, hsub hX, hsub hY, hne⟩
  exact ⟨X, hCX, hDY⟩

end Counts

/-! ## The votes that honest nodes passed on in time -/

variable {sp : ACParams} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ΔF b : Time} {proposer : Nat → Fin sp.n}
  {K : AC.CommitteeDict sp.n} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **A run with a working network through `b`**: the premises of `sleepy_invariant_at`. -/
structure Healthy (proposer : Nat → Fin sp.n) (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (H : Time → Set (Fin sp.n)) (tr : GoldilocksTrace sp)
    (ini : Fin sp.n → (goldilocksNode sp).State) (K : AC.CommitteeDict sp.n)
    (ΔF b : Time) : Prop where
  run : Growing.GoldilocksRun proposer dg H tr ini
  noColl : NoCollRun dg tr
  committee : CommitteeFacts tr H K
  nonneg : 0 ≤ b
  service : SleepyServiceBefore tr H ΔF b
  faulty : FaultyFail tr H b
  bounds : CommitteeBoundsFrom tr H K 0 b

/-- The slot-`s` votes that some node, honest then, sent or admitted before `t_s + 2Δ`, with a head
that it had accepted by then. -/
def Passed (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (s : Nat) : Set (Vote sp.n) :=
  {v | v.slot = s ∧ ∃ w, (∃ k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧
      sp.ts s ≤ tr.time k ∧ tr.time k < sp.ts s + 2 * sp.Δ) ∧
    ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧ (Hv.root = sp.genesisRoot ∨
      ∃ k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧ tr.time k < sp.ts s + 2 * sp.Δ)}

/-- **Who made a vote**: a member, and if it is honest at `d`, then with its one vote. -/
def Genuine (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (K : AC.CommitteeDict sp.n)
    (s : Nat) (d : Time) (v : Vote sp.n) : Prop :=
  v.slot = s ∧ v.val ∈ K.committee s ∧
    (v.val ∈ H d → ∃ j e, HVoteAt tr H v.val j e ∧ e.msg = v)

namespace Healthy

variable (h : Healthy proposer dg H tr ini K ΔF b)
include h

theorem ac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini :=
  goldilocks_ac_projection_from h.run h.noColl

theorem coherent : Coherent (tr.HonestBlocksAt H) := honestBlocksAt_coherent h.run h.noColl

theorem from0 : SleepyServiceFrom tr H ΔF 0 0 b := h.service.toFrom h.run

theorem inv : SleepyInvariantUpTo tr H b :=
  sleepy_invariant_at h.run h.noColl h.committee h.nonneg h.service h.faulty h.bounds

variable {s : Nat}

/-- An honest vote's head is a block. -/
theorem head_mem {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) : ∃ Hd ∈ tr.HonestBlocksAt H, Hd.root = e.msg.head := by
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd, hHd, hr, -⟩, -⟩ := cast_head_fcRoot_at h.run h.noColl hx hc
  exact ⟨Hd, (frameIn_at h.run h.noColl hx hc.1).2 hHd, hr⟩

theorem honest_passed {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hs : e.msg.slot = s) : e.msg ∈ Passed tr H s := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd, hHd, hr, -⟩, ht⟩ := cast_head_fcRoot_at h.run h.noColl hx hc
  have hsj := (castAt_spec_at h.run h.noColl hx hc).2.1
  rw [hs] at ht
  have ht' : tr.time j < sp.ts s + 2 * sp.Δ := by linarith
  refine ⟨hs, x, ⟨j, hx, ⟨ℓ, hc.1, Or.inl ⟨e, hc.2, rfl⟩⟩,
    (AC.ts_le_iff_le_slot sp (h.run.time_nonneg j) s).2 (by omega), ht'⟩,
    Hd, (frameIn_at h.run h.noColl hx hc.1).2 hHd, hr, ?_⟩
  refine (frame_anc_accepted_at h.run h.noColl hx hc.1 hHd .refl).imp_right fun ⟨k, hk, ha⟩ => ?_
  have hkj := h.run.time_mono hk
  exact ⟨k, h.run.antitone hkj hx, ha, hkj.trans_lt ht'⟩

/-- The votes counted for a result or an optimistic lock were passed on in time. -/
theorem counted_passed {x : Fin sp.n} {i : Nat} (hx : x ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x i s C CV ∨ AC.OptimisticLockAt tr.projAC x i s C CV) :
    ∀ v ∈ CV, v ∈ Passed tr H s ∧
      ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧ Anc (tr.HonestBlocksAt H) C Hv := by
  intro v hv
  obtain ⟨hs, hsend, Hv, hHv, hr, hC, hacc⟩ := writer_votes_at h.run h.noColl hx hw v hv
  exact ⟨⟨hs, x, hsend, Hv, hHv, hr, hacc⟩, Hv, hHv, hr, hC⟩

theorem update_restarts {X : Fin sp.n} {c : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time c)) (hu : AC.UpdateAt tr.projAC X c s ℓ) :
    ∀ k ≤ c, tr.projAC.RestartAt X k → tr.time k ≤ sp.ts s := fun k hk hr =>
  Compose.update_restarts (h.ac.upTo (h.run.time_nonneg c)).localRun hX
    ((AC.upTo_updateAt h.run.time_mono).2 ⟨le_rfl, hu⟩) k hk
    ((ACTrace.upTo_restartAt (tr := tr.projAC)).2 ⟨h.run.time_mono hk, hr⟩)

/-- A node that confirms has heard every vote that was passed on in time. -/
theorem passed_held {X : Fin sp.n} {c : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time c)) (hu : AC.UpdateAt tr.projAC X c s ℓ) (hcb : tr.time c ≤ b)
    {v : Vote sp.n} (hv : v ∈ Passed tr H s) : v ∈ (tr.projAC.state X c).pool s ∨
      v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X c).pool s} := by
  obtain ⟨hs, w, ⟨k, hw, hsend, h1, h2⟩, -⟩ := hv
  exact SleepyKernel.served_held_at h.run h.ac h.from0 (ts_natCast_nonneg s) hX hu.1 hu.2.2.1 hcb
    (h.update_restarts hX hu) hs hw hsend h1 (by linarith [sp.toParams.hΔ])

/-- A node that confirms has heard every vote that a next-slot voter counts. -/
theorem merged_held {X : Fin sp.n} {c : Nat} {ℓX : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time c)) (hu : AC.UpdateAt tr.projAC X c s ℓX) (hcb : tr.time c ≤ b)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.projAC.state X c).pool s ∨
        v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state X c).pool s} := by
  have hm := h.run.time_mono
  have hr := (h.ac.upTo (h.run.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr (And.intro (le_refl (tr.time i)) hc)
  have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
    have h := (cast_head_fcRoot_at h.run h.noColl hy hc).2
    rw [hs] at h
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  intro v hv hvs
  refine AC.merged_declared_at_writer (P := {w | w ∈ (tr.projAC.state X c).pool s})
    (fun w hw => ?_) hvs hv
  have hp := (AC.readPoint_pool hr hy hc' hw).1
  have hws := AC.state_pool_slot sp hr h.run.vstart hy (i + 1) s w hp
  obtain ⟨k, hk, hsend, -, hsl⟩ :=
    AC.pool_origin_sent hr h.run.vstart hy (i + 1) w (hws ▸ hp)
  have hsk : sp.ts s ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (h.run.time_nonneg k) s).2 (by rw [← hws]; exact_mod_cast hsl)
  have hki : tr.time k ≤ tr.time i := hm (Nat.le_of_lt_succ hk)
  exact SleepyKernel.served_held_at h.run h.ac h.from0 (ts_natCast_nonneg s) hX hu.1 hu.2.2.1 hcb
    (h.update_restarts hX hu) hws (h.run.antitone hki hy)
    ((ACTrace.upTo_sendOrAdmit hm).mp hsend).2 hsk (hki.trans hti)

theorem passed_genuine {d : Time} (hd : sp.ts s + 2 * sp.Δ ≤ d) {v : Vote sp.n}
    (hv : v ∈ Passed tr H s) : Genuine tr H K s d v := by
  obtain ⟨hs, w, ⟨k, hw, ⟨ℓ, hc, hsend⟩, h1, h2⟩, -⟩ := hv
  have hm := h.run.time_mono
  have h0 := h.run.time_nonneg k
  rcases hsend with ⟨e, he, rfl⟩ | ⟨-, -, hp⟩
  · have hval := (castAt_spec_at h.run h.noColl hw ⟨hc, he⟩).1
    refine ⟨hs, hval ▸ ?_, fun _ => ⟨k, e, hVoteAt_iff.2 ⟨hval ▸ hw, ℓ, hval ▸ hc, he⟩, rfl⟩⟩
    exact hs ▸ (h.committee.hGate _ h0 w hw k (fun _ hq => hm hq.le) _).1
      (mayVote_of_castAt_at h.run h.noColl hw ⟨hc, he⟩)
  · have hp : v ∈ (tr.projAC.state w (k + 1)).pool s := by
      rw [tr.projAC.state_succ_of_call hc]; exact hs ▸ hp
    have hq : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq => hm (Nat.le_of_lt_succ hq)
    refine ⟨hs, h.committee.hP.1 _ w hw (k + 1) hq s v hp, fun hvd => ?_⟩
    obtain ⟨j, -, e, hve, hev⟩ := (h.ac.upTo h0).honest.pool_vote w hw (k + 1) s v
      (by rw [Trace.upTo_state tr.projAC w hq]; exact hp)
      (h.run.antitone (h2.le.trans hd) hvd)
    obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
    exact ⟨j, e, hVoteAt_iff.2 ⟨h.run.antitone (hjd.trans (h2.le.trans hd)) hvd, hve⟩, hev⟩

theorem pool_genuine {X : Fin sp.n} {c : Nat} (hX : X ∈ H (tr.time c)) {v : Vote sp.n}
    (hv : v ∈ (tr.projAC.state X c).pool s) : Genuine tr H K s (tr.time c) v :=
  ⟨SleepyKernel.state_pool_slot_at h.run h.ac hX s v hv,
    h.committee.hP.1 _ X hX c (fun _ hq => h.run.time_mono hq.le) s v hv, fun hvd =>
    let ⟨j, _, e, he⟩ := SleepyKernel.pool_vote_at h.run h.ac hX hv hvd
    ⟨j, e, he⟩⟩

theorem merged_genuine {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) {d : Time} (hd : tr.time i ≤ d) {v : Vote sp.n}
    (hv : v ∈ (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes) :
    Genuine tr H K s d v := by
  have hr := h.ac.upTo (h.run.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro (le_refl (tr.time i)) hc)
  have hs := AC.merged_vote_slot hr.localRun hr.vstart hy hc' v hv
  refine ⟨hs, hs ▸ SleepyKernel.committeeTAt h.committee h.run h.ac y i ℓ e hy hc s v hv,
    fun hvd => ?_⟩
  have hvi := h.run.antitone hd hvd
  obtain ⟨j, _, e', hv', he'⟩ := AC.honest_merged_vote hr hy hc' hv hvi
  obtain ⟨hjd, hv'⟩ := AC.upTo_voteAt.mp hv'
  exact ⟨j, e', hVoteAt_iff.2 ⟨h.run.antitone hjd hvi, hv'⟩, he'⟩

end Healthy

/-! ## The run of the simplest level -/

/-- **What a confirming node knows of slot `s`**: its pool, and the votes passed on in time. -/
def confirmCount (hU : Coherent (tr.HonestBlocksAt H)) (X : Fin sp.n) (c s : Nat) :
    Count (Fin sp.n) (Name hU) :=
  ⟨cast (Passed tr H s), heard {v | v ∈ (tr.projAC.state X c).pool s}⟩

/-- **What a voter of slot `s + 1` knows of slot `s`**: the view it votes from, and the votes passed
on in time. A node drops a vote off its finalized chain; here it counts, which changes no majority
that can matter (`Healthy.real_majority`). -/
noncomputable def voterCount (hU : Coherent (tr.HonestBlocksAt H)) (ℓ : ACLabel (goldilocksNode sp))
    (e : AC.Em sp (List (FG.Att sp.n))) (s : Nat) : Count (Fin sp.n) (Name hU) :=
  let V := AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)
  ⟨cast (V.support ∪ Passed tr H s), heard (V.votes ∪ Passed tr H s)⟩

/-- A vote cast in slot `s` by a node honest then. -/
def CastIn (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (s : Nat) (y : Fin sp.n)
    (p : Nat × ACLabel (goldilocksNode sp) × AC.Em sp (List (FG.Att sp.n))) : Prop :=
  y ∈ H (tr.time p.1) ∧ AC.CastAt tr.projAC y p.1 p.2.1 p.2.2 ∧ p.2.2.msg.slot = s

/-- A proposal of slot `s` by a node honest at `t_s + Δ`. -/
def HonestProposal (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (s : Nat)
    (P : AC.Blk sp.n (List (FG.Att sp.n))) : Prop :=
  ∃ p k, p ∈ H (sp.ts s + sp.Δ) ∧ tr.ProposesAt p k P ∧ P.slot = s

open Classical in
/-- **The run of the simplest level** that a run of today's model performs. A slot's members are
judged at `t_s + 6Δ`, when the slot is confirmed. -/
noncomputable def level (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (hU : Coherent (tr.HonestBlocksAt H)) (K : AC.CommitteeDict sp.n) :
    Run (Fin sp.n) (Name hU) where
  honest s := VotersAt tr H s (sp.ts s + 6 * sp.Δ)
  faulty s := K.committee s ∩ (H (sp.ts s + 6 * sp.Δ))ᶜ
  vote s y := if h : ∃ p, CastIn tr H s y p then h.choose.2.2.msg.head else (0 : Nat)
  atVote s y := if h : ∃ p, CastIn tr H (s + 1) y p then voterCount hU h.choose.2.1 h.choose.2.2 s
    else ⟨∅, ∅⟩
  atConfirm s := {c | ∃ X i ℓ, X ∈ H (tr.time i) ∧ AC.UpdateAt tr.projAC X i s ℓ ∧
    c = confirmCount hU X i s}
  proposal s := if h : ∃ P, HonestProposal tr H s P then some h.choose.root else none

namespace Healthy

variable (h : Healthy proposer dg H tr ini K ΔF b) {hU : Coherent (tr.HonestBlocksAt H)}
include h

variable {s : Nat}

theorem castIn_iff {y : Fin sp.n} : (∃ p, CastIn tr H s y p) ↔
    ∃ j e, HVoteAt tr H y j e ∧ e.msg.slot = s := by
  have _ := h
  exact ⟨fun ⟨⟨j, ℓ, e⟩, hy, hc, hs⟩ => ⟨j, e, hVoteAt_iff.2 ⟨hy, ℓ, hc⟩, hs⟩, fun ⟨j, e, hv, hs⟩ =>
    let ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
    ⟨⟨j, ℓ, e⟩, hy, hc, hs⟩⟩

theorem vote_eq {y : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H y j e) (hs : e.msg.slot = s) :
    (level tr H hU K).vote s y = e.msg.head := by
  have hex : ∃ p, CastIn tr H s y p := h.castIn_iff.2 ⟨j, e, hv, hs⟩
  obtain ⟨hy, hc, hs'⟩ := hex.choose_spec
  have := (SleepyKernel.one_vote_per_slot_at h.run h.ac (hVoteAt_iff.2 ⟨hy, _, hc⟩) hv
    (hs'.trans hs.symm)).2
  exact (dite_eq_left hex).trans (congrArg (·.msg.head) this)

theorem atVote_eq {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (level tr H hU K).atVote s y = voterCount hU ℓ e s := by
  have hex : ∃ p, CastIn tr H (s + 1) y p := ⟨⟨i, ℓ, e⟩, hy, hc, hs⟩
  refine (dite_eq_left hex).trans ?_
  obtain ⟨hy', hc', hs'⟩ := hex.choose_spec
  obtain ⟨hi, he⟩ := SleepyKernel.one_vote_per_slot_at h.run h.ac (hVoteAt_iff.2 ⟨hy', _, hc'⟩)
    (hVoteAt_iff.2 ⟨hy, ℓ, hc⟩) (hs'.trans hs.symm)
  have hl : hex.choose.2.1 = ℓ := Option.some.inj ((hi ▸ hc'.1.2).symm.trans hc.1.2)
  rw [hl, he]

omit h in
theorem ts_step (s : Nat) : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
  simp only [ACParams.ts]; push_cast; ring

theorem cast_le {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    tr.time i ≤ sp.ts s + 5 * sp.Δ := by
  have h := (cast_head_fcRoot_at h.run h.noColl hy hc).2
  rw [hs, ts_step] at h
  linarith

/-- The head of a vote passed on in time has a slot up to `s`. -/
theorem passed_head {v : Vote sp.n} (hv : v ∈ Passed tr H s) :
    ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧ Hv.slot ≤ s := by
  obtain ⟨-, w, -, Hv, hHv, hr, hg | ⟨k, hw, ha, hk⟩⟩ := hv
  · exact ⟨Hv, hHv, hr, by
      rw [honestAt_eq_genesis h.run h.coherent hHv hg]; exact Nat.zero_le _⟩
  · refine ⟨Hv, hHv, hr, ?_⟩
    have h0 := h.run.time_nonneg k
    obtain ⟨ℓ, hc, hcall⟩ := ha
    have hin := (AC.accept_new sp (h.ac.upTo h0).localRun hw (i := k) (B := Hv)
      ((ACTrace.upTo_acceptAt (tr := _)).mpr ⟨le_rfl, ℓ, hc, hcall⟩)).1 ℓ
      ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc)
    have hle := frame_slot_le_at h.run h.noColl hw hc Hv hin
    have hlt : ¬ ((s + 1 : Nat) : Int) ≤ sp.slot (tr.time k) := fun h' => by
      have := (AC.ts_le_iff_le_slot sp h0 _).2 h'
      rw [ts_step] at this
      linarith [sp.toParams.hΔ]
    push_cast at hlt
    omega

/-- **Every count of the level**, by the votes behind it: all were cast by members, the votes passed
on in time are in it, and what came in time was heard. -/
theorem count_facts (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) :
    ∃ T S, c = ⟨cast T, heard S⟩ ∧ Passed tr H s ⊆ T ∧
      (∀ v ∈ T, v ∈ S ∨ v.val ∈ AC.equivocators S) ∧
      ∀ v ∈ S, Genuine tr H K s (sp.ts s + 6 * sp.Δ) v := by
  have hΔ := sp.toParams.hΔ
  rcases hc with ⟨X, c, ℓ, hX, hu, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨_, _, rfl, fun _ h => h, fun v hv => h.passed_held hX hu (hu.2.2.1.trans_le hb) hv,
      fun v hv => hu.2.2.1 ▸ h.pool_genuine hX hv⟩
  · obtain ⟨-, i, e, hv, hs⟩ := votersAt_iff.1 hy
    obtain ⟨hyi, ℓ, hc⟩ := hVoteAt_iff.1 hv
    refine ⟨_, _, h.atVote_eq hyi hc hs, fun _ h => Or.inr h, ?_, ?_⟩
    · rintro v (hv | hv)
      · exact Or.inl (Or.inl (AC.merged_support_subset hv))
      · exact Or.inl (Or.inr hv)
    · rintro v (hv | hv)
      · exact h.merged_genuine hyi hc ((h.cast_le hyi hc hs).trans (by linarith)) hv
      · exact h.passed_genuine (by linarith) hv

omit h in
theorem cast_subset {T S : Set (Vote sp.n)} (hT : ∀ v ∈ T, v ∈ S ∨ v.val ∈ AC.equivocators S) :
    cast T ⊆ heard S := by
  rintro ⟨w, X⟩ ⟨v, hv, hw, hX⟩
  exact (hT v hv).imp (fun h => ⟨v, h, hw, hX⟩) fun h => (show v.val = w from hw) ▸ h

theorem heard_subset_all (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) : c.inTime ⊆ c.all := by
  obtain ⟨T, S, rfl, -, hT, -⟩ := h.count_facts hb hc
  exact cast_subset hT

theorem count_members (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) :
    c.voters ⊆ (level tr H hU K).honest s ∪ (level tr H hU K).faulty s := by
  obtain ⟨T, S, rfl, -, -, hS⟩ := h.count_facts hb hc
  refine (voters_heard (T := T) (S := S)).subset.trans ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hs, hK, hh⟩ := hS v hv
  by_cases hd : v.val ∈ H (sp.ts s + 6 * sp.Δ)
  · obtain ⟨j, e, hv', rfl⟩ := hh hd
    exact Or.inl (votersAt_iff.2 ⟨hd, j, e, hv', hs⟩)
  · exact Or.inr ⟨hK, hd⟩

theorem count_one (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) {x : Fin sp.n} (hx : x ∈ (level tr H hU K).honest s)
    {X : Name hU} (hX : (x, X) ∈ c.all) : X = (level tr H hU K).vote s x := by
  obtain ⟨T, S, rfl, -, -, hS⟩ := h.count_facts hb hc
  have hxd := (votersAt_iff.1 hx).1
  have one : ∀ v ∈ S, v.val = x → ∃ j e, HVoteAt tr H x j e ∧ e.msg = v := by
    rintro v hv rfl
    exact (hS v hv).2.2 hxd
  rcases hX with ⟨v, hv, hvx, hvX⟩ | ⟨v, hv, v', hv', hne, hvx, hvx'⟩
  · obtain ⟨j, e, he, rfl⟩ := one v hv hvx
    exact hvX.symm.trans (h.vote_eq he (hS _ hv).1).symm
  · obtain ⟨j, e, he, rfl⟩ := one v hv hvx
    obtain ⟨j', e', he', rfl⟩ := one v' hv' hvx'
    exact absurd (congrArg (·.msg) (SleepyKernel.one_vote_per_slot_at h.run h.ac he he'
      ((hS _ hv).1.trans (hS _ hv').1.symm)).2) hne

theorem count_arrives (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) {x : Fin sp.n} (hx : x ∈ (level tr H hU K).honest s) :
    (x, (level tr H hU K).vote s x) ∈ c.inTime := by
  obtain ⟨T, S, rfl, hT, -, -⟩ := h.count_facts hb hc
  obtain ⟨-, j, e, hv, hs⟩ := votersAt_iff.1 hx
  obtain ⟨hxj, ℓ, hc⟩ := hVoteAt_iff.1 hv
  exact ⟨e.msg, hT (h.honest_passed hv hs), (castAt_spec_at h.run h.noColl hxj hc).1,
    (h.vote_eq hv hs).symm⟩

theorem honest_majority (hb : sp.ts s + 6 * sp.Δ ≤ b) :
    ((level tr H hU K).faulty s).ncard < ((level tr H hU K).honest s).ncard :=
  faults_lt_voters h.run h.noColl h.committee h.bounds (Nat.zero_le s)
    (by linarith [sp.toParams.hΔ]) hb le_rfl

/-- **A voter's count lies between the two cut-offs of a confirming node.** -/
theorem count_relayed (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : c ∈ (level tr H hU K).atConfirm s) {y : Fin sp.n}
    (hy : y ∈ (level tr H hU K).honest (s + 1)) :
    c.inTime ⊆ ((level tr H hU K).atVote s y).inTime ∧
      ((level tr H hU K).atVote s y).all ⊆ c.all := by
  obtain ⟨X, k, ℓX, hX, hu, rfl⟩ := hc
  obtain ⟨-, i, e, hv, hs⟩ := votersAt_iff.1 hy
  obtain ⟨hyi, ℓ, hc⟩ := hVoteAt_iff.1 hv
  rw [h.atVote_eq hyi hc hs]
  have hkb := hu.2.2.1.trans_le hb
  refine ⟨fun _ ⟨v, hv, hp⟩ => ⟨v, Or.inr hv, hp⟩, heard_subset ?_⟩
  rintro v (hv | hv)
  · exact h.merged_held hX hu hkb hyi hc hs v hv (h.merged_genuine hyi hc le_rfl hv).1
  · exact h.passed_held hX hu hkb hv

/-! ### The voting rule -/

/-- A block with a majority in a count is below an honest vote of the slot. -/
theorem honest_supporter (hb : sp.ts s + 6 * sp.Δ ≤ b) {c : Count (Fin sp.n) (Name hU)}
    (hc : (level tr H hU K).Counts s c) {C : Name hU} (hm : c.Majority C) :
    ∃ x ∈ (level tr H hU K).honest s, C ≤ (level tr H hU K).vote s x := by
  have hsub := h.heard_subset_all hb hc
  by_contra hne
  push Not at hne
  have h1 : c.supporters C ⊆ (level tr H hU K).faulty s := fun w ⟨hd, X, hX, hCX⟩ =>
    (h.count_members hb hc ⟨X, hsub hX⟩).resolve_left fun hw =>
      hne w hw (h.count_one hb hc hw (hsub hX) ▸ hCX)
  have h2 : (level tr H hU K).honest s ∪ c.supporters C ⊆ c.voters := by
    rintro w (hw | ⟨-, X, hX, -⟩)
    · exact ⟨_, hsub (h.count_arrives hb hc hw)⟩
    · exact ⟨X, hsub hX⟩
  have h3 : Disjoint ((level tr H hU K).honest s) (c.supporters C) :=
    Set.disjoint_left.2 fun w hw hw' => (h1 hw').2 (votersAt_iff.1 hw).1
  have h4 := Set.ncard_union_eq h3 (Set.toFinite _) (Set.toFinite _)
  have h5 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h6 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h7 := h.honest_majority (hU := hU) hb
  unfold Count.Majority at hm
  omega

/-- Two blocks below one name are compatible. -/
theorem compatible_of_le {B C : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ tr.HonestBlocksAt H)
    (hC : C ∈ tr.HonestBlocksAt H) {X : Name hU} (h1 : @LE.le (Name hU) _ B.root X)
    (h2 : @LE.le (Name hU) _ C.root X) : Compatible (tr.HonestBlocksAt H) B C := by
  have _ := h
  exact (name_tree _ _ _ h1 h2).imp (name_le hB hC).1 (name_le hC hB).1

theorem origin_mem {C : AC.Blk sp.n (List (FG.Att sp.n))} {j : Nat}
    (hC : OriginWithin tr H C j b) : C ∈ tr.HonestBlocksAt H := by
  obtain ⟨x, k, e, -, -, -, Hd, hHd, -, hCH⟩ := honest_supporter_at h.run h.noColl h.committee
    h.from0 h.bounds (Nat.zero_le j) (ts_natCast_nonneg j) hC
  rcases Relation.ReflTransGen.cases_head hCH with rfl | ⟨_, hp, -⟩
  exacts [hHd, hp.1]

/-- **A block with a majority at a next-slot voter is on one chain with every block that a node
confirmed or locked** in the slot or before. -/
theorem majority_compatible (hb : sp.ts s + 6 * sp.Δ ≤ b) {y : Fin sp.n}
    (hy : y ∈ (level tr H hU K).honest (s + 1)) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ tr.HonestBlocksAt H)
    (hm : ((level tr H hU K).atVote s y).Majority (B.root : Name hU)) :
    ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C := by
  have hΔ := sp.toParams.hΔ
  have hcnt : (level tr H hU K).Counts s ((level tr H hU K).atVote s y) := Or.inr ⟨y, hy, rfl⟩
  intro C j hC hj
  have hCU := h.origin_mem hC
  rcases hj.lt_or_eq with hlt | rfl
  · -- an earlier one is extended by the honest votes of the slot
    obtain ⟨x, hx, hBx⟩ := h.honest_supporter hb hcnt hm
    obtain ⟨-, k, e, hv, hs⟩ := votersAt_iff.1 hx
    rw [h.vote_eq hv hs] at hBx
    obtain ⟨hxk, ℓ, hc⟩ := hVoteAt_iff.1 hv
    have ht := (cast_head_fcRoot_at h.run h.noColl hxk hc).2
    rw [hs] at ht
    obtain ⟨Hd, hHd, hr, hCH⟩ :=
      h.inv.vote_extends C j hC x k e hv (by linarith) (hs.symm ▸ hlt)
    exact h.compatible_of_le hB hCU hBx (hr ▸ (name_le hCU hHd).2 hCH)
  -- one of the slot itself has a quorum that the voter has heard
  obtain ⟨x, i, CV, hx, hib, hw⟩ := originWithin_iff.1 hC
  have hcv := h.counted_passed hx hw
  obtain ⟨-, k, e, hv, hs⟩ := votersAt_iff.1 hy
  obtain ⟨hyk, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have hsub := h.heard_subset_all hb hcnt
  have hin : ∀ v ∈ CV, (v.val, (v.head : Name hU)) ∈ ((level tr H hU K).atVote j y).inTime := by
    intro v hv
    rw [h.atVote_eq hyk hc hs]
    exact ⟨v, Or.inr (hcv v hv).1, rfl, rfl⟩
  obtain ⟨X, h1, h2⟩ := common_vote hsub (S := {w | ∃ v ∈ CV, v.val = w}) (D := (C.root : Name hU))
    (fun _ ⟨v, hv, hvw⟩ => ⟨v.head, hvw ▸ hsub (hin v hv)⟩)
    (fun _ ⟨v, hv, hvw⟩ _ => by
      obtain ⟨-, Hv, hHv, hr, hCH⟩ := hcv v hv
      exact ⟨v.head, hvw ▸ hin v hv, hr ▸ (name_le hCU hHv).2 hCH⟩) hm (by
    rcases hw with hR | ⟨ℓx, A, -, hslot, hsel, rfl⟩
    · obtain ⟨ℓx, hu, -⟩ := id hR
      have hsv := (h.count_relayed (hU := hU) hb ⟨x, i, ℓx, hx, hu, rfl⟩ hy).2
      have h3 : ((level tr H hU K).atVote j y).voters ⊆ (confirmCount hU x i j).voters :=
        fun _ ⟨X, hX⟩ => ⟨X, hsv hX⟩
      have h4 := Set.ncard_le_ncard (h3.trans (voters_heard (T := Passed tr H j)).subset)
        (Set.toFinite _)
      exact h4.trans (AC.result_majority hR).le
    · have h3 : ((level tr H hU K).atVote j y).voters ⊆ K.committee j :=
        (h.count_members hb hcnt).trans fun w hw => hw.elim (fun hw => by
          obtain ⟨-, k', e', hv', hs'⟩ := votersAt_iff.1 hw
          obtain ⟨hwk, ℓ', hc'⟩ := hVoteAt_iff.1 hv'
          exact hs' ▸ (h.committee.hGate _ (h.run.time_nonneg k') w hwk k'
            (fun _ hq => h.run.time_mono hq.le) _).1
              (mayVote_of_castAt_at h.run h.noColl hwk hc')) (·.1)
      have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
      have h5 := AC.optimisticSelect_pass hsel
      rw [hslot] at h5
      have h6 : AC.optimisticVoters sp A ℓx.frame j C ⊆
          {w | ∃ v ∈ {v | v ∈ A.pool j ∧ AC.AncR ℓx.frame C v.head}, v.val = w} :=
        fun _ ⟨v, hv, hw, hC⟩ => ⟨v, ⟨hv, hC⟩, hw⟩
      have h7 := Set.ncard_le_ncard h6 (Set.toFinite _)
      have h8 := h.committee.hsize j
      omega)
  exact h.compatible_of_le hB hCU h1 h2

/-- **The majority is real**: if `B` extends the voter's finalized block, then each supporter in the
level's count is a supporter in the view that the voter really votes from. -/
theorem real_majority {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ℓ.frame.tree) :
    (voterCount hU ℓ e s).supporters (B.root : Name hU) ⊆
      AC.supporters ℓ.frame (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s B := by
  have hra := h.ac.upTo (h.run.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro (le_refl (tr.time i)) hc)
  obtain ⟨hΦ, hΦU⟩ := frameIn_at h.run h.noColl hy hc.1
  rintro w ⟨hd, X, ⟨v, hv, rfl, rfl⟩, hBv⟩
  have hneq : v.val ∉ AC.equivocators (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes :=
    fun ⟨a, ha, a', ha', hne, h1, h2⟩ => hd ((doubled_heard (T := (AC.mergedVoteView sp e.readPoint
      ℓ.frame (s + 1)).support ∪ Passed tr H s)).symm.subset
        ⟨a, Or.inl ha, a', Or.inl ha', hne, h1, h2⟩)
  rcases hv with hv | hv
  · -- a vote that supports in the voter's view
    have hvs := AC.merged_vote_slot hra.localRun hra.vstart hy hc' v (AC.merged_support_subset hv)
    obtain ⟨Hd, hHd, hr⟩ : ∃ Hd ∈ ℓ.frame.tree, Hd.root = v.head := by
      rcases hv with hv | ⟨_, _, _, _, Hd, hHd, hr, _⟩
      · obtain ⟨⟨Hd, hHd, hr, -⟩, -⟩ :=
          AC.resolutionTime_elim (of_decide_eq_true (List.mem_filter.1 hv).2)
        exact ⟨Hd, hHd, hr⟩
      · exact ⟨Hd, hHd, hr⟩
    have hBH := (name_le (hU := hU) (hΦU hB) (hΦU hHd)).1 (hr ▸ hBv)
    exact ⟨hneq, v, hv, rfl, by exact_mod_cast hvs, Hd, hHd, hr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U h.coherent hΦ hΦU hB hBH hHd⟩
  · -- a vote passed on in time: the voter has received it and its head
    obtain ⟨Hv, hHv, hr, hslot⟩ := h.passed_head hv
    have hBH := (name_le (hU := hU) (hΦU hB) hHv).1 (hr ▸ hBv)
    obtain ⟨hvs, w, hsend, Hv', hHv', hr', hacc⟩ := id hv
    obtain rfl := h.coherent.1 hHv' hHv (hr'.trans hr.symm)
    have hcarry := SleepyKernel.carryAt_of_writer_at h.run h.ac h.from0
      (by rw [zero_add]; exact ts_natCast_nonneg s) hy hc hs hib (w := w) (CV := {v}) (by
        rintro _ rfl
        exact ⟨hvs, hsend, Hv', hr', ((hΦ.rooted.2 B hB).mono hΦU).trans hBH, hacc⟩)
    have hti := (SleepyKernel.honest_vote_restarts_at h.ac hy hc hs).2
    exact (AC.carried_cover hra hy hc' hs hB
      (AC.carryAt_upTo (d := tr.time i) le_rfl (by linarith [sp.toParams.hΔ]) hcarry)
      rfl hvs ⟨Hv', hHv', hr', hslot, hBH⟩).resolve_right hneq

/-- **The locks do not stand in the way**: every live lock of the voter is on one chain with `B`, if
the earlier votes of the slot by members honest at its confirmation extend `B`. The proof is that
of `vote_locks_compatible_at`, with the members judged at `d`. -/
theorem locks_compatible {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {d : Time} (hd : sp.ts (s + 1 : Nat) + 6 * sp.Δ = d) (hdb : d ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hE : ∀ x ∈ H d, ∀ j < i, ∀ e', HVoteAt tr H x j e' → e'.msg.slot = s + 1 →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  have hΔ := sp.toParams.hΔ
  have coherent := h.coherent
  have hm := h.run.time_mono
  have hrun' := h.ac.upTo (h.run.time_nonneg i)
  have hr := hrun'.localRun
  have hcT := AC.upTo_castAt.mpr (And.intro (le_refl (tr.time i)) hc)
  have hsi : sp.slot (tr.time i) = s + 1 :=
    (castAt_spec_at h.run h.noColl hy hc).2.1.symm.trans hs
  have hid : tr.time i ≤ d := by
    have := (cast_head_fcRoot_at h.run h.noColl hy hc).2
    rw [hs] at this
    linarith
  obtain ⟨hΦ, hΦU⟩ := frameIn_at h.run h.noColl hy hc.1
  rintro L ⟨hL, l, hlm, hlL⟩
  obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩ := hlm
  rw [← hΦ.coherent.1 (AC.viableAncestor_anc hΦ hB₀).1 hL hlL]
  refine compatible_of_anc_left coherent (Anc.mono hΦU (AC.anc_viableAncestor _ B₀)) ?_
  rcases le_or_gt l₀.slot s with hle | hlt
  · obtain ⟨l₁, hl₁, hsl₁, B₁, hB₁, hB₁r, B₀', hB₀', hB₀'r, hA⟩ :=
      AC.readPoint_locks_below_stored hr hy hcT (hsi.symm ▸ Nat.succ_pos s) l₀ hl₀
        (hsi.symm ▸ (Nat.lt_succ_of_le hle).ne)
    obtain rfl : B₀' = B₀ := hΦ.coherent.1 hB₀' hB₀ (hB₀'r.trans hB₀r.symm)
    rw [Trace.upTo_state tr.projAC y (fun _ hk => hm hk.le), projAC_state_at h.run hy] at hl₁
    obtain ⟨L₁, hL₁, hL₁r, D, hD, hL₁D⟩ := lock_write_at h.run h.noColl (h.run.time_nonneg i)
      (fun _ hk => hm hk.le) hy l₁ hl₁
    obtain rfl : L₁ = B₁ := coherent.1 (mem_honestBlocksAt h.run hy hL₁) (hΦU hB₁)
      (hL₁r.trans hB₁r.symm)
    obtain ⟨O, hO, hDO⟩ := hD.below_origin h.run h.noColl
    exact compatible_of_anc_left coherent (((Anc.mono hΦU hA).trans hL₁D).trans hDO)
      (hBc O l₁.slot (hO.mono hib) (by omega)).symm
  · obtain ⟨Φ', A, D, -, hΦ'U, -, h34, hpool, ⟨k₀, -, hk₀⟩, L₀, hL₀, hL₀r, hL₀D⟩ :=
      AC.lock_origin_readPoint hrun' hy hcT l₀ hl₀ (by rw [hs]; push_cast; omega)
    obtain rfl : L₀ = B₀ := coherent.1 hL₀ (hΦU hB₀) (hL₀r.trans hB₀r.symm)
    have hl₀s : l₀.slot = s + 1 := le_antisymm
      ((AC.readPoint_lock_slot_le hr hrun'.vstart hy hcT l₀ hl₀).trans hsi.le) hlt
    rw [hl₀s] at h34 hpool hk₀
    have hfK := h.bounds.two_of_slotK (s := s + 1) (d := d) (Nat.zero_le _) (by linarith) hdb hd.ge
    rw [h.committee.hsize] at hfK
    refine compatible_of_anc_left coherent hL₀D (AC.origin_compatible (H := H d) coherent hΦ'U K
      h34 (fun _ ⟨v, hv, hvx, _⟩ => hvx ▸
        (AC.CommitteePAt.upTo hm h.run.antitone h.committee.hP _).1 y hy (k₀ + 1) _ v (hk₀ hv))
      hfK fun v hv hvH => ?_)
    obtain ⟨hvs, j, hj, e', hvote, rfl⟩ := hpool v hv (h.run.antitone hid hvH)
    obtain ⟨hjd, hvote⟩ := AC.upTo_voteAt.mp hvote
    exact hE _ hvH j hj e' (hVoteAt_iff.2 ⟨h.run.antitone (hjd.trans hid) hvH, hvote⟩) hvs

/-- **The voting rule holds**: a block with a majority at every honest voter of the next slot is
extended by their votes. -/
theorem follow (hb : sp.ts (s + 1 : Nat) + 6 * sp.Δ ≤ b) {C : Name hU}
    (hmaj : ∀ y ∈ (level tr H hU K).honest (s + 1), ((level tr H hU K).atVote s y).Majority C)
    (i : Nat) : ∀ y ∈ H (sp.ts (s + 1 : Nat) + 6 * sp.Δ), ∀ e, HVoteAt tr H y i e →
      e.msg.slot = s + 1 → C ≤ (e.msg.head : Name hU) := by
  have hΔ := sp.toParams.hΔ
  have hb' : sp.ts s + 6 * sp.Δ ≤ b := by rw [ts_step] at hb; linarith
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y hyd e hv hs
  have hyh : y ∈ (level tr H hU K).honest (s + 1) := votersAt_iff.2 ⟨hyd, i, e, hv, hs⟩
  have hcnt : (level tr H hU K).Counts s ((level tr H hU K).atVote s y) := Or.inr ⟨y, hyh, rfl⟩
  have hm := hmaj y hyh
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have hib : tr.time i ≤ b := (h.cast_le hy hc hs).trans (by linarith)
  -- the block is known, since an honest vote of the slot extends it
  obtain ⟨x, hx, hCx⟩ := h.honest_supporter hb' hcnt hm
  obtain ⟨-, k, e', hv', hs'⟩ := votersAt_iff.1 hx
  rw [h.vote_eq hv' hs'] at hCx
  obtain ⟨Hd, hHd, hr⟩ := h.head_mem hv'
  obtain ⟨B, hB, rfl⟩ : ∃ B ∈ tr.HonestBlocksAt H, B.root = C := by
    rcases hCx with hC | ⟨B, _, hB, -, hBU, -⟩
    exacts [⟨Hd, hHd, hr.trans hC.symm⟩, ⟨B, hBU, hB⟩]
  have hBc := h.majority_compatible hb' hyh hB hm
  obtain ⟨hΦ, hΦU⟩ := frameIn_at h.run h.noColl hy hc.1
  have hext : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
    have hvf := vote_frame_at h.run h.noColl h.committee h.service h.faulty h.bounds hy hc hs hib
      hBc ⟨x, k, e', hv', hs', Hd, hHd, hr, (name_le hB hHd).1 (hr ▸ hCx)⟩
    rcases hvf with hvB | hBF
    swap
    · obtain ⟨⟨Hy, hHy, hHyr, hFH⟩, -⟩ := cast_head_fcRoot_at h.run h.noColl hy hc
      exact ⟨Hy, hΦU hHy, hHyr, hBF.trans (Anc.mono hΦU hFH)⟩
    have hra := h.ac.upTo (h.run.time_nonneg i)
    have hc' := AC.upTo_castAt.mpr (And.intro (le_refl (tr.time i)) hc)
    have hlocks := h.locks_compatible hy hc hs hib rfl hb hBc fun x hxd j hj e' hv' hs' => by
      obtain ⟨Hx, hHx, hxr⟩ := h.head_mem hv'
      exact ⟨Hx, hHx, hxr, (name_le hB hHx).1 (hxr ▸ ih j hj x hxd e' hv' hs')⟩
    rw [h.atVote_eq hy hc hs] at hm
    have hW : AC.voters (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes ⊆
        (voterCount hU ℓ e s).voters := fun _ ⟨v, hv, hw⟩ =>
      ⟨v.head, Or.inl ⟨v, Or.inl hv, hw, rfl⟩⟩
    obtain ⟨-, -, -, hhead⟩ := AC.castAt_spec hra.localRun hy hc'
    have hdomA := AC.voteDomain_anc hra.localRun hra.vstart hy hc'
    rw [hs, show ((s + 1 : Nat) : Int) - 1 = s by push_cast; ring] at hhead
    rw [hs] at hdomA
    have hdom := AC.voteDomain_subset_tree (sp := sp) (A := e.readPoint) (Φ := ℓ.frame)
      (s := s + 1)
    have hcore := AC.anc_getHead h.coherent hΦ hΦU e.readPoint (tr.time i)
      (AC.mergedVoteView sp e.readPoint ℓ.frame (s + 1)) (s : Int) hdom hdomA
      (AC.ViableAtVote.voteDomain (Or.inl hvB)) hlocks
      fun _ _ hCx hp hCxB => AC.isBest_of_majority hΦ AC.merged_support_subset
        (fun _ hB => hdom hB.1) (h.real_majority hy hc hs hib hvB.1.1) hW hm hCx hp hCxB
    exact ⟨_, hΦU (AC.getHead_mem hΦ (fun _ hB => hdom hB.1) _ _ _ _), hhead.symm, hcore.mono hΦU⟩
  obtain ⟨Hy, hHy, hyr, hBy⟩ := hext
  exact hyr ▸ (name_le hB hHy).2 hBy

theorem proposal_followed (hb : sp.ts s + 6 * sp.Δ ≤ b) {P : Name hU}
    (hP : (level tr H hU K).proposal s = some P) {y : Fin sp.n}
    (hy : y ∈ (level tr H hU K).honest s) : P ≤ (level tr H hU K).vote s y := by
  have hΔ := sp.toParams.hΔ
  have hex : ∃ P, HonestProposal tr H s P := by
    by_contra hne
    exact absurd ((dite_eq_right hne).symm.trans hP) (Option.some_ne_none P).symm
  obtain rfl := Option.some.inj ((dite_eq_left hex).symm.trans hP)
  obtain ⟨p, k, hp, hprop, hslot⟩ := hex.choose_spec
  obtain ⟨-, j, e, hv, hs⟩ := votersAt_iff.1 hy
  obtain ⟨hyj, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have ht := (cast_head_fcRoot_at h.run h.noColl hyj hc).2
  rw [hs] at ht
  obtain ⟨Hd, hHd, hr, hPH⟩ := votes_extend_proposal_at h.run h.noColl h.service h.faulty h.inv hp
    hprop hslot (by linarith) h.committee h.bounds s le_rfl y j e hv hs (by linarith)
  have hPU : hex.choose ∈ tr.HonestBlocksAt H := by
    rcases Relation.ReflTransGen.cases_head hPH with he | ⟨_, hp, -⟩
    exacts [he ▸ hHd, hp.1]
  rw [h.vote_eq hv hs]
  exact hr ▸ (name_le hPU hHd).2 hPH

end Healthy

/-- **Today's model runs the simplest level**: with a working network through `b`, the run that
`level` reads off obeys every rule and assumption of `Simplest`, for the slots confirmed by `b`. -/
theorem level_good (h : Healthy proposer dg H tr ini K ΔF b)
    (hU : Coherent (tr.HonestBlocksAt H)) {last : Nat} (hlast : sp.ts last + 6 * sp.Δ ≤ b) :
    (level tr H hU K).Good last := by
  have hΔ := sp.toParams.hΔ
  have hnext : ∀ s < last, sp.ts (s + 1 : Nat) + 6 * sp.Δ ≤ b := fun s hs =>
    (add_le_add (ts_le_ts (sp := sp) hs) le_rfl).trans hlast
  have hbs : ∀ s < last, sp.ts s + 6 * sp.Δ ≤ b := fun s hs => by
    have := hnext s hs
    rw [Healthy.ts_step] at this
    linarith
  exact
    { tree := name_tree
      honestMajority := fun s hs => h.honest_majority (hbs s hs)
      members := fun s hs c hc => h.count_members (hbs s hs) hc
      oneVote := fun s hs c hc v hv X hX => h.count_one (hbs s hs) hc hv hX
      arrives := fun s hs c hc v hv => h.count_arrives (hbs s hs) hc hv
      relayed := fun s hs c hc v hv => h.count_relayed (hbs s hs) hc hv
      heard := fun s hs c hc => h.heard_subset_all (hbs s hs) hc
      followMajority := fun s hs C hC v hv => by
        obtain ⟨hvd, i, e, he, hes⟩ := votersAt_iff.1 hv
        rw [h.vote_eq he hes]
        exact h.follow (hnext s hs) hC i v hvd e he hes
      followProposal := fun s hs P hP v hv => h.proposal_followed (hbs s hs) hP hv }

/-- **A confirmation of today's model is one of the level.** -/
theorem confirmed_of_result (h : Healthy proposer dg H tr ini K ΔF b)
    (hU : Coherent (tr.HonestBlocksAt H)) {X : Fin sp.n} {i s : Nat}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)} (hX : X ∈ H (tr.time i))
    (hR : AC.ResultAt tr.projAC X i s C CV) (hib : tr.time i ≤ b) :
    (level tr H hU K).Confirmed s (C.root : Name hU) := by
  obtain ⟨ℓ, hu, -, hCV⟩ := id hR
  refine ⟨confirmCount hU X i s, ⟨X, i, ℓ, hX, hu, rfl⟩, ?_⟩
  have h1 := AC.result_majority hR
  refine lt_of_eq_of_lt (congrArg Set.ncard (voters_heard (T := Passed tr H s))) (h1.trans_le
    (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ (Set.toFinite _))))
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hvp, Hv, hHv, hr, hCH⟩ := h.counted_passed hX (Or.inl hR) v hv
  refine ⟨fun hd => ?_, v.head, ⟨v, hvp, rfl, rfl⟩, hr ▸ (name_le (h.origin_mem
    (.of_result hX hib hR)) hHv).2 hCH⟩
  rw [hCV] at hv
  exact hv.2.1 ((doubled_heard (T := Passed tr H s)).subset hd)

/-- **What the simplest level proves holds in today's model**, here agreement: two confirmed blocks
are on one chain. -/
theorem results_agree (h : Healthy proposer dg H tr ini K ΔF b) {last : Nat}
    (hlast : sp.ts last + 6 * sp.Δ ≤ b) {X X' : Fin sp.n} {i i' s s' : Nat}
    {C C' : AC.Blk sp.n (List (FG.Att sp.n))} {CV CV' : Set (Vote sp.n)}
    (hX : X ∈ H (tr.time i)) (hR : AC.ResultAt tr.projAC X i s C CV) (hib : tr.time i ≤ b)
    (hX' : X' ∈ H (tr.time i')) (hR' : AC.ResultAt tr.projAC X' i' s' C' CV')
    (hib' : tr.time i' ≤ b) (hs : s + 1 < last) (hs' : s' + 1 < last) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have hC := h.origin_mem (.of_result hX hib hR)
  have hC' := h.origin_mem (.of_result hX' hib' hR')
  exact ((level_good h h.coherent hlast).confirmed_agree hs hs'
    (confirmed_of_result h h.coherent hX hR hib)
    (confirmed_of_result h h.coherent hX' hR' hib')).imp (name_le hC hC').1 (name_le hC' hC).1

/-- **Progress of votes holds in today's model**: from its slot on, honest votes extend an honest
proposal. Of the voters, those still honest when their slot is confirmed are covered. -/
theorem votes_extend_proposal (h : Healthy proposer dg H tr ini K ΔF b) {last : Nat}
    (hlast : sp.ts last + 6 * sp.Δ ≤ b) {s s' : Nat} (hs : s < last) (hle : s ≤ s')
    (hs' : s' ≤ last) {P : Name h.coherent}
    (hP : (level tr H h.coherent K).proposal s = some P) {y : Fin sp.n} {i : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H y i e) (hes : e.msg.slot = s')
    (hy : y ∈ H (sp.ts s' + 6 * sp.Δ)) : P ≤ (e.msg.head : Name h.coherent) :=
  h.vote_eq hv hes ▸ (level_good h h.coherent hlast).proposal_stays hP hs hle hs' y
    (votersAt_iff.2 ⟨hy, i, e, hv, hes⟩)

/-! ## Finality -/

/-- A block that a node, honest then, holds by the time `u`, with that node's cut and time. -/
def HeldBy (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (u : Time) (r : Nat)
    (p : AC.Blk sp.n (List (FG.Att sp.n)) × Fin sp.n × Nat × Time) : Prop :=
  p.1.root = r ∧ 0 ≤ p.2.2.2 ∧ p.2.2.2 ≤ u ∧ (∀ k < p.2.2.1, tr.time k ≤ p.2.2.2) ∧
    p.2.1 ∈ H p.2.2.2 ∧ p.1 ∈ (tr.state p.2.1 p.2.2.1).fg.tree

open Classical in
/-- The finality state of the chain that ends at the block with root `r`, as held by `u`. -/
noncomputable def chainOf (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (u : Time)
    (r : Nat) : FG.ChainState sp.toParams.fg.n :=
  if h : ∃ p, HeldBy tr H u r p then
    (tr.state h.choose.2.1 h.choose.2.2.1).fg.σ h.choose.1.root
  else FG.ChainState.init sp.toParams.fg

/-- **The finality record of the simplest level** for the chains that honest nodes hold by `u`. -/
noncomputable def finality (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (hU : Coherent (tr.HonestBlocksAt H)) (u : Time) : Finality (Fin sp.n) (Name hU) where
  height b := (chainOf tr H u b).h
  final b := if 1 ≤ (chainOf tr H u b).hF then some ((chainOf tr H u b).hF, (chainOf tr H u b).F)
    else none
  heightVotes b := {x | ∃ a ∈ sp.toParams.fg.chainAtts (chainOf tr H u b).chain,
    a.val = x.1 ∧ a.h = x.2.1 ∧ a.T = x.2.2}
  finalityVotes b := {x | ∃ a ∈ sp.toParams.fg.chainAtts (chainOf tr H u b).chain,
    a.val = x.1 ∧ a.fin = some (x.2.1, x.2.2)}

/-- Two thirds of the validators, from a stock quorum on a part of the chain. -/
theorem twoThirds [sp.toParams.fg.StockRule] {hU : Coherent (tr.HonestBlocksAt H)}
    {votes : Set (Fin sp.n × Nat × Name hU)} {p : Nat × Name hU}
    {S : Finset (Fin sp.n)} {c : List (FG.FGBlock sp.n)}
    (hq : sp.toParams.fg.quorum.On c S) (hS : ∀ v ∈ S, (v, p) ∈ votes) :
    Finality.TwoThirds votes p := by
  have h1 : (2 * sp.n + 2) / 3 ≤ S.card := (sp.toParams.fg.on_iff (c := c) (S := S)).1 hq
  have h2 := Set.ncard_le_ncard (s := (S : Set (Fin sp.n))) (t := {v | (v, p) ∈ votes}) hS
    (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h2
  unfold Finality.TwoThirds
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (show 2 * sp.n ≤ 3 * S.card by omega).trans (Nat.mul_le_mul_left 3 h2)

namespace Healthy

variable (h : Healthy proposer dg H tr ini K ΔF b) {hU : Coherent (tr.HonestBlocksAt H)}
include h

/-- **The finality rules hold on the chains of today's model**, for the stock two-thirds quorum. -/
theorem finality_rules [sp.toParams.fg.StockRule] (u : Time) : (finality tr H hU u).Rules := by
  have key : ∀ r : Nat, chainOf tr H u r = FG.ChainState.init sp.toParams.fg ∨
      ∃ (st : Store sp.toParams (Payload sp.n)) (B : AC.Blk sp.n (List (FG.Att sp.n))),
        st.Reachable (goldilocksNode sp).genesisPayload ∧ st.tree ⊆ tr.HonestBlocksAt H ∧
          B ∈ st.tree ∧ B.root = r ∧ chainOf tr H u r = st.σ B.root := by
    intro r
    by_cases hex : ∃ p, HeldBy tr H u r p
    · obtain ⟨hr, h0, -, hi, hy, hB⟩ := hex.choose_spec
      exact Or.inr ⟨_, _, Healing.Growing.fg_reachable_at h.run h0 hi hy,
        fun _ hX => ⟨_, _, _, h0, hi, hy, hX⟩, hB, hr, dite_eq_left hex⟩
    · exact Or.inl (dite_eq_right hex)
  -- a root on the recorded chain is a block below its last one
  have below : ∀ {st : Store sp.toParams (Payload sp.n)}
      {B : AC.Blk sp.n (List (FG.Att sp.n))},
      st.Reachable (goldilocksNode sp).genesisPayload → st.tree ⊆ tr.HonestBlocksAt H →
      B ∈ st.tree → ∀ x ∈ sp.toParams.fg.roots (st.σ B.root).chain,
        @LE.le (Name hU) _ x B.root := by
    intro st B hR hsub hB x hx
    obtain ⟨Y, hY, hYB, rfl⟩ := ProtocolBlocks.held_root hR hB hx
    exact (name_le (hsub hY) (hsub hB)).2 (hYB.mono hsub)
  refine ⟨name_tree, fun r j h1 hlt => ?_, fun r j T hf => ?_⟩
  · rcases key r with h0 | ⟨st, B, hR, hsub, hB, rfl, he⟩
    · have : j < (chainOf tr H u r).h := hlt
      rw [h0] at this
      simp only [FG.ChainState.init] at this
      omega
    · have hlt' : j < (chainOf tr H u B.root).h := hlt
      rw [he] at hlt'
      obtain ⟨d, D, x, S, hd, hL, hx, hS⟩ :=
        (ProtocolBlocks.held_certified hR hB).2.leaves j h1 hlt'
      have hq := hL.elim (fun ⟨_, _, _, _, h, _⟩ => h) fun ⟨_, _, _, _, h, _⟩ => h
      refine ⟨x, below hR hsub hB x hx, twoThirds hq fun v hv => ?_⟩
      obtain ⟨a, ha, hav, haj, hax⟩ := hS v hv
      exact ⟨a, he.symm ▸ (hd.sublist.flatMap _).subset ha, hav, haj, hax⟩
  · by_cases h1 : 1 ≤ (chainOf tr H u r).hF
    swap
    · exact absurd ((ite_eq_right h1).symm.trans hf) (Option.some_ne_none _).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((ite_eq_left h1).symm.trans hf))
    rcases key r with h0 | ⟨st, B, hR, hsub, hB, rfl, he⟩
    · rw [h0] at h1
      simp only [FG.ChainState.init] at h1
      omega
    have h1' := he ▸ h1
    obtain ⟨hc, hC⟩ := ProtocolBlocks.held_certified hR hB
    obtain ⟨-, hFj, hjh, -⟩ := FG.chain_invariants _ _ _ hc
    obtain ⟨d, D, S, hd, ⟨_, _, _, _, hq, _⟩, hS⟩ := hC.final_justified h1'
    obtain ⟨d', D', S', hd', ⟨_, _, _, _, hq', _⟩, hS'⟩ := hC.final h1'
    refine ⟨h1, ?_, ?_, twoThirds hq fun v hv => ?_, twoThirds hq' fun v hv => ?_⟩
    · change (chainOf tr H u B.root).hF < (chainOf tr H u B.root).h
      rw [he]
      omega
    · refine below hR hsub hB _ ?_
      rw [he]
      exact sp.toParams.fg.mem_roots_of_chainState_F hc
    · obtain ⟨a, ha, hav, haj, hax, -⟩ := hS v hv
      exact ⟨a, he.symm ▸ (hd.sublist.flatMap _).subset ha, hav, he.symm ▸ haj, he.symm ▸ hax⟩
    · obtain ⟨a, ha, hav, haf⟩ := hS' v hv
      exact ⟨a, he.symm ▸ (hd'.sublist.flatMap _).subset ha, hav, he.symm ▸ haf⟩

/-- **An offence of the level is slashable evidence** on two held chains. -/
theorem offence_slashable {u : Time} {v : Fin sp.n} (hv : (finality tr H hU u).Offends v) :
    ∃ r r', ∃ a ∈ sp.toParams.fg.chainAtts (chainOf tr H u r).chain,
      ∃ a' ∈ sp.toParams.fg.chainAtts (chainOf tr H u r').chain, a.val = v ∧ FG.slashable a a' := by
  have _ := h
  obtain ⟨r, r', j, T, T', hne, ⟨a, ha, hav, haf⟩, ⟨a', ha', hav', haj, hax⟩⟩ := hv
  exact ⟨r, r', a, ha, a', ha', hav, hav.trans hav'.symm,
    Or.inl ⟨(j, T), Option.mem_toList.2 haf, haj, fun e => hne (e.symm.trans hax)⟩⟩

/-- **Honest validators vote to leave a height only with followed blocks**: every honest vote of
some slot extends the block. The chains are those held by `u`, before slot `last` begins. -/
theorem height_votes_followed {last : Nat} (hlast : sp.ts last + 6 * sp.Δ ≤ b) {u : Time}
    (hu : u < sp.ts last) {r : Name hU} {v : Fin sp.n} (hv : v ∈ H u) {j : Nat} {T : Name hU}
    (hr : (v, j, T) ∈ (finality tr H hU u).heightVotes r) :
    ∃ s ≤ last, (level tr H hU K).AllVoteFor s T := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨a, ha, rfl, -, rfl⟩ := hr
  by_cases hex : ∃ p, HeldBy tr H u r p
  swap
  · rw [show chainOf tr H u r = _ from dite_eq_right hex] at ha
    simp [FG.ChainState.init, FG.FGParams.chainAtts] at ha
  obtain ⟨-, h0, hut, hi, hy, hB⟩ := hex.choose_spec
  rw [show chainOf tr H u r = _ from dite_eq_left hex] at ha
  -- the vote was signed by its validator, honest then
  obtain ⟨k, hk, hs, hvk⟩ : ∃ k, tr.time k ≤ u ∧ tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k) := by
    rcases List.eq_nil_or_concat ((tr.state hex.choose.2.1 hex.choose.2.2.1).fg.σ
      hex.choose.1.root).chain with hnil | ⟨d, D, hd⟩
    · rw [hnil] at ha
      exact absurd ha List.not_mem_nil
    rw [List.concat_eq_append] at hd
    obtain ⟨-, k, -, -, hki, -, hrow⟩ := first_test
      (Growing.fg_projection sp.toParams (goldilocksNode sp) dg H (fun v : AC.Vote sp.n => v.val) tr
        proposer (fun y => requirements_from sp (h.run.vstart y)) h.run.genesis_root_ok
        h.run.toLocalRun h.noColl)
      (Goldilocks.Growing.LocalRun.storesFG h.run.toLocalRun) h0 hi hy hB
      (by rw [hd])
    have hku := (hi k hki).trans hut
    obtain ⟨q, hqk, hs, hq⟩ := hrow a (hd ▸ ha) (h.run.antitone hku hv)
    exact ⟨q, (h.run.time_mono hqk.le).trans hku, hs, hq⟩
  have hub : u ≤ b := by linarith
  obtain ⟨E, hE, hEr, hE'⟩ := SleepyKernel.Historical.signed_row_before
    (SleepyKernel.historical_facts h.run h.noColl h.faulty) (hk.trans hub) hvk hs
  -- every honest vote extends a block below a confirmed or locked one from the next slot on
  have all : ∀ s ≤ last, (∀ y i e, HVoteAt tr H y i e → e.msg.slot = s → tr.time i ≤ b →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg E) →
      (level tr H hU K).AllVoteFor s (a.T : Name hU) := by
    intro s hs hall y hy
    obtain ⟨-, i, e, he, hes⟩ := votersAt_iff.1 hy
    obtain ⟨hyi, ℓ, hc⟩ := hVoteAt_iff.1 he
    have ht := (cast_head_fcRoot_at h.run h.noColl hyi hc).2
    rw [hes] at ht
    have hts := ts_le_ts (sp := sp) hs
    obtain ⟨Hd, hHd, hr, hEH⟩ := hall y i e he hes (by linarith)
    rw [h.vote_eq he hes]
    exact hr ▸ hEr ▸ (name_le hE hHd).2 hEH
  rcases hE' with hg | ⟨C, s, hC, hEC⟩
  · refine ⟨0, Nat.zero_le _, all 0 (Nat.zero_le _) fun y i e he _ _ => ?_⟩
    obtain ⟨Hd, hHd, hr⟩ := h.head_mem he
    exact ⟨Hd, hHd, hr, honestAt_eq_genesis h.run h.coherent hE hg ▸
      (honestAt_genesis_anc h.run hHd).2⟩
  · have hCu := hC.within (b := u) fun q hq => (h.run.time_mono hq.le).trans hk
    have hsu : sp.ts s ≤ u := by
      obtain ⟨x, q, CV, -, hqu, ⟨_, hup, -⟩ | hop⟩ := originWithin_iff.1 hCu
      · have : tr.time q = sp.ts s + 6 * sp.Δ := hup.2.2.1
        linarith
      · exact (optimistic_time_at h.run hop).1.trans hqu
    have hsl : s < last := by
      by_contra hge
      linarith [ts_le_ts (sp := sp) (Nat.le_of_not_lt hge)]
    exact ⟨s + 1, hsl, all _ hsl fun y i e he hes hib => voteExtends_of_anc
      (h.inv.vote_extends C s (hCu.mono hub) y i e he hib (hes ▸ Nat.lt_succ_self s)) hEC⟩

/-- **A finalized block of today's model is followed on the available chain of the level.** -/
theorem final_followed [sp.toParams.fg.StockRule] {last : Nat}
    (hlast : sp.ts last + 6 * sp.Δ ≤ b) {u : Time} (hu : u < sp.ts last)
    (hf : 3 * (H u)ᶜ.ncard < 2 * sp.n) {r : Name hU} {p : Nat × Name hU}
    (hr : (finality tr H hU u).final r = some p) :
    ∃ s ≤ last, (level tr H hU K).AllVoteFor s p.2 :=
  (h.finality_rules u).final_followed (honest := H u) (by simpa using hf)
    (fun _ _ hv _ _ hvT => h.height_votes_followed hlast hu hv hvT) hr

end Healthy

end Consensus.Goldilocks.Test.SimplestLink
end
