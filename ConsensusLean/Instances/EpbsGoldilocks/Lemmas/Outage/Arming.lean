module
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.FixedFaults
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

open Classical in
/-- Resolved, non-equivocating holders make the protected node eligible. The eligible
result must share at least one supporting holder. -/
private theorem regular_result_above_of_holders {n : Nat} {Φ : Frame n} {D : Declaration n Node}
    {s : Nat} {a : Node} {H O : Finset (Fin n)}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (ha : Confirmation.Candidate Φ s a) (hcover : D.participants ⊆ H ∪ O)
    (hcount : O.card < H.card)
    (hVotes : ∀ i ∈ H, ∃ v ∈ D.held, v ∈ D.support ∧ v.signer = i ∧ Extends Φ a v.target ∧
      ∀ w ∈ D.held, w.signer = v.signer → w = v) :
    ∃ x, Confirmation.getConfirmation Φ s D = some x ∧ Extends Φ a x ∧
      ∃ v ∈ D.held, v.signer ∈ H ∧ Extends Φ x v.target := by
  have hHP : H ⊆ D.participants := fun k hk =>
    let ⟨v, hv, _, hvk, _⟩ := hVotes k hk
    Finset.mem_image.mpr ⟨v, hv, hvk⟩
  have hrest : (D.participants \ H).card < H.card :=
    (Finset.card_le_card (sdiff_le_iff.mpr hcover)).trans_lt hcount
  obtain ⟨x, hx, hax⟩ := regular_above hTree hRoot ha H hVotes hrest
  obtain ⟨S, hS, hpart, hballot⟩ := Compat.exists_score_set (D := D) (P := Extends Φ x)
  have hmaj := (Confirmation.deepest_spec hx).1.2
  obtain ⟨k, hkS, hkH⟩ : ∃ k ∈ S, k ∈ H := by
    by_contra! h
    have := Finset.card_le_card fun k hk => Finset.mem_sdiff.mpr ⟨hpart hk, h k hk⟩
    have := Finset.card_sdiff_add_card_eq_card hHP
    omega
  obtain ⟨v, hv, rfl, _, hxv, _⟩ := hballot k hkS
  exact ⟨x, hx, hax, v, hv, hkH, hxv⟩

/-- A regular update arms a slow lock above `a` when its result and the preceding
saved confirmations extend `a`. Only `a` must pass the veto: the regular result
can be vetoed for the record without blocking the slow lock. -/
theorem regular_arms_slow_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hresult : Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (hcan : Confirmation.Candidate Φ s a) (hgen : a ≠ ⟨sp.genesisRoot, .pending⟩)
    (hax : Extends Φ a x) (hVeto : ¬ veto sp A Φ t a)
    (hSaved : ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, A.saved j = some w ∧ Extends Φ a w) :
    ∃ y, Extends Φ a y ∧ Extends Φ y x ∧
      (⟨y, s, false, s + sp.k⟩ : Lock) ∈ (regular sp A Φ t s).locks := by
  classical
  let slow := fun y => (Confirmation.Candidate Φ s y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧
    Extends Φ y x ∧ ¬ veto sp A Φ t y) ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, Function.update A.saved (s : Int) (some x) j = some w ∧ Extends Φ y w
  have ha : slow a := by
    refine ⟨⟨hcan, hgen, hax, hVeto⟩, fun j h₁ h₂ => ?_⟩
    rw [Function.update_of_ne (ne_of_lt h₂)]
    exact hSaved j h₁ h₂
  obtain ⟨y, hy⟩ := Confirmation.deepest_exists hTree ha (fun _ hz => by
    obtain ⟨B, hB, _, hroot, _⟩ := hz.1.1
    exact ⟨B, hB, hroot⟩)
  have hyx := (Confirmation.deepest_spec hy).1.1.2.2.1
  refine ⟨y, Confirmation.extends_deepest hTree hRoot hy ha (extends_total hRoot hax hyx), hyx, ?_⟩
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  change (⟨y, s, false, s + sp.k⟩ : Lock) ∈
    _ ++ ((Confirmation.deepest Φ slow).map _).toList ++ live sp A Φ t
  rw [hy]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

open Classical in
/-- A restored result above `a` covers the regular record even if it is vetoed.
In that case the anchor must be above `a` and backed by a rooted stored lock. -/
theorem regular_record_extends_of_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (hresult : Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (hax : Extends Φ a x) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hAnchor : Extends Φ a (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) a)
    (recordCovers_atCut : ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ a l.target → Extends Φ a A.latestConfirmed) :
    Extends Φ a (regular sp A Φ t s).latestConfirmed := by
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  by_cases hv : veto sp A Φ t x
  · simp only [hv, ↓reduceIte]
    have ha := hAnchor.resolve_right fun h => hv.2 (h.trans hax)
    have hlock : ∃ l ∈ live sp A Φ t, l.target = anchor sp A Φ t := by
      unfold anchor
      cases h : Confirmation.deepest Φ (fun z => ∃ l ∈ live sp A Φ t, l.target = z) with
      | some z => exact (Confirmation.deepest_spec h).1
      | none =>
        have he : anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by unfold anchor; rw [h]; rfl
        exact (hv.2 (he.symm ▸ hFa.trans hax)).elim
    obtain ⟨l, hl, hla⟩ := hlock
    obtain ⟨m, hm, _, hr, _, _, _, _, hlm⟩ := mem_live hl
    exact recordCovers_atCut m hm hr ((hla ▸ ha).trans hlm)
  · simp only [hv, ↓reduceIte, record]
    split
    · exact hax.trans (by assumption)
    · exact hax

open Classical in
/-- A joined regular tick keeps the locks, saved rows and confirmation record of the update.
The subsequent PTC walk supplies a tally and a duty head, not a persistent unlock. -/
theorem tick_keeps_regular {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts ↑(s + 1) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.saved = (regular sp A Φ t s).saved ∧
      (tick sp A Φ t self).1.latestConfirmed = (regular sp A Φ t s).latestConfirmed := by
  have hnot : t ≠ sp.ts ↑(s + 1) + sp.Δ := by
    rw [ht]
    have hΔ := sp.toParams.hΔ
    intro he
    linarith
  unfold tick
  dsimp only
  rw [ite_eq_right (not_not_intro hjoin), hslot, ite_eq_right hnot, ite_eq_left ht,
    ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- The regular tally is present among the new rows even when the tick also
does a PTC walk, and even when regular selection returns no candidate. -/
theorem tick_reads_regular_head {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts ↑(s + 1) + 2 * sp.Δ) :
    let rows := (tick sp A Φ t self).1.tallies
    ∃ q ∈ rows.take (rows.length - A.tallies.length), q.slot = s := by
  have hnot : t ≠ sp.ts ↑(s + 1) + sp.Δ := by
    rw [ht]
    have hΔ := sp.toParams.hΔ
    intro he
    linarith
  let U := regular sp A Φ t s
  let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
  have hU : U.tallies = q :: A.tallies := by
    unfold U regular
    dsimp only
    split
    · rfl
    · simp only [record]
      split_ifs <;> rfl
  dsimp only
  unfold tick
  dsimp only
  rw [ite_eq_right (not_not_intro hjoin), hslot, ite_eq_right hnot, ite_eq_left ht,
    ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
  split
  · change ∃ w ∈ ((walk sp U Φ t false true).1.tallies.take
      ((walk sp U Φ t false true).1.tallies.length - A.tallies.length)), w.slot = s
    change ∃ w ∈ (_ :: U.tallies).take ((_ :: U.tallies).length - A.tallies.length), w.slot = s
    rw [hU]
    refine ⟨q, ?_, rfl⟩
    simp only [List.length_cons]
    rw [show A.tallies.length + 1 + 1 - A.tallies.length = 2 by omega]
    simp
  · change ∃ w ∈ U.tallies.take (U.tallies.length - A.tallies.length), w.slot = s
    rw [hU]
    exact ⟨q, by simp, rfl⟩

open Classical in
/-- A holder whose stored lock survives live projection and the preceding
batch's unlock starts its actual voter walk at or above the protected node. -/
theorem outage_walk_extends_of_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hChain : LockChain Φ A) (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hAnch : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target)
    (hcount : 2 * ((views sp A Φ t false).participants.filter fun i =>
      1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ (views sp A Φ t false).support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    Extends Φ a (walk sp A Φ t false).2.1 := by
  let D := views sp A Φ t false
  let U := unlock sp A Φ t D (sp.slot t - 1)
  have hr := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  obtain ⟨k, hk, _, _, hke, hak⟩ :=
    exists_live hTree hRoot hl hExpiry (root_of_extends hr hal) hDomain hal
  obtain ⟨y, hay, hy⟩ := unlock_keeps_armed_lock hTree hRoot hk hF hFa hak (fun _ => hcount)
  have hD : domain sp U Φ Φ.tree a := hDomain
  obtain ⟨m, hm, _, _, _, ham⟩ :=
    exists_live hTree hRoot (A := U) hy (hke.symm ▸ hExpiry) (root_of_extends hr hay) hD hay
  have hU : LockChain Φ U := lockChain_unlock hRoot hAnch hChain D (sp.slot t - 1)
  let anchorNode := anchor sp U Φ t
  have ha : Extends Φ a anchorNode :=
    ham.trans (live_le_anchor hTree hRoot (live_comparable_of_chain hRoot hU) hm)
  have hrA := root_of_extends ⟨Φ.F, hF, rfl⟩ (hFa.trans ha)
  have hBe : beacon sp Φ anchorNode ∈ Φ.tree ∧ (beacon sp Φ anchorNode).root = anchorNode.root := by
    unfold beacon
    rw [dite_eq_left hrA]
    exact hrA.choose_spec
  have he : (⟨(beacon sp Φ anchorNode).root, anchorNode.status⟩ : Node) = anchorNode := by
    rw [hBe.2]
  unfold walk
  dsimp only
  refine ha.trans ?_
  conv_lhs => rw [← he]
  exact headWalk_extends anchorNode _ _ _ _ _ _ _ _ _ hBe.1

open Classical in
/-- A walk above a protected node cannot retreat below it. An early emission
already proves the walk is ready; at timeout, supply the protected node's FULL
prefix samples from the consuming state. -/
theorem tryHead_extends_of_full_prefix_ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {self : Fin sp.n}
    {e : Em sp} {v : HeadVote sp.n}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hwalk : Extends Φ a (walk sp A Φ t false).2.1)
    (readyOrEarly : t < sp.ts (sp.slot t) + sp.Δ ∨
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v) : Extends Φ a v.target := by
  unfold tryHead at he
  dsimp only at he
  split at he
  · simp at he
  generalize hw : walk sp A Φ t false = w at he hwalk
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hwalk
  split at he
  · simp at he
  rename_i hgate
  split at he
  · simp at he
  let ready := fun x => ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x →
    ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id
  let p := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x
  let x := if ready H then H else (Confirmation.deepest Φ p).getD ⟨Φ.F.root, .pending⟩
  have hax : Extends Φ a x := by
    by_cases h : ready H
    · simpa only [x, ite_eq_left h] using hwalk
    rcases readyOrEarly with hearly | fullPrefixReady
    · exact (hgate ⟨hearly, Or.inr (Or.inr h)⟩).elim
    have ha : p a := ⟨hFa, hwalk, fullPrefixReady⟩
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree ha
      (fun _ hx => root_of_extends ⟨Φ.F, hF, rfl⟩ hx.1)
    have ham := extends_total hRoot hwalk (Confirmation.deepest_spec hm).1.2.1
    simpa only [x, ite_eq_right h, hm, Option.getD_some] using
      Confirmation.extends_deepest hTree hRoot hm ha ham
  have hvx : v.target = x := by
    obtain rfl := List.mem_singleton.mp he
    exact congrArg Ballot.target (Message.head.inj hv).symm
  rw [hvx]
  exact hax

open Classical in
/-- The emitted HEAD uses the armed lock from before the call. Inbound calls
first receive data and optimistically project the lock; a timeout uses the
stored state directly. The count and timed samples are for the actual input. -/
theorem step_head_extends_of_armed_lock {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {a : Node} {l : Lock} {self : Fin sp.n}
    {c : (epbsAC sp).Call} {em : Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hm : em.msg = .head v) :
    let Φ := eraseFrame Ψ
    let A := eraseState pre
    let out := (epbsAC sp).step self pre Ψ t c
    Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    LockChain Φ pre → Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    domain sp A Φ Φ.tree a → l ∈ pre.locks → sp.slot t ≤ l.expiry → Extends Φ a l.target →
    (∀ U, tryHead sp U Φ t self = out →
      let D := views sp U Φ t false
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ D.support, v.signer = i ∧ ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card <
          sp.committeeSize) →
    (t = sp.ts (sp.slot t) + sp.Δ →
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B A.holds (fun p => ∃ u < t,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) →
    Extends Φ a v.target := by
  intro Φ A out hTree hRoot hChain hF hFa hAnch hDomain hl hExpiry hal hCount hReady
  change em ∈ out.2 at hem
  have emit (U : State sp.n) (h : tryHead sp U Φ t self = out) (hc : LockChain Φ U)
      (hd : domain sp U Φ Φ.tree a) (x : Node) (hx : {l with target := x} ∈ U.locks)
      (hax : Extends Φ a x) (hE : A.envelopes ⊆ U.envelopes)
      (hO : A.observations ⊆ U.observations) : Extends Φ a v.target := by
    have hmem : em ∈ (tryHead sp U Φ t self).2 := h.symm ▸ hem
    have htime : t ≤ sp.ts (sp.slot t) + sp.Δ := by
      by_contra! hlate
      unfold tryHead at hmem
      simp [hlate] at hmem
    refine tryHead_extends_of_full_prefix_ready hTree hRoot hF hFa
      (outage_walk_extends_of_armed_lock hTree hRoot hc hF hFa hAnch hd hx hExpiry hax
        (hCount U h)) ?_ hmem hm
    rcases htime.lt_or_eq with hearly | ht
    · exact Or.inl hearly
    · right
      intro B hB hBa
      obtain ⟨P, ⟨u, hu⟩, hb, τ, hτ, hp⟩ := hReady ht B hB hBa
      exact ⟨P, ⟨u, hE hu⟩, hb, τ, hτ.trans_eq ht, hO hp⟩
  have inbound (U : State sp.n) (hL : U.locks = pre.locks) (hD : domain sp U Φ Φ.tree a)
      (hE : A.envelopes ⊆ U.envelopes) (hO : A.observations ⊆ U.observations)
      (h : tryHead sp (optimistic sp U Φ t) Φ t self = out) : Extends Φ a v.target := by
    have ha := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
    obtain ⟨x, hax, hx⟩ := optimistic_keeps_armed_lock hTree hRoot ha hD (hL.symm ▸ hl) hExpiry hal
    obtain ⟨hOE, hOO⟩ := optimistic_holds (Φ := Φ) (t := t) U
    have hObs : (optimistic sp U Φ t).observations = U.observations := by
      unfold optimistic record
      dsimp only
      split_ifs <;> split <;> (try split_ifs) <;> rfl
    refine emit _ h (lockChain_optimistic hTree hRoot (lockChain_of_locks_eq hL hChain))
      ?_ x hx hax (fun _ hz => (optimistic_envelopes sp U Φ t).symm ▸ hE hz)
      (fun _ hz => hObs.symm ▸ hO hz)
    unfold domain
    rw [hOE, hOO]
    exact hD
  cases c with
  | message m =>
    have hE : A.envelopes ⊆ (receive sp A t m).envelopes := by
      intro p hp
      cases m <;> simp only [receive] <;> (try split_ifs) <;> first | exact hp |
        exact List.mem_cons_of_mem _ hp
    have hO : A.observations ⊆ (receive sp A t m).observations := by
      intro p hp
      cases m <;> simp only [receive] <;> (try split_ifs) <;> first | exact hp |
        exact List.mem_cons_of_mem _ hp
    apply inbound (receive sp A t m) (receive_locks m).1 _ hE hO rfl
    obtain ⟨B, hB, hBr, ht⟩ := hDomain
    refine ⟨B, hB, hBr, ht.imp id (fun ⟨hr, hh⟩ => ⟨fun hs => ?_, hh⟩)⟩
    obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := hr hs
    refine ⟨P, ⟨u, ?_⟩, hb, ⟨w, ?_⟩⟩
    · exact hE hu
    · exact hO hw
  | block B =>
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
        {A with blocks := (C,t) :: A.blocks}
    apply inbound U _ _ _ _ rfl
    · unfold U; split <;> rfl
    · unfold U; split <;> exact hDomain
    · unfold U; split <;> exact fun _ h => h
    · unfold U; split <;> exact fun _ h => h
  | proposal | toFG | restart => cases hem
  | tick =>
    change em ∈ (tick sp A Φ t self).2 at hem
    have hout : out = tick sp A Φ t self := rfl
    unfold tick at hem hout
    dsimp only at hem hout
    by_cases hj : ¬joined sp A t
    · rw [ite_eq_left hj] at hem
      cases hem
    rw [ite_eq_right hj] at hem hout
    by_cases ht : t = sp.ts (sp.slot t) + sp.Δ
    · rw [ite_eq_left ht] at hout
      have hkeep : {l with target := l.target} ∈ A.locks := by
        change {l with target := l.target} ∈ pre.locks
        cases l
        exact hl
      have hA := lockChain_of_locks_eq (A := pre) (B := A) rfl hChain
      exact emit A hout.symm hA hDomain l.target hkeep hal (fun _ h => h) (fun _ h => h)
    · rw [ite_eq_right ht] at hem
      split at hem
      · generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hem
        split at hem
        · obtain rfl := List.mem_singleton.mp hem
          cases hm
        · cases hem
      · cases hem

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- At an actual tick, a closed awake interval rules out every restart after
its lower endpoint; a restart exactly at that endpoint is allowed. -/
theorem restart_le_of_awake_tick (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a t : Time} (he : r.2.events[i]? = some (.tick y t)) (haw : r.2.point.AwakeOnClosed y a t) :
    (Reads.atCut r y i).node.ac.restartTime ≤ (a : WithBot Time) := by
  rcases restartTime_atCut (r := r) y i with h | ⟨k, hk, u, hrestart, h⟩
  · exact h ▸ bot_le
  rw [h, WithBot.coe_le_coe]
  have hut := evtTime_mono hv hk.le (List.getElem?_eq_some_iff.mp he).1
  rw [evtTime_of_getElem hrestart, evtTime_of_getElem he] at hut
  by_contra! hau
  have hpred : a ≤ u - 1 := by unfold Time at *; omega
  have hwake := (hv.restart_at_wake y u (List.mem_of_getElem? hrestart)).2.2
  change r.2.point.env.awake y (u - 1) = false at hwake
  rw [haw (u - 1) hpred ((sub_le_self _ (by decide)).trans hut)] at hwake
  cases hwake

open Classical in
/-- The first logged call of an awake tick is the tick duty, before proposal,
receive, or retry can update its saved rows or locks. -/
theorem eventLog_tick_first {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time)
    (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    let nd := r.2.stateBefore i y
    let P := Model.protoOf (epbsFamily ep) r.1
    let L := P.clock nd.st t (Model.mempool r.2.inbox y t)
    let f := Goldilocks.Node.frame L.node
    let z := (epbsAC (Family.params L)).onTick L.key L.node.ac f t
    (eventLog r y i).head? = some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
  have fold {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β) (l : List γ) :
      ∃ tail, (xs.foldl (fun (u : β × List γ) a =>
        let w := f u.1 a; (w.1, u.2 ++ w.2)) (b, l)).2 = l ++ tail := by
    induction xs generalizing b l with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons a xs ih =>
      obtain ⟨tail, htail⟩ := ih (f b a).1 (l ++ (f b a).2)
      exact ⟨(f b a).2 ++ tail, htail.trans (List.append_assoc _ _ _)⟩
  dsimp only
  simp only [eventLog, he, eq_self, ite_true, CallLog.tickLog, ite_eq_left haw]
  let P := Model.protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  change (Model.protoOf (epbsFamily ep) r.1).duties t = _ at hds
  let f := fun (r₀ : CallLog.EngineNode ep r.1 × List P.Object) d =>
    let u := CallLog.dutyStepLog r.2 y r₀.1 d
    ((u.1.1, r₀.2 ++ u.1.2), u.2)
  generalize hsuffix : (CallLog.releaseAllLog r.2 y none _ _).2 = suffix
  change ((CallLog.foldLog f (start, []) ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++
    suffix).head? = _
  rw [hds]
  unfold CallLog.foldLog
  rw (config := { transparency := .default }) [List.foldl_cons]
  obtain ⟨tail, htail⟩ := fold f ds (f (start, []) (.tick t)).1
    ([] ++ (f (start, []) (.tick t)).2)
  rw (config := { transparency := .default }) [htail]
  have hr : (Model.protoOf (epbsFamily ep) r.1).role (.tick t) = .localDuty := rfl
  simp [f, start, CallLog.dutyStepLog, hr, hsel, CallLog.actLog,
    Goldilocks.Node.acCall, Goldilocks.ACInterface.step, CallLog.entries]
  rfl

/-- The first logged call of an awake tick reads the pools and the frame of the cut, and the
rows it saves are those of the next cut: later duties of the tick do not write them again. -/
private theorem first_call_of_tick (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (hlog : (eventLog r y i)[0]? = some e) :
    (let A := (Reads.atCut r y i).node.ac
     e.acPre.envelopes = A.envelopes ∧ e.acPre.observations = A.observations ∧
        e.acPre.blocks = A.blocks ∧ e.acPre.heads = A.heads ∧ e.acPre.saved = A.saved) ∧
      (∀ ℓ, e.cut = .ac ℓ → ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node) ∧
      ∀ s, (Reads.atCut r y (i + 1)).node.ac.saved s = e.acPost.saved s := by
  classical
  have hf := eventLog_tick_first r y i t he haw (localDuty_selected hv y)
  rw [List.head?_eq_getElem?, hlog] at hf
  obtain rfl := Option.some.inj hf
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => by cases h; rfl,
    fun s => saved_after_tick_duty s hv y he haw⟩

open Classical in
/-- An honest holder awake from the preceding slot reaches the actual joined
timeout call. Whether it has already cast is a separate question. -/
theorem outage_holder_timeout_logged (hv : (epbsSystem ep V).Valid r) {y : V} {s : Nat}
    (hs : 1 ≤ s)
    (horizon : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (4 * r.1.ΔAC * s + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * (s - 1 : Nat))
      (4 * r.1.ΔAC * s + r.1.ΔAC)) :
    let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
    ∃ i e ℓ, r.2.events[i]? = some (.tick y t) ∧ (eventLog r y i)[0]? = some e ∧
      e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      let sp := Family.params (Reads.atCut r y i)
      sp.slot t = s ∧ AC.joined sp (eraseState e.acPre) t ∧
        (e.acPost, ℓ.emits) = AC.tryHead sp (eraseState e.acPre) (eraseFrame ℓ.frame) t
          (r.2.ownKey y) := by
  let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have haw := awake t (by
    have hs' : ((s - 1 : Nat) : Time) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have hm := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 4 * r.1.ΔAC by positivity)
    exact hm.trans (le_add_of_nonneg_right hΔ.le)) le_rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total y t ht horizon honest haw)
  let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st t
    (mempool r.2.inbox y t)
  let sp := Family.params L
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC sp).onTick L.key L.node.ac f t
  have hlog : (eventLog r y i)[0]? =
      some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y i t hi haw (localDuty_selected hv y)
  have hphase : t = sp.ts s + sp.Δ := rfl
  have hslot : sp.slot t = s := by
    apply ProtocolBlocks.slot_of_mem sp s <;> rw [hphase]
    · have hp := sp.toParams.hΔ
      linarith
    · simp only [Goldilocks.AC.ACParams.ts]
      push_cast
      have hp := sp.toParams.hΔ
      linarith
  have hjoin : AC.joined sp (eraseState L.node.ac) t := by
    unfold AC.joined
    rw [hslot, show (s : Int) - 1 = ((s - 1 : Nat) : Int) by omega]
    exact restart_le_of_awake_tick hv hi awake
  have hkey : L.key = r.2.ownKey y := FGProjection.RunCuts.key_stateBefore r.2
    (Fintype.card_pos_iff.mpr ⟨y⟩) i y
  refine ⟨i, _, _, hi, hlog, rfl, rfl, hslot, hjoin, ?_⟩
  change (z.1, z.2) = AC.tryHead sp (eraseState L.node.ac) (eraseFrame f) t (r.2.ownKey y)
  rw [Prod.eta, ← hkey]
  change AC.tick sp (eraseState L.node.ac) (eraseFrame f) t L.key = _
  simp only [AC.tick, hslot, ite_eq_right (not_not_intro hjoin), ite_eq_left hphase]

/-- A selected holder's cast by the timeout covers a pre-stop origin on any
later label whose voting phase still lies before the stop. -/
theorem outage_prefix_seat_cast (hv : (epbsSystem ep V).Valid r)
    {b₀ : Time}
    (kernel : PrefixKernel r b₀) {σ s : Nat} {P a : Node} (origin : OriginBy r b₀ σ P)
    (below : RunExtends r a P) (later : σ < s) {k : Fin (Fintype.card V)}
    (seat : k ∈ r.2.sel (.c1 s)) :
    let u : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
    1 ≤ s → u ≤ r.2.horizon → u ≤ b₀ → r.2.point.HonestAt (r.2.key k) u →
    r.2.point.AwakeOnClosed (r.2.key k) (4 * r.1.ΔAC * (s - 1 : Nat)) u →
    ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      evtTime r i ≤ u ∧ RunExtends r a v.target := by
  intro u hs horizon stop honest awake
  have hkey : r.2.ownKey (r.2.key k) = k := r.2.key.symm_apply_apply k
  obtain ⟨m, _, _, hm, _⟩ := outage_holder_timeout_logged hv hs horizon honest awake
  have hr := restart_le_of_awake_tick hv hm awake
  rw [show (((s - 1 : Nat) : Time)) = ((s : Int) - 1 : Int) by
    exact_mod_cast (show ((s - 1 : Nat) : Int) = (s : Int) - 1 by omega)] at hr
  obtain ⟨v, i, _, hem, hvk, rfl⟩ := seat_casts_by_deadline hv hm (hkey.symm ▸ seat) hr honest
  obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
  obtain ⟨_, ht, _, hd⟩ := head_cast_sends hv hq hvq
  rw [← ht] at hh
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq (ht ▸ hh)
  exact ⟨i, v, q, hvk.trans hkey, rfl, hq, hvq, hh, hd,
    below.trans (kernel.voteLine σ P origin _ i p v hp (hd.trans stop) later)⟩

open Classical in
/-- Event `i` of `y` is the regular gate of slot `s`: its first call `e` is the joined tick at
`ts s + 6Δ`, which runs the regular update of `s` on the state and frame of the cut, and so
consumes every HEAD of the slot and every envelope of a block in its frame. -/
structure RegularGate (r : (epbsSystem ep V).Run) (y : V) (i s : Nat)
    (e : LogEntry (Family.params (Reads.atCut r y i)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))) : Prop where
  tick : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
  log : (eventLog r y i)[0]? = some e
  cut : e.cut = .ac ℓ
  call : ℓ.call = .tick
  joined : AC.joined (Family.params (Reads.atCut r y i)) (eraseState e.acPre) (evtTime r i)
  slot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = s + 1
  locks : e.acPost.locks = (AC.regular (Family.params (Reads.atCut r y i)) (eraseState e.acPre)
    (eraseFrame ℓ.frame) (evtTime r i) s).locks
  saved : e.acPost.saved = (AC.regular (Family.params (Reads.atCut r y i)) (eraseState e.acPre)
    (eraseFrame ℓ.frame) (evtTime r i) s).saved
  latestConfirmed : e.acPost.latestConfirmed = (AC.regular (Family.params (Reads.atCut r y i))
    (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r i) s).latestConfirmed
  heads : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e (evtTime r i) (.head v)
  envelopes : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
    Consumes e (evtTime r i) (.envelope P)
  preLocks : e.acPre.locks = (Reads.atCut r y i).node.ac.locks
  preConfirmed : e.acPre.latestConfirmed = (Reads.atCut r y i).node.ac.latestConfirmed
  frame : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node

open Classical in
/-- The tick at `ts s + 6Δ` of a validator awake since `ts s` is the regular gate of `s`. -/
theorem regular_gate_of_tick (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hi : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) :
    ∃ e ℓ, RegularGate r y i s e ℓ := by
  let g : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  have hg : evtTime r i = g := evtTime_of_getElem hi
  let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st g (mempool r.2.inbox y g)
  let sp := Family.params L
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC sp).onTick L.key L.node.ac f g
  have hlog : (eventLog r y i)[0]? =
      some ⟨.duty (.tick g), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y i g hi (hv.tick_awake _ _ (List.mem_of_getElem? hi))
      (localDuty_selected hv y)
  obtain ⟨hslot, hphase⟩ : sp.slot g = s + 1 ∧ g = sp.ts (sp.slot g) + 2 * sp.Δ :=
    batch_regularPhase (r := r) y i s
  rw [hslot] at hphase
  have hjoin : AC.joined sp (eraseState L.node.ac) g := by
    unfold AC.joined
    rw [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]
    exact restart_le_of_awake_tick hv hi awake
  obtain ⟨hl, hs, hr⟩ := AC.tick_keeps_regular L.key hjoin hslot hphase (Φ := eraseFrame f)
  obtain ⟨q, hq, hqs⟩ := AC.tick_reads_regular_head L.key hjoin hslot hphase (Φ := eraseFrame f)
  refine ⟨_, _, hi, hlog, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> rw [hg]
  · exact hjoin
  · exact hslot
  · exact hl
  · exact hs
  · exact hr
  · exact fun v hvslot => ⟨_, rfl, hjoin, Or.inl ⟨q, hq, hqs.trans hvslot.symm⟩⟩
  · exact fun B hB P hP => ⟨_, rfl, hjoin, Or.inl (List.ne_nil_of_mem hq), B, hB, hP⟩

/-- A gate within the horizon is an actual event of a validator awake since `ts s` and honest. -/
private theorem regular_gate_of_awake (hv : (epbsSystem ep V).Valid r) {y : V} (s : Nat) {t : Time}
    (ht : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t) (horizon : t ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y t) (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) t) :
    ∃ i e ℓ, RegularGate r y i s e ℓ := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)
    (by positivity) (ht.trans horizon) (fun hf => honest (r.2.point.faultyAt_mono ht hf))
    (awake _ (by linarith) ht))
  exact ⟨i, regular_gate_of_tick hv hi fun u hu hg => awake u hu (hg.trans ht)⟩

open Classical in
/-- A gate within the horizon is an actual first AC call, not just a time. Its
post-state keeps the regular update of label `s`; later calls are not covered. -/
theorem regular_gate_logged (hv : (epbsSystem ep V).Valid r) {y : V} (s : Nat) {t : Time}
    (ht : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t) (horizon : t ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y t)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) t) :
    let g : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    ∃ i e ℓ, i < ((epbsSystem ep V).trace r).endCut t ∧ evtTime r i = g ∧
      r.2.events[i]? = some (.tick y g) ∧ (eventLog r y i)[0]? = some e ∧
      e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      AC.joined sp A g ∧ sp.slot g = s + 1 ∧
        e.acPost.locks = (AC.regular sp A Φ g s).locks ∧
        e.acPost.saved = (AC.regular sp A Φ g s).saved ∧
        (∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e g (.head v)) ∧
        (∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
          Consumes e g (.envelope P)) ∧
        e.acPost.latestConfirmed = (AC.regular sp A Φ g s).latestConfirmed ∧
        e.acPre.locks = (Reads.atCut r y i).node.ac.locks ∧
        e.acPre.latestConfirmed = (Reads.atCut r y i).node.ac.latestConfirmed ∧
        ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node := by
  intro g
  obtain ⟨i, e, ℓ, G⟩ := regular_gate_of_awake hv s ht horizon honest awake
  have hg : evtTime r i = g := evtTime_of_getElem G.tick
  rw [← hg]
  exact ⟨i, e, ℓ, Nat.le_findGreatest (List.getElem?_eq_some_iff.mp G.tick).1 (hg.trans_le ht),
    rfl, hg ▸ G.tick, G.log, G.cut, G.call, G.joined, G.slot, G.locks, G.saved, G.heads,
    G.envelopes, G.latestConfirmed, G.preLocks, G.preConfirmed, G.frame⟩

open Classical ProtocolBlocks in
/-- Each row used by a slow writer has its own earlier joined pre-stop call.
The holder's wake interval need only reach the start of the row's slot. -/
theorem outage_saved_row_logged (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {y : V} {j σ s q : Nat}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))) :
    let sp := clock ep (Model.pubOf r.1) hn
    b₀ ≤ r.2.horizon → sp.ts σ ≤ T → coverLabel sp b₀ - 1 ≤ s → s ≤ coverLabel sp b₀ →
    (s : Int) - ep.k < q → q < s →
    r.2.point.AwakeOnClosed y (outageWinStart sp b₀ r.2.horizon) (evtTime r j) →
    r.2.point.HonestAt y (evtTime r j) →
    σ < q ∧ 0 < q ∧ 4 * r.1.ΔAC * q + 6 * r.1.ΔAC ≤ b₀ ∧
      ∃ i < j, ∃ e ℓ, RegularGate r y i q e ℓ := by
  intro sp hhor hσ hs₀ hs₁ hq₀ hq₁ awake honest
  obtain ⟨hσq, hq, hw, hpre, hbefore⟩ := outage_saved_row_window hout hn hhor hσ hs₀ hs₁ hq₀ hq₁
  have hg : sp.ts q + 6 * sp.Δ < evtTime r j := (evtTime_of_getElem he).symm ▸ hbefore
  obtain ⟨i, e, ℓ, G⟩ := regular_gate_of_awake hv q le_rfl (hpre.trans hhor)
    (fun hf => honest (r.2.point.faultyAt_mono hg.le hf))
    (fun u hu hg' => awake u (hw.trans hu) (hg'.trans hg.le))
  exact ⟨hσq, hq, hpre, i, lt_of_evtTime_lt hv (List.getElem?_eq_some_iff.mp G.tick).1
    ((evtTime_of_getElem G.tick).trans_lt hg), e, ℓ, G⟩

open Classical ProtocolBlocks in
/-- A holder cast through the cover lock's expiry has an actual earlier joined
regular call at the selected writer gate. The cast's position within its event
does not matter: the writer's event is strictly earlier. -/
theorem outage_holder_writer_logged (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {j : Nat} {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v j)
    (stop : b₀ < evtTime r j) :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₀ := coverLabel sp b₀
    let w := outageWinStart sp b₀ r.2.horizon
    let y := r.2.key v.signer
    r.2.point.AwakeOnClosed y w (evtTime r j) →
    (∀ u ≤ evtTime r j, r.2.point.HonestAt y u) → v.slot ≤ j₀ + ep.k →
    ∃ s, j₀ - 1 ≤ s ∧ s ≤ j₀ ∧ T < sp.ts s ∧ w ≤ sp.ts s ∧ sp.slot (evtTime r j) ≤ s + ep.k ∧
      ∃ i < j, ∃ e ℓ, RegularGate r y i s e ℓ := by
  intro sp j₀ w y awake honest hexp
  obtain ⟨hstart, hend⟩ := emittedAt_time hv hem
  obtain ⟨_, live, later, hw, hgate⟩ := outage_holder_writer_slot hout hn stop hstart hend hexp
  have hslot : sp.slot (evtTime r j) = v.slot := by
    apply slot_of_mem sp v.slot hstart
    apply hend.trans_lt
    simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have := r.1.ΔAC_pos
    change 4 * r.1.ΔAC * (v.slot : Nat) + r.1.ΔAC <
      4 * r.1.ΔAC * (v.slot : Nat) + 4 * r.1.ΔAC
    linarith
  have hg := hgate.le
  obtain ⟨i, e, ℓ, G⟩ := regular_gate_of_awake hv _ le_rfl
    (hg.trans (evtTime_bounds hv (emittedAt_lt_length hv hem)).2)
    (honest _ hg) (fun u hu hgu => awake u (hw.trans hu) (hgu.trans hg))
  let s := if v.slot ≤ j₀ - 1 + ep.k then j₀ - 1 else j₀
  have hs : j₀ - 1 ≤ s ∧ s ≤ j₀ := by dsimp only [s]; split <;> omega
  exact ⟨s, hs.1, hs.2, later, hw, by rwa [hslot], i, lt_of_evtTime_lt hv
    (List.getElem?_eq_some_iff.mp G.tick).1 ((evtTime_of_getElem G.tick).trans_lt hgate), e, ℓ, G⟩

open Classical in
/-- The successful tally of a gate, not the vetoed confirmation record, is the row
available to a later gate, even if the validator restarted in between. -/
theorem regular_result_at_later_gate (hv : (epbsSystem ep V).Valid r) {y : V} {q s i j : Nat}
    (hq : 0 < q) (hij : i < j) {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    {f : LogEntry (Family.params (Reads.atCut r y j))}
    {κ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (G : RegularGate r y i q e ℓ) (G' : RegularGate r y j s f κ) {a : Node}
    (hresult : let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      Confirmation.getConfirmation Φ q { A.headView Φ q ⊤ with
        support := (A.headView Φ q (.of (sp.ts q + 2 * sp.Δ))).support } = some a) :
    f.acPre.saved q = some a := by
  have first := first_call_of_tick hv G.tick (hv.tick_awake _ _ (List.mem_of_getElem? G.tick)) G.log
  have first' :=
    first_call_of_tick hv G'.tick (hv.tick_awake _ _ (List.mem_of_getElem? G'.tick)) G'.log
  rw [first'.1.2.2.2.2, saved_eq_after_gate hv y hq hij
    (List.getElem?_eq_some_iff.mp G'.tick).1.le G.tick, first.2.2, G.saved]
  rw (config := { transparency := .default }) [AC.regular_saved, Function.update_self]
  exact hresult

/-- After restarts no later than `w`, relay of an event no later than `T` ends by `max T w + Δ`. -/
private theorem deadline_le_of_restart {y : V} {j : Nat} {e T w : Time}
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hT : e ≤ T) :
    deadline r y j e r.1.ΔAC ≤ max T w + r.1.ΔAC := by
  unfold deadline
  cases h : lastRestart r y j with
  | none => exact add_le_add_left (hT.trans (le_max_left ..)) _
  | some u => exact add_le_add_left (max_le_max hT (restart u h)) _

/-- Apply pre-stop service to an envelope consumed by the chosen call. -/
theorem oldEnvelope_retained_before_deadline {x y : V} {i j q : Nat} {b₀ T w : Time}
    {P : Envelope (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (hv : (epbsSystem ep V).Valid r) (pre : ACServiceBefore r b₀)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ SendOrAdmitAt r x i (.envelope P) ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (huse : (eventLog r y j)[q]? = some use) (consumes : Consumes use (evtTime r j) (.envelope P))
    (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (hstop : max T w + r.1.ΔAC ≤ b₀) (hcall : max T w + r.1.ΔAC ≤ evtTime r j) :
    ∃ e₀ < max T w + r.1.ΔAC, (P, e₀) ∈ use.acPre.envelopes := by
  obtain ⟨hx, hsrc, hi, hiT⟩ := source
  have hd := deadline_le_of_restart restart hiT
  obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ := pre.served hx hsrc hi
    honest huse consumes.choose_spec.1 (hd.trans hstop) (hd.trans hcall)
  obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
  obtain ⟨u, hu, hmem⟩ := hretain consumes
  have hkj : k ≤ j := hk.elim Nat.le_of_lt (fun h => h.1.le)
  exact ⟨u, hu.trans_le ((Family.deadline_mono hv hkj _ _).trans hd), hmem⟩

/-- A block accepted before the first call of an event is in the store and the stamped AC pool
of the event's cut. -/
private theorem stored_of_accepted_before_call (hv : (epbsSystem ep V).Valid r) {y : V}
    {k p j : Nat} {B : Beacon (Fintype.card V)} {a : LogEntry (Family.params (Reads.atCut r y k))}
    (hk : Earlier k p j 0) (hlog : (eventLog r y k)[p]? = some a)
    (hcut : a.cut = .fg (.block B true)) :
    k ≤ j ∧ B ∈ (Reads.atCut r y j).node.fg.tree ∧
      ∃ u ≤ evtTime r k, (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hkj : k < j := hk.elim id fun h => (Nat.not_lt_zero _ h.2).elim
  have hke := (isCall_of_log_index (List.getElem?_eq_some_iff.mp hlog).1).1
  have hB := Family.accept_tree hv ⟨hke, a, List.mem_of_getElem? hlog, hcut⟩
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv y hke hkj hB
  exact ⟨hkj.le, Family.fg_blocks_mono hv y hkj hB, u, hut, hu⟩

/-- Restored service gives an exact, pre-deadline HEAD stamp at a consuming
first call when the signer is still honest at the receiver's cut. -/
theorem restored_head_stamp_at_first_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} {b₁ : Time} {v : HeadVote (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (post : PostStopService r b₁)
    (honestSource : r.2.point.HonestAt x (evtTime r i)) (source : SendOrAdmitAt r x i (.head v))
    (honestSigner : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (heads : use.acPre.heads = (Reads.atCut r y j).node.ac.heads)
    (consumes : Consumes use (evtTime r j) (.head v))
    (hd : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ evtTime r j) :
    ∃ u < deadline r y j (max (evtTime r i) b₁) r.1.ΔAC, (v, u) ∈ use.acPre.heads := by
  have hq := (List.getElem?_eq_some_iff.mp huse).1
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at huse
  obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ :=
    post.message x i (.head v) honestSource source y j 0 honest hq hd
  obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
  have hk' : k < j := hk.elim id fun h => (Nat.not_lt_zero _ h.2).elim
  have hret := hretain consumes
  change Pool.counts (use'.acPre.heads.filter fun e =>
    e.2 < deadline r y k (max (evtTime r i) b₁) r.1.ΔAC) v at hret
  rw [heads] at hret ⊢
  obtain ⟨u, hu, hmem⟩ := stamped_head_atCut_of_honest hv hj.le honestSigner hret
  exact ⟨u, hu.trans_le (Family.deadline_mono hv hk'.le _ _), hmem⟩

/-- At the regular gate of a restored slot, a send by the vote deadline has recipient deadline at
most the early resolution cutoff, even if the awake reader restarted at the slot start itself. -/
theorem restored_regular_deadline (hv : (epbsSystem ep V).Valid r)
    {y : V} {j s : Nat} {b₁ sent : Time}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hsent : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    deadline r y j (max sent b₁) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
  let a : Time := 4 * r.1.ΔAC * s
  have hr := Family.deadline_le (r := r) (y := y) (k := j) (τ := max sent b₁)
    (δ := r.1.ΔAC) (S := a) (fun k hkj hR => by
      obtain ⟨w, hw⟩ := Family.restart_event hv hR
      have hne : k ≠ j := by
        rintro rfl
        rw [he] at hw
        cases hw
      rw [evtTime_of_getElem hw]
      exact WithBot.coe_le_coe.mp
        ((le_restartTime_atCut hv y j k (lt_of_le_of_ne hkj hne) w hw).trans
          (restart_le_of_awake_tick hv he haw)))
  apply hr.trans
  have hΔ := r.1.ΔAC_pos
  have hb : max (max sent b₁) a ≤ a + r.1.ΔAC :=
    max_le (max_le hsent hrestore) (le_add_of_nonneg_right hΔ.le)
  change _ ≤ a + 2 * r.1.ΔAC
  linarith

/-- At an awake tick's first call, a target above the finalized tip is in the
logged frame once it is in the receiver's store. -/
private theorem mem_tick_frame_of_ancestor (clean : CleanRun r) {y : V} {j : Nat} {t : Time}
    {B : Beacon (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ) (hy : HonestCut r y j)
    (hB : B ∈ (Reads.atCut r y j).node.fg.tree)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    B ∈ ℓ.frame.tree := by
  rw [(first_call_of_tick clean.1 he haw huse).2.1 ℓ hcut]
  exact ⟨hB, ProtocolBlocks.anc_of_anc_universe
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1 (honestBlocks_coherent clean)
    (fun _ => honestBlocks_of_cut clean.1 hy) ha hB⟩

/-- A block of the initial store is held and stamped `0` at every cut of every validator. -/
theorem initialBlock_at_cut (hv : (epbsSystem ep V).Valid r)
    {x y : V} {j : Nat} {B : Beacon (Fintype.card V)}
    (hg : B ∈ (Reads.atCut r x 0).node.fg.tree) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧
      (eraseBlock B, 0) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hy : B ∈ (Reads.atCut r y 0).node.fg.tree := hg
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 B hy
  change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
    (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
  obtain rfl : u = 0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
  exact ⟨Family.fg_blocks_mono hv y (Nat.zero_le j) hy,
    Family.blocks_persist hv y (Nat.zero_le j) hu⟩

/-- The first awake tick call retains the previous cut's stamped input pools. -/
theorem tick_first_payload_state (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) :
    use.acPre.envelopes = (Reads.atCut r y j).node.ac.envelopes ∧
    use.acPre.observations = (Reads.atCut r y j).node.ac.observations ∧
    use.acPre.blocks = (Reads.atCut r y j).node.ac.blocks ∧
    use.acPre.heads = (Reads.atCut r y j).node.ac.heads :=
  let h := (first_call_of_tick hv he haw huse).1
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The first call of event `j` holds, stamped before `c`, everything it consumes that honest
nodes sent or accepted by the time `τ`. -/
private structure ServedCall (r : (epbsSystem ep V).Run) (y : V) (j : Nat)
    (use : LogEntry (Family.params (Reads.atCut r y j))) (c τ : Time) : Prop where
  head : ∀ x i v, r.2.point.HonestAt x (evtTime r i) → 0 ≤ evtTime r i → evtTime r i ≤ τ →
    SendOrAdmitAt r x i (.head v) → r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j) →
    Consumes use (evtTime r j) (.head v) → ∃ u < c, (v, u) ∈ use.acPre.heads
  block : ∀ x i B, r.2.point.HonestAt x (evtTime r i) → 0 ≤ evtTime r i → evtTime r i ≤ τ →
    AcceptAt r x i B → Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
    B ∈ (Reads.atCut r y j).node.fg.tree ∧
      ∃ u < c, (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks
  envelope : ∀ x i P, r.2.point.HonestAt x (evtTime r i) → 0 ≤ evtTime r i → evtTime r i ≤ τ →
    SendOrAdmitAt r x i (.envelope P) → Consumes use (evtTime r j) (.envelope P) →
    ∃ u < c, (P, u) ∈ use.acPre.envelopes

/-- Service before the stop serves the gate, which itself can occur after the stop. -/
private theorem servedCall_of_outage_service (hv : (epbsSystem ep V).Valid r) {b₀ : Time}
    (pre : ACServiceBefore r b₀) {y : V} {j : Nat} {t w c T : Time}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (early : max T w + r.1.ΔAC ≤ c) (call : c ≤ evtTime r j) :
    ServedCall r y j use c T where
  head x i v hx h₀ hiT hsend hsigner consumes := by
    have hd := deadline_le_of_restart restart hiT
    obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ := pre.served hx hsend h₀ honest huse
      consumes.choose_spec.1 (hd.trans stop) (hd.trans (early.trans call))
    obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
    have hheads := (tick_first_payload_state hv he haw huse).2.2.2
    obtain ⟨u, hu, hmem⟩ := stamped_head_atCut_of_honest hv
      (List.getElem?_eq_some_iff.mp he).1.le hsigner
      (by simpa only [RetainedBefore, hheads] using hretain consumes)
    have hkj : k ≤ j := hk.elim Nat.le_of_lt fun h => h.1.le
    exact ⟨u, hu.trans_le ((Family.deadline_mono hv hkj _ _).trans (hd.trans early)),
      hheads.symm ▸ hmem⟩
  block x i B hx h₀ hiT hA ha := by
    have hd := deadline_le_of_restart restart hiT
    obtain ⟨k, p, a, hk, hlog, hcut, htime⟩ := pre.accepted hx hA h₀ honest
      (List.getElem?_eq_some_iff.mp huse).1 (hd.trans stop) (hd.trans (early.trans call)) ha
    obtain ⟨hkj, hB, u, hu, hb⟩ := stored_of_accepted_before_call hv hk hlog hcut
    exact ⟨hB, u, (hu.trans_lt htime).trans_le
      ((Family.deadline_mono hv hkj _ _).trans (hd.trans early)), hb⟩
  envelope x i P hx h₀ hiT hs consumes := by
    obtain ⟨u, hu, hP⟩ := oldEnvelope_retained_before_deadline hv pre ⟨hx, hs, h₀, hiT⟩ huse
      consumes honest restart stop (early.trans call)
    exact ⟨u, hu.trans_le early, hP⟩

/-- Service after the stop serves the gate of a restored slot: every vote of the slot, and what it
rests on, arrives before the early resolution cutoff. -/
private theorem servedCall_of_post_stop_service (hv : (epbsSystem ep V).Valid r) {b₁ : Time}
    (post : PostStopService r b₁) {y : V} {j s : Nat}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j)) :
    ServedCall r y j use (4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (4 * r.1.ΔAC * s + r.1.ΔAC) := by
  have hΔ := r.1.ΔAC_pos
  have hd {sent : Time} (ht : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :=
    restored_regular_deadline hv he haw hrestore ht
  have hcall : (4 * r.1.ΔAC * s + 2 * r.1.ΔAC : Time) ≤ evtTime r j := by
    rw [evtTime_of_getElem he]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by decide) hΔ.le) _
  have hq := (List.getElem?_eq_some_iff.mp huse).1
  refine ⟨fun x i v hx _ hi hs hsigner consumes => ?_, fun x i B hx _ hi hA ha => ?_,
    fun x i P hx _ hi hs consumes => ?_⟩
  · obtain ⟨u, hu, hv⟩ := restored_head_stamp_at_first_call hv post hx hs hsigner huse honest
      (tick_first_payload_state hv he (haw _ (by linarith) le_rfl) huse).2.2.2 consumes
      ((hd hi).trans hcall)
    exact ⟨u, hu.trans_le (hd hi), hv⟩
  · obtain ⟨k, p, a, hk, hlog, hcut, htime⟩ :=
      post.relay x i B hx hA y j 0 honest hq ((hd hi).trans hcall) ha
    obtain ⟨hkj, hB, u, hu, hb⟩ := stored_of_accepted_before_call hv hk hlog hcut
    exact ⟨hB, u, (hu.trans_lt htime).trans_le
      ((Family.deadline_mono hv hkj _ _).trans (hd hi)), hb⟩
  · obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ :=
      post.message x i (.envelope P) hx hs y j 0 honest hq ((hd hi).trans hcall)
    obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
    obtain ⟨u, hu, hmem⟩ := hretain consumes
    have hkj : k ≤ j := hk.elim Nat.le_of_lt fun h => h.1.le
    exact ⟨u, hu.trans_le ((Family.deadline_mono hv hkj _ _).trans (hd hi)), hmem⟩

private theorem preCut_of_strict_time (hv : (epbsSystem ep V).Valid r)
    {j k : Nat} (hk : k ≤ r.2.events.length) (hkt : r.2.cutTime k < evtTime r j) : k ≤ j := by
  by_contra! h
  have trace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact (not_le_of_gt hkt) (trace.cutTime_mono (j + 1) k h hk)

/-- A sample already present at an engine cut strictly before the tick reaches
the first logged call, including after an intervening restart. -/
theorem sample_pre_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {j k : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use)
    (hk : k ≤ r.2.events.length) (hkt : r.2.cutTime k < evtTime r j) :
    Reads.samples (Reads.atCut r y k).node.ac ⊆ use.acPre.observations := by
  rw [(tick_first_payload_state hv he haw huse).2.1]
  exact samples_mono r.2 y (preCut_of_strict_time hv hk hkt)

open Classical in
/-- A durable receipt before the outage deadline lets sample service produce an
actual earlier cut with FULL readiness, independently of the cast's call index. -/
theorem full_ready_cut_of_early_envelope {avail : PayloadId → Time → Prop}
    (hS : SampleService r avail) {y : V} {T w e : Time}
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (binds : P.Binds B id) (available : avail (payloadId B) T) (hw : 0 ≤ w)
    (held : (P, e) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (early : e < max T w + r.1.ΔAC) (horizon : max T w + r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (max T w + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y w (max T w + r.1.ΔAC)) :
    ∃ k ≤ r.2.events.length, r.2.cutTime k < max T w + r.1.ΔAC ∧
      ReadyPayload B (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id := by
  let es := (Reads.atCut r y r.2.events.length).node.ac.envelopes.toFinset.filter
    fun p : Envelope (Fintype.card V) × Time => p.1 = P
  have emem : (P, e) ∈ es := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr held, rfl⟩
  obtain ⟨⟨P', e₀⟩, hmem, hmin⟩ := es.exists_min_image Prod.snd ⟨_, emem⟩
  obtain ⟨hheld, hEq⟩ := Finset.mem_filter.mp hmem
  change P' = P at hEq
  subst P'
  have hfirst : ∀ u, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ u :=
    fun u hu => hmin (P, u) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, rfl⟩)
  have he₀ : e₀ ≤ max T w + r.1.ΔAC - 1 := by
    have hlt := (hfirst e held).trans_lt early
    unfold Time at *
    omega
  obtain ⟨k, hk, _, hlt, hP, u, _, hu⟩ := sample_before_of_service hS binds available hw
    (List.mem_toFinset.mp hheld) hfirst he₀ horizon honest awake
  refine ⟨k, hk, hlt, P, ⟨e₀, hP⟩, binds, u, ?_⟩
  rw [← envelopePayload_eq, ← payloadId_of_binds binds]
  exact hu

open Classical in
/-- A pre-stop relay deadline at most `max T w + Δ` gives the early sample
branch. This leaves even a one-delay window sufficient, without needing slack
for a second full delay after the envelope arrives. -/
theorem full_ready_pre_tick_of_service {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (hS : SampleService r avail) {b₀ T w : Time}
    (pre : ACServiceBefore r b₀) {x y : V} {i j : Nat} {t : Time}
    {use : LogEntry (Family.params (Reads.atCut r y j))} {P : Envelope (Fintype.card V)}
    {B : Beacon (Fintype.card V)} (binds : P.Binds B id) (available : avail (payloadId B) T)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ SendOrAdmitAt r x i (.envelope P) ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (consumes : Consumes use (evtTime r j) (.envelope P))
    (hh : r.2.point.HonestAt y (evtTime r j)) (hw : 0 ≤ w)
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j)) :
    ReadyPayload B use.acPre.holds (fun p => ∃ u < evtTime r j,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e, hearly, hP⟩ :=
    oldEnvelope_retained_before_deadline hv pre source huse consumes hh restart stop call
  have hPj := (tick_first_payload_state hv he haw huse).1 ▸ hP
  have hPf := envelope_mono r.2 hv y hj.le le_rfl hPj
  obtain ⟨k, hk, hlt, P', ⟨e', hP'⟩, hb, u, hu⟩ :=
    full_ready_cut_of_early_envelope hS binds available hw hPf hearly
    (call.trans (evtTime_bounds hv hj).2)
    (fun hf => hh (r.2.point.faultyAt_mono call hf))
    (fun z hz hw' => awake z hz (hw'.trans call))
  have hkj := preCut_of_strict_time hv hk (hlt.trans_le call)
  refine ⟨P', ⟨e', ?_⟩, hb, u, ?_, sample_pre_tick hv he haw huse hk (hlt.trans_le call) hu⟩
  · rw [(tick_first_payload_state hv he haw huse).1]
    exact envelope_mono r.2 hv y hkj hj.le hP'
  · exact ((sample_time_le_cut r.2 hv y hk hu).trans_lt hlt).trans_le call

/-- A binding envelope and sample retained after an old honest event supply
both the pre-stop envelope admission and availability at the source time. -/
theorem full_source_of_ready
    (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon)
    (ready : ReadyPayload C (Reads.atCut r x (i + 1)).node.ac.holds
      (Reads.atCut r x (i + 1)).node.ac.sampled id) :
    ∃ P j, P.Binds C id ∧ availFromSamples r (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨P, held, hb, u, hu⟩ := ready
  obtain ⟨j, hji, hs⟩ := Family.envelope_admitted hv x held
  have hjle := evtTime_mono hv (Nat.lt_succ_iff.mp hji) hi
  have hj : j < r.2.events.length := hji.trans_le hi
  have hev := List.getElem?_eq_getElem hj
  have hj0 := (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  rw [← evtTime_of_getElem hev] at hj0
  have hu' : (payloadId C, u) ∈ Reads.samples (Reads.atCut r x (i + 1)).node.ac := by
    rw [payloadId_of_binds hb, envelopePayload_eq]
    exact hu
  have huT := (sample_time_le_cut r.2 hv x hi hu').trans hiT
  exact ⟨P, j, hb, (relayed_of_valid hv).1.1 _ _ _
    ((relayed_of_valid hv).2 x (i + 1) hi hx _ _ hu') huT hT,
    fun h => hx (r.2.point.faultyAt_mono hjle h), hs, hj0, hjle.trans hiT⟩

/-- Clean run ancestry ending at a held root is present in the holder's
durable FG store. -/
theorem run_extends_in_heldTree (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {x : V} {i : Nat} (hi : HonestCut r x i)
    {a b : Node} (h : RunExtends r a b)
    (hb : ∃ B ∈ (Reads.atCut r x i).node.fg.tree, B.root = b.root) :
    Extends ⟨eraseBlock '' (Reads.atCut r x i).node.fg.tree,
      eraseBlock (Goldilocks.Node.frame (Reads.atCut r x i).node).F, ∅⟩ a b := by
  obtain ⟨B, hB, hBr⟩ := hb
  have hs := storeFrame_tree (r := r) x i
  have hB' : eraseBlock B ∈ (storeFrame r x i).tree := by
    rw [hs]
    exact ⟨B, hB, rfl⟩
  refine Relation.ReflTransGen.mono ?_ _ _
    (extends_store_of_run ⟨hv, clean⟩ hi ⟨_, hB', hBr⟩ h).1
  rintro u w ⟨C, hC, hCr, he⟩
  rw [hs] at hC he
  exact ⟨C, hC, hCr, he⟩

/-- At an honest outage cut, a held beacon on the protected line stays viable.
Refined source compatibility covers every honest progress
row, so the FG counting argument does not require the healthy reset. -/
theorem outage_fg_viable_of_live_fast (clean : CleanRun r) (hfail : FaultyShort r)
    {v : V} {i : Nat} (hi : HonestCut r v i)
    {p : Node} (locks : OutageLiveFastCompatible r p i) {P W : Beacon (Fintype.card V)} :
    let st := (Reads.atCut r v i).node.fg
    P ∈ st.tree → P.root = p.root → W ∈ st.tree → st.Anc st.F W → st.Anc W P →
    W ∈ st.toFrame.viableTree st.tree := by
  intro st hP hp hW hF hWP
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  refine ProtocolBlocks.mem_viableTree_of_line hr
      (certRows_atCut clean hfail hi) 0 (fun _ _ _ _ hrow _ E hE he => ?_)
    hW hF hWP (Goldilocks.Store.entry_input hr W.root).1
  have sub : st.tree ⊆ HonestBlocks r := fun _ => honestBlocks_of_cut clean.1 hi
  have anc {A B : Beacon (Fintype.card V)} {a b : Node} (hA : A ∈ st.tree) (hB : B ∈ st.tree)
      (ha : A.root = a.root) (hb : B.root = b.root) (h : RunExtends r a b) : st.Anc A B :=
    ProtocolBlocks.anc_of_anc_universe hr (honestBlocks_coherent clean) sub
      (honest_anc_of_runExtends clean.1 clean.2 h (sub hA) ha (sub hB) hb) hB
  rcases outage_honest_row_compatible clean locks hrow with h | h
  · exact Or.inr (anc hP hE hp he h)
  · exact Or.inl (anc hE hP he hp h)

/-- The target of an honest HEAD is backed by the sender's genesis block or an
actual acceptance no later than its cast. -/
theorem head_tally_target_source (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {v : HeadVote (Fintype.card V)} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r x i) (hvq : q.emittedHead = some v)
    (hx : r.2.point.HonestAt x (evtTime r i)) :
    ∃ B ∈ (Reads.atCut r x (i + 1)).node.fg.tree, B ∈ HonestBlocks r ∧
      eraseBlock B ∈ q.frame.tree ∧ B.root = v.target.root ∧
      (B ∈ (Reads.atCut r x 0).node.fg.tree ∨ ∃ k ≤ i,
        r.2.point.HonestAt x (evtTime r k) ∧ AcceptAt r x k B ∧
        0 ≤ evtTime r k ∧ evtTime r k ≤ evtTime r i) := by
  obtain ⟨ev, hev, _⟩ := cast_event r hv hq hvq
  have hi := (List.getElem?_eq_some_iff.mp hev).1
  obtain ⟨A, self, em, hem, hm, _, _⟩ := head_cast_payload_at_next_cut r hv hq hvq
  obtain ⟨C, hC, hCr⟩ :=
    tryHead_target_root A _ _ self (cast_frame_F_mem r hv hq hvq) em hem v hm
  obtain ⟨B, hB, rfl⟩ := (tally_frame_retained r.2 hv x i hi q hq).2 hC
  refine ⟨B, hB, honestBlocks_of_cut hv ⟨hi, hx⟩ hB, hC, hCr, ?_⟩
  rcases Family.tree_first x hB with hg | ⟨k, hk, hnot, hnew⟩
  · exact Or.inl hg
  have hki : k ≤ i := Nat.le_of_lt_succ hk
  have hle := evtTime_mono hv hki hi
  obtain ⟨haccept, _⟩ := Family.new_block hv x hnot hnew
  exact Or.inr ⟨k, hki, fun hf => hx (r.2.point.faultyAt_mono hle hf), haccept,
    (evtTime_bounds hv haccept.1).1, hle⟩

/-- Every FULL ancestor of an old honest HEAD has a pre-stop source. If it is the target itself,
the cast's own readiness check gives the envelope and sample. A strict ancestor has a FULL child
in the sender's store, whose first acceptance gives them, even if the cast frame pruned it. -/
theorem full_source_of_head_tally_run
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r) {x : V} {i : Nat}
    {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : RunExtends r ⟨C.root, .full⟩ v.target) :
    ∃ P j, P.Binds C id ∧ availFromSamples r (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  have hi := (head_cast_sends hv hq hvq).1.2.1
  have inj := honestBlocks_root_inj ⟨hv, clean⟩
  obtain ⟨B, hB, hBH, hBq, hBr, _⟩ := head_tally_target_source hv hq hvq hx
  rcases (run_extends_in_heldTree hv clean ⟨hi, hx⟩ hpath ⟨B, hB, hBr⟩).cases_head with
    heq | ⟨_, ⟨_, ⟨A, hA, rfl⟩, hAr, he | ⟨_, _, ⟨D, hD, rfl⟩, _, hb⟩⟩, _⟩
  · obtain rfl : B = C := inj hBH hC (hBr.trans (congrArg Node.root heq.symm))
    obtain ⟨A, self, em, hem, hm, henv, hobs⟩ := head_cast_payload_at_next_cut r hv hq hvq
    obtain ⟨P, ⟨d, hP⟩, hb, u, _, hu⟩ :=
      tryHead_full_ready _ A q.frame _ self em hem hm hBq heq.symm
    exact full_source_of_ready hv hi hx hiT hT ⟨P, ⟨d, henv hP⟩, hb, u, hobs hu⟩
  · exact Status.noConfusion he.1
  obtain rfl : A = C := inj (honestBlocks_of_cut hv ⟨hi, hx⟩ hA) hC hAr
  rcases Family.tree_first x hD with h0 | ⟨k, hk, hnot, hnew⟩
  · cases (Family.tree_zero_parent h0).symm.trans hb.1
  obtain ⟨haccept, ρ, E, hp, hE, ready⟩ := Family.new_block hv x hnot hnew
  obtain rfl : ρ = A.root := Option.some.inj (hp.symm.trans hb.1)
  obtain rfl : E = A := Option.some.inj ((Family.fg_blocks_mono hv x hk hE).symm.trans hA)
  have hki := evtTime_mono hv (Nat.lt_succ_iff.mp hk) hi
  exact full_source_of_ready hv haccept.1 (fun hf => hx (r.2.point.faultyAt_mono hki hf))
    (hki.trans hiT) hT (ready hb.2.2)

/-- `full_source_of_head_tally_run` for an ancestor in the frame of the sender's tally. -/
theorem full_source_of_head_tally
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r) {x : V} {i : Nat}
    {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : Extends q.frame ⟨C.root, .full⟩ v.target) :
    ∃ P j, P.Binds C id ∧ availFromSamples r (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T :=
  full_source_of_head_tally_run hv clean hq hvq hx hiT hT hC
    (runExtends_of_tally hv (head_cast_sends hv hq hvq).1.2.1 hx hq hpath)

/-- Compare FG with the protected node before asking for relay. If FG is
already above the protected node, use read cover; otherwise every honest
target on the protected line is a valid destination for pre-stop block relay. -/
theorem finalized_cover_or_target_ancestor (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {a : Node}
    (hy : HonestCut r y j)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∀ (B : Beacon (Fintype.card V)) (st : Status),
      B ∈ HonestBlocks r → RunExtends r a ⟨B.root, st⟩ →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
  compare.imp_right fun h _ _ hB ha =>
    honest_anc_of_runExtends hv clean (h.trans ha) (honestBlocks_of_cut hv hy
      (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1) rfl hB rfl

/-- Transport a held descendant of the protected line into the first tick frame. -/
theorem run_extends_in_tick_frame (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {t : Time} {a z : Node}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ) (hy : HonestCut r y j)
    (targets : ∀ B : Beacon (Fintype.card V), ∀ st : Status,
      B ∈ HonestBlocks r → RunExtends r a ⟨B.root, st⟩ →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B)
    (haz : RunExtends r a z) (hb : ∃ B ∈ (Reads.atCut r y j).node.fg.tree, B.root = z.root) :
    Extends (eraseFrame ℓ.frame) a z := by
  obtain ⟨B, hB, hBr⟩ := hb
  have path := run_extends_in_heldTree hv clean hy haz ⟨B, hB, hBr⟩
  obtain ⟨_, ⟨A, hA, rfl⟩, hAr⟩ := root_of_extends_left
    (Exists.intro (eraseBlock B) ⟨Set.mem_image_of_mem _ hB, hBr⟩) path
  have frame {C : Beacon (Fintype.card V)} {u : Node} (hC : C ∈ (Reads.atCut r y j).node.fg.tree)
      (hCr : C.root = u.root) (hu : RunExtends r a u) :
      ∃ D ∈ (eraseFrame ℓ.frame).tree, D.root = u.root := by
    have hCH := honestBlocks_of_cut hv hy hC
    exact ⟨_, ⟨C, mem_tick_frame_of_ancestor ⟨hv, clean⟩ he haw huse hcut hy hC
      (targets C u.status hCH (hCr ▸ hu)), rfl⟩, hCr⟩
  have hA' := frame hA hAr ⟨A, honestBlocks_of_cut hv hy hA, .refl⟩
  have hB' := frame hB hBr haz
  rw [(first_call_of_tick hv he haw huse).2.1 ℓ hcut] at hA' hB' ⊢
  exact extends_frame_of_run ⟨hv, clean⟩ hy hA' hB' haz

/-- A resolved ballot above the prefix witnesses its candidacy at the gate.
The strict slot bound matters only when the prefix carries a status. -/
private theorem candidate_of_gate_ballot {y : V} {j s : Nat} {a z : Node}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hFrame : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (hRoot : Set.InjOn (fun B => B.root) (eraseFrame ℓ.frame).tree)
    (haz : Extends (eraseFrame ℓ.frame) a z) {B : Beacon (Fintype.card V)}
    (hB : B ∈ ℓ.frame.tree) (hBr : B.root = z.root) (hBs : B.slot ≤ s)
    (hpend : B.slot = s → z.status = .pending) :
    Confirmation.Candidate (eraseFrame ℓ.frame) s a := by
  obtain ⟨C, hC, hCr⟩ := root_of_extends_left (Φ := eraseFrame ℓ.frame)
    ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩ haz
  obtain ⟨D, hD, rfl⟩ := hC
  have slotBound {u : Node} (path : Extends (eraseFrame ℓ.frame) a u)
      {Y : Beacon (Fintype.card V)} (hY : Y ∈ (eraseFrame ℓ.frame).tree) (hYr : Y.root = u.root)
      (hYs : Y.slot ≤ s) (hYp : Y.slot = s → u.status = .pending) :
      a.status = .pending ∨ D.slot < s := by
    induction path generalizing Y with
    | refl =>
      have hDe : eraseBlock D ∈ (eraseFrame ℓ.frame).tree := ⟨D, hD, rfl⟩
      have hDY := hRoot hDe hY (hCr.trans hYr.symm)
      subst Y
      rcases lt_or_eq_of_le hYs with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (hYp heq)
    | tail _ edge ih =>
      obtain ⟨P, hP, hPr, split | ⟨_, X, hX, hXr, bind⟩⟩ := edge
      · obtain rfl := hRoot hY hP (hYr.trans split.2.1)
        exact ih hP hPr hYs (fun _ => split.1)
      · obtain rfl := hRoot hY hX (hYr.trans hXr.symm)
        have hlt := bind.2.1.trans_le hYs
        exact ih hP hPr hlt.le (fun eq => (hlt.ne eq).elim)
  have hDslot := slotBound haz (Y := eraseBlock B) ⟨B, hB, rfl⟩ hBr hBs hpend
  rw [hFrame] at hD ⊢
  exact ⟨eraseBlock D, ⟨D, hD, rfl⟩,
    anc_erase (Goldilocks.Anc.restrict .refl hD.2), hCr, hDslot⟩

open Goldilocks.AC (ETime) in
open Classical in
/-- At a served gate with comparable FG, either the finalized tip covers the prefix or the actual
holder casts give a regular result above it: only ballots resolved in the early view count as
support, against all participants of the full view, and honest seats cannot equivocate. -/
private theorem served_gate_cover_or_result_of_holder_casts (clean : CleanRun r)
    {y : V} {j s : Nat} {t c τ : Time} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hy : HonestCut r y j) (hc : 0 < c) (served : ServedCall r y j use c τ)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      evtTime r i ≤ τ ∧ RunExtends r a v.target) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.Candidate (eraseFrame ℓ.frame) s a ∧
        Confirmation.getConfirmation (eraseFrame ℓ.frame) s
        { (eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤ with
          support := ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
          = some x ∧ Extends (eraseFrame ℓ.frame) a x ∧
        ∃ v i, EmittedAt r v i ∧ evtTime r i ≤ τ ∧ Extends (eraseFrame ℓ.frame) x v.target := by
  have hv := clean.1
  rcases finalized_cover_or_target_ancestor hv clean.2 hy compare with hf | targets
  · exact Or.inl hf
  obtain ⟨_, _, hblocks, hheads⟩ := tick_first_payload_state hv he haw huse
  have hFrame := (first_call_of_tick hv he haw huse).2.1 ℓ hcut
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hRoot : Set.InjOn (fun B => B.root) (eraseFrame ℓ.frame).tree :=
    hFrame ▸ AC.erase_injOn hreach
  have resolved : ∀ k ∈ H, ∃ v i, EmittedAt r v i ∧ evtTime r i ≤ τ ∧ v.signer = k ∧ v.slot = s ∧
      (∃ u, (v, u) ∈ use.acPre.heads) ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support ∧
      Extends (eraseFrame ℓ.frame) a v.target ∧ ∃ B ∈ ℓ.frame.tree, B.root = v.target.root ∧
        B.slot ≤ s ∧ (B.slot = s → v.target.status = .pending) := by
    intro k hk
    obtain ⟨i, v, q, rfl, rfl, hq, hvq, hx, hiτ, hav⟩ := casts k hk
    obtain ⟨hsend, htime, _, _⟩ := head_cast_sends hv hq hvq
    have hem : EmittedAt r v i := emittedAt_iff.mpr ⟨q, hq, hvq, htime ▸ hx⟩
    have hbounds := evtTime_bounds hv hsend.2.1
    obtain ⟨B, hBx, hBH, hBq, hBr, hsrc⟩ := head_tally_target_source hv hq hvq hx
    have ha := targets B v.target.status hBH (hBr ▸ hav)
    obtain ⟨hB, u, hu, hb⟩ : B ∈ (Reads.atCut r y j).node.fg.tree ∧
        ∃ u < c, (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
      rcases hsrc with hg | ⟨m, _, hm, hA, hm₀, hmi⟩
      · exact (initialBlock_at_cut hv hg).imp_right fun h => ⟨0, hc, h⟩
      · exact served.block _ m B hm hm₀ (hmi.trans hiτ) hA ha
    have hBf := mem_tick_frame_of_ancestor clean he haw huse hcut hy hB ha
    obtain ⟨D, hD, hDr, hDs⟩ := emitted_target_slot_le hv hem
    obtain rfl : D = B := honestBlocks_root_inj clean
      (honestBlocks_of_cut hv ⟨hsend.2.1, hx⟩ hD) hBH (hDr.trans hBr.symm)
    have hpend := emitted_target_pending hv hem hBx hBr
    have hblock : (eraseBlock D, u) ∈ (eraseState use.acPre).blocks :=
      List.mem_map.mpr ⟨(eraseBlock D, u), hblocks.symm ▸ hb, rfl⟩
    have hvote := served.head _ i v hx hbounds.1 hiτ hsend (holders _ hk) (headCall v rfl)
    refine ⟨v, i, hem, hiτ, rfl, rfl, hvote.imp fun _ h => h.2,
      honest_votes_in_early_view (A := eraseState use.acPre) rfl hvote
        ⟨eraseBlock D, ⟨D, hBf, rfl⟩, hBr, hDs, hpend⟩
        ⟨eraseBlock D, u, hblock, hBr, hu⟩ fun hf => ?_,
      run_extends_in_tick_frame hv clean.2 he haw huse hcut hy targets hav ⟨D, hB, hBr⟩,
      D, hBf, hBr, hDs, hpend⟩
    have ht : v.target = ⟨D.root, .full⟩ := by rw [hBr, ← hf]
    obtain ⟨P, m, hp, _, hm, hP, hm₀, hmi⟩ := full_source_of_head_tally hv clean.2 hq hvq hx le_rfl
      hbounds.2 hBH (ht ▸ .refl)
    obtain ⟨p, hpc, hmem⟩ :=
      served.envelope _ m P hm hm₀ (hmi.trans hiτ) hP (consume D hBf P hp)
    exact ⟨P, p, eraseBlock D, u, hmem, hpc, hblock, hBr, hp⟩
  obtain ⟨k, hk⟩ : H.Nonempty := Finset.card_pos.mp (Nat.zero_le O.card |>.trans_lt hcount)
  obtain ⟨_, _, _, _, _, _, _, _, hav, B, hB, hBr, hBs, hpend⟩ := resolved k hk
  have candidate := candidate_of_gate_ballot hFrame hRoot hav hB hBr hBs hpend
  let A := eraseState use.acPre
  let D := { A.headView (eraseFrame ℓ.frame) s ⊤ with
    support := (A.headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
  have votes : ∀ k ∈ H, ∃ v i, EmittedAt r v i ∧ evtTime r i ≤ τ ∧ v ∈ D.held ∧ v ∈ D.support ∧
      v.signer = k ∧ Extends (eraseFrame ℓ.frame) a v.target ∧
      ∀ w ∈ D.held, w.signer = v.signer → w = v := by
    intro k hk
    obtain ⟨v, i, hem, hiτ, hvk, hvs, ⟨_, hpool⟩, hsup, hav, _⟩ := resolved k hk
    refine ⟨v, i, hem, hiτ, mem_headView_top_held (A := A) (Φ := eraseFrame ℓ.frame) hpool hvs,
      hsup, hvk, hav, fun w hw hwv => ?_⟩
    obtain ⟨u, hu, hws⟩ := AC.mem_headView_held (A := A) (Φ := eraseFrame ℓ.frame) (cut := ⊤) hw
    change (w, u) ∈ use.acPre.heads at hu
    obtain ⟨i', _, hi'⟩ := pool_ballot_emitted hv hy.1 (hheads ▸ hu)
      (hwv.symm ▸ hvk.symm ▸ holders k hk)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) w v i' i hi' hem hwv
      (hws.trans hvs.symm)
  obtain ⟨x, hx, hax, v, hvD, hvH, hxv⟩ := AC.regular_result_above_of_holders (D := D)
    (hFrame ▸ AC.erase_finite hreach) hRoot candidate participants hcount fun k hk =>
      let ⟨v, _, _, _, h⟩ := votes k hk
      ⟨v, h⟩
  obtain ⟨v', i, hem, hiτ, _, _, hk, _, once⟩ := votes _ hvH
  exact Or.inr ⟨x, candidate, hx, hax, v', i, hem, hiτ, once v hvD hk.symm ▸ hxv⟩

open Goldilocks.AC (ETime) in
open Classical in
/-- With comparable FG, either its finalized tip covers the prefix or the
actual holder casts give a regular result above it in the logged frame. -/
theorem regular_gate_cover_or_result_of_holder_casts
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r) {b₀ : Time}
    (pre : ACServiceBefore r b₀)
    {y : V} {j s : Nat} {t w c T : Time} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hy : HonestCut r y j) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀)
    (early : max T w + r.1.ΔAC ≤ c) (call : c ≤ evtTime r j)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      evtTime r i ≤ T ∧ RunExtends r a v.target) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.Candidate (eraseFrame ℓ.frame) s a ∧
        Confirmation.getConfirmation (eraseFrame ℓ.frame) s
        { (eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤ with
          support := ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
          = some x ∧ Extends (eraseFrame ℓ.frame) a x ∧
        ∃ v i, EmittedAt r v i ∧ evtTime r i ≤ T ∧ Extends (eraseFrame ℓ.frame) x v.target := by
  refine served_gate_cover_or_result_of_holder_casts ⟨hv, clean⟩ he haw huse hcut hy
    ((add_pos_of_nonneg_of_pos (hw.trans (le_max_right T w)) r.1.ΔAC_pos).trans_le early)
    (servedCall_of_outage_service hv pre he haw huse honest restart stop early call)
    compare hcount holders participants headCall consume casts

open Goldilocks.AC (ETime) in
open Classical in
/-- After restoration, actual holder casts give a regular result above the
protected node, unless the reader's finalized tip already covers it. -/
theorem restored_gate_cover_or_result_of_holder_casts
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r) {b₁ : Time}
    (post : PostStopService r b₁)
    {y : V} {j s : Nat} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hy : HonestCut r y j) (honest : r.2.point.HonestAt y (evtTime r j))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      RunExtends r a v.target) :
    let c := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.getConfirmation (eraseFrame ℓ.frame) s
        { (eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤ with
          support := ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
          = some x ∧ Extends (eraseFrame ℓ.frame) a x := by
  intro c
  have hΔ := r.1.ΔAC_pos
  have hc : 0 < c := by positivity
  refine (served_gate_cover_or_result_of_holder_casts ⟨hv, clean⟩ he (haw _ (by linarith) le_rfl)
    huse hcut hy hc (servedCall_of_post_stop_service hv post he haw hrestore huse honest)
    compare hcount holders participants headCall consume fun k hk => ?_).imp_right
      fun ⟨x, _, hx, hax, _⟩ => ⟨x, hx, hax⟩
  obtain ⟨i, v, q, hvk, hvs, hq, hvq, hx, hav⟩ := casts k hk
  exact ⟨i, v, q, hvk, hvs, hq, hvq, hx, hvs ▸ (head_cast_sends hv hq hvq).2.2.2, hav⟩

end Consensus.EpbsGoldilocks

end
