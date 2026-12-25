module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.Lemmas.Model.Canonical.Events
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

/-! # ePBS state invariants through local actions and run cuts -/

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- Recover the exact pre-cast input from the new voter tally. The optimistic tally
that `tryHead` can append after the cast carries no emitted ballot. -/
theorem tryHead_cast (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h → q.kind = .voter ∧ q.frame = Φ ∧ q.time = t ∧
        h.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ AC.joined sp A t ∧
        WalkInput sp q false A ∧ ∃ e ∈ (AC.tryHead sp A Φ t self).2, e.msg = .head h := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨[],rfl,by simp⟩
  rename_i hgate
  have hjoined : AC.joined sp A t := Classical.not_not.mp (not_or.mp hgate).1
  have htime := le_of_not_gt (not_or.mp (not_or.mp hgate).2).2
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  split
  · exact ⟨[],rfl,by simp⟩
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter ∧ q.frame = Φ ∧
      q.time = t ∧ q.emittedHead = none := by
    rw [← hT]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q₀,hU,hkind,hframe,ht,hno⟩ := hshape
  split
  · refine ⟨[q₀], hU, ?_⟩
    intro q hq h hh
    obtain rfl := List.mem_singleton.mp hq
    rw [hno] at hh
    cases hh
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot,p.root,p.payload⟩,u) ∈ A.observations) id
  let x := if ready H then H else (Confirmation.deepest Φ fun x =>
    Extends Φ ⟨Φ.F.root,.pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root,.pending⟩
  let b : HeadVote sp.n := ⟨self,sp.slot t,x⟩
  let R := AC.receive sp {U with
    voted := sp.slot t
    tallies := U.tallies.modifyHead fun q => {q with emittedHead := some b}} t (.head b)
  obtain ⟨qs,hqs,hall⟩ := AC.optimistic_tallies sp R Φ t
  refine ⟨qs ++ [{q₀ with emittedHead := some b}], ?_, ?_⟩
  · rw [hqs, List.append_assoc]
    change qs ++ List.modifyHead (fun q => {q with emittedHead := some b}) U.tallies = _
    rw [hU]
    rfl
  · intro q hq h hh
    rcases List.mem_append.mp hq with hq | hq
    · rw [hall _ hq] at hh
      cases hh
    · obtain rfl := List.mem_singleton.mp hq
      obtain rfl := Option.some.inj hh
      refine ⟨hkind,hframe,ht,rfl,htime,hjoined,?_,_,List.mem_singleton_self _,rfl⟩
      have hq₀ : {q₀ with emittedHead := none} = q₀ := by cases q₀; simp_all
      unfold WalkInput
      change (AC.walk sp A q₀.frame q₀.time false).1.tallies = {q₀ with emittedHead := none} :: _
      rw [hq₀, hframe, ht]
      exact hT.trans hU

theorem optimistic_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).heads = A.heads ∧ (AC.optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl,rfl⟩ | (unfold AC.record; split <;> exact ⟨rfl,rfl⟩)

theorem regular_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).heads = A.heads ∧ (AC.regular sp A Φ t s).ptc = A.ptc := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl,rfl⟩

/-- Pool provenance: every HEAD and PTC pool entry satisfies `backed` as a message. -/
def PoolBacked {n : Nat} (A : State n) (backed : Message n → Prop) : Prop :=
  (∀ a ∈ A.heads, backed (.head a.1)) ∧ (∀ a ∈ A.ptc, backed (.ptc a.1))

/-- A HEAD or PTC ballot signed by `k`; other messages carry no pool ballot. -/
def OwnSigned {n : Nat} (k : Fin n) : Message n → Prop
  | .head v => v.signer = k
  | .ptc v => v.signer = k
  | _ => True

theorem poolBacked_iff {n : Nat} {A : State n} {backed : Message n → Prop} :
    PoolBacked A backed ↔ (∀ a ∈ A.heads, backed (.head a.1)) ∧ (∀ a ∈ A.ptc, backed (.ptc a.1)) :=
  Iff.rfl

theorem PoolBacked.receive {A : State sp.n} {t : Time} {m : Message sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q) (hm : Q m) :
    PoolBacked (AC.receive sp A t m) Q := by
  classical
  cases m with
  | head b =>
    refine ⟨fun a ha => ?_,h.2⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.1 _ ha
    · exact h.1 _ ha
  | ptc b =>
    refine ⟨h.1,fun a ha => ?_⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.2 _ ha
    · exact h.2 _ ha
  | envelope _ | observation _ | bid _ =>
    simp only [AC.receive]
    (try split) <;> exact h

theorem PoolBacked.tryHead {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tryHead sp A Φ t k).2, Q e.msg) :
    PoolBacked (AC.tryHead sp A Φ t k).1 Q := by
  classical
  revert he
  unfold AC.tryHead
  dsimp only
  split; · exact fun _ => h
  split; · exact fun _ => h
  split; · exact fun _ => h
  intro he
  unfold PoolBacked
  rw [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
  exact PoolBacked.receive sp h (he _ List.mem_cons_self)

theorem PoolBacked.tick {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tick sp A Φ t k).2, Q e.msg) : PoolBacked (AC.tick sp A Φ t k).1 Q := by
  classical
  have hr : PoolBacked (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) Q := by
    split
    · exact h
    · unfold PoolBacked
      rwa [(regular_pools sp A Φ t _).1, (regular_pools sp A Φ t _).2]
  revert he
  unfold AC.tick
  dsimp only
  split; · exact fun _ => h
  split; · exact PoolBacked.tryHead sp h
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hr ⊢
    split
    · exact fun he => PoolBacked.receive sp hr (he _ List.mem_cons_self)
    · exact fun _ => hr
  · exact fun _ => h

/-- `tryHead` emits only the node's own HEAD ballot. -/
private theorem tryHead_emits_own (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, OwnSigned k e.msg := by
  classical
  unfold AC.tryHead
  dsimp only
  repeat' split
  all_goals first | exact List.forall_mem_nil _ | exact List.forall_mem_singleton.mpr rfl

/-- `tick` emits only the node's own HEAD and PTC ballots. -/
private theorem tick_emits_own (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tick sp A Φ t k).2, OwnSigned k e.msg := by
  classical
  unfold AC.tick
  dsimp only
  split; · exact List.forall_mem_nil _
  split; · exact tryHead_emits_own sp _ Φ t k
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    split
    · exact List.forall_mem_singleton.mpr rfl
    · exact List.forall_mem_nil _
  · exact List.forall_mem_nil _

/-- An AC call pools only the ballot of its message and the node's own. -/
private theorem PoolBacked.step {A : State sp.n} {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (k : Fin sp.n) (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call)
    (hm : ∀ m, c = .message m → Q m) (hown : ∀ m, OwnSigned k m → Q m) :
    PoolBacked ((epbsAC sp).step k A Ψ t c).1 Q := by
  classical
  have call {U : State sp.n} (hU : PoolBacked U Q) : PoolBacked (AC.tryHead sp
      (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t k).1 Q := by
    refine PoolBacked.tryHead sp ?_ fun e he => hown _ (tryHead_emits_own sp _ _ t k e he)
    unfold PoolBacked
    rwa [(optimistic_pools sp U _ t).1, (optimistic_pools sp U _ t).2]
  cases c with
  | tick => exact PoolBacked.tick sp h fun e he => hown _ (tick_emits_own sp _ _ t k e he)
  | message m => exact call (PoolBacked.receive sp h (hm m rfl))
  | block B => exact call (by split <;> exact h)
  | proposal =>
    change PoolBacked (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1 Q
    unfold AC.proposal
    dsimp only
    split <;> exact h
  | toFG => exact h
  | restart => exact ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩

private theorem regular_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).restartTime = A.restartTime := by
  unfold AC.regular AC.record
  dsimp only
  split <;> (try split_ifs) <;> rfl

/-- A field of the AC state that its steps keep is kept by the tick call. -/
private theorem tick_field {α : Type} (f : State sp.n → α)
    (regular : ∀ A Φ t s, f (AC.regular sp A Φ t s) = f A)
    (tryHead : ∀ A Φ t k, f (AC.tryHead sp A Φ t k).1 = f A)
    (ptc : ∀ (A : State sp.n) t v tal n,
      f { AC.receive sp { A with tallies := tal } t (.ptc v) with sampledSlot := n } = f A)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    f (AC.tick sp A Φ t k).1 = f A := by
  have hr : f (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = f A := by
    split
    · rfl
    · exact regular ..
  unfold AC.tick
  dsimp only
  split; · rfl
  split; · exact tryHead ..
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hr ⊢
    split
    · exact (ptc ..).trans hr
    · exact hr
  · rfl

/-- The calls of a node other than a restart keep the restart time. -/
private theorem step_restartTime (k : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    ((epbsAC sp).step k A Ψ t c).1.restartTime = A.restartTime := by
  classical
  cases c with
  | restart => exact (hc rfl).elim
  | tick =>
    exact tick_field sp (·.restartTime) (regular_restartTime sp) (AC.tryHead_restartTime sp)
      (fun _ _ _ _ _ => rfl) ..
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.restartTime = _
    unfold AC.proposal
    split <;> rfl
  | toFG => rfl
  | message m =>
    exact (AC.tryHead_restartTime ..).trans ((AC.optimistic_restartTime ..).trans
      (AC.receive_restartTime ..))
  | block B =>
    exact (AC.tryHead_restartTime ..).trans ((AC.optimistic_restartTime ..).trans
      (by split <;> rfl))

/-- The calls of a node keep the proposal receipts. -/
private theorem step_receipts (k : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    ((epbsAC sp).step k A Ψ t c).1.proposalReceipts = A.proposalReceipts := by
  classical
  cases c with
  | tick =>
    exact tick_field sp (·.proposalReceipts) (AC.regular_receipts sp) (AC.tryHead_receipts sp)
      (fun _ _ _ _ _ => rfl) ..
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.proposalReceipts = _
    unfold AC.proposal
    split <;> rfl
  | toFG | restart => rfl
  | message m =>
    exact (AC.tryHead_receipts ..).trans ((AC.optimistic_receipts ..).trans
      (AC.receive_receipts ..))
  | block B =>
    exact (AC.tryHead_receipts ..).trans ((AC.optimistic_receipts ..).trans (by split <;> rfl))

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public}

/-- A field that the AC block call keeps is kept by the block call of a node. -/
private theorem onBlock_field {α : Type} (L : Local ep p) (B : Beacon p.n) (f : State p.n → α)
    (h : ∀ Ψ, f ((epbsAC (params L)).step L.key L.node.ac Ψ L.time (.block B)).1 = f L.node.ac) :
    f (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac = f L.node.ac := by
  unfold Goldilocks.Node.onBlock
  split; · rfl
  split; · rfl
  exact h _

/-- AC has the erased image of each FG entry, and the same root cannot be backed
by a different beacon. The converse rules out a shadow entry suppressing insertion
when FG first accepts a block. The FG store keys each block by its root and holds its
finalized block, so every AC call's frame contains its root `F`. -/
def BlockCorrespondence (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.fg.tree, ∃ t, (eraseBlock B,t) ∈ L.node.ac.blocks) ∧
  (∀ B t, (B,t) ∈ L.node.ac.blocks → ∃ D ∈ L.node.fg.tree, eraseBlock D = B) ∧
  (∀ ρ X, L.node.fg.blocks ρ = some X → X.root = ρ) ∧ L.node.fg.F ∈ L.node.fg.tree

theorem blockCorrespondence_iff {L : Local ep p} : BlockCorrespondence L ↔
    (∀ B ∈ L.node.fg.tree, ∃ t, (eraseBlock B,t) ∈ L.node.ac.blocks) ∧
    (∀ B t, (B,t) ∈ L.node.ac.blocks → ∃ D ∈ L.node.fg.tree, eraseBlock D = B) ∧
    (∀ ρ X, L.node.fg.blocks ρ = some X → X.root = ρ) ∧ L.node.fg.F ∈ L.node.fg.tree := Iff.rfl

/-- The erased frame of a node with a block correspondence contains its root. -/
theorem BlockCorrespondence.F_mem {L : Local ep p} (h : BlockCorrespondence L) :
    (eraseFrame (Goldilocks.Node.frame L.node)).F ∈
      (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
  ⟨L.node.fg.F, ⟨h.2.2.2, .refl⟩, rfl⟩

theorem BlockCorrespondence.erase {L : Local ep p} (h : BlockCorrespondence L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks := by
  change L.node.ac.blocks.map _ = L.node.ac.blocks
  conv_rhs => rw [← List.map_id L.node.ac.blocks]
  apply List.map_congr_left
  rintro ⟨B,t⟩ hB
  obtain ⟨D,_,rfl⟩ := h.2.1 B t hB
  rfl

theorem BlockCorrespondence.frame {L : Local ep p} (h : BlockCorrespondence L)
    {B : Beacon p.n} (hB : B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) :
    ∃ t, (B,t) ∈ L.node.ac.blocks := by
  obtain ⟨D,hD,rfl⟩ := hB
  exact h.1 D hD.1

theorem BlockCorrespondence.frame_eq {L : Local ep p} (h : BlockCorrespondence L)
    {B C : Beacon p.n} {u : Time} (hB : (B, u) ∈ L.node.ac.blocks)
    (hC : C ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) (hr : C.root = B.root) : C = B := by
  obtain ⟨D,hD,rfl⟩ := h.2.1 B u hB
  obtain ⟨E,hE,rfl⟩ := hC
  have his : L.node.fg.blocks E.root = some E := hE.1
  have hid : L.node.fg.blocks D.root = some D := hD
  change E.root = D.root at hr
  rw [hr,hid] at his
  rw [Option.some.inj his]

theorem BlockCorrespondence.onBlock {L : Local ep p} (h : BlockCorrespondence L)
    (B : Beacon p.n) : BlockCorrespondence
    {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  unfold Goldilocks.Node.onBlock
  split; · exact h
  split; · exact h
  rename_i fg hfg
  obtain ⟨hn, hu⟩ := store_onBlock_blocks hfg
  have hin (D : Beacon p.n) : D ∈ fg.tree ↔ D = B ∨ D ∈ L.node.fg.tree := by
    change fg.blocks D.root = some D ↔ _ ∨ L.node.fg.blocks D.root = some D
    rw [hu]
    by_cases hr : D.root = B.root
    · rw [hr, Function.update_self, hn]
      exact ⟨fun h => .inl (Option.some.inj h).symm, fun h => h.elim (· ▸ rfl) nofun⟩
    · rw [Function.update_of_ne hr]
      exact ⟨.inr, fun h => h.resolve_left fun e => hr (e ▸ rfl)⟩
  have he : (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
      (eraseBlock B, L.time) :: L.node.ac.blocks := by
    refine (AC.step_block_blocks (params L) L.key _ _ L.time B ?_).trans
      (congrArg (_ :: ·) h.erase)
    rintro ⟨D, u, hD, hr⟩
    obtain ⟨K, hK, rfl⟩ := h.2.1 D u (h.erase ▸ hD)
    change L.node.fg.blocks K.root = some K at hK
    rw [show K.root = B.root from hr, hn] at hK
    cases hK
  refine ⟨fun D hD => ?_, fun D u hD => ?_, onBlock_keyed_F hfg h.2.2.1 h.2.2.2⟩
  · rw [he]
    rcases (hin D).mp hD with e | hD
    · exact ⟨L.time, e ▸ List.mem_cons_self⟩
    · exact (h.1 D hD).imp fun _ => List.mem_cons_of_mem _
  · rw [he] at hD
    rcases List.mem_cons.mp hD with heq | hD
    · cases heq
      exact ⟨B, (hin B).mpr (.inl rfl), rfl⟩
    · obtain ⟨K, hK, e⟩ := h.2.1 D u hD
      exact ⟨K, (hin K).mpr (.inr hK), e⟩

/-- The correspondence reads only the blocks and the root of the store and the AC block log. -/
theorem BlockCorrespondence.keep {L U : Local ep p} (h : BlockCorrespondence L)
    (hf : U.node.fg.blocks = L.node.fg.blocks) (ha : U.node.ac.blocks = L.node.ac.blocks)
    (hF : U.node.fg.F = L.node.fg.F := by rfl) :
    BlockCorrespondence U := by
  unfold BlockCorrespondence Goldilocks.Store.tree at h ⊢
  rwa [hf,ha,hF]

/-- An AC call other than a block's keeps the correspondence. -/
theorem BlockCorrespondence.call {L U : Local ep p} (h : BlockCorrespondence L) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : ∀ B, c ≠ .block B)
    (hU : U.node = (Goldilocks.Node.acCall L.key L.node t c).1) : BlockCorrespondence U :=
  h.keep (by rw [hU]; rfl) (by
    rw [hU]; exact (AC.step_blocks (params L) L.key L.node.ac _ t c hc).trans h.erase)
    (by rw [hU]; rfl)

/-- A processed attestation keeps the root of the store. -/
private theorem onAttestation_F {P : Goldilocks.Params} {ACP : Type} (st : Goldilocks.Store P ACP)
    (a : Goldilocks.FG.Att P.n) : (st.onAttestation a).F = st.F := by
  unfold Goldilocks.Store.onAttestation
  split <;> rfl

/-- A processed attestation keeps the correspondence. -/
theorem BlockCorrespondence.attestation {L : Local ep p} (h : BlockCorrespondence L)
    (a : Goldilocks.FG.Att p.n) :
    BlockCorrespondence {L with node := {L.node with fg := L.node.fg.onAttestation a}} :=
  h.keep (Goldilocks.Store.onAttestation_fields L.node.fg a).1 rfl (onAttestation_F L.node.fg a)

/-- The handlers and the duties keep the correspondence. -/
private theorem blockCorrespondence_inv :
    DutyInv (ep := ep) (p := p) AnyObj BlockCorrespondence where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m => exact h.call L.time (.message m) nofun rfl
    | attestation o a => exact h.attestation a
    | block o ds B d => exact BlockCorrespondence.onBlock (L := declared _ d) h B
    | _ => exact h
  own {L _ _ _} s h := by
    cases s with
    | tick t => exact h.call t .tick nofun rfl
    | proposal => exact h.call L.time .proposal nofun rfl
    | toFG => exact h.call L.time .toFG nofun rfl
    | _ => exact h

theorem BlockCorrespondence.recordOwn {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.recordOwn L o ds) := blockCorrespondence_inv.recordAny h

theorem BlockCorrespondence.act {L : Local ep p} (h : BlockCorrespondence L)
    (d : Duty) : BlockCorrespondence (Family.act L d).1 :=
  blockCorrespondence_inv.act_state (fun _ h => h) h d fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩

private theorem BlockCorrespondence.init (k : Fin p.n) (own : Role → Bool) :
    BlockCorrespondence (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  have hin (ρ X) (h : (Family.init ep p k own).node.fg.blocks ρ = some X) :
      ρ = ep.genesisRoot ∧ X = G := by
    change (if ρ = ep.genesisRoot then some G else none) = some X at h
    split at h
    · exact ⟨‹_›, (Option.some.inj h).symm⟩
    · cases h
  have hG : (Family.init ep p k own).node.fg.blocks ep.genesisRoot = some G := ite_eq_left rfl
  refine ⟨fun B hB => ?_, fun B t hB => ?_, fun ρ X hX => ?_, hG⟩
  · obtain ⟨-, rfl⟩ := hin _ B hB
    exact ⟨0, List.mem_singleton_self _⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.mp hB)
    exact ⟨G, hG, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hin ρ X hX
    rfl

/-- Handling and the duties keep the restart time. -/
private theorem restartTime_inv (τ : WithBot Time) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => L.node.ac.restartTime = τ where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    refine Eq.trans ?_ h
    cases s with
    | message o m => exact step_restartTime (params L) L.key _ _ L.time (.message m) nofun
    | block o ds B d =>
      exact onBlock_field (declared L d) B (·.restartTime) fun Ψ =>
        step_restartTime (params L) _ _ Ψ _ (.block B) nofun
    | _ => rfl
  own {L _ _ _} s h := by
    refine Eq.trans ?_ h
    cases s with
    | tick t => exact step_restartTime (params L) _ _ _ t .tick nofun
    | proposal => exact step_restartTime (params L) L.key _ _ L.time .proposal nofun
    | _ => rfl

theorem recordOwn_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.recordOwn L o ds).node.ac.restartTime = L.node.ac.restartTime :=
  (restartTime_inv _).recordAny rfl

theorem act_restartTime (L : Local ep p) (d : Duty) :
    (Family.act L d).1.node.ac.restartTime = L.node.ac.restartTime :=
  (restartTime_inv _).act_state (fun _ h => h) rfl d fun _ _ => ⟨rfl, fun _ _ _ _ => trivial⟩

/-- Every deferred input of a node is a block item: only an item can miss a dependency. -/
def DeferredItems (L : Local ep p) : Prop :=
  ∀ x ∈ L.pending, ∃ i, x.1.msg = .item i

theorem deferredItems_iff (L : Local ep p) :
    DeferredItems L ↔ ∀ x ∈ L.pending, ∃ i, x.1.msg = .item i := Iff.rfl

private theorem deferredItems_inv : DutyInv (ep := ep) (p := p) AnyObj DeferredItems where
  pending _ _ _ := trivial
  step s h := by
    classical
    cases s with
    | defer o ds pd _ _ hpd hm =>
      obtain ⟨i, _, _, _, hi, -⟩ := hm
      exact fun e he => ((hpd e).mp he).elim (h e) fun he => he ▸ ⟨i, hi⟩
    | drop e => exact fun x hx => h x (List.erase_subset hx)
    | take o ds pd _ _ hpd => exact fun x hx => h x (hpd hx)
    | _ => exact h
  own s h := by cases s <;> exact h

/-- Every local step leaves the delivery queue alone, except `.receive`, which drains it. -/
theorem inbox_recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.recordOwn L o ds).inbox = L.inbox :=
  (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_recordOwn L o ds)).2.1

theorem inbox_act (L : Local ep p) (d : Duty) :
    (Family.act L d).1.inbox = (match d with | .receive _ => [] | _ => L.inbox) := by
  cases d with
  | receive t => exact (FGProjection.Calls.act_receive L t).2.1
  | _ =>
    exact (FGProjection.Calls.keeps_iff.mp
      (FGProjection.Calls.keeps_act L fun _ h => by cases h)).2.1

/-- Every envelope seen in its bare form is stored. -/
private def SeenEnvelopes (L : Local ep p) : Prop :=
  ∀ E : Envelope p.n, E.root ≠ ep.genesisRoot → Wire.acObj E.signer (.envelope E) ∈ L.seen →
    L.node.ac.holds E

private theorem SeenEnvelopes.keep {L U : Local ep p} (h : SeenEnvelopes L) (hs : U.seen = L.seen)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : SeenEnvelopes U :=
  fun E hg hx => (h E hg (hs ▸ hx)).imp fun _ => (he ·)

open CallLog in
/-- Handling one object keeps the seen envelopes stored: a bare envelope that becomes seen makes
its message call. -/
private theorem SeenEnvelopes.ingest {L : Local ep p} (h : SeenEnvelopes L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (g) : SeenEnvelopes (ingestLog L o ds g).1 := by
  have take {U : Local ep p} (hs : U.seen = o :: L.seen)
      (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
      (ho : ∀ E, E.root ≠ ep.genesisRoot → o = Wire.acObj E.signer (.envelope E) →
        U.node.ac.holds E) : SeenEnvelopes U := fun E hg hx =>
    (List.mem_cons.mp (hs ▸ hx)).elim (fun e => ho E hg e.symm)
      fun hx => (h E hg hx).imp fun _ => (he ·)
  refine ingestLog_cases (Q := fun U _ => SeenEnvelopes U) (fun _ => h) (fun _ _ _ _ => h)
    (fun hi r => take rfl (List.Subset.refl _) fun E _ e => ?_)
    (fun _ m hm _ _ r => take rfl (receipts_message L (some o) m).2.1 fun E hg e => ?_)
    (fun _ a hm _ _ _ r => take rfl (List.Subset.refl _) fun E _ e => ?_)
    (fun _ B d hc _ r c v => take rfl (onBlock_envelopes (declared _ d) B ▸ List.Subset.refl _)
      fun E _ e => ?_)
  · subst e
    exact (hi.message (.envelope E) rfl rfl rfl).elim
  · subst e
    cases hm
    exact (AC.receive_envelope_holds (params L) (eraseState L.node.ac) L.time E hg).imp fun _ =>
      (onMessage_envelopes L _ ▸ ·)
  · subst e
    cases hm
  · subst e
    obtain ⟨_, _, _, _, hi, -⟩ := hc
    cases hi

open CallLog in
private theorem seenEnvelopes_steps (L₀ : Local ep p) :
    Steps L₀ AnyObj fun L _ => SeenEnvelopes L where
  note _ _ _ _ h := h
  ingest _ _ o ds g _ h := h.ingest o ds g
  release L _ h := h.keep (release_seen L) (receipts_release L).2.1
  pop _ _ _ h := h
  take _ _ _ h := h
  drain _ _ h := h
  own L _ d h₁ h₂ h := by
    rw [actLog_state]
    refine h.keep ?_ (act_envelopes_mono L d)
    cases d with
    | receive t => exact (h₁ t rfl).elim
    | retry => exact (h₂ rfl).elim
    | tick t => rfl
    | release => exact release_seen L
    | _ => unfold Family.act; dsimp only; (repeat' split) <;> rfl

open CallLog in
private theorem anyObj_supplies {L₀ : Local ep p}
    {I : Local ep p → List (LogEntry (params L₀)) → Prop} : Supplies AnyObj I :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-- Queued messages carry nothing. -/
private theorem outbox_bare :
    DutyInv (ep := ep) (p := p) AnyObj fun L => ∀ c ∈ L.outbox, c.2 = [] :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun _ r _ h => List.forall_mem_append.mpr ⟨h, fun c hc => by
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hc
      cases x with
      | fg _ => cases hx
      | ac l => obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; rfl⟩)
    (fun _ h => List.forall_mem_append.mpr ⟨h, List.forall_mem_singleton.mpr rfl⟩)
    fun _ _ _ => trivial

/-- An AC message that a duty outputs carries nothing. -/
private theorem act_message_bare {L : Local ep p} (h : ∀ c ∈ L.outbox, c.2 = []) (d : Duty) :
    ∀ c ∈ (Family.act L d).2, ∀ m, c.1 = .data (.ac m) → c.2 = [] := by
  rintro ⟨_, cs⟩ hc m rfl
  rcases outbox_bare.act h d fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩ with ⟨U, hU, he⟩ | ⟨hd, -⟩
  · rw [he] at hc
    exact hU _ (mem_outbox_of_mem_drain hc)
  · rcases hd with ⟨s, rfl⟩ | hd
    · obtain ⟨i, hi, -⟩ := FGProjection.Calls.act_propose_mem L s _ hc
      cases hi
    · exact own_carried hd _ hc

/-- Local pool provenance: every pool ballot is the node's own or comes from an authentic
object it has seen. -/
private def LocallyBacked (L : Local ep p) : Prop :=
  PoolBacked L.node.ac (fun m => Wire.backed L.seen m ∨ OwnSigned L.key m)

/-- An AC call keeps the local pool provenance if the node has seen its message. -/
private theorem LocallyBacked.call {L U : Local ep p} (h : LocallyBacked L) (t : Time)
    (c : (epbsAC (params L)).Call)
    (hm : ∀ m, c = .message m → Wire.backed L.seen m)
    (hU : U.node = (Goldilocks.Node.acCall L.key L.node t c).1) (hs : U.seen = L.seen)
    (hk : U.key = L.key) : LocallyBacked U := by
  unfold LocallyBacked
  rw [hs, hk, hU]
  exact PoolBacked.step (params L) h L.key _ t c (fun m e => .inl (hm m e)) fun _ => .inr

private theorem locallyBacked_inv : DutyInv (ep := ep) (p := p) AnyObj LocallyBacked where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | take o ds pd =>
      have mono (m) : Wire.backed L.seen m → Wire.backed (o :: L.seen) m :=
        fun ⟨x, hx, hm⟩ => ⟨x, List.mem_cons_of_mem _ hx, hm⟩
      exact ⟨fun e he => (h.1 e he).imp_left (mono _), fun e he => (h.2 e he).imp_left (mono _)⟩
    | message origin m hs =>
      obtain ⟨o, -, ho, hm, ha, -⟩ := hs.object
      exact h.call _ (.message m) (fun _ e => by cases e; exact ⟨o, hs.seen o ho, hm, ha⟩) rfl rfl
        rfl
    | block o ds B d =>
      change LocallyBacked {L with node := (Goldilocks.Node.onBlock L.key (declared L d).node
        L.time B).1}
      unfold Goldilocks.Node.onBlock
      split; · exact h
      split; · exact h
      rename_i fg _
      exact LocallyBacked.call (L := {L with node := {(declared L d).node with fg}}) h L.time
        (.block B) nofun rfl rfl rfl
    | _ => exact h
  own s h := by
    cases s with
    | tick t => exact h.call t .tick nofun rfl rfl rfl
    | proposal => exact h.call _ .proposal nofun rfl rfl rfl
    | _ => exact h

private theorem noteProposals_source (L : Local ep p) (os : List (Wire.Object p.n))
    (ds : List (Wire.Item p.n × Nat)) {s root : Nat}
    (h : (s, root) ∈ (Family.noteProposals L os ds).node.ac.proposalReceipts) :
    (s, root) ∈ L.node.ac.proposalReceipts ∨
      ∃ o ∈ os, ∃ i k d, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧
        i.slot = s ∧ (i, d) ∈ ds ∧ root = Wire.taggedRoot ep.genesisRoot d := by
  classical
  unfold Family.noteProposals at h
  dsimp only at h
  let P : Prop := (s, root) ∈ L.node.ac.proposalReceipts ∨
    ∃ o ∈ os, ∃ i k d, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧
      i.slot = s ∧ (i, d) ∈ ds ∧ root = Wire.taggedRoot ep.genesisRoot d
  refine (List.foldlRecOn (motive := fun acc : List (Nat × Nat) => (s, root) ∈ acc → P)
    os _ (b := L.node.ac.proposalReceipts) Or.inl ?_) h
  intro acc ih o ho hm
  split at hm
  next k s' i ha hmsg =>
    split at hm
    next d hd =>
      split at hm
      · rename_i hi
        rcases List.mem_insert_iff.mp hm with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨l₁, l₂, hds, _⟩ := List.lookup_eq_some_iff.mp hd
          exact Or.inr ⟨o, ho, i, k, d, hmsg, ha, hi, hds ▸ List.mem_append_right _
            List.mem_cons_self, rfl⟩
        · exact ih he
      · exact ih hm
    next => exact ih hm
  next => exact ih hm

/-- Handling an object, a release check and the retries keep the noted receipts. -/
private theorem handled_receipts (r : List (Nat × Nat)) :
    (∀ (U : Local ep p) o ds, U.node.ac.proposalReceipts = r →
      (Family.ingest U o ds).node.ac.proposalReceipts = r) ∧
    (∀ U : Local ep p, U.node.ac.proposalReceipts = r →
      (Family.release U).node.ac.proposalReceipts = r) ∧
    ∀ (k : Nat) (U : Local ep p), U.node.ac.proposalReceipts = r →
      (Family.retry k U).node.ac.proposalReceipts = r := by
  have hi (U : Local ep p) o ds (h : U.node.ac.proposalReceipts = r) :
      (Family.ingest U o ds).node.ac.proposalReceipts = r :=
    ingest_ind (Q := fun V => V.node.ac.proposalReceipts = r) h (fun _ _ _ _ _ => h)
      (fun _ _ => h) (fun _ m _ _ _ _ => (step_receipts (params U) _ _ _ _ (.message m)).trans h)
      (fun _ _ _ _ _ _ _ => h) (fun _ B d _ _ _ _ => (onBlock_field (declared U d) B
        (·.proposalReceipts) fun Ψ => step_receipts (params U) _ _ Ψ _ (.block B)).trans h)
  have hr (U : Local ep p) (h : U.node.ac.proposalReceipts = r) :
      (Family.release U).node.ac.proposalReceipts = r := by rwa [release_node]
  exact ⟨hi, hr, fun k _ => retry_ind (fun _ _ _ h => h) hi hr k⟩

private theorem process_receipts (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (process L o ds).node.ac.proposalReceipts =
      (Family.noteProposals L o.parts ds).node.ac.proposalReceipts := by
  obtain ⟨hi, hr, hk⟩ := handled_receipts (ep := ep) (p := p)
    (Family.noteProposals L o.parts ds).node.ac.proposalReceipts
  unfold Family.process
  exact List.foldlRecOn (motive := fun U : Local ep p => U.node.ac.proposalReceipts = _) _ _ rfl
    fun U h x _ => hk _ _ (hr _ (hi U x ds h))

private theorem recordOwn_receipts (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.recordOwn L o ds).node.ac.proposalReceipts =
      (Family.noteProposals L [o] ds).node.ac.proposalReceipts :=
  have ⟨hi, hr, hk⟩ := handled_receipts (ep := ep) (p := p) _
  Family.recordOwn_ind (hi _ o ds rfl) hr hk

/-- The noted proposals of a node. -/
private def receiptLog (L : Local ep p) : List (Nat × Nat) := L.node.ac.proposalReceipts

/-- Only a receive duty notes proposals. -/
private theorem act_receipts (L : Local ep p) (d : Duty) (hd : ∀ t, d ≠ .receive t) :
    (Family.act L d).1.node.ac.proposalReceipts = L.node.ac.proposalReceipts := by
  classical
  obtain ⟨-, hr, hk⟩ := handled_receipts (ep := ep) (p := p) L.node.ac.proposalReceipts
  have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.proposalReceipts = _ :=
    step_receipts (params L) L.key _ _ _ .proposal
  change receiptLog (Family.act L d).1 = receiptLog L
  cases d with
  | receive t => exact (hd t rfl).elim
  | tick t => exact step_receipts (params L) _ _ _ t .tick
  | retry => exact hk _ L rfl
  | release => exact hr L rfl
  | propose s => simp only [Family.act]; split <;> exact hp
  | offer s => simp only [Family.act]; split <;> rfl
  | attest => simp only [Family.act]; (repeat' split) <;> rfl

end Family

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

theorem BlockCorrespondence.clock {L : Family.Local ep (pubOf r.1)}
    (h : BlockCorrespondence L) (t : Time) (tx : List Tx) :
    BlockCorrespondence ((RunProto r).clock L t tx) := by
  exact h

theorem blockCorrespondence_atCut (v : V) (i : Nat) :
    BlockCorrespondence (Reads.atCut r v i) :=
  RunInv.stateBefore (rho := r.2) (v := v) (I := BlockCorrespondence)
    { blockCorrespondence_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun t h => h.keep rfl h.erase } (BlockCorrespondence.init _ _) i

/-- Pool provenance at a reader: every HEAD and PTC ballot in the AC pools of `v` at event
cut `i` is the reader's own, or comes from an authentic object the reader has seen. -/
private theorem locallyBacked_atCut (v : V) (i : Nat) : LocallyBacked (Reads.atCut r v i) :=
  RunInv.stateBefore (rho := r.2) (v := v) (I := LocallyBacked)
    { locallyBacked_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ _ => ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩ }
    ⟨List.forall_mem_nil _, List.forall_mem_nil _⟩ i

/-- Every HEAD ballot in a reader's pool is its own or authentically seen. -/
theorem head_pool_backed_atCut (v : V) (i : Nat) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads) :
    Wire.backed (Reads.atCut r v i).seen (.head a) ∨ a.signer = (Reads.atCut r v i).key :=
  (locallyBacked_atCut r v i).1 _ ha

open CallLog in
/-- The seen envelopes are stored and the outbox is bare at every cut. -/
private theorem seenEnvelopes_atCut (v : V) (i : Nat) : SeenEnvelopes (Reads.atCut r v i) ∧
    ∀ c ∈ (Reads.atCut r v i).outbox, c.2 = [] := by
  refine ⟨?_, RunInv.stateBefore (rho := r.2) (v := v) (I := fun L => ∀ c ∈ L.outbox, c.2 = [])
    { outbox_bare with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun _ => List.forall_mem_nil _
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ _ => List.forall_mem_nil _ } (List.forall_mem_nil _) i⟩
  induction i with
  | zero => exact fun _ _ ho => absurd ho List.not_mem_nil
  | succ i ih =>
    exact (seenEnvelopes_steps _).next_cut (I := fun L _ => SeenEnvelopes L) anyObj_supplies
      ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) ih (fun _ _ => ih) (fun _ => ih) fun _ => ih

theorem restart_le_atCut (hv : (epbsSystem ep V).Valid r) (v : V) {k i : Nat}
    {u : Time} (hk : k < i) (he : r.2.events[k]? = some (.restart v u)) :
    (u : WithBot Time) ≤ (Reads.atCut r v i).node.ac.restartTime := by
  induction i, hk using Nat.le_induction with
  | base =>
    change (u : WithBot Time) ≤ (r.2.stateBefore (k + 1) v).st.node.ac.restartTime
    rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
    exact le_rfl
  | succ i hi ih =>
    refine CallLog.next_cut_cases (r := r) (y := v) (k := i)
      (I := fun L _ => (u : WithBot Time) ≤ L.node.ac.restartTime) ih (fun t _ => ?_)
      (fun o t _ => ?_) fun t ht => ?_
    · rw [CallLog.tickLog_state]
      exact r.2.tick_invariant (fun L => (u : WithBot Time) ≤ L.node.ac.restartTime) _ v t
        (fun L d _ h => h.trans_eq (act_restartTime L d).symm)
        (fun L o ds _ h => h.trans_eq (recordOwn_restartTime L o ds).symm) ih
    · rw [CallLog.deliverLog_state]
      exact r.2.deliver_invariant (fun L => (u : WithBot Time) ≤ L.node.ac.restartTime) _ v o t
        (fun L d _ h => h.trans_eq (act_restartTime L d).symm)
        (fun L o ds _ h => h.trans_eq (recordOwn_restartTime L o ds).symm) ih
    · have h := evtTime_mono hv (Nat.le_of_succ_le hi) (List.getElem?_eq_some_iff.mp ht).1
      rw [evtTime_of_getElem he, evtTime_of_getElem ht] at h
      exact WithBot.coe_le_coe.mpr h

open CallLog in
omit [DecidableEq V] in
/-- Inside an event: the seen envelopes are stored, the outbox is bare, the AC messages still to be
released carry nothing, and the released envelopes `R` are held. -/
private theorem released_envelopes_held {E : Env V} (ρ : Run (epbsFamily ep) E) (v : V)
    (nd₀ : EngineNode ep E) : EventInd ρ v (fun _ => True) nd₀ fun nd R _ cs =>
      (SeenEnvelopes nd.st ∧ ∀ c ∈ nd.st.outbox, c.2 = []) ∧
        (∀ c ∈ cs, ∀ m, c.msg = .data (.ac m) → c.carried = []) ∧
        ∀ o ∈ R, ∀ E, o.msg = .data (.ac (.envelope E)) → Wire.authentic o (.envelope E) →
          E.root ≠ ep.genesisRoot → nd.st.node.ac.holds E where
  record nd R _ c cs d := by
    rintro ⟨⟨hs, hb⟩, hc, hR⟩
    have hs' := (seenEnvelopes_steps nd.st).recordOwn anyObj_supplies (ℓ := []) (o := c)
      (ds := digests ρ.hash c) d trivial hs
    rw (config := {transparency := .default}) [recordOwnLog_state] at hs' ⊢
    refine ⟨⟨hs', outbox_bare.recordAny hb⟩, fun x hx => hc x (List.mem_cons_of_mem _ hx),
      fun o ho E hm ha hg => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact (hR o ho E hm ha hg).imp fun _ => (recordOwn_envelopes_mono _ _ _ ·)
    · obtain rfl := List.mem_singleton.mp ho
      have hcar := hc o List.mem_cons_self _ hm
      obtain ⟨au, _, _⟩ := o
      cases hm; cases ha; cases hcar
      refine hs' E hg (FGProjection.Calls.mem_seen_recordOwn _ _ _ ?_ ?_ ?_)
      · rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h
      · rintro (⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩) <;> cases h
      · rintro ⟨_, _, _, _, h, -⟩; cases h
  skip _ _ _ _ _ _ h := ⟨h.1, fun x hx => h.2.1 x (List.mem_cons_of_mem _ hx), h.2.2⟩
  act nd R _ d _ := by
    rintro ⟨⟨hs, hb⟩, -, hR⟩
    have hs' := (seenEnvelopes_steps nd.st).act anyObj_supplies (ℓ := []) d hs
    rw (config := {transparency := .default}) [actLog_state] at hs' ⊢
    refine ⟨⟨hs', outbox_bare.act_state (fun _ _ => List.forall_mem_nil _) hb d
      fun _ _ => ⟨hb, fun _ _ _ _ => trivial⟩⟩, fun c hc m hm => ?_,
      fun o ho E hm ha hg => (hR o ho E hm ha hg).imp fun _ => (act_envelopes_mono _ d ·)⟩
    obtain ⟨m', cs, hmem, -, -, rfl⟩ := ρ.mem_signedCandidate_msgs.mp hc
    exact act_message_bare hb d _ hmem _ hm
  gossip nd R _ t h := by
    refine ⟨h.1, fun c hc m hm => ?_, h.2.2⟩
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
    change mc ∈ (if nd.st.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))) at hmc
    split at hmc
    · cases hmc
    · obtain rfl := List.mem_singleton.mp hmc
      cases hm

/-- **A released envelope is held after its release event**: the releaser's node holds an
authentic envelope it released at event `i` at the cut after `i`. -/
theorem event_holds_released_envelope {v : V} {i : Nat} {t : Time}
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (he : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i) (hgE : E.root ≠ ep.genesisRoot) :
    (Reads.atCut r v (i + 1)).node.ac.holds E := by
  have hI := released_envelopes_held r.2 v (r.2.stateBefore i v)
  have h₀ := seenEnvelopes_atCut r v i
  change (r.2.stateBefore (i + 1) v).st.node.ac.holds E
  rcases he with ht | ⟨x, hd⟩
  · rw [r.2.stateBefore_succ ht, Run.step, Function.update_self]
    simp only [Run.releasesAt, ht] at ho
    rw [← CallLog.tickLog_state] at ho ⊢
    by_cases hw : r.1.awake v t = true
    · exact (hI.tick hw (fun _ _ => trivial) ⟨h₀, List.forall_mem_nil _,
        List.forall_mem_nil _⟩).2.2 o ho E hm ha hgE
    · rw [CallLog.tickLog_of_asleep hw] at ho
      cases ho
  · rw [r.2.stateBefore_succ hd, Run.step, Function.update_self]
    simp only [Run.releasesAt, hd] at ho
    rw [← CallLog.deliverLog_state] at ho ⊢
    exact (hI.deliver (fun _ _ => trivial) ⟨h₀, List.forall_mem_nil _,
      List.forall_mem_nil _⟩).2.2 o ho E hm ha hgE

/-- Every proposal receipt in `rs` has a signed source among the parts of `S`. -/
private def Sourced (S : List (RunProto r).Object) (rs : List (Nat × Nat)) : Prop :=
  ∀ s root, (s, root) ∈ rs →
    ∃ o ∈ closure S, ∃ B, SignedProposal ep r o B ∧ B.slot = s ∧ B.root = root

open CallLog in
/-- The proposal receipts of an engine node have signed sources in its view, and the parts of its
queued deliveries are in that view, with true digests. -/
private def ReceiptsFrom (nd : EngineNode ep r.1) : Prop :=
  Sourced r nd.seen nd.st.node.ac.proposalReceipts ∧
  ∀ e ∈ nd.st.inbox, (∀ o ∈ e.1.parts, o ∈ closure nd.seen) ∧ ∀ x ∈ e.2, x.2 = r.2.hash x.1

private theorem Sourced.note {L : Family.Local ep (pubOf r.1)} {S : List (RunProto r).Object}
    (h : Sourced r S L.node.ac.proposalReceipts)
    {os : List (RunProto r).Object} {ds : List (Wire.Item (Fintype.card V) × Nat)}
    (ho : ∀ o ∈ os, o ∈ closure S) (hd : ∀ x ∈ ds, x.2 = r.2.hash x.1) :
    Sourced r S (Family.noteProposals L os ds).node.ac.proposalReceipts := by
  intro s root hr
  rcases noteProposals_source L os ds hr with hold | ⟨o, hos, i, k, d, hm, ha, hi, hds, he⟩
  · exact h s root hold
  · obtain rfl : d = r.2.hash i := hd (i, d) hds
    exact ⟨o, ho o hos, i.beacon ep.genesisRoot (r.2.hash i) k, ⟨i, hm, by subst hi; exact ha, rfl⟩,
      hi, he.symm⟩

private theorem digests_true (o : (RunProto r).Object) :
    ∀ x ∈ digests r.2.hash o, x.2 = r.2.hash x.1 := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  rfl

open CallLog in
/-- `ReceiptsFrom` when the engine has seen one more object. -/
private theorem ReceiptsFrom.seen {nd : EngineNode ep r.1} (h : ReceiptsFrom r nd)
    (o : (RunProto r).Object) : ReceiptsFrom r ⟨nd.st, nd.seen ++ [o]⟩ :=
  have incl {x} (hx : x ∈ closure nd.seen) : x ∈ closure (nd.seen ++ [o]) :=
    closure_mono (fun _ => List.mem_append_left _) hx
  ⟨fun s root hr => (h.1 s root hr).imp fun _ => .imp_left incl,
    fun e he => ⟨fun x hx => incl ((h.2 e he).1 x hx), (h.2 e he).2⟩⟩

open CallLog in
private theorem receiptsFrom_event (v : V) (nd₀ : EngineNode ep r.1) :
    EventInd r.2 v (fun _ => True) nd₀ fun nd _ _ _ => ReceiptsFrom r nd where
  record nd _ _ c _ d h := by
    have h := h.seen r c
    rw (config := {transparency := .default}) [recordOwnLog_state]
    have hc : c ∈ closure (nd.seen ++ [c]) := mem_closure_of_mem (by simp)
    exact ⟨(recordOwn_receipts nd.st c _).symm ▸
        h.1.note r (List.forall_mem_singleton.mpr hc) (digests_true r c),
      (inbox_recordOwn nd.st c _).symm ▸ h.2⟩
  skip _ _ _ _ _ _ h := h
  gossip _ _ _ _ h := h
  act nd _ _ d _ h := by
    rw (config := {transparency := .default}) [actLog_state]
    refine ⟨?_, ?_⟩
    · by_cases hd : ∃ t, d = .receive t
      · obtain ⟨t, rfl⟩ := hd
        exact List.foldlRecOn (motive := fun U : Family.Local ep (pubOf r.1) =>
            Sourced r nd.seen U.node.ac.proposalReceipts) nd.st.inbox
          (fun U (o, ds) => Family.process U o ds) (b := {nd.st with time := t, inbox := []}) h.1
          fun U hU e he => (process_receipts U e.1 e.2).symm ▸
            Sourced.note r hU (h.2 e he).1 (h.2 e he).2
      · exact (act_receipts nd.st d fun t ht => hd ⟨t, ht⟩).symm ▸ h.1
    · dsimp only
      rw (config := {transparency := .default}) [inbox_act]
      cases d with
      | receive t => exact List.forall_mem_nil _
      | _ => exact h.2

open CallLog in
private theorem receiptsFrom_atCut (v : V) (j : Nat) : ReceiptsFrom r (r.2.stateBefore j v) := by
  induction j with
  | zero => exact ⟨fun _ _ => nofun, List.forall_mem_nil _⟩
  | succ j ih =>
    have hI := receiptsFrom_event r v (r.2.stateBefore j v)
    cases he : r.2.events[j]? with
    | none =>
      rwa [show r.2.stateBefore (j + 1) = r.2.stateBefore j by
        simp [Run.stateBefore, List.take_add_one, he]]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e <;> obtain rfl := hw <;> simp only [Event.node, Run.step, Function.update_self]
        · rename_i v t
          rw [← tickLog_state]
          by_cases hw : r.1.awake v t = true
          · exact hI.tick hw (fun _ _ => trivial) ih
          · rw [tickLog_of_asleep hw]
            exact ih
        · rename_i v o t
          rw [← deliverLog_state]
          have ih := ih.seen r o
          exact hI.deliver (fun _ _ => trivial) ⟨ih.1, List.forall_mem_append.mpr ⟨ih.2,
            List.forall_mem_singleton.mpr ⟨fun x hx => (mem_closure_iff _ _).mpr
              ⟨o, by simp, hx⟩, digests_true r o⟩⟩⟩
        · exact ⟨ih.1, List.forall_mem_nil _⟩
      · have ho : r.2.step (r.2.stateBefore j) e v = r.2.stateBefore j v := by
          cases e <;> exact Function.update_of_ne (Ne.symm hw) _ _
        rwa [ho]

/-- Proposal receipts have signed sources in the voter's own view, including sources
recorded before their dependencies allow admission to the frame. -/
theorem proposalReceipt_source_atCut (v : V) (j : Nat) {s root : Nat}
    (h : (s, root) ∈ (Reads.atCut r v j).node.ac.proposalReceipts) :
    ∃ o ∈ r.2.ViewIdx v j, ∃ B, SignedProposal ep r o B ∧ B.slot = s ∧ B.root = root :=
  (receiptsFrom_atCut r v j).1 s root h

/-- **The input queues at a cut.** Between events a node's delivery queue is empty (every event
that fills it drains it in its `.receive` duty, and a restart clears it), and its deferred
inputs are block items. -/
theorem inputs_atCut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    DeferredItems (Reads.atCut r v j) ∧ (Reads.atCut r v j).inbox = [] := by
  refine ⟨RunInv.stateBefore (rho := r.2) (v := v) (I := DeferredItems)
    { deferredItems_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ _ => List.forall_mem_nil _ } (List.forall_mem_nil _) j,
    ((FGProjection.RunCuts.queues_iff r.2).mp (FGProjection.RunCuts.runQueues r.2 j v)).2 ?_⟩
  change r.2.ownKey v ∈ r.2.sel .localDuty
  rw [show r.2.sel .localDuty = Finset.univ from
    (show r.2.ExecutionValid from hv).selValid .localDuty]
  exact Finset.mem_univ _

end Run

end Consensus.EpbsGoldilocks

end
