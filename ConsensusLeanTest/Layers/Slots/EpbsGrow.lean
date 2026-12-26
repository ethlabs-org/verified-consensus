module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A node of today's ePBS has each block no earlier than what it builds on

A block waits for its parent, and for the payload of the parent if it builds on it. So the first
receipt of a block is no earlier than that of its parent, or of this payload (`Grows`). This holds
at every cut of a run (`grows_atCut`), and for the state and the frame of every call inside an event
(`grows_call`), where nodes look for heads. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsNode

open Consensus Consensus.EpbsGoldilocks Model Family Wire CallLog

section State

variable {n : Nat}

/-- **The state has each block of `tree` no earlier than what it builds on.** -/
@[expose] def Grows (tree : Set (Beacon n)) (A : EpbsGoldilocks.State n) : Prop :=
  ∀ C ∈ tree, ∀ E ∈ tree, ∀ st, ChildBinds C E st → A.targetStamp ⟨C.root, st⟩ ≤ A.targetStamp ⟨E.root, .pending⟩

theorem Grows.mono {tree tree' : Set (Beacon n)} {A : EpbsGoldilocks.State n} (h : Grows tree A) (hs : tree' ⊆ tree) : Grows tree' A :=
  fun C hC E hE => h C (hs hC) E (hs hE)
/-- Only blocks and envelopes matter. -/
theorem Grows.congr {tree : Set (Beacon n)} {A A' : EpbsGoldilocks.State n} (h : Grows tree A) (hb : A'.blocks = A.blocks) (he : A'.envelopes = A.envelopes) : Grows tree A' := by
  intro C hC E hE st hs
  have := h C hC E hE st hs
  unfold State.targetStamp at this ⊢
  rwa [hb, he]
/-- What the payment evidence of blocks is does not matter. -/
theorem Grows.erase {Φ : Frame n} {A : EpbsGoldilocks.State n} (h : Grows Φ.tree A) : Grows (eraseFrame Φ).tree A := by
  rintro _ ⟨C, hC, rfl⟩ _ ⟨E, hE, rfl⟩ st hs
  exact h C hC E hE st hs

/-- The same, entry by entry: for each receipt of a block there is one of what it builds on that is no later. -/
private def Entries (tree : Set (Beacon n)) (A : EpbsGoldilocks.State n) : Prop :=
  ∀ C ∈ tree, ∀ E ∈ tree, ∀ st, ChildBinds C E st → ∀ x ∈ A.blocks, x.1.root = E.root →
    (∃ y ∈ A.blocks, y.1.root = C.root ∧ y.2 ≤ x.2) ∧ (st = .full → ∃ z ∈ A.envelopes, z.2 ≤ x.2 ∧ z.1.Binds C id)

private theorem Entries.grows {tree : Set (Beacon n)} {A : EpbsGoldilocks.State n} (h : Entries tree A) (hb : ∀ C ∈ tree, ∃ t, (eraseBlock C, t) ∈ A.blocks) : Grows tree A := by
  intro C hC E hE st hs
  refine le_of_forall_gt fun cut hcut => ?_
  have hcut : State.stamp A.blocks (fun B => B.root = E.root) < cut := hcut
  obtain ⟨x, hx, hr, hlt⟩ := AC.stamp_lt_iff.1 hcut
  obtain ⟨⟨y, hy, hyr, hyx⟩, hf⟩ := h C hC E hE st hs x hx hr
  have hy' : State.stamp A.blocks (fun B => B.root = C.root) < cut := AC.stamp_lt_iff.2 ⟨y, hy, hyr, lt_of_le_of_lt (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hyx)) hlt⟩
  unfold State.targetStamp
  dsimp only
  split
  · rename_i hst
    obtain ⟨z, hz, hzx, hzb⟩ := hf hst
    obtain ⟨t, ht⟩ := hb C hC
    exact max_lt hy' (AC.stamp_lt_iff.2 ⟨z, hz, ⟨_, t, ht, rfl, hzb⟩, lt_of_le_of_lt (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hzx)) hlt⟩)
  · exact hy'
end State

section Node
variable {ep : EpbsParams} {p : Public}

/-- An envelope that is new after a call has the time of the call. -/
private theorem call_envelopes {sp : Goldilocks.AC.ACParams} (i : Fin sp.n) (A : EpbsGoldilocks.State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ∀ z ∈ ((epbsAC sp).step i A Φ t c).1.envelopes, z ∈ A.envelopes ∨ z.2 = t := by
  intro z hz
  cases c with
  | tick => 
    have e : ((epbsAC sp).step i A Φ t .tick).1.envelopes = A.envelopes := tick_envelopes sp (eraseState A) (eraseFrame Φ) t i
    exact .inl (e ▸ hz)
  | proposal =>
    have e : (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes = A.envelopes := by
      unfold AC.proposal
      dsimp only
      split <;> rfl
    exact .inl (e ▸ hz)
  | toFG | restart => exact .inl hz
  | message m => 
    have e : ((epbsAC sp).step i A Φ t (.message m)).1.envelopes = (AC.receive sp (eraseState A) t m).envelopes := (tryHead_envelopes ..).trans (optimistic_envelopes ..)
    exact (AC.receive_envelopes sp (A := eraseState A) (e ▸ hz)).imp_right fun h => h.2.1
  | block B =>
    have e : ((epbsAC sp).step i A Φ t (.block B)).1.envelopes = A.envelopes := by
      refine (tryHead_envelopes ..).trans ((optimistic_envelopes ..).trans ?_)
      split <;> rfl
    exact .inl (e ▸ hz)

/-- A node that has a block has its parent. -/
private def Closed {hn : 0 < p.n} (st : NodeSt ep p hn) : Prop :=
  (∀ ρ D, st.fg.blocks ρ = some D → D.root = ρ) ∧ ∀ ρ D, st.fg.blocks ρ = some D → D.parent = none ∨ ∃ Q, st.fg.blocks Q.root = some Q ∧ D.parent = some Q.root

private theorem closed_node {hn : 0 < p.n} (k : Fin p.n) : NodeInv (ep := ep) (hn := hn) k Closed := by
  rintro st st' hs ⟨h1, h2⟩
  rcases hs.blocks with hb | ⟨B, hB, hb⟩
  · unfold Closed; rw [hb]; exact ⟨h1, h2⟩
  have old : ∀ {ρ D}, st.fg.blocks ρ = some D → st'.fg.blocks ρ = some D := fun {ρ D} hD => by
    rw [hb, Function.update_of_ne, hD]
    rintro rfl
    exact Option.some_ne_none _ (hD.symm.trans hB.fresh)
  have new : ∀ {ρ D}, st'.fg.blocks ρ = some D → ρ = B.root ∧ D = B ∨ st.fg.blocks ρ = some D := fun {ρ D} hD => by
    rw [hb] at hD
    by_cases h : ρ = B.root
    · subst h
      rw [Function.update_self] at hD
      exact Or.inl ⟨rfl, (Option.some.inj hD).symm⟩
    · exact Or.inr (by rwa [Function.update_of_ne h] at hD)
  obtain ⟨ρ', P, hρ, hP, -, -⟩ := hB.parent
  obtain rfl := h1 _ _ hP
  refine ⟨fun ρ D hD => ?_, fun ρ D hD => ?_⟩
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    exacts [rfl, h1 ρ D hD]
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    · exact Or.inr ⟨P, old hP, hρ⟩
    · exact (h2 ρ D hD).imp_right fun ⟨Q, hQ, h⟩ => ⟨Q, old hQ, h⟩

/-- What holds of a node until time `T`. -/
private structure Held (T : Time) (L : Local ep p) : Prop where
  blocks : ∀ x ∈ L.node.ac.blocks, x.2 ≤ T
  envelopes : ∀ z ∈ L.node.ac.envelopes, z.2 ≤ T
  same : BlockCorrespondence L
  ready : FullParentsReady (ep := ep) (hn := Nat.zero_lt_of_lt L.key.isLt) L.node
  closed : Closed (ep := ep) (hn := Nat.zero_lt_of_lt L.key.isLt) L.node
  entries : Entries L.node.fg.tree L.node.ac

private theorem Held.grows {T : Time} {L : Local ep p} (h : Held T L) : Grows L.node.fg.tree L.node.ac := h.entries.grows (blockCorrespondence_iff.1 h.same).1

/-- What a step at time `T` adds. -/
private structure Next (T : Time) {sp : Goldilocks.AC.ACParams} (N M : Goldilocks.NodeState (epbsAC sp)) : Prop where
  tree : N.fg.tree ⊆ M.fg.tree
  blocks : N.ac.blocks ⊆ M.ac.blocks ∧ ∀ x ∈ M.ac.blocks, x ∈ N.ac.blocks ∨ x.2 = T
  envelopes : N.ac.envelopes ⊆ M.ac.envelopes ∧ ∀ z ∈ M.ac.envelopes, z ∈ N.ac.envelopes ∨ z.2 = T

private theorem Held.next {T : Time} {L U : Local ep p} (h : Held T L) (n : Next T L.node U.node) (same : BlockCorrespondence U) (ready : FullParentsReady (ep := ep) (hn := Nat.zero_lt_of_lt U.key.isLt) U.node)
    (closed : Closed (ep := ep) (hn := Nat.zero_lt_of_lt U.key.isLt) U.node) : Held T U := by
  have hb : ∀ x ∈ U.node.ac.blocks, x.2 ≤ T := fun x hx => (n.blocks.2 x hx).elim (h.blocks x) fun h => h.le
  have he : ∀ z ∈ U.node.ac.envelopes, z.2 ≤ T := fun z hz => (n.envelopes.2 z hz).elim (h.envelopes z) fun h => h.le
  refine ⟨hb, he, same, ready, closed, fun C hC E hE st hs x hx hr => ?_⟩
  have one : ∀ {X Y : Beacon p.n}, X ∈ U.node.fg.tree → Y ∈ U.node.fg.tree → X.root = Y.root → X = Y := fun {X Y} hX hY e => by
    have hX : U.node.fg.blocks X.root = some X := hX
    have hY : U.node.fg.blocks Y.root = some Y := hY
    rw [e, hY] at hX
    exact (Option.some.inj hX).symm
  rcases n.blocks.2 x hx with hx | hx
  · -- the block was there before, and so was its parent
    obtain ⟨D, hD, hDx⟩ := (blockCorrespondence_iff.1 h.same).2.1 x.1 x.2 hx
    obtain rfl : D = E := one (n.tree hD) hE ((congrArg Goldilocks.Block.root hDx).trans hr)
    have hCL : C ∈ L.node.fg.tree := by
      rcases h.closed.2 _ _ hD with hn | ⟨Q, hQ, hp⟩
      · exact (Option.some_ne_none _ (hs.1.symm.trans hn)).elim
      · obtain rfl : Q = C := one (n.tree hQ) hC (Option.some.inj (hp.symm.trans hs.1))
        exact hQ
    obtain ⟨⟨y, hy, h1⟩, h2⟩ := h.entries C hCL D hD st hs x hx hr
    exact ⟨⟨y, n.blocks.1 hy, h1⟩, fun hf => have ⟨z, hz, h3⟩ := h2 hf; ⟨z, n.envelopes.1 hz, h3⟩⟩
  · -- the block came just now
    rw [hx]
    obtain ⟨t, ht⟩ := (blockCorrespondence_iff.1 same).1 C hC
    refine ⟨⟨_, ht, rfl, hb _ ht⟩, fun hf => ?_⟩
    subst hf
    obtain ⟨P, ⟨w, hw⟩, hP, -⟩ := ready.ready_of_binding hC hE hs
    exact ⟨_, hw, he _ hw, hP⟩

private theorem Next.refl {T : Time} {sp : Goldilocks.AC.ACParams} {N M : Goldilocks.NodeState (epbsAC sp)} (h1 : M.fg.blocks = N.fg.blocks) (h2 : M.ac.blocks = N.ac.blocks) (h3 : M.ac.envelopes = N.ac.envelopes) : Next T N M := by
  refine ⟨fun B hB => ?_, ?_, ?_⟩
  · change M.fg.blocks _ = _; rw [h1]; exact hB
  · rw [h2]; exact ⟨fun _ h => h, fun _ => .inl⟩
  · rw [h3]; exact ⟨fun _ h => h, fun _ => .inl⟩

private theorem Next.call {T : Time} {L : Local ep p} (h : BlockCorrespondence L) (c : (epbsAC (params L)).Call) (hc : ∀ B, c ≠ .block B) :
    Next T L.node (Goldilocks.Node.acCall L.key L.node T c).1 := by
  have hb : (Goldilocks.Node.acCall L.key L.node T c).1.ac.blocks = L.node.ac.blocks := (AC.step_blocks (params L) L.key L.node.ac _ T c hc).trans h.erase
  refine ⟨fun _ h => h, by rw [hb]; exact ⟨fun _ h => h, fun _ => .inl⟩, ?_⟩
  exact ⟨fun _ hx => (step_payload_mono (sp := params L) L.key L.node.ac (Goldilocks.Node.frame L.node) T c).1 hx, call_envelopes (sp := params L) L.key L.node.ac _ T c⟩

private theorem Next.block {L : Local ep p} (h : BlockCorrespondence L) {B : Beacon p.n} (hs : ¬ (params L).slot L.time < B.slot) :
    Next L.time L.node (Goldilocks.Node.onBlock L.key L.node L.time B).1 := by
  have hE := onBlock_envelopes L B
  obtain ⟨-, e⟩ | ⟨fg, hf, e⟩ := onBlock_cases hs
  · rw [e]; exact .refl rfl rfl rfl
  obtain ⟨hn, hu⟩ := store_onBlock_blocks hf
  have hb : (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks = (eraseBlock B, L.time) :: L.node.ac.blocks := by
    refine (AC.step_block_blocks (params L) L.key _ _ L.time B ?_).trans (congrArg (_ :: ·) h.erase)
    rintro ⟨D, u, hD, hr⟩
    obtain ⟨K, hK, rfl⟩ := (blockCorrespondence_iff.1 h).2.1 D u (h.erase ▸ hD)
    change L.node.fg.blocks K.root = some K at hK
    rw [show K.root = B.root from hr] at hK
    exact Option.some_ne_none _ (hK.symm.trans hn)
  rw [e] at hE ⊢
  refine ⟨fun D hD => ?_, ?_, by rw [hE]; exact ⟨fun _ h => h, fun _ => .inl⟩⟩
  · change fg.blocks D.root = some D
    have hD : L.node.fg.blocks D.root = some D := hD
    rw [hu, Function.update_of_ne]
    · exact hD
    · intro hr
      rw [hr] at hD
      exact Option.some_ne_none _ (hD.symm.trans hn)
  · rw [hb]
    exact ⟨fun _ hx => List.mem_cons_of_mem _ hx, fun x hx => (List.mem_cons.1 hx).symm.imp_right fun e => congrArg Prod.snd e⟩

private theorem same_inv : DutyInv (ep := ep) (p := p) AnyObj BlockCorrespondence where
  pending _ _ _ := trivial
  step {L _ _} s h := by
    cases s with
    | message o m => exact h.call L.time (.message m) nofun rfl
    | attestation o a => exact h.attestation a
    | block o ds B d => exact (BlockCorrespondence.onBlock (L := declared _ d) (h.keep rfl rfl) B).keep rfl rfl
    | _ => exact h.keep rfl rfl
  own {L _ _ _} s h := by
    cases s with
    | tick t => exact h.call t .tick nofun rfl
    | proposal => exact h.call L.time .proposal nofun rfl
    | toFG => exact h.call L.time .toFG nofun rfl
    | _ => exact h.keep rfl rfl

private theorem ready_inv (hn : 0 < p.n) : DutyInv (ep := ep) (p := p) AnyObj fun L => FullParentsReady (ep := ep) (hn := hn) L.node :=
  NodeInv.duty fun k => FullParentsReady.inv k
private theorem closed_inv (hn : 0 < p.n) : DutyInv (ep := ep) (p := p) AnyObj fun L => Closed (ep := ep) (hn := hn) L.node := NodeInv.duty closed_node

private theorem next_step {L U : Local ep p} {ℓ} (s : LocalStep AnyObj L U ℓ) (h : BlockCorrespondence L) : Next L.time L.node U.node := by
  cases s with
  | message o m => exact .call h (.message m) nofun
  | attestation o a => exact .refl (Goldilocks.Store.onAttestation_fields L.node.fg a).1 rfl rfl
  | block o ds B d _ _ _ _ hs =>
    have n := Next.block (L := declared L d) (h.keep rfl rfl) hs
    exact ⟨n.tree, n.blocks, n.envelopes⟩
  | _ => exact .refl rfl rfl rfl

/-! ## Calls -/

/-- **Each logged call leaves a state that has blocks in order**, for the frame that it was given. Inside a call blocks and envelopes come first, so this is so whenever the call looks for a head. -/
@[expose] def Calls {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) : Prop :=
  ∀ e ∈ ℓ, ∀ l, e.cut = .ac l → Grows l.frame.tree e.acPost

private theorem frame_sub {sp : Goldilocks.AC.ACParams} (N : Goldilocks.NodeState (epbsAC sp)) : (Goldilocks.Node.frame N).tree ⊆ N.fg.tree := fun _ h => h.1

private theorem calls_append {sp : Goldilocks.AC.ACParams} {ℓ ℓ' : List (LogEntry sp)} (h : Calls ℓ) (h' : Calls ℓ') : Calls (ℓ ++ ℓ') := fun e he => (List.mem_append.1 he).elim (h e) (h' e)
private theorem calls_nil {sp : Goldilocks.AC.ACParams} : Calls ([] : List (LogEntry sp)) := fun _ h => by cases h

private theorem calls_of {L : Local ep p} {g} {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hf : ∀ l, .ac l ∈ r.2 → l.frame.tree ⊆ r.1.fg.tree) (h : Grows r.1.fg.tree r.1.ac) : Calls (entries L g r) := by
  intro e he l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  have hl : c = .ac l := hl
  subst hl
  exact h.mono (hf l hc)

private theorem calls_step {L U : Local ep p} {ℓ} (s : LocalStep AnyObj L U ℓ) {T : Time} (h : Held T U) : Calls ℓ := by
  have hg := h.grows
  cases s with
  | message o m => exact calls_of (fun l hl => by cases List.mem_singleton.1 hl; exact frame_sub L.node) hg
  | attestation o a => exact calls_of (fun l hl => by cases List.mem_singleton.1 hl) hg
  | block o ds B d _ _ _ _ hs =>
    refine calls_of (fun l hl => ?_) hg
    obtain ⟨-, e⟩ | ⟨fg, hf, e⟩ := onBlock_cases (S := declared L d) hs
    · rw [e] at hl; cases List.mem_singleton.1 hl
    · rw [e] at hl ⊢
      rcases List.mem_cons.1 hl with hl | hl
      · cases hl
      · cases List.mem_singleton.1 hl; exact frame_sub {(declared L d).node with fg := fg}
  | _ => exact calls_nil

private theorem calls_own {L U : Local ep p} {d ℓ} (s : OwnStep L U d ℓ) {T : Time} (h : Held T U) : Calls ℓ := by
  have hg := h.grows
  cases s with
  | tick t => exact calls_of (fun l hl => by cases List.mem_singleton.1 hl; exact frame_sub L.node) hg
  | proposal => exact calls_of (fun l hl => by cases List.mem_singleton.1 hl; exact frame_sub L.node) hg
  | toFG => exact calls_of (fun l hl => by cases List.mem_singleton.1 hl; exact frame_sub L.node) hg
  | record r B =>
    intro e he l hl
    cases List.mem_singleton.1 he
    cases hl
  | offer => exact calls_nil

private theorem Held.step {T : Time} {L U : Local ep p} {ℓ} (h : Held T L) (hT : L.time = T) (s : LocalStep AnyObj L U ℓ) : Held T U :=
  h.next (hT ▸ next_step s h.same) (same_inv.step s h.same) ((ready_inv (Nat.zero_lt_of_lt L.key.isLt)).step s h.ready) ((closed_inv (Nat.zero_lt_of_lt L.key.isLt)).step s h.closed)

private theorem next_own {T : Time} {L U : Local ep p} {d ℓ} (s : OwnStep L U d ℓ) (hd : DutyAt T d) (hT : L.time = T) (h : BlockCorrespondence L) : Next T L.node U.node := by
  cases s with
  | tick t => obtain rfl := hd t (.inl rfl); exact .call h .tick nofun
  | proposal => exact hT ▸ .call h .proposal nofun
  | toFG => exact hT ▸ .call h .toFG nofun
  | _ => exact .refl rfl rfl rfl
private theorem Held.own {T : Time} {L U : Local ep p} {d ℓ} (h : Held T L) (hT : L.time = T) (s : OwnStep L U d ℓ) (hd : DutyAt T d) : Held T U :=
  h.next (next_own s hd hT h.same) (same_inv.own s h.same) ((ready_inv (Nat.zero_lt_of_lt L.key.isLt)).own s h.ready) ((closed_inv (Nat.zero_lt_of_lt L.key.isLt)).own s h.closed)

end Node

/-! ## Runs -/

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- One event keeps all this, and its calls are in order. -/
private theorem held_event (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} (h : Held (evtTime r k) (Reads.atCut r y k)) :
    Held (evtTime r k) (Reads.atCut r y (k + 1)) ∧ Calls (eventLog r y k) := by
  have hr : ∀ (st : Goldilocks.NodeState (epbsAC (params (Reads.atCut r y k)))), NodeStep (ep := ep) (Reads.atCut r y k).key (Reads.atCut r y k).node st →
      FullParentsReady (ep := ep) (hn := Nat.zero_lt_of_lt (Reads.atCut r y k).key.isLt) st ∧ Closed (ep := ep) (hn := Nat.zero_lt_of_lt (Reads.atCut r y k).key.isLt) st :=
    fun st hs => ⟨FullParentsReady.inv _ _ _ hs h.ready, closed_node _ _ _ hs h.closed⟩
  have key : LogDutyInv (Reads.atCut r y k) (DutyAt (evtTime r k)) AnyObj fun L ℓ => (Held (evtTime r k) L ∧ L.time = evtTime r k) ∧ Calls ℓ :=
    { step := fun s ⟨⟨h1, h2⟩, h3⟩ => have h4 := h1.step h2 s; ⟨⟨h4, by cases s <;> exact h2⟩, calls_append h3 (calls_step s h4)⟩
      own := fun s hd ⟨⟨h1, h2⟩, h3⟩ => have h4 := h1.own h2 s hd; ⟨⟨h4, by cases s <;> exact h2⟩, calls_append h3 (calls_own s h4)⟩
      pending := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨h1.blocks, h1.envelopes, h1.same.keep rfl rfl, h1.ready, h1.closed, h1.entries⟩, h2⟩, h3⟩
      start := fun t hd ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨h1.blocks, h1.envelopes, h1.same.keep rfl rfl, h1.ready, h1.closed, h1.entries⟩, hd t (.inr rfl)⟩, h3⟩ }
  refine key.next_cut_valid hv ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) (Q := fun L ℓ => Held (evtTime r k) L ∧ Calls ℓ) (fun h => ⟨h.1.1, h.2⟩) ⟨h, calls_nil⟩
    (fun tx => ?_) (fun o => ?_) (fun _ _ _ _ _ => trivial) ?_
  · have := hr _ (.input _ (Blocks.encodeTxs tx))
    exact ⟨⟨⟨h.blocks, h.envelopes, h.same.keep rfl rfl, this.1, this.2, h.entries⟩, rfl⟩, calls_nil⟩
  · exact ⟨⟨⟨h.blocks, h.envelopes, h.same.keep rfl rfl, h.ready, h.closed, h.entries⟩, rfl⟩, calls_nil⟩
  · have n := Next.call (T := evtTime r k) h.same .restart nofun
    have := hr _ (.call _ (evtTime r k) .restart nofun)
    have h1 : Held (evtTime r k) (restartLog r.2 (r.2.stateBefore k y) y (evtTime r k)).1.st := h.next n (h.same.call (evtTime r k) .restart nofun rfl) this.1 this.2
    exact ⟨h1, calls_of (L := Reads.atCut r y k) (fun l hl => by cases List.mem_singleton.1 hl; exact frame_sub _) h1.grows⟩

private theorem held_atCut (hv : (epbsSystem ep V).Valid r) (y : V) : ∀ i, ∀ T, 0 ≤ T → (∀ k < i, k < r.2.events.length → evtTime r k ≤ T) → Held T (Reads.atCut r y i) := by
  intro i
  have mono : ∀ {T T' : Time} {L : Local ep (pubOf r.1)}, Held T L → T ≤ T' → Held T' L := fun h hT => ⟨fun x hx => (h.blocks x hx).trans hT, fun z hz => (h.envelopes z hz).trans hT, h.same, h.ready, h.closed, h.entries⟩
  have pos : ∀ {k}, k < r.2.events.length → 0 ≤ evtTime r k := fun hk => (cutTime_succ_mem hv hk).1
  induction i with
  | zero =>
    intro T hT _
    have hc : Closed (ep := ep) (hn := Nat.zero_lt_of_lt (r.2.ownKey y).isLt) (Reads.atCut r y 0).node ∧ ∀ E ∈ (Reads.atCut r y 0).node.fg.tree, E.parent = none := by
      have key : ∀ ρ D, (Reads.atCut r y 0).node.fg.blocks ρ = some D → D.root = ρ ∧ D.parent = none := by
        intro ρ D hD
        change (if ρ = ep.genesisRoot then some _ else none) = some D at hD
        split at hD
        · rename_i h; cases hD; exact ⟨h.symm, rfl⟩
        · cases hD
      exact ⟨⟨fun ρ D h => (key ρ D h).1, fun ρ D h => .inl (key ρ D h).2⟩, fun E hE => (key _ E hE).2⟩
    refine ⟨fun x hx => ?_, fun z hz => (List.not_mem_nil hz).elim, blockCorrespondence_atCut (r := r) y 0, run_fullParentsReady r.2 0 y, hc.1, fun C _ E hE st hs => ?_⟩
    · cases List.mem_singleton.1 (show x ∈ [_] from hx); exact hT
    · exact (Option.some_ne_none _ (hs.1.symm.trans (hc.2 E hE))).elim
  | succ i ih =>
    intro T hT hle
    by_cases hi : i < r.2.events.length
    · have h := ih (evtTime r i) (pos hi) fun _ hk _ => evtTime_mono hv hk.le hi
      exact mono (held_event hv h).1 (hle i (Nat.lt_succ_self i) hi)
    · have h := ih T hT fun k hk hk' => hle k (by omega) hk'
      have hn : r.2.events[i]? = none := List.getElem?_eq_none_iff.2 (by omega)
      exact next_cut_cases (r := r) (y := y) (k := i) (I := fun U _ => Held T U) h (fun t he => by rw [hn] at he; cases he) (fun o t he => by rw [hn] at he; cases he) fun t he => by rw [hn] at he; cases he

/-- **At every cut a node has each block no earlier than what it builds on.** -/
theorem grows_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : Grows (Reads.atCut r y i).node.fg.tree (Reads.atCut r y i).node.ac :=
  (held_atCut hv y i r.2.horizon (hv.horizon_nonneg) fun _ _ hk => (cutTime_succ_mem hv hk).2).grows
/-- **And so it is at every call.** -/
theorem grows_call (hv : (epbsSystem ep V).Valid r) (y : V) {k : Nat} (hk : k < r.2.events.length) : Calls (eventLog r y k) :=
  (held_event hv (held_atCut hv y k (evtTime r k) (cutTime_succ_mem hv hk).1 fun _ h _ => evtTime_mono hv h.le hk)).2
end Run
end Consensus.Layers.Slots.EpbsNode
end
