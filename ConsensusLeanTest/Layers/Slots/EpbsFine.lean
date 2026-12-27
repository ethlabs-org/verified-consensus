module
public import ConsensusLeanTest.Layers.Slots.EpbsStep
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The state of today's ePBS node is in order

`Fine` says how the chain part and the finality part of a node fit together, and what the times in
its state mean. It holds at every cut of a run and at every moment inside an event. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

/-- The genesis block. -/
noncomputable abbrev origin (sp : Goldilocks.AC.ACParams) : Beacon sp.n := sp.toParams.genesisBlock (epbsAC sp).genesisPayload

/-- **The state of a node at time `T` is in order.** -/
structure Fine {sp : Goldilocks.AC.ACParams} (T : Time) (A : State sp.n) (st : Goldilocks.Store sp.toParams (Header sp.n)) : Prop where
  reach : st.Reachable (epbsAC sp).genesisPayload
  plain : ∀ B ∈ st.tree, eraseBlock B = B
  closed : ∀ C ∈ st.tree, ∀ ρ, C.parent = some ρ → ∃ Q ∈ st.tree, Q.root = ρ
  /-- The chain part has the same blocks, each with the time when it came. -/
  noted : ∀ B ∈ st.tree, ∃ t, (B, t) ∈ A.blocks
  blocks : ∀ x ∈ A.blocks, x.1 ∈ st.tree ∧ 0 ≤ x.2 ∧ x.2 ≤ T ∧ x.1.slot ≤ sp.slot x.2
  once : ∀ B t t', (B, t) ∈ A.blocks → (B, t') ∈ A.blocks → t = t'
  observations : ∀ x ∈ A.observations, x.2 ≤ T
  envelopes : ∀ x ∈ A.envelopes, x.2 ≤ T ∧ x.1.root ≠ sp.genesisRoot ∧ ∃ u ≤ x.2, ((⟨x.1.slot, x.1.root, x.1.payload⟩ : SampleObs), u) ∈ A.observations
  /-- A block on a payload comes after this payload. -/
  ready : ∀ B ∈ st.tree, ∀ C ∈ st.tree, ChildBinds B C .full → ReadyPayload B A.holds A.sampled id
  /-- A block says if it is on the payload of its parent. -/
  pays : ∀ B ∈ st.tree, ∀ C ∈ st.tree, C.parent = some B.root → C.acPayload.parentPayload = none ∨ C.acPayload.parentPayload = some B.acPayload.bid.digest
  /-- The node has noted each block. -/
  receipt : ∀ B ∈ st.tree, B.root ≠ sp.genesisRoot → (B.slot, B.root) ∈ A.proposalReceipts
  listed : ∀ B ∈ st.tree, B.root ≠ sp.genesisRoot → A.declarations B.root = declOf B
  heads : ∀ x ∈ A.heads, x.2 ≤ T ∧ x.1.slot ≤ sp.slot x.2
  ptc : ∀ x ∈ A.ptc, x.2 ≤ T ∧ x.1.slot ≤ sp.slot x.2

namespace Fine

variable {sp : Goldilocks.AC.ACParams} {T t : Time} {A A' : State sp.n} {st st' : Goldilocks.Store sp.toParams (Header sp.n)}

theorem plainState (h : Fine T A st) : Plain A := fun x hx => h.plain _ (h.blocks x hx).1

theorem keyed (h : Fine T A st) {ρ B} (hB : st.blocks ρ = some B) : B.root = ρ := Goldilocks.Store.Reachable.blocks_root h.reach hB

theorem one (_h : Fine T A st) {B C : Beacon sp.n} (hB : B ∈ st.tree) (hC : C ∈ st.tree) (e : B.root = C.root) : B = C :=
  Option.some.inj ((show st.blocks B.root = some B from hB).symm.trans (e ▸ (show st.blocks C.root = some C from hC)))

theorem erased (h : Fine T A st) : eraseState A = A := eraseState_eq h.plainState

theorem later (h : Fine T A st) (hT : T ≤ t) : Fine t A st :=
  { h with
    blocks := fun x hx => have ⟨a, b, c, d⟩ := h.blocks x hx; ⟨a, b, c.trans hT, d⟩
    observations := fun x hx => (h.observations x hx).trans hT
    envelopes := fun x hx => have ⟨a, b⟩ := h.envelopes x hx; ⟨a.trans hT, b⟩
    heads := fun x hx => have ⟨a, b⟩ := h.heads x hx; ⟨a.trans hT, b⟩
    ptc := fun x hx => have ⟨a, b⟩ := h.ptc x hx; ⟨a.trans hT, b⟩ }

/-- Own votes keep it. -/
theorem votes {k : Fin sp.n} (h : Fine t A st) (hv : OwnVotes sp k t A A') : Fine t A' st where
  reach := h.reach
  plain := h.plain
  closed := h.closed
  noted := by rw [hv.blocks]; exact h.noted
  blocks := by rw [hv.blocks]; exact h.blocks
  once := by rw [hv.blocks]; exact h.once
  observations := by rw [hv.observations]; exact h.observations
  envelopes := by rw [hv.envelopes, hv.observations]; exact h.envelopes
  ready := by unfold State.holds State.sampled; rw [hv.envelopes, hv.observations]; exact h.ready
  pays := h.pays
  receipt := by rw [hv.receipts]; exact h.receipt
  listed := by rw [hv.declarations]; exact h.listed
  heads x hx := (hv.heads.2 x hx).elim (h.heads x) fun ⟨a, _, b⟩ => ⟨a.le, by rw [a, b]⟩
  ptc x hx := (hv.ptc.2 x hx).elim (h.ptc x) fun ⟨a, _, b⟩ => ⟨a.le, by rw [a, b]⟩

/-- A message keeps it. -/
theorem message (h : Fine t A st) (m : Message sp.n) : Fine t (AC.receive sp A t m) st := by
  obtain ⟨hs, ps, os, es, pl, e, h1, h2, -, h4, h5⟩ := AC.receive_eq sp A t m
  rw [e]
  refine { h with observations := fun x hx => (List.mem_append.1 hx).elim (fun hx => (h5 x hx).1.le) (h.observations x), envelopes := fun x hx => ?_, ready := fun B hB C hC hbc => ?_, heads := fun x hx => ?_, ptc := fun x hx => ?_ }
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨-, a, b, u, hu⟩ := h4 x hx
      refine ⟨a.le, b, u, ?_, hu⟩
      rw [a]
      exact (List.mem_append.1 hu).elim (fun hu => (h5 _ hu).1.le) (h.observations _)
    · obtain ⟨a, b, u, c, d⟩ := h.envelopes x hx
      exact ⟨a, b, u, c, List.mem_append_right _ d⟩
  · exact readyPayload_mono (h.ready B hB C hC hbc) (fun _ => List.mem_append_right _) fun _ => List.mem_append_right _
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨-, a, b⟩ := h1 x hx; exact ⟨a.le, a ▸ b⟩
    · exact h.heads x hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨-, a, b⟩ := h2 x hx; exact ⟨a.le, a ▸ b⟩
    · exact h.ptc x hx

/-- The finality part takes attestations. -/
theorem attestation (h : Fine t A st) (a : Goldilocks.FG.Att sp.n) : Fine t A (st.onAttestation a) := by
  have hb : (st.onAttestation a).blocks = st.blocks := (Goldilocks.Store.onAttestation_fields st a).1
  have ht : (st.onAttestation a).tree = st.tree := by unfold Goldilocks.Store.tree; rw [hb]
  exact { h with
    reach := h.reach.tail (.inr ⟨a, rfl⟩)
    plain := by rw [ht]; exact h.plain
    closed := by rw [ht]; exact h.closed
    noted := by rw [ht]; exact h.noted
    blocks := by rw [ht]; exact h.blocks
    ready := by rw [ht]; exact h.ready
    pays := by rw [ht]; exact h.pays
    receipt := by rw [ht]; exact h.receipt
    listed := by rw [ht]; exact h.listed }

/-- **A new block keeps it.** -/
theorem block (h : Fine t A st) (h0 : 0 ≤ t) {B : Beacon sp.n} (hf : st.onBlock B = some st') (hs : B.slot ≤ sp.slot t) (he : eraseBlock B = B)
    (hp : ∃ ρ P, B.parent = some ρ ∧ st.blocks ρ = some P ∧ (B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest) ∧
      (B.acPayload.parentPayload = some P.acPayload.bid.digest → ReadyPayload P A.holds A.sampled id)) (hnote : (B.slot, B.root) ∈ A.proposalReceipts) :
    Fine t { A with declarations := Function.update A.declarations B.root (declOf B), blocks := (B, t) :: A.blocks } st' := by
  obtain ⟨hn, hb⟩ := store_onBlock_blocks hf
  have mem : ∀ C, C ∈ st'.tree ↔ C = B ∨ C ∈ st.tree := by
    intro C
    change st'.blocks C.root = some C ↔ C = B ∨ st.blocks C.root = some C
    rw [hb]
    by_cases e : C.root = B.root
    · rw [e, Function.update_self, hn]
      exact ⟨fun h => .inl (Option.some.inj h).symm, fun h => h.elim (fun h => h ▸ rfl) nofun⟩
    · rw [Function.update_of_ne e]
      exact ⟨.inr, fun h => h.elim (fun h => absurd (congrArg _ h) e) id⟩
  have new : ∀ C ∈ st.tree, C.root ≠ B.root := fun C hC e => by
    have : st.blocks C.root = some C := hC
    rw [e, hn] at this
    cases this
  obtain ⟨ρ, P, hρ, hP, hq, hr⟩ := hp
  have hPt : P ∈ st.tree := by
    change st.blocks P.root = some P
    rw [h.keyed hP]; exact hP
  exact {
    reach := h.reach.tail (.inl ⟨B, hf⟩)
    plain := fun C hC => ((mem C).1 hC).elim (fun e => e ▸ he) (h.plain C)
    closed := fun C hC σ hσ => ((mem C).1 hC).elim (fun e => ⟨P, (mem P).2 (.inr hPt), by rw [h.keyed hP]; exact Option.some.inj (hρ.symm.trans (e ▸ hσ))⟩)
      fun hC => have ⟨Q, hQ, e⟩ := h.closed C hC σ hσ; ⟨Q, (mem Q).2 (.inr hQ), e⟩
    noted := fun C hC => ((mem C).1 hC).elim (fun e => ⟨t, e ▸ List.mem_cons_self⟩) fun hC => have ⟨u, hu⟩ := h.noted C hC; ⟨u, List.mem_cons_of_mem _ hu⟩
    blocks := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨(mem B).2 (.inl rfl), h0, le_rfl, hs⟩) fun hx => have ⟨a, b⟩ := h.blocks x hx; ⟨(mem _).2 (.inr a), b⟩
    once := fun C u u' hu hu' => by
      rcases List.mem_cons.1 hu with e | hu <;> rcases List.mem_cons.1 hu' with e' | hu'
      · cases e; cases e'; rfl
      · cases e; exact absurd rfl (new _ (h.blocks _ hu').1)
      · cases e'; exact absurd rfl (new _ (h.blocks _ hu).1)
      · exact h.once C u u' hu hu'
    observations := h.observations
    envelopes := h.envelopes
    ready := fun C hC D hD hcd => by
      rcases (mem D).1 hD with rfl | hD
      · -- the parent of the new block
        have hC' : C ∈ st.tree := ((mem C).1 hC).resolve_left fun e => by subst e; exact absurd hcd.2.1 (lt_irrefl _)
        have e : C = P := h.one hC' hPt (by rw [h.keyed hP]; exact Option.some.inj (hcd.1.symm.trans hρ))
        subst e
        exact hr hcd.2.2
      · obtain ⟨Q, hQ, e⟩ := h.closed D hD _ hcd.1
        have : C ∈ st.tree := ((mem C).1 hC).resolve_left fun e' => new Q hQ (e' ▸ e)
        exact h.ready C this D hD hcd
    pays := fun C hC D hD hcd => by
      rcases (mem D).1 hD with rfl | hD
      · have hC' : C ∈ st.tree := ((mem C).1 hC).resolve_left fun e => by
          subst e
          exact new P hPt (by rw [h.keyed hP]; exact Option.some.inj (hρ.symm.trans hcd))
        have e : C = P := h.one hC' hPt (by rw [h.keyed hP]; exact Option.some.inj (hcd.symm.trans hρ))
        subst e
        exact hq
      · obtain ⟨Q, hQ, e⟩ := h.closed D hD _ hcd
        have : C ∈ st.tree := ((mem C).1 hC).resolve_left fun e' => new Q hQ (e' ▸ e)
        exact h.pays C this D hD hcd
    receipt := fun C hC hg => ((mem C).1 hC).elim (fun e => e ▸ hnote) fun hC => h.receipt C hC hg
    listed := fun C hC hg => by
      rcases (mem C).1 hC with rfl | hC
      · exact Function.update_self ..
      · exact (Function.update_of_ne (new C hC) ..).trans (h.listed C hC hg)
    heads := h.heads
    ptc := h.ptc }

/-- A refused block leaves its votes. No rule reads them. -/
theorem refused (h : Fine t A st) {B : Beacon sp.n} (hf : st.blocks B.root = none) : Fine t (EpbsRun.listed A B) st :=
  have key : ∀ C ∈ st.tree, C.root ≠ sp.genesisRoot → (EpbsRun.listed A B).declarations C.root = declOf C := fun C hC hg => by
    refine (Function.update_of_ne (fun e => ?_) ..).trans (h.listed C hC hg)
    have : st.blocks C.root = some C := hC
    rw [e, hf] at this
    cases this
  { h with listed := key }

/-- The start of a node. -/
theorem start : Fine (sp := sp) 0 (epbsAC sp).initial (Goldilocks.Store.init (epbsAC sp).genesisPayload) := by
  have mem : ∀ C, C ∈ (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).tree ↔ C = origin sp := by
    intro C
    change (if C.root = sp.genesisRoot then some (origin sp) else none) = some C ↔ _
    split
    · exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
    · rename_i hn; exact ⟨nofun, fun h => absurd (h ▸ rfl) hn⟩
  exact {
    reach := .refl
    plain := fun B hB => by rw [(mem B).1 hB]; rfl
    closed := fun C hC ρ h => by rw [(mem C).1 hC] at h; cases h
    noted := fun B hB => ⟨0, by rw [(mem B).1 hB]; exact List.mem_singleton.2 rfl⟩
    blocks := fun x hx => by
      obtain rfl : x = (origin sp, 0) := List.mem_singleton.1 hx
      exact ⟨(mem _).2 rfl, le_rfl, le_rfl, Nat.zero_le _⟩
    once := fun B u u' h h' => by cases List.mem_singleton.1 h; cases List.mem_singleton.1 h'; rfl
    observations := nofun
    envelopes := nofun
    ready := fun B hB C hC h => by rw [(mem B).1 hB, (mem C).1 hC] at h; exact absurd h.2.1 (lt_irrefl _)
    pays := fun B hB C hC h => by rw [(mem C).1 hC] at h; cases h
    receipt := fun B hB h => absurd (by rw [(mem B).1 hB]; rfl) h
    listed := fun B hB h => absurd (by rw [(mem B).1 hB]; rfl) h
    heads := nofun
    ptc := nofun }

/-- A restart keeps it. -/
theorem restart (h : Fine t A st) : Fine t { A with heads := [], ptc := [], restartTime := t } st := { h with heads := nofun, ptc := nofun }

/-- What the chain part takes with a call keeps it. The finality part has taken the block of the call before. -/
theorem quiet (h : Fine t A st) (hA : Quiet A A') (hr : A.proposalReceipts ⊆ A'.proposalReceipts) : Fine t A' st := by
  obtain ⟨i, x, rfl⟩ := hA
  exact { h with receipt := fun B hB hg => hr (h.receipt B hB hg) }

end Fine

section Calls
variable {sp : Goldilocks.AC.ACParams} {t : Time} {A : State sp.n} {st st' : Goldilocks.Store sp.toParams (Header sp.n)}

theorem taking_block (h : Fine t A st) {B : Beacon sp.n} (hf : st.blocks B.root = none) (he : eraseBlock B = B) (d) :
    taking (sp := sp) { A with declarations := d } t (.block B) = { A with declarations := d, blocks := (B, t) :: A.blocks } := by
  classical
  have e : eraseState { A with declarations := d } = { A with declarations := d } := eraseState_eq (A := { A with declarations := d }) h.plainState
  unfold taking
  dsimp only
  rw [e, ite_eq_right, he]
  rintro ⟨C, u, hC, hr⟩
  have := (h.blocks _ hC).1
  change st.blocks C.root = some C at this
  rw [hr, hf] at this
  cases this

/-- What a call takes, if this is no block. -/
theorem Fine.takes (h : Fine t A st) (c : (epbsAC sp).Call) (hb : ∀ B, c ≠ .block B) : Fine t (taking A t c) st := by
  cases c with
  | block B => exact absurd rfl (hb B)
  | message m =>
    change Fine t (AC.receive sp (eraseState A) t m) st
    rw [h.erased]; exact h.message m
  | tick | proposal | toFG | restart =>
    change Fine t (eraseState A) st
    rw [h.erased]; exact h

/-- After a call that brings no block. -/
theorem Fine.after (h : Fine t A st) (k : Fin sp.n) (Φ) (c : (epbsAC sp).Call) (hb : ∀ B, c ≠ .block B) : Fine t ((epbsAC sp).step k A Φ t c).1 st := by
  by_cases hr : c = .restart
  · subst hr
    change Fine t { eraseState A with heads := [], ptc := [], restartTime := t } st
    rw [h.erased]; exact h.restart
  · exact (h.takes c hb).votes (step_votes k Φ t c hr)

/-- With a block. -/
theorem Fine.takes_block (h : Fine t A st) (h0 : 0 ≤ t) {B : Beacon sp.n} (hf : st.onBlock B = some st') (hs : B.slot ≤ sp.slot t) (he : eraseBlock B = B)
    (hp : ∃ ρ P, B.parent = some ρ ∧ st.blocks ρ = some P ∧ (B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest) ∧
      (B.acPayload.parentPayload = some P.acPayload.bid.digest → ReadyPayload P A.holds A.sampled id)) (hnote : (B.slot, B.root) ∈ A.proposalReceipts) :
    Fine t (taking (sp := sp) (EpbsRun.listed A B) t (.block B)) st' := by
  unfold EpbsRun.listed
  rw [taking_block h (store_onBlock_blocks hf).1 he]
  exact h.block h0 hf hs he hp hnote

theorem Fine.after_block (h : Fine t A st) (h0 : 0 ≤ t) {B : Beacon sp.n} (hf : st.onBlock B = some st') (hs : B.slot ≤ sp.slot t) (he : eraseBlock B = B)
    (hp : ∃ ρ P, B.parent = some ρ ∧ st.blocks ρ = some P ∧ (B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some P.acPayload.bid.digest) ∧
      (B.acPayload.parentPayload = some P.acPayload.bid.digest → ReadyPayload P A.holds A.sampled id)) (hnote : (B.slot, B.root) ∈ A.proposalReceipts) (k : Fin sp.n) (Φ) :
    Fine t ((epbsAC sp).step k (EpbsRun.listed A B) Φ t (.block B)).1 st' :=
  (h.takes_block h0 hf hs he hp hnote).votes (step_votes k Φ t _ nofun)
end Calls

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))} {may : (epbsAC (clock ep p hn)).Call → Prop}

private theorem mem_one {α : Type} {x e : α} {i : Nat} (h : [x][i]? = some e) : e = x := List.mem_singleton.1 (List.mem_of_getElem? h)
private theorem mem_two {α : Type} {x y e : α} {i : Nat} (h : [x, y][i]? = some e) : e = x ∨ e = y := by simpa using List.mem_of_getElem? h

/-- **What each move leaves is in order**, and so is what the call of the move takes. -/
theorem Move.fine {m : List (LogEntry (clock ep p hn))} (h0 : 0 ≤ t) (s : Move may k t N m N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) : Fine (sp := clock ep p hn) t N'.ac N'.fg ∧
    ∀ (i : Nat) (e : LogEntry (clock ep p hn)) a, m[i]? = some e → e.cut = .ac a → ∃ g M, e = acEntry g k M t a.call ∧ M.fg = N'.fg ∧ N' = (Goldilocks.Node.acCall k M t a.call).1 ∧
      (a.call ≠ .restart → Fine (sp := clock ep p hn) t (taking M.ac t a.call) M.fg) := by
  cases s with
  | quiet A hA hr => exact ⟨h.quiet hA hr, fun i e a hi => by cases i <;> cases hi⟩
  | record g B a Λ => exact ⟨h, fun i e a hi hc => by rw [mem_one hi] at hc; cases hc⟩
  | attestation g a hw => exact ⟨h.attestation a, fun i e a hi hc => by rw [mem_one hi] at hc; cases hc⟩
  | refused g B hB hf => exact ⟨h.refused hB.fresh, fun i e a hi hc => by rw [mem_one hi] at hc; cases hc⟩
  | block g B fg hB hs hf hr =>
    obtain ⟨ρ, P, h1, h2, h3, h4⟩ := hB.parent
    refine ⟨Fine.after_block (sp := clock ep p hn) h h0 hf hs hB.erased ⟨ρ, P, h1, h2, h3, h4⟩ hr k _, fun i e a hi hc => ?_⟩
    rcases mem_two hi with rfl | rfl
    · cases hc
    · cases hc
      exact ⟨g, _, rfl, rfl, rfl, fun _ => Fine.takes_block (sp := clock ep p hn) h h0 hf hs hB.erased ⟨ρ, P, h1, h2, h3, h4⟩ hr⟩
  | call g c hb hc =>
    refine ⟨Fine.after (sp := clock ep p hn) h k _ c hb, fun i e a hi hc => ?_⟩
    obtain rfl := mem_one hi
    cases hc
    exact ⟨g, N, rfl, rfl, rfl, fun _ => Fine.takes (sp := clock ep p hn) h c hb⟩

/-- So is what each path leaves. -/
theorem Path.fine (h0 : 0 ≤ t) (s : Path may k t N ℓ N') (h : Fine (sp := clock ep p hn) t N.ac N.fg) : Fine (sp := clock ep p hn) t N'.ac N'.fg := by
  induction s with
  | refl => exact h
  | tail _ s ih => exact (s.fine h0 ih).1
end

end Consensus.Layers.Slots.EpbsRun
end
