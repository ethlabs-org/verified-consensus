module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Cuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineSteps
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReleaseTick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSimulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReceiptTraversal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.KeptEntry
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Forwarding decoding and recursive receipt provenance -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node

variable {binding : VoteBinding}

variable {sp : AC.ACParams}

/-- Splitting recursive receipt processing preserves the actual intermediate cut,
rather than replacing a processing occurrence by an arbitrary historical call. -/
theorem deliverSeq_append_split {proposer : Nat → Fin sp.n} {tr : GoldilocksTrace sp}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {hs : List (Header Info × Nat)}
    {io : VoteAuth sp.n binding}
    {y : Fin sp.n} {t : Time} (xs ys : List (Wire sp.n binding)) {j j' : Nat}
    (h : DeliverSeq proposer tr dg io hs y t (xs ++ ys) j j') :
    ∃ m, DeliverSeq proposer tr dg io hs y t xs j m ∧
      DeliverSeq proposer tr dg io hs y t ys m j' := by
  induction xs generalizing j with
  | nil => exact ⟨j, .nil j, h⟩
  | cons x xs ih =>
    cases h with
    | event e he hg htail =>
      obtain ⟨m, hl, hr⟩ := ih htail
      exact ⟨m, .event e he hg hl, hr⟩
    | drop he htail =>
      obtain ⟨m, hl, hr⟩ := ih htail
      exact ⟨m, .drop he hl, hr⟩
    | noCut e he hz htail =>
      obtain ⟨m, hl, hr⟩ := ih htail
      exact ⟨m, .noCut e he hz hl, hr⟩

/-- A forwarding envelope itself has no node handler. -/
private theorem canonEvent_forward_none (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat))
    (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding))
    (B : Blk sp) :
    canonEvent sp io hs (witnessedForwardObj sp x t p ws B) = none := by
  cases hp : binding.participationKind <;>
    simp [canonEvent_eq, witnessedForwardObj, decodeBlock_eq, decodeVoteObj, decodeAttObj,
        presented]

/-- `visitList` of an appended list visits the first part, then the second from the state after
the first. -/
theorem visitList_append (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat)) :
    ∀ (σ : State sp binding) (l₁ l₂ : List (Wire sp.n binding)),
      (visitList io hs σ (l₁ ++ l₂)).1 =
        (visitList io hs σ l₁).1 ++ (visitList io hs (visitList io hs σ l₁).2 l₂).1
  | σ, [], l₂ => by simp [visitList_nil_eq]
  | σ, c :: l₁, l₂ => by
    rw [List.cons_append, visitList_cons, visitList_cons, visitList_append io hs _ l₁ l₂]
    simp only [List.append_assoc]

/-- A receipt sequence of a visited list contains, for each listed object, a receipt sequence of
its visit between the list's bounds. -/
theorem deliverSeq_visitList_mem {proposer : Nat → Fin sp.n} {tr : GoldilocksTrace sp}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {hs : List (Header Info × Nat)}
    {io : VoteAuth sp.n binding} {y : Fin sp.n} {u : Time} :
    ∀ (ws : List (Wire sp.n binding)) (σ : State sp binding) {j j' : Nat},
      DeliverSeq proposer tr dg io hs y u (visitList io hs σ ws).1 j j' →
      ∀ w ∈ ws, ∃ (σw : State sp binding) (a b : Nat), j ≤ a ∧ b ≤ j' ∧
        DeliverSeq proposer tr dg io hs y u (visit io hs σw w).1 a b
  | [], _, _, _, _, w, hw => absurd hw List.not_mem_nil
  | c :: ws, σ, j, j', h, w, hw => by
    rw [visitList_cons] at h
    obtain ⟨m, h1, h2⟩ := deliverSeq_append_split _ _ h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨σ, j, m, le_rfl, (deliverSeq_cover h2).1, h1⟩
    · obtain ⟨σw, a, b, ha, hb, hseq⟩ := deliverSeq_visitList_mem ws _ h2 w hw
      exact ⟨σw, a, b, (deliverSeq_cover h1).1.trans ha, hb, hseq⟩

/-- A forwarding envelope processes the parent's visit (when there is a parent wrapper), then
the visits of its witness wrappers, then the visit of the child's canonical block (with its
payload when it is accepted); the split retains the actual cut boundaries. -/
theorem deliverSeq_forward_split {proposer : Nat → Fin sp.n} {tr : GoldilocksTrace sp}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)} {hs : List (Header Info × Nat)}
    {io : VoteAuth sp.n binding}
    {y x : Fin sp.n} {u t : Time} {p : Option (Wire sp.n binding)}
    {ws : List (Wire sp.n binding)} {B : Blk sp} {j j' : Nat}
    {σ : State sp binding}
    (h : DeliverSeq proposer tr dg io hs y u
      (visit io hs σ (witnessedForwardObj sp x t p ws B)).1 j j') :
    ∃ (m₁ m₂ : Nat) (σ₁ σ₂ σ₃ : State sp binding),
      (p = none → m₁ = j) ∧
      (∀ q, p = some q → DeliverSeq proposer tr dg io hs y u (visit io hs σ₁ q).1 j m₁) ∧
      DeliverSeq proposer tr dg io hs y u (visitList io hs σ₂ ws).1 m₁ m₂ ∧
      DeliverSeq proposer tr dg io hs y u
        (visit io hs σ₃ (blockObj sp (binding := binding) B)).1 m₂ j' := by
  have hz := canonEvent_forward_none io hs x t p ws B
  rcases visit_cases io hs σ (witnessedForwardObj sp x t p ws B) with ⟨hr, -⟩ | ⟨-, hv⟩
  · exact absurd hr (not_refuses_of_data _ _ rfl)
  rw [hv] at h
  cases h with
  | event e he _ _ => rw [hz] at he; cases he
  | noCut e he _ _ => rw [hz] at he; cases he
  | drop _ htail =>
    simp only [witnessedForwardObj, Model.Obj.carried] at htail
    rw [visitList_append io hs _ (p.toList ++ ws) [blockObj sp B],
      visitList_append io hs _ p.toList ws] at htail
    obtain ⟨m₂, hpw, hb⟩ := deliverSeq_append_split _ _ htail
    obtain ⟨m₁, hp, hw⟩ := deliverSeq_append_split _ _ hpw
    rw [visitList_cons, visitList_nil_eq, List.append_nil] at hb
    cases p with
    | none =>
      simp only [Option.toList_none, visitList_nil_eq] at hp
      cases hp
      exact ⟨j, m₂, σ, _, _, fun _ => rfl, fun _ h => (by cases h), hw, hb⟩
    | some q =>
      simp only [Option.toList_some, visitList_cons, visitList_nil_eq, List.append_nil] at hp
      exact ⟨m₁, m₂, _, _, _, fun h => (by cases h), fun q' hq' => (by cases hq'; exact hp), hw, hb⟩

/-- Parsing a forwarding envelope authenticates its outer signer, independently of
whether its contained block was accepted by any receiver. -/
theorem decodeForward_signer {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : decodeForward sp hs o = some (x, t, p, B)) : o.signer? = some x := by
  rw [forwardObj_of_decodeForward hs o x t p B h]
  rfl

/-- Parsing a forwarding envelope authenticates its outer signer, independently of
whether its contained block was accepted by any receiver. -/
theorem witnessedDecodeForward_signer {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : witnessedDecodeForward sp hs o = some (x, t, p, B)) : o.signer? = some x := by
  obtain ⟨ws, rfl⟩ := witnessedForwardObj_of_witnessedDecodeForward hs o x t p B h
  rfl

/-- Decoding the same canonical block under two digest tables agrees when they agree
on that block's header; this is the root-sensitive replacement for wire injectivity. -/
theorem decodeBlock_transport {hs hs' : List (Header Info × Nat)} {o : Wire sp.n binding}
    {B : Blk sp} (hd : decodeBlock sp hs o = some B)
    (hr : rootOf hs' (headerOf sp B) = rootOf hs (headerOf sp B)) :
    decodeBlock sp hs' o = some B := by
  obtain rfl := eq_blockObj_of_decodeBlock hd
  rw [decodeBlock_eq] at hd ⊢
  simp only [blockObj_eq] at hd ⊢
  rw [hr]
  exact hd

/-- Forwarding decode is unchanged when both digest tables agree on every
canonical child carried by the envelope, including its recursive parent chain. -/
theorem decodeForward_transport {hs hs' : List (Header Info × Nat)} :
    ∀ (B : Blk sp) (o : Wire sp.n binding) (x : Fin sp.n) (t : Time) (p : Option
        (Wire sp.n binding)),
      decodeForward sp hs o = some (x, t, p, B) →
      (∀ C : Blk sp, Model.Obj.Contains o (blockObj sp C) →
        rootOf hs' (headerOf sp C) = rootOf hs (headerOf sp C)) →
      decodeForward sp hs' o = some (x, t, p, B) := by
  intro B
  induction hslot : B.slot using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro o x t p hd hr
    have ho := forwardObj_of_decodeForward hs o x t p B hd
    have hc : Model.Obj.Contains o (blockObj sp B) := by
      rw [ho]
      exact Model.Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
        (Model.Obj.Contains.refl _)
    have hb := decodeBlock_transport (decodeForward_child hd).1 (hr B hc)
    have ht := decodeForward_time_nonneg hd
    have htime := (decodeForward_child hd).2
    rcases decodeForward_parent_cases hd with ⟨hp, hg⟩ |
      ⟨parent, pt, pp, A, hp, hpa, hpar, hng, hlt, hpt⟩
    · subst p
      rw [ho]
      exact decodeForward_genesis hs' x t B hb hg ht htime
    · subst p
      have hcp : Model.Obj.Contains o parent := by
        rw [ho]
        exact Model.Obj.Contains.step (by simp [forwardObj, Model.Obj.carried])
          (Model.Obj.Contains.refl _)
      have hpa' := ih A.slot (by omega) A rfl parent x pt pp hpa
        (fun C hC => hr C (hcp.trans hC))
      rw [ho]
      exact decodeForward_parent hs' x t pt B A parent pp hb hpa' hpar hng hlt hpt ht htime

/-- Forwarding decode is unchanged when both digest tables agree on every
canonical child carried by the envelope, including its recursive parent chain. -/
theorem witnessedDecodeForward_transport {hs hs' : List (Header Info × Nat)} :
    ∀ (B : Blk sp) (o : Wire sp.n binding) (x : Fin sp.n) (t : Time) (p : Option
        (Wire sp.n binding)),
      witnessedDecodeForward sp hs o = some (x, t, p, B) →
      (∀ C : Blk sp, Model.Obj.Contains o (blockObj sp C) →
        rootOf hs' (headerOf sp C) = rootOf hs (headerOf sp C)) →
      witnessedDecodeForward sp hs' o = some (x, t, p, B) := by
  intro B
  induction hslot : B.slot using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro o x t p hd hr
    obtain ⟨ws, ho⟩ := witnessedForwardObj_of_witnessedDecodeForward hs o x t p B hd
    have hc : Model.Obj.Contains o (blockObj sp B) := by
      rw [ho]
      exact Model.Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
        (Model.Obj.Contains.refl _)
    have hb := decodeBlock_transport (witnessedDecodeForward_child hd).1 (hr B hc)
    have ht := witnessedDecodeForward_time_nonneg hd
    have htime := (witnessedDecodeForward_child hd).2
    rcases witnessedDecodeForward_parent_cases hd with ⟨hp, hg⟩ |
      ⟨parent, pt, pp, A, hp, hpa, hpar, hng, hlt, hpt⟩
    · subst p
      rw [ho]
      exact witnessedDecodeForward_genesis hs' x t ws B hb hg ht htime
    · subst p
      have hcp : Model.Obj.Contains o parent := by
        rw [ho]
        exact Model.Obj.Contains.step (by simp [witnessedForwardObj, Model.Obj.carried])
          (Model.Obj.Contains.refl _)
      have hpa' := ih A.slot (by omega) A rfl parent x pt pp hpa
        (fun C hC => hr C (hcp.trans hC))
      rw [ho]
      exact witnessedDecodeForward_parent hs' x t pt ws B A parent pp hb hpa' hpar hng hlt hpt ht
          htime

/-- A single delivered object can create a wrapper only through its actual canonical
handler. This keeps the handler state needed to locate the cut in recursive processing. -/
private theorem processOne_forward_origin (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) (st : State sp binding) (o : Wire sp.n binding)
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (processOne io hs st o).forwards) :
    q ∈ st.forwards ∨ ∃ e B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _),
      canonEvent sp io hs o = some e ∧
      .fg (.block B acc) ∈ (exec proposer dg st.self st.node st.now e).2 ∧
      (st.node.fg.kept B.root).isNone ∧
      ((exec proposer dg st.self st.node st.now e).1.fg.kept B.root).isSome ∧
      q = (st.now, p.toList ++ ws ++ [blockObj sp B]) := by
  have hrelay : ∀ (s : State sp binding) (c : Prop) [Decidable c],
      (relayIf s c o).forwards = s.forwards := by
    intro s c _
    unfold relayIf
    split <;> rfl
  rcases canonEvent_cases io hs o with he | ⟨B, he⟩ | ⟨v, he⟩ | ⟨a, he⟩
  · exact Or.inl (by simpa only [AsChainShape.processOne_eq, he] using hq)
  all_goals
    simp only [AsChainShape.processOne_eq, he, hrelay] at hq
    rcases witnessedApply_forward_origin _ _ _ q hq with h | ⟨C, acc, p, ws, hm, h0, h1, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, C, acc, p, ws, he, hm, h0, h1, hq⟩

/-- A successful canonical handler cut names the exact decoded input block. -/
private theorem accepted_canonEvent_block (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) (st : State sp binding) (o : Wire sp.n binding)
    {e : Event (goldilocksNode sp)} {B : Blk sp}
    (he : canonEvent sp io hs o = some e)
    {acc : Bool} (hb : .fg (.block B acc) ∈ (exec proposer dg st.self st.node st.now e).2) :
    decodeBlock sp hs o = some B := by
  rcases canonEvent_cases io hs o with h | ⟨C, h⟩ | ⟨v, h⟩ | ⟨a, h⟩
  · rw [h] at he
    cases he
  · have heq := Option.some.inj (he.symm.trans h)
    subst e
    have hBC := Node.mem_onBlock_block st.self st.node st.now C hb
    subst B
    exact decodeBlock_of_canonEvent h
  · have heq := Option.some.inj (he.symm.trans h)
    subst e
    have hh := Compose.event_of_mem_exec (A := goldilocksNode sp) proposer dg
      st.self st.node st.now (.message v) hb
    rcases hh with hh | ⟨_, _, hh⟩ <;> cases hh
  · have heq := Option.some.inj (he.symm.trans h)
    subst e
    simp [exec, onAttestation] at hb

/-- Processing one object only grows the node's `K`. -/
theorem processOne_kept_mono (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (st : State sp binding) (o : Wire sp.n binding) {r : Nat} {X : Blk sp}
    (h : st.node.fg.kept r = some X) : (processOne io hs st o).node.fg.kept r = some X := by
  rw [processOne_node (fun _ => st.self) (fun _ _ _ _ _ => 0)]
  split
  · rw [← foldl_cutPost_exec]
    exact kept_foldl_mono st.self st.now _ _ h
  · exact h

/-- A fresh queue entry from recursive receipt has a record in that exact delivery traversal
that writes its block into `K`, including its node and clock; the block's root is absent from
the starting node's `K`. -/
theorem foldl_processOne_forward_origin (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) (i : Nat) (q : Time × List (Wire sp.n binding)) :
    ∀ (os : List (Wire sp.n binding)) (st : State sp binding) (sub : Nat),
    q ∈ (os.foldl (processOne io hs) st).forwards →
    q ∈ st.forwards ∨ ∃ B acc, ∃ (p : Option (Wire sp.n binding)) (ws : List _), ∃ r,
      r ∈ deliverRecs io proposer dg hs st.self st.now i os st.node sub ∧
      r.label = .fg (.block B acc) ∧ r.post.fg.kept B.root = some B ∧
      st.node.fg.kept B.root = none ∧ r.node = st.self ∧ r.time = st.now ∧
      q = (st.now, p.toList ++ ws ++ [blockObj sp B]) ∧
      decodeBlock sp (binding := binding) hs (blockObj sp B) = some B ∧ blockObj sp B ∈ os := by
  intro os
  induction os with
  | nil => intro st sub h; exact Or.inl h
  | cons o os ih =>
    intro st sub h
    rcases ih (processOne io hs st o) (sub + 1) h with
      h | ⟨B, acc, p, ws, r, hm, hl, hk, hk0, hn, ht, hq, hd, ho⟩
    · rcases processOne_forward_origin proposer dg io hs st o q h with
        h | ⟨e, B, acc, p, ws, he, hm, h0, h1, hq⟩
      · exact Or.inl h
      · obtain ⟨r, hr, acc', hl, hk, hn, ht⟩ := groupRecs_kept_entry proposer dg st.self
          st.node st.now (Nat.pair i sub) e hm (Option.isNone_iff_eq_none.mp h0) h1
        have hd := accepted_canonEvent_block proposer dg io hs st o he hm
        have hd' : decodeBlock sp (binding := binding) hs (blockObj sp B) = some B := by
          rwa [eq_blockObj_of_decodeBlock hd] at hd
        refine Or.inr ⟨B, acc', p, ws, r, ?_, hl, hk, Option.isNone_iff_eq_none.mp h0, hn, ht, hq,
          hd', ?_⟩
        · rw [deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ _ _ he]
          exact List.mem_append_left _ hr
        · rw [eq_blockObj_of_decodeBlock hd]
          exact List.mem_cons_self
    · simp only [processOne_self, processOne_now] at hm hn ht hq
      rw [processOne_node proposer dg] at hm
      have hk0' : st.node.fg.kept B.root = none := by
        cases hX : st.node.fg.kept B.root with
        | none => rfl
        | some X =>
          rw [processOne_kept_mono io hs st o hX] at hk0; cases hk0
      refine Or.inr ⟨B, acc, p, ws, r, ?_, hl, hk, hk0', hn, ht, hq, hd, List.mem_cons_of_mem _ ho⟩
      cases he : canonEvent sp io hs o with
      | none =>
        rw [deliverRecs_cons_none _ _ _ _ _ _ _ _ _ _ _ he]
        simpa only [he] using hm
      | some e =>
        rw [deliverRecs_cons_some _ _ _ _ _ _ _ _ _ _ _ _ he]
        exact List.mem_append_right _ (by simpa only [he] using hm)

end Consensus.Goldilocks.Simulation
