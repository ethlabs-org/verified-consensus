module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Interface
public import ConsensusLean.Lemmas.Model.Objects
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.HeldQueue

public section

/-! # Goldilocks Simulation: the shape's pure steps

The obligations on the Goldilocks shape (`AsChainShape`) that involve no run: the canonical
objects decode back to what they encode, so a delivered canonical object is the node's event
(`canonEvent`); the slashing rule is E1/E2 (`ConflictsIff`); slashing protection `protects`
passes every block and vote (only two attestation objects ever `conflict`).

Each theorem is a named step. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape
open AC (ACParams Vote Payload)

variable {binding : VoteBinding}

/-! ## Encoding round-trips -/

/-- An encoded attestation decodes to itself. -/
theorem decodeAtt_encodeAtt {n : Nat} (a : FG.Att n) : decodeAtt n (encodeAtt a) = some a := by
  simp [decodeAtt, encodeAtt, a.val.isLt]

/-- A non-vote data body names no signing-role override, at every vote binding. -/
theorem candidateRole_of_not_vote (B : VoteBinding) (n : Nat) (d : ShapeDuty B.Kind) (b : Body)
    (h : ∀ w z, b ≠ .vote w z) : B.candidateRole n d (.data b) = none := by
  cases b with
  | vote w z => exact absurd rfl (h w z)
  | _ => cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]

/-- An item names no signing-role override, at every vote binding. -/
theorem candidateRole_item (B : VoteBinding) (n : Nat) (d : ShapeDuty B.Kind) (h : Header Info) :
    B.candidateRole n d (.item h) = none := by
  cases hp : B.participationKind <;> simp [VoteBinding.candidateRole, hp]

/-- The role in which a poll duty signs the body `b`: its effective candidate role (the
binding's override, else the poll role). -/
def pollRole (B : VoteBinding) (n : Nat) (b : Body) : ShapeRole B.Kind :=
  (B.candidateRole n (.poll 0) (.data b)).getD .poll

/-- The poll role is the effective candidate role of a poll duty: the binding's override, else
the poll role. -/
theorem pollRole_eq (B : VoteBinding) (n : Nat) (b : Body) :
    pollRole B n b = (B.candidateRole n (.poll 0) (.data b)).getD .poll := by
  rfl

/-- A poll signs a canonical vote body in the vote's role. -/
theorem pollRole_vote (B : VoteBinding) {n : Nat} (m : Vote n) (z : Nat) :
    pollRole B n (.vote (encodeVote m) z) = B.voteRole m.slot :=
  B.candidateRole_poll_vote 0 m z

/-- A poll signs every non-vote body in the poll role. -/
theorem pollRole_of_not_vote (B : VoteBinding) (n : Nat) {b : Body} (hb : ∀ w z, b ≠ .vote w z) :
    pollRole B n b = .poll :=
  B.candidateRole_poll_nonvote n 0 b hb

/-- An encoded vote decodes to itself. -/
theorem decodeVote_encodeVote {n : Nat} (v : Vote n) : decodeVote n (encodeVote v) = some v := by
  simp [decodeVote, encodeVote, v.val.isLt]

/-- Encoded block info (attestations and AC payload) decodes to itself. -/
theorem decodeInfo_encodeInfo {n : Nat} (atts : List (FG.Att n)) (p : Payload n) :
    decodeInfo n (encodeInfo atts p) = some (atts, p) := by
  have h1 : ∀ l : List (FG.Att n), l.mapM (decodeAtt n ∘ encodeAtt) = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, ih, decodeAtt_encodeAtt]
  have h2 : ∀ l : List (Vote n), l.mapM (decodeVote n ∘ encodeVote) = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, ih, decodeVote_encodeVote]
  simp [decodeInfo, encodeInfo, List.mapM_map, h1, h2]

/-- A decoded attestation was its own encoding. -/
theorem decodeAtt_eq_some {n : Nat} {w : WireAtt} {a : FG.Att n} (h : decodeAtt n w = some a) :
    encodeAtt a = w := by
  unfold decodeAtt at h
  split at h
  · cases h; rfl
  · exact absurd h (by simp)

theorem taggedRoot_ne (g h : Nat) : taggedRoot g h ≠ g := by
  simp only [taggedRoot_eq]; split <;> omega

theorem rawRoot_taggedRoot (g h : Nat) : rawRoot g (taggedRoot g h) = h := by
  simp only [rawRoot_eq, taggedRoot_eq]; split <;> (try split) <;> omega

private theorem taggedRoot_rawRoot (g r : Nat) (h : r ≠ g) : taggedRoot g (rawRoot g r) = r := by
  simp only [rawRoot_eq, taggedRoot_eq]; split <;> (try split) <;> omega

/-- The parent root of the parent reference of a named root is that root. -/
theorem parentRoot_parentRef (g : Nat) (r : Nat) :
    parentRoot g (parentRef g (some r)) = some r := by
  by_cases h : r = g
  · subst h; simp [parentRef_eq, parentRoot_eq]
  · simp [parentRef_eq, parentRoot_eq, h, taggedRoot_rawRoot g r h]

variable {sp : ACParams}

/-! ## Decoding the canonical objects -/

/-- **`decodeBlock` round-trip.** The canonical object of a non-genesis block whose header the
engine's digests map to its root, with well-formed attestations and a valid AC payload, decodes
to the block. -/
theorem decodeBlock_blockObj (hs : List (Header Info × Nat)) (B : Blk sp)
    (hpar : B.parent ≠ none) (hne : B.root ≠ sp.genesisRoot)
    (hroot : rootOf hs (headerOf sp B) = some (rawRoot sp.genesisRoot B.root))
    (hwf : ∀ a ∈ B.fgPayload, a.WellFormed) (hval : AC.validPayload B) :
    decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hpar
  have hB : blockOf sp (rawRoot sp.genesisRoot B.root) (headerOf sp B)
      B.proposer B.fgPayload B.acPayload = B := by
    simp only [blockOf_eq, headerOf_eq, hr, parentRoot_parentRef, taggedRoot_rawRoot _ _ hne]
    cases B; simp_all only [ne_eq]
  have hinfo : decodeInfo sp.n (headerOf sp B).info = some (B.fgPayload, B.acPayload) := by
    simp [headerOf_eq, decodeInfo_encodeInfo]
  classical
  simp only [decodeBlock_eq, blockObj_eq, hinfo, hroot]
  rw [hB]
  rw [ite_eq_left ⟨by trivial, by trivial, hwf, hval⟩]

/-- A canonical vote object decodes exactly when its presented evidence passes the check. -/
theorem decodeVoteObj_voteObj (io : VoteAuth sp.n binding) (v : Vote sp.n) (z : Nat) :
    decodeVoteObj sp io (voteObj (binding := binding) v z) =
      if io.check v.val (binding.voteRole v.slot) (encodeVote v) z then some v else none := by
  simp [decodeVoteObj, presented, voteObj, decodeVote_encodeVote]

/-- A decoded vote has the signer and slot role checked by the receiver. -/
theorem decodeVoteObj_verified (io : VoteAuth sp.n binding) {o : Wire sp.n binding}
    {v : Vote sp.n} (h : decodeVoteObj sp io o = some v) :
    ∃ w z, decodeVote sp.n w = some v ∧
      io.check v.val (binding.voteRole v.slot) w z = true := by
  unfold decodeVoteObj at h
  split at h
  next k r w z hp =>
    split at h
    next hc =>
      have he : k = v.val ∧ r = binding.voteRole v.slot := by
        cases o with
        | mk a m cs =>
          unfold presented at hp
          split at hp
          · split at hp <;> try contradiction
            split at hp <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hp
            grind
          · contradiction
      exact ⟨w, z, h, by simpa only [he.1, he.2] using hc⟩
    next => contradiction
  next => contradiction

/-- The canonical object of a well-formed attestation decodes to the attestation. -/
theorem decodeAttObj_attObj (a : FG.Att sp.n) (hwf : a.WellFormed) :
    decodeAttObj sp (binding := binding) (attObj (binding := binding) a) = some a := by
  simp [decodeAttObj, attObj, decodeAtt_encodeAtt, hwf]

/-- A canonical vote object calls the message handler exactly when its evidence passes. -/
theorem canonEvent_voteObj (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (v : Vote sp.n) (z : Nat) :
    canonEvent sp io hs (voteObj (binding := binding) v z) =
      if io.check v.val (binding.voteRole v.slot) (encodeVote v) z then some (.message v)
      else none := by
  have h1 : decodeBlock sp (binding := binding) hs (voteObj v z) = none := by
    simp [decodeBlock_eq, voteObj]
  have h2 : decodeAttObj sp (binding := binding) (voteObj v z) = none := by
    simp [decodeAttObj, voteObj]
  by_cases h : io.check v.val (binding.voteRole v.slot) (encodeVote v) z = true <;>
    simp [canonEvent_eq, h1, decodeVoteObj_voteObj, h, h2]

/-- The canonical object of a well-formed attestation stands for the node's `attestation`
event. -/
theorem canonEvent_attObj (io : VoteAuth sp.n binding) (hs : List (Header Info × Nat))
    (a : FG.Att sp.n)
    (hwf : a.WellFormed) :
    canonEvent sp io hs (attObj (binding := binding) a) =
      some (.attestation a) := by
  have h1 : decodeBlock sp (binding := binding) hs (attObj (binding := binding) a) = none := by
    simp [decodeBlock_eq, attObj]
  have h2 : decodeVoteObj sp io (attObj (binding := binding) a) = none := by
    simp [decodeVoteObj, presented, attObj]
  simp only [canonEvent_eq, h1, h2, decodeAttObj_attObj a hwf]

/-! ## The slashing rule and the own-object guard -/

/-- **G1.5 (a).** `conflicts` holds of two objects exactly when they are the canonical objects
of two `slashable` attestations. -/
theorem conflicts_iff : ConflictsIff := by
  rw [conflictsIff_iff]
  intro B n o o'
  constructor
  · intro hc
    unfold conflicts at hc
    split at hc
    · rename_i k w k' w'
      split at hc
      · rename_i a b ha hb
        simp only [decide_eq_true_eq] at hc
        obtain ⟨hk, hk', hab⟩ := hc
        refine ⟨a, b, ?_, ?_, hab⟩
        · subst hk
          simp only [attObj]
          rw [decodeAtt_eq_some ha]
        · subst hk'
          simp only [attObj]
          rw [decodeAtt_eq_some hb]
      · exact absurd hc Bool.false_ne_true
    · exact absurd hc Bool.false_ne_true
  · rintro ⟨a, b, rfl, rfl, hab⟩
    simp [conflicts, attObj, decodeAtt_encodeAtt, hab]


/-- **G1.5 (a).** `conflicts` holds of two objects exactly when they are the canonical objects
of two `witnessedSlashable` attestations. -/
theorem witnessedConflicts_iff : WitnessedConflictsIff := by
  rw [witnessedConflictsIff_iff]
  intro B n o o'
  constructor
  · intro hc
    unfold witnessedConflicts at hc
    split at hc
    · rename_i k w k' w'
      split at hc
      · rename_i a b ha hb
        simp only [decide_eq_true_eq] at hc
        obtain ⟨hk, hk', hab⟩ := hc
        refine ⟨a, b, ?_, ?_, hab⟩
        · subst hk
          simp only [attObj]
          rw [decodeAtt_eq_some ha]
        · subst hk'
          simp only [attObj]
          rw [decodeAtt_eq_some hb]
      · exact absurd hc Bool.false_ne_true
    · exact absurd hc Bool.false_ne_true
  · rintro ⟨a, b, rfl, rfl, hab⟩
    simp [witnessedConflicts, attObj, decodeAtt_encodeAtt, hab]

/-- `conflicts` is false unless both objects are attestation data signed in the poll role:
here the first is not. -/
private theorem conflicts_eq_false_of_not_att {n : Nat} (o o' : Wire n binding)
    (h : ∀ k w, o ≠ .mk (.signed k .poll) (.data (.att w)) []) : witnessedConflicts o o' =
    false := by
  unfold witnessedConflicts
  split
  · exact absurd rfl (h _ _)
  · rfl

/-- `conflicts` is false unless both objects are attestation data signed in the poll role:
here the second is not. -/
private theorem conflicts_eq_false_of_not_att' {n : Nat} (o o' : Wire n binding)
    (h : ∀ k w, o' ≠ .mk (.signed k .poll) (.data (.att w)) []) : witnessedConflicts o o' =
    false := by
  unfold witnessedConflicts
  split
  · exact absurd rfl (h _ _)
  · rfl

/-- The engine's own-object guard passes any object that is not attestation data signed in the
poll role, against any seen list. -/
theorem protects_of_not_att {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (k : Fin (Fintype.card V)) (seen : List (Model.protoOf (compiled (goldilocks S)) E).Object)
    (c : (Model.protoOf (compiled (goldilocks S)) E).Object)
    (h : ∀ k w, c ≠ .mk (.signed k .poll) (.data (.att w)) []) :
    Model.protects (Model.protoOf (compiled (goldilocks S)) E) k seen c = true := by
  unfold Model.protects
  split
  · have hc : ∀ o, witnessedConflicts c o = false := fun o => conflicts_eq_false_of_not_att c o h
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hc c, ?_⟩
    simp only [List.all_eq_true]
    intro o _
    have hc' : witnessedConflicts o c = false := conflicts_eq_false_of_not_att' o c h
    change (_ != _ || !(witnessedConflicts c o || witnessedConflicts o c)) = true
    simp [hc o, hc']
  · rfl

/-- A vote-forward envelope has no parent dependency, including in its carried canonical vote. -/
theorem dependencies_voteForward {n : Nat} (held : List (Wire n binding))
    (x : Fin n) (t : Time) (v : Vote n) (z : Nat) :
    (dependencies n).ready held
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote v))) [voteObj v z]) = true := by
  cases hp : binding.participationKind <;>
    simp only [dependencies, forwardParent?, voteObj, VoteBinding.voteRole, hp,
      Model.Obj.parts, Model.Obj.parts.partsList,
      List.append_nil, List.all_cons, List.all_nil, Bool.and_self]

/-- The only release-holdings obligation is the canonical carried vote at the actual prefix. -/
theorem releasable_voteForward {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (x : Fin (Fintype.card V))
    (seen : List (Model.protoOf (compiled (goldilocks S)) E).Object)
    (t : Time) (v : Vote (Fintype.card V)) (z : Nat) (hv : voteObj v z ∈ Model.closure seen) :
    Model.releasable (P := Model.protoOf (compiled (goldilocks S)) E) seen
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote v))) [voteObj v z]) = true := by
  classical
  simp only [Model.releasable, Model.Obj.carried, List.all_eq_true, decide_eq_true_eq]
  intro o ho
  obtain rfl := List.mem_singleton.mp ho
  exact hv

/-- A raw block with canonical carried attestations has no forwarding dependencies. -/
theorem dependencies_item {n : Nat} (held : List (Wire n binding))
    (auth : Model.Auth n (ShapeRole binding.Kind)) (h : Header Info)
    (atts : List (FG.Att n)) (p : Payload n) :
    (dependencies n).ready held (.mk auth (.item h) (payloadObjs atts p)) = true := by
  simp only [dependencies, forwardParent?, payloadObjs, Model.Obj.parts,
      List.all_cons, Bool.true_and, List.all_eq_true]
  simp only [Model.Obj.partsList_eq]
  simp only [List.mem_flatMap, List.mem_map, attObj,
      exists_exists_and_eq_and, Model.Obj.parts, Model.Obj.parts.partsList, List.mem_cons,
      List.not_mem_nil, or_false]
  rintro x ⟨a, _, rfl⟩
  rfl

/-- A dependency projected from a forwarding shape is a carried object. -/
private theorem forwardParent_contains {n : Nat} (o parent : Wire n binding)
    (h : forwardParent? o = some parent) : Model.Obj.Contains o parent := by
  unfold forwardParent? at h
  split at h
  · cases h
    exact Model.Obj.Contains.step (by simp [Model.Obj.carried]) (.refl _)
  · cases h

/-- Relaying already-held objects cannot introduce an unmet wrapper dependency. -/
theorem dependencies_relay {n : Nat} (seen cs : List (Wire n binding))
    (h : ∀ c ∈ cs, c ∈ seen.flatMap Model.Obj.parts) :
    (dependencies n (binding := binding)).ready (seen.flatMap Model.Obj.parts)
      (.mk .none (.data .relay) cs) = true := by
  have hrelay : forwardParent? (binding := binding) (.mk .none (.data .relay) cs) = none := rfl
  simp only [dependencies, Model.Obj.parts, List.all_cons, hrelay, Bool.true_and,
    Model.Obj.partsList_eq, List.all_eq_true]
  intro part hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  cases he : forwardParent? (binding := binding) part with
  | none => rfl
  | some parent =>
    apply decide_eq_true
    obtain ⟨root, hr, hd⟩ := List.mem_flatMap.mp (h c hc)
    exact List.mem_flatMap.mpr
      ⟨root, hr, (show Model.Obj.Contains root c from hd).trans
        ((show Model.Obj.Contains c part from hp).trans (forwardParent_contains part parent he))⟩

/-- The parameter-free dependency projection preserves the exact parent reference. -/
theorem forwardParent_forwardObj (origin : Fin sp.n) (t : Time)
    (parent : Option (Wire sp.n binding)) (B : Blk sp) :
    forwardParent? (forwardObj sp origin t parent B) = parent := by
  cases parent <;> rfl

/-- A forwarding wrapper passes the dependency guard once its exact carried objects
are held. Nested dependencies are already contained in those held objects. -/
theorem dependencies_forwardObj (seen : List (Wire sp.n binding)) (origin : Fin sp.n)
    (t : Time)
    (parent : Option (Wire sp.n binding)) (B : Blk sp)
    (h : ∀ c ∈ parent.toList ++ [blockObj sp B], c ∈ seen.flatMap Model.Obj.parts) :
    (dependencies sp.n).ready (seen.flatMap Model.Obj.parts)
      (forwardObj sp origin t parent B) = true := by
  classical
  have htail := dependencies_relay seen (parent.toList ++ [blockObj sp B]) h
  simp only [dependencies, Model.Obj.parts, List.all_cons,
    Model.Obj.partsList_eq] at htail
  simp only [show forwardParent? (.mk .none (.data .relay)
    (parent.toList ++ [blockObj sp B])) = none from rfl, Bool.true_and] at htail
  have hparts : (forwardObj sp origin t parent B).parts =
      forwardObj sp origin t parent B ::
        (parent.toList ++ [blockObj sp B]).flatMap Model.Obj.parts := by
    simp only [forwardObj, Model.Obj.parts, Model.Obj.partsList_eq]
  simp only [dependencies, hparts, List.all_cons, forwardParent_forwardObj, Bool.and_eq_true]
  constructor
  · cases parent with
    | none => rfl
    | some p => exact decide_eq_true (h p (by simp))
  · exact htail

variable (sp) in
open Classical in
/-- Parse a canonical authenticated forwarding chain, using the same engine digests for all
nested blocks. A parent wrapper has the same origin, an earlier slot and no later timestamp.
The genesis-root parent terminates the chain. These are wire checks only: actual acceptance
and first-release provenance must be established separately for honest origins. -/
noncomputable def decodeForward (hs : List (Header Info × Nat)) :
    Wire sp.n binding → Option (Fin sp.n × Time × Option (Wire sp.n binding) × Blk sp)
  | .mk (.signed origin .poll) (.data (.forward t)) [child] => do
      let B ← decodeBlock sp hs child
      if child = blockObj sp B ∧ B.parent = some sp.genesisRoot ∧
          0 ≤ t ∧ sp.toParams.slotTime B.slot ≤ t then
        some (origin, t, none, B)
      else none
  | .mk (.signed origin .poll) (.data (.forward t)) [parent, child] => do
      let B ← decodeBlock sp hs child
      let (parentOrigin, parentTime, _, A) ← decodeForward hs parent
      if child = blockObj sp B ∧ parentOrigin = origin ∧ B.parent = some A.root ∧
          A.root ≠ sp.genesisRoot ∧ A.slot < B.slot ∧ parentTime ≤ t ∧
          0 ≤ t ∧ sp.toParams.slotTime B.slot ≤ t then
        some (origin, t, some parent, B)
      else none
  | _ => none
termination_by o => sizeOf o

/-- A genesis-parent forwarding wrapper decodes under the explicit wire checks. -/
theorem decodeForward_genesis (hs : List (Header Info × Nat)) (origin : Fin sp.n)
    (t : Time) (B : Blk sp)
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    (hp : B.parent = some sp.genesisRoot) (ht : 0 ≤ t)
    (hslt : sp.toParams.slotTime B.slot ≤ t) :
    decodeForward sp hs (forwardObj sp (binding := binding) origin t none B) =
      some (origin, t, none, B) := by
  simp only [forwardObj, Option.toList_none, List.nil_append, decodeForward, hb, ht, true_and,
    Option.bind_eq_bind, Option.bind_some, hp, hslt, and_self, ↓reduceIte]

/-- A non-genesis forwarding wrapper retains the exact same-origin parent wrapper. -/
theorem decodeForward_parent (hs : List (Header Info × Nat)) (origin : Fin sp.n)
    (t pt : Time) (B A : Blk sp) (parent : Wire sp.n binding) (pp : Option (Wire sp.n binding))
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    (hparent : decodeForward sp hs parent = some (origin, pt, pp, A))
    (hp : B.parent = some A.root) (hg : A.root ≠ sp.genesisRoot)
    (hslot : A.slot < B.slot) (hpt : pt ≤ t) (ht : 0 ≤ t)
    (hslt : sp.toParams.slotTime B.slot ≤ t) :
    decodeForward sp hs (forwardObj sp origin t (some parent) B) =
      some (origin, t, some parent, B) := by
  simp only [forwardObj, Option.toList_some, List.cons_append, List.nil_append, decodeForward,
    hb, hparent, ne_eq, ht, true_and, Option.bind_eq_bind, Option.bind_some, hg, not_false_eq_true,
    hpt, hp, hslot, hslt, and_self, ↓reduceIte]

/-- Successful parsing identifies the entire authenticated object, not only its timestamp. -/
theorem forwardObj_of_decodeForward (hs : List (Header Info × Nat)) (o : Wire sp.n binding)
    (origin : Fin sp.n) (t : Time) (parent : Option (Wire sp.n binding)) (B : Blk sp)
    (h : decodeForward sp hs o = some (origin, t, parent, B)) :
    o = forwardObj sp origin t parent B := by
  unfold decodeForward at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, h⟩ := h
    split at h
    · simp_all only [Option.some.injEq, Prod.mk.injEq, forwardObj, Model.Obj.mk.injEq,
        List.self_eq_append_left, Option.toList_eq_nil_iff, and_self]
    · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, ⟨⟨k, pt, pp, A⟩, _, h⟩⟩ := h
    split at h
    · simp_all only [ne_eq, Option.some.injEq, Prod.mk.injEq, forwardObj, Model.Obj.mk.injEq,
        true_and, not_false_eq_true, and_self]
      rw [← h.2.2.1]
      rfl
    · cases h
  · simp at h

/-- Decoding a forwarding envelope identifies its canonical child using the supplied
digests and bounds the child's slot by the acceptance stamp. -/
theorem decodeForward_child {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : decodeForward sp hs o = some (x, t, p, B)) :
    decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B ∧
      sp.toParams.slotTime B.slot ≤ t := by
  unfold decodeForward at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, hc, h⟩ := h
    split at h
    · rename_i hp
      cases h
      exact ⟨by simpa only [hp.1] using hc, hp.2.2.2⟩
    · simp at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, hc, ⟨⟨y, pt, pp, A⟩, _, h⟩⟩ := h
    split at h
    · rename_i hp
      cases h
      exact ⟨by simpa only [hp.1] using hc, hp.2.2.2.2.2.2.2⟩
    · simp at h
  · simp at h

/-- The parser's recursive parent is authenticated by the same source, precedes the
child's slot and stamp, and names its exact parent root; the leaf names genesis. -/
theorem decodeForward_parent_cases {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : decodeForward sp hs o = some (x, t, p, B)) :
    (p = none ∧ B.parent = some sp.genesisRoot) ∨
      ∃ parent pt pp A, p = some parent ∧
        decodeForward sp hs parent = some (x, pt, pp, A) ∧
        B.parent = some A.root ∧ A.root ≠ sp.genesisRoot ∧ A.slot < B.slot ∧ pt ≤ t := by
  unfold decodeForward at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, h⟩ := h
    split at h
    · rename_i hp
      cases h
      exact Or.inl ⟨rfl, hp.2.1⟩
    · simp at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, ⟨⟨y, pt, pp, A⟩, hd, h⟩⟩ := h
    split at h
    · rename_i hp
      cases h
      exact Or.inr ⟨_, pt, pp, A, rfl, hp.2.1 ▸ hd,
        hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    · simp at h
  · simp at h

/-- A decoded forwarding stamp is nonnegative. -/
theorem decodeForward_time_nonneg {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : decodeForward sp hs o = some (x, t, p, B)) : 0 ≤ t := by
  unfold decodeForward at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, h⟩ := h
    split at h
    · rename_i hp
      cases h
      exact hp.2.2.1
    · simp at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, _, ⟨⟨y, pt, pp, A⟩, _, h⟩⟩ := h
    split at h
    · rename_i hp
      cases h
      exact hp.2.2.2.2.2.2.1
    · simp at h
  · simp at h

/-- A successful decode of a constructed wrapper preserves its explicit stamp and parent
when the canonical child has already been decoded in that table. -/
theorem decoded_forward_fields {sp : AC.ACParams} (hs : List (Header Info × Nat))
    (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding)) (B : Blk sp)
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    {u : Time} {q : Option (Wire sp.n binding)} {C : Blk sp}
    (hd : decodeForward sp hs (forwardObj sp x t p B) = some (x, u, q, C)) :
    (u, q, C) = (t, p, B) := by
  cases p with
  | none =>
    simp only [forwardObj, Option.toList_none, List.nil_append, decodeForward, hb,
      Option.bind_eq_bind, Option.bind_some] at hd
    split at hd
    · cases hd; rfl
    · cases hd
  | some parent =>
    simp only [forwardObj, Option.toList_some, List.cons_append, List.nil_append,
      decodeForward, hb, Option.bind_eq_bind, Option.bind_some] at hd
    cases hp : decodeForward sp hs parent with
    | none => simp [hp] at hd
    | some result =>
      obtain ⟨origin, stamp, pp, A⟩ := result
      simp only [hp, Option.bind_some] at hd
      split at hd
      · cases hd; rfl
      · cases hd

/-! ## The witnessed envelope

Twins of the dependency and parser lemmas above for the witnessed forwarding envelope
(`witnessedForwardObj`, `witnessedDependencies`): the wrapper carries the witness wrappers between
its parent wrapper and its block. -/

/-- A vote-forward envelope has no parent dependency, including in its carried canonical vote. -/
theorem witnessedDependencies_voteForward {n : Nat} (held : List (Wire n binding))
    (x : Fin n) (t : Time) (v : Vote n) (z : Nat) :
    (witnessedDependencies n).ready held
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote v))) [voteObj v z]) = true := by
  cases hp : binding.participationKind <;>
    simp only [witnessedDependencies, witnessedForwardDeps, voteObj, VoteBinding.voteRole, hp,
      Model.Obj.parts, Model.Obj.parts.partsList,
      List.append_nil, List.all_cons, List.all_nil, Bool.and_self]

/-- A raw block with canonical carried attestations has no forwarding witnessedDependencies. -/
theorem witnessedDependencies_item {n : Nat} (held : List (Wire n binding))
    (auth : Model.Auth n (ShapeRole binding.Kind)) (h : Header Info)
    (atts : List (FG.Att n)) (p : Payload n) :
    (witnessedDependencies n).ready held (.mk auth (.item h) (payloadObjs atts p)) = true := by
  simp only [witnessedDependencies, List.all_eq_true, decide_eq_true_eq]
  intro part hp dep hd
  simp only [payloadObjs, Model.Obj.parts, Model.Obj.partsList_eq, List.mem_cons,
    List.mem_flatMap, List.mem_map, attObj, exists_exists_and_eq_and, Model.Obj.parts.partsList,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨a, -, rfl⟩ <;> simp [witnessedForwardDeps] at hd

/-- A dependency projected from a forwarding shape is a carried object. -/
private theorem witnessedForwardDeps_contains {n : Nat} (o dep : Wire n binding)
    (h : dep ∈ witnessedForwardDeps o) : Model.Obj.Contains o dep := by
  unfold witnessedForwardDeps at h
  split at h
  · exact Model.Obj.Contains.step (by simpa [Model.Obj.carried] using List.dropLast_subset _ h)
      (.refl _)
  · cases h

/-- Relaying already-held objects cannot introduce an unmet wrapper dependency. -/
theorem witnessedDependencies_relay {n : Nat} (seen cs : List (Wire n binding))
    (h : ∀ c ∈ cs, c ∈ seen.flatMap Model.Obj.parts) :
    (witnessedDependencies n (binding := binding)).ready (seen.flatMap Model.Obj.parts)
      (.mk .none (.data .relay) cs) = true := by
  have hrelay : witnessedForwardDeps (binding := binding) (.mk .none (.data .relay) cs) = [] := rfl
  simp only [witnessedDependencies, Model.Obj.parts, List.all_cons, hrelay, List.all_nil,
      Bool.true_and,
    Model.Obj.partsList_eq, List.all_eq_true, decide_eq_true_eq]
  intro part hp dep hd
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨root, hr, hdr⟩ := List.mem_flatMap.mp (h c hc)
  exact List.mem_flatMap.mpr
    ⟨root, hr, (show Model.Obj.Contains root c from hdr).trans
      ((show Model.Obj.Contains c part from hp).trans (witnessedForwardDeps_contains part dep hd))⟩

/-- The parameter-free dependency projection gives the exact parent and witness references. -/
theorem witnessedForwardDeps_witnessedForwardObj (origin : Fin sp.n) (t : Time)
    (parent : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding)) (B : Blk sp) :
    witnessedForwardDeps (witnessedForwardObj sp origin t parent ws B) = parent.toList ++ ws := by
  simp [witnessedForwardDeps, witnessedForwardObj]

/-- A forwarding wrapper passes the dependency guard once its exact carried objects
are held. Nested witnessedDependencies are already contained in those held objects. -/
private theorem witnessedDependencies_witnessedForwardObj (seen : List (Wire sp.n binding))
    (origin : Fin sp.n)
    (t : Time) (parent : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding))
    (B : Blk sp)
    (h : ∀ c ∈ parent.toList ++ ws ++ [blockObj sp B], c ∈ seen.flatMap Model.Obj.parts) :
    (witnessedDependencies sp.n).ready (seen.flatMap Model.Obj.parts)
      (witnessedForwardObj sp origin t parent ws B) = true := by
  classical
  have htail := witnessedDependencies_relay seen (parent.toList ++ ws ++ [blockObj sp B]) h
  simp only [witnessedDependencies, Model.Obj.parts, List.all_cons,
    Model.Obj.partsList_eq] at htail
  simp only [show witnessedForwardDeps (.mk .none (.data .relay)
    (parent.toList ++ ws ++ [blockObj sp B])) = [] from rfl, List.all_nil, Bool.true_and] at htail
  have hparts : (witnessedForwardObj sp origin t parent ws B).parts =
      witnessedForwardObj sp origin t parent ws B ::
        (parent.toList ++ ws ++ [blockObj sp B]).flatMap Model.Obj.parts := by
    simp only [witnessedForwardObj, Model.Obj.parts, Model.Obj.partsList_eq]
  simp only [witnessedDependencies, hparts, List.all_cons, witnessedForwardDeps_witnessedForwardObj,
      Bool.and_eq_true]
  refine ⟨?_, htail⟩
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro c hc
  exact h c (List.mem_append_left _ hc)

/-- Exact held parent, witnesses and child suffice for both forwarding release guards.
The remaining completeness obligation is to establish these holdings at each actual prefix. -/
theorem witnessedForwardObj_release_guards {V : Type} [Fintype V] {E : Env V} (S : Setup)
    (hn : 1 ≤ Fintype.card V) (seen : List (Wire (Fintype.card V) S.vote))
    (x : Fin (Fintype.card V)) (t : Time) (p : Option (Wire (Fintype.card V) S.vote))
    (ws : List (Wire (Fintype.card V) S.vote))
    (B : Blk (S.params (Model.pubOf E) hn))
    (h : ∀ c ∈ p.toList ++ ws ++ [blockObj _ B], c ∈ seen.flatMap Model.Obj.parts) :
    Model.releasable (P := Model.protoOf (compiled (goldilocks S)) E) seen
        (witnessedForwardObj _ x t p ws B) = true ∧
      (Model.protoOf (compiled (goldilocks S)) E).dependencies.ready (Model.closure seen)
        (witnessedForwardObj _ x t p ws B) = true := by
  classical
  refine ⟨?_, ?_⟩
  · change (p.toList ++ ws ++ [blockObj _ B]).all _ = true
    apply List.all_eq_true.mpr
    intro c hc
    simp only [decide_eq_true_eq]
    exact h c hc
  · exact witnessedDependencies_witnessedForwardObj seen x t p ws B h

variable (sp) in
open Classical in
/-- Parse a canonical authenticated forwarding envelope, using the same engine digests for all
nested blocks. The last carried object is the canonical child. For a genesis-root parent every
earlier object is a witness wrapper; otherwise the first is the parent wrapper (same origin, an
earlier slot, no later timestamp) and the rest are witness wrappers. Witness wrappers are not
parsed: the receiver processes them as delivered objects. These are wire checks only: actual
admission, first-release provenance and witness completeness are established separately for
honest origins. -/
noncomputable def witnessedDecodeForward (hs : List (Header Info × Nat)) :
    Wire sp.n binding → Option (Fin sp.n × Time × Option (Wire sp.n binding) × Blk sp)
  | .mk (.signed origin .poll) (.data (.forward t)) (c :: cs) => do
      let child := (c :: cs).getLast (List.cons_ne_nil c cs)
      let B ← decodeBlock sp hs child
      if child = blockObj sp B ∧ 0 ≤ t ∧ sp.toParams.slotTime B.slot ≤ t then
        if B.parent = some sp.genesisRoot then some (origin, t, none, B)
        else if cs = [] then none
        else do
          let (parentOrigin, parentTime, _, A) ← witnessedDecodeForward hs c
          if parentOrigin = origin ∧ B.parent = some A.root ∧ A.root ≠ sp.genesisRoot ∧
              A.slot < B.slot ∧ parentTime ≤ t then
            some (origin, t, some c, B)
          else none
      else none
  | _ => none
termination_by o => sizeOf o

/-- The defining equation of the parser on a forwarding shape. -/
theorem witnessedDecodeForward_cons (hs : List (Header Info × Nat)) (origin : Fin sp.n) (t : Time)
    (c : Wire sp.n binding) (cs : List (Wire sp.n binding)) :
    witnessedDecodeForward sp hs (.mk (.signed origin .poll) (.data (.forward t)) (c :: cs)) =
      (decodeBlock sp hs ((c :: cs).getLast (List.cons_ne_nil c cs))).bind fun B =>
        if (c :: cs).getLast (List.cons_ne_nil c cs) = blockObj sp B ∧ 0 ≤ t ∧
            sp.toParams.slotTime B.slot ≤ t then
          if B.parent = some sp.genesisRoot then some (origin, t, none, B)
          else if cs = [] then none
          else (witnessedDecodeForward sp hs c).bind fun r =>
            if r.1 = origin ∧ B.parent = some r.2.2.2.root ∧ r.2.2.2.root ≠ sp.genesisRoot ∧
                r.2.2.2.slot < B.slot ∧ r.2.1 ≤ t then
              some (origin, t, some c, B)
            else none
        else none := by
  rw [witnessedDecodeForward]
  rfl

/-- Only forwarding shapes with a carried object parse. -/
theorem witnessedDecodeForward_shape {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : witnessedDecodeForward sp hs o = some (x, t, p, B)) :
    ∃ c cs, o = .mk (.signed x .poll) (.data (.forward t)) (c :: cs) ∧
      (c :: cs).getLast (List.cons_ne_nil c cs) = blockObj sp (binding := binding) B ∧
      decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B ∧
      0 ≤ t ∧ sp.toParams.slotTime B.slot ≤ t ∧
      ((p = none ∧ B.parent = some sp.genesisRoot) ∨
        (p = some c ∧ cs ≠ [] ∧ ∃ pt pp A, witnessedDecodeForward sp hs c = some (x, pt, pp, A) ∧
          B.parent = some A.root ∧ A.root ≠ sp.genesisRoot ∧ A.slot < B.slot ∧ pt ≤ t)) := by
  unfold witnessedDecodeForward at h
  split at h
  · rename_i origin u c cs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨C, hC, h⟩ := h
    split at h
    · rename_i hok
      split at h
      · rename_i hg
        cases h
        exact ⟨c, cs, rfl, hok.1, hok.1 ▸ hC, hok.2.1, hok.2.2, Or.inl ⟨rfl, hg⟩⟩
      · split at h
        · cases h
        · rename_i hcs
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨y, pt, pp, A⟩, hd, h⟩ := h
          split at h
          · rename_i hp
            cases h
            exact ⟨c, cs, rfl, hok.1, hok.1 ▸ hC, hok.2.1, hok.2.2,
              Or.inr ⟨rfl, hcs, pt, pp, A, hp.1 ▸ hd, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩⟩
          · cases h
    · cases h
  · cases h

/-- A genesis-parent forwarding wrapper decodes under the explicit wire checks, whatever
witnesses it carries. -/
theorem witnessedDecodeForward_genesis (hs : List (Header Info × Nat)) (origin : Fin sp.n)
    (t : Time) (ws : List (Wire sp.n binding)) (B : Blk sp)
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    (hp : B.parent = some sp.genesisRoot) (ht : 0 ≤ t)
    (hslt : sp.toParams.slotTime B.slot ≤ t) :
    witnessedDecodeForward sp hs (witnessedForwardObj sp (binding := binding) origin t none ws B) =
      some (origin, t, none, B) := by
  obtain ⟨c, cs, hcs⟩ : ∃ c cs, ws ++ [blockObj sp (binding := binding) B] = c :: cs := by
    cases ws with
    | nil => exact ⟨_, [], rfl⟩
    | cons w ws => exact ⟨w, ws ++ [_], rfl⟩
  have hl : (c :: cs).getLast (List.cons_ne_nil c cs) = blockObj sp (binding := binding) B := by
    simp only [← hcs, List.getLast_append_singleton]
  simp only [witnessedForwardObj, Option.toList_none, List.nil_append, hcs,
      witnessedDecodeForward_cons, hl, hb,
    Option.bind_some, ht, hslt, and_self, ↓reduceIte, hp]

/-- A non-genesis forwarding wrapper retains the exact same-origin parent wrapper, whatever
witnesses it carries. -/
theorem witnessedDecodeForward_parent (hs : List (Header Info × Nat)) (origin : Fin sp.n)
    (t pt : Time) (ws : List (Wire sp.n binding)) (B A : Blk sp) (parent : Wire sp.n binding)
    (pp : Option (Wire sp.n binding))
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    (hparent : witnessedDecodeForward sp hs parent = some (origin, pt, pp, A))
    (hp : B.parent = some A.root) (hg : A.root ≠ sp.genesisRoot)
    (hslot : A.slot < B.slot) (hpt : pt ≤ t) (ht : 0 ≤ t)
    (hslt : sp.toParams.slotTime B.slot ≤ t) :
    witnessedDecodeForward sp hs (witnessedForwardObj sp origin t (some parent) ws B) =
      some (origin, t, some parent, B) := by
  have hl : (parent :: (ws ++ [blockObj sp (binding := binding) B])).getLast
      (List.cons_ne_nil _ _) = blockObj sp (binding := binding) B := by
    rw [List.getLast_cons (by simp), List.getLast_append_singleton]
  simp only [witnessedForwardObj, Option.toList_some, List.cons_append, List.nil_append,
    witnessedDecodeForward_cons, hl, hb, Option.bind_some, ht, hslt, and_self, ↓reduceIte,
    List.append_eq_nil_iff, List.cons_ne_nil, and_false, hparent, hp, ne_eq, hg,
    not_false_eq_true, hslot, hpt, and_self, Option.some.injEq]

/-- Successful parsing identifies the authenticated object up to its witness wrappers. -/
theorem witnessedForwardObj_of_witnessedDecodeForward (hs : List (Header Info × Nat))
    (o : Wire sp.n binding)
    (origin : Fin sp.n) (t : Time) (parent : Option (Wire sp.n binding)) (B : Blk sp)
    (h : witnessedDecodeForward sp hs o = some (origin, t, parent, B)) :
    ∃ ws, o = witnessedForwardObj sp origin t parent ws B := by
  obtain ⟨c, cs, rfl, hl, -, -, -, hcase⟩ := witnessedDecodeForward_shape h
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, hcs, -⟩
  · refine ⟨(c :: cs).dropLast, ?_⟩
    simp only [witnessedForwardObj, Option.toList_none, List.nil_append, ← hl,
      List.dropLast_append_getLast]
  · refine ⟨cs.dropLast, ?_⟩
    have hl' : cs.getLast hcs = blockObj sp B := by rwa [List.getLast_cons hcs] at hl
    simp only [witnessedForwardObj, Option.toList_some, List.cons_append, List.nil_append, ← hl',
      List.dropLast_append_getLast]

/-- Decoding a forwarding envelope identifies its canonical child using the supplied
digests and bounds the child's slot by the acceptance stamp. -/
theorem witnessedDecodeForward_child {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : witnessedDecodeForward sp hs o = some (x, t, p, B)) :
    decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B ∧
      sp.toParams.slotTime B.slot ≤ t := by
  obtain ⟨c, cs, -, -, hb, -, hs', -⟩ := witnessedDecodeForward_shape h
  exact ⟨hb, hs'⟩

/-- The parser's recursive parent is authenticated by the same source, precedes the
child's slot and stamp, and names its exact parent root; the leaf names genesis. -/
theorem witnessedDecodeForward_parent_cases {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : witnessedDecodeForward sp hs o = some (x, t, p, B)) :
    (p = none ∧ B.parent = some sp.genesisRoot) ∨
      ∃ parent pt pp A, p = some parent ∧
        witnessedDecodeForward sp hs parent = some (x, pt, pp, A) ∧
        B.parent = some A.root ∧ A.root ≠ sp.genesisRoot ∧ A.slot < B.slot ∧ pt ≤ t := by
  obtain ⟨c, cs, -, -, -, -, -, hcase⟩ := witnessedDecodeForward_shape h
  rcases hcase with h | ⟨hp, -, pt, pp, A, hd, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, pt, pp, A, hp, hd, h1, h2, h3, h4⟩

/-- A decoded forwarding stamp is nonnegative. -/
theorem witnessedDecodeForward_time_nonneg {hs : List (Header Info × Nat)} {o : Wire sp.n binding}
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (h : witnessedDecodeForward sp hs o = some (x, t, p, B)) : 0 ≤ t := by
  obtain ⟨c, cs, -, -, -, ht, -⟩ := witnessedDecodeForward_shape h
  exact ht

/-- A successful decode of a constructed wrapper preserves its explicit stamp and child, when the
canonical child has already been decoded in that table. -/
theorem witnessed_decoded_forward_stamp_child {sp : AC.ACParams} (hs : List (Header Info × Nat))
    (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding))
    (B : Blk sp)
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    {x' : Fin sp.n} {u : Time} {q : Option (Wire sp.n binding)} {C : Blk sp}
    (hd : witnessedDecodeForward sp hs (witnessedForwardObj sp x t p ws B) = some (x', u, q, C)) :
    u = t ∧ C = B := by
  obtain ⟨c, cs, he, hl, hC, -, -, -⟩ := witnessedDecodeForward_shape hd
  simp only [witnessedForwardObj, Model.Obj.mk.injEq] at he
  obtain ⟨-, hu, he⟩ := he
  cases hu
  have hl' : (c :: cs).getLast (List.cons_ne_nil c cs) = blockObj sp B := by
    simp only [← he, List.getLast_append_singleton]
  rw [← hl, hl', hb] at hC
  exact ⟨rfl, (Option.some.inj hC).symm⟩

/-- A successful decode of a constructed wrapper preserves its explicit stamp, parent and child,
when the parent reference matches the child's parent (none exactly for a genesis parent) and the
canonical child has already been decoded in that table. -/
theorem witnessed_decoded_forward_fields {sp : AC.ACParams} (hs : List (Header Info × Nat))
    (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding)) (ws : List (Wire sp.n binding))
    (B : Blk sp)
    (hb : decodeBlock sp (binding := binding) hs (blockObj sp (binding := binding) B) = some B)
    (hpar : p = none ↔ B.parent = some sp.genesisRoot)
    {u : Time} {q : Option (Wire sp.n binding)} {C : Blk sp}
    (hd : witnessedDecodeForward sp hs (witnessedForwardObj sp x t p ws B) = some (x, u, q, C)) :
    (u, q, C) = (t, p, B) := by
  obtain ⟨c, cs, he, hl, hC, -, -, hcase⟩ := witnessedDecodeForward_shape hd
  simp only [witnessedForwardObj, Model.Obj.mk.injEq] at he
  obtain ⟨-, hu, he⟩ := he
  cases hu
  have hl' : (c :: cs).getLast (List.cons_ne_nil c cs) = blockObj sp B := by
    simp only [← he, List.getLast_append_singleton]
  have hBC : C = B := by
    rw [← hl, hl', hb] at hC
    exact (Option.some.inj hC).symm
  subst hBC
  rcases hcase with ⟨rfl, hg⟩ | ⟨rfl, -, pt, pp, A, -, hpA, hgA, -⟩
  · rw [hpar.2 hg]
  · cases p with
    | none =>
      exfalso
      have hg := hpar.1 rfl
      rw [hpA] at hg
      exact hgA (Option.some.inj hg)
    | some parent =>
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at he
      rw [he.1]

/-! ## Shape-level preservation -/

variable {sp : ACParams}

/-- `apply` keeps the key. -/
theorem apply_self (st : State sp binding) origin r : (apply st origin r).self = st.self := rfl

/-- `witnessedApply` keeps the key. -/
theorem witnessedApply_self (st : State sp binding) origin r : (witnessedApply st origin r).self =
    st.self := rfl
/-- `apply` keeps the clock. -/
theorem apply_now (st : State sp binding) origin r : (apply st origin r).now = st.now := rfl

/-- `witnessedApply` keeps the clock. -/
theorem witnessedApply_now (st : State sp binding) origin r : (witnessedApply st origin r).now =
    st.now := rfl
/-- `apply` keeps the FG-due flag. -/
theorem apply_fgDue (st : State sp binding) origin r : (apply st origin r).fgDue = st.fgDue :=
  rfl

/-- `witnessedApply` keeps the FG-due flag. -/
theorem witnessedApply_fgDue (st : State sp binding) origin r : (witnessedApply st origin r).fgDue =
    st.fgDue :=
  rfl
/-- `apply` installs the node state of its handler result. -/
theorem apply_node (st : State sp binding) origin r : (apply st origin r).node = r.1 := rfl

/-- `witnessedApply` installs the node state of its handler result. -/
theorem witnessedApply_node (st : State sp binding) origin r : (witnessedApply st origin r).node =
    r.1 := rfl

/-- A newly queued envelope has the handler's clock and an actual fresh pool insertion.
This is local queue provenance, not a release or service theorem. -/
theorem apply_voteForward_fresh (st : State sp binding) origin r (t : Time) (v : Vote sp.n)
    (o : Wire sp.n binding) (h : (t, v, o) ∈ (apply st origin r).voteForwards)
    (hold : (t, v, o) ∉ st.voteForwards) :
    t = st.now ∧ v ∉ st.node.ac.pool v.slot ∧ v ∈ r.1.ac.pool v.slot := by
  classical
  simp only [apply, List.mem_append] at h
  obtain h | h := h
  · exact False.elim (hold h)
  obtain ⟨w, hw, he⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
  cases he
  exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hw).2⟩

/-- A newly queued envelope has the handler's clock and an actual fresh pool insertion.
This is local queue provenance, not a release or service theorem. -/
theorem witnessedApply_voteForward_fresh (st : State sp binding) origin r (t : Time) (v : Vote sp.n)
    (o : Wire sp.n binding) (h : (t, v, o) ∈ (witnessedApply st origin r).voteForwards)
    (hold : (t, v, o) ∉ st.voteForwards) :
    t = st.now ∧ v ∉ st.node.ac.pool v.slot ∧ v ∈ r.1.ac.pool v.slot := by
  classical
  simp only [witnessedApply, List.mem_append] at h
  obtain h | h := h
  · exact False.elim (hold h)
  obtain ⟨w, hw, he⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
  cases he
  exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hw).2⟩

/-- Wire and own-emission candidates surviving a fresh handler insertion
are queued at that handler's clock. Completeness of these candidates is a separate obligation. -/
theorem apply_voteForward_of_admission (st : State sp binding) origin r (v : Vote sp.n)
    (ℓ : ACLabel (goldilocksNode sp)) (hℓ : .ac ℓ ∈ r.2)
    (hsource : ℓ.call = .message v ∨ ∃ e ∈ ℓ.emits, e.msg = v)
    (hold : v ∉ st.node.ac.pool v.slot) (hnew : v ∈ r.1.ac.pool v.slot)
    {o : Wire sp.n binding}
    (hobj : (if v ∈ r.2.flatMap (fun
        | .fg _ => []
        | .ac l => l.emits.map (·.msg)) then
        (ownToken st.voteIO v).map (voteObj v) else origin) = some o) :
    (st.now, v, o) ∈ (apply st origin r).voteForwards := by
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨v, List.mem_filter.mpr ⟨List.mem_dedup.mpr ?_, by simp [hold, hnew]⟩, ?_⟩
  swap
  · exact congrArg (Option.map fun x => (st.now, v, x)) hobj
  apply List.mem_flatMap.mpr
  refine ⟨.ac ℓ, hℓ, ?_⟩
  rcases hsource with hm | ⟨e, he, hv⟩
  · simp only [hm, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, true_or]
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, hv⟩)

/-- Wire and own-emission candidates surviving a fresh handler insertion
are queued at that handler's clock. Completeness of these candidates is a separate obligation. -/
theorem witnessedApply_voteForward_of_admission (st : State sp binding) origin r (v : Vote sp.n)
    (ℓ : ACLabel (goldilocksNode sp)) (hℓ : .ac ℓ ∈ r.2)
    (hsource : ℓ.call = .message v ∨ ∃ e ∈ ℓ.emits, e.msg = v)
    (hold : v ∉ st.node.ac.pool v.slot) (hnew : v ∈ r.1.ac.pool v.slot)
    {o : Wire sp.n binding}
    (hobj : (if v ∈ r.2.flatMap (fun
        | .fg _ => []
        | .ac l => l.emits.map (·.msg)) then
        (ownToken st.voteIO v).map (voteObj v) else origin) = some o) :
    (st.now, v, o) ∈ (witnessedApply st origin r).voteForwards := by
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨v, List.mem_filter.mpr ⟨List.mem_dedup.mpr ?_, by simp [hold, hnew]⟩, ?_⟩
  swap
  · exact congrArg (Option.map fun x => (st.now, v, x)) hobj
  apply List.mem_flatMap.mpr
  refine ⟨.ac ℓ, hℓ, ?_⟩
  rcases hsource with hm | ⟨e, he, hv⟩
  · simp only [hm, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, true_or]
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, hv⟩)

/-- `relayIf` keeps the key. -/
theorem relayIf_self (st : State sp binding) (c : Prop) [Decidable c] o :
    (relayIf st c o).self = st.self := by unfold relayIf; split <;> rfl
/-- `relayIf` keeps the clock. -/
theorem relayIf_now (st : State sp binding) (c : Prop) [Decidable c] o :
    (relayIf st c o).now = st.now := by unfold relayIf; split <;> rfl
/-- `relayIf` keeps the FG-due flag. -/
theorem relayIf_fgDue (st : State sp binding) (c : Prop) [Decidable c] o :
    (relayIf st c o).fgDue = st.fgDue := by unfold relayIf; split <;> rfl
/-- `relayIf` keeps the node state. -/
theorem relayIf_node (st : State sp binding) (c : Prop) [Decidable c] o :
    (relayIf st c o).node = st.node := by unfold relayIf; split <;> rfl

/-- Processing one delivered object keeps the key. -/
theorem processOne_self io hs (st : State sp binding) o :
    (processOne io hs st o).self = st.self := by
  rw [processOne_eq]; split <;> simp [relayIf_self, witnessedApply_self]
/-- Processing one delivered object keeps the clock. -/
theorem processOne_now io hs (st : State sp binding) o :
    (processOne io hs st o).now = st.now := by
  rw [processOne_eq]; split <;> simp [relayIf_now, witnessedApply_now]
/-- Processing one delivered object keeps the FG-due flag. -/
theorem processOne_fgDue io hs (st : State sp binding) o :
    (processOne io hs st o).fgDue = st.fgDue := by
  rw [processOne_eq]; split <;> simp [relayIf_fgDue, witnessedApply_fgDue]

/-- Processing one object preserves all previously queued admission envelopes. -/
private theorem processOne_voteForwards_subset io hs (st : State sp binding) o :
    st.voteForwards ⊆ (processOne io hs st o).voteForwards := by
  rw [processOne_eq]
  split
  · dsimp only
    unfold relayIf
    split <;> exact List.subset_append_left _ _
  · exact List.subset_append_left _ _
  · unfold relayIf
    split <;> exact List.subset_append_left _ _
  · exact List.Subset.refl _

/-- A delivery handler either preserves an old queue entry or stamps a new one
with its actual clock. This does not assume first release or pool freshness. -/
private theorem processOne_voteForward_stamp io hs (st : State sp binding) o (t : Time)
    (m : Vote sp.n) (w : Wire sp.n binding)
    (h : (t, m, w) ∈ (processOne io hs st o).voteForwards) :
    (t, m, w) ∈ st.voteForwards ∨ t = st.now := by
  by_cases hold : (t, m, w) ∈ st.voteForwards
  · exact Or.inl hold
  right
  rw [processOne_eq] at h
  split at h
  · dsimp only at h
    unfold relayIf at h
    split at h <;> exact (witnessedApply_voteForward_fresh st _ _ t m w h hold).1
  · exact (witnessedApply_voteForward_fresh st _ _ t m w h hold).1
  · unfold relayIf at h
    split at h <;> exact (witnessedApply_voteForward_fresh st _ _ t m w h hold).1
  · exact False.elim (hold h)

/-- Recursive receipt processing cannot introduce a vote stamp from a different
clock, including when several objects admit votes during the same delivery. -/
theorem foldl_processOne_voteForward_stamp io hs (os : List (Wire sp.n binding))
    (st : State sp binding) (t : Time) (m : Vote sp.n) (w : Wire sp.n binding)
    (h : (t, m, w) ∈ (os.foldl (processOne io hs) st).voteForwards) :
    (t, m, w) ∈ st.voteForwards ∨ t = st.now := by
  induction os generalizing st with
  | nil => exact Or.inl h
  | cons o os ih =>
    rcases ih _ h with h | h
    · exact processOne_voteForward_stamp io hs st o t m w h
    · exact Or.inr (h.trans (processOne_now io hs st o))

/-- Later objects in a delivery cannot remove an already queued admission envelope. -/
theorem foldl_processOne_voteForwards_subset io hs (os : List (Wire sp.n binding))
    (st : State sp binding) :
    st.voteForwards ⊆ (os.foldl (processOne io hs) st).voteForwards := by
  induction os generalizing st with
  | nil => exact List.Subset.refl _
  | cons o os ih =>
    intro q hq
    exact ih _ (processOne_voteForwards_subset io hs st o hq)

/-- Processing a list of delivered objects keeps the key. -/
theorem foldl_processOne_self io hs (os : List (Wire sp.n binding)) (st : State sp binding) :
    (os.foldl (processOne io hs) st).self = st.self := by
  induction os generalizing st with
  | nil => rfl
  | cons o os ih => simp [List.foldl_cons, ih, processOne_self]
/-- Processing a list of delivered objects keeps the clock. -/
theorem foldl_processOne_now io hs (os : List (Wire sp.n binding)) (st : State sp binding) :
    (os.foldl (processOne io hs) st).now = st.now := by
  induction os generalizing st with
  | nil => rfl
  | cons o os ih => simp [List.foldl_cons, ih, processOne_now]

/-- Processing a list of delivered objects keeps the FG-due flag. -/
theorem foldl_processOne_fgDue io hs (os : List (Wire sp.n binding)) (st : State sp binding) :
    (os.foldl (processOne io hs) st).fgDue = st.fgDue := by
  induction os generalizing st with
  | nil => rfl
  | cons o os ih => simp [List.foldl_cons, ih, processOne_fgDue]

/-- A delivery keeps the key. -/
theorem process_self (st : State sp binding) o hs : (process st o hs).self = st.self :=
  foldl_processOne_self st.voteIO hs _ st
/-- A delivery keeps the clock. -/
theorem process_now (st : State sp binding) o hs : (process st o hs).now = st.now :=
  foldl_processOne_now st.voteIO hs _ st
/-- A delivery keeps the FG-due flag. -/
theorem process_fgDue (st : State sp binding) o hs : (process st o hs).fgDue = st.fgDue :=
  foldl_processOne_fgDue st.voteIO hs _ st

/-- Recording an own object keeps the key. -/
theorem recordOwn_self (st : State sp binding) o hs : (recordOwn st o hs).self = st.self := by
  rw [recordOwn_eq]; split <;> (try split) <;> rfl
/-- Recording an own object keeps the clock. -/
theorem recordOwn_now (st : State sp binding) o hs : (recordOwn st o hs).now = st.now := by
  rw [recordOwn_eq]; split <;> (try split) <;> rfl
/-- Recording an own object keeps the FG-due flag. -/
theorem recordOwn_fgDue (st : State sp binding) o hs : (recordOwn st o hs).fgDue = st.fgDue := by
  rw [recordOwn_eq]; split <;> (try split) <;> rfl

/-- Own-object callbacks do not drain queued vote envelopes. -/
theorem recordOwn_voteForwards_subset (st : State sp binding) o hs :
    st.voteForwards ⊆ (recordOwn st o hs).voteForwards := by
  rw [recordOwn_eq]
  split
  · exact List.Subset.refl _
  · split
    · exact List.subset_append_left _ _
    · exact List.Subset.refl _
  · exact List.Subset.refl _

/-- The node's tick keeps the key. -/
theorem nodeTick_self {sign : Fin sp.n → Time → Bool} (st : State sp binding) :
    (nodeTick st sign).self = st.self := by
  rw [nodeTick_eq (sign := _)]; split <;> rfl
/-- The node's tick keeps the clock. -/
theorem nodeTick_now {sign : Fin sp.n → Time → Bool} (st : State sp binding) :
    (nodeTick st sign).now = st.now := by
  rw [nodeTick_eq (sign := _)]; split <;> rfl

/-- The slot proposal keeps the key. -/
theorem propose_self (st : State sp binding) s : (propose st s).1.self = st.self := by
  rw [propose_eq]; dsimp only; split <;> rfl
/-- The slot proposal keeps the clock. -/
theorem propose_now (st : State sp binding) s : (propose st s).1.now = st.now := by
  rw [propose_eq]; dsimp only; split <;> rfl
/-- The slot proposal keeps the FG-due flag. -/
theorem propose_fgDue (st : State sp binding) s : (propose st s).1.fgDue = st.fgDue := by
  rw [propose_eq]; dsimp only; split <;> rfl

/-- Proposing does not drain the queue made by the preceding node tick. -/
theorem propose_voteForwards (st : State sp binding) s :
    (propose st s).1.voteForwards = st.voteForwards := by
  rw [propose_eq]; dsimp only; split <;> rfl

end Consensus.Goldilocks.Simulation

end
