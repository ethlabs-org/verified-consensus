module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # Where the blocks of a node's FG tree come from

`TreeFrom hash L`: every block of the node's FG tree is genesis or the beacon of an item object
the node has seen, signed in the proposer role of the item's slot, at the item's hash; and every
queued entry carries the hashes of its items. Every family and engine step keeps it, given that
the objects it admits come with their hashes. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} (hn : 0 < p.n) (hash : Item p.n → Nat)

/-- The provenance of a block among the seen objects `S`: genesis, or the beacon of a seen item
object signed by the block's proposer for its slot, at the item's hash. -/
def Prov (ep : EpbsParams) (S : List (Object p.n)) (B : Beacon p.n) : Prop :=
  B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
    ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
      B = i.beacon ep.genesisRoot (hash i) B.proposer ∧
      (∀ a ∈ B.fgPayload, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (B.acPayload.bid.builder ≠ B.proposer →
        acObj B.acPayload.bid.builder (.bid B.acPayload.bid) ∈ o.parts)

variable {hn hash}

theorem prov_iff {S : List (Object p.n)} {B : Beacon p.n} : Prov hn hash ep S B ↔
    (B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
      ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
        B = i.beacon ep.genesisRoot (hash i) B.proposer ∧
        (∀ a ∈ B.fgPayload, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
        (B.acPayload.bid.builder ≠ B.proposer →
          acObj B.acPayload.bid.builder (.bid B.acPayload.bid) ∈ o.parts)) :=
  Iff.rfl

theorem Prov.mono {S S' : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B)
    (hs : S ⊆ S') : Prov hn hash ep S' B := by
  rcases h with h | ⟨o, ho, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨o, hs ho, h⟩

variable (hash) in
/-- The digests `ds` are the hashes of their items. -/
def DigestsOk (ds : List (Item p.n × Nat)) : Prop := ∀ x ∈ ds, x.2 = hash x.1

variable (hn hash) in
/-- The provenance invariant of a node. -/
def TreeFrom (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.fg.tree, Prov hn hash ep L.seen B) ∧ ∀ e ∈ L.pending ++ L.inbox, DigestsOk hash e.2

theorem Prov.cases {S : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B) :
    B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
      ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
        B = i.beacon ep.genesisRoot (hash i) B.proposer := by
  rcases h with h | ⟨o, ho, i, hm, ha, hb, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨o, ho, i, hm, ha, hb⟩

/-- Each attestation in a held block is backed by a signed part of its admitted carrier. -/
theorem Prov.attestation {S : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B)
    {a : FG.Att p.n} (ha : a ∈ B.fgPayload) :
    ∃ o ∈ S, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a) := by
  rcases h with rfl | ⟨o, ho, _, _, _, _, h⟩
  · cases ha
  · exact ⟨o, ho, h.1 a ha⟩

theorem TreeFrom.prov {L : Local ep p} (h : TreeFrom hn hash L) {B : Beacon p.n}
    (hB : B ∈ L.node.fg.tree) : Prov hn hash ep L.seen B := h.1 B hB

theorem TreeFrom.of {L L' : Local ep p} (h : TreeFrom hn hash L)
    (ht : L'.node.fg.tree ⊆ L.node.fg.tree) (hs : L.seen ⊆ L'.seen)
    (hq : ∀ e ∈ L'.pending ++ L'.inbox, e ∈ L.pending ++ L.inbox) : TreeFrom hn hash L' :=
  ⟨fun B hB => (h.1 B (ht hB)).mono hs, fun e he => h.2 e (hq e he)⟩

/-- The tree after `on_block(B)`: the tree before, and `B`. -/
theorem node_onBlock_tree {P : Goldilocks.Params} {A : NodeAC P} (self : Fin P.n)
    (st : NodeState A) (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.fg.tree ⊆ insert B st.fg.tree := by
  intro X hX
  unfold Node.onBlock at hX
  split at hX
  · exact Set.mem_insert_of_mem _ hX
  split at hX
  · exact Set.mem_insert_of_mem _ hX
  rename_i fg' hfg
  change fg'.blocks X.root = some X at hX
  obtain ⟨-, -, -, -, -, -, hb, -, -⟩ := Store.onBlock_fields hfg
  rw [hb] at hX
  by_cases hr : X.root = B.root
  · rw [hr, Function.update_self] at hX
    exact Or.inl (Option.some.inj hX).symm
  · rw [Function.update_of_ne hr] at hX
    exact Or.inr hX

theorem onAttestation_tree {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP)
    (a : FG.Att P.n) : (st.onAttestation a).tree = st.tree := by
  obtain ⟨atts, he⟩ := st.onAttestation_eq a
  rw [he]
  rfl

/-- Every step of the node keeps the provenance of its tree. -/
private theorem treeFrom_inv : DutyInv (ep := ep) (fun _ ds => DigestsOk hash ds)
    (TreeFrom hn hash) where
  pending h e he := h.2 e (List.mem_append_left _ he)
  own s h := by cases s <;> exact h
  step {L _ _} s h := by
    classical
    have sub {pd} (hs : pd ⊆ L.pending) : pd ++ L.inbox ⊆ L.pending ++ L.inbox := fun e he =>
      (List.mem_append.mp he).elim (List.mem_append_left _ <| hs ·) (List.mem_append_right _)
    cases s with
    | defer o ds pd ho _ hpd =>
      refine ⟨h.1, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rcases (hpd e).mp he with he | rfl
        · exact h.2 e (List.mem_append_left _ he)
        · exact ho
      · exact h.2 e (List.mem_append_right _ he)
    | drop e => exact h.of (fun _ hX => hX) (fun _ hx => hx) (sub List.erase_subset)
    | take o ds pd _ _ hpd =>
      exact h.of (fun _ hX => hX) (fun x hx => List.mem_cons_of_mem _ hx) (sub hpd)
    | attestation o a =>
      refine h.of (fun X hX => ?_) (fun _ hx => hx) fun _ he => he
      change X ∈ (L.node.fg.onAttestation _).tree at hX
      erw [onAttestation_tree] at hX
      exact hX
    | block o ds B d ho hds hc =>
      refine ⟨fun X hX => ?_, h.2⟩
      rcases node_onBlock_tree _ _ _ _ hX with hB | hX
      · obtain ⟨i, k, s, dg, hi, ha, hd, rfl, -, hs, -, ⟨_, _, _, _, _, hcar, _⟩, -⟩ := hc
        have hdg : dg = hash i := by
          obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hd
          exact hds (i, dg) (hEq ▸ List.mem_append_right _ List.mem_cons_self)
        subst hB
        refine Or.inr ⟨o, ho, i, hi, ?_, ?_, ?_⟩
        · simpa only [Wire.Item.beacon, hs] using ha
        · rw [hdg]; rfl
        · exact ⟨fun a h => ⟨_, attObj_mem_parts hcar h, rfl, rfl⟩,
            fun hb => bidObj_mem_parts hcar hb⟩
      · exact h.1 X hX
    | _ => exact h

/-! ## Engine steps -/

section Engine

variable {V : Type} [Fintype V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) {hn' : 0 < (pubOf E).n}

theorem digests_ok (o : Object (pubOf E).n) : DigestsOk rho.hash (digests rho.hash o) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rfl

variable [DecidableEq V] in
/-- Every node of the run keeps the provenance invariant. -/
theorem treeFrom_stateBefore (e : Nat) (v : V) :
    TreeFrom hn' rho.hash (rho.stateBefore e v).st := by
  have none {L : Local ep (pubOf E)} (h : TreeFrom hn' rho.hash L) :
      TreeFrom hn' rho.hash {L with pending := [], inbox := []} := ⟨h.1, List.forall_mem_nil _⟩
  refine RunInv.stateBefore (I := TreeFrom hn' rho.hash)
    { treeFrom_inv with
      digests := fun o _ _ => digests_ok rho o
      inbox := fun h e he _ _ => h.2 e (List.mem_append_right _ he)
      drain := fun h => h
      receive_start := fun _ h => h.of (fun _ hX => hX) (fun _ hx => hx)
        fun e he => List.mem_append_left _ (by simpa using he)
      clock := fun _ _ h => h
      deliver := fun o h => ⟨h.1, fun e he => ?_⟩
      restart := fun _ h => none h } ⟨fun B hB => Or.inl ?_, List.forall_mem_nil _⟩ e
  · rcases List.mem_append.mp he with he | he
    · exact h.2 e (List.mem_append_left _ he)
    · rcases List.mem_append.mp he with he | he
      · exact h.2 e (List.mem_append_right _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact digests_ok rho o
  · change (Store.init _).blocks B.root = some B at hB
    simp only [Store.init] at hB
    split at hB
    · exact (Option.some.inj hB).symm
    · cases hB

end Engine

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
