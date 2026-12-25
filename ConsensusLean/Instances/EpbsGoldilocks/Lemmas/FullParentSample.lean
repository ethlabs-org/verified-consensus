module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # A FULL binding in the FG store carries its parent's payload

A node admits a block that binds its parent FULL only when it is ready for the parent's payload
(`Admits`), its store keeps the blocks, and envelopes and payload stamps only grow. So every block
of every node binds its parent FULL only when that node has the parent's payload ready
(`run_fullParentsReady`). A FULL entry below the tip of a refined path is such a parent
(`full_on_path`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Local

variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- The FG store is keyed by root, and each held block binding its parent FULL has its parent held,
with the parent's payload ready (a held binding envelope and its payload stamp) in the AC state. -/
def FullParentsReady (st : NodeSt ep p hn) : Prop :=
  (∀ r D, st.fg.blocks r = some D → D.root = r) ∧
  ∀ r D, st.fg.blocks r = some D → D.parent = none ∨ ∃ Q,
    st.fg.blocks Q.root = some Q ∧ D.parent = some Q.root ∧
    (D.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q st.ac.holds st.ac.sampled id)

namespace FullParentsReady

variable {st st' : NodeSt ep p hn}

/-- Admission of a held FULL-binding child needs its held parent's payload ready. -/
theorem ready_of_binding (h : FullParentsReady st) {B C : Beacon p.n}
    (hB : st.fg.blocks B.root = some B) (hC : st.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) : ReadyPayload B st.ac.holds st.ac.sampled id := by
  rcases h.2 _ _ hC with hn | ⟨D, hD, hp, hs⟩
  · exact (Option.some_ne_none _ (hbind.1.symm.trans hn)).elim
  have hr := Option.some.inj (hp.symm.trans hbind.1)
  rw [hr] at hD
  obtain rfl := Option.some.inj (hD.symm.trans hB)
  exact hs hbind.2.2

private theorem keep (h : FullParentsReady st) (hb : st'.fg.blocks = st.fg.blocks)
    (hr : ∀ Q : Beacon p.n, ReadyPayload Q st.ac.holds st.ac.sampled id →
      ReadyPayload Q st'.ac.holds st'.ac.sampled id) : FullParentsReady st' := by
  refine ⟨fun r D hD => h.1 r D (hb ▸ hD), fun r D hD => ?_⟩
  rcases h.2 r D (hb ▸ hD) with hn | ⟨Q, hQ, hp, hs⟩
  · exact Or.inl hn
  · exact Or.inr ⟨Q, hb ▸ hQ, hp, fun he => hr Q (hs he)⟩

private theorem add (h : FullParentsReady st) {B : Beacon p.n} (hB : Admits st B)
    (hb : st'.fg.blocks = Function.update st.fg.blocks B.root (some B))
    (hr : ∀ Q : Beacon p.n, ReadyPayload Q st.ac.holds st.ac.sampled id →
      ReadyPayload Q st'.ac.holds st'.ac.sampled id) : FullParentsReady st' := by
  have old {r : Nat} {D} (hD : st.fg.blocks r = some D) : st'.fg.blocks r = some D := by
    rw [hb, Function.update_of_ne, hD]
    rintro rfl
    rw [hB.fresh] at hD
    cases hD
  have new {r : Nat} {D} (hD : st'.fg.blocks r = some D) :
      r = B.root ∧ D = B ∨ st.fg.blocks r = some D := by
    rw [hb] at hD
    by_cases h : r = B.root
    · subst h
      rw [Function.update_self] at hD
      exact Or.inl ⟨rfl, (Option.some.inj hD).symm⟩
    · exact Or.inr (by rwa [Function.update_of_ne h] at hD)
  obtain ⟨ρ, P, hρ, hP, -, hs⟩ := hB.parent
  obtain rfl := h.1 _ _ hP
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    exacts [rfl, h.1 r D hD]
  · rcases new hD with ⟨rfl, rfl⟩ | hD
    · exact Or.inr ⟨P, old hP, hρ, fun he => hr P (hs he)⟩
    · rcases h.2 r D hD with hn | ⟨Q, hQ, hp, hs⟩
      · exact Or.inl hn
      · exact Or.inr ⟨Q, old hQ, hp, fun he => hr Q (hs he)⟩

/-- Every step of a node keeps `FullParentsReady`. -/
theorem inv (k : Fin p.n) : NodeInv (hn := hn) (ep := ep) k FullParentsReady := fun _ _ hs h =>
  hs.blocks.elim (h.keep · fun _ => hs.ready) fun ⟨_, hB, hb⟩ => h.add hB hb fun _ => hs.ready

theorem init (k : Fin p.n) (own : Role → Bool) :
    FullParentsReady (hn := hn) (Family.init ep p k own).node := by
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩ <;>
  · change (if r = ep.genesisRoot then some _ else none) = some D at hD
    split at hD
    · cases hD
      first | exact (by assumption : r = ep.genesisRoot).symm | exact Or.inl rfl
    · cases hD

end FullParentsReady

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- **Every node at every cut binds a held parent FULL only with the parent's payload ready.** -/
theorem run_fullParentsReady (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FullParentsReady (hn := Nat.zero_lt_of_lt (ρ.ownKey v).isLt) (ρ.stateBefore i v).st.node :=
  (FullParentsReady.inv _).stateBefore (fun own => .init _ own) i

variable {r : (epbsSystem ep V).Run} {i : Nat} {B C : Beacon (Fintype.card V)}

/-- Every FULL ancestor, in the proposer's frame, of an honest proposal's parent had its payload
ready at the proposer: either the walk chose the FULL status itself, which needs a ready payload,
or a held block binds it FULL, which the store admitted only with its payload ready. -/
theorem proposed_full_ancestor_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hext : Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, hparent, hheader, hobs, htrans⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB hext
  have unique := erased_frame_root_unique L
  have hInv : FullParentsReady (hn := Nat.zero_lt_of_lt L.key.isLt) L.node :=
    (FullParentsReady.inv _).reach htrans (run_fullParentsReady r.2 i _)
  suffices h : ReadyPayload B L.node.ac.holds L.node.ac.sampled id from
    ready_mono hobs.2 hobs.1 h
  rcases hext.cases_head with heq | ⟨c, hedge, -⟩
  · -- The parent node itself is `(B, FULL)`: the walk chose FULL inside its domain.
    have hroot := congrArg Node.root heq
    have hstat := congrArg Node.status heq
    dsimp only at hroot hstat
    have hsome : C.acPayload.parentPayload.isSome := by
      by_contra hn
      rw [ite_eq_right hn] at hstat
      cases hstat
    rw [hheader] at hsome
    have hs : (AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (4 * r.1.ΔAC * C.slot) true).2.1.status =
          .full := by
      by_contra hn
      rw [ite_eq_right hn] at hsome
      cases hsome
    obtain ⟨X, hX, hXr, hrest⟩ := proposal_full_in_domain _ _ _ _ hs
    have hready := (hrest.resolve_left (by rw [hs]; exact Status.noConfusion)).1 hs
    have hhead := AC.beacon_eq_of_mem unique hX.1 hXr
    have hXB : X = B := by
      refine unique X hX.1 B hB ?_
      rw [hroot, hparent]
      exact (congrArg Goldilocks.Block.root hhead).symm
    subst hXB
    exact hready
  · -- A held block binds `B` FULL: the store admitted it with a sample of `B`'s payload.
    obtain ⟨B', hB', hBr, hcase⟩ := hedge
    have hBB : B' = B := unique B' hB' B hB hBr
    subst hBB
    rcases hcase with ⟨hn, -⟩ | ⟨-, D, hD, -, hbind⟩
    · cases hn
    obtain ⟨D0, ⟨hD0, -⟩, rfl⟩ := hD
    obtain ⟨B0, ⟨hB0, -⟩, rfl⟩ := hB'
    exact hInv.ready_of_binding (B := B0) (C := D0) hB0 hD0 hbind

end Run

/-- A FULL entry of a refined path is its tip, or a child on the retained chain binds it FULL. -/
theorem full_on_path {n : Nat} {blocks : List (Beacon n)} {tip : Node} {B : Beacon n}
    (unique : ∀ D ∈ blocks, ∀ C ∈ blocks, D.root = C.root → D = C)
    (h : (B, .full) ∈ refinedPath blocks tip) :
    B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ C ∈ blocks, ChildBinds B C .full) := by
  classical
  unfold refinedPath at h
  generalize blocks.length = k at h
  induction k generalizing tip with
  | zero => simp [refinedPath.collect] at h
  | succ k ih =>
    simp only [refinedPath.collect] at h
    split at h
    · simp at h
    rename_i C hC
    have last (he : (B, Status.full) = (C, tip.status)) :
        B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ D ∈ blocks, ChildBinds B D .full) := by
      obtain ⟨rfl, hs⟩ := Prod.mk.inj he
      have hr : B.root = tip.root := by simpa using List.find?_some hC
      refine ⟨List.mem_of_find?_eq_some hC, Or.inl ?_⟩
      cases tip
      exact Node.mk.injEq .. |>.mpr ⟨hr.symm, hs.symm⟩
    cases hp : C.parent with
    | none =>
      simp only [hp, Option.bind_none, List.nil_append, List.mem_singleton] at h
      exact last h
    | some p =>
      simp only [hp, Option.bind_some] at h
      split at h
      · simp only [List.nil_append, List.mem_singleton] at h
        exact last h
      rename_i D hD
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hB, he | hbind⟩ := ih h
        · have hm := List.mem_of_find?_eq_some hD
          have hr : D.root = B.root := congrArg Node.root he
          obtain rfl := unique D hm B hB hr
          have htest := List.find?_some hD
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
          have hs := congrArg Node.status he
          change (if _ then Status.full else Status.empty) = Status.full at hs
          split at hs
          · exact ⟨hB, Or.inr ⟨C, List.mem_of_find?_eq_some hC,
              hp.trans (congrArg some htest.1.symm), htest.2, by assumption⟩⟩
          · cases hs
        · exact ⟨hB, Or.inr hbind⟩
      · exact last h

end Consensus.EpbsGoldilocks

end
