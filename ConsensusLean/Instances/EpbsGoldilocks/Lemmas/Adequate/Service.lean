module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Truncate

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

theorem ingest_inbox {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).inbox = L.inbox := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.inbox = L.inbox := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

private theorem samples_retry {p : Public} (k : Nat) (L : Family.Local ep p) :
    L.node.ac.observations ⊆ (Family.retry k L).node.ac.observations := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      have h := observations_ingest U e.1 e.2
      apply List.Subset.trans _ (ih _)
      rw [samples_release (Family.ingest U e.1 e.2)]
      exact h

private theorem samples_ingest_release {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds) : L.node.ac.observations ⊆
      (Family.release (Family.ingest L o ds)).node.ac.observations := by
  rw [samples_release]
  exact observations_ingest L o ds

set_option backward.isDefEq.respectTransparency false in
theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let L' := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest L' o ds)
  let R := Family.retry (if L.atTick then 0 else U.pending.length) U
  have h : L.node.ac.observations ⊆ R.node.ac.observations :=
    List.Subset.trans (samples_ingest_release L' o ds) (samples_retry _ U)
  exact h

private theorem proposerKey_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).proposerKey = A.proposerKey := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try rfl) <;> simp only [AC.record] <;> split <;> rfl

private theorem proposerKey_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.proposerKey = A.proposerKey := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [proposerKey_optimistic]
  unfold AC.receive
  rfl

private theorem proposerKey_message {p : Public} (L : Family.Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposerKey = L.node.ac.proposerKey := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  cases m <;> simp only [AC.receive] <;> (first | rfl | split <;> rfl)

private theorem proposerKey_block {p : Public} (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposerKey = L.node.ac.proposerKey := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [proposerKey_tryHead, proposerKey_optimistic]
  split <;> rfl

private theorem proposerKey_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.proposerKey = A.proposerKey := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).proposerKey = A.proposerKey := by
    unfold AC.regular
    dsimp only
    split <;> (try rfl)
    split <;> (try rfl)
    unfold AC.record
    split <;> rfl
  unfold AC.tick
  dsimp only
  split <;> try rfl
  split
  · exact proposerKey_tryHead ..
  split <;> try rfl
  split <;> dsimp only [AC.receive] <;> split <;> first | rfl | exact hr _

private def localProposer {p : Public} (L : Family.Local ep p) : Fin p.n := L.node.ac.proposerKey

set_option backward.isDefEq.respectTransparency false in
private theorem proposerKey_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.ingest L o ds) = localProposer L := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next =>
    split
    · exact proposerKey_message ..
    · rfl
  next => split <;> rfl
  next => rfl
  next =>
    rename_i i _
    split
    next =>
      rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let W : Family.Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        generalize hU :
          Family.publish W (some o) (Goldilocks.Node.onBlock W.key W.node W.time B) = U
        have he : localProposer U = localProposer L := by
          rw [← hU]
          exact proposerKey_block W B
        split <;> exact he
      · rfl
    next => rfl

private theorem proposerKey_release {p : Public} (L : Family.Local ep p) :
    localProposer (Family.release L) = localProposer L := by
  simp only [Family.release]
  split <;> rfl

private theorem proposerKey_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    localProposer (Family.retry k L) = localProposer L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, proposerKey_release, proposerKey_ingest]
      rfl

private theorem proposerKey_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localProposer (Family.process L o ds) = localProposer L := by
  unfold Family.process
  have hr : localProposer (Family.noteProposals L o.parts ds) = localProposer L := rfl
  refine List.foldlRecOn (motive := fun U => localProposer U = localProposer L) _ _ hr ?_
  intro U hu x _
  rwa [proposerKey_retry, proposerKey_release, proposerKey_ingest]

private def ProposerKey {p : Public} (L : Family.Local ep p) : Prop :=
  localProposer L = L.key

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.recordOwn {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    ProposerKey (Family.recordOwn L o ds) := by
  have hr : (Family.recordOwn L o ds).key = L.key :=
    congrArg Prod.fst (Family.recordOwn_key_time L o ds)
  unfold ProposerKey
  rw [hr]
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  let U := Family.retry (if L.atTick then 0 else R.pending.length) R
  have hR : localProposer U = L.key := by
    unfold U
    rw [proposerKey_retry, proposerKey_release, proposerKey_ingest]
    exact h
  simp only [Family.recordOwn]
  exact hR

set_option backward.isDefEq.respectTransparency false in
private theorem ProposerKey.act {p : Public} {L : Family.Local ep p} (h : ProposerKey L)
    (d : Duty) : ProposerKey (Family.act L d).1 := by
  unfold ProposerKey
  have hk : (Family.act L d).1.key = L.key := congrArg Prod.fst (Family.act_key_time L d)
  rw [hk]
  cases d with
  | receive t =>
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change localProposer (L.inbox.foldl f {L with time := t, inbox := []}) = L.key
    exact List.foldlRecOn (motive := fun U => localProposer U = L.key) L.inbox f
      (b := {L with time := t, inbox := []}) (show localProposer L = L.key from h)
      (fun U hU e _ => (proposerKey_process U e.1 e.2).trans hU)
  | release => exact (proposerKey_release L).trans h
  | retry => exact (proposerKey_retry L _).trans h
  | offer s => simp only [Family.act]; split <;> exact h
  | tick t => exact (proposerKey_tick (Family.params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).trans h
  | propose =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.proposerKey =
        L.node.ac.proposerKey := by
      change (AC.proposal (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposerKey = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact hp.trans h
  | attest =>
    by_cases hg : ¬ (Family.params L).toParams.IsPublic L.time
    · simpa only [Family.act, ite_eq_left hg] using (show localProposer L = L.key from h)
    · simp only [Family.act, ite_eq_right hg]
      cases (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact h
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact h

/-- Locally offered bytes agree with the digest of the bid that advertised them. -/
def OfferedDigest {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ x ∈ L.offered, x.2 = x.1.digest

theorem OfferedDigest.lookup {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    {b : Bid p.n} {data : Nat} (hb : L.offered.lookup b = some data) : data = b.digest := by
  obtain ⟨xs, ys, hL, _⟩ := List.lookup_eq_some_iff.mp hb
  exact h (b, data) (hL ▸ List.mem_append_right xs List.mem_cons_self)

theorem offered_ingest {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.ingest L o ds).offered = L.offered := by
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next => split <;> rfl
  next => split <;> rfl
  next => rfl
  next =>
    split
    next =>
      split
      · generalize hU : Family.publish _ _ _ = U
        have he : U.offered = L.offered := by rw [← hU]; rfl
        split <;> exact he
      · rfl
    next => rfl

theorem offered_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).offered = L.offered := by
  simp only [Family.release]
  split <;> rfl

private theorem offered_retry {p : Public} (L : Family.Local ep p) (k : Nat) :
    (Family.retry k L).offered = L.offered := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, offered_release, offered_ingest]

private theorem offered_process {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    (Family.process L o ds).offered = L.offered := by
  unfold Family.process
  have hr : (Family.noteProposals L o.parts ds).offered = L.offered := rfl
  refine List.foldlRecOn (motive := fun (U : Family.Local ep p) => U.offered = L.offered) _ _ hr ?_
  intro U hu x _
  rwa [offered_retry, offered_release, offered_ingest]

theorem OfferedDigest.recordOwn {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (o : Wire.Object p.n) (ds) : OfferedDigest (Family.recordOwn L o ds) := by
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hr : (Family.retry (if L.atTick then 0 else R.pending.length) R).offered = L.offered := by
    rw [offered_retry, offered_release, offered_ingest]
    rfl
  have he : (Family.recordOwn L o ds).offered = L.offered := by
    unfold Family.recordOwn
    dsimp only
    exact hr
  intro x hx
  exact h x (he ▸ hx)

theorem OfferedDigest.act {p : Public} {L : Family.Local ep p} (h : OfferedDigest L)
    (d : Duty) : OfferedDigest (Family.act L d).1 := by
  cases d with
  | receive t =>
    intro x hx
    apply h x
    let f := fun (U : Family.Local ep p) (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      Family.process U e.1 e.2
    change x ∈ (L.inbox.foldl f {L with time := t, inbox := []}).offered at hx
    have he := List.foldlRecOn (motive := fun U : Family.Local ep p => U.offered = L.offered)
      L.inbox f (b := {L with time := t, inbox := []}) rfl
      (fun U hU (e : Wire.Object p.n × List (Wire.Item p.n × Nat)) _ =>
        (offered_process U e.1 e.2).trans hU)
    exact he ▸ hx
  | release => exact fun x hx => h x (offered_release L ▸ hx)
  | retry => exact fun x hx => h x (offered_retry L _ ▸ hx)
  | offer s =>
    simp only [Family.act]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact h x hx
    · exact h
  | tick => exact h
  | propose => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split <;> (try exact h); split <;> (try exact h); split <;> exact h

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ List.Subset.refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · refine List.Subset.trans (ih h) ?_
      simp only [Reads.samples, Reads.atCut]
      cases he : ρ.events[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        have htake : ρ.events.take j = ρ.events.take (j + 1) :=
          (List.take_of_length_le hlen).trans
            (List.take_of_length_le (hlen.trans (Nat.le_succ j))).symm
        exact (congrArg (fun es => (es.foldl ρ.step ρ.initWorld v).st.node.ac.observations)
          htake) ▸
          List.Subset.refl _
      | some e =>
        let Q := fun L : Family.Local ep (pubOf E) =>
          (ρ.stateBefore j v).st.node.ac.observations ⊆ L.node.ac.observations
        rw [ρ.stateBefore_succ he]
        cases e with
        | tick w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant Q _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | deliver w o t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant Q _ _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | restart w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]; exact List.Subset.refl _
          · rw [Run.step, Function.update_of_ne hw]
    · exact (show i = j + 1 by omega) ▸ List.Subset.refl _

end Consensus.EpbsGoldilocks

end
