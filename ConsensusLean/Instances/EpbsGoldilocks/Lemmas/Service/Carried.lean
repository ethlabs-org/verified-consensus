module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

public section

/-! # What a node releases, it has seen or signed

The relay list and the carried lists of queued outbox candidates are drawn from the node's
`seen` list; the carried lists of queued signed forwards are in `seen` or signed by the node
itself (its own AC emissions and its parent block wrappers, which are never marked seen); the
wrapper map holds only the node's own wrappers (`CarriedSeen`). Every handler and every event keeps
this, if a proposal carries only seen objects; `Lemmas/AC/OwnCarriedRun` proves that and concludes
for a valid run. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- `x` is in `L`'s `seen` list or signed by `L`'s key. -/
def Owned (L : Local ep p) (x : Object p.n) : Prop := x ∈ L.seen ∨ x.signer? = some L.key

theorem owned_iff (L : Local ep p) (x : Object p.n) :
    Owned L x ↔ x ∈ L.seen ∨ x.signer? = some L.key := Iff.rfl

/-- The queues of a node carry only objects of its `seen` list, or for signed forwards objects
it signed; its wrapper map holds only its own wrappers. -/
def CarriedSeen (L : Local ep p) : Prop :=
  L.relay ⊆ L.seen ∧ (∀ c ∈ L.outbox, c.2 ⊆ L.seen) ∧
    (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, Owned L x) ∧ ∀ w ∈ L.wrappers, w.2.signer? = some L.key

theorem carriedSeen_iff (L : Local ep p) : CarriedSeen L ↔
    L.relay ⊆ L.seen ∧ (∀ c ∈ L.outbox, c.2 ⊆ L.seen) ∧
      (∀ f ∈ L.forwards, ∀ x ∈ f.2.2, Owned L x) ∧
      ∀ w ∈ L.wrappers, w.2.signer? = some L.key := Iff.rfl

theorem Owned.mono {L U : Local ep p} {x : Object p.n} (h : Owned L x) (hs : L.seen ⊆ U.seen)
    (hk : U.key = L.key) : Owned U x := h.imp (hs ·) (hk ▸ ·)

/-- `publish` keeps `CarriedSeen` when its origin object is in `seen`. -/
theorem carriedSeen_publish {L : Local ep p} (h : CarriedSeen L) (origin : Option (Object p.n))
    (ho : ∀ o ∈ origin, o ∈ L.seen) (r) : CarriedSeen (publish L origin r) := by
  classical
  refine ⟨h.1, List.forall_mem_append.mpr ⟨h.2.1, fun c hc => ?_⟩,
    (publish_closed L origin r (Owned L) (fun _ _ _ => Or.inr rfl)
      (fun w hw => Or.inr (h.2.2.2 w hw)) h.2.2.1 (fun x hx => Or.inl (ho x hx))
      (fun _ _ _ _ => Or.inr rfl)).2, ?_⟩
  · obtain ⟨_ | l, -, hc⟩ := List.mem_flatMap.mp hc
    · cases hc
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact List.nil_subset _
  · cases origin with
    | none => exact h.2.2.2
    | some o =>
      refine List.foldlRecOn (motive := fun W : List (Nat × Object p.n) × List (Forward p.n) =>
        ∀ w ∈ W.1, w.2.signer? = some L.key) _ _ h.2.2.2 fun W hW B _ => ?_
      unfold queueAccepted
      dsimp only
      split
      · exact hW
      · exact List.forall_mem_cons.mpr ⟨rfl, hW⟩

theorem carriedSeen_ingest {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (ingest L o ds) := by
  have hoS : o ∈ o :: L.seen := List.mem_cons_self
  have hs : L.seen ⊆ o :: L.seen := List.subset_cons_self _ _
  have hS (r : Relayed L o) : CarriedSeen {L with seen := o :: L.seen, relay := r} :=
    ⟨fun x hx => (List.mem_cons.mp (r.2 hx)).elim (· ▸ hoS) (hs <| h.1 ·),
      fun c hc _ hx => hs (h.2.1 c hc hx),
      fun f hf x hx => (h.2.2.1 f hf x hx).mono hs rfl, h.2.2.2⟩
  have hp : ∀ x ∈ some o, x ∈ o :: L.seen := fun x hx => Option.mem_some_iff.mp hx ▸ hoS
  exact ingest_ind h (fun _ _ _ _ _ => h) (fun _ => hS)
    (fun _ m _ _ _ r => carriedSeen_publish (hS r) (some o) hp _) (fun _ _ _ _ _ _ r => hS r)
    (fun _ B d _ r c v =>
      have hW := carriedSeen_publish (L := declared {L with seen := o :: L.seen} d)
        (hS ⟨L.relay, List.subset_cons_self _ _⟩) (some o) hp
        (Goldilocks.Node.onBlock L.key (declared L d).node L.time B)
      ⟨(hS r).1, hW.2⟩)

theorem carriedSeen_release {L : Local ep p} (h : CarriedSeen L) : CarriedSeen (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact ⟨h.1, List.forall_mem_append.mpr
      ⟨h.2.1, List.forall_mem_singleton.mpr (List.nil_subset _)⟩, h.2.2⟩

theorem carriedSeen_retry (k : Nat) {L : Local ep p} (h : CarriedSeen L) :
    CarriedSeen (retry k L) :=
  retry_ind (Q := CarriedSeen) (fun _ _ _ h => h) (fun _ o ds h => carriedSeen_ingest h o ds)
    (fun _ => carriedSeen_release) k h

theorem carriedSeen_recordOwn {L : Local ep p} (h : CarriedSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : CarriedSeen (recordOwn L o ds) :=
  Family.recordOwn_ind (carriedSeen_ingest (L := noteProposals L [o] ds) h o ds)
    (fun _ => carriedSeen_release) (fun k _ => carriedSeen_retry k)

/-- A duty keeps `CarriedSeen`, and its candidates carry only objects of the resulting `seen` or
signed by the node, if a proposal carries only seen objects. -/
theorem carriedSeen_act {L : Local ep p} (h : CarriedSeen L) (d : Duty)
    (hc : ∀ s, d = .propose s → ∀ c ∈ (act L d).2, ∀ x ∈ c.2, x ∈ L.seen) :
    CarriedSeen (act L d).1 ∧ ∀ c ∈ (act L d).2, ∀ x ∈ c.2, Owned (act L d).1 x := by
  classical
  have flush {U : Local ep p} (hU : CarriedSeen U) :
      CarriedSeen {U with outbox := [], forwards := []} ∧
        ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, ∀ x ∈ c.2, Owned U x := by
    refine ⟨⟨hU.1, List.forall_mem_nil _, List.forall_mem_nil _, hU.2.2.2⟩,
      List.forall_mem_append.mpr ⟨fun c hc x hx => Or.inl (hU.2.1 c hc hx),
        List.forall_mem_map.mpr fun f hf x hx => hU.2.2.1 f hf x ?_⟩⟩
    rwa [Family.forwardCandidate_carried] at hx
  cases d with
  | retry => exact flush (carriedSeen_retry _ h)
  | receive t =>
    exact flush (List.foldlRecOn (motive := CarriedSeen) L.inbox _ h fun _ hU e _ =>
      process_ind (Q := CarriedSeen) (fun _ _ _ h => h) (fun _ _ _ h => h)
        (fun _ o ds h => carriedSeen_ingest h o ds) (fun _ => carriedSeen_release) hU e.1 e.2)
  | tick t => exact flush (carriedSeen_publish h none (fun _ h => by cases h) _)
  | release => exact flush (carriedSeen_release h)
  | propose s =>
    refine ⟨?_, fun c hc' x hx => Or.inl (FGProjection.Calls.seen_act L _ (hc s rfl c hc' x hx))⟩
    unfold act
    dsimp only
    split <;> exact h
  | offer | attest =>
    unfold act
    dsimp only
    repeat' split
    all_goals exact ⟨h, by simp⟩

end Local

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

/-- Engine-level invariant step: the node keeps `CarriedSeen`, and what it released carries only
objects of its final `seen` or signed by it. -/
def CarriedStep (nd : CallLog.EngineNode ep E)
    (rel : List (Model.protoOf (epbsFamily ep) E).Object) : Prop :=
  CarriedSeen nd.st ∧ ∀ O ∈ rel, ∀ x ∈ O.carried, Owned nd.st x

theorem carriedStep_iff (nd : CallLog.EngineNode ep E)
    (rel : List (Model.protoOf (epbsFamily ep) E).Object) : CarriedStep nd rel ↔
    CarriedSeen nd.st ∧ ∀ O ∈ rel, ∀ x ∈ O.carried, Owned nd.st x := Iff.rfl

theorem releaseAll_key (k) (nd : CallLog.EngineNode ep E) (cs) :
    (Model.releaseAll _ ρ.hash k nd cs).1.st.key = nd.st.key :=
  Model.releaseAll_invariant (P := Model.protoOf (epbsFamily ep) E)
    (fun L : Local ep (Model.pubOf E) => L.key = nd.st.key) _ _ _ _
    (fun L o ds _ h => (congrArg Prod.fst (recordOwn_key_time L o ds)).trans h) rfl

theorem runDuties_key (y : V) (nd : CallLog.EngineNode ep E)
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty) :
    (ρ.runDuties y nd ds).1.st.key = nd.st.key :=
  ρ.runDuties_invariant (fun L : Local ep (Model.pubOf E) => L.key = nd.st.key) y ds nd
    (fun L d _ h => (congrArg Prod.fst (act_key_time L d)).trans h)
    (fun L o ds _ h => (congrArg Prod.fst (recordOwn_key_time L o ds)).trans h) rfl

theorem dutyStep_key (y : V) (nd : CallLog.EngineNode ep E) (d : Duty) :
    (ρ.dutyStep y nd d).1.st.key = nd.st.key := runDuties_key ρ y nd [d]

/-- Releasing the candidates `cs` after `R`. -/
theorem releaseAll_carried (k) {nd : CallLog.EngineNode ep E} {R} (cs)
    (h : CarriedStep nd (R ++ cs)) : CarriedStep (Model.releaseAll _ ρ.hash k nd cs).1
      (R ++ (Model.releaseAll _ ρ.hash k nd cs).2) := by
  have h' := Model.releaseAll_invariant (P := Model.protoOf (epbsFamily ep) E)
    (fun L => CarriedSeen L ∧ ∀ O ∈ R ++ cs, ∀ x ∈ O.carried, Owned L x) ρ.hash k nd cs
    (fun L c ds _ h => ⟨carriedSeen_recordOwn h.1 c ds, fun O hO x hx => (h.2 O hO x hx).mono
      (FGProjection.Calls.seen_recordOwn L c ds) (congrArg Prod.fst (recordOwn_key_time L c ds))⟩) h
  exact ⟨h'.1, fun O hO => h'.2 O (List.mem_append.mpr ((List.mem_append.mp hO).imp_right
    (Model.releaseAll_subset _ _ _ _ O)))⟩

/-- Running the duties `ds` after releasing `R`. -/
theorem runDuties_carried (y : V) {nd : CallLog.EngineNode ep E} {R}
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty) (h : CarriedStep nd R)
    (hp : ∀ ds₁ s ds₂, ds = ds₁ ++ .propose s :: ds₂ →
      ∀ c ∈ (act (ρ.runDuties y nd ds₁).1.st (.propose s)).2, ∀ x ∈ c.2,
        x ∈ (ρ.runDuties y nd ds₁).1.st.seen) :
    CarriedStep (ρ.runDuties y nd ds).1 (R ++ (ρ.runDuties y nd ds).2) := by
  induction ds generalizing nd R with
  | nil => exact (List.append_nil R).symm ▸ h
  | cons d ds ih =>
    simp only [Model.Run.runDuties_cons, ← List.append_assoc]
    refine ih ?_ fun ds₁ s ds₂ he => by
      simpa only [Model.Run.runDuties_cons] using hp (d :: ds₁) s ds₂ (congrArg _ he)
    rw [Model.Run.dutyStep_eq]
    split
    · obtain ⟨ha, hc⟩ := carriedSeen_act h.1 d fun s hs => by
        subst hs
        exact hp [] s ds rfl
      refine releaseAll_carried ρ _ _ ⟨ha, List.forall_mem_append.mpr
        ⟨fun O hO x hx => (h.2 O hO x hx).mono (FGProjection.Calls.seen_act nd.st d)
          (congrArg Prod.fst (act_key_time nd.st d)), fun c hc' => ?_⟩⟩
      obtain ⟨m, cs, hm, -, -, rfl⟩ := ρ.mem_signedCandidate_msgs.mp hc'
      exact hc (m, cs) hm
    · exact (List.append_nil R).symm ▸ h

/-- The gossip after releasing `R`. -/
theorem gossip_carried (k) {nd : CallLog.EngineNode ep E} {R} (t : Time) (h : CarriedStep nd R) :
    CarriedStep (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).1
      (R ++ (Model.releaseAll _ ρ.hash k nd (Model.gossipCandidates _ nd.st t)).2) := by
  refine releaseAll_carried ρ k _ ⟨h.1, List.forall_mem_append.mpr ⟨h.2, fun c hc x hx => ?_⟩⟩
  obtain ⟨mc, hmc, rfl⟩ := Model.mem_gossipCandidates.mp hc
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    exact Or.inl (h.1.1 hx)

theorem tick_carried (nd : CallLog.EngineNode ep E) (y : V) (t : Time) (h : CarriedSeen nd.st)
    (hp : ∀ ds₁ s ds₂, (Model.protoOf (epbsFamily ep) E).duties t = ds₁ ++ .propose s :: ds₂ →
      let U := (ρ.runDuties y ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
        (Model.mempool ρ.inbox y t), nd.seen⟩ ds₁).1.st
      ∀ c ∈ (act U (.propose s)).2, ∀ x ∈ c.2, x ∈ U.seen) :
    CarriedStep (ρ.tick nd y t).1 (ρ.tick nd y t).2 := by
  have hc : CarriedStep ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t), nd.seen⟩ [] := ⟨⟨List.nil_subset _, h.2⟩, List.forall_mem_nil _⟩
  cases hw : E.awake y t
  · rwa [ρ.tick_of_asleep nd y t hw]
  · rw [ρ.tick_of_awake nd y t hw]
    exact gossip_carried ρ _ t (runDuties_carried ρ y _ hc hp)

theorem deliver_carried (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : CarriedSeen nd.st) : CarriedStep (ρ.deliver nd y o t).1 (ρ.deliver nd y o t).2 := by
  have hc : CarriedStep ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o), nd.seen ++ [o]⟩ [] :=
    ⟨⟨List.nil_subset _, h.2⟩, List.forall_mem_nil _⟩
  refine gossip_carried ρ _ t (runDuties_carried ρ y _ hc fun ds₁ s ds₂ he => ?_)
  have hm : .propose s ∈ (Model.protoOf (epbsFamily ep) E).deliverDuties t :=
    he ▸ List.mem_append_right _ List.mem_cons_self
  change _ ∈ [Duty.receive t, .release] at hm
  simp at hm

end Engine

end Consensus.EpbsGoldilocks

end
