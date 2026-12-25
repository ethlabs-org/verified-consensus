module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked

public section

/-! # A newly seen block item made a block call

A handler that adds a proposer-signed block item object to `seen` passed it through `ingest`'s
item branch with its parent stored. When the object's own checks hold, the parent is consistent
with the item's payload binding, and the digests it was ingested with name the item by `hash`,
the handler either finds the item's block already stored or logs an FG block call on it
(`ItemLogged`). Stored blocks persist through every handler. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

open Classical in
/-- The digests `ds` name `o`'s item, if it is one, by `hash`. -/
def DsFor (hash : Item p.n → Nat) (o : Object p.n) (ds : List (Item p.n × Nat)) : Prop :=
  ∀ i, o.msg = .item i → ds.lookup i = some (hash i)

open Classical in
theorem dsFor_iff (hash : Item p.n → Nat) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    DsFor hash o ds ↔ ∀ i, o.msg = .item i → ds.lookup i = some (hash i) := Iff.rfl

/-- The state-independent checks on the signed item and its exact carried list. -/
def ItemCheck (g : Nat) (o : Object p.n) (i : Item p.n) (key : Fin p.n) (s : Nat)
    (env : Option (Envelope p.n)) : Prop :=
  i.slot = s ∧ i.header.bid.slot = s ∧ EnvelopeFor g i env ∧ o.carried = Wire.carried key i env ∧
    ∀ a ∈ i.atts, a.WellFormed

theorem itemCheck_iff (g : Nat) (o : Object p.n) (i : Item p.n) (key : Fin p.n) (s : Nat)
    (env : Option (Envelope p.n)) : ItemCheck g o i key s env ↔
    i.slot = s ∧ i.header.bid.slot = s ∧ EnvelopeFor g i env ∧ o.carried = Wire.carried key i env ∧
    ∀ a ∈ i.atts, a.WellFormed := Iff.rfl

/-- Stored blocks persist from `L` to `U`, and every item object newly seen in `U`, passing its
checks with a consistent stored parent, has its block stored in `U` or a block call in `log`. -/
def ItemLogged (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop :=
  (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
  ∀ o ∈ U.seen, o ∉ L.seen → ∀ i key s, o.msg = .item i → o.auth = .signed key (.proposer s) →
    ∀ env, ItemCheck ep.genesisRoot o i key s env →
    (∀ P, U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P →
      (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest) ∧
      ∀ e ∈ env, e.Binds P id) →
    (∃ X, U.node.fg.blocks (i.beacon ep.genesisRoot (hash i) key).root = some X) ∨
      ∃ e ∈ log, ∃ acc, e.cut = .fg (.block (i.beacon ep.genesisRoot (hash i) key) acc)

theorem itemLogged_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) : ItemLogged hash L U log ↔
      (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
      ∀ o ∈ U.seen, o ∉ L.seen → ∀ i key s, o.msg = .item i →
        o.auth = .signed key (.proposer s) → ∀ env, ItemCheck ep.genesisRoot o i key s env →
        (∀ P, U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P →
          (i.header.parentPayload = none ∨
            i.header.parentPayload = some P.acPayload.bid.digest) ∧
          ∀ e ∈ env, e.Binds P id) →
        (∃ X, U.node.fg.blocks (i.beacon ep.genesisRoot (hash i) key).root = some X) ∨
          ∃ e ∈ log, ∃ acc, e.cut = .fg (.block (i.beacon ep.genesisRoot (hash i) key) acc) :=
  Iff.rfl

variable {hash : Item p.n → Nat}

theorem ItemLogged.of_eq {L U : Local ep p} (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ)
    (hs : U.seen = L.seen) (log : List (LogEntry (params L))) : ItemLogged hash L U log :=
  ⟨fun ρ _ h => (hb ρ).trans h, fun _ ho hn => absurd (hs ▸ ho) hn⟩

theorem ItemLogged.refl (L : Local ep p) (log : List (LogEntry (params L))) :
    ItemLogged hash L L log := .of_eq (fun _ => rfl) rfl log

theorem ItemLogged.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : ItemLogged hash L M l₁) (h₂ : ItemLogged hash M U l₂) :
    ItemLogged hash L U (l₁ ++ l₂) := by
  refine ⟨fun ρ X h => h₂.1 ρ X (h₁.1 ρ X h), fun o ho hn i key s hm ha env hc hp => ?_⟩
  by_cases hM : o ∈ M.seen
  · rcases h₁.2 o hM hn i key s hm ha env hc (fun P hP => hp P (h₂.1 _ _ hP)) with ⟨X, hX⟩ | h
    · exact Or.inl ⟨X, h₂.1 _ _ hX⟩
    · obtain ⟨e, he, acc, hce⟩ := h
      exact Or.inr ⟨e, List.mem_append_left _ he, acc, hce⟩
  · rcases h₂.2 o ho hM i key s hm ha env hc hp with h | ⟨e, he, acc, hce⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, List.mem_append_right _ he, acc, hce⟩

theorem ItemLogged.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : ItemLogged hash L U l) (hl : l ⊆ l') : ItemLogged hash L U l' := by
  refine ⟨h.1, fun o ho hn i key s hm ha env hc hp => ?_⟩
  rcases h.2 o ho hn i key s hm ha env hc hp with h' | ⟨e, he, acc, hce⟩
  · exact Or.inl h'
  · exact Or.inr ⟨e, hl he, acc, hce⟩

theorem nodeOnBlock_mono {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) (ρ : Nat) (X)
    (hX : st.fg.blocks ρ = some X) : (Goldilocks.Node.onBlock k st t B).1.fg.blocks ρ = some X := by
  rcases node_onBlock_blocks k st t B with h | ⟨hB, h⟩ <;> rw [h]
  · exact hX
  · rw [Function.update_of_ne]
    · exact hX
    · rintro rfl
      exact nomatch hB.symm.trans hX

theorem ingestLog_itemLogged (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : DsFor hash o ds) :
    ItemLogged hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  by_cases hi : ∃ i, o.msg = .item i
  swap
  · -- only `o` can join `seen`, and it is no item
    have new {U : Local ep p} (log : List (LogEntry (params L))) (hs : U.seen = o :: L.seen)
        (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) : ItemLogged hash L U log :=
      ⟨fun ρ _ h => (hb ρ).trans h, fun o' ho hn i _ _ hm =>
        (hi ⟨i, (List.mem_cons.mp (hs ▸ ho)).resolve_right hn ▸ hm⟩).elim⟩
    exact ingestLog_ind (.refl L _) (fun _ _ _ _ _ => .of_eq (fun _ => rfl) rfl _)
      (fun _ _ => new _ rfl fun _ => rfl) (fun _ _ _ _ _ _ => new _ rfl fun _ => rfl)
      (fun _ a _ _ _ _ _ => new _ rfl
        fun ρ => congrFun (Goldilocks.Store.onAttestation_fields L.node.fg a).1 ρ)
      fun _ _ _ ⟨i, _, _, _, hm, _⟩ => (hi ⟨i, hm⟩).elim
  obtain ⟨i, hm⟩ := hi
  have only : ∀ o' ∈ o :: L.seen, o' ∉ L.seen → o' = o :=
    fun o' ho hn => (List.mem_cons.mp ho).resolve_right hn
  unfold ingestLog
  split
  · exact .refl L _
  split
  · exact .refl L _
  split
  · exact .refl L _
  rename_i fut
  split
  · exact .of_eq (fun _ => rfl) rfl _
  rename_i dep
  simp only [hm]
  · split
    · rename_i k s dg hauth hlook
      have hdg : dg = hash i := Option.some.inj (hlook.symm.trans (hds i hm))
      subst hdg
      have hslot : ¬ (params L).toParams.slotOf L.time < i.slot :=
        fun h => fut (Or.inr (Or.inr ⟨i, hm, h⟩))
      split
      · rename_i hcond
        split
        all_goals
          refine ⟨fun ρ X h => nodeOnBlock_mono _ _ _ _ ρ X h, ?_⟩
          intro o' ho hn i' key' s' hm' ha' env _ _
          have ho' := only o' ho hn
          subst ho'
          rw [hm] at hm'
          cases hm'
          rw [hauth] at ha'
          cases ha'
          right
          refine ⟨_, List.mem_map_of_mem (nodeOnBlock_logs _ _ _ _ ?_).choose_spec, _, rfl⟩
          exact hslot
      · rename_i hcond
        refine ⟨fun _ _ h => h, fun o' ho hn i' key' s' hm' ha' env hc hp => ?_⟩
        obtain rfl := only o' ho hn
        rw [hm] at hm'; cases hm'; rw [hauth] at ha'; cases ha'
        left
        obtain ⟨P, hP⟩ : ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P := by
          cases hq : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
          | none =>
            exact absurd ⟨i, k, s, env, hm, hauth, hc.2.2.1, hc.2.2.2.1, by
              rw [hq]; trivial⟩ dep
          | some P => exact ⟨P, rfl⟩
        cases hr : L.node.fg.blocks (i.beacon ep.genesisRoot (hash i) k).root with
        | some X => exact ⟨X, rfl⟩
        | none =>
          exfalso
          obtain ⟨h1, h2, he, hw, hwf⟩ := hc
          obtain ⟨hpp, hb⟩ := hp P hP
          exact hcond ⟨by rw [hr]; rfl, h1, h2, ⟨P, env, hP, hpp, he, hw, hb⟩, hwf⟩
    · rename_i hno
      refine ⟨fun _ _ h => h, fun o' ho hn i' key' s' hm' ha' env _ _ => ?_⟩
      obtain rfl := only o' ho hn
      rw [hm] at hm'; cases hm'
      exact absurd (hds i hm) (fun h => hno key' s' (hash i) ha' h)

/-- Every queued entry's digests name its item by `hash`. -/
def PendDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, DsFor hash e.1 e.2

theorem ItemLogged.step {L M U : Local ep p} {l : List (LogEntry (params L))}
    (h : ItemLogged hash L M l) (hb : ∀ ρ, U.node.fg.blocks ρ = M.node.fg.blocks ρ)
    (hs : U.seen = M.seen) : ItemLogged hash L U l :=
  (h.trans (.of_eq hb hs [])).mono (by simp)

/-- Every inbox entry's digests name the items of its object by `hash`. -/
def InboxDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, DsFor hash x e.2

/-- The duties that handle no object change neither the stored blocks nor `seen`. -/
theorem actLog_own_fields (L : Local ep p) (d : Duty) (h₁ : ∀ t, d ≠ .receive t) (h₂ : d ≠ .retry) :
    (∀ ρ, (actLog L d).1.1.node.fg.blocks ρ = L.node.fg.blocks ρ) ∧
      (actLog L d).1.1.seen = L.seen := by
  classical
  suffices ∀ P : Local ep p → Prop, (∀ U : Local ep p, (∀ ρ, U.node.fg.blocks ρ =
      L.node.fg.blocks ρ) ∧ U.seen = L.seen → P U) → P (actLog L d).1.1 from this _ fun _ h => h
  intro P hP
  cases d with
  | retry => exact absurd rfl h₂
  | receive t => exact absurd rfl (h₁ t)
  | tick t => exact hP _ ⟨fun _ => rfl, rfl⟩
  | release =>
    exact hP _ ⟨fun ρ => congrFun (congrArg (·.fg.blocks) (FGProjection.Calls.release_node L).1) ρ,
      FGProjection.Calls.seen_release _⟩
  | propose s => simp only [actLog]; split <;> exact hP _ ⟨fun _ => rfl, rfl⟩
  | offer s => simp only [actLog, act]; split <;> exact hP _ ⟨fun _ => rfl, rfl⟩
  | attest =>
    simp only [actLog]
    repeat' split
    all_goals exact hP _ ⟨fun _ => rfl, rfl⟩

open Classical in
private theorem ds_inv (hash : Item p.n → Nat) :
    DutyInv (ep := ep) (DsFor hash) fun L => PendDs hash L ∧ InboxDs hash L :=
  .of_queues (records := fun _ _ _ _ _ _ h => h)
    (defer := fun ho _ hpd h =>
      ⟨fun e he => ((hpd e).mp he).elim (h.1 e) fun he => he ▸ ho, h.2⟩)
    (drop := fun _ _ h => ⟨fun e he => h.1 e (List.erase_subset he), h.2⟩)
    (take := fun _ hpd _ h => ⟨fun e he => h.1 e (hpd he), h.2⟩)
    (relay := fun _ _ h => h) (publish := fun _ _ _ h => h) (envelope := fun _ h => h)
    (pending := fun h => h.1)

open Classical in
/-- **Queued digests name their items**, through every handler. -/
theorem dsSteps (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Steps L₀ (DsFor hash) fun L _ => PendDs hash L ∧ InboxDs hash L where
  note _ _ _ _ h := h
  ingest L _ o ds g ho h := ingestLog_state L o ds g ▸ (ds_inv hash).ingest h ho
  release _ _ h := (ds_inv hash).release h
  pop _ _ _ h := ⟨fun e he => h.1 e (List.erase_subset he), h.2⟩
  take _ _ _ h := ⟨h.1, fun e he => by cases he⟩
  drain _ _ h := h
  own L _ d h₁ _ h := actLog_state L d ▸
    (ds_inv hash).act_state (fun _ h => h) h d fun t ht => (h₁ t ht).elim

theorem dsSupplies (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Supplies (L₀ := L₀) (DsFor hash) fun L _ => PendDs hash L ∧ InboxDs hash L :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2⟩

theorem itemSteps (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Steps L₀ (DsFor hash) (ItemLogged hash L₀) where
  note _ _ _ _ h := h.step (fun _ => rfl) rfl
  ingest L _ o ds g ho h := h.trans (ingestLog_itemLogged L o ds g ho)
  release _ _ h := h.step (fun ρ => by rw [(FGProjection.Calls.release_node _).1])
    (FGProjection.Calls.seen_release _)
  pop _ _ _ h := h.step (fun _ => rfl) rfl
  take _ _ _ h := h.step (fun _ => rfl) rfl
  drain _ _ h := h.step (fun _ => rfl) rfl
  own L _ d h₁ h₂ h :=
    have hf := actLog_own_fields L d h₁ h₂
    h.trans (.of_eq hf.1 hf.2 _)

open Classical in
private theorem lookup_map_self {α : Type} (f : α → Nat) :
    ∀ (l : List α) {a : α}, a ∈ l → (l.map fun y => (y, f y)).lookup a = some (f a)
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a == b) = false := by simpa using hab
      rw [this]
      exact lookup_map_self f l ((List.mem_cons.mp h).resolve_left hab)

/-- The engine's digests of an object name the items of all its parts. -/
theorem dsFor_digests (o x : Object p.n) (hx : x ∈ o.parts) :
    DsFor hash x ((o.parts.filterMap Model.Obj.item?).map fun y => (y, hash y)) := by
  classical
  intro i hi
  have hmem : i ∈ o.parts.filterMap Model.Obj.item? := by
    refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
    obtain ⟨a, m, cs⟩ := x
    simp only [Model.Obj.msg] at hi
    subst hi
    rfl
  convert lookup_map_self hash _ hmem

theorem mem_parts_self (o : Object p.n) : o ∈ o.parts := by
  obtain ⟨a, m, cs⟩ := o
  exact List.mem_cons_self

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem digestsOk : DigestsOk ρ (DsFor (p := Model.pubOf E) ρ.hash) :=
  (digestsOk_iff _ _).mpr dsFor_digests

/-- The digests of a newly queued delivery name its items. -/
theorem process_ds {L : Local ep (Model.pubOf E)} (h : PendDs ρ.hash L ∧ InboxDs ρ.hash L)
    (o : (Model.protoOf (epbsFamily ep) E).Object) :
    PendDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process L o (Model.digests ρ.hash o)) ∧
      InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process L o (Model.digests ρ.hash o)) := by
  refine ⟨h.1, fun e he => ?_⟩
  change e ∈ L.inbox ++ ([(o, Model.digests ρ.hash o)] :
    List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) at he
  rcases List.mem_append.mp he with he | he
  · exact h.2 e he
  · obtain rfl := List.mem_singleton.mp he
    exact fun x hx => dsFor_digests o x hx

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Queued entries and the delivery queue carry digests naming their items, at every cut. -/
theorem itemInv_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    PendDs r.2.hash (Reads.atCut r y k) ∧ InboxDs r.2.hash (Reads.atCut r y k) := by
  induction k with
  | zero => exact ⟨fun e he => (by cases he), fun e he => (by cases he)⟩
  | succ k ih =>
    exact (dsSteps r.2.hash _).next_cut (dsSupplies r.2.hash _) (digestsOk r.2) ih
      (fun _ _ => ih) (process_ds r.2 ih)
      fun _ => ⟨fun e he => (by cases he), fun e he => (by cases he)⟩

/-- **A handler-step invariant with its queued digests, from cut to cut.** -/
theorem next_cut_ds {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (h : Steps (Reads.atCut r y k) (DsFor r.2.hash) I) (hI : I (Reads.atCut r y k) [])
    (clock : ∀ t tx, I ((Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k) t tx) [])
    (deliver : ∀ o, I ((Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o
      (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)) [])
    (restart : ∀ t, I (restartLog r.2 (r.2.stateBefore k y) y t).1.st
      (restartLog r.2 (r.2.stateBefore k y) y t).2) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) :=
  have hd := itemInv_atCut r y k
  ((h.and (dsSteps r.2.hash _)).next_cut (dsSupplies r.2.hash _).and (digestsOk r.2) ⟨hI, hd⟩
    (fun t tx => ⟨clock t tx, hd⟩) (fun o => ⟨deliver o, process_ds r.2 hd o⟩)
    fun t => ⟨restart t, fun e he => (by cases he), fun e he => (by cases he)⟩).1

/-- **Each event logs a block call for every proper item object it newly sees**, unless the
item's block is already stored. -/
theorem eventLog_itemLogged (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    ItemLogged r.2.hash (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) :=
  next_cut_ds (itemSteps r.2.hash _) (.refl _ _) (fun _ _ => .of_eq (fun _ => rfl) rfl _)
    (fun _ => .of_eq (fun _ => rfl) rfl _) fun _ => .of_eq (fun _ => rfl) rfl _

end Consensus.EpbsGoldilocks

end
