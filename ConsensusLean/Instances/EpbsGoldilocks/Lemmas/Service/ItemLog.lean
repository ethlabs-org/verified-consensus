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
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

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

theorem ItemLogged.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : ItemLogged hash L a.1 a.2)
    (hb : ItemLogged hash L b.1 b.2) :
    ItemLogged hash L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

private theorem onBlock_blocks_mono {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (ρ : Nat) (X) (hX : st.blocks ρ = some X) :
    st'.blocks ρ = some X := by
  obtain ⟨pr, σ', -, hnew, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let ins : Goldilocks.Store P ACP := { st with
    blocks := Function.update st.blocks B.root (some B),
    σ := Function.update st.σ B.root σ' }
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ') B.fgPayload
  change ((ins.updateFinality σ').addAtts B.fgPayload).blocks ρ = _
  rw [he]
  change (ins.updateFinality σ').blocks ρ = _
  rw [(Goldilocks.Store.updateFinality_spec ins σ').1]
  change Function.update st.blocks B.root (some B) ρ = _
  have hρ : ρ ≠ B.root := by rintro rfl; rw [hnew] at hX; cases hX
  simp [hρ, hX]

theorem nodeOnBlock_mono {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) (ρ : Nat) (X)
    (hX : st.fg.blocks ρ = some X) : (Goldilocks.Node.onBlock k st t B).1.fg.blocks ρ = some X := by
  unfold Goldilocks.Node.onBlock
  split
  · exact hX
  split
  · exact hX
  · rename_i fg' hfg
    exact onBlock_blocks_mono hfg ρ X hX

private theorem nodeOnBlock_logs {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n)
    (hs : ¬ sp.toParams.slotOf t < B.slot) :
    ∃ acc, Goldilocks.Cut.fg (.block B acc) ∈ (Goldilocks.Node.onBlock k st t B).2 := by
  unfold Goldilocks.Node.onBlock
  simp only [hs, ↓reduceIte]
  split
  · exact ⟨false, List.mem_singleton_self _⟩
  · exact ⟨true, List.mem_cons_self⟩

theorem ingestLog_itemLogged (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : DsFor hash o ds) :
    ItemLogged hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  -- only `o` can join `seen`, so a newly seen item is `o`'s
  have only : ∀ {U : Local ep p}, U.seen = o :: L.seen → ∀ o' ∈ U.seen, o' ∉ L.seen → o' = o :=
    fun hU o' ho hn => by rw [hU] at ho; exact (List.mem_cons.mp ho).resolve_right hn
  have notItem : ∀ {U : Local ep p}, U.seen = o :: L.seen → (∀ i, o.msg ≠ .item i) →
      (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) →
      ∀ (log : List (LogEntry (params L))), ItemLogged hash L U log :=
    fun hU hi hb log => ⟨hb, fun o' ho hn i _ _ hm => by
      obtain rfl := only hU o' ho hn
      exact absurd hm (hi i)⟩
  unfold ingestLog
  by_cases fwd : Forwarding o
  · simp only [fwd, ite_true]; exact ItemLogged.refl L _
  by_cases seen : o ∈ L.seen
  · simp only [fwd, seen, ite_true, ite_false]; exact ItemLogged.refl L _
  by_cases fut : futureSlot L o
  · simp only [fwd, seen, fut, ite_true, ite_false]; exact ItemLogged.refl L _
  by_cases dep : missingDependency L o
  · simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact ItemLogged.of_eq (fun _ => rfl) rfl _
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m hm
    split
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
  · rename_i a hm
    split
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) (fun ρ X h => ?_) _
      · rfl
      change (L.node.fg.onAttestation a).blocks ρ = some X
      rw [(Goldilocks.Store.onAttestation_fields L.node.fg a).1]
      exact h
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
  · rename_i b hb hm
    refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
    · rfl
    · exact fun _ _ h => h
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      have hdg : dg = hash i := Option.some.inj (hlook.symm.trans (hds i hm))
      subst hdg
      have hslot : ¬ (params L).toParams.slotOf L.time < i.slot :=
        fun h => fut (Or.inr (Or.inr ⟨i, hm, h⟩))
      split
      · rename_i hcond
        refine ItemLogged.ite ?_ ?_
        all_goals
          refine ⟨fun ρ X h => nodeOnBlock_mono _ _ _ _ ρ X h, ?_⟩
          intro o' ho hn i' key' s' hm' ha' env _ _
          have ho' := only rfl o' ho hn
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
        obtain rfl := only rfl o' ho hn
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
      obtain rfl := only rfl o' ho hn
      rw [hm] at hm'; cases hm'
      exact absurd (hds i hm) (fun h => hno key' s' (hash i) ha' h)

/-- Every queued entry's digests name its item by `hash`. -/
def PendDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, DsFor hash e.1 e.2

theorem PendDs.of_sub {L U : Local ep p} (h : PendDs hash L) (hq : U.pending ⊆ L.pending) :
    PendDs hash U := fun e he => h e (hq he)

theorem PendDs.ingest {L : Local ep p} (h : PendDs hash L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (hds : DsFor hash o ds) : PendDs hash (Family.ingest L o ds) := by
  classical
  by_cases hm : missingDependency L o
  · by_cases hw : Forwarding o
    · unfold Family.ingest; simp only [hw, ite_true]; exact h
    by_cases hs : o ∈ L.seen
    · unfold Family.ingest; simp only [hw, hs, ite_true, ite_false]; exact h
    by_cases hf : futureSlot L o
    · unfold Family.ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact h
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro e he
    change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) at he
    split at he
    · exact h e he
    · rcases List.mem_append.mp he with he | he
      · exact h e he
      · obtain rfl := List.mem_singleton.mp he
        exact hds
  · exact h.of_sub (by rw [ingest_pending_of_not_missing L ds hm])

theorem PendDs.release {L : Local ep p} (h : PendDs hash L) : PendDs hash (Family.release L) :=
  h.of_sub (by rw [release_pending])

theorem ItemLogged.step {L M U : Local ep p} {l : List (LogEntry (params L))}
    (h : ItemLogged hash L M l) (hb : ∀ ρ, U.node.fg.blocks ρ = M.node.fg.blocks ρ)
    (hs : U.seen = M.seen) : ItemLogged hash L U l :=
  (h.trans (.of_eq hb hs [])).mono (by simp)

/-- Every inbox entry's digests name the items of its object by `hash`. -/
def InboxDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, DsFor hash x e.2

theorem InboxDs.of_inbox {L U : Local ep p} (h : InboxDs hash L) (hi : U.inbox = L.inbox) :
    InboxDs hash U := fun e he => h e (hi ▸ he)

/-- The duties that handle no object change neither the stored blocks, nor `seen`, nor the two
queues. -/
theorem actLog_own_fields (L : Local ep p) (d : Duty) (h₁ : ∀ t, d ≠ .receive t) (h₂ : d ≠ .retry) :
    let U := (actLog L d).1.1
    (∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) ∧ U.seen = L.seen ∧ U.pending = L.pending ∧
      U.inbox = L.inbox := by
  classical
  suffices ∀ P : Local ep p → Prop, (∀ U : Local ep p, (∀ ρ, U.node.fg.blocks ρ =
      L.node.fg.blocks ρ) ∧ U.seen = L.seen ∧ U.pending = L.pending ∧ U.inbox = L.inbox → P U) →
      P (actLog L d).1.1 from this _ fun _ h => h
  intro P hP
  cases d with
  | retry => exact absurd rfl h₂
  | receive t => exact absurd rfl (h₁ t)
  | tick t => exact hP _ ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | release =>
    exact hP _ ⟨fun ρ => congrFun (congrArg (·.fg.blocks) (FGProjection.Calls.release_node L).1) ρ,
      release_seen _, release_pending _,
      (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_release L)).2.1⟩
  | propose s => simp only [actLog]; split <;> exact hP _ ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | offer s => simp only [actLog, act]; split <;> exact hP _ ⟨fun _ => rfl, rfl, rfl, rfl⟩
  | attest =>
    simp only [actLog]
    repeat' split
    all_goals exact hP _ ⟨fun _ => rfl, rfl, rfl, rfl⟩

open Classical in
/-- **Queued digests name their items**, through every handler. -/
theorem dsSteps (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Steps L₀ (DsFor hash) fun L _ => PendDs hash L ∧ InboxDs hash L where
  note _ _ _ _ h := h
  ingest L _ o ds _ ho h := by
    rw [ingestLog_state]
    exact ⟨h.1.ingest ho, h.2.of_inbox
      (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_ingest L o ds)).2.1⟩
  release L _ h := ⟨h.1.release, h.2.of_inbox
    (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_release L)).2.1⟩
  pop _ _ _ h := ⟨h.1.of_sub List.erase_subset, h.2⟩
  take _ _ _ h := ⟨h.1, fun e he => by cases he⟩
  drain _ _ h := h
  own L _ d h₁ h₂ h :=
    have hf := actLog_own_fields L d h₁ h₂
    ⟨h.1.of_sub (hf.2.2.1 ▸ List.Subset.refl _), h.2.of_inbox hf.2.2.2⟩

theorem dsSupplies (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Supplies (L₀ := L₀) (DsFor hash) fun L _ => PendDs hash L ∧ InboxDs hash L :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2⟩

theorem itemSteps (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Steps L₀ (DsFor hash) (ItemLogged hash L₀) where
  note _ _ _ _ h := h.step (fun _ => rfl) rfl
  ingest L _ o ds g ho h := h.trans (ingestLog_itemLogged L o ds g ho)
  release _ _ h := h.step (fun ρ => by rw [(FGProjection.Calls.release_node _).1]) (release_seen _)
  pop _ _ _ h := h.step (fun _ => rfl) rfl
  take _ _ _ h := h.step (fun _ => rfl) rfl
  drain _ _ h := h.step (fun _ => rfl) rfl
  own L _ d h₁ h₂ h :=
    have hf := actLog_own_fields L d h₁ h₂
    h.trans (.of_eq hf.1 hf.2.1 _)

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

theorem recordOwn_inbox (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.recordOwn L o ds).inbox = L.inbox :=
  (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_recordOwn L o ds)).2.1

theorem act_inbox (L : Local ep p) (d : Duty) :
    (Family.act L d).1.inbox = L.inbox ∨ (Family.act L d).1.inbox = [] := by
  cases d with
  | receive t => exact Or.inr (FGProjection.Calls.act_receive L t).2.1
  | _ => exact Or.inl (FGProjection.Calls.keeps_iff.mp
      (FGProjection.Calls.keeps_act L (fun t h => by cases h))).2.1

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem digestsOk : DigestsOk ρ (DsFor (p := Model.pubOf E) ρ.hash) :=
  (digestsOk_iff _ _).mpr dsFor_digests

theorem releaseAll_inbox (k) (nd : EngineNode ep E) (cs) :
    (Model.releaseAll _ ρ.hash k nd cs).1.st.inbox = nd.st.inbox := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact (ih _).trans (recordOwn_inbox nd.st c _)
    · exact ih nd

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
