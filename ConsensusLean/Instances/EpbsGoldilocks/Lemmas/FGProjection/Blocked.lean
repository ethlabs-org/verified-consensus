module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # No second admission of a seen own proposal

`Blocked ok y s L`: every object with `ok` that is an item signed by `y` as proposer of slot
`s` is in the node's `seen`. While a node holds only objects with `ok` parts and `Blocked` holds,
none of its FG calls is a block call on a beacon of proposer `y` and slot `s` (`NoOwn`): such a
call admits an unseen item signed by `y` for `s`. `seen` only grows, so `Blocked` is kept. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Wire CallLog Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} {ok : Object p.n → Prop} {y : Fin p.n} {s : Nat}

/-- Every `ok` item signed by `y` as proposer of `s` is seen. -/
def Blocked (ok : Object p.n → Prop) (y : Fin p.n) (s : Nat) (L : Local ep p) : Prop :=
  ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) → w ∈ L.seen

/-- No call is a block call on a beacon of proposer `y` and slot `s`. -/
def NoOwn {P : Goldilocks.Params} {ACP : Type} (y : Fin P.n) (s : Nat)
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ B acc, FGLabel.block B acc ∈ ℓs → ¬ (B.proposer = y ∧ B.slot = s)

theorem blocked_iff {L : Local ep p} : Blocked ok y s L ↔
    ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) → w ∈ L.seen := Iff.rfl

theorem noOwn_iff {P : Goldilocks.Params} {ACP : Type} {y : Fin P.n} {ℓs : List (FGLabel P ACP)} :
    NoOwn y s ℓs ↔ ∀ B acc, FGLabel.block B acc ∈ ℓs → ¬ (B.proposer = y ∧ B.slot = s) :=
  Iff.rfl

theorem Blocked.of {L U : Local ep p} (h : Blocked ok y s L) (hs : L.seen ⊆ U.seen) :
    Blocked ok y s U := fun w hw i hm ha => hs (h w hw i hm ha)

/-! ## `seen` only grows -/

/-- Every step of the node keeps what is seen. -/
private theorem seen_inv (S : List (Object p.n)) :
    DutyInv (ep := ep) (p := p) AnyObj fun U => S ⊆ U.seen :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h)
    (fun _ _ _ h => List.subset_cons_of_subset _ h) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ h => h) fun _ _ _ => trivial

theorem seen_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (ingest L o ds).seen := (seen_inv _).ingest (List.Subset.refl _) trivial

theorem seen_release (L : Local ep p) : (release L).seen = L.seen := by
  unfold Family.release
  dsimp only
  split <;> rfl

theorem seen_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    L.seen ⊆ (recordOwn L o ds).seen := (seen_inv _).recordAny (List.Subset.refl _)

theorem seen_act (L : Local ep p) (d : Duty) : L.seen ⊆ (act L d).1.seen :=
  (seen_inv _).act_state (fun _ h => h) (List.Subset.refl _) d
    fun _ _ => ⟨List.Subset.refl _, fun _ _ _ _ => trivial⟩

/-- An admitted object, not a forwarding wrapper, neither of a future slot nor deferred, is seen
afterwards. -/
theorem mem_seen_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (hw : ¬ Forwarding o) (hf : ¬ futureSlot L o) (hm : ¬ missingDependency L o) :
    o ∈ (ingest L o ds).seen :=
  have hU : o ∈ o :: L.seen := List.mem_cons_self
  ingestLog_state L o ds .restart ▸ ingestLog_cases (Q := fun U _ => o ∈ U.seen)
    (fun h => h.elim (absurd · hw) (·.elim id (absurd · hf))) (fun _ h => absurd h hm)
    (fun _ _ => hU) (fun _ _ _ _ _ _ => hU) (fun _ _ _ _ _ _ _ => hU) fun _ _ _ _ _ _ _ _ => hU

theorem mem_seen_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (hw : ¬ Forwarding o) (hf : ¬ futureSlot (noteProposals L [o] ds) o)
    (hm : ¬ missingDependency (noteProposals L [o] ds) o) : o ∈ (recordOwn L o ds).seen :=
  seen_recordOwn_of_ingest (mem_seen_ingest _ o ds hw hf hm)

/-! ## The calls of a node that holds only `ok` objects -/

/-- Admitting an object with `ok` parts makes only `G` calls while `S` holds of what the node has
seen, and `G` holds of every `attest` call. -/
structure CallBound (hn : 0 < p.n) (ok : Object p.n → Prop) (S : List (Object p.n) → Prop)
    (G : Label ep p hn → Prop) : Prop where
  mono : ∀ {l l'}, S l → l ⊆ l' → S l'
  ingest : ∀ (L : Local ep p) o ds g, AllParts ok o → S L.seen →
    ∀ x ∈ logCalls (ingestLog L o ds g).2, G x
  attest : ∀ B a, G (.attest B a)

namespace CallBound

variable {hn : 0 < p.n} {S : List (Object p.n) → Prop} {G : Label ep p hn → Prop}

/-- The state and the calls so far, along the handling of `ok` objects. -/
private abbrev Bounded (ok : Object p.n → Prop) (S : List (Object p.n) → Prop)
    (G : Label ep p hn → Prop) (L₀ U : Local ep p) (ℓ : List (LogEntry (params L₀))) : Prop :=
  Held ok U ∧ S U.seen ∧ ∀ x ∈ logCalls ℓ, G x

private theorem steps (h : CallBound hn ok S G) (L₀ : Local ep p) :
    Steps L₀ (fun o _ => AllParts ok o) (Bounded ok S G L₀) where
  note _ _ _ _ hI := ⟨held_noteProposals hI.1 _ _, hI.2⟩
  ingest L ℓ o ds g ho hI := by
    refine ⟨ingestLog_state L o ds g ▸ held_ingest hI.1 o ds ho,
      ingestLog_state L o ds g ▸ h.mono hI.2.1 (seen_ingest L o ds), ?_⟩
    rw [logCalls_append]
    exact List.forall_mem_append.mpr ⟨hI.2.2, h.ingest L o ds g ho hI.2.1⟩
  release L _ hI := ⟨held_release hI.1, seen_release L ▸ hI.2.1, hI.2.2⟩
  pop _ _ _ hI := by
    classical
    exact ⟨hI.1.of (fun _ h => h) (fun _ h => h) (fun _ he => List.mem_append.mpr
      ((List.mem_append.mp he).imp_left List.mem_of_mem_erase)) fun _ h => h, hI.2⟩
  take _ _ _ hI := ⟨hI.1.of (fun _ h => h) (fun _ h => h)
    (fun _ he => List.mem_append_left _ (by simpa using he)) fun _ h => h, hI.2⟩
  drain _ _ hI := ⟨hI.1.of (fun _ h => h) (fun _ h => h) (fun _ h => h) nofun, hI.2⟩
  own L ℓ d ht hr hI := by
    rw [actLog_state]
    refine ⟨held_act hI.1 d, h.mono hI.2.1 (seen_act L d), ?_⟩
    rw [logCalls_append]
    refine List.forall_mem_append.mpr ⟨hI.2.2, fun x hx => ?_⟩
    by_cases ha : d = .attest
    · subst ha
      erw [attestLog_calls] at hx
      split at hx
      · obtain ⟨B, -, rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp hx)
        exact h.attest B _
      · cases hx
    · erw [ownLog_calls L hr ha fun t he => absurd he (ht t)] at hx
      cases hx

private theorem supplies (L₀ : Local ep p) :
    Supplies (fun o _ => AllParts ok o) (Bounded ok S G L₀) where
  pending _ _ hI e he := (held_iff.mp hI.1).2.2.1 e (List.mem_append_left _ he)
  inbox _ _ hI e he _ hx := ((held_iff.mp hI.1).2.2.1 e (List.mem_append_right _ he)).part hx

/-- The calls of a duty. -/
theorem act (h : CallBound hn ok S G) {L : Local ep p} (hL : Held ok L) (hS : S L.seen) (d : Duty) :
    ∀ x ∈ logCalls (actLog L d).2, G x :=
  ((h.steps L).act (supplies L) (ℓ := []) d ⟨hL, hS, forall_logCalls_nil⟩).2.2

/-- The calls of recording an own object. -/
theorem recordOwn (h : CallBound hn ok S G) {L : Local ep p} (hL : Held ok L) (hS : S L.seen)
    {o : Object p.n} (ds : List (Item p.n × Nat)) (d) (ho : AllParts ok o) :
    ∀ x ∈ logCalls (recordOwnLog L o ds d).2, G x :=
  ((h.steps L).recordOwn (supplies L) (ℓ := []) d ho ⟨hL, hS, forall_logCalls_nil⟩).2.2

end CallBound

/-- While every own item is seen, no admission makes a block call on an own beacon: such a call
admits an unseen item. -/
theorem noOwn_bound (hn : 0 < p.n) (y : Fin p.n) (s : Nat) : CallBound (ep := ep) hn ok
    (fun l => ∀ w, ok w → ∀ i, w.msg = .item i → w.auth = .signed y (.proposer s) → w ∈ l)
    fun x => ∀ B acc, x = .block B acc → ¬ (B.proposer = y ∧ B.slot = s) where
  mono h hs w hw i hm ha := hs (h w hw i hm ha)
  ingest L o ds g ho hB x hx := by
    rcases ingestLog_calls L o ds g with h | ⟨a, -, -, h⟩ | ⟨i, d, k, acc, env, hn, hi, -, ha, -, h⟩
    all_goals erw [h] at hx
    · cases hx
    · cases List.mem_singleton.mp hx; exact nofun
    · rintro B acc' rfl ⟨rfl, rfl⟩
      cases List.mem_singleton.mp hx
      exact hn (hB o ho.self i hi ha)
  attest _ _ := nofun

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
