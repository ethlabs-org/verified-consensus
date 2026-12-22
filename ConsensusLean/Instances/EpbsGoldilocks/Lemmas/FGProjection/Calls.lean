module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Chain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # ePBS runs: the FG calls of the family handlers

The ePBS family calls the stock node handlers (`Node.onBlock`, `Node.onMessage`,
`Node.onAttestation`, the AC calls and the FG update) but keeps only their states. For the FG
trace of a run we record, for every family step, the FG calls it makes, in order (`ingestCalls`,
`retryCalls`, `processCalls`, `recordOwnCalls`, `actCalls`), and show that they form an FG chain
(`FGChain`: each call executes the FG on the state the earlier calls left) from the node's
`(Σ, Λ)` before the step to its `(Σ, Λ)` after it. -/

namespace Consensus.EpbsGoldilocks.FGProjection

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type}


/-! ## The FG calls of the family steps -/

namespace Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The FG labels of the ePBS node of public parameters `p` (its clock does not depend on the key
beyond the positivity of `p.n`). -/
abbrev Label (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) :=
  FGLabel (clock ep p hn).toParams (Header p.n)

/-- The FG state of a family node, at the clock of a fixed `hn : 0 < p.n` (so its type does not
depend on the node). -/
abbrev fgState (hn : 0 < p.n) (L : Local ep p) : FGState (clock ep p hn).toParams (Header p.n) :=
  (L.node.fg, L.node.record)

/-- The node's key, as a validator of the clock at `hn`. -/
def key' (hn : 0 < p.n) (L : Local ep p) : Fin (clock ep p hn).toParams.n := L.key

theorem key'_eq (hn : 0 < p.n) (L : Local ep p) : key' hn L = L.key := by rfl

theorem key'_congr (hn : 0 < p.n) {L U : Local ep p} (h : U.key = L.key) :
    key' hn U = key' hn L := by
  unfold key'; rw [h]

theorem fgState_cert (hn : 0 < p.n) {c : Prop} [Decidable c] (U : Local ep p)
    (r : List (Object p.n)) (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) :
    fgState hn (if c then {U with relay := r, certificates := x, reservations := y} else U) =
      fgState hn U := by
  split <;> rfl

open Classical in
/-- The FG calls of `ingest L o ds`: those of the node handler it runs, if any. -/
noncomputable def ingestCalls (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    List (Label ep p (Nat.zero_lt_of_lt L.key.isLt)) :=
  if Forwarding o then [] else
  if o ∈ L.seen then [] else
  if futureSlot L o then [] else
  if missingDependency L o then [] else
  match o.msg with
  | .data (.ac m) => if authentic o m ∧ o.carried = [] then
      fgCalls (Goldilocks.Node.onMessage L.key L.node L.time m).2 else []
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed ∧ o.carried = [] then
      fgCalls (Goldilocks.Node.onAttestation L.node a).2 else []
  | .data _ => []
  | .item i => match o.auth, ds.lookup i with
    | .signed k (.proposer s), some digest =>
      let B := i.beacon ep.genesisRoot digest k
      let root := B.root
      if (L.node.fg.blocks root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
          (∃ P env, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
            (i.header.parentPayload = none ∨
              i.header.parentPayload = some P.acPayload.bid.digest) ∧
            EnvelopeFor ep.genesisRoot i env ∧ o.carried = Wire.carried k i env ∧
            ∀ e ∈ env, e.Binds P id) ∧
          (∀ a ∈ i.atts, a.WellFormed) then
        let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let decl : Declaration p.n Node := ⟨held,i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations root decl}
        let L := {L with node := {L.node with ac := A}}
        fgCalls (Goldilocks.Node.onBlock L.key L.node L.time B).2
      else []
    | _,_ => []

/-- Admission makes exactly the FG calls `ingestCalls`. -/
theorem ingest_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (ingestCalls L o ds) (fgState hn (ingest L o ds)) := by
  classical
  by_cases hw : Forwarding o
  · simp only [ingest, ingestCalls, hw, ↓reduceIte]
    exact .nil _
  by_cases hs : o ∈ L.seen
  · simp only [ingest, ingestCalls, hw, hs, ↓reduceIte]
    exact .nil _
  by_cases hf : futureSlot L o
  · simp only [ingest, ingestCalls, hw, hs, hf, ↓reduceIte]
    exact .nil _
  by_cases hmd : missingDependency L o
  · simp only [ingest, ingestCalls, hw, hs, hf, hmd, ↓reduceIte]
    exact .nil _
  simp only [ingest, ingestCalls, hw, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _ | _ | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try exact .nil _
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · exact .nil _
    split
    next h1 =>
      simp only [eq_true h1, ↓reduceIte]
      rw [fgState_cert]
      refine FGChain.of_start ?_ (onBlock_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    next h1 =>
      simp only [eq_false h1, ↓reduceIte]
      exact .nil _
  · by_cases hau : authentic o m ∧ o.carried = []
    · simp only [eq_true hau, ↓reduceIte]
      refine FGChain.of_start ?_ (onMessage_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    · simp only [eq_false hau, ↓reduceIte]
      exact .nil _
  · by_cases hau : o.auth = .signed a.val .fg ∧ a.WellFormed ∧ o.carried = []
    · simp only [eq_true hau, ↓reduceIte]
      refine FGChain.of_start ?_
        (onAttestation_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    · simp only [eq_false hau, ↓reduceIte]
      exact .nil _
  all_goals exact .nil _

/-! ### The builder step and the retry -/

theorem release_node (L : Local ep p) : (release L).node = L.node ∧ (release L).key = L.key ∧
    (release L).time = L.time := by
  classical
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem fgState_release (hn : 0 < p.n) (L : Local ep p) :
    fgState hn (release L) = fgState hn L := by
  simp only [fgState, (release_node L).1]

theorem key'_release (hn : 0 < p.n) (L : Local ep p) : key' hn (release L) = key' hn L := by
  unfold key'; rw [(release_node L).2.1]

theorem key'_ingest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    key' hn (ingest L o ds) = key' hn L := by
  unfold key'; rw [(Prod.mk.inj (ingest_key_time L o ds)).1]

open Classical in
/-- The FG calls of `retry k L`: those of each admission it retries, in order. -/
noncomputable def retryCalls (hn : 0 < p.n) : Nat → Local ep p → List (Label ep p hn)
  | 0, _ => []
  | k+1, L => match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
    | none => []
    | some e =>
      let U : Local ep p := {L with pending := L.pending.erase e}
      ingestCalls U e.1 e.2 ++ retryCalls hn k (release (ingest U e.1 e.2))

theorem retry_fgChain (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (retryCalls hn k L) (fgState hn (retry k L)) := by
  classical
  induction k generalizing L with
  | zero => exact .nil _
  | succ k ih =>
    unfold retry retryCalls
    split
    next h =>
      simp only [h]
      exact .nil _
    next e h =>
      simp only [h]
      let U : Local ep p := {L with pending := L.pending.erase e}
      have h1 := ingest_fgChain hn U e.1 e.2
      have h2 := ih (release (ingest U e.1 e.2))
      rw [key'_release, key'_ingest, fgState_release] at h2
      exact h1.append h2

theorem key'_retry (hn : 0 < p.n) (k : Nat) (L : Local ep p) : key' hn (retry k L) = key' hn L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold retry
    split
    · rfl
    · rename_i e _
      rw [ih, key'_release, key'_ingest]
      rfl

/-- The FG calls of processing the parts `xs` in turn, each admitted, then the builder step and
the retry. -/
noncomputable def foldCalls (hn : 0 < p.n) (ds : List (Item p.n × Nat)) :
    List (Object p.n) → Local ep p → List (Label ep p hn)
  | [], _ => []
  | x :: xs, L =>
    let v := release (ingest L x ds)
    ingestCalls L x ds ++ retryCalls hn v.pending.length v ++
      foldCalls hn ds xs (retry v.pending.length v)

theorem fold_fgChain (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (xs : List (Object p.n))
    (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (foldCalls hn ds xs L)
      (fgState hn (xs.foldl (fun u x => let v := release (ingest u x ds)
        retry v.pending.length v) L)) := by
  induction xs generalizing L with
  | nil => exact .nil _
  | cons x xs ih =>
    simp only [foldCalls, List.foldl_cons]
    have h1 := ingest_fgChain hn L x ds
    have h2 := retry_fgChain hn (release (ingest L x ds)).pending.length (release (ingest L x ds))
    rw [key'_release, key'_ingest, fgState_release] at h2
    have h3 := ih (retry (release (ingest L x ds)).pending.length (release (ingest L x ds)))
    rw [key'_retry, key'_release, key'_ingest] at h3
    exact (h1.append h2).append h3

/-- The FG calls of `process L o ds`: the parts of `o`, carried ones first. -/
noncomputable def processCalls (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : List (Label ep p hn) :=
  foldCalls hn ds o.parts.reverse (noteProposals L o.parts ds)

theorem process_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (processCalls hn L o ds) (fgState hn (process L o ds)) :=
  fold_fgChain hn ds _ (noteProposals L o.parts ds)

open Classical in
/-- The FG calls of `recordOwn L o ds`: the admission of `o` alone, its retry (none at a tick),
and for an own envelope the sample (an AC call, no FG call) and its retry (none at a tick). -/
noncomputable def recordOwnCalls (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : List (Label ep p hn) :=
  let v := release (ingest (noteProposals L [o] ds) o ds)
  ingestCalls (noteProposals L [o] ds) o ds ++
    retryCalls hn (if L.atTick then 0 else v.pending.length) v

theorem recordOwn_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (recordOwnCalls hn L o ds)
      (fgState hn (recordOwn L o ds)) := by
  classical
  let v := release (ingest (noteProposals L [o] ds) o ds)
  let k := if L.atTick then 0 else v.pending.length
  have h1 := ingest_fgChain hn (noteProposals L [o] ds) o ds
  have h2 := retry_fgChain hn k v
  rw [key'_release, key'_ingest, fgState_release] at h2
  have h12 : FGChain (key' hn L) (fgState hn L)
      (ingestCalls (noteProposals L [o] ds) o ds ++ retryCalls hn k v)
      (fgState hn (retry k v)) := h1.append h2
  have hk : (retry k v).key = L.key := by
    have := congrArg (key' hn) (rfl : retry k v = retry k v)
    have h := key'_retry hn k v
    rw [key'_release, key'_ingest] at h
    exact h
  exact h12

/-- The FG calls of processing the delivered objects `es` of the inbox in turn. -/
noncomputable def inboxCalls (hn : 0 < p.n) :
    List (Object p.n × List (Item p.n × Nat)) → Local ep p → List (Label ep p hn)
  | [], _ => []
  | e :: es, L => processCalls hn L e.1 e.2 ++ inboxCalls hn es (process L e.1 e.2)

theorem key'_process (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : key' hn (process L o ds) = key' hn L := by
  unfold process
  apply List.foldlRecOn (motive := fun U => key' hn U = key' hn L) _ _
    (show key' hn (noteProposals L o.parts ds) = key' hn L from rfl)
  intro U hU x _
  rw [key'_retry, key'_release, key'_ingest, hU]

theorem inbox_fgChain (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (inboxCalls hn es L)
      (fgState hn (es.foldl (fun u e => process u e.1 e.2) L)) := by
  induction es generalizing L with
  | nil => exact .nil _
  | cons e es ih =>
    have h1 := process_fgChain hn L e.1 e.2
    have h2 := ih (process L e.1 e.2)
    rw [key'_process] at h2
    exact h1.append h2

open Classical in
/-- The FG calls of a duty: the queued objects at `.receive`, and the FG update at `.attest`
(at a public time, when the AC gives a source). -/
noncomputable def actCalls (hn : 0 < p.n) (L : Local ep p) : Duty → List (Label ep p hn)
  | .retry => retryCalls hn L.pending.length L
  | .receive t => inboxCalls hn L.inbox {L with time := t, inbox := []}
  | .attest =>
    if ¬ (params L).toParams.IsPublic L.time then [] else
    let r := Goldilocks.Node.acToFG L.node L.time
    match r.2.2 with
    | none => []
    | some B => [.attest B ((r.1.fg.attest r.1.record L.key B).map Prod.fst)]
  | _ => []

theorem act_fgChain (hn : 0 < p.n) (L : Local ep p) (d : Duty) :
    FGChain (key' hn L) (fgState hn L) (actCalls hn L d) (fgState hn (act L d).1) := by
  classical
  cases d with
  | retry => exact retry_fgChain hn _ L
  | receive t =>
    exact inbox_fgChain hn L.inbox {L with time := t, inbox := []}
  | tick t => exact .nil _
  | propose s =>
    unfold act
    dsimp only
    split <;> exact .nil _
  | offer s =>
    unfold act
    dsimp only
    split <;> exact .nil _
  | release =>
    unfold act
    exact FGChain.of_eq (fgState_release hn L).symm
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [act_attest_of_public L hp]
      simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
      rcases hB : (Goldilocks.Node.acToFG L.node L.time).2.2 with _ | B <;> simp only []
      · exact .nil _
      · rcases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with _ | ⟨a, rec⟩ <;>
          simp only []
        · have ha' : L.node.fg.attest L.node.record L.key B = none := ha
          refine FGChain.cons ?_ (FGChain.nil _)
          refine ⟨rfl, ?_⟩
          simp only [key', Option.map_none]
          split
          · rename_i h; exact absurd (h.symm.trans ha') (by simp)
          · exact ⟨trivial, rfl⟩
        · have ha' : L.node.fg.attest L.node.record L.key B = some (a, rec) := ha
          refine FGChain.cons ?_ (FGChain.nil _)
          refine ⟨rfl, ?_⟩
          simp only [key']
          split
          · rename_i a' r' h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans ha'))
            exact ⟨rfl, rfl⟩
          · rename_i h; exact absurd (h.symm.trans ha') (by simp)
    · rw [act_attest_of_not_public L hp]
      simp only [actCalls, eq_true hp, ↓reduceIte]
      exact .nil _

/-! ### Which calls sign -/

theorem ingestCalls_noAttest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    NoAttest (ingestCalls L o ds) := by
  classical
  unfold ingestCalls
  repeat' split
  all_goals first
    | exact NoAttest.nil
    | exact NoAttest.ite (noAttest_onMessage _ _ _ _) NoAttest.nil
    | exact NoAttest.ite (noAttest_onAttestation _ _) NoAttest.nil
    | (dsimp only; exact NoAttest.ite (noAttest_onBlock _ _ _ _) NoAttest.nil)

theorem retryCalls_noAttest (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    NoAttest (retryCalls hn k L) := by
  classical
  induction k generalizing L with
  | zero => exact NoAttest.nil
  | succ k ih =>
    unfold retryCalls
    split
    · exact NoAttest.nil
    · exact (ingestCalls_noAttest _ _ _).append (ih _)

theorem foldCalls_noAttest (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (xs : List (Object p.n))
    (L : Local ep p) : NoAttest (foldCalls hn ds xs L) := by
  induction xs generalizing L with
  | nil => exact NoAttest.nil
  | cons x xs ih =>
    exact ((ingestCalls_noAttest _ _ _).append (retryCalls_noAttest hn _ _)).append (ih _)

theorem processCalls_noAttest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : NoAttest (processCalls hn L o ds) :=
  foldCalls_noAttest hn ds _ _

theorem recordOwnCalls_noAttest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : NoAttest (recordOwnCalls hn L o ds) := by
  classical
  unfold recordOwnCalls
  exact (ingestCalls_noAttest _ _ _).append (retryCalls_noAttest hn _ _)

theorem inboxCalls_noAttest (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    (L : Local ep p) : NoAttest (inboxCalls hn es L) := by
  induction es generalizing L with
  | nil => exact NoAttest.nil
  | cons e es ih => exact (processCalls_noAttest hn _ _ _).append (ih _)

/-- Only the `.attest` duty signs. -/
theorem actCalls_noAttest (hn : 0 < p.n) (L : Local ep p) {d : Duty} (hd : d ≠ .attest) :
    NoAttest (actCalls hn L d) := by
  cases d with
  | retry => exact retryCalls_noAttest hn _ _
  | receive t => exact inboxCalls_noAttest hn _ _
  | attest => exact absurd rfl hd
  | _ => exact NoAttest.nil

/-- The `.attest` duty signs only at a public time. -/
theorem actCalls_attestPublic (hn : 0 < p.n) (L : Local ep p) (d : Duty) :
    AttestPublic L.time (actCalls hn L d) := by
  classical
  by_cases hd : d = .attest
  · subst hd
    refine attestPublic_iff.mpr fun src signed hm => ?_
    unfold actCalls at hm
    by_cases hp : (params L).toParams.IsPublic L.time
    · exact hp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hm
      cases hm
  · exact (actCalls_noAttest hn L hd).attestPublic _

/-- The calls of admitting a non-FG object: block calls on its own beacon, if it is an item. -/
theorem ingestCalls_block (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ a, o.msg ≠ .data (.fg a)) : ∀ ℓ ∈ ingestCalls L o ds, ∃ B acc, ℓ = .block B acc ∧
      ∃ i s, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer s) ∧ B.slot = i.slot := by
  classical
  intro ℓ hℓ
  by_cases hw : Forwarding o
  · simp only [ingestCalls, hw, ↓reduceIte] at hℓ; cases hℓ
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hw, hs, ↓reduceIte] at hℓ; cases hℓ
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hw, hs, hf, ↓reduceIte] at hℓ; cases hℓ
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte] at hℓ; cases hℓ
  simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte] at hℓ
  rcases hm : o.msg with i | (m | a | _ | _ | _) <;> rw [hm] at hℓ <;> try simp only [] at hℓ
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> rw [ha] at hℓ <;>
      (try simp only [] at hℓ) <;> try cases hℓ
    rcases hd : ds.lookup i with _ | d <;> rw [hd] at hℓ <;> (try simp only [] at hℓ)
    · cases hℓ
    obtain ⟨acc, rfl⟩ := mem_fgCalls_block (mem_of_mem_ite_nil hℓ)
    exact ⟨_, acc, rfl, i, s, rfl, rfl, rfl⟩
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil] at h
    cases h
  · exact absurd hm (ho a)
  all_goals cases hℓ

open Classical in
/-- A block call of an admission is on the beacon of an unseen item, signed by the block's
proposer in the proposer role of the item's slot. -/
theorem ingestCalls_block' (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    {B : NodeBlock (params L).toParams (Header p.n)} {acc : Bool}
    (hℓ : FGLabel.block B acc ∈ ingestCalls L o ds) : o ∉ L.seen ∧
      ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer i.slot) ∧ B.slot = i.slot ∧
        B.fgPayload = i.atts ∧
        ∃ d, ds.lookup i = some d ∧ B = i.beacon ep.genesisRoot d B.proposer := by
  classical
  by_cases hw : Forwarding o
  · simp only [ingestCalls, hw, ↓reduceIte] at hℓ; cases hℓ
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hw, hs, ↓reduceIte] at hℓ; cases hℓ
  refine ⟨hs, ?_⟩
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hw, hs, hf, ↓reduceIte] at hℓ; cases hℓ
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte] at hℓ; cases hℓ
  simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte] at hℓ
  rcases hm : o.msg with i | (m | a | _ | _ | _) <;> rw [hm] at hℓ <;> try simp only [] at hℓ
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> rw [ha] at hℓ <;>
      (try simp only [] at hℓ) <;> try cases hℓ
    rcases hd : ds.lookup i with _ | d <;> rw [hd] at hℓ <;> (try simp only [] at hℓ)
    · cases hℓ
    have hc := cond_of_mem_ite_nil hℓ
    obtain ⟨acc', he⟩ := mem_fgCalls_block (mem_of_mem_ite_nil hℓ)
    cases he
    exact ⟨i, rfl, by rw [hc.2.1]; rfl, rfl, rfl, d, hd, rfl⟩
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil] at h
    cases h
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onAttestation, fgCalls_cons_fg, fgCalls_nil] at h
    cases List.mem_singleton.mp h
  all_goals cases hℓ

/-- An admission makes at most one FG call. -/
theorem ingestCalls_length (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingestCalls L o ds).length ≤ 1 := by
  classical
  have hite : ∀ {c : Prop} [Decidable c] (l : List (Label ep p (Nat.zero_lt_of_lt L.key.isLt))),
      l.length ≤ 1 → (if c then l else []).length ≤ 1 := by
    intro c _ l hl; split; exacts [hl, by simp]
  by_cases hw : Forwarding o
  · simp only [ingestCalls, hw, ↓reduceIte]; simp
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hw, hs, ↓reduceIte]; simp
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hw, hs, hf, ↓reduceIte]; simp
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte]; simp
  simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _ | _ | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try simp
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · simp
    exact hite _ (fgCalls_onBlock_length _ _ _ _)
  · exact hite _ (by
      simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil]; exact Nat.zero_le _)
  · exact hite _ (by simp only [Node.onAttestation, fgCalls_cons_fg, fgCalls_nil]; exact le_refl _)
  all_goals simp

open Classical in
theorem retryCalls_succ (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    retryCalls hn (k + 1) L =
      match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
      | none => []
      | some e => ingestCalls {L with pending := L.pending.erase e} e.1 e.2 ++
          retryCalls hn k (release (ingest {L with pending := L.pending.erase e} e.1 e.2)) := by
  rfl

theorem retryCalls_zero (hn : 0 < p.n) (L : Local ep p) : retryCalls hn 0 L = [] := by rfl

theorem foldCalls_nil (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (L : Local ep p) :
    foldCalls hn ds [] L = [] := by rfl

theorem foldCalls_cons (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (x : Object p.n)
    (xs : List (Object p.n)) (L : Local ep p) :
    foldCalls hn ds (x :: xs) L = ingestCalls L x ds ++
      retryCalls hn (release (ingest L x ds)).pending.length (release (ingest L x ds)) ++
      foldCalls hn ds xs (retry (release (ingest L x ds)).pending.length
        (release (ingest L x ds))) := by rfl

theorem processCalls_eq (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    processCalls hn L o ds = foldCalls hn ds o.parts.reverse (noteProposals L o.parts ds) := by
  rfl

theorem inboxCalls_nil (hn : 0 < p.n) (L : Local ep p) : inboxCalls hn [] L = [] := by rfl

theorem inboxCalls_cons (hn : 0 < p.n) (e : Object p.n × List (Item p.n × Nat))
    (es : List (Object p.n × List (Item p.n × Nat))) (L : Local ep p) :
    inboxCalls hn (e :: es) L = processCalls hn L e.1 e.2 ++ inboxCalls hn es (process L e.1 e.2) :=
  by rfl

theorem recordOwnCalls_eq (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : recordOwnCalls hn L o ds =
      ingestCalls (noteProposals L [o] ds) o ds ++
        retryCalls hn (if L.atTick then 0 else
          (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
          (release (ingest (noteProposals L [o] ds) o ds)) := by rfl

theorem actCalls_retry (hn : 0 < p.n) (L : Local ep p) :
    actCalls hn L .retry = retryCalls hn L.pending.length L := by rfl

theorem actCalls_receive (hn : 0 < p.n) (L : Local ep p) (t : Time) :
    actCalls hn L (.receive t) = inboxCalls hn L.inbox {L with time := t, inbox := []} := by rfl

theorem actCalls_attest_mem (hn : 0 < p.n) (L : Local ep p) {ℓ : Label ep p hn}
    (h : ℓ ∈ actCalls hn L .attest) : ∃ src signed, ℓ = .attest src signed := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte] at h
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.mp h; exact ⟨_, _, rfl⟩
  · simp only [actCalls, eq_true hp, ↓reduceIte] at h; cases h

/-- A signing call of `.attest` comes from `Store.attest` at a public time. -/
theorem actCalls_attest_some (hn : 0 < p.n) (L : Local ep p) {src} {a : FG.Att p.n}
    (h : FGLabel.attest src (some a) ∈ actCalls hn L .attest) :
    (params L).toParams.IsPublic L.time ∧ ∃ B Λ, (Node.acToFG L.node L.time).2.2 = some B ∧
      (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key B =
        some (a, Λ) := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  swap
  · simp only [actCalls, eq_true hp, ↓reduceIte] at h; cases h
  simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte] at h
  split at h
  · cases h
  rename_i B hB
  obtain ⟨-, h⟩ := FGLabel.attest.inj (List.mem_singleton.1 h)
  obtain ⟨⟨a', Λ⟩, ha, rfl⟩ := Option.map_eq_some_iff.1 h.symm
  exact ⟨hp, B, Λ, hB, ha⟩

/-- `.attest` makes a signing call at a public time when `Store.attest` signs. -/
theorem mem_actCalls_attest (hn : 0 < p.n) {L : Local ep p}
    (hp : (params L).toParams.IsPublic L.time) {B Λ} {a : FG.Att p.n}
    (hB : (Node.acToFG L.node L.time).2.2 = some B)
    (ha : (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key B =
      some (a, Λ)) : FGLabel.attest B (some a) ∈ actCalls hn L .attest := by
  simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte, hB, ha]
  exact List.mem_singleton.mpr rfl

theorem recordOwnCalls_atTick (hn : 0 < p.n) {L : Local ep p} (h : L.atTick = true)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    recordOwnCalls hn L o ds = ingestCalls (noteProposals L [o] ds) o ds := by
  have h0 : ∀ U : Local ep p, retryCalls hn 0 U = [] := fun _ => rfl
  unfold recordOwnCalls
  simp only [h, ↓reduceIte, h0, List.append_nil]

theorem actCalls_eq_nil (hn : 0 < p.n) (L : Local ep p) {d : Duty} (hr : d ≠ .retry)
    (ha : d ≠ .attest) (hi : ∀ t, d = .receive t → L.inbox = []) : actCalls hn L d = [] := by
  cases d with
  | retry => exact absurd rfl hr
  | attest => exact absurd rfl ha
  | receive t => unfold actCalls; rw [hi t rfl]; rfl
  | _ => rfl

theorem actCalls_attest_length (hn : 0 < p.n) (L : Local ep p) :
    (actCalls hn L .attest).length ≤ 1 := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
    split <;> simp
  · simp only [actCalls, eq_true hp, ↓reduceIte]; simp

end Calls

namespace Calls


open Goldilocks Model Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- An FG attestation object signed by an honest validator carries an attestation of `A`. -/
def FgOk (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (x : Object p.n) : Prop :=
  ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a

/-- Every attestation that the calls process with an honest signer is in `A`. -/
def CallsOk {P : Goldilocks.Params} {ACP : Type} (A : FG.Att P.n → Prop) (hon : Fin P.n → Prop)
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a

/-- The attestations that the calls sign. -/
def signedIn {P : Goldilocks.Params} {ACP : Type} (ℓs : List (FGLabel P ACP)) (a : FG.Att P.n) :
    Prop :=
  ∃ src, FGLabel.attest src (some a) ∈ ℓs

section Basic

theorem CallsOk.nil {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} : CallsOk (ACP := ACP) A hon [] := fun _ h => by cases h

theorem CallsOk.append {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {ℓs ℓs' : List (FGLabel P ACP)} (h : CallsOk A hon ℓs)
    (h' : CallsOk A hon ℓs') : CallsOk A hon (ℓs ++ ℓs') := fun ℓ hℓ =>
  (List.mem_append.mp hℓ).elim (h ℓ) (h' ℓ)

theorem CallsOk.dite {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)}
    (h : c → CallsOk A hon ℓs) (h' : ¬ c → CallsOk A hon ℓs') :
    CallsOk A hon (if c then ℓs else ℓs') := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h' hc

end Basic

/-! ## Family steps -/

section Steps

variable {A : FG.Att p.n → Prop} {hon : Fin p.n → Prop}

theorem callsOk_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : AllParts (FgOk A hon) o) : CallsOk A hon (ingestCalls L o ds) := by
  classical
  by_cases hw : Forwarding o
  · simp only [ingestCalls, hw, ↓reduceIte]; exact CallsOk.nil
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hw, hs, ↓reduceIte]; exact CallsOk.nil
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hw, hs, hf, ↓reduceIte]; exact CallsOk.nil
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte]; exact CallsOk.nil
  simp only [ingestCalls, hw, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _ | _ | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try exact CallsOk.nil
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · exact CallsOk.nil
    refine CallsOk.dite (fun h1 => ?_) (fun _ => CallsOk.nil)
    intro ℓ hℓ b hb hh
    have hbB := processed_onBlock (Ac := epbsAC (params L)) _ _ _ _ ℓ hℓ b hb
    obtain ⟨-, _, -, -, -, hc, -⟩ := h1.2.2.2.1
    exact allParts_iff.mp ho _ (attObj_mem_parts hc hbB) b rfl rfl hh
  · refine CallsOk.dite (fun _ => ?_) (fun _ => CallsOk.nil)
    erw [processed_onMessage]; exact CallsOk.nil
  · refine CallsOk.dite (fun hau => ?_) (fun _ => CallsOk.nil)
    erw [processed_onAttestation]
    intro ℓ hℓ b hb hh
    obtain rfl := List.mem_singleton.mp hℓ
    obtain rfl := List.mem_singleton.mp hb
    exact ho.self b hm hau.1 hh
  all_goals exact CallsOk.nil

theorem callsOk_retry (hn : 0 < p.n) (k : Nat) {L : Local ep p} (h : Held (FgOk A hon) L) :
    CallsOk A hon (retryCalls hn k L) := by
  classical
  induction k generalizing L with
  | zero => exact CallsOk.nil
  | succ k ih =>
    rw [retryCalls_succ]
    split
    · exact CallsOk.nil
    · rename_i e he
      have hU : Held (FgOk A hon) {L with pending := L.pending.erase e} :=
        h.of (fun _ h => h) (fun _ h => h) (fun f hf =>
          (List.mem_append.mp hf).elim (fun hf => List.mem_append_left _ (List.mem_of_mem_erase hf))
            (List.mem_append_right _)) (fun _ h => h)
      have hp : AllParts (FgOk A hon) e.1 :=
        (held_iff.mp h).2.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he))
      exact (callsOk_ingest _ e.1 e.2 hp).append (ih (held_release (held_ingest hU e.1 e.2 hp)))

theorem callsOk_process (hn : 0 < p.n) {L : Local ep p} (h : Held (FgOk A hon) L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : AllParts (FgOk A hon) o) :
    CallsOk A hon (processCalls hn L o ds) := by
  suffices H : ∀ (xs : List (Object p.n)) (U : Local ep p),
      (∀ x ∈ xs, AllParts (FgOk A hon) x) → Held (FgOk A hon) U →
        CallsOk A hon (foldCalls hn ds xs U) from
    H _ _ (fun x hx => ho.part (List.mem_reverse.mp hx)) (held_noteProposals h _ ds)
  intro xs
  induction xs with
  | nil => exact fun _ _ _ => CallsOk.nil
  | cons x xs ih =>
    intro U hxs hU
    have hx := hxs x List.mem_cons_self
    have hI := held_release (held_ingest hU x ds hx)
    exact ((callsOk_ingest U x ds hx).append (callsOk_retry hn _ hI)).append
      (ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (held_retry _ hI))

theorem callsOk_recordOwn (hn : 0 < p.n) {L : Local ep p} (h : Held (FgOk A hon) L)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : AllParts (FgOk A hon) o) :
    CallsOk A hon (recordOwnCalls hn L o ds) :=
  (callsOk_ingest _ o ds ho).append
    (callsOk_retry hn _ (held_release (held_ingest (held_noteProposals h [o] ds) o ds ho)))

/-- A duty processes only attestations of `A` (honest signers). -/
theorem callsOk_act (hn : 0 < p.n) {L : Local ep p} (h : Held (FgOk A hon) L) (d : Duty) :
    CallsOk A hon (actCalls hn L d) := by
  cases d with
  | retry => exact callsOk_retry hn _ h
  | receive t =>
    obtain ⟨h1, h2, h3, h4⟩ := held_iff.mp h
    have hS : Held (FgOk A hon) {L with time := t, inbox := []} :=
      held_iff.mpr ⟨h1, h2, fun e he => h3 e (by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he), h4⟩
    have hes : ∀ e ∈ L.inbox, AllParts (FgOk A hon) e.1 :=
      fun e he => h3 e (List.mem_append_right _ he)
    rw [actCalls_receive]
    generalize L.inbox = es at hes
    generalize ({L with time := t, inbox := []} : Local ep p) = U at hS
    induction es generalizing U with
    | nil => exact CallsOk.nil
    | cons e es ih =>
      have he := hes e List.mem_cons_self
      exact (callsOk_process hn hS e.1 e.2 he).append
        (ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) _ (held_process hS e.1 e.2 he))
  | attest =>
    intro ℓ hℓ a ha
    obtain ⟨src, signed, rfl⟩ := actCalls_attest_mem hn L hℓ
    cases ha
  | _ => exact CallsOk.nil

end Steps

theorem signedIn_iff {P : Goldilocks.Params} {ACP : Type} {ℓs : List (FGLabel P ACP)}
    {a : FG.Att P.n} : signedIn ℓs a ↔ ∃ src, FGLabel.attest src (some a) ∈ ℓs := Iff.rfl

theorem callsOk_iff {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {ℓs : List (FGLabel P ACP)} :
    CallsOk A hon ℓs ↔ ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a := Iff.rfl

theorem FgOk.mono {A A' : FG.Att p.n → Prop} {hon hon' : Fin p.n → Prop} {x : Object p.n}
    (h : FgOk A hon x) (hA : ∀ a, A a → A' a) (hh : ∀ k, hon' k → hon k) : FgOk A' hon' x :=
  fun a hm hs hk => hA a (h a hm hs (hh _ hk))

theorem fgOk_iff {A : FG.Att p.n → Prop} {hon : Fin p.n → Prop} {x : Object p.n} :
    FgOk A hon x ↔ ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a :=
  Iff.rfl

end Calls

end Consensus.EpbsGoldilocks.FGProjection

end
