module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Chain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # ePBS runs: the FG calls of the family handlers

The call log of an ePBS run (`CallLog`) records every component call of a node. For the FG trace of
a run we keep its FG calls, in order (`logCalls`). This file says which FG calls the handling of one
object logs (`ingestLog_calls`) and which a duty of the node logs (`attestLog_calls`,
`ownLog_calls`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Wire CallLog Consensus.EpbsGoldilocks.Family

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

theorem release_node (L : Local ep p) : (release L).node = L.node ∧ (release L).key = L.key ∧
    (release L).time = L.time := by
  classical
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## The FG calls of a log -/

/-- The FG calls of a call log, in order. -/
noncomputable def logCalls {sp : Goldilocks.AC.ACParams} (ℓ : List (LogEntry sp)) :
    List (FGLabel sp.toParams (Header sp.n)) :=
  ℓ.filterMap fun e => match e.cut with
    | .fg x => some x
    | .ac _ => none

section LogCalls

variable {sp : Goldilocks.AC.ACParams}

theorem logCalls_nil : logCalls ([] : List (LogEntry sp)) = [] := by rfl

theorem forall_logCalls_nil {G : FGLabel sp.toParams (Header sp.n) → Prop} :
    ∀ x ∈ logCalls ([] : List (LogEntry sp)), G x := List.forall_mem_nil _

theorem logCalls_append (ℓ ℓ' : List (LogEntry sp)) :
    logCalls (ℓ ++ ℓ') = logCalls ℓ ++ logCalls ℓ' := List.filterMap_append

theorem mem_logCalls {ℓ : List (LogEntry sp)} {x : FGLabel sp.toParams (Header sp.n)} :
    x ∈ logCalls ℓ ↔ ∃ e ∈ ℓ, e.cut = .fg x := by
  refine List.mem_filterMap.trans (exists_congr fun e => and_congr_right fun _ => ?_)
  cases e.cut with
  | fg y => exact ⟨fun h => congrArg _ (Option.some.inj h), fun h => congrArg _ (Cut.fg.inj h)⟩
  | ac y => exact ⟨nofun, nofun⟩

theorem logCalls_entries (L : Local ep p) (g) (r) : logCalls (entries L g r) = fgCalls r.2 := by
  obtain ⟨st, cs⟩ := r
  induction cs with
  | nil => rw [fgCalls_nil]; rfl
  | cons c cs ih => cases c <;> simp only [fgCalls_cons_fg, fgCalls_cons_ac, ← ih] <;> rfl

theorem logCalls_ac (L : Local ep p) (g) (st) (x) : logCalls (entries L g (st, [.ac x])) = [] := by
  rfl

theorem logCalls_fg (g) (x : FGLabel sp.toParams (Header sp.n)) (A A') :
    logCalls [⟨g, .fg x, A, A'⟩] = [x] := by rfl

end LogCalls

/-! ## The calls of one handled object -/

open Classical in
/-- **An admission makes at most one FG call**: the attestation of a signed attestation object, or
the block of an item not seen before, which the block's proposer signed for its slot. -/
theorem ingestLog_calls (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) (g) :
    logCalls (ingestLog L o ds g).2 = [] ∨
    (∃ a, o.msg = .data (.fg a) ∧ o.auth = .signed a.val .fg ∧
      logCalls (ingestLog L o ds g).2 = [.attestation a]) ∨
    ∃ i d k acc env, o ∉ L.seen ∧ o.msg = .item i ∧ ds.lookup i = some d ∧
      o.auth = .signed k (.proposer i.slot) ∧ o.carried = Wire.carried k i env ∧
      logCalls (ingestLog L o ds g).2 = [.block (i.beacon ep.genesisRoot d k) acc] := by
  refine ingestLog_cases (Q := fun _ ℓ => logCalls ℓ = [] ∨ (∃ a, o.msg = .data (.fg a) ∧
      o.auth = .signed a.val .fg ∧ logCalls ℓ = [.attestation a]) ∨ ∃ i d k acc env, o ∉ L.seen ∧
      o.msg = .item i ∧ ds.lookup i = some d ∧ o.auth = .signed k (.proposer i.slot) ∧
      o.carried = Wire.carried k i env ∧
      logCalls ℓ = [.block (i.beacon ep.genesisRoot d k) acc])
    (fun _ => .inl rfl) (fun _ _ _ _ => .inl rfl) (fun _ _ => .inl rfl)
    (fun _ _ _ _ _ _ => .inl rfl) (fun _ a hm ha _ _ _ => .inr (.inl ⟨a, hm, ha, rfl⟩)) ?_
  rintro hp B d ⟨i, k, s, dg, hi, ha, hd, rfl, -, rfl, -, ⟨_, env, -, -, -, hc, -⟩, -⟩ S hs - - -
  refine .inr (.inr ⟨i, dg, k, ?_⟩)
  rcases onBlock_cases hs with ⟨-, he⟩ | ⟨fg, -, he⟩ <;> rw [he]
  exacts [⟨false, env, hp.fresh, hi, hd, ha, hc, rfl⟩, ⟨true, env, hp.fresh, hi, hd, ha, hc, rfl⟩]

/-! ## The calls of the node's own duties -/

open Classical in
/-- **The call of `.attest`**: the FG update at a public time, when the AC gives a source. -/
theorem attestLog_calls (L : Local ep p) : logCalls (actLog L .attest).2 =
    if (params L).toParams.IsPublic L.time then
      ((Node.acToFG L.node L.time).2.2.map fun B => FGLabel.attest B
        (((Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key
          B).map Prod.fst)).toList
    else [] := by
  by_cases hp : (params L).toParams.IsPublic L.time
  · simp only [actLog, hp, not_true_eq_false, ite_true, ite_false]
    have h₀ : ∀ e, logCalls (entries L (.duty .attest) ((Node.acToFG L.node L.time).1,
        [(Node.acToFG L.node L.time).2.1]) ++ e) = logCalls e := logCalls_append _
    cases (Node.acToFG L.node L.time).2.2 with
    | none => rfl
    | some B =>
      dsimp only [Option.map_some, Option.toList_some]
      split <;> rename_i h <;> rw [h₀, h] <;> rfl
  · simp only [actLog, hp, not_false_eq_true, ite_true, ite_false]
    rfl

theorem attest_mem_attestLog {L : Local ep p} {src signed} :
    FGLabel.attest src signed ∈ logCalls (actLog L .attest).2 ↔
      (params L).toParams.IsPublic L.time ∧ (Node.acToFG L.node L.time).2.2 = some src ∧
        signed = ((Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record
          L.key src).map Prod.fst := by
  classical
  rw [attestLog_calls]
  split
  · refine (Option.mem_toList.trans Option.mem_map).trans
      ⟨fun ⟨B, hB, he⟩ => ?_, fun ⟨_, hB, he⟩ => ⟨src, hB, he ▸ rfl⟩⟩
    cases he
    exact ⟨‹_›, hB, rfl⟩
  · exact ⟨nofun, fun h => absurd h.1 ‹_›⟩

theorem attestLog_length (L : Local ep p) : (logCalls (actLog L .attest).2).length ≤ 1 := by
  classical
  rw [attestLog_calls]
  split
  · cases (Node.acToFG L.node L.time).2.2 <;> first | exact Nat.zero_le _ | exact le_rfl
  · exact Nat.zero_le _

/-- The other duties that handle no object log no FG call. -/
theorem ownLog_calls (L : Local ep p) {d : Duty} (hr : d ≠ .retry) (ha : d ≠ .attest)
    (hi : ∀ t, d = .receive t → L.inbox = []) : logCalls (actLog L d).2 = [] := by
  cases d with
  | retry => exact absurd rfl hr
  | attest => exact absurd rfl ha
  | receive t => simp only [actLog, hi t rfl]; rfl
  | propose s => simp only [actLog]; split <;> rfl
  | _ => rfl

/-! ## Processed and signed attestations -/

/-- An FG attestation object signed by an honest validator carries an attestation of `A`. -/
def FgOk (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (x : Object p.n) : Prop :=
  ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a

theorem fgOk_iff {A : FG.Att p.n → Prop} {hon : Fin p.n → Prop} {x : Object p.n} :
    FgOk A hon x ↔ ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a :=
  Iff.rfl

theorem FgOk.mono {A A' : FG.Att p.n → Prop} {hon hon' : Fin p.n → Prop} {x : Object p.n}
    (h : FgOk A hon x) (hA : ∀ a, A a → A' a) (hh : ∀ k, hon' k → hon k) : FgOk A' hon' x :=
  fun a hm hs hk => hA a (h a hm hs (hh _ hk))

section Labels

variable {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop} {hon : Fin P.n → Prop}
  {ℓs : List (FGLabel P ACP)}

/-- Every attestation that the calls process with an honest signer is in `A`. -/
def CallsOk (A : FG.Att P.n → Prop) (hon : Fin P.n → Prop) (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a

theorem callsOk_iff : CallsOk A hon ℓs ↔ ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a := Iff.rfl

/-- The attestations that the calls sign. -/
def signedIn (ℓs : List (FGLabel P ACP)) (a : FG.Att P.n) : Prop :=
  ∃ src, FGLabel.attest src (some a) ∈ ℓs

theorem signedIn_iff {a : FG.Att P.n} :
    signedIn ℓs a ↔ ∃ src, FGLabel.attest src (some a) ∈ ℓs := Iff.rfl

theorem CallsOk.nil : CallsOk (ACP := ACP) A hon [] := List.forall_mem_nil _

end Labels

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
