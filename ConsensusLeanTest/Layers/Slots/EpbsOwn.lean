module
public import ConsensusLeanTest.Layers.Slots.EpbsBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # An ePBS node does not have its own vote before it casts it

`own_after`: if a node holds its own HEAD vote of the slot at a call, it has voted in this slot.
A vote inside a message that comes in was sent in an earlier event, and what the node sends in the
same event it has cast before. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Family Wire

/-- No HEAD vote of this signer and slot. -/
@[expose] def Other {n : Nat} (k : Fin n) (s : Nat) (m : Message n) : Prop := ∀ y, m = .head y → y.signer = k → y.slot ≠ s

section Call
variable {sp : Goldilocks.AC.ACParams} {k : Fin sp.n} {t : Time} {A : State sp.n}

/-- **One call** of a node that has not voted in the slot and has no own vote of it: then this stays so, or it votes. -/
theorem step_own (h : A.voted = (sp.slot t : Int) ∨ Pooled A (Other k (sp.slot t))) (Φ : Frame sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hm : A.voted ≠ (sp.slot t : Int) → ∀ m, c = .message m → Other k (sp.slot t) m) :
    ((taking A t c).voted ≠ (sp.slot t : Int) → Pooled (taking A t c) (Other k (sp.slot t))) ∧
      let R := (epbsAC sp).step k A Φ t c
      (R.1.voted = (sp.slot t : Int) ∨ Pooled R.1 (Other k (sp.slot t)) ∧ ∀ e ∈ R.2, Other k (sp.slot t) e.msg) := by
  have ev : (taking A t c).voted = A.voted := by
    cases c with
    | message m => exact (receive_guards (eraseState A) m).1
    | block B => unfold taking; dsimp only; split <;> rfl
    | _ => rfl
  have casts := step_casts k A Φ t c
  have ptc : ∀ y : PtcVote sp.n, Other k (sp.slot t) (.ptc y) := fun _ _ h => by cases h
  refine ⟨fun hv => ?_, ?_⟩
  · rw [ev] at hv
    have hA := h.resolve_left hv
    cases c with
    | message m =>
      refine ⟨fun a ha => ?_, fun a _ => ptc _⟩
      rcases AC.receive_heads sp ha with ha | ⟨e, -⟩
      · exact hA.1 a ha
      · exact e ▸ hm hv m rfl
    | block B => unfold taking; dsimp only; split <;> exact hA
    | _ => exact hA
  · intro R
    by_cases hR : R.1.voted = (sp.slot t : Int)
    · exact .inl hR
    have hv : A.voted ≠ (sp.slot t : Int) := fun h1 => hR (casts.voted.elim (fun h2 => h2.trans h1) id)
    have he : ∀ e ∈ R.2, Other k (sp.slot t) e.msg := by
      intro e he
      rcases casts.casts e he with ⟨v, -, h1⟩ | ⟨v, h1, -⟩
      · exact absurd h1.noted hR
      · rw [h1]; exact ptc v
    exact .inr ⟨step_pools (h.resolve_left hv) k Φ t c (hm hv) he, he⟩
end Call

section Local
variable {ep : EpbsParams} {p : Model.Public}

/-- The object is an own vote of the slot. -/
private def Bad (k : Fin p.n) (s : Nat) (o : Wire.Object p.n) : Prop := ∃ m, o.msg = .data (.ac m) ∧ ¬ Other k s m ∧ authentic o m

/-- What the calls so far have shown. -/
private def Shown {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (T : Time) (ℓ : List (LogEntry sp)) : Prop :=
  ∀ e ∈ ℓ, ∀ a, e.cut = .ac a → a.call ≠ .restart → (taking e.acPre T a.call).voted ≠ (sp.slot T : Int) → Pooled (taking e.acPre T a.call) (Other k (sp.slot T))

/-- The state of the node, and that no call so far cast an own vote, if it has not voted. -/
private def Free {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (T : Time) (A : State sp.n) (ℓ : List (LogEntry sp)) : Prop :=
  A.voted = (sp.slot T : Int) ∨ Pooled A (Other k (sp.slot T)) ∧ ∀ m, CastIn ℓ m → Other k (sp.slot T) m

/-- What holds in the event, for a node that has voted (`b`), or for one whose queues have no own vote. -/
private def Holding (b : Prop) (k : Fin p.n) (T : Time) (L₀ : Local ep p) (L : Local ep p) (ℓ : List (LogEntry (Family.params L₀))) : Prop :=
  L.key = k ∧ L.time = T ∧ Shown (sp := Family.params L₀) k T ℓ ∧ Free (sp := Family.params L₀) k T L.node.ac ℓ ∧
    (b → L.node.ac.voted = ((Family.params L₀).slot T : Int)) ∧
      (¬ b → (∀ e ∈ L.pending, ¬ Bad k ((Family.params L₀).slot T) e.1) ∧ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, ¬ Bad k ((Family.params L₀).slot T) x)

variable {b : Prop} {k : Fin p.n} {T : Time} {L₀ L U : Local ep p} {ℓ : List (LogEntry (Family.params L₀))}

private theorem Holding.call (N : Goldilocks.NodeState (epbsAC (Family.params L))) (hN : N.ac.voted = L.node.ac.voted ∧ N.ac.heads = L.node.ac.heads ∧ N.ac.ptc = L.node.ac.ptc) (h : Holding b k T L₀ L ℓ) (g)
    (c : (epbsAC (Family.params L)).Call) (hc : c ≠ .restart)
    (hm : L.node.ac.voted ≠ ((Family.params L₀).slot T : Int) → ∀ m, c = .message m → Other k ((Family.params L₀).slot T) m)
    (ℓ₁ ℓ₂ : List (LogEntry (Family.params L))) (hℓ : ∀ e ∈ ℓ₁ ++ ℓ₂, ∀ a, e.cut ≠ .ac a)
    (hkU : U.key = L.key) (htU : U.time = L.time) (hpU : U.pending = L.pending) (hiU : U.inbox = L.inbox) (hU : U.node.ac = (Goldilocks.Node.acCall L.key N T c).1.ac) :
    Holding b k T L₀ U (ℓ ++ (ℓ₁ ++ acEntry g L.key N T c :: ℓ₂)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1
  have h4' : N.ac.voted = ((Family.params L₀).slot T : Int) ∨ Pooled N.ac (Other L.key ((Family.params L₀).slot T)) := by
    unfold Pooled
    rw [hN.1, hN.2.1, hN.2.2]
    exact h4.imp_right And.left
  obtain ⟨s1, s2⟩ := step_own (sp := Family.params L₀) (k := L.key) (t := T) h4' (Goldilocks.Node.frame N) c hc fun hv => hm (hN.1 ▸ hv)
  have mem : ∀ e, e ∈ ℓ ++ (ℓ₁ ++ acEntry g L.key N T c :: ℓ₂) → e ∈ ℓ ∨ e = acEntry g L.key N T c ∨ ∀ a, e.cut ≠ .ac a := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact .inl he
    rcases List.mem_append.1 he with he | he
    · exact .inr (.inr (hℓ e (List.mem_append_left _ he)))
    rcases List.mem_cons.1 he with he | he
    · exact .inr (.inl he)
    · exact .inr (.inr (hℓ e (List.mem_append_right _ he)))
  refine ⟨hkU, htU.trans h2, ?_, ?_, ?_, ?_⟩
  · intro e he a ha hr hv
    rcases mem e he with he | rfl | he
    · exact h3 e he a ha hr hv
    · cases ha
      exact s1 hv
    · exact absurd ha (he a)
  · rw [hU]
    rcases s2 with s2 | ⟨s2, s3⟩
    · exact .inl s2
    by_cases hv : L.node.ac.voted = ((Family.params L₀).slot T : Int)
    · rcases (step_casts (sp := Family.params L₀) L.key N.ac (Goldilocks.Node.frame N) T c).voted with h7 | h7
      · exact .inl (h7.trans (hN.1.trans hv))
      · exact .inl h7
    refine .inr ⟨s2, ?_⟩
    rintro m ⟨e, he, a, ha, x, hx, rfl⟩
    rcases mem e he with he | rfl | he
    · exact (h4.resolve_left hv).2 _ ⟨e, he, a, ha, x, hx, rfl⟩
    · cases ha
      exact s3 x hx
    · exact absurd ha (he a)
  · intro hb
    rw [hU]
    rcases (step_casts (sp := Family.params L₀) L.key N.ac (Goldilocks.Node.frame N) T c).voted with h7 | h7
    · exact h7.trans (hN.1.trans (h5 hb))
    · exact h7
  · rw [hpU, hiU]; exact h6

/-- Without a call of the chain nothing changes. -/
private theorem Holding.quiet (h : Holding b k T L₀ L ℓ) (ℓ' : List (LogEntry (Family.params L))) (hℓ : ∀ e ∈ ℓ', ∀ a, e.cut ≠ .ac a)
    (hU : U.node.ac.voted = L.node.ac.voted ∧ U.node.ac.heads = L.node.ac.heads ∧ U.node.ac.ptc = L.node.ac.ptc) (hkU : U.key = L.key) (htU : U.time = L.time)
    (hpU : ¬ b → ∀ e ∈ U.pending, ¬ Bad k ((Family.params L₀).slot T) e.1) (hiU : ¬ b → ∀ e ∈ U.inbox, ∀ x ∈ e.1.parts, ¬ Bad k ((Family.params L₀).slot T) x) :
    Holding b k T L₀ U (ℓ ++ ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have mem : ∀ e, e ∈ ℓ ++ ℓ' → ∀ a, e.cut = .ac a → e ∈ ℓ := fun e he a ha => (List.mem_append.1 he).elim id fun he => absurd ha (hℓ e he a)
  refine ⟨hkU.trans h1, htU.trans h2, fun e he a ha => h3 e (mem e he a ha) a ha, ?_, fun hb => hU.1.trans (h5 hb), fun hb => ⟨hpU hb, hiU hb⟩⟩
  refine h4.imp (hU.1.trans ·) fun ⟨h7, h8⟩ => ⟨?_, fun m ⟨e, he, a, ha, x⟩ => h8 m ⟨e, mem e he a ha, a, ha, x⟩⟩
  unfold Pooled
  rw [hU.2.1, hU.2.2]
  exact h7

private theorem no_call : ∀ e ∈ ([] ++ [] : List (LogEntry (Family.params L))), ∀ a, e.cut ≠ .ac a := fun _ he => absurd he List.not_mem_nil
private theorem no_call' : ∀ e ∈ ([] : List (LogEntry (Family.params L))), ∀ a, e.cut ≠ .ac a := fun _ he => absurd he List.not_mem_nil
private theorem fg_call {e : LogEntry (Family.params L)} (h : ∀ a, e.cut ≠ .ac a) : ∀ e' ∈ [e], ∀ a, e'.cut ≠ .ac a := fun _ he => List.mem_singleton.1 he ▸ h
private theorem no_message {N : Local ep p} {c : (epbsAC (Family.params N)).Call} (h : ∀ m, c ≠ .message m) {q : Prop} {Q : Message p.n → Prop} : q → ∀ m, c = .message m → Q m := fun _ m e => absurd e (h m)

private theorem Holding.message {o m} (h : Holding b k L.time L₀ L ℓ) (hs : Source (fun o _ => b ∨ ¬ Bad k ((Family.params L₀).slot L.time) o) L o m) {g} :
    Holding b k L.time L₀ (publish L o (Goldilocks.Node.onMessage L.key L.node L.time m)) (ℓ ++ entries L g (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  obtain ⟨x, _, -, hx, ha, -, -, hok⟩ := hs.object
  have hm : L.node.ac.voted ≠ ((Family.params L₀).slot L.time : Int) → Other k ((Family.params L₀).slot L.time) m := fun hv => by
    by_contra hm
    exact hok.elim (fun hb => hv (h.2.2.2.2.1 hb)) fun hn => hn ⟨m, hx, hm, ha⟩
  exact h.call L.node ⟨rfl, rfl, rfl⟩ g (.message m) (fun e => by cases e) (fun hv m' e => by injection e with e; exact e ▸ hm hv) [] [] no_call rfl rfl rfl rfl rfl

private theorem Holding.block {o : Wire.Object p.n} {B : Beacon p.n} {d} (h : Holding b k L.time L₀ L ℓ) (hs : ¬ (Family.params L).slot L.time < B.slot) {g} :
    Holding b k L.time L₀ (publish (declared L d) (some o) (Goldilocks.Node.onBlock L.key (declared L d).node L.time B)) (ℓ ++ entries (declared L d) g (Goldilocks.Node.onBlock L.key (declared L d).node L.time B)) := by
  rcases onBlock_cases (S := declared L d) hs with ⟨-, e⟩ | ⟨fg, -, e⟩ <;> rw [e]
  · exact h.quiet _ (fg_call fun a e => by cases e) ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb => (h.2.2.2.2.2 hb).1) fun hb => (h.2.2.2.2.2 hb).2
  · exact h.call { (declared L d).node with fg := fg } ⟨rfl, rfl, rfl⟩ g (.block B) (fun e => by cases e) (no_message fun m e => by cases e) [⟨g, .fg (.block B true), (declared L d).node.ac, (declared L d).node.ac⟩] []
      (fg_call fun a e => by cases e) rfl rfl rfl rfl rfl

private theorem holding_inv (b : Prop) (k : Fin p.n) (T : Time) (L₀ : Local ep p) :
    LogDutyInv L₀ (DutyAt T) (fun o _ => b ∨ ¬ Bad k ((Family.params L₀).slot T) o) (Holding b k T L₀) where
  pending h e he := by
    by_cases hb : b
    · exact .inl hb
    · exact .inr ((h.2.2.2.2.2 hb).1 e he)
  inbox h e he x hx := by
    by_cases hb : b
    · exact .inl hb
    · exact .inr ((h.2.2.2.2.2 hb).2 e he x hx)
  drain h := h
  start t ht h := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, ht t (.inr rfl), h3, h4, h5, fun hb => ⟨(h6 hb).1, nofun⟩⟩
  step {L _ ℓ _} s h := by
    have hq := h.2.2.2.2.2
    obtain rfl : L.time = T := h.2.1
    cases s with
    | message o m hs g => exact h.message hs
    | block o ds B d _ _ _ _ hs g => exact h.block hs
    | attestation => exact h.quiet _ (fg_call fun a e => by cases e) ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb => (hq hb).1) fun hb => (hq hb).2
    | defer o ds pd ho _ hpd _ =>
      refine h.quiet _ no_call' ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb e he => ?_) fun hb => (hq hb).2
      rcases (hpd e).1 he with he | rfl
      · exact (hq hb).1 e he
      · exact ho.resolve_left hb
    | take o ds pd _ _ hpd _ => exact h.quiet _ no_call' ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb e he => (hq hb).1 e (hpd he)) fun hb => (hq hb).2
    | drop e _ =>
      classical
      exact h.quiet _ no_call' ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb e he => (hq hb).1 e (List.erase_subset he)) fun hb => (hq hb).2
    | _ => exact h.quiet _ no_call' ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb => (hq hb).1) fun hb => (hq hb).2
  own {L _ _ ℓ _} s hd h := by
    have hq := h.2.2.2.2.2
    obtain rfl : L.time = T := h.2.1
    cases s with
    | tick t =>
      obtain rfl : t = L.time := hd t (.inl rfl)
      exact h.call L.node ⟨rfl, rfl, rfl⟩ (.duty (.tick L.time)) .tick (fun e => by cases e) (no_message fun m e => by cases e) [] [] no_call rfl rfl rfl rfl rfl
    | proposal s =>
      exact h.call L.node ⟨rfl, rfl, rfl⟩ (.duty (.propose s)) .proposal (fun e => by cases e) (no_message fun m e => by cases e) [] [] no_call (U := { L with node := (Goldilocks.Node.acProposal L.node L.time).1 }) rfl rfl rfl rfl rfl
    | toFG =>
      exact h.call L.node ⟨rfl, rfl, rfl⟩ (.duty .attest) .toFG (fun e => by cases e) (no_message fun m e => by cases e) [] [] no_call (U := { L with node := (Goldilocks.Node.acToFG L.node L.time).1 }) rfl rfl rfl rfl rfl
    | record => exact h.quiet _ (fg_call fun a e => by cases e) ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb => (hq hb).1) fun hb => (hq hb).2
    | offer => exact h.quiet _ no_call' ⟨rfl, rfl, rfl⟩ rfl rfl (fun hb => (hq hb).1) fun hb => (hq hb).2

variable {V : Type} [Fintype V]

/-- What the node sent so far it cast, and `Holding`. -/
private def Runs {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V) (T : Time) (nd₀ nd : EngineNode ep E) (R : List (Model.protoOf (epbsFamily ep) E).Object) (ℓ : List (LogEntry (Family.params nd₀.st)))
    (cs : List (Model.protoOf (epbsFamily ep) E).Object) : Prop :=
  (Waits nd₀.st nd.st ℓ ∧ ∀ o ∈ R ++ cs, ∀ m : Message (Model.pubOf E).n, Ballot m → o.msg = .data (.ac m) → CastIn (sp := Family.params nd₀.st) ℓ m) ∧
    ∃ b, Holding b (ρ.ownKey y) T nd₀.st nd.st ℓ

private theorem runs_ind {E : Env V} (ρ : Model.Run (epbsFamily ep) E) (y : V) (T : Time) (nd₀ : EngineNode ep E) : EventInd ρ y (DutyAt T) nd₀ (Runs ρ y T nd₀) where
  record nd R ℓ c cs d h := by
    obtain ⟨h1, b, h2⟩ := h
    refine ⟨(sent_ind ρ y nd₀).record nd R ℓ c cs d h1, ?_⟩
    by_cases hc : Bad (ρ.ownKey y) ((Family.params nd₀.st).slot T) c
    · -- the node has cast this vote
      obtain ⟨m, hm, ho, -⟩ := hc
      have hb : Ballot m := by
        by_contra hb
        exact ho fun y e => absurd (.inl ⟨y, e⟩) hb
      have hv : nd.st.node.ac.voted = ((Family.params nd₀.st).slot T : Int) :=
        h2.2.2.2.1.resolve_right fun h => ho (h.2 m (h1.2 c (List.mem_append_right _ List.mem_cons_self) m hb hm))
      have h3 : Holding True (ρ.ownKey y) T nd₀.st nd.st ℓ := ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, fun _ => hv, fun h => absurd trivial h⟩
      exact ⟨True, (holding_inv True _ T nd₀.st).recordOwn h3 d (.inl trivial)⟩
    · exact ⟨b, (holding_inv b _ T nd₀.st).recordOwn h2 d (.inr hc)⟩
  skip nd R ℓ c cs hc h := ⟨(sent_ind ρ y nd₀).skip nd R ℓ c cs hc h.1, h.2⟩
  act nd R ℓ d hd h := ⟨(sent_ind ρ y nd₀).act nd R ℓ d trivial h.1, let ⟨b, h2⟩ := h.2; ⟨b, (holding_inv b _ T nd₀.st).act h2 hd⟩⟩
  gossip nd R ℓ t h := ⟨(sent_ind ρ y nd₀).gossip nd R ℓ t h.1, h.2⟩
end Local

section Run
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A node that holds its own vote of the slot at a call has voted.** -/
theorem own_after (hv : (epbsSystem ep V).Valid r) {v : V} {k j : Nat} {e} {ℓ} (he : (eventLog r v k)[j]? = some e) (hl : e.cut = .ac ℓ) (hr : ℓ.call ≠ .restart) {a : HeadVote (Fintype.card V)} {t : Time}
    (ha : (a, t) ∈ (taking (sp := paramsOf r v) e.acPre (evtTime r k) ℓ.call).heads) (hk : a.signer = r.2.ownKey v) (hs : a.slot = (paramsOf r v).slot (evtTime r k)) :
    (taking (sp := paramsOf r v) e.acPre (evtTime r k) ℓ.call).voted = (a.slot : Int) := by
  have hx : r.2.ExecutionValid := hv
  by_cases hy : ∃ ev, r.2.events[k]? = some ev ∧ ev.node = v
  swap
  · rw [(event_other (r := r) (y := v) (i := k) fun ev he h => hy ⟨ev, he, h⟩).1] at he
    cases he
  obtain ⟨ev, hev, hy⟩ := hy
  have hlt := (List.getElem?_eq_some_iff.1 hev).1
  have ht := evtTime_of_getElem hev
  have hh : r.2.point.HonestAt v (evtTime r k) := by rw [ht, ← hy]; exact hx.honest_only ev (List.mem_of_getElem? hev)
  have hcut := Family.cutTime_succ_mem hv hlt
  have hmono : r.2.cutTime k ≤ evtTime r k := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono k (k + 1) (Nat.le_succ k) hlt
  have hon : r.2.point.HonestAt v (r.2.cutTime k) := fun hf => hh (r.2.faultyAt_mono hmono hf)
  obtain ⟨s, hs'⟩ : ∃ s, s = (paramsOf r v).slot (evtTime r k) := ⟨_, rfl⟩
  have up : (Reads.atCut r v k).node.ac.voted ≤ (s : Int) := by
    have h1 := (Compat.emitOnce_iff.1 (emitOnce_atCut hv v k hlt.le)).1
    refine h1.trans (hs' ▸ Int.ofNat_le.2 ?_)
    exact ProtocolBlocks.slot_mono (paramsOf r v) (Family.cutTime_nonneg hv hlt.le) hmono
  -- a vote of this slot that the node sent before is noted
  have prior : ∀ {i t' o y}, i < k → r.2.SendsAt v i t' → o ∈ r.2.releasesAt i → o.msg = .data (.ac (.head y)) → authentic o (.head y) → y.slot = s → (Reads.atCut r v k).node.ac.voted = (s : Int) := by
    intro i t' o y hi hsend ho hm hau hy
    exact le_antisymm up (hy ▸ Family.released_head_le_voted r hv hlt.le hi hsend ho y hm hau)
  have signed : ∀ {x : Wire.Object (Fintype.card V)}, Bad (p := Model.pubOf r.1) (r.2.ownKey v) s x → r.2.signerOf x = some v ∧ ∃ y, x.msg = .data (.ac (.head y)) ∧ authentic x (.head y) ∧ y.slot = s := by
    rintro ⟨au, ms, cs⟩ ⟨m, hm, ho, hau⟩
    obtain ⟨y, rfl, h1, h2⟩ : ∃ y, m = .head y ∧ y.signer = r.2.ownKey v ∧ y.slot = s := by
      by_contra hn
      exact ho fun y e h1 h2 => hn ⟨y, e, h1, h2⟩
    refine ⟨?_, y, hm, hau, h2⟩
    change au = .signed y.signer _ at hau
    subst hau
    rw [h1]
    exact congrArg some (r.2.key.apply_symm_apply v)
  have inside : ∀ {x : Wire.Object (Fintype.card V)}, InCl (r.2.stateBefore k v).seen x → Bad (p := Model.pubOf r.1) (r.2.ownKey v) s x → (Reads.atCut r v k).node.ac.voted = (s : Int) := by
    intro x hx' hb
    obtain ⟨h1, y, h2, h3, h4⟩ := signed hb
    obtain ⟨i, hi, t', hsend, ho⟩ := Model.Run.signed_seen_released (rho := r.2) hv hlt.le ((Model.mem_closure_iff _ _).2 (inCl_iff.1 hx')) hon h1
    exact prior hi hsend ho h2 h3 h4
  have cut := wCut_iff.1 (wcut_atCut r hv v k)
  have start : ∀ L : Local ep (Model.pubOf r.1), L.key = r.2.ownKey v → L.time = evtTime r k →
      (L.node.ac.voted = (Reads.atCut r v k).node.ac.voted ∧ L.node.ac.heads = (Reads.atCut r v k).node.ac.heads ∧ L.node.ac.ptc = (Reads.atCut r v k).node.ac.ptc) → L.pending = (Reads.atCut r v k).pending →
      (∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, Bad (p := Model.pubOf r.1) (r.2.ownKey v) s x → (Reads.atCut r v k).node.ac.voted = (s : Int)) → ∃ b, Holding b (r.2.ownKey v) (evtTime r k) (Reads.atCut r v k) L [] := by
    intro L h1 h2 h3 h4 h5
    have hs2 : ((Family.params (Reads.atCut r v k)).slot (evtTime r k) : Int) = (s : Int) := by rw [hs']
    have hs3 : (Family.params (Reads.atCut r v k)).slot (evtTime r k) = s := hs'.symm
    by_cases hv0 : (Reads.atCut r v k).node.ac.voted = (s : Int)
    · exact ⟨True, h1, h2, fun _ h => absurd h List.not_mem_nil, .inl (h3.1.trans (hv0.trans hs2.symm)), fun _ => h3.1.trans (hv0.trans hs2.symm), fun h => absurd trivial h⟩
    refine ⟨False, h1, h2, fun _ h => absurd h List.not_mem_nil, .inr ⟨⟨fun x hx' y e h6 h7 => ?_, fun x _ y e => by cases e⟩, ?_⟩, False.elim, fun _ => ⟨fun e he' hb => ?_, fun e he' x hx' hb => ?_⟩⟩
    · rw [h3.2.1] at hx'
      injection e with e
      subst e
      rw [hs3] at h7
      obtain ⟨i, hi, hci⟩ := held_cast hv hlt.le (z := v) (x := v) (m := .head x.1) (.inl ⟨x.1, x.2, rfl, hx'⟩) (congrArg some h6) hon
      obtain ⟨h8, h9⟩ := cast_released hv (.inl ⟨_, rfl⟩) hci
      exact hv0 (prior hi h8 h9 rfl (by change _ = _; rw [h6]; rfl) h7)
    · rintro m ⟨e, he', -⟩
      exact absurd he' List.not_mem_nil
    · rw [hs3] at hb
      rw [h4] at he'
      exact hv0 (inside (cut.2.1 e (List.mem_append_left _ he')) hb)
    · rw [hs3] at hb
      exact hv0 (h5 e he' x hx' hb)
  have hbox : (Reads.atCut r v k).inbox = [] := by
    refine ((FGProjection.RunCuts.queues_iff r.2).mp (FGProjection.RunCuts.runQueues r.2 k v)).2 ?_
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]
    exact Finset.mem_univ _
  have hkey := key_atCut (r := r) v k
  have hout : ∀ L : Local ep (Model.pubOf r.1), L.outbox = [] → Waits (Reads.atCut r v k) L [] := fun L h c hc => by rw [h] at hc; cases hc
  have hout' : (Reads.atCut r v k).outbox = [] := outbox_nil_atCut r hv v k
  have shown : Shown (sp := paramsOf r v) (r.2.ownKey v) (evtTime r k) (eventLog r v k) := by
    cases ev with
    | restart w t' =>
      obtain rfl : w = v := hy
      have p := (event_path hv w hev rfl).1
      rw [p] at he
      rcases j with _ | j
      · cases Option.some.inj he
        injection hl with hl
        exact absurd (hl ▸ rfl) hr
      · cases he
    | tick w t' =>
      obtain rfl : w = v := hy
      obtain rfl : evtTime r k = t' := ht
      have hw : r.1.awake w (evtTime r k) = true := hx.tick_awake w _ (List.mem_of_getElem? hev)
      have key := (runs_ind r.2 w (evtTime r k) (r.2.stateBefore k w)).tick hw (fun d hd u hu => ?_) ⟨⟨hout _ hout', nofun⟩, start _ hkey rfl ⟨rfl, rfl, rfl⟩ rfl ?_⟩
      · obtain ⟨-, b, h⟩ := key
        unfold eventLog
        simp only [hev, ite_true]
        exact h.2.2.1
      · exact duties_at (.inl hd) u hu
      · intro e he'
        have he' : e ∈ (Reads.atCut r w k).inbox := he'
        rw [hbox] at he'
        cases he'
    | deliver w o t' =>
      obtain rfl : w = v := hy
      obtain rfl : evtTime r k = t' := ht
      have ind := runs_ind r.2 w (evtTime r k) (r.2.stateBefore k w)
      let L₁ : Local ep (Model.pubOf r.1) := (Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r w k) o (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o)
      -- the first duty sets the clock
      have key := ind.duty (d := .receive (evtTime r k)) (fun u hu => by rcases hu with hu | hu <;> cases hu; rfl) (nd := ⟨{ L₁ with time := evtTime r k }, (r.2.stateBefore k w).seen ++ [o]⟩) (R := []) (ℓ := [])
        ⟨⟨hout _ hout', nofun⟩, start _ hkey rfl ⟨rfl, rfl, rfl⟩ rfl ?_⟩
      · have sel : r.2.ownKey w ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role (.receive (evtTime r k))) := by
          change r.2.ownKey w ∈ r.2.sel .localDuty
          rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]
          exact Finset.mem_univ _
        have same : dutyStepLog r.2 w ⟨{ L₁ with time := evtTime r k }, (r.2.stateBefore k w).seen ++ [o]⟩ (.receive (evtTime r k)) = dutyStepLog r.2 w ⟨L₁, (r.2.stateBefore k w).seen ++ [o]⟩ (.receive (evtTime r k)) := by
          unfold dutyStepLog
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true sel), ite_eq_left_of_eq_true _ _ (eq_true sel)]
          rfl
        rw [same] at key
        have key := ind.duties [.release] (fun d hd u hu => by obtain rfl := List.mem_singleton.1 hd; rcases hu with hu | hu <;> cases hu) ((_, _), _) key
        have key := ind.releaseAll none _ _ _ _ (ind.gossip _ _ _ (evtTime r k) key)
        obtain ⟨-, b, h⟩ := key
        unfold eventLog
        simp only [hev, ite_true]
        exact h.2.2.1
      · intro e he' x hx' hb
        rcases List.mem_append.1 he' with he' | he'
        · have he' : e ∈ (Reads.atCut r w k).inbox := he'
          rw [hbox] at he'
          cases he'
        obtain rfl := List.mem_singleton.1 he'
        obtain ⟨h1, y, h2, h3, h4⟩ := signed hb
        obtain ⟨i, t'', hi, hsend, ho⟩ := hx.unforgeable k w o (evtTime r k) hev x hx' w h1 hh
        exact prior hi hsend ho h2 h3 h4
  have := (shown e (List.mem_of_getElem? he) ℓ hl hr)
  rw [← hs] at this
  by_contra hne
  exact (this hne).1 _ ha a rfl hk rfl
end Run

end Consensus.Layers.Slots.EpbsRun
end
