module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

public section

/-! # PTC pool frames

The PTC analogue of `HeadFrame`'s `grow` and `logged` (HeadRelayFrame.lean): through a node's
local actions and call log, the PTC pool only grows, and every new entry is admitted by a logged
non-restart AC call that receives it (it was not held before and is held after), or emits it. At
the AC level a non-restart call adds only the received or emitted ballot, stamped at the call
(`AC.ptc_step`). -/

namespace Consensus.EpbsGoldilocks
namespace AC

variable {sp : Goldilocks.AC.ACParams}

private theorem optimistic_ptc' (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_ptc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (tryHead sp A Φ t i).1.ptc = A.ptc := by
  unfold tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split
  · rfl
  · rw [optimistic_ptc']
    rfl

/-- The call receives the PTC ballot `v`, or emits it in its own slot. -/
private def PtcInput (t : Time) (call : (epbsAC sp).Call) (es : List (Em sp))
    (v : PtcVote sp.n) : Prop :=
  call = .message (.ptc v) ∨ v.slot = sp.slot t ∧ ∃ em ∈ es, em.msg = .ptc v

/-- **What a non-restart AC call does to the PTC pool**: it keeps the pool and neither receives nor
emits a PTC ballot, or it receives the one ballot that is its input. -/
private theorem ptc_step_cases (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    let R := (epbsAC sp).step i A Φ t call
    (R.1.ptc = A.ptc ∧ ∀ a, ¬ (call = .message (.ptc a) ∨ ∃ em ∈ R.2, em.msg = .ptc a)) ∨
      ∃ v, R.1.ptc = A.ptc.receive sp t (fun _ => True) v ∧ PtcInput t call R.2 v ∧
        ∀ a, call = .message (.ptc a) ∨ (∃ em ∈ R.2, em.msg = .ptc a) → a = v := by
  classical
  have head {B : State sp.n} {Ψ : Frame sp.n} {a} :
      ¬ ∃ em ∈ (tryHead sp B Ψ t i).2, em.msg = .ptc a := by
    rintro ⟨em, he, hm⟩
    obtain ⟨v, hv⟩ := tryHead_emits _ _ _ _ _ em he
    cases hv.symm.trans hm
  cases call with
  | tick =>
    change ((tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc = _ ∧ ∀ a, ¬ (_ ∨ ∃ em ∈
      (tick sp (eraseState A) (eraseFrame Φ) t i).2, _)) ∨ ∃ v,
      (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc = _ ∧
        PtcInput t _ (tick sp (eraseState A) (eraseFrame Φ) t i).2 v ∧ ∀ a, (_ ∨ ∃ em ∈
          (tick sp (eraseState A) (eraseFrame Φ) t i).2, _) → _
    unfold tick
    dsimp only
    split
    · exact .inl ⟨rfl, by simp⟩
    split
    · exact .inl ⟨tryHead_ptc .., fun a h => h.elim nofun head⟩
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).ptc = A.ptc := by
        unfold regular record
        dsimp only
        split_ifs <;> (try split) <;> (try split_ifs) <;> rfl
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · refine .inr ⟨_, ?pool, .inr ⟨rfl, _, List.mem_singleton_self _, rfl⟩, fun a h => ?_⟩
        case pool => rw [← hU]; rfl
        obtain ⟨em, he, hm⟩ := h.resolve_left nofun
        rw [List.mem_singleton.mp he] at hm
        exact (Message.ptc.inj hm).symm
      · exact .inl ⟨hU, by simp⟩
    · exact .inl ⟨rfl, by simp⟩
  | proposal =>
    refine .inl ⟨?_, fun a h => h.elim nofun fun ⟨_, he, _⟩ => nomatch he⟩
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.ptc = A.ptc
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG => exact .inl ⟨rfl, fun a h => h.elim nofun fun ⟨_, he, _⟩ => nomatch he⟩
  | message m =>
    have hm : ((epbsAC sp).step i A Φ t (.message m)).1.ptc =
      (receive sp (eraseState A) t m).ptc := (tryHead_ptc ..).trans (optimistic_ptc' ..)
    cases m with
    | ptc v => exact .inr ⟨v, hm, .inl rfl, fun a h => h.elim (by rintro ⟨⟩; rfl) (head · |>.elim)⟩
    | _ =>
      refine .inl ⟨hm.trans ?_, fun a h => h.elim nofun head⟩
      dsimp only [receive]
      try split
      all_goals rfl
  | block B =>
    refine .inl ⟨(tryHead_ptc ..).trans ((optimistic_ptc' ..).trans ?_),
      fun a h => h.elim nofun head⟩
    split <;> rfl
  | restart => exact absurd rfl hc

/-- **A non-restart AC call grows the PTC pool and adds only its received or emitted ballot**,
stamped at the call and not held before. -/
theorem ptc_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.ptc, x ∈ ((epbsAC sp).step i A Φ t call).1.ptc) ∧
      ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.ptc, x ∉ A.ptc → x.2 = t ∧
        (¬ ∃ u, (x.1, u) ∈ A.ptc) ∧
        (call = .message (.ptc x.1) ∨
          ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .ptc x.1) := by
  rcases ptc_step_cases A Φ t i call hc with ⟨h, -⟩ | ⟨v, h, hv, -⟩ <;> rw [h]
  · exact ⟨fun _ => id, fun _ hx hn => absurd hx hn⟩
  · obtain ⟨hg, hn, -⟩ := receive_pool A.ptc t v
    refine ⟨hg, fun x hx hxn => ?_⟩
    obtain ⟨rfl, -, hv'⟩ := hn x hx hxn
    exact ⟨rfl, fun ⟨u, hu⟩ => hv' (List.mem_map_of_mem hu), hv.imp_right And.right⟩

/-- The PTC pool's ballots are distinct. -/
def PtcNodup {n : Nat} (A : State n) : Prop := (A.ptc.map Prod.fst).Nodup

theorem ptcNodup_iff {n : Nat} {A : State n} : PtcNodup A ↔ (A.ptc.map Prod.fst).Nodup :=
  Iff.rfl

theorem counts_mono {n : Nat} {α : Type} {P Q : Pool n α} {v : Ballot n α} (h : P.counts v)
    (hs : ∀ x ∈ P, x ∈ Q) : Q.counts v := by
  have hm : ∀ w ∈ P.map Prod.fst, w ∈ Q.map Prod.fst := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨x, hs x hx, rfl⟩
  rcases h with h | ⟨a, ha, b, hb, hr⟩
  · exact Or.inl (hm _ h)
  · exact Or.inr ⟨a, hm _ ha, b, hm _ hb, hr⟩

/-- **A non-restart AC call keeps the PTC ballots distinct, adds only ballots of slot at most its
own, and leaves a PTC ballot it receives in its window, or emits, counted.** -/
theorem ptc_step_inv (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (PtcNodup A → PtcNodup ((epbsAC sp).step i A Φ t call).1) ∧
      (∀ x ∈ ((epbsAC sp).step i A Φ t call).1.ptc, x ∉ A.ptc → x.1.slot ≤ sp.slot t) ∧
      (PtcNodup A → ∀ a, sp.slot t ≤ a.slot + 1 →
        (call = .message (.ptc a) ∧ a.slot ≤ sp.slot t ∨
          ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .ptc a) →
        ((epbsAC sp).step i A Φ t call).1.ptc.counts a) := by
  unfold PtcNodup
  rcases ptc_step_cases A Φ t i call hc with ⟨hp, hno⟩ | ⟨v, hp, hv, hall⟩ <;> rw [hp]
  · exact ⟨id, fun _ hx hn => absurd hx hn, fun _ a _ h => (hno a (h.imp_left And.left)).elim⟩
  · obtain ⟨-, hn, hd⟩ := receive_pool A.ptc t v
    refine ⟨fun h => (hd h).1, fun x hx hxn => ?_, fun hA a ha h => ?_⟩
    · obtain ⟨rfl, hs, -⟩ := hn x hx hxn
      exact hs
    · obtain rfl := hall a (h.imp_left And.left)
      refine (hd hA).2 (h.elim And.right fun ⟨em, he, hm⟩ => ?_) ha
      rcases hv with rfl | ⟨hs, -⟩
      · obtain ⟨_, hw⟩ := tryHead_emits _ _ _ _ _ em he
        cases hw.symm.trans hm
      · exact hs.le

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- A logged AC call admits the PTC ballot `v`: it emits it, or, not a restart, it holds `v`
after and not before. -/
def PtcAdmit {sp : Goldilocks.AC.ACParams} (v : PtcVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc))

theorem ptcAdmit_iff {sp : Goldilocks.AC.ACParams} {v : PtcVote sp.n} {e : LogEntry sp} :
    PtcAdmit v e ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨
      (ℓ.call ≠ .restart ∧ ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc)) :=
  Iff.rfl

/-- A logged AC call that receives or emits the PTC ballot `a`. -/
def PtcEntry {sp : Goldilocks.AC.ACParams} (a : PtcVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.ptc a) ∨ ∃ em ∈ ℓ.emits, em.msg = .ptc a)

theorem ptcEntry_iff {sp : Goldilocks.AC.ACParams} {a : PtcVote sp.n} {e : LogEntry sp} :
    PtcEntry a e ↔
      ∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message (.ptc a) ∨ ∃ em ∈ ℓ.emits, em.msg = .ptc a) :=
  Iff.rfl

/-- The node's clock is in `[0, t]`. -/
def TimeOk (t : Time) (L : Local ep p) : Prop := 0 ≤ L.time ∧ L.time ≤ t

theorem timeOk_iff {t : Time} {L : Local ep p} : TimeOk t L ↔ 0 ≤ L.time ∧ L.time ≤ t := Iff.rfl

/-- Every PTC entry has a stamp from time `0` on, and a slot at most its stamp's. -/
def PtcSlotOk (L : Local ep p) : Prop :=
  ∀ x ∈ L.node.ac.ptc, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2

theorem ptcSlotOk_iff {L : Local ep p} :
    PtcSlotOk L ↔ ∀ x ∈ L.node.ac.ptc, 0 ≤ x.2 ∧ x.1.slot ≤ (params L).slot x.2 := Iff.rfl

/-- **PTC pool frame** up to time `t`: from `L` to `U` with log `log`, the PTC pool grows, every
new entry is admitted by a logged call, the clock stays in `[0, t]`, the entries keep their slot
bound and stay distinct, and every logged receipt or emission of a ballot whose slot window
contains `t` leaves it counted. -/
structure PtcFrame (t : Time) (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  pgrow : ∀ x ∈ L.node.ac.ptc, x ∈ U.node.ac.ptc
  padmit : ∀ x ∈ U.node.ac.ptc, x ∉ L.node.ac.ptc → ∃ e ∈ log, PtcAdmit x.1 e
  ppost : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ U.node.ac.ptc
  pbound : TimeOk t L → TimeOk t U
  pslot : TimeOk t L → PtcSlotOk L → PtcSlotOk U
  pnodup : PtcNodup L.node.ac → PtcNodup U.node.ac
  phit : TimeOk t L → PtcNodup L.node.ac → ∀ a : PtcVote p.n, (params L).slot t ≤ a.slot + 1 →
    ∀ e ∈ log, PtcEntry a e → U.node.ac.ptc.counts a

/-- A change that keeps the PTC pool and the clock, with a log of FG calls. -/
private theorem PtcFrame.of_eq {t : Time} {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.ptc = L.node.ac.ptc) (ht : U.time = L.time := by rfl)
    (hlog : ∀ e ∈ log, e.acPost.ptc = L.node.ac.ptc ∧ ∃ f, e.cut = .fg f := by
      exact List.forall_mem_nil _) : PtcFrame t L U log := by
  refine ⟨fun _ hx => h ▸ hx, fun _ hx hn => absurd (h ▸ hx) hn,
    fun e he x hx => h ▸ (hlog e he).1 ▸ hx, fun hb => ?_, fun _ hs x hx => hs x (h ▸ hx),
    fun hn => ?_, fun _ _ a _ e he ⟨ℓ, hℓ, _⟩ => ?_⟩
  · unfold TimeOk
    rwa [ht]
  · unfold PtcNodup
    rwa [h]
  · obtain ⟨f, hf⟩ := (hlog e he).2
    cases hf.symm.trans hℓ

private theorem PtcFrame.append {t : Time} {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : PtcFrame t L U pre) (k : PtcFrame t U W post) :
    PtcFrame t L W (pre ++ post) := by
  refine ⟨fun x hx => k.pgrow x (h.pgrow x hx), fun x hx hn => ?_, fun e he x hx => ?_,
    fun hb => k.pbound (h.pbound hb), fun hb hs => k.pslot (h.pbound hb) (h.pslot hb hs),
    fun hn => k.pnodup (h.pnodup hn), fun hb hn a ha e he hE => ?_⟩
  · by_cases hU : x ∈ U.node.ac.ptc
    · obtain ⟨e, he, hE⟩ := h.padmit x hU hn
      exact ⟨e, List.mem_append_left _ he, hE⟩
    · obtain ⟨e, he, hE⟩ := k.padmit x hx hU
      exact ⟨e, List.mem_append_right _ he, hE⟩
  · rcases List.mem_append.mp he with he | he
    · exact k.pgrow x (h.ppost e he x hx)
    · exact k.ppost e he x hx
  · rcases List.mem_append.mp he with he | he
    · exact counts_mono (h.phit hb hn a ha e he hE) k.pgrow
    · exact k.phit (h.pbound hb) (h.pnodup hn) a ha e he hE

/-- An AC call other than a restart, at a time `τ` in `[0, t]`. -/
private theorem PtcFrame.acCall {t τ : Time} {L U : Local ep p} (g : Origin p.n)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (hτ : TimeOk t L → 0 ≤ τ ∧ τ ≤ t)
    (hwin : ∀ a, c = .message (.ptc a) → a.slot ≤ (params L).slot τ)
    (hU : U.node = (Goldilocks.Node.acCall L.key L.node τ c).1 := by rfl)
    (ht : U.time = L.time := by rfl) :
    PtcFrame t L U [CallLog.acEntry g L.key L.node τ c] := by
  obtain ⟨hg, hn⟩ := ptc_step (sp := params L) L.node.ac (Goldilocks.Node.frame L.node) τ L.key c hc
  obtain ⟨hd, hs, hi⟩ :=
    ptc_step_inv (sp := params L) L.node.ac (Goldilocks.Node.frame L.node) τ L.key c hc
  have e : U.node.ac = ((epbsAC (params L)).step L.key L.node.ac (Goldilocks.Node.frame L.node)
    τ c).1 := congrArg (·.ac) hU
  rw [← e] at hg hn hd hs hi
  refine ⟨hg, fun x hx hxn => ⟨_, List.mem_singleton_self _, _, rfl, ?_⟩, ?_, fun hb => ?_, ?_, hd,
    ?_⟩
  · obtain ⟨-, hnu, h | h⟩ := hn x hx hxn
    · rw [e] at hx
      exact .inr ⟨hc, hnu, x.2, hx⟩
    · exact .inl h
  · exact List.forall_mem_singleton.mpr fun x hx => e ▸ hx
  · unfold TimeOk
    rwa [ht]
  · intro hb hL x hx
    by_cases hxn : x ∈ L.node.ac.ptc
    · exact hL x hxn
    · obtain ⟨hx2, -⟩ := hn x hx hxn
      exact hx2 ▸ ⟨(hτ hb).1, hs x hx hxn⟩
  · intro hb hL a ha
    refine List.forall_mem_singleton.mpr fun ⟨ℓ, hℓ, hcall⟩ => ?_
    cases hℓ
    exact hi hL a ((ProtocolBlocks.slot_mono (params L) (hτ hb).1 (hτ hb).2).trans ha)
      (hcall.imp_left fun h => ⟨h, hwin a h⟩)

/-- **The frame up to `t` is an invariant of a node's steps**, for the duties at times in
`[0, t]`. -/
private theorem ptcFrame_inv (t : Time) (L₀ : Local ep p) :
    LogDutyInv L₀ (fun d => ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) AnyObj
      (PtcFrame t L₀) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := {h with}
  start u hu h := {h with pbound := fun _ => hu u (.inl rfl)}
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | message o m hm g =>
      refine .acCall g (.message m) nofun id fun a ha => ?_
      cases ha
      obtain ⟨o, -, -, hm, -, -, hf, -⟩ := hm.object
      exact Nat.le_of_not_lt fun hlt => hf (.inr (.inl ⟨a, hm, hlt⟩))
    | attestation => exact .of_eq rfl rfl (List.forall_mem_singleton.mpr ⟨rfl, _, rfl⟩)
    | block o ds B d _ _ _ _ hs g =>
      have fgCall (acc) (M : Local ep p) (hM : M.node.ac.ptc = L.node.ac.ptc)
          (ht : M.time = L.time) : PtcFrame t L M [⟨g, .fg (.block B acc), (declared L d).node.ac,
            (declared L d).node.ac⟩] := .of_eq hM ht (List.forall_mem_singleton.mpr
        ⟨rfl, _, rfl⟩)
      rcases CallLog.onBlock_cases (S := declared L d) hs with ⟨_, h⟩ | ⟨fg, _, h⟩ <;> rw [h]
      · exact fgCall false _ rfl rfl
      · exact (fgCall true {L with node := {(declared L d).node with fg := fg}} rfl rfl).append
          (.acCall g (.block B) nofun id nofun)
    | _ => exact .of_eq rfl
  own {L _ _ _ _} s hd h := by
    refine h.append ?_
    cases s with
    | tick u => exact .acCall (.duty (.tick u)) .tick nofun (fun _ => hd u (.inr rfl)) nofun
    | proposal s => exact .acCall (.duty (.propose s)) .proposal nofun id nofun
    | toFG => exact .acCall (.duty .attest) .toFG nofun id nofun
    | record => exact .of_eq rfl rfl (List.forall_mem_singleton.mpr ⟨rfl, _, rfl⟩)
    | offer => exact .of_eq rfl

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem ptcFrame_eventInd (t : Time) (y : W) (nd : CallLog.EngineNode ep E) :
    CallLog.EventInd ρ y (fun d => ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) nd
      fun U _ ℓ _ => PtcFrame t nd.st U.st ℓ :=
  (ptcFrame_inv t nd.st).eventInd ((CallLog.digestsOk_iff _ _).mpr fun _ _ _ => trivial)

/-- A duty step's PTC frame, its tick or receipt time in `[0, t]`. -/
theorem PtcFrame.dutyStep {t : Time} (y : W) (nd : CallLog.EngineNode ep E) (d : Duty)
    (hd : ∀ u, d = .receive u ∨ d = .tick u → 0 ≤ u ∧ u ≤ t) :
    PtcFrame t nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st (CallLog.dutyStepLog ρ y nd d).2 :=
  (ptcFrame_eventInd ρ t y nd).duty hd (R := []) (ℓ := []) (.of_eq rfl)

/-- **A tick event's PTC frame.** -/
theorem PtcFrame.tick {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E) :
    PtcFrame t nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  have h₀ : PtcFrame t nd.st ((protoOf (epbsFamily ep) E).clock nd.st t (mempool ρ.inbox y t)) [] :=
    {PtcFrame.of_eq (L := nd.st) (U := nd.st) rfl with pbound := fun _ => ⟨ht, le_rfl⟩}
  by_cases hw : E.awake y t = true
  · exact (ptcFrame_eventInd ρ t y nd).tick hw
      (fun d hd u hu => by rw [duty_time (.inl hd) hu]; exact ⟨ht, le_rfl⟩) h₀
  · rw [CallLog.tickLog_of_asleep hw]
    exact h₀

/-- **A delivery event's PTC frame.** -/
theorem PtcFrame.deliver {t : Time} (ht : 0 ≤ t) (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) :
    PtcFrame t nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 :=
  (ptcFrame_eventInd ρ t y nd).deliver (fun d hd u hu => by
    rw [duty_time (.inr hd) hu]; exact ⟨ht, le_rfl⟩) (.of_eq rfl)

end Engine

end Family

end Consensus.EpbsGoldilocks

end
