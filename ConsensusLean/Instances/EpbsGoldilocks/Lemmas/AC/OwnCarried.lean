module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

/-! # Carried AC messages along the node's own steps

Every queued candidate carries objects of the node's `seen` list; every AC message a queued
forward carries is in `seen`, or is the node's own emission whose outbox candidate is queued
before it, for a slot it may vote in and not after its clock. The same holds for the bare object
of every networked AC message the node holds (`CQ`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- An AC message object. -/
def IsAC (x : Object p.n) : Prop := ∃ m, x.msg = .data (.ac m)

theorem isAC_iff {x : Object p.n} : IsAC x ↔ ∃ m, x.msg = .data (.ac m) := Iff.rfl

/-- The AC state holds the networked message `m`. -/
def HoldsMsg {n : Nat} (A : State n) : Message n → Prop
  | .head v => ∃ t, (v, t) ∈ A.heads
  | .ptc v => ∃ t, (v, t) ∈ A.ptc
  | .bid b => b ∈ A.offers
  | .envelope e => A.holds e
  | .observation _ => False

theorem holdsMsg_head {n : Nat} {A : State n} {v : HeadVote n} :
    HoldsMsg A (.head v) ↔ ∃ t, (v, t) ∈ A.heads := Iff.rfl

theorem holdsMsg_envelope {n : Nat} {A : State n} {e : Envelope n} :
    HoldsMsg A (.envelope e) ↔ A.holds e := Iff.rfl

theorem not_holdsMsg {n : Nat} {A : State n} (hh : A.heads = []) (hp : A.ptc = [])
    (ho : A.offers = []) (he : A.envelopes = []) (m : Message n) : ¬ HoldsMsg A m := by
  cases m <;> simp [HoldsMsg, State.holds, hh, hp, ho, he]

/-- A state with no more ballots, offers and envelopes holds no more messages. -/
theorem HoldsMsg.of_sub {n : Nat} {A U : State n} {m : Message n} (h : HoldsMsg U m)
    (hh : U.heads ⊆ A.heads) (hp : U.ptc ⊆ A.ptc) (ho : U.offers ⊆ A.offers)
    (he : U.envelopes ⊆ A.envelopes) : HoldsMsg A m := by
  cases m with
  | head v => exact h.imp fun _ h => hh h
  | ptc v => exact h.imp fun _ h => hp h
  | bid b => exact ho h
  | envelope e => exact h.imp fun _ h => he h
  | observation x => exact h

/-- **An AC call holds afterwards** only what it held, its message, or an emission. -/
private theorem holdsMsg_step {sp : Goldilocks.AC.ACParams} (self : Fin sp.n) (A : State sp.n)
    (Ψ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) {m : Message sp.n}
    (h : HoldsMsg ((epbsAC sp).step self A Ψ t c).1 m) : HoldsMsg A m ∨ c = .message m ∨
      ∃ e ∈ ((epbsAC sp).step self A Ψ t c).2, e.msg = m := by
  have hE : ∀ (U : State sp.n) (m : Message sp.n), (∀ x, m ≠ .observation x) →
      (HoldsMsg U m ↔ (epbsAC sp).holdsMsg U m) := by
    intro U m hm
    cases m <;> first | rfl | exact absurd rfl (hm _)
  have ho : ∀ x, m ≠ .observation x := by rintro x rfl; exact h
  exact or_iff_not_imp_left.mpr fun hn => AC.step_newHeld sp self A Ψ t c m ho
    (fun h' => hn ((hE _ _ ho).mpr h')) ((hE _ _ ho).mp h)

/-- `o` is the bare signed object of the AC message `m`. -/
def BareMsg (o : Object p.n) (m : Message p.n) : Prop :=
  o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = []

theorem bareMsg_iff {o : Object p.n} {m : Message p.n} : BareMsg o m ↔
    o.msg = .data (.ac m) ∧ authentic o m ∧ o.carried = [] := Iff.rfl

theorem BareMsg.unique {o o' : Object p.n} {m : Message p.n} (h : BareMsg o m)
    (h' : BareMsg o' m) : o = o' := by
  obtain ⟨a, x, cs⟩ := o
  obtain ⟨a', x', cs'⟩ := o'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  simp only [Model.Obj.msg, Model.Obj.carried] at h1 h1' h3 h3'
  have ha : a = a' := by
    cases m with
    | observation x => exact h2.elim
    | _ => exact (show a = _ from h2).trans (show a' = _ from h2').symm
  rw [ha, h1, h1', h3, h3']

/-- An own ballot the node may cast, not after its clock's slot. -/
def Rec (sH sP : Nat → Prop) (L : Local ep p) (m : Message p.n) : Prop :=
  (∃ a, m = .head a ∧ sH a.slot ∧ a.slot ≤ (params L).slot L.time) ∨
    (∃ b, m = .ptc b ∧ sP b.slot ∧ b.slot ≤ (params L).slot L.time)

theorem rec_iff {sH sP : Nat → Prop} {L : Local ep p} {m : Message p.n} : Rec sH sP L m ↔
    (∃ a, m = .head a ∧ sH a.slot ∧ a.slot ≤ (params L).slot L.time) ∨
      (∃ b, m = .ptc b ∧ sP b.slot ∧ b.slot ≤ (params L).slot L.time) := Iff.rfl

/-- `x` is the node's own emission whose candidate is in `D`. -/
def Pend (k : Fin p.n) (sH sP : Nat → Prop) (L : Local ep p) (D : List (Candidate p.n))
    (x : Object p.n) : Prop :=
  ∃ m cs, x = .mk (.signed k (msgRole m)) (.data (.ac m)) cs ∧ (.data (.ac m), cs) ∈ D ∧
    Rec sH sP L m

theorem pend_iff {k : Fin p.n} {sH sP : Nat → Prop} {L : Local ep p} {D : List (Candidate p.n)}
    {x : Object p.n} : Pend k sH sP L D x ↔ ∃ m cs,
      x = .mk (.signed k (msgRole m)) (.data (.ac m)) cs ∧ (.data (.ac m), cs) ∈ D ∧
        Rec sH sP L m := Iff.rfl

theorem Rec.mono {sH sP : Nat → Prop} {L U : Local ep p} {m : Message p.n}
    (h : Rec sH sP L m) (ht : L.time ≤ U.time) : Rec sH sP U m := by
  rcases h with ⟨a, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
  · exact Or.inl ⟨a, h1, h2, h3.trans (params_slot_mono L ht)⟩
  · exact Or.inr ⟨b, h1, h2, h3.trans (params_slot_mono L ht)⟩

theorem Pend.mono {k : Fin p.n} {sH sP : Nat → Prop} {L U : Local ep p}
    {D D' : List (Candidate p.n)} {x : Object p.n} (h : Pend k sH sP L D x) (hD : D ⊆ D')
    (ht : L.time ≤ U.time) : Pend k sH sP U D' x :=
  let ⟨m, cs, h1, h2, h3⟩ := h; ⟨m, cs, h1, hD h2, h3.mono ht⟩

theorem not_future_mono {L U : Local ep p} {o : Object p.n} (h : ¬ futureSlot L o)
    (ht : L.time ≤ U.time) : ¬ futureSlot U o := by
  have hs := params_slot_mono L ht
  intro hf
  apply h
  unfold futureSlot at hf ⊢
  rcases hf with ⟨v, h1, h2⟩ | ⟨v, h1, h2⟩ | ⟨i, h1, h2⟩
  · exact Or.inl ⟨v, h1, lt_of_le_of_lt hs h2⟩
  · exact Or.inr (Or.inl ⟨v, h1, lt_of_le_of_lt hs h2⟩)
  · exact Or.inr (Or.inr ⟨i, h1, lt_of_le_of_lt hs h2⟩)

/-- Objects saying `msg` are not of a future slot at `L`'s clock. -/
def MsgNow (L : Local ep p) (msg : Model.Msg (Item p.n) (Body p.n)) : Prop :=
  ∀ au cs, ¬ futureSlot L (.mk au msg cs)

theorem msgNow_iff {L : Local ep p} {msg : Model.Msg (Item p.n) (Body p.n)} :
    MsgNow L msg ↔ ∀ au cs, ¬ futureSlot L (.mk au msg cs) := Iff.rfl

theorem MsgNow.mono {L U : Local ep p} {msg : Model.Msg (Item p.n) (Body p.n)}
    (h : MsgNow L msg) (ht : L.time ≤ U.time) : MsgNow U msg := fun au cs =>
  not_future_mono (h au cs) ht

/-- **The carried-objects invariant**, with in-flight candidates `C` and forwards `F`. -/
structure CQ (k : Fin p.n) (sH sP : Nat → Prop) (C : List (Candidate p.n))
    (F : List (Forward p.n)) (L : Local ep p) : Prop where
  key : L.key = k
  mayH : ∀ s, L.node.ac.mayHead s = true → sH s
  mayP : ∀ s, L.node.ac.mayPtc s = true → sP s
  out : ∀ c ∈ C ++ L.outbox, ∀ x ∈ c.2, x ∈ L.seen
  relay : ∀ x ∈ L.relay, x ∈ L.seen
  wrap : ∀ e ∈ L.wrappers, ¬ IsAC e.2
  fly : ∀ f ∈ F, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen ∨ Pend k sH sP L C x
  fwd : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen ∨ Pend k sH sP L (C ++ L.outbox) x
  fut : ∀ o ∈ L.seen, ¬ futureSlot L o
  now : ∀ c ∈ C ++ L.outbox, MsgNow L c.1
  held : ∀ m, HoldsMsg L.node.ac m → ∀ o, BareMsg o m →
    o ∈ L.seen ∨ Pend k sH sP L (C ++ L.outbox) o

variable {k : Fin p.n} {sH sP : Nat → Prop} {C : List (Candidate p.n)}
  {F : List (Forward p.n)}

/-- **The general step**: the key and permissions kept, the clock and the lists grown, new
entries satisfying the invariant. By default nothing changes. -/
theorem CQ.step {L U : Local ep p} (h : CQ k sH sP C F L) (hk : U.key = L.key := by rfl)
    (hm : SameMay L.node.ac U.node.ac := by exact sameMay_iff.mpr ⟨rfl, rfl⟩)
    (hs : L.seen ⊆ U.seen := by exact fun _ h => h) (ht : L.time ≤ U.time := by exact le_rfl)
    (ho : L.outbox ⊆ U.outbox := by exact fun _ h => h)
    (ho' : ∀ c ∈ U.outbox, c ∈ L.outbox ∨ (∀ x ∈ c.2, x ∈ U.seen) ∧ MsgNow U c.1 := by
      exact fun _ => .inl)
    (hr : ∀ x ∈ U.relay, x ∈ L.relay ∨ x ∈ U.seen := by exact fun _ => .inl)
    (hw : ∀ e ∈ U.wrappers, e ∈ L.wrappers ∨ ¬ IsAC e.2 := by exact fun _ => .inl)
    (hf : ∀ f ∈ U.forwards, f ∈ L.forwards ∨
      ∀ x ∈ f.2.2, IsAC x → x ∈ U.seen ∨ Pend k sH sP U (C ++ U.outbox) x := by
        exact fun _ => .inl)
    (hfut : ∀ o ∈ U.seen, o ∈ L.seen ∨ ¬ futureSlot U o := by exact fun _ => .inl)
    (hh : ∀ m, HoldsMsg U.node.ac m → HoldsMsg L.node.ac m ∨ ∀ o, BareMsg o m →
      o ∈ U.seen ∨ Pend k sH sP U (C ++ U.outbox) o := by exact fun _ => .inl) :
    CQ k sH sP C F U :=
  have hC : C ++ L.outbox ⊆ C ++ U.outbox := List.append_subset.mpr
    ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ ho⟩
  { key := hk.trans h.key
    mayH s hs' := h.mayH s (by rw [← (sameMay_iff.mp hm).1]; exact hs')
    mayP s hs' := h.mayP s (by rw [← (sameMay_iff.mp hm).2]; exact hs')
    out c hc x hx := by
      rcases List.mem_append.mp hc with hc | hc
      · exact hs (h.out c (List.mem_append_left _ hc) x hx)
      · exact (ho' c hc).elim (fun hc => hs (h.out c (List.mem_append_right _ hc) x hx))
          fun h => h.1 x hx
    relay x hx := (hr x hx).elim (fun h' => hs (h.relay x h')) id
    wrap e he := (hw e he).elim (h.wrap e) id
    fly f hf' x hx ha := (h.fly f hf' x hx ha).imp (fun h' => hs h')
      fun h' => h'.mono (fun _ h => h) ht
    fwd f hf' x hx ha := (hf f hf').elim (fun hf' => (h.fwd f hf' x hx ha).imp (hs ·)
      (·.mono hC ht)) fun h => h x hx ha
    fut o ho := (hfut o ho).elim (fun h' => not_future_mono (h.fut o h') ht) id
    now c hc := by
      rcases List.mem_append.mp hc with hc | hc
      · exact (h.now c (List.mem_append_left _ hc)).mono ht
      · exact (ho' c hc).elim (fun hc => (h.now c (List.mem_append_right _ hc)).mono ht) (·.2)
    held m hm' o hb := (hh m hm').elim (fun hm' => (h.held m hm' o hb).imp (hs ·)
      (·.mono hC ht)) fun h => h o hb }

/-- The emissions of a node call: the permissions kept, only own ballots of the clock's slot
that they allow, and newly held only messages of `M` and the emissions. -/
def EmitOK {sp : Goldilocks.AC.ACParams} (M : Message sp.n → Prop) (self : Fin sp.n)
    (A : State sp.n) (t : Time)
    (r : Goldilocks.NodeState (epbsAC sp) × List (Goldilocks.Cut (epbsAC sp))) : Prop :=
  SameMay A r.1.ac ∧ (∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits,
    ((∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
      (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true)) ∧
    ((∃ a, e.msg = .head a ∧ a.signer = self) ∨ (∃ b, e.msg = .ptc b ∧ b.signer = self))) ∧
  ∀ m, HoldsMsg r.1.ac m → HoldsMsg A m ∨ M m ∨
    ∃ l, Goldilocks.Cut.ac l ∈ r.2 ∧ ∃ e ∈ l.emits, e.msg = m

theorem emitOK_acCall {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c : (epbsAC sp).Call)
    (hc : c ≠ .restart) :
    EmitOK (fun m => c = .message m) self nd.ac t ((Goldilocks.Node.acCall self nd t c).1,
      [(Goldilocks.Node.acCall self nd t c).2]) := by
  obtain ⟨h1, h2⟩ := step_emits nd.ac (Goldilocks.Node.frame nd) t self c hc
  refine ⟨h1, fun l hl e he => ?_, fun m hm => ?_⟩
  · have hx := List.mem_singleton.mp hl
    change Goldilocks.Cut.ac l = Goldilocks.Cut.ac ⟨c, Goldilocks.Node.frame nd,
      ((epbsAC sp).step self nd.ac (Goldilocks.Node.frame nd) t c).2⟩ at hx
    injection hx with hx
    subst hx
    exact ⟨h2 e he, AC.step_emits_self sp self nd.ac _ t c e he⟩
  · exact (holdsMsg_step self nd.ac (Goldilocks.Node.frame nd) t c hm).imp_right
      (Or.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩)

theorem emitOK_onMessage {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m : Message sp.n) :
    EmitOK (· = m) self nd.ac t (Goldilocks.Node.onMessage self nd t m) := by
  obtain ⟨h1, h2, h3⟩ := emitOK_acCall self nd t (.message m) (by intro h; cases h)
  exact ⟨h1, h2, fun m' hm => (h3 m' hm).imp_right (Or.imp_left fun h => by cases h; rfl)⟩

theorem emitOK_onBlock {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (nd : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) :
    EmitOK (fun _ => False) self nd.ac t (Goldilocks.Node.onBlock self nd t B) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact ⟨SameMay.refl _, fun l hl => (by cases hl), fun _ h => Or.inl h⟩
  split
  · refine ⟨SameMay.refl _, fun l hl => ?_, fun _ h => Or.inl h⟩
    rcases List.mem_singleton.mp hl
  · rename_i fg' _
    obtain ⟨h1, h2, h3⟩ := emitOK_acCall self {nd with fg := fg'} t (.block B)
      (by intro h; cases h)
    refine ⟨h1, fun l hl e he => ?_, fun m hm => (h3 m hm).imp_right (Or.imp ?_ ?_)⟩
    · rcases List.mem_cons.mp hl with hl | hl
      · cases hl
      · exact h2 l hl e he
    · intro h; cases h
    · exact fun ⟨l, hl, h⟩ => ⟨l, List.mem_cons_of_mem _ hl, h⟩

private def QPair (L : Local ep p) (W : List (Nat × Object p.n) × List (Forward p.n)) : Prop :=
  (∀ e ∈ W.1, e ∈ L.wrappers ∨ ¬ IsAC e.2) ∧
    ∀ f ∈ W.2, f ∈ L.forwards ∨ ∀ x ∈ f.2.2, IsAC x → x ∈ L.seen

private theorem qpair_foldl {L : Local ep p} (hw : ∀ e ∈ L.wrappers, ¬ IsAC e.2) {o : Object p.n}
    (ho : o ∈ L.seen) (l : List (Beacon p.n)) {W : List (Nat × Object p.n) × List (Forward p.n)}
    (h : QPair L W) : QPair L (l.foldl (queueAccepted L o) W) := by
  classical
  induction l generalizing W with
  | nil => exact h
  | cons B l ih =>
    refine ih ?_
    obtain ⟨h1, h2⟩ := h
    have wrapNon : ∀ e ∈ W.1, ¬ IsAC e.2 := fun e he => (h1 e he).elim (hw e) id
    unfold queueAccepted
    dsimp only
    split
    · exact ⟨h1, h2⟩
    · rename_i q hq
      refine ⟨fun e he => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr fun ⟨m, hm⟩ => by cases hm
        · exact h1 e he
      · rcases List.mem_append.mp hf with hf | hf
        · exact h2 f hf
        · obtain rfl := List.mem_singleton.mp hf
          refine Or.inr fun x hx hxa => ?_
          rcases List.mem_append.mp hx with hx | hx
          · exfalso
            split at hq
            · cases hq
            · split at hq
              · cases hq; cases hx
              · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.mp hq
                obtain ⟨y, hy⟩ := lookup_mem _ _ _ hw'
                obtain rfl := List.mem_singleton.mp hx
                exact wrapNon _ hy hxa
          · rw [List.mem_singleton.mp hx]; exact ho

/-- **A publication** of a node call at its clock keeps the invariant, if the bare objects of the
messages the call receives are seen. -/
theorem CQ.publish {L : Local ep p} {M : Message p.n → Prop} (h : CQ k sH sP C F L)
    (origin : Option (Object p.n))
    (ho : ∀ o, origin = some o → o ∈ L.seen)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hE : EmitOK M L.key L.node.ac L.time r) (hM : ∀ m, M m → ∀ o, BareMsg o m → o ∈ L.seen) :
    CQ k sH sP C F (Family.publish L origin r) := by
  classical
  obtain ⟨hm, hem, hheld⟩ := hE
  -- an emission is an own ballot the node may cast, at its clock
  have hrec : ∀ l, Goldilocks.Cut.ac l ∈ r.2 → ∀ e ∈ l.emits, Rec sH sP L e.msg ∧
      MsgNow L (.data (.ac e.msg)) := by
    intro l hl e he
    rcases (hem l hl e he).1 with ⟨a, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
    · refine ⟨Or.inl ⟨a, h1, h.mayH _ h3, h2.le⟩, fun au cs hf => ?_⟩
      unfold futureSlot at hf
      rcases hf with ⟨v, hv, hlt⟩ | ⟨v, hv, -⟩ | ⟨i, hi, -⟩
      · change Model.Msg.data (Body.ac e.msg) = _ at hv
        rw [h1] at hv; cases hv; rw [h2] at hlt; exact lt_irrefl _ hlt
      · change Model.Msg.data (Body.ac e.msg) = _ at hv; rw [h1] at hv; cases hv
      · cases hi
    · refine ⟨Or.inr ⟨b, h1, h.mayP _ h3, h2.le⟩, fun au cs hf => ?_⟩
      unfold futureSlot at hf
      rcases hf with ⟨v, hv, -⟩ | ⟨v, hv, hlt⟩ | ⟨i, hi, -⟩
      · change Model.Msg.data (Body.ac e.msg) = _ at hv; rw [h1] at hv; cases hv
      · change Model.Msg.data (Body.ac e.msg) = _ at hv
        rw [h1] at hv; cases hv; rw [h2] at hlt; exact lt_irrefl _ hlt
      · cases hi
  -- the new outbox candidates: the emissions, carrying nothing
  have hout : ∀ c ∈ (Family.publish L origin r).outbox, c ∈ L.outbox ∨
      ∃ l, Goldilocks.Cut.ac l ∈ r.2 ∧ ∃ e ∈ l.emits,
        c = (.data (.ac e.msg), []) := by
    intro c hc
    change c ∈ L.outbox ++ _ at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl hc
    · obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
      rcases x with _ | l
      · cases hcx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcx
        exact Or.inr ⟨l, hx, e, he, rfl⟩
  have hQ : QPair L (origin.elim (L.wrappers, L.forwards) fun o =>
      (r.2.filterMap fun c => match c with
        | .fg (.block B true) => some B
        | _ => none).foldl (queueAccepted L o) (L.wrappers, L.forwards)) := by
    cases origin with
    | none => exact ⟨fun e he => Or.inl he, fun f hf => Or.inl hf⟩
    | some o =>
      exact qpair_foldl h.wrap (ho o rfl) _ ⟨fun e he => Or.inl he, fun f hf => Or.inl hf⟩
  -- a newly held message: its bare object is seen, or is the emission's own candidate
  have hnew : ∀ m, HoldsMsg (Family.publish L origin r).node.ac m → HoldsMsg L.node.ac m ∨
      ∀ o, BareMsg o m → o ∈ L.seen ∨
        Pend k sH sP L (C ++ (Family.publish L origin r).outbox) o := by
    intro m hm'
    refine (hheld m hm').imp_right fun h' o hb => ?_
    rcases h' with h' | ⟨l, hl, e, he, rfl⟩
    · exact Or.inl (hM m h' o hb)
    · refine Or.inr ⟨e.msg, [], ?_, List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨.ac l, hl, List.mem_map.mpr ⟨e, he, rfl⟩⟩)), (hrec l hl e he).1⟩
      refine hb.unique ⟨rfl, ?_, rfl⟩
      rw [← h.key]
      rcases (hem l hl e he).2 with ⟨a, ha, hs⟩ | ⟨b, ha, hs⟩ <;> rw [ha, ← hs] <;> rfl
  refine h.step (hm := hm) (ho := fun c hc => List.mem_append_left _ hc)
    (ho' := fun c hc => (hout c hc).imp_right fun ⟨l, hl, e, he, hce⟩ => by
      rw [hce]; exact ⟨List.forall_mem_nil _, (hrec l hl e he).2⟩)
    (hw := hQ.1) (hf := fun f hf => ?_) (hh := hnew)
  change f ∈ _ ++ _ at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact (hQ.2 f hf).imp_right fun h' x hx ha => Or.inl (h' x hx ha)
  · refine Or.inr fun x hx ha => ?_
    obtain ⟨m, -, hmf⟩ := List.mem_filterMap.mp hf
    obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hmf
    obtain rfl := List.mem_singleton.mp hx
    dsimp only at ho'
    split at ho'
    · rename_i hown
      cases ho'
      obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hown
      rcases c with _ | l
      · cases hmc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmc
        refine Or.inr ⟨e.msg, [], ?_, ?_,
          (hrec l hc e he).1⟩
        · rw [h.key]; rfl
        · refine List.mem_append_right _ ?_
          change _ ∈ L.outbox ++ _
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac l, hc, ?_⟩)
          exact List.mem_map.mpr ⟨e, he, rfl⟩
    · exact Or.inl (ho _ ho')

private theorem msgNow_data (L : Local ep p) (b : Body p.n) (hh : ∀ v, b ≠ .ac (.head v))
    (hp : ∀ v, b ≠ .ac (.ptc v)) : MsgNow L (.data b) := fun au cs hf => by
  unfold futureSlot at hf
  rcases hf with ⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨i, hv, -⟩ <;> cases hv
  exacts [hh v rfl, hp v rfl]

/-- **Every step of handling keeps the invariant.** -/
private theorem cq_inv : LocalInv (ep := ep) (p := p) AnyObj (CQ k sH sP C F) where
  pending _ _ _ := trivial
  step s h := by
    classical
    cases s with
    | take o ds pd _ hd =>
      exact h.step (hs := fun _ => List.mem_cons_of_mem _) (hfut := fun x hx =>
        (List.mem_cons.mp hx).elim (fun e => .inr fun hf => hd (.inr (.inr (e ▸ hf)))) .inl)
    | relay o r ho =>
      exact h.step (hr := fun x hx =>
        (List.mem_cons.mp (r.2 hx)).elim (fun e => .inr (e ▸ ho)) .inl)
    | message origin m hs =>
      obtain ⟨o, _, ho, hm, ha, hb, -⟩ := hs.object
      refine h.publish origin hs.seen _ (emitOK_onMessage _ _ _ _) ?_
      rintro _ rfl o' ho'
      exact ho'.unique ⟨hm, ha, hb⟩ ▸ hs.seen o ho
    | block o ds B d ho =>
      exact CQ.publish h.step (some o) (fun o' h' => Option.some.inj h' ▸ ho) _
        (emitOK_onBlock _ _ _ _) fun _ h => h.elim
    | envelope e =>
      refine h.step (ho := fun _ => List.mem_append_left _) (ho' := fun c hc =>
        (List.mem_append.mp hc).imp_right fun hc => ?_)
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨List.forall_mem_nil _, msgNow_data _ _ nofun nofun⟩
    | _ => exact h.step

theorem CQ.recordOwn {L : Local ep p} (h : CQ k sH sP C F L) (c : Object p.n)
    (ds : List (Item p.n × Nat)) : CQ k sH sP C F (Family.recordOwn L c ds) := cq_inv.recordAny h

/-- The output of a draining act: its candidates and forwards move in flight. -/
theorem CQ.drain {U : Local ep p} (h : CQ k sH sP [] [] U) :
    CQ k sH sP U.outbox U.forwards {U with outbox := [], forwards := []} where
  key := h.key
  mayH := h.mayH
  mayP := h.mayP
  out c hc := h.out c (by simpa using hc)
  relay := h.relay
  wrap := h.wrap
  fly f hf x hx ha := (h.fwd f hf x hx ha).imp_right fun h' =>
    h'.mono (fun y hy => by simpa using hy) le_rfl
  fwd f hf := by cases hf
  fut := h.fut
  now c hc := h.now c (by simpa using hc)
  held m hm o hb := (h.held m hm o hb).imp_right fun h' =>
    h'.mono (fun y hy => by simpa using hy) le_rfl

/-- Own candidates carrying parts of `seen`, not of a future slot, move in flight. -/
theorem CQ.cands {L : Local ep p} (h : CQ k sH sP [] [] L) (A : List (Candidate p.n))
    (hA : ∀ c ∈ A, (∀ x ∈ c.2, x ∈ L.seen) ∧ MsgNow L c.1) : CQ k sH sP A [] L where
  key := h.key
  mayH := h.mayH
  mayP := h.mayP
  out c hc x hx := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (hA c hc).1 x hx
    · exact h.out c (by simpa using hc) x hx
  relay := h.relay
  wrap := h.wrap
  fly f hf := by cases hf
  fwd f hf x hx ha := (h.fwd f hf x hx ha).imp_right fun h' =>
    h'.mono (fun y hy => List.mem_append_right _ (by simpa using hy)) le_rfl
  fut := h.fut
  now c hc := by
    rcases List.mem_append.mp hc with hc | hc
    · exact (hA c hc).2
    · exact h.now c (by simpa using hc)
  held m hm o hb := (h.held m hm o hb).imp_right fun h' =>
    h'.mono (fun y hy => List.mem_append_right _ (by simpa using hy)) le_rfl

/-- **An act** keeps the invariant, its candidates and forwards in flight, if a proposal carries
only seen objects. -/
theorem CQ.act {L : Local ep p} (h : CQ k sH sP [] [] L) (d : Duty)
    (htick : ∀ t, d = .tick t → t = L.time) (hrec : ∀ t, d = .receive t → L.time ≤ t)
    (hprop : ∀ s, d = .propose s → s ≤ (params L).slot L.time ∧
      ∀ c ∈ (Family.act L d).2, ∀ x ∈ c.2, x ∈ L.seen) :
    (∀ U, drainedState L d = some U → CQ k sH sP [] [] U) ∧
      (drainedState L d = none → CQ k sH sP (Family.act L d).2 [] (Family.act L d).1) := by
  classical
  have node {nd : Goldilocks.NodeState (epbsAC (params L))} (hm : SameMay L.node.ac nd.ac)
      (hh : ∀ m, HoldsMsg nd.ac m → HoldsMsg L.node.ac m) {A : List (Candidate p.n)}
      (hA : ∀ c ∈ A, (∀ x ∈ c.2, x ∈ L.seen) ∧ MsgNow L c.1) :
      CQ k sH sP A [] ({ L with node := nd } : Local ep p) :=
    (h.step (U := { L with node := nd }) (hm := hm) (hh := fun m hm => .inl (hh m hm))).cands A hA
  constructor
  · intro U hU
    cases d with
    | receive t =>
      exact Option.some.inj hU ▸ cq_inv.receive (h.step (U := { L with time := t, inbox := [] })
        (ht := hrec t rfl)) fun _ _ _ _ => trivial
    | tick t =>
      obtain rfl := htick t rfl
      obtain rfl := Option.some.inj hU
      have hE := emitOK_acCall (sp := params L) L.key L.node L.time .tick (fun h => nomatch h)
      exact h.publish none (fun _ h => nomatch h) _ hE fun _ h => nomatch h
    | release => exact Option.some.inj hU ▸ cq_inv.release h
    | retry => exact Option.some.inj hU ▸ cq_inv.retry _ h
    | _ => cases hU
  · intro hd
    cases d with
    | propose s =>
      obtain ⟨hs, hcs⟩ := hprop s rfl
      have hm := (step_emits L.node.ac (Goldilocks.Node.frame L.node) L.time L.key .proposal
        (fun h => nomatch h)).1
      have hh m (h' : HoldsMsg (Goldilocks.Node.acProposal L.node L.time).1.ac m) :
          HoldsMsg L.node.ac m :=
        (holdsMsg_step L.key L.node.ac (Goldilocks.Node.frame L.node) L.time .proposal h').elim id
          fun h' => h'.elim (fun h' => nomatch h') fun ⟨_, h', _⟩ => nomatch h'
      cases hr : (Goldilocks.Node.acProposal L.node L.time).2.2 <;>
        simp only [Family.act, hr] at hcs ⊢ <;>
        refine node (nd := (Goldilocks.Node.acProposal L.node L.time).1) hm hh fun c hc => ?_
      · cases hc
      · refine ⟨hcs c hc, ?_⟩
        rw [List.mem_singleton.mp hc]
        intro au cs hf
        unfold futureSlot at hf
        rcases hf with ⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨i, hv, hlt⟩ <;> cases hv
        exact hs.not_gt hlt
    | offer s =>
      simp only [Family.act]
      split
      · exact (h.step (U := { L with offered := _ })).cands _ (List.forall_mem_singleton.mpr
          ⟨List.forall_mem_nil _, msgNow_data _ _ nofun nofun⟩)
      · exact h.cands [] (List.forall_mem_nil _)
    | attest =>
      have hm := (step_emits L.node.ac (Goldilocks.Node.frame L.node) L.time L.key .toFG
        (fun h => nomatch h)).1
      simp only [Family.act]
      split
      · exact h.cands [] (List.forall_mem_nil _)
      split
      · exact node (nd := (Goldilocks.Node.acToFG L.node L.time).1) hm (fun _ h => h)
          (List.forall_mem_nil _)
      split
      · exact node (nd := (Goldilocks.Node.acToFG L.node L.time).1) hm (fun _ h => h)
          (List.forall_mem_nil _)
      · exact node (nd := { (Goldilocks.Node.acToFG L.node L.time).1 with record := _ }) hm
          (fun _ h => h) (List.forall_mem_singleton.mpr
            ⟨List.forall_mem_nil _, msgNow_data _ _ nofun nofun⟩)
    | _ => cases hd

/-- **Recording an own object** marks it seen, unless it forwards, is of a future slot or
misses a dependency. -/
theorem mem_seen_recordOwn (L : Local ep p) (c : Object p.n) (ds : List (Item p.n × Nat))
    (hF : ¬ Forwarding c) (hfut : ¬ futureSlot L c) (hm : ∀ i, c.msg ≠ .item i) :
    c ∈ (Family.recordOwn L c ds).seen :=
  seen_recordOwn_of_ingest (FGProjection.Calls.mem_seen_ingest _ c ds hF hfut
    fun h => let ⟨i, _, _, _, hi, _⟩ := h; hm i hi)

end Consensus.EpbsGoldilocks.Family

end
