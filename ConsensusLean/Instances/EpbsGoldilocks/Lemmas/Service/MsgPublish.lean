module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapStep
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # Every honest send or admission is published in its event

Along a node's handlers, a logged AC call that emits, or newly holds, a networked message `m`
leaves `m` queued: an emission as the node's own outbox candidate, a received message as a
signed forward of the object it arrived in (`ingestLog_pub`). -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- A logged AC call that emits `m`, or newly holds it. -/
def EmitAdmit {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) (m : Message sp.n) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = m) ∨
    (ℓ.call ≠ .restart ∧ ¬ (epbsAC sp).holdsMsg e.acPre m ∧ (epbsAC sp).holdsMsg e.acPost m))

theorem emitAdmit_iff {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) (m : Message sp.n) :
    EmitAdmit e m ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = m) ∨
      (ℓ.call ≠ .restart ∧ ¬ (epbsAC sp).holdsMsg e.acPre m ∧
        (epbsAC sp).holdsMsg e.acPost m)) := Iff.rfl

/-- `m` is queued as the node's own outbox candidate, carrying nothing, as a ballot of the node's
key it may cast. -/
def OutOK (m : Message p.n) (U : Local ep p) : Prop :=
  ((.data (.ac m), []) : Candidate p.n) ∈ U.outbox ∧
    ((∃ a, m = .head a ∧ a.signer = U.key ∧ U.node.ac.mayHead a.slot = true) ∨
      (∃ b, m = .ptc b ∧ b.signer = U.key ∧ U.node.ac.mayPtc b.slot = true))

theorem outOK_iff (m : Message p.n) (U : Local ep p) : OutOK m U ↔
    ((.data (.ac m), []) : Candidate p.n) ∈ U.outbox ∧
      ((∃ a, m = .head a ∧ a.signer = U.key ∧ U.node.ac.mayHead a.slot = true) ∨
        (∃ b, m = .ptc b ∧ b.signer = U.key ∧ U.node.ac.mayPtc b.slot = true)) := Iff.rfl

/-- What only grows inside a node's handlers: the outbox and the forwards, with the key and the
role flags kept. -/
def Grows (L U : Local ep p) : Prop :=
  L.outbox ⊆ U.outbox ∧ L.forwards ⊆ U.forwards ∧ U.key = L.key ∧ roles U = roles L

theorem grows_iff (L U : Local ep p) : Grows L U ↔
    L.outbox ⊆ U.outbox ∧ L.forwards ⊆ U.forwards ∧ U.key = L.key ∧ roles U = roles L :=
  Iff.rfl

theorem Grows.refl (L : Local ep p) : Grows L L :=
  ⟨List.Subset.refl _, List.Subset.refl _, rfl, rfl⟩

theorem Grows.trans {L M U : Local ep p} (h₁ : Grows L M) (h₂ : Grows M U) : Grows L U :=
  ⟨fun _ hx => h₂.1 (h₁.1 hx), fun _ hx => h₂.2.1 (h₁.2.1 hx), h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem OutOK.grows {m : Message p.n} {L U : Local ep p}
    (h : OutOK m L) (hg : Grows L U) : OutOK m U := by
  obtain ⟨hps, hr⟩ := h
  have hro := hg.2.2.2
  rw [roles_eq, roles_eq] at hro
  have hh : U.node.ac.mayHead = L.node.ac.mayHead := congrArg Prod.fst hro
  have hp : U.node.ac.mayPtc = L.node.ac.mayPtc := congrArg Prod.snd hro
  refine ⟨hg.1 hps, ?_⟩
  rw [hg.2.2.1, hh, hp]
  exact hr

/-! ## What the node holds is a part of its engine log -/

/-- Seen and queued objects are parts of `S`, and queued objects are items. -/
def MI (S : List (Object p.n)) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
    ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i

theorem mi_iff (S : List (Object p.n)) (L : Local ep p) : MI S L ↔
    (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
      ∀ e ∈ L.pending, ∃ i, e.1.msg = .item i := Iff.rfl

theorem MI.keep {S : List (Object p.n)} {L U : Local ep p} (h : MI S L)
    (hs : ∀ z ∈ U.seen, z ∈ L.seen ∨ InCl S z)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox ∨ InCl S e.1)
    (hi : ∀ e ∈ U.pending, e ∈ L.pending ∨ ∃ i, e.1.msg = .item i) : MI S U :=
  ⟨fun z hz => (hs z hz).elim (h.1 z) id, fun e he => (hq e he).elim (h.2.1 e) id,
    fun e he => (hi e he).elim (h.2.2 e) id⟩

theorem MI.same {S : List (Object p.n)} {L U : Local ep p} (h : MI S L) (hs : U.seen = L.seen)
    (hp : U.pending = L.pending) (hi : U.inbox = L.inbox) : MI S U :=
  h.keep (fun z hz => Or.inl (hs ▸ hz)) (fun e he => Or.inl (by rw [hp, hi] at he; exact he))
    (fun e he => Or.inl (hp ▸ he))

theorem MI.mono {S S' : List (Object p.n)} {L : Local ep p} (h : MI S L) (hs : S ⊆ S') :
    MI S' L :=
  ⟨fun z hz => (h.1 z hz).mono hs, fun e he => (h.2.1 e he).mono hs, h.2.2⟩

/-! ## Publications -/

theorem publish_outbox (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    (publish L origin r).outbox = L.outbox ++ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map fun e => (.data (.ac e.msg), []) := rfl

theorem publish_forwards (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L.forwards ⊆ (publish L origin r).forwards := by
  classical
  intro f hf
  refine List.mem_append_left _ ?_
  cases origin with
  | none => exact hf
  | some o =>
    dsimp only [Option.elim]
    suffices H : ∀ (Bs : List (Beacon p.n)) (W : List (Nat × Object p.n) × List (Forward p.n)),
        f ∈ W.2 → f ∈ (Bs.foldl (queueAccepted L o) W).2 from H _ _ hf
    intro Bs
    induction Bs with
    | nil => intro W h; exact h
    | cons B Bs ih =>
      intro W h
      refine ih _ ?_
      unfold queueAccepted
      dsimp only
      split
      · exact h
      · exact List.mem_append_left _ h

theorem publish_outbox' {L L0 : Local ep p} (h : L.outbox = L0.outbox)
    (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L0.outbox ⊆ (publish L origin r).outbox := fun _ hx => List.mem_append_left _ (h ▸ hx)

theorem publish_forwards' {L L0 : Local ep p} (h : L.forwards = L0.forwards)
    (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    L0.forwards ⊆ (publish L origin r).forwards := fun _ hx => publish_forwards L origin r (h ▸ hx)

/-! ## A call's publication -/

/-- The AC cut of an AC message handler. -/
theorem onMessage_cut {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m' : Message sp.n) :
    ∀ c ∈ (Goldilocks.Node.onMessage k st t m').2, ∀ ℓ, c = .ac ℓ →
      ∃ Φ, ℓ.call = .message m' ∧ ℓ.emits = ((epbsAC sp).step k st.ac Φ t (.message m')).2 ∧
        (Goldilocks.Node.onMessage k st t m').1.ac =
          ((epbsAC sp).step k st.ac Φ t (.message m')).1 := by
  intro c hc ℓ hcl
  obtain rfl := List.mem_singleton.mp hc
  simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall] at hcl ⊢
  cases hcl
  exact ⟨_, rfl, rfl, rfl⟩

/-- The AC cut of a block handler. -/
theorem onBlock_cut {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) :
    ∀ c ∈ (Goldilocks.Node.onBlock k st t B).2, ∀ ℓ, c = .ac ℓ →
      ∃ Φ, ℓ.call = .block B ∧ ℓ.emits = ((epbsAC sp).step k st.ac Φ t (.block B)).2 ∧
        (Goldilocks.Node.onBlock k st t B).1.ac = ((epbsAC sp).step k st.ac Φ t (.block B)).1 := by
  intro c hc ℓ hcl
  unfold Goldilocks.Node.onBlock at hc ⊢
  split at hc
  · cases hc
  rename_i h1
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  split at hc
  · obtain rfl := List.mem_singleton.mp hc; cases hcl
  · rename_i fg' hfg
    rcases List.mem_cons.mp hc with rfl | hc
    · cases hcl
    obtain rfl := List.mem_singleton.mp hc
    simp only [Goldilocks.Node.acCall] at hcl ⊢
    cases hcl
    exact ⟨_, rfl, rfl, rfl⟩

/-- **A logged AC call of a publication** that emits or newly holds a networked `m` queues `m`
as the node's own outbox candidate, or is the receipt of `m` itself, not emitted, newly held. -/
theorem publish_pub {τ : Time} (L : Local ep p)
    (origin : Origin p.n) (o : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ c ∈ r.2, ∀ ℓ, c = .ac ℓ → ∃ Φ, ℓ.call ≠ .restart ∧
      ℓ.emits = ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).2 ∧
      r.1.ac = ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).1)
    {e} (he : e ∈ entries L origin r) {m : Message p.n} (hn : Networked m) (hea : EmitAdmit e m) :
    OutOK m (publish L o r) ∨ ∃ ℓ, .ac ℓ ∈ r.2 ∧ ℓ.call = .message m ∧
      (∀ em ∈ ℓ.emits, em.msg ≠ m) ∧ ¬ (epbsAC (params L)).holdsMsg L.node.ac m ∧
      (epbsAC (params L)).holdsMsg r.1.ac m := by
  classical
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  obtain ⟨ℓ, hcl, hcase⟩ := hea
  simp only at hcl
  subst hcl
  obtain ⟨Φ, hne, hem, hpost⟩ := hr _ hc ℓ rfl
  -- an emission is queued
  have emitted : ∀ em ∈ ℓ.emits, em.msg = m → OutOK m (publish L o r) := by
    intro em hemm hm
    have hcand : ((.data (.ac em.msg), []) : Candidate p.n) ∈
        (publish L o r).outbox := by
      rw [publish_outbox]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.ac ℓ, hc, ?_⟩)
      exact List.mem_map_of_mem hemm
    rw [hem] at hemm
    obtain ⟨hmay, hall⟩ := Family.step_emits L.node.ac Φ τ L.key ℓ.call hne
    have hself := AC.step_emits_self (params L) L.key L.node.ac Φ τ ℓ.call em hemm
    have hhd : (publish L o r).node.ac.mayHead = L.node.ac.mayHead := by
      change r.1.ac.mayHead = _; rw [hpost]; exact (Family.sameMay_iff.mp hmay).1
    have hpt : (publish L o r).node.ac.mayPtc = L.node.ac.mayPtc := by
      change r.1.ac.mayPtc = _; rw [hpost]; exact (Family.sameMay_iff.mp hmay).2
    refine ⟨hm ▸ hcand, ?_⟩
    rw [hhd, hpt]
    rcases hall em hemm with ⟨a, ha, -, hm'⟩ | ⟨b, hb, -, hm'⟩
    · rcases hself with ⟨a', ha', hs⟩ | ⟨b', hb', -⟩
      · rw [ha] at ha'; cases ha'
        exact Or.inl ⟨a, hm.symm.trans ha, hs, hm'⟩
      · rw [ha] at hb'; cases hb'
    · rcases hself with ⟨a', ha', -⟩ | ⟨b', hb', hs⟩
      · rw [hb] at ha'; cases ha'
      · rw [hb] at hb'; cases hb'
        exact Or.inr ⟨b, hm.symm.trans hb, hs, hm'⟩
  rcases hcase with ⟨em, hemm, hm⟩ | ⟨-, hpre, hh⟩
  · exact Or.inl (emitted em hemm hm)
  by_cases hown : ∃ em ∈ ℓ.emits, em.msg = m
  · obtain ⟨em, hemm, hm⟩ := hown
    exact Or.inl (emitted em hemm hm)
  push Not at hown
  have hh' : (epbsAC (params L)).holdsMsg
      ((epbsAC (params L)).step L.key L.node.ac Φ τ ℓ.call).1 m := hpost ▸ hh
  rcases AC.step_newHeld (params L) L.key L.node.ac Φ τ ℓ.call m (by rintro x rfl; exact hn)
      hpre hh' with
    hcall | ⟨em, hemm, hm⟩
  · exact Or.inr ⟨ℓ, hc, hcall, hown, hpre, hh⟩
  · rw [← hem] at hemm
    exact Or.inl (emitted em hemm hm)

/-- **A received message newly held, not emitted, is forwarded** in the object it arrived in. -/
theorem publish_fwd (L : Local ep p) (o : Object p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    {ℓ : Goldilocks.ACLabel (epbsAC (params L))} (hc : .ac ℓ ∈ r.2) {m : Message p.n}
    (hcall : ℓ.call = .message m) (hn : Networked m)
    (hpre : ¬ (epbsAC (params L)).holdsMsg L.node.ac m)
    (hpost : (epbsAC (params L)).holdsMsg r.1.ac m)
    (hown : ∀ c ∈ r.2, ∀ l, c = .ac l → ∀ em ∈ l.emits, em.msg ≠ m) :
    (L.time, some m, [o]) ∈ (publish L (some o) r).forwards := by
  classical
  have hobs : ∀ x, m ≠ .observation x := by
    rintro x rfl; exact hn
  have hnot : m ∉ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map (·.msg) := by
    intro h
    obtain ⟨c, hc', hm⟩ := List.mem_flatMap.mp h
    cases c with
    | fg _ => cases hm
    | ac l =>
      obtain ⟨em, hem, hm⟩ := List.mem_map.mp hm
      exact hown _ hc' l rfl em hem hm
  unfold publish
  dsimp only
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨m, ?_, ?_⟩)
  · refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.ac ℓ, hc, ?_⟩), ?_⟩
    · simp only [hcall]
      exact List.mem_append_left _ (List.mem_singleton_self m)
    · simp only [decide_eq_true_eq]
      exact ⟨hobs, hpre, hpost⟩
  · simp only [Option.map_eq_some_iff]
    refine ⟨o, ?_, rfl⟩
    split
    · rename_i h; exact absurd h hnot
    · rfl

/-- `m` is queued as the node's own outbox candidate, or as a forward of an object of `P` that says
`m` and carries nothing. -/
def Said (P : Object p.n → Prop) (U : Local ep p) (m : Message p.n) : Prop :=
  OutOK m U ∨ ∃ z, P z ∧ z.msg = .data (.ac m) ∧ authentic z m ∧ z.carried = [] ∧
    ∃ f ∈ U.forwards, f.2.1 = some m ∧ f.2.2 = [z]

/-- **Handling queues every networked message that its calls emit or newly hold**, when the queued
objects are items and every other handled object is in `P`. -/
private theorem said_inv (S : List (Object p.n)) (P : Object p.n → Prop) (L₀ : Local ep p) :
    LogInv L₀ (fun o _ => InCl S o ∧ (P o ∨ ∃ i, o.msg = .item i)) fun U ℓ =>
      MI S U ∧ Grows L₀ U ∧ ∀ e ∈ ℓ, ∀ m, Networked m → EmitAdmit e m → Said P U m where
  pending h e he := ⟨h.1.2.1 e (List.mem_append_left _ he), .inr (h.1.2.2 e he)⟩
  step {L U _ _} s h := by
    classical
    have hg : Grows L U := by
      suffices L.outbox ⊆ U.outbox ∧ L.forwards ⊆ U.forwards ∧ U.key = L.key from
        ⟨this.1, this.2.1, this.2.2, (roles_inv _).step s.any rfl⟩
      cases s with
      | message => exact ⟨List.subset_append_left _ _, publish_forwards _ _ _, rfl⟩
      | block o ds B d =>
        exact ⟨List.subset_append_left _ _, publish_forwards (declared L d) _ _, rfl⟩
      | envelope => exact ⟨List.subset_append_left _ _, List.Subset.refl _, rfl⟩
      | _ => exact ⟨List.Subset.refl _, List.Subset.refl _, rfl⟩
    refine ⟨?_, h.2.1.trans hg, fun e he m hn hea => (List.mem_append.mp he).elim (fun he =>
      (h.2.2 e he m hn hea).imp (·.grows hg)
        fun ⟨z, h₁, h₂, h₃, h₄, f, hf, h₅⟩ => ⟨z, h₁, h₂, h₃, h₄, f, hg.2.1 hf, h₅⟩) fun he => ?_⟩
    · cases s with
      | defer o ds pd ho _ hpd hm =>
        refine h.1.keep (fun _ hz => .inl hz) (fun e he => ?_) fun e he => ?_
        · rcases List.mem_append.mp he with he | he
          · exact ((hpd e).mp he).imp (List.mem_append_left _) fun he => by rw [he]; exact ho.1
          · exact .inl (List.mem_append_right _ he)
        · refine ((hpd e).mp he).imp_right fun he => ?_
          obtain ⟨i, _, _, _, hi, -⟩ := hm
          exact he ▸ ⟨i, hi⟩
      | drop e =>
        exact h.1.keep (fun _ hz => .inl hz) (fun x hx => .inl ((List.mem_append.mp hx).elim
          (fun hx => List.mem_append_left _ (List.erase_subset hx)) (List.mem_append_right _)))
          fun x hx => .inl (List.erase_subset hx)
      | take o ds pd ho _ hpd =>
        exact h.1.keep (fun z hz => (List.mem_cons.mp hz).elim (fun hz => .inr (hz ▸ ho.1)) .inl)
          (fun x hx => .inl ((List.mem_append.mp hx).elim
            (fun hx => List.mem_append_left _ (hpd hx)) (List.mem_append_right _)))
          fun x hx => .inl (hpd hx)
      | _ => exact h.1.same rfl rfl rfl
    · cases s with
      | message o m' h g =>
        obtain ⟨o, _, rfl, hm, ha, hcar, -, ho⟩ := h.object
        have hr := onMessage_cut (sp := params L) L.key L.node L.time m'
        rcases publish_pub L g (some o) _
            (fun c hc ℓ hcl => by
              obtain ⟨Φ, h1, h2, h3⟩ := hr c hc ℓ hcl
              exact ⟨Φ, by rw [h1]; exact nofun, by rw [h1]; exact h2, by rw [h1]; exact h3⟩)
            he hn hea with h | ⟨ℓ, hc, hcall, hown, hpre, hpost⟩
        · exact .inl h
        · obtain ⟨Φ, h1, -, -⟩ := hr _ hc ℓ rfl
          obtain rfl : m' = m := by
            rw [h1] at hcall; injection hcall
          refine .inr ⟨o, ho.2.resolve_right fun ⟨i, hi⟩ => (by cases hi.symm.trans hm), hm, ha,
            hcar,
            _, publish_fwd _ o _ hc hcall hn hpre hpost ?_, rfl, rfl⟩
          intro c hc' l hcl em hem
          cases (List.mem_singleton.mp hc').trans (List.mem_singleton.mp hc).symm
          cases hcl
          exact hown em hem
      | attestation =>
        cases List.mem_singleton.mp he
        obtain ⟨ℓ, hcl, -⟩ := hea
        cases hcl
      | block o ds B d =>
        have hr := onBlock_cut (sp := params L) L.key (declared L d).node L.time B
        rcases publish_pub (declared L d) _ (some o) _
            (fun c hc ℓ hcl => by
              obtain ⟨Φ, h1, h2, h3⟩ := hr c hc ℓ hcl
              exact ⟨Φ, by rw [h1]; exact nofun, by rw [h1]; exact h2, by rw [h1]; exact h3⟩)
            he hn hea with h | ⟨ℓ, hc, hcall, -⟩
        · exact .inl h
        · obtain ⟨Φ, h1, -⟩ := hr _ hc ℓ rfl
          rw [h1] at hcall; cases hcall
      | _ => cases he

/-! ## Queued forwards, and the handler folds -/

/-- `m` is queued as a forward whose carried objects are parts of `S`, one of them saying `m` and
carrying nothing. -/
def FwdOK (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : Prop :=
  ∃ f ∈ U.forwards, f.2.1 = some m ∧ (∀ z ∈ f.2.2, InCl S z) ∧
    ∃ z ∈ f.2.2, z.msg = .data (.ac m) ∧ authentic z m ∧ z.carried = []

theorem fwdOK_iff (S : List (Object p.n)) (m : Message p.n) (U : Local ep p) : FwdOK S m U ↔
    ∃ f ∈ U.forwards, f.2.1 = some m ∧ (∀ z ∈ f.2.2, InCl S z) ∧
      ∃ z ∈ f.2.2, z.msg = .data (.ac m) ∧ authentic z m ∧ z.carried = [] := Iff.rfl

theorem FwdOK.grows {S : List (Object p.n)} {m : Message p.n} {L U : Local ep p}
    (h : FwdOK S m L) (hg : Grows L U) : FwdOK S m U :=
  let ⟨f, hf, rest⟩ := h; ⟨f, hg.2.1 hf, rest⟩

/-- What a handler owes for a logged call that emits or newly holds a networked message: the
message queued as an own outbox candidate, or as a forward. -/
def Owes (S : List (Object p.n)) (U : Local ep p) (e : LogEntry (params U)) : Prop :=
  ∀ m, Networked m → EmitAdmit e m → OutOK m U ∨ FwdOK S m U

theorem owes_iff (S : List (Object p.n)) (U : Local ep p) (e : LogEntry (params U)) : Owes S U e ↔
      ∀ m, Networked m → EmitAdmit e m → OutOK m U ∨ FwdOK S m U := Iff.rfl

theorem Owes.grows {S : List (Object p.n)} {U U' : Local ep p}
    {e : LogEntry (params U)} (h : Owes S U e) (hg : Grows U U') : Owes S U' e := fun m hn hea =>
  (h m hn hea).imp (fun h => h.grows hg) (fun h => h.grows hg)

private theorem Said.owes {S : List (Object p.n)} {U : Local ep p} {m : Message p.n}
    (h : Said (InCl S) U m) : OutOK m U ∨ FwdOK S m U :=
  h.imp_right fun ⟨z, h₁, h₂, h₃, h₄, f, hf, h₅, h₆⟩ => ⟨f, hf, h₅,
    fun y hy => by rw [h₆] at hy; exact List.mem_singleton.mp hy ▸ h₁,
    z, h₆ ▸ List.mem_singleton_self z, h₂, h₃, h₄⟩

/-- A cut with no emissions that newly holds nothing logs no send or admission. -/
theorem entries_quiet (L : Local ep p) (origin : Origin p.n)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : ∀ c ∈ r.2, ∀ ℓ, c = .ac ℓ → ℓ.emits = [] ∧
      ∀ m, (epbsAC (params L)).holdsMsg r.1.ac m → (epbsAC (params L)).holdsMsg L.node.ac m) :
    ∀ e ∈ entries L origin r, ∀ m, ¬ EmitAdmit e m := by
  intro e he m hea
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  obtain ⟨ℓ, hcl, hcase⟩ := hea
  simp only at hcl
  subst hcl
  obtain ⟨h1, h2⟩ := hr _ hc ℓ rfl
  rcases hcase with ⟨em, hem, -⟩ | ⟨-, hpre, hpost⟩
  · rw [h1] at hem; cases hem
  · exact hpre (h2 m hpost)

/-- A draining act: its state empties the outbox and forwards of `U`, and it outputs them. -/
def Drains (A : Local ep p × List (Candidate p.n)) (U : Local ep p) : Prop :=
  A = ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate)

theorem drains_iff (A : Local ep p × List (Candidate p.n)) (U : Local ep p) : Drains A U ↔
    A = ({U with outbox := [], forwards := []}, U.outbox ++ U.forwards.map forwardCandidate) :=
  Iff.rfl

/-- **A duty's act** either keeps what is queued and logs no send or admission, or drains a
state that grew from the node's and queues every networked message its calls emit or newly
hold. -/
theorem actLog_pub {S : List (Object p.n)} (L : Local ep p) (d : Duty) (h : MI S L) :
    MI S (actLog L d).1.1 ∧
      ((Grows L (actLog L d).1.1 ∧ ∀ e ∈ (actLog L d).2, ∀ m, ¬ EmitAdmit e m) ∨
        ∃ U, MI S U ∧ Grows L U ∧ Drains (actLog L d).1 U ∧
          ∀ e ∈ (actLog L d).2, Owes S U e) := by
  classical
  cases d with
  | retry =>
    obtain ⟨hU, hg, hl⟩ := (said_inv S (fun _ => False) L).retry L.pending.length (ℓ := [])
      ⟨h, .refl L, List.forall_mem_nil _⟩
    exact ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, hg, rfl, fun e he m hn hea =>
      Or.inl ((hl e he m hn hea).resolve_right fun ⟨_, h, _⟩ => h)⟩⟩
  | receive t =>
    have h0 : MI S {L with time := t, inbox := []} :=
      h.keep (fun z hz => Or.inl hz) (fun e he => Or.inl (by
        rw [List.append_nil] at he; exact List.mem_append_left _ he)) (fun e he => Or.inl he)
    have hinv := said_inv S (InCl S) L
    obtain ⟨hU, hg, hl⟩ := foldLog_ind (ℓ := [])
      (I := fun U ℓ => MI S U ∧ Grows L U ∧
        ∀ e ∈ ℓ, ∀ m, Networked m → EmitAdmit e m → Said (InCl S) U m) (fun (u : Local ep p)
        (x : Object p.n × List (Item p.n × Nat)) => processLog u x.1 x.2 (.duty (.receive t)))
      L.inbox (fun _ _ x hx hu => hinv.process hu _ fun y hy =>
        have := (h.2.1 x (List.mem_append_right _ hx)).part hy; ⟨this, .inl this⟩)
      ⟨h0, ⟨List.Subset.refl _, List.Subset.refl _, rfl, by rw [roles_eq, roles_eq]⟩,
        List.forall_mem_nil _⟩
    exact ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, hg, rfl, fun e he m hn hea =>
      (hl e he m hn hea).owes⟩⟩
  | tick t =>
    have hU : MI S (publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])) := h.same rfl rfl rfl
    have hg : Grows L (publish L none ((Goldilocks.Node.acCall L.key L.node t .tick).1,
        [(Goldilocks.Node.acCall L.key L.node t .tick).2])) := by
      refine ⟨fun _ hx => List.mem_append_left _ hx, publish_forwards _ _ _, rfl, ?_⟩
      rw [roles_publish, roles_eq, roles_eq]
      exact acCall_roles L L.node t _
    refine ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, hg, rfl, fun e he m hn hea => ?_⟩⟩
    rcases publish_pub (τ := t) L _ none _ (fun c hc ℓ hcl => by
        obtain rfl := List.mem_singleton.mp hc
        simp only [Goldilocks.Node.acCall] at hcl
        cases hcl
        exact ⟨_, nofun, rfl, rfl⟩) he hn hea with
      hO | ⟨ℓ, hc, hcall, -⟩
    · exact Or.inl hO
    · have hc' := List.mem_singleton.mp hc
      simp only [Goldilocks.Node.acCall] at hc'
      cases hc'
      cases hcall
  | propose s =>
    have hq := entries_quiet L (.duty (.propose s))
      ((Goldilocks.Node.acProposal L.node L.time).1,
        [(Goldilocks.Node.acProposal L.node L.time).2.1]) (fun c hc ℓ hcl => by
        obtain rfl := List.mem_singleton.mp hc
        simp only [Goldilocks.Node.acProposal] at hcl
        cases hcl
        refine ⟨rfl, fun m hm => ?_⟩
        have hE : AC.SamePools (params L) (eraseState L.node.ac) L.node.ac :=
          (AC.samePools_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact (AC.holdsMsg_samePools _ hE m).mp ((AC.holdsMsg_samePools _
          (AC.samePools_proposal _ _ _ _) m).mp hm))
    have hst := actLog_state L (.propose s)
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hst]; simp only [act]; split <;> exact h.same rfl rfl rfl
    · rw [hst]
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;> split <;>
        first | exact List.Subset.refl _ | rfl
    · simp only [actLog]
      split <;> exact hq
  | offer s =>
    refine ⟨?_, Or.inl ⟨?_, fun e he => by cases he⟩⟩
    · change MI S (act L (.offer s)).1
      simp only [act]; split <;> exact h.same rfl rfl rfl
    · change Grows L (act L (.offer s)).1
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;> split <;>
        first | exact List.Subset.refl _ | rfl
  | release =>
    obtain ⟨hU, hg, -⟩ := (said_inv S (fun _ => False) L).release (ℓ := [])
      ⟨h, .refl L, List.forall_mem_nil _⟩
    exact ⟨hU.same rfl rfl rfl, Or.inr ⟨_, hU, hg, rfl, fun e he => by cases he⟩⟩
  | attest =>
    have hst := actLog_state L .attest
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hst]; simp only [act]
      split; · exact h
      split; · exact h.same rfl rfl rfl
      split <;> exact h.same rfl rfl rfl
    · rw [hst]
      refine ⟨?_, ?_, ?_, act_roles L _⟩ <;> simp only [act] <;>
        (split; · first | exact List.Subset.refl _ | rfl) <;>
        (split; · first | exact List.Subset.refl _ | rfl) <;>
        split <;> first | exact List.Subset.refl _ | rfl
    · have hq := entries_quiet L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1]) (fun c hc ℓ hcl => by
          obtain rfl := List.mem_singleton.mp hc
          simp only [Goldilocks.Node.acToFG] at hcl
          cases hcl
          exact ⟨rfl, fun m hm => (AC.holdsMsg_samePools _
            ((AC.samePools_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩) m).mp hm⟩)
      intro e he m hea
      simp only [actLog] at he
      split at he; · cases he
      split at he; · exact hq e he m hea
      split at he
      all_goals
        rcases List.mem_append.mp he with he | he
        · exact hq e he m hea
        · obtain rfl := List.mem_singleton.mp he
          obtain ⟨ℓ, hcl, -⟩ := hea
          cases hcl

/-- **Recording an own released object** queues every networked message its calls emit or
newly hold as an own outbox candidate, unless the object itself says it. -/
theorem recordOwnLog_pub {S : List (Object p.n)} (L : Local ep p) (c : Object p.n) (ds)
    (d : Option Duty) (h : MI S L) (hc : InCl S c) :
    MI S (recordOwnLog L c ds d).1 ∧ Grows L (recordOwnLog L c ds d).1 ∧
      ∀ e ∈ (recordOwnLog L c ds d).2, ∀ m, Networked m → EmitAdmit e m →
        OutOK m (recordOwnLog L c ds d).1 ∨
          (c.msg = .data (.ac m) ∧ authentic c m ∧ c.carried = []) := by
  classical
  obtain ⟨hU, hg, hl⟩ := (said_inv S (· = c) L).recordOwn (ℓ := [])
    ⟨h, .refl L, List.forall_mem_nil _⟩ (o := c) (ds := ds) d ⟨hc, .inl rfl⟩
  exact ⟨hU, hg, fun e he m hn hea => (hl e he m hn hea).imp_right
    fun ⟨z, hz, h₁, h₂, h₃, _⟩ => hz ▸ ⟨h₁, h₂, h₃⟩⟩

end Consensus.EpbsGoldilocks.CallLog

end
