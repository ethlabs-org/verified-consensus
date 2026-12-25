module
public import ConsensusLeanTest.EpbsGoldilocks.LostPayload.Builder
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

@[expose] public section

/-! # A late payload: what a node sends

`throughout`: in a run without restarts the states of a node are good and its records only grow,
each envelope it sends satisfies the release rule, and each bid it counts as released has an
envelope that it sent. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Family Wire CallLog Model

variable {ep : EpbsParams} {V : Type} [Fintype V] {E : Env V}

/-- What a node sends: an envelope that the builder may release, signed as a builder, and only bids
that it recorded as offered. -/
def ObjOK (L : Local ep (pubOf E)) (o : Object (pubOf E).n) : Prop :=
  (∀ P, o.msg = .data (.ac (.envelope P)) → o.carried = [] ∧ o.auth = .signed L.key .builder ∧
    EnvOK L P) ∧ ∀ b, o.msg = .data (.ac (.bid b)) → (b, b.digest) ∈ L.offered

theorem ObjOK.mono {L U : Local ep (pubOf E)} (h : Grows L U) {o : Object (pubOf E).n}
    (ho : ObjOK L o) : ObjOK U o :=
  ⟨fun P hP => ⟨(ho.1 P hP).1, by rw [h.key]; exact (ho.1 P hP).2.1, (ho.1 P hP).2.2.mono h⟩,
    fun b hb => h.offered (ho.2 b hb)⟩

/-- An envelope for the slot of the bid `b` is among the objects `os`. -/
def Sent {n : Nat} (os : List (Object n)) (b : Bid n) : Prop :=
  ∃ o ∈ os, ∃ P, o.msg = .data (.ac (.envelope P)) ∧ P.slot = b.slot ∧ o.carried = []

/-- The invariant inside an event, from the state `L₀` on, with `os` sent or about to be sent. -/
structure During (L₀ L : Local ep (pubOf E)) (os : List (Object (pubOf E).n)) : Prop where
  good : Good L
  grows : Grows L₀ L
  sent : ∀ o ∈ os, ObjOK L o
  released : ∀ b ∈ L.released, b ∈ L₀.released ∨ Sent os b ∨ Covers L.outbox b

variable {ρ : Run (epbsFamily ep) E} {y : V}

/-- A duty that a node performs here: it holds the role, or the duty is a proposal. -/
def Held (ρ : Run (epbsFamily ep) E) (y : V) (d : Duty) : Prop :=
  ρ.ownKey y ∈ ρ.sel ((protoOf (epbsFamily ep) E).role d) ∨ ∃ s, d = .propose s

theorem propose_items {p : Public} (L : Local ep p) (s : Nat) :
    ∀ c ∈ (Family.act L (.propose s)).2, ∃ i, c.1 = .item i := by
  intro c hc
  simp only [Family.act] at hc
  split at hc
  · cases hc
  · exact ⟨_, by rw [List.mem_singleton.1 hc]⟩

theorem eventInd (hb : ρ.ownKey y ∈ ρ.sel .builder) {nd₀ : EngineNode ep E}
    (hk : nd₀.st.key = ρ.ownKey y) :
    EventInd ρ y (Held ρ y) nd₀ fun nd R _ cs => During nd₀.st nd.st (R ++ cs) where
  record nd R ℓ c cs d h := by
    dsimp only
    erw [recordOwnLog_state]
    have hU := h.good.handles.recordOwn c
      (Model.digests (P := Model.protoOf (epbsFamily ep) E) ρ.hash c)
    rw [List.append_assoc, List.singleton_append]
    exact ⟨hU.good, h.grows.trans hU.grows, fun o ho => (h.sent o ho).mono hU.grows, fun b hb' =>
      (hU.released b hb').elim (fun hb' => (h.released b hb').imp_right (·.imp_right
        fun ⟨P, hP, hs⟩ => ⟨P, hU.kept hP, hs⟩)) fun hb' => Or.inr (Or.inr hb')⟩
  skip nd R ℓ c cs hc h := by
    have sub : ∀ o ∈ R ++ cs, o ∈ R ++ c :: cs := fun o ho =>
      (List.mem_append.1 ho).elim (List.mem_append_left _)
        fun ho => List.mem_append_right _ (List.mem_cons_of_mem _ ho)
    refine ⟨h.good, h.grows, fun o ho => h.sent o (sub o ho), fun b hb' =>
      (h.released b hb').imp_right (·.imp_left fun ⟨o, ho, P, hP, hs, hcar⟩ =>
        ⟨o, ?_, P, hP, hs, hcar⟩)⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact List.mem_append_left _ ho
    rcases List.mem_cons.1 ho with rfl | ho
    · unfold releasable at hc
      erw [hcar] at hc
      cases hc
    · exact List.mem_append_right _ ho
  act nd R ℓ d hd h := by
    dsimp only
    erw [actLog_state]
    have hU := h.good.act d
    have hkey : nd.st.key = ρ.ownKey y := h.grows.key.trans hk
    have back : ∀ b, Covers (Family.act nd.st d).2 b → Sent (R ++ ρ.signedCandidate y d
        ((Family.act nd.st d).2.map Wire.withRole)) b := by
      rintro b ⟨P, hP, hs⟩
      have hsel : ρ.ownKey y ∈ ρ.sel ((protoOf (epbsFamily ep) E).role d) := hd.resolve_right <| by
        rintro ⟨s, rfl⟩
        obtain ⟨i, hi⟩ := propose_items nd.st s _ hP
        cases hi
      refine ⟨.mk (.signed (ρ.ownKey y) .builder) (.data (.ac (.envelope P))) [],
        List.mem_append_right _ (ρ.mem_signedCandidate.2 ?_), P, rfl, hs, rfl⟩
      exact ⟨.builder, _, _, List.mem_map.2 ⟨_, hP, rfl⟩, hsel, hb, rfl⟩
    refine ⟨hU.good, h.grows.trans hU.grows, fun o ho => ?_, fun b hb' => ?_⟩
    · rcases List.mem_append.1 ho with ho | ho
      · exact (h.sent o (List.mem_append_left _ ho)).mono hU.grows
      obtain ⟨r, m, cs', hmem, -, -, rfl⟩ := ρ.mem_signedCandidate.1 ho
      obtain ⟨⟨m', cs''⟩, hc, hw⟩ := List.mem_map.1 hmem
      refine ⟨fun P hP => ?_, fun b hb' => ?_⟩
      · change m = _ at hP
        subst hP
        cases hw
        obtain ⟨h1, h2⟩ := hU.envelope _ hc P rfl
        exact ⟨h1, by rw [hU.grows.key, hkey]; rfl, h2⟩
      · change m = _ at hb'
        subst hb'
        cases hw
        exact hU.bid _ hc b rfl
    · rcases hU.released b hb' with h' | h' | h'
      · rcases h.released b h' with h' | ⟨o, ho, h'⟩ | h'
        · exact Or.inl h'
        · rw [List.append_nil] at ho
          exact Or.inr (Or.inl ⟨o, List.mem_append_left _ ho, h'⟩)
        · exact Or.inr ((hU.queued b h').imp_left (back b))
      · exact Or.inr (Or.inl (back b h'))
      · exact Or.inr (Or.inr h')
  gossip nd R ℓ t h := by
    rw [List.append_nil] at h
    refine ⟨h.good, h.grows, fun o ho => ?_, fun b hb' => (h.released b hb').imp_right
      (·.imp_left fun ⟨o, ho, h⟩ => ⟨o, List.mem_append_left _ ho, h⟩)⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h.sent o ho
    obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.1 ho
    have hmc : mc ∈ (if nd.st.relay.isEmpty = true then [] else
        [((.data .forwarded, nd.st.relay) : Candidate (pubOf E).n)]) := hmc
    by_cases he : nd.st.relay.isEmpty = true
    · rw [ite_eq_left he] at hmc; cases hmc
    · rw [ite_eq_right he] at hmc
      cases List.mem_singleton.1 hmc
      exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

theorem init_good (rho : Run (epbsFamily ep) E) [DecidableEq V] (v : V) :
    Good (Reads.atCut ⟨E, rho⟩ v 0) :=
  ⟨Headers.init _ _, fun _ h => (by cases h), fun _ h => (by cases h)⟩

variable [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Over one event** of a node that takes its builder and local roles: the node stays good, its
records grow, and each envelope it sends is one that it may release. -/
theorem across (hsel : ∀ v, r.2.ownKey v ∈ r.2.sel .builder ∧ r.2.ownKey v ∈ r.2.sel .localDuty ∧
      r.2.ownKey v ∈ r.2.sel .fg) {v : V} {k : Nat}
    (hk : (Reads.atCut r v k).key = r.2.ownKey v) (hg : Good (Reads.atCut r v k)) :
    (∀ t, r.2.events[k]? = some (.tick v t) →
      During (Reads.atCut r v k) (Reads.atCut r v (k + 1)) (r.2.releasesAt k)) ∧
    ∀ o t, r.2.events[k]? = some (.deliver v o t) →
      During (Reads.atCut r v k) (Reads.atCut r v (k + 1)) (r.2.releasesAt k) := by
  have held : ∀ d, Held r.2 v d := fun d => by
    cases d with
    | propose s => exact Or.inr ⟨s, rfl⟩
    | offer | release => exact Or.inl (hsel v).1
    | attest => exact Or.inl (hsel v).2.2
    | _ => exact Or.inl (hsel v).2.1
  have start : ∀ L : Local ep (pubOf r.1), L.key = (Reads.atCut r v k).key →
      L.node.ac.blocks = (Reads.atCut r v k).node.ac.blocks →
      L.node.fg = (Reads.atCut r v k).node.fg →
      L.node.ac.heads = (Reads.atCut r v k).node.ac.heads →
      L.offered = (Reads.atCut r v k).offered → L.released = (Reads.atCut r v k).released →
      L.outbox = (Reads.atCut r v k).outbox → During (Reads.atCut r v k) L [] := by
    intro L h1 h2 h3 h4 h5 h6 h7
    have hG : Grows (Reads.atCut r v k) L := ⟨h1, by rw [h2], by rw [h4], by rw [h5]⟩
    exact ⟨⟨hg.headers.of_eq h2 h3, h5 ▸ hg.digests, fun c hc => by
      obtain ⟨h, h'⟩ := hg.queue c (h7 ▸ hc)
      exact ⟨fun P hP => ⟨(h P hP).1, (h P hP).2.mono hG⟩, h'⟩⟩, hG,
      fun _ h => (by cases h), fun b hb => Or.inl (h6 ▸ hb)⟩
  have ind : EventInd r.2 v (Held r.2 v) (r.2.stateBefore k v)
      fun nd R _ cs => During (Reads.atCut r v k) nd.st (R ++ cs) := eventInd (hsel v).1 hk
  refine ⟨fun t he => ?_, fun o t he => ?_⟩
  · have hst : Reads.atCut r v (k + 1) = (r.2.tick (r.2.stateBefore k v) v t).1.st := by
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      simp only [Run.step, Function.update_self]
      rfl
    have hrel : r.2.releasesAt k = (r.2.tick (r.2.stateBefore k v) v t).2 := by
      simp only [Run.releasesAt, he]
    rw [hst, hrel, ← tickLog_state]
    by_cases hw : r.1.awake v t = true
    · have := ind.tick hw (fun d _ => held d) (start _ rfl rfl rfl rfl rfl rfl rfl)
      rwa [List.append_nil] at this
    · rw [tickLog_of_asleep hw]
      exact start _ rfl rfl rfl rfl rfl rfl rfl
  · have hst : Reads.atCut r v (k + 1) = (r.2.deliver (r.2.stateBefore k v) v o t).1.st := by
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      simp only [Run.step, Function.update_self]
      rfl
    have hrel : r.2.releasesAt k = (r.2.deliver (r.2.stateBefore k v) v o t).2 := by
      simp only [Run.releasesAt, he]
    rw [hst, hrel, ← deliverLog_state]
    have := ind.deliver (o := o) (t := t) (fun d _ => held d) (start _ rfl rfl rfl rfl rfl rfl rfl)
    rwa [List.append_nil] at this

/-- **Over the whole run**, without restarts: nodes stay good and their records grow, and for every
bid that a node counts as released it sent an envelope for that slot. -/
theorem throughout (hv : (epbsSystem ep V).Valid r)
    (hsel : ∀ v, r.2.ownKey v ∈ r.2.sel .builder ∧ r.2.ownKey v ∈ r.2.sel .localDuty ∧
      r.2.ownKey v ∈ r.2.sel .fg) (hno : ∀ (k : Nat) v t, r.2.events[k]? ≠ some (.restart v t))
    (v : V) :
    (∀ k, Good (Reads.atCut r v k)) ∧
    (∀ k t, r.2.SendsAt v k t → ∀ o ∈ r.2.releasesAt k, ObjOK (Reads.atCut r v (k + 1)) o) ∧
    (∀ k k', k ≤ k' → Grows (Reads.atCut r v k) (Reads.atCut r v k')) ∧
    ∀ k, ∀ b ∈ (Reads.atCut r v k).released, ∃ j < k, ∃ t, r.2.SendsAt v j t ∧
      Sent (r.2.releasesAt j) b := by
  have key : ∀ k, (Reads.atCut r v k).key = r.2.ownKey v := fun k =>
    FGProjection.RunCuts.key_stateBefore r.2 (Fintype.card_pos_iff.mpr ⟨v⟩) k v
  -- one event
  have step : ∀ k, Good (Reads.atCut r v k) →
      (∃ t, r.2.SendsAt v k t ∧
        During (Reads.atCut r v k) (Reads.atCut r v (k + 1)) (r.2.releasesAt k)) ∨
      (¬ ∃ t, r.2.SendsAt v k t) ∧ Reads.atCut r v (k + 1) = Reads.atCut r v k := by
    intro k hg
    obtain ⟨h1, h2⟩ := across hsel (key k) hg
    by_cases h : ∃ t, r.2.SendsAt v k t
    · obtain ⟨t, ht⟩ := h
      exact Or.inl ⟨t, ht, ht.elim (h1 t) fun ⟨o, ho⟩ => h2 o t ho⟩
    · refine Or.inr ⟨h, ?_⟩
      unfold Reads.atCut
      cases he : r.2.events[k]? with
      | none =>
        rw [show r.2.stateBefore (k + 1) = r.2.stateBefore k by
          simp [Run.stateBefore, List.take_add_one, he]]
      | some e =>
        have hne : e.node ≠ v := by
          rintro rfl
          cases e with
          | tick w t => exact h ⟨t, Or.inl he⟩
          | deliver w o t => exact h ⟨t, Or.inr ⟨o, he⟩⟩
          | restart w t => exact hno k w t he
        rw [r.2.stateBefore_succ he]
        cases e <;> exact congrArg Node.st (Function.update_of_ne (Ne.symm hne) _ _)
  have good : ∀ k, Good (Reads.atCut r v k) := by
    intro k
    induction k with
    | zero => exact init_good r.2 v
    | succ k ih =>
      rcases step k ih with ⟨-, -, h⟩ | ⟨-, h⟩
      · exact h.good
      · rw [h]; exact ih
  refine ⟨good, fun k t ht o ho => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rcases step k (good k) with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h.sent o ho
    · exact absurd ⟨t, ht⟩ h
  · induction k', hk using Nat.le_induction with
    | base => exact .refl _
    | succ n _ ih =>
      rcases step n (good n) with ⟨-, -, h⟩ | ⟨-, h⟩
      · exact ih.trans h.grows
      · rw [h]; exact ih
  · induction k with
    | zero => exact fun b hb => absurd hb List.not_mem_nil
    | succ k ih =>
      intro b hb
      rcases step k (good k) with ⟨t, ht, h⟩ | ⟨-, h⟩
      · rcases h.released b hb with h' | h' | ⟨P, hP, -⟩
        · obtain ⟨j, hj, h⟩ := ih b h'
          exact ⟨j, by omega, h⟩
        · exact ⟨k, by omega, t, ht, h'⟩
        · rw [outbox_nil_atCut r hv v (k + 1)] at hP
          cases hP
      · obtain ⟨j, hj, h⟩ := ih b (h ▸ hb)
        exact ⟨j, by omega, h⟩

end Consensus.EpbsGoldilocks.LostPayload
end
