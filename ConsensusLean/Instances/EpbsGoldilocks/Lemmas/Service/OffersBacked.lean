module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt

public section

/-! # Every AC offer is backed by a seen bid, and the AC proposer key is the node's key

The AC state records a bid offer only on receiving the bid message, which a node processes only
from a seen authentic bid object; no other AC step touches the offers or the proposer key, and
seen objects are never dropped. So at every cut every offer is said by a seen authentic bid
object and the proposer key is the node's own key (`OffersOk`, `offersOk_atCut`): an own
proposal's bid is its own or backed by its carried objects. -/

namespace Consensus.EpbsGoldilocks

open Wire

namespace AC

variable (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

/-- The proposal header's bid is of the current slot, and self-built or an offer. -/
theorem proposal_bid {A' : State sp.n}
    {d : Goldilocks.DutyHead sp.n (List (Goldilocks.FG.Att sp.n)) (Header sp.n)}
    {h : Header sp.n} (hp : proposal sp A Φ t = (A', some (d, h))) :
    h.bid.slot = sp.slot t ∧ (h.bid.builder = A.proposerKey ∨ h.bid ∈ A.offers) := by
  classical
  unfold proposal at hp
  split at hp
  · cases hp
  rcases hW : walk sp A Φ t true false with ⟨U, H, d₀⟩
  rw [hW] at hp
  dsimp only at hp
  simp only [Prod.mk.injEq, Option.some.injEq] at hp
  obtain ⟨-, -, rfl⟩ := hp
  dsimp only
  cases ho : (A.offers.filter fun b =>
      decide (b.slot = sp.slot t ∧ b.builder ≠ A.proposerKey)).head? with
  | none => exact ⟨rfl, Or.inl rfl⟩
  | some b =>
    have hb := List.mem_of_mem_head? ho
    obtain ⟨hb, hc⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at hc
    exact ⟨hc.1, Or.inr hb⟩

end AC

section AC

variable (sp : Goldilocks.AC.ACParams)

theorem offers_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).offers = A.offers ∧
      (AC.optimistic sp A Φ t).proposerKey = A.proposerKey := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try exact ⟨rfl, rfl⟩) <;> simp only [AC.record] <;> split <;>
    exact ⟨rfl, rfl⟩

theorem offers_tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.offers = A.offers ∧
      (AC.tryHead sp A Φ t k).1.proposerKey = A.proposerKey := by
  unfold AC.tryHead
  dsimp only
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  rw [(offers_optimistic sp _ _ _).1, (offers_optimistic sp _ _ _).2]
  unfold AC.receive
  exact ⟨rfl, rfl⟩

theorem offers_receive (A : State sp.n) (t : Time) (m : Message sp.n) :
    (∀ b ∈ (AC.receive sp A t m).offers, b ∈ A.offers ∨ m = .bid b) ∧
      (AC.receive sp A t m).proposerKey = A.proposerKey := by
  classical
  cases m <;> simp only [AC.receive]
  all_goals first
    | exact ⟨fun b hb => Or.inl hb, trivial⟩
    | (split
       · exact ⟨fun b hb => Or.inl hb, rfl⟩
       · refine ⟨fun b hb => ?_, rfl⟩
         rcases List.mem_append.mp hb with hb | hb
         · exact Or.inl hb
         · rw [List.mem_singleton] at hb; subst hb; exact Or.inr rfl)
    | (split <;> exact ⟨fun b hb => Or.inl hb, rfl⟩)

theorem offers_tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.offers = A.offers ∧
      (AC.tick sp A Φ t k).1.proposerKey = A.proposerKey := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).offers = A.offers ∧
      (AC.regular sp A Φ t s).proposerKey = A.proposerKey := by
    unfold AC.regular
    dsimp only
    split <;> (try exact ⟨rfl, rfl⟩)
    split <;> (try exact ⟨rfl, rfl⟩)
    unfold AC.record
    split <;> exact ⟨rfl, rfl⟩
  unfold AC.tick
  dsimp only
  split <;> try exact ⟨rfl, rfl⟩
  split
  · exact offers_tryHead ..
  split <;> try exact ⟨rfl, rfl⟩
  split <;> dsimp only [AC.receive] <;> split <;> first | exact ⟨rfl, rfl⟩ | exact hr _

end AC

section Node

variable {ep : EpbsParams} {p : Model.Public}

theorem offers_onMessage (L : Family.Local ep p) (m : Message p.n) :
    (∀ b ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.offers,
      b ∈ L.node.ac.offers ∨ m = .bid b) ∧
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.proposerKey =
      L.node.ac.proposerKey := by
  change (∀ b ∈ (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _)
      _ _ _).1.offers, _) ∧ (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState L.node.ac)
      _ m) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [(offers_tryHead ..).1, (offers_tryHead ..).2,
    (offers_optimistic ..).1, (offers_optimistic ..).2]
  exact offers_receive _ _ _ _

theorem offers_onBlock (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.offers = L.node.ac.offers ∧
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.proposerKey =
      L.node.ac.proposerKey := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  change (AC.tryHead _ (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _)
      _ _ _).1.offers = _ ∧ (AC.tryHead _ (AC.optimistic _ (if _ then eraseState L.node.ac
      else _) _ _) _ _ _).1.proposerKey = _
  rw (config := {transparency := .default}) [(offers_tryHead ..).1, (offers_tryHead ..).2,
    (offers_optimistic ..).1, (offers_optimistic ..).2]
  split <;> exact ⟨rfl, rfl⟩

end Node

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The AC proposer key is the node's key, and every AC offer is said by a seen authentic bid. -/
def OffersOk (L : Local ep p) : Prop :=
  L.node.ac.proposerKey = L.key ∧ ∀ b ∈ L.node.ac.offers, acObj b.builder (.bid b) ∈ L.seen

theorem offersOk_iff (L : Local ep p) : OffersOk L ↔
    L.node.ac.proposerKey = L.key ∧ ∀ b ∈ L.node.ac.offers, acObj b.builder (.bid b) ∈ L.seen :=
  Iff.rfl

theorem OffersOk.of_sub {L U : Local ep p} (h : OffersOk L) (hk : U.key = L.key)
    (hs : L.seen ⊆ U.seen) (hp : U.node.ac.proposerKey = L.node.ac.proposerKey)
    (ho : ∀ b ∈ U.node.ac.offers, b ∈ L.node.ac.offers ∨ acObj b.builder (.bid b) ∈ U.seen) :
    OffersOk U := by
  refine ⟨hp.trans (h.1.trans hk.symm), fun b hb => ?_⟩
  rcases ho b hb with hb | hz
  · exact hs (h.2 b hb)
  · exact hz

theorem OffersOk.of_eq {L U : Local ep p} (h : OffersOk L) (hk : U.key = L.key)
    (hs : L.seen ⊆ U.seen) (hp : U.node.ac.proposerKey = L.node.ac.proposerKey)
    (ho : U.node.ac.offers = L.node.ac.offers) : OffersOk U :=
  h.of_sub hk hs hp fun _ hb => Or.inl (ho ▸ hb)

/-- **Ingesting keeps `OffersOk`**: a new offer comes from the seen bid object itself. -/
theorem OffersOk.ingest {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.ingest L o ds) := by
  classical
  have hc : ∀ x ∈ L.seen, x ∈ o :: L.seen := fun _ hx => List.mem_cons_of_mem _ hx
  by_cases fwd : Forwarding o
  · unfold Family.ingest; simp only [fwd, ite_true]; exact h
  by_cases seen : o ∈ L.seen
  · unfold Family.ingest; simp only [fwd, seen, ite_true, ite_false]; exact h
  by_cases fut : futureSlot L o
  · unfold Family.ingest; simp only [fwd, seen, fut, ite_true, ite_false]; exact h
  by_cases dep : missingDependency L o
  · unfold Family.ingest; simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact h.of_eq rfl (fun _ hx => hx) rfl rfl
  unfold Family.ingest
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m hm
    split
    · rename_i ha
      let U : Local ep p := { L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay }
      obtain ⟨h1, h2⟩ := offers_onMessage U m
      refine h.of_sub rfl hc h2 fun b hb => ?_
      rcases h1 b hb with hb | hbm
      · exact Or.inl hb
      · have heq : ∀ (x : Object p.n), x.msg = .data (.ac (.bid b)) →
            authentic x (.bid b) → x.carried = [] → x = acObj b.builder (.bid b) := by
          rintro ⟨k, m, cs⟩ hmsg hs hcs
          change k = .signed b.builder .builder at hs
          change m = _ at hmsg
          change cs = [] at hcs
          rw [hs, hmsg, hcs]; rfl
        have he := heq o (hbm ▸ hm) (hbm ▸ ha.1) ha.2
        exact Or.inr (List.mem_cons.mpr (Or.inl he.symm))
    · exact h.of_eq rfl hc rfl rfl
  · split
    · exact h.of_eq rfl hc rfl rfl
    · exact h.of_eq rfl hc rfl rfl
  · exact h.of_eq rfl hc rfl rfl
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      split
      · rename_i hcond
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations (i.beacon ep.genesisRoot dg k).root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := { L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}} }
        obtain ⟨h1, h2⟩ := offers_onBlock U (i.beacon ep.genesisRoot dg k)
        have hpub : OffersOk (publish U (some o)
            (Goldilocks.Node.onBlock U.key U.node U.time (i.beacon ep.genesisRoot dg k))) :=
          h.of_eq rfl hc h2 h1
        split
        · exact hpub.of_eq rfl (fun _ hx => hx) rfl rfl
        · exact hpub
      · exact h.of_eq rfl hc rfl rfl
    · exact h.of_eq rfl hc rfl rfl

theorem OffersOk.release {L : Local ep p} (h : OffersOk L) :
    OffersOk (Family.release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · exact h

theorem OffersOk.retry (k : Nat) {L : Local ep p} (h : OffersOk L) :
    OffersOk (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((OffersOk.ingest (L := {L with pending := L.pending.erase e}) h _ _).release)

theorem OffersOk.process {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.process L o ds) := by
  unfold Family.process
  have h' : OffersOk (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := OffersOk) _ _ h'
  intro U hu x _
  exact (hu.ingest x ds).release.retry _

theorem OffersOk.recordOwn {L : Local ep p} (h : OffersOk L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : OffersOk (Family.recordOwn L o ds) := by
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu := ((OffersOk.ingest (L := Family.noteProposals L [o] ds) h o ds).release).retry
    (if L.atTick then 0 else S.pending.length)
  unfold Family.recordOwn
  dsimp only
  exact hu

theorem OffersOk.act {L : Local ep p} (h : OffersOk L) (d : Duty) :
    OffersOk (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact OffersOk.retry (L := L) _ h
  | receive t =>
    have h₀ : OffersOk ({L with time := t, inbox := []} : Local ep p) := h
    have : OffersOk (L.inbox.foldl (fun u e => Family.process u e.1 e.2)
        ({L with time := t, inbox := []} : Local ep p)) := by
      apply List.foldlRecOn (motive := OffersOk) _ _ h₀
      intro U hU e _
      exact hU.process e.1 e.2
    exact this
  | tick t =>
    exact h.of_eq rfl (fun _ hx => hx) (offers_tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).2
      (offers_tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1
  | release => exact h.release
  | propose s =>
    have hp : (Goldilocks.Node.acProposal L.node L.time).1.ac.offers = L.node.ac.offers ∧
        (Goldilocks.Node.acProposal L.node L.time).1.ac.proposerKey = L.node.ac.proposerKey := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.offers = _ ∧
        (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.proposerKey = _
      simp only [AC.proposal]
      split <;> exact ⟨rfl, rfl⟩
    simp only [Family.act]
    split <;> exact h.of_eq rfl (fun _ hx => hx) hp.2 hp.1
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h
      · split
        · exact h
        · exact h
    · rw [Family.act_attest_of_not_public L hp]
      exact h

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem tick_offersOk (nd : CallLog.EngineNode ep E) (y : V) (t : Time)
    (h : OffersOk nd.st) : OffersOk (ρ.tick nd y t).1.st := by
  have hc : OffersOk ((Model.protoOf (epbsFamily ep) E).clock nd.st t
      (Model.mempool ρ.inbox y t)) := by exact h
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]; exact hc
  rw [ρ.tick_of_awake nd y t hw]
  refine releaseAll_pres ρ OffersOk _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ OffersOk y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ OffersOk y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

theorem deliver_offersOk (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time)
    (h : OffersOk nd.st) : OffersOk (ρ.deliver nd y o t).1.st := by
  have hc : OffersOk ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by exact h
  rw [ρ.deliver_eq nd y o t]
  refine releaseAll_pres ρ OffersOk _ _ _ ?_ (fun c _ L hL => hL.recordOwn _ _)
  exact runDuties_pres ρ OffersOk y _ _ hc fun d _ nd' hq =>
    dutyStep_pres ρ OffersOk y nd' d hq (hq.act d) (fun c _ L hL => hL.recordOwn _ _)

end Engine

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every offer at a cut has a seen bid object and the proposer key is local. -/
theorem offersOk_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    OffersOk (Reads.atCut r y k) := by
  induction k with
  | zero => exact ⟨rfl, fun b hb => by cases hb⟩
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact tick_offersOk r.2 _ y t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_offersOk r.2 _ y o t ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

open Model in
/-- The first duty at a slot boundary emits nothing. With an empty outbox it can only
record forwarding wrappers, which change neither the inputs to proposal nor the seen list. -/
theorem proposal_read_fields {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {k : Nat} {y : V} {t : Time} (_he : r.2.events[k]? = some (.tick y t))
    {ds₁ ds₂ : List Duty} {s : Nat}
    (hd : (protoOf (epbsFamily ep) r.1).duties t = ds₁ ++ .propose s :: ds₂) :
    let nd := r.2.stateBefore k y
    let U := (r.2.runDuties y ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t
      (mempool r.2.inbox y t), nd.seen⟩ ds₁).1.st
    let L := Reads.atCut r y k
    U.seen = L.seen ∧ U.node.ac.envelopes = L.node.ac.envelopes ∧ U.key = L.key ∧
      U.node.fg = L.node.fg ∧ U.node.ac.heads = L.node.ac.heads ∧
      U.node.ac.offers = L.node.ac.offers ∧ U.node.ac.proposerKey = L.node.ac.proposerKey ∧
      (params U).slot U.time = s ∧ U.time = t := by
  classical
  let nd := r.2.stateBefore k y
  let P := (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox y t)
  have hpre : ds₁ = [.tick t] ∧ (params P).slot t = s ∧ t = (params P).ts s := by
    change [Duty.tick t] ++
      (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
      [.receive t, .release, .attest, .retry] = _ at hd
    have hm : Duty.propose s ∈ ds₁ ++ .propose s :: ds₂ :=
      List.mem_append_right _ List.mem_cons_self
    rw [← hd] at hm
    by_cases hb : t > 0 ∧ t % (4 * r.1.ΔAC) = 0 <;> simp only [hb, ↓reduceIte] at hd hm
    swap
    · split at hm <;> simp at hm
    have h := hb
    have ht := ProtocolBlocks.slot_eq (params P) h.1.le
    change ((params P).slot t : Int) = t / (4 * r.1.ΔAC) at ht
    have hs : s = (t / (4 * r.1.ΔAC)).toNat := by split at hm <;> simp at hm; exact hm
    refine ⟨?_, by omega, ?_⟩
    · cases ds₁ with
      | nil => cases hd
      | cons d ds =>
        obtain ⟨rfl, htail⟩ := List.cons.inj hd
        cases ds with
        | nil => rfl
        | cons d ds =>
          have hmem : Duty.propose s ∈ ds.append (.propose s :: ds₂) :=
            List.mem_append_right _ List.mem_cons_self
          have htail' := (List.cons.inj htail).2
          rw (config := {transparency := .default}) [← htail'] at hmem
          split at hmem <;> simp at hmem
    · change t = 4 * r.1.ΔAC * (s : Int)
      rw [show (s : Int) = t / (4 * r.1.ΔAC) by omega,
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.2)]
  obtain ⟨rfl, hs, ht⟩ := hpre
  let Q := fun U : Local ep (pubOf r.1) => U.seen = nd.st.seen ∧
    U.node.ac.envelopes = nd.st.node.ac.envelopes ∧ U.key = nd.st.key ∧
    U.node.fg = nd.st.node.fg ∧ U.node.ac.heads = nd.st.node.ac.heads ∧
    U.node.ac.offers = nd.st.node.ac.offers ∧ U.node.ac.proposerKey = nd.st.node.ac.proposerKey ∧
    U.time = t ∧ U.atTick = true
  suffices H : Q (r.2.dutyStep y ⟨P, nd.seen⟩ (.tick t)).1.st by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,-⟩ := H
    exact ⟨h1,h2,h3,h4,h5,h6,h7,(congrArg (params P).slot h8).trans hs, h8⟩
  have hem := AC.tick_slotStart (sp := params P) (eraseState P.node.ac)
    (eraseFrame (Goldilocks.Node.frame P.node)) P.key (t := t) (by rw [hs]; exact ht)
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  swap
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine releaseAll_invariant (P := protoOf (epbsFamily ep) r.1) Q _ _ _ _ ?_ ?_
  · intro L o ds ho hL
    obtain ⟨m, parts, hc, -, -, rfl⟩ := r.2.mem_signedCandidate_msgs.mp
      (releaseAll_subset (P := protoOf (epbsFamily ep) r.1) _ _ _ _ _ ho)
    rcases List.mem_append.mp hc with hc | hc
    · change (m, parts) ∈ P.outbox ++ _ at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact absurd hc (by
          rw [show P.outbox = [] from outbox_nil_atCut r hv y k]
          intro h; cases h)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
        change (m, parts) ∈ List.map _ (AC.tick (params P) (eraseState P.node.ac)
          (eraseFrame (Goldilocks.Node.frame P.node)) t P.key).2 at hc
        rw [hem] at hc; cases hc
    obtain ⟨f, -, hf⟩ := List.mem_map.mp hc
    obtain ⟨tm, hf'⟩ := forwardCandidate_msg f
    have hfw : ∀ a, Forwarding (Obj.mk a m parts) := fun _ =>
      ⟨tm, hf'.imp ((congrArg Prod.fst hf).symm.trans) fun ⟨a, ha⟩ =>
        ⟨a, (congrArg Prod.fst hf).symm.trans ha⟩⟩
    have hat : L.atTick = true := hL.2.2.2.2.2.2.2.2
    change Q (Family.recordOwn L _ ds)
    simp only [Family.recordOwn, Family.ingest, hat, ↓reduceIte, Family.retry]
    rw (config := {transparency := .default}) [ite_eq_left (hfw _)]
    unfold Family.release
    dsimp only
    split <;> exact hL
  · change Q (Family.act P (.tick t)).1
    simp only [Family.act, publish, transition, Goldilocks.Node.acCall]
    have heq : ((epbsAC (params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t
        .tick).1 = eraseState P.node.ac := congrArg Prod.fst hem
    rw (config := {transparency := .default}) [heq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Run

end Family

end Consensus.EpbsGoldilocks

end
