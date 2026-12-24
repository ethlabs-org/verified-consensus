module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Execution
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold

public section

namespace Consensus.EpbsGoldilocks

open Consensus.ProtocolBlocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

open Classical in
/-- A retained HEAD from a non-equivocating seat is the exact stamped ballot,
not an equivocation pair. Target resolution is separate. -/
theorem AC.stamped_head_of_retained {n : Nat} {A : State n} {v : HeadVote n} {d : Time}
    (hret : RetainedBefore A (.head v) d)
    (huniq : ∀ a u b w, (a, u) ∈ A.heads → (b, w) ∈ A.heads →
      a.slot = v.slot → b.slot = v.slot → a.signer = v.signer → b.signer = v.signer → a = b) :
    ∃ u < d, (v, u) ∈ A.heads := by
  have pair {a : HeadVote n}
      (ha : a ∈ (A.heads.filter fun e => e.2 < d).map Prod.fst) :
      ∃ u < d, (a, u) ∈ A.heads := by
    obtain ⟨⟨b, u⟩, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hbu, hu⟩ := List.mem_filter.mp hb
    exact ⟨u, of_decide_eq_true hu, hbu⟩
  change Pool.counts (A.heads.filter fun e => e.2 < d) v at hret
  unfold Pool.counts at hret
  rcases hret with h | ⟨a, ha, b, hb, hne, has, hbs, hak, hbk⟩
  · exact pair h
  · obtain ⟨u, _, hau⟩ := pair ha
    obtain ⟨w, _, hbw⟩ := pair hb
    exact (hne (huniq a u b w hau hbw has hbs hak hbk)).elim

/-- Pool provenance rules out two ballots of an honest signer in one slot,
so equivocation cannot stand in for the retained ballot at this cut. -/
theorem stamped_head_atCut_of_honest (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {v : HeadVote (Fintype.card V)} {d : Time}
    (hj : j ≤ r.2.events.length) (honest : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (hret : RetainedBefore (Reads.atCut r y j).node.ac (.head v) d) :
    ∃ u < d, (v, u) ∈ (Reads.atCut r y j).node.ac.heads := by
  apply AC.stamped_head_of_retained hret
  intro a u b w ha hb has hbs hak hbk
  obtain ⟨i, _, hi⟩ := pool_ballot_emitted hv hj ha (hak.symm ▸ honest)
  obtain ⟨k, _, hk⟩ := pool_ballot_emitted hv hj hb (hbk.symm ▸ honest)
  exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b i k hi hk
    (hak.trans hbk.symm) (has.trans hbs.symm)

/-- Supply the restricted kernel on the original run; no all-run Sleepy premise. -/
def OutagePrefixSupply (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, CleanRun r → FaultyShort r →
    OutagePolicy r T b₀ b₁ → b₀ ≤ r.2.horizon → ACServiceBefore r b₀ → PrefixKernel r b₀

theorem outagePrefixSupply_iff : OutagePrefixSupply ep V ↔
    ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, CleanRun r → FaultyShort r →
      OutagePolicy r T b₀ b₁ → b₀ ≤ r.2.horizon → ACServiceBefore r b₀ → PrefixKernel r b₀ := by
  rfl

/-- A pre-stop fast-lock origin and the source of the read are comparable.
Taking ancestors of either, as `live` and `toFG` do, cannot create a conflict. -/
theorem PrefixKernel.compatible_below_origins {b : Time} (kernel : PrefixKernel r b)
    (clean : CleanRun r) {s l : Nat} {P Q a u : Node} (hP : OriginBy r b s P)
    (hQ : OriginBy r b l Q) (ha : RunExtends r a P) (hu : RunExtends r u Q) :
    CompatibleNodes r a u := by
  rcases kernel.origins s l P Q hP hQ with hPQ | hQP
  · exact run_extends_total clean (ha.trans hPQ) hu
  · exact run_extends_total clean ha (hu.trans hQP)

/-- A holder already covered by finality at event start needs no lock to cast
above the protected node. Replay may advance the cast's finalized root further. -/
theorem outage_cast_of_finalized_at_cut (clean : CleanRun r) {i : Nat}
    {v : HeadVote (Fintype.card V)} (hem : EmittedAt r v i) {a : Node}
    (cover : RunExtends r a ⟨(Reads.atCut r (r.2.key v.signer) i).node.fg.F.root, .pending⟩) :
    RunExtends r a v.target := by
  obtain ⟨q, hq, hv, hh⟩ := emittedAt_iff.mp hem
  have hi := emittedAt_lt_length clean.1 hem
  have hy : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) :=
    (head_cast_sends clean.1 hq hv).2.1.symm ▸ hh
  obtain ⟨e, he, ℓ, hc, _, hf⟩ := Family.mem_talliesAt_frame clean.1 hq hv
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hanc := finalized_anc_fgBeforeCall (List.getElem?_eq_some_iff.mp hp).1.le
    (fun k _ => fgBeforeCall_honestBlocks clean.1 hi hy (p := k))
  have hr := reachable_fgBeforeCall (r := r) (r.2.key v.signer) i 0
  have hF := fgBeforeCall_honestBlocks clean.1 hi hy (p := 0)
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hpath := runExtends_pending_of_anc (honestChildBinds clean.1 clean.2) hF hanc .pending
  apply cast_extends_below_root clean.1 hi hy hq hv
  rw [hf, acCall_frame_eq_replay hp hc]
  exact cover.trans hpath

/-- OB-L at the actual FG-source call: a recent live fast target is comparable
with the protected refined node. This is about the domain projection of a lock,
not just its stored beacon or its stored target. -/
def OutageLiveFastCompatible (r : (epbsSystem ep V).Run) (a : Node) (cut : Nat) : Prop :=
  ∀ y i, i < cut → r.2.point.HonestAt y (evtTime r i) → ∀ e ∈ eventLog r y i,
    ∀ ℓ, e.cut = .ac ℓ → ℓ.call = .toFG →
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    ∀ l ∈ AC.live sp (eraseState e.acPre) (eraseFrame ℓ.frame) t,
      l.fast → sp.slot t ≤ l.slot + 2 → CompatibleNodes r a l.target

theorem OutageLiveFastCompatible.mono {a : Node} {cut cut' : Nat}
    (h : OutageLiveFastCompatible r a cut) (hle : cut' ≤ cut) : OutageLiveFastCompatible r a cut' :=
  fun y i hi => h y i (hi.trans_le hle)

/-- Compatible fast locks in every logged pre-state give compatible live fast targets: the live
rule moves a lock only to an ancestor of its stored target. Those inputs and FULL-line viability
are needed to keep the projection *above* the protected node. -/
theorem outage_live_fast_of_entry_locks (clean : CleanRun r) {a : Node} {cut : Nat}
    (stored : ∀ y i, i < cut → HonestCut r y (i + 1) →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
        (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks, l.fast = true →
        CompatibleNodes r a l.target) : OutageLiveFastCompatible r a cut := by
  intro y i hi hy e he ℓ hℓ _ sp t l hl hf _
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hil := (isCall_of_log_index (List.getElem?_eq_some_iff.mp hp).1).1
  have hsub := fgBeforeCall_honestBlocks clean.1 hil hy (p := p)
  rw [acCall_frame_eq_replay hp hℓ] at hl
  obtain ⟨m, hm, _, ⟨_, ⟨C, hC, _⟩, _⟩, _, hfast, _, _, hbelow⟩ := AC.mem_live hl
  have hlm := runExtends_of_erase (Φ := (fgBeforeCall r y i p).toFrame) (fun _ h => hsub h.1)
    ⟨C, hsub hC.1⟩ hbelow
  rcases stored y i hi ⟨hil, hy⟩ p e hp m hm (hfast ▸ hf) with ham | hma
  · exact run_extends_total clean ham hlm
  · exact Or.inr (hlm.trans hma)

open Goldilocks in
/-- **A row signed while its signer was honest names a PENDING entry compatible with the protected
line**, whoever holds it. The report behind the row has its source below a recent live fast lock,
and the named entry is an ancestor of that source. -/
theorem outage_honest_row_compatible (clean : CleanRun r) {p : Node} {i : Nat}
    (locks : OutageLiveFastCompatible r p i) {a : Goldilocks.FG.Att (Fintype.card V)}
    (h : HonestRow r i a) : CompatibleNodes r p ⟨a.T, .pending⟩ := by
  obtain ⟨j, hj, hsign, hon⟩ := honestRow_iff.1 h
  obtain ⟨q, _, _, hrep, -, -, -, hT⟩ := signAt_report hsign
  obtain ⟨R, hR, hRE, -⟩ := report_in_frame q _ _ hrep
  obtain ⟨e, he, l, hl, hf, hs, L, hL, hLr, hRL⟩ := report_source_lock hrep hR hRE
  obtain ⟨_, he', ℓ, hc, hcall, rfl, -⟩ := hrep
  obtain rfl := Option.some.inj (he.symm.trans he')
  have compat := locks _ j hj hon e (List.mem_of_getElem? he) ℓ hc hcall l hl hf hs
  have hjl := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hsub := fgBeforeCall_honestBlocks clean.1 hjl hon (p := q)
  rw [acCall_frame_eq_replay he hc] at hR hL hRL
  obtain ⟨⟨E, hE, hEr, hER, _, hET⟩, _⟩ := Store.entry_state_of_source _ _ _ _
    (reachable_fgBeforeCall (r := r) _ j q) R hR.1
  have hTE : a.T = E.root := by
    rw [hT, ← hRE]
    exact (congrArg (fun x => ((fgBeforeCall r _ j q).σ x).Th) hEr.symm).trans (hET.trans hEr.symm)
  have path := runExtends_pending_of_anc (honestChildBinds clean.1 clean.2) (hsub hE)
    ((Anc.mono hsub hER).trans (Anc.mono (fun _ h => hsub h.1) hRL)) l.target.status
  rw [hLr, ← hTE] at path
  exact compat.elim (fun h => run_extends_total clean h path) fun h => Or.inr (path.trans h)

/-- Cache compatibility at PENDING follows from the historical live-lock invariant.
It does not assert that a FULL ancestor is still viable in the current FG frame. -/
theorem outage_cache_pending_compatible (clean : CleanRun r) (hfail : FaultyShort r)
    {p : Node} {v : V} {i : Nat} (hi : HonestCut r v i)
    (locks : OutageLiveFastCompatible r p i) {X : Beacon (Fintype.card V)}
    (hX : X = (Reads.atCut r v i).node.fg.J ∨ X = (Reads.atCut r v i).node.fg.F)
    (nonGenesis : X.root ≠ ep.genesisRoot) : CompatibleNodes r p ⟨X.root, .pending⟩ := by
  obtain ⟨_, _, _, _, _, a, _, ⟨hT, _⟩, hrow⟩ :=
    ((certRows_atCut clean hfail hi).cache_row
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1 X hX).resolve_left nonGenesis
  exact hT ▸ outage_honest_row_compatible clean locks hrow

end Consensus.EpbsGoldilocks

end
