module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Kept
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Witnesses
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs

public section

/-! # Admission and acceptance of a received forwarding chain under growing faults

`received_forward_kept_before_of_released_at`: a receipt, before a deadline, of a forwarding
envelope that its signer released while honest gives the recipient's admission of the forwarded
block to its dependency store `K` before that deadline, with no premise on the recipient's `Σ.F`
and without a constant-fault premise. `received_forward_accepted_before_of_released_at` is its
corollary for a block above the recipient's finalized block: acceptance into `Σ.T`. The recipient
is honest at a time `t₀` no earlier than every cut before its reading cut `j` (it may be
compromised by the time of cut `j` itself); ancestry is read inside the blocks held while honest.
The signer is honest at its stamp, with the envelope its genuine release there.

Every wrapper nested in a genuine release is in the signer's view after it, hence was itself
released, and admitted to `K`, by the signer while honest (`released_forward_source_kept_at`).
Each such wrapper also carries the wrappers of its block's witness roots
(`released_forward_witnesses_carried`). The dependency-first traversal is
`forward_receipt_kept_at`, with the receiver read on its prefix through the later of `t₀` and the
delivery. -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- Events in list order have nondecreasing times. -/
private theorem sendsAt_time_le (hv : rho.ExecutionValid) {j j' : Nat} {w w' : V} {s s' : Time}
    (hs : rho.SendsAt w j s) (hs' : rho.SendsAt w' j' s') (hjj : j ≤ j') : s ≤ s' := by
  rcases hjj.lt_or_eq with hlt | rfl
  · rcases hs with hs | ⟨_, hs⟩ <;> rcases hs' with hs' | ⟨_, hs'⟩ <;>
      rcases keyLe_of_lt S rho hv hs hs' hlt with h | ⟨h, _⟩ <;> first | exact h.le
  · rcases hs with hs | ⟨_, hs⟩ <;> rcases hs' with hs' | ⟨_, hs'⟩ <;>
      rw [hs] at hs' <;> cases hs' <;> exact le_rfl

/-- **Wrappers in a genuine release.** Every forwarding wrapper signed by `x` and contained in an
object that `x` released at its event `j₀` at `t`, while honest at `t`, was itself admitted to
`K` by `x` before the end of `j₀`, at its stamp `tq ≤ t`. -/
private theorem released_forward_source_kept_at (hv : rho.ExecutionValid)
    {j₀ : Nat} {x : Fin (Fintype.card V)} {t : Time} {o q : Wire (Fintype.card V) S.vote}
    (hs : rho.SendsAt (rho.key x) j₀ t) (ho : o ∈ rho.releasesAt j₀)
    (hx : rho.key x ∉ rho.faultyAt t) (hq : Model.Obj.Contains o q)
    {tq : Time} {pq : Option (Wire (Fintype.card V) S.vote)} {C : Blk (S.params (Model.pubOf E) hn)}
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash q) q =
      some (x, tq, pq, C)) :
    ∃ k < cutMap S rho hn (j₀ + 1), (simTraceAt S rho hn).KeptAt x k C ∧
      (simTraceAt S rho hn).time k = tq ∧ tq ≤ t := by
  have hj₀ : j₀ < rho.events.length := by
    rcases hs with hs | ⟨_, hs⟩ <;> exact (List.getElem?_eq_some_iff.mp hs).1
  have hct : rho.cutTime (j₀ + 1) = t := by
    rcases hs with hs | ⟨_, hs⟩ <;> simp [Model.Run.cutTime, hs, Model.Event.time]
  have hview : o ∈ rho.ViewIdx (rho.key x) (j₀ + 1) :=
    rho.mem_viewIdx_iff.mpr ⟨j₀, o, Nat.lt_succ_self _, Or.inl ⟨t, hs, ho⟩, .refl _⟩
  have hxh : x ∈ honestKeysAt S rho (rho.cutTime (j₀ + 1)) := by
    rw [mem_honestKeysAt_iff, hct]
    exact fun h => hx (rho.faultyAt_mono (min_le_left _ _) h)
  have hsign : rho.signerOf q = some (rho.key x) := by
    change q.signer?.map rho.key = some (rho.key x)
    rw [witnessedDecodeForward_signer hd]
    rfl
  obtain ⟨j, hj, s, hsj, hqj⟩ := contained_view_released_at S rho hv hj₀ hview hq hxh hsign
  have hkx : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply _
  have hd' := hd
  rw [← hkx] at hd'
  have hst := released_forward_stamp S rho hn hv hsj hqj hd'
  have hacc : ∃ k < cutMap S rho hn (j + 1),
      (simTrace S rho hn).KeptAt (rho.ownKey (rho.key x)) k C ∧
      (simTrace S rho hn).time k = tq := by
    rcases hsj with hsj | ⟨receipt', hsj⟩
    · exact tick_released_forward_kept S rho hn hv hsj hqj hd'
    · exact delivery_released_forward_kept S rho hn hv hsj hqj hd'
  obtain ⟨k, hk, ha, ht⟩ := hacc
  rw [simTraceAt_eq]
  exact ⟨k, hk.trans_le (cutMap_mono S rho hn (by omega)), hkx ▸ ha, ht,
    hst ▸ sendsAt_time_le S rho hv hsj hs (by omega)⟩

/-- **Witness wrappers in a genuine release.** A forwarding wrapper signed by `x`, contained in an
object that `x` released while honest, and whose block `x` admitted to `K` at cut `k` while honest,
carries a wrapper signed by `x` of every witness root of its block (read against `x`'s kept state
of the parent after that cut), stamped no later than it. The wrapper is a release of `x` at an
earlier event (`contained_view_released_at`), built at the block's admission with the stored
wrappers of the witness roots (`tick_released_forward_witnessed`,
`delivery_released_forward_witnessed`); honest nodes record one state per kept block
(`keptσ_eq_at`). -/
private theorem released_forward_witnesses_carried (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn))
    {j₀ : Nat} {x : Fin (Fintype.card V)} {t : Time} {o q : Wire (Fintype.card V) S.vote}
    (hs : rho.SendsAt (rho.key x) j₀ t) (ho : o ∈ rho.releasesAt j₀)
    (hx : rho.key x ∉ rho.faultyAt t) (hq : Model.Obj.Contains o q)
    {tq : Time} {pq : Option (Wire (Fintype.card V) S.vote)} {C : Blk (S.params (Model.pubOf E) hn)}
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash q) q =
      some (x, tq, pq, C))
    {k : Nat} (hk : (simTraceAt S rho hn).KeptAt x k C)
    (hxk : x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k)) :
    ∀ pr, C.parent = some pr →
      ∀ w ∈ witnessRoots (S.params (Model.pubOf E) hn)
          (((simTraceAt S rho hn).state x (k + 1)).fg.keptσ pr) C,
        ∃ qw ∈ q.carried, ∃ tw pw W,
          witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash q) qw =
            some (x, tw, pw, W) ∧ W.root = w ∧ tw ≤ tq := by
  intro pr hpr
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  -- The wrapper is a release of `x` at an event no later than `j₀`, at its stamp.
  have hj₀ : j₀ < rho.events.length := by
    rcases hs with hs | ⟨_, hs⟩ <;> exact (List.getElem?_eq_some_iff.mp hs).1
  have hct : rho.cutTime (j₀ + 1) = t := by
    rcases hs with hs | ⟨_, hs⟩ <;> simp [Model.Run.cutTime, hs, Model.Event.time]
  have hview : o ∈ rho.ViewIdx (rho.key x) (j₀ + 1) :=
    rho.mem_viewIdx_iff.mpr ⟨j₀, o, Nat.lt_succ_self _, Or.inl ⟨t, hs, ho⟩, .refl _⟩
  have hxh : x ∈ honestKeysAt S rho (rho.cutTime (j₀ + 1)) := by
    rw [mem_honestKeysAt_iff, hct]
    exact fun h => hx (rho.faultyAt_mono (min_le_left _ _) h)
  have hsign : rho.signerOf q = some (rho.key x) := by
    change q.signer?.map rho.key = some (rho.key x)
    rw [witnessedDecodeForward_signer hd]
    rfl
  obtain ⟨j, hj, s, hsj, hqj⟩ := contained_view_released_at S rho hv hj₀ hview hq hxh hsign
  have hkx : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply _
  have hd' := hd
  rw [← hkx] at hd'
  have hst := released_forward_stamp S rho hn hv hsj hqj hd'
  have hst_le : s ≤ t := sendsAt_time_le S rho hv hsj hs (by omega)
  have hxs : x ∈ honestKeysAt S rho s := by
    rw [mem_honestKeysAt_iff]
    exact fun h => hx (rho.faultyAt_mono ((min_le_left _ _).trans hst_le) h)
  -- A cut of `x`'s trace, read on the prefix through `s`, keeping the parent and naming the witness
  -- wrappers against its kept parent state.
  obtain ⟨n, hbn, ⟨P, hProot, hPn⟩, hwit⟩ : ∃ n, (∀ m < n, (simTraceAt S rho hn).time m ≤ s) ∧
      (∃ P : Blk (S.params (Model.pubOf E) hn), P.root = pr ∧
        P ∈ ((simTraceAt S rho hn).state x n).fg.keptSet) ∧
      ∀ w ∈ witnessRoots (S.params (Model.pubOf E) hn)
          (((simTraceAt S rho hn).state x n).fg.keptσ pr) C,
        ∃ qw ∈ q.carried, ∃ tw pw W,
          witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash q) qw =
            some (x, tw, pw, W) ∧ W.root = w ∧ tw ≤ tq := by
    rw [simTraceAt_eq]
    rcases hsj with hsj | ⟨receipt', hsj⟩
    · have hjl : j ≤ rho.events.length := (List.getElem?_eq_some_iff.mp hsj).1.le
      have hb := cutMap_time_le S rho hn hv (i := j) hjl
      have hc := Obligations.Growing.cutTime_le_of_event rho hv hsj
      have h := tick_released_forward_witnessed S rho hn hv hsj hqj hd' hpr
      rw [hkx] at h
      refine ⟨cutMap S rho hn j, fun m hm => ?_, h⟩
      have := hb m hm
      rw [simTraceAt_eq] at this
      exact this.trans hc
    · have hjl : j + 1 ≤ rho.events.length := (List.getElem?_eq_some_iff.mp hsj).1
      have hb := cutMap_time_le S rho hn hv (i := j + 1) hjl
      have hc : rho.cutTime (j + 1) = s := by simp [Model.Run.cutTime, hsj, Model.Event.time]
      have h := delivery_released_forward_witnessed S rho hn hv hsj hqj hd' hpr
      rw [hkx] at h
      refine ⟨cutMap S rho hn (j + 1), fun m hm => ?_, h⟩
      have := hb m hm
      rw [simTraceAt_eq] at this
      exact this.trans hc.le
  -- The parent `x` kept after cut `k` is `P`, with the same state.
  have hs0 : 0 ≤ s := by
    rcases hsj with hsj | ⟨_, hsj⟩ <;> exact (hv.in_horizon _ (List.mem_of_getElem? hsj)).1
  obtain ⟨acc₀, hc₀, -, hpost₀⟩ := (RunTrace.keptAt_iff _ _ _ _).mp hk
  have hbk : ∀ m < k + 1, (simTraceAt S rho hn).time m ≤ (simTraceAt S rho hn).time k :=
    fun m hm => hrun.time_mono (by omega)
  have hRx := reachable_upTo hrun (hrun.time_nonneg k) hbk hxk
  have hCx : C ∈ ((simTraceAt S rho hn).state x (k + 1)).fg.keptSet := by
    change ((simTraceAt S rho hn).state x (k + 1)).fg.kept C.root = some C
    rw [(simTraceAt S rho hn).state_succ_of_call hc₀]; exact hpost₀
  obtain ⟨Z, hZ, hpZ⟩ : ∃ Z : Blk (S.params (Model.pubOf E) hn),
      Z ∈ ((simTraceAt S rho hn).state x (k + 1)).fg.keptSet ∧ C.parent = some Z.root := by
    rcases hRx.kept_step hCx with hg | ⟨Z, hZ, hpZ, -⟩
    · rw [hg] at hpr; cases hpr
    · exact ⟨Z, hZ, hpZ⟩
  obtain rfl : Z = P := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc
    (Compose.Growing.mem_honestKept.2 ⟨x, k + 1, _, hrun.time_nonneg k, hbk, hxk, hZ⟩)
    (Compose.Growing.mem_honestKept.2 ⟨x, n, s, hs0, hbn, hxs, hPn⟩)
    ((Option.some.inj (hpZ.symm.trans hpr)).trans hProot.symm)
  have hσ := keptσ_eq_at hrun hnc hs0 hbn hxs (hrun.time_nonneg k) hbk hxk hPn hZ
  rw [hProot] at hσ
  intro w hw
  rw [← hσ] at hw
  exact hwit w hw

/-- **The relay of `K` at a receipt.** A receipt of a forwarding envelope that its signer released
while honest at its stamp `t` puts the forwarded block in the recipient's `K` by the end of the
receipt's event, at the recipient's cut at the latest: the result is read at the end of the
event's cuts `cutMap (i + 1)`, through which the recipient, honest at the delivery, is read on its
prefix. No premise reads the recipient's `Σ.F`. The signer may be compromised before the delivery.
The envelope's witness wrappers supply the recipient's gate (`released_forward_witnesses_carried`).
-/
theorem received_forward_kept_end_of_released_at (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn))
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hro : receipt = o) (hx : rho.key x ∉ rho.faultyAt t)
    (hrel : rho.releases (rho.key x) o t)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B)) :
    (∀ k < cutMap S rho hn (i + 1), (simTraceAt S rho hn).time k ≤ u) ∧
      rho.ownKey v ∈ honestKeysAt S rho u ∧ 0 ≤ u ∧ t ≤ u ∧
      ∃ e ≤ cutMap S rho hn (i + 1),
        B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) e).fg.keptSet := by
  have hc : Model.Obj.Contains receipt o := hro ▸ .refl _
  obtain ⟨j₀, hs₀, ho₀⟩ := hrel
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hi : i < rho.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hvu : v ∉ rho.faultyAt u := hv.honest_only _ (List.mem_of_getElem? he)
  obtain ⟨hu0, huh⟩ := hv.in_horizon _ (List.mem_of_getElem? he)
  have hkx : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply _
  have hstamp : ∀ {j s}, rho.SendsAt (rho.key x) j s → o ∈ rho.releasesAt j → t = s :=
    fun hsj hoj => released_forward_stamp S rho hn hv hsj hoj (by rw [hkx]; exact hd)
  -- The stamp is no later than the receipt: otherwise the signer is honest at the receipt.
  have htu : t ≤ u := by
    by_contra hlt
    have hxu : rho.key x ∉ rho.faultyAt u :=
      fun h => hx (rho.faultyAt_mono (le_of_lt (lt_of_not_ge hlt)) h)
    have hsign : rho.signerOf o = some (rho.key x) := by
      change o.signer?.map rho.key = some (rho.key x)
      rw [witnessedDecodeForward_signer hd]
      rfl
    obtain ⟨j, s, hj, hs, ho⟩ := hv.unforgeable i v receipt u he o hc (rho.key x) hsign hxu
    exact hlt (hstamp hs ho ▸ sendsAt_time_le S rho hv hs (Or.inr ⟨receipt, he⟩) hj.le)
  -- The receiver is read on its prefix through the receipt.
  have hyu : rho.ownKey v ∈ honestKeysAt S rho u := honest_ownKey_at S rho hvu huh
  have hbe : ∀ k < cutMap S rho hn (i + 1), (simTraceAt S rho hn).time k ≤ u := by
    have h := cutMap_time_le S rho hn hv (i := i + 1) (by omega)
    have hct : rho.cutTime (i + 1) = u := by simp [Model.Run.cutTime, he, Model.Event.time]
    exact fun k hk => hct ▸ h k hk
  refine ⟨hbe, hyu, hu0, htu, ?_⟩
  -- Split the delivery at the received envelope.
  have hseq := simTraceAt_deliver S rho hn hv he
  set σ := stateAt S rho hn v i
  let io : VoteAuth (S.params (Model.pubOf E) hn).n S.vote := rho.voteIO v
  have hparts : delivered io (Model.digests rho.hash receipt) σ receipt =
      [] ++ (visit io (Model.digests rho.hash receipt) σ o).1 ++ [] := by
    subst hro
    simpa only [List.nil_append, List.append_nil] using
      (delivered_eq io (Model.digests rho.hash receipt) σ receipt)
  rw [hparts, List.append_assoc] at hseq
  obtain ⟨r, _, htail⟩ := deliverSeq_append_split _ _ hseq
  obtain ⟨e, hsub, hpost⟩ := deliverSeq_append_split _ _ htail
  have hej := (deliverSeq_cover hpost).1
  have hd' := (witnessedDecodeForward_receipt_iff S rho hn hc).mpr hd
  have hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash receipt) q =
        some (x, tq, pq, C) →
      ∃ k, (simTraceAt S rho hn).KeptAt x k C ∧
        x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k) ∧
        ∀ pr, C.parent = some pr →
          ∀ w ∈ witnessRoots (S.params (Model.pubOf E) hn)
              (((simTraceAt S rho hn).state x (k + 1)).fg.keptσ pr) C,
            ∃ qw ∈ q.carried, ∃ tw pw W,
              witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash receipt)
              qw =
                some (x, tw, pw, W) ∧ W.root = w ∧ tw ≤ tq := by
    intro q tq pq C hq hdec
    have hdec' := (witnessedDecodeForward_receipt_iff S rho hn (hc.trans hq)).mp hdec
    obtain ⟨k, _, ha, hk, htq⟩ := released_forward_source_kept_at S rho hn hv hs₀ ho₀ hx hq hdec'
    have hxk : x ∈ honestKeysAt S rho ((simTraceAt S rho hn).time k) := by
      rw [mem_honestKeysAt_iff, hk]
      exact fun h => hx (rho.faultyAt_mono ((min_le_left _ _).trans htq) h)
    refine ⟨k, ha, hxk, fun pr hpr w hw => ?_⟩
    obtain ⟨qw, hqw, tw, pw, W, hdw, hW, htw⟩ :=
      released_forward_witnesses_carried S rho hn hv hnc hs₀ ho₀ hx hq hdec' ha hxk pr hpr w hw
    have hcw : Model.Obj.Contains receipt qw :=
      hc.trans (hq.trans (Model.Obj.Contains.step hqw (.refl _)))
    refine ⟨qw, hqw, tw, pw, W, ?_, hW, htw⟩
    rw [witnessedDecodeForward_receipt_iff S rho hn hcw,
      ← witnessedDecodeForward_receipt_iff S rho hn (Model.Obj.Contains.step hqw (.refl _))]
    exact hdw
  exact ⟨e, hej, forward_receipt_kept_at hrun hnc hu0 hbe hyu B o σ t p r e hd' hsub hej htu
    hsource⟩

/-- A cut before the end of a delivery event is at a time no later than the delivery. -/
private theorem time_le_of_lt_cutMap (hv : rho.ExecutionValid) {i k : Nat} {v : V}
    {receipt : Wire (Fintype.card V) S.vote} {u : Time}
    (he : rho.events[i]? = some (.deliver v receipt u)) (hk : k < cutMap S rho hn (i + 1)) :
    (simTraceAt S rho hn).time k ≤ u := by
  have h := cutMap_time_le S rho hn hv (i := i + 1)
    (by have := (List.getElem?_eq_some_iff.mp he).1; omega)
  have hct : rho.cutTime (i + 1) = u := by simp [Model.Run.cutTime, he, Model.Event.time]
  exact hct ▸ h k hk

/-- **Admission to `K` of a received forwarding chain.** A receipt before a strict deadline, of a
forwarding envelope that its signer released while honest at its stamp `t`, gives the recipient's
admission of the forwarded block to its `K` before that deadline, at a cut of the receipt's event
or earlier. No premise reads the recipient's `Σ.F`. The signer may be compromised before the
delivery. -/
theorem received_forward_kept_before_of_released_at (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn))
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {u t deadline : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u))
    (hro : receipt = o) (hx : rho.key x ∉ rho.faultyAt t)
    (hrel : rho.releases (rho.key x) o t)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hu : u < deadline) :
    ∃ k < cutMap S rho hn (i + 1), (simTraceAt S rho hn).KeptAt (rho.ownKey v) k B ∧
      (simTraceAt S rho hn).time k ≤ u ∧ (simTraceAt S rho hn).time k < deadline := by
  obtain ⟨hbe, hyu, hu0, -, e, hej, hB⟩ :=
    received_forward_kept_end_of_released_at S rho hn hv hnc he hro hx hrel hd
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hg : B ≠ (S.params (Model.pubOf E) hn).toParams.genesisBlock
      (goldilocksNode (S.params (Model.pubOf E) hn)).genesisPayload := fun hgen =>
    (decodeBlock_wire (witnessedDecodeForward_child hd).1).2.1 (hgen ▸ rfl)
  obtain ⟨k, hk, ha⟩ := keptAt_of_mem_kept hrun hu0 (fun k hk => hbe k (by omega)) hyu hB hg
  have htime := time_le_of_lt_cutMap S rho hn hv he (hk.trans_le hej)
  exact ⟨k, hk.trans_le hej, ha, htime, htime.trans_lt hu⟩

/-- A receipt before a strict deadline, of a forwarding envelope that its signer released while
honest at its stamp `t`, gives an acceptance before that deadline when the recipient's finalized
tip at a later reading cut is below the forwarded block. The signer may be compromised before the
delivery. This is the relay of `K` (`received_forward_kept_end_of_released_at`) above the
recipient's finalized block (`tree_of_kept_below_F`). -/
theorem received_forward_accepted_before_of_released_at (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn))
    {i j : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote}
    {x : Fin (Fintype.card V)} {u t deadline : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (Model.pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u)) {t₀ : Time}
    (hj₀ : ∀ k < j, (simTraceAt S rho hn).time k ≤ t₀) (hy : v ∉ rho.faultyAt t₀)
    (hro : receipt = o) (hx : rho.key x ∉ rho.faultyAt t)
    (hrel : rho.releases (rho.key x) o t)
    (hd : witnessedDecodeForward (S.params (Model.pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (hij : cutMap S rho hn (i + 1) ≤ j)
    (hFB : Anc ((simTraceAt S rho hn).HonestBlocksAt (honestKeysAt S rho))
      ((simTraceAt S rho hn).state (rho.ownKey v) j).fg.F B)
    (hu : u < deadline) :
    ∃ k < cutMap S rho hn (i + 1), (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B ∧
      (simTraceAt S rho hn).time k ≤ u ∧ (simTraceAt S rho hn).time k < deadline := by
  obtain ⟨hbe, hyu, hu0, -, e, hej, hB⟩ :=
    received_forward_kept_end_of_released_at S rho hn hv hnc he hro hx hrel hd
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  -- The receiver is read on its prefix through the later of `t₀` and the receipt.
  set D := max t₀ u
  have hD : 0 ≤ D := hu0.trans (le_max_right _ _)
  have hyD : rho.ownKey v ∈ honestKeysAt S rho D := by
    rcases le_total t₀ u with h | h
    · rwa [show D = u from max_eq_right h]
    · rw [show D = t₀ from max_eq_left h, mem_honestKeysAt_iff]
      simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using
        fun hf => hy (rho.faultyAt_mono (min_le_left _ _) hf)
  have hbj : ∀ k < j, (simTraceAt S rho hn).time k ≤ D :=
    fun k hk => (hj₀ k hk).trans (le_max_left _ _)
  have hheld := tree_of_kept_below_F hrun hnc hD hbj hyD (hej.trans hij) hB hFB
  have hbe' : ∀ k < e, (simTraceAt S rho hn).time k ≤ D := fun k hk => hbj k (by omega)
  rw [← Trace.upTo_state _ _ hbe'] at hheld
  obtain ⟨k, hk, ha⟩ : ∃ k < e, (simTraceAt S rho hn).AcceptAt (rho.ownKey v) k B := by
    rcases Compose.tree_cases (hrun.upTo hD).toLocalRun hyD hheld with hgen | ⟨k, hk, ha⟩
    · have hp := (decodeBlock_wire (witnessedDecodeForward_child hd).1).2.1
      exact False.elim (hp (hgen ▸ rfl))
    · exact ⟨k, hk, ((RunTrace.upTo_acceptAt _).mp ha).2⟩
  have htime := time_le_of_lt_cutMap S rho hn hv he (hk.trans_le hej)
  exact ⟨k, hk.trans_le hej, ha, htime, htime.trans_lt hu⟩

end Consensus.Goldilocks.Simulation

end
