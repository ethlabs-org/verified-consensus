module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The armed node at an actual AC call of the outage

At each logged AC call of an event that holds the retargeted seed lock at `x` with `a ⪯ x`, either
the call frame's finalized root covers `a`, or `a` is above the call frame's finalized root, in that
frame, in the call's AC domain, and the lock target `x` is rooted in the frame
(`outage_armed_call_replay`).

The finalized root of the call frame is comparable with `a` (a narrow input). When it is above
`a`, it is below the post-event finalized root (`fgBeforeCall_F_anc`). Otherwise the lock
target's block is held by the replayed store (`entry_lock_held`) and above its root, so `a`'s
block lies between them. Viability on that line comes from the honest FG rows being comparable
with `a` (`outage_fg_viable_at_call`, from `FaultyShort`). Two inputs of the domain stay
named premises: the payload readiness of a FULL `a` that is itself the lock target (the FULL
nodes strictly below the target leave by FULL edges of the replayed store, ready in the call's
pre-state, `precall_full_ready`), and, for a non-PENDING `a`, its stopping witness (a viable head,
or a viable child binding `a`'s status). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The armed node at a logged AC call of the outage.** For a logged AC call of `y` at event
`j` holding the retargeted seed lock at `x`, with `a ⪯ x`: the call's finalized root covers
`a`, or `a` is above the call frame's finalized root (in the run and in the frame), in the
call's AC domain, and `x` is rooted in the frame. Inputs beyond the run: the FG rows signed
before the event while their signers were honest are comparable with `a` (`hrows`, supplied by the
outer lock induction), the call frame's finalized root is comparable with `a` (`hF`), the readiness
of a FULL `a` that is itself the lock target (`hReady`; below a strictly higher target the replayed
store supplies it, `armed_call_ready_below`), and the stopping witness of a non-PENDING `a`
(`hTop`). -/
theorem outage_armed_call_replay (clean : CleanRun r) (hfail : FaultyShort r)
    {y : V} {j : Nat} (hj : HonestCut r y (j + 1))
    {a : Node} {seed : Lock} (p : Nat) (e : LogEntry (params (Reads.atCut r y j)))
    (he : (eventLog r y j)[p]? = some e)
    (ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))) (hc : e.cut = .ac ℓ)
    (x : Node) (hax : RunExtends r a x) (hx : { seed with target := x } ∈ e.acPre.locks)
    (hrows : ∀ row, HonestRow r j row → CompatibleNodes r a ⟨row.T, .pending⟩)
    (hF : CompatibleNodes r a ⟨ℓ.frame.F.root, .pending⟩)
    (hReady : let Φ := eraseFrame ℓ.frame
      a = x → a.status = .full → ∀ B ∈ Φ.tree, B.root = a.root →
        ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id)
    (hTop : let Φ := eraseFrame ℓ.frame
      a.status ≠ .pending → ∀ B ∈ Φ.tree, B.root = a.root →
        B ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds B C a.status) :
    let sp := params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨ℓ.frame.F.root, .pending⟩ ∨
      (RunExtends r ⟨ℓ.frame.F.root, .pending⟩ a ∧
        Extends Φ ⟨Φ.F.root, .pending⟩ a ∧ AC.domain sp (eraseState e.acPre) Φ Φ.tree a ∧
        ∃ B ∈ Φ.tree, B.root = x.root) := by
  intro sp Φ
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hc
  have hΦ : Φ = eraseFrame st.toFrame := congrArg eraseFrame hf
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
    store_subset_honestBlocks clean.1 hj.1 hj.2 ((fgBeforeCall_tree_bounds y j p).2 h)
  have hcoh := honestBlocks_coherent clean
  rcases hF with haF | hFa
  · exact Or.inl haF
  -- `a`'s block lies between the root and the lock target's block, held by the store
  obtain ⟨X, hX, hXr⟩ := entry_lock_held clean.1 y j p e he _ hx
  obtain ⟨T, hT, hTr, hFT⟩ := anc_of_runExtends clean.1 clean.2
    (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) (by rw [hf]; rfl) hFa
  have hTX := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub
    (honest_anc_of_runExtends clean.1 clean.2 hax hT hTr (hsub hX) hXr) hX
  have hTst : T ∈ st.tree := anc_mem_left hTX hX
  have hFT' := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hFT hTst
  have haΦ : ∃ B ∈ Φ.tree, B.root = a.root :=
    hΦ ▸ ⟨eraseBlock T, ⟨T, ⟨hTst, hFT'⟩, rfl⟩, hTr⟩
  have hxΦ : ∃ B ∈ Φ.tree, B.root = x.root :=
    hΦ ▸ ⟨eraseBlock X, ⟨X, ⟨hX, hFT'.trans hTX⟩, rfl⟩, hXr⟩
  have path {b c : Node} (hb : ∃ B ∈ Φ.tree, B.root = b.root) (hc : ∃ B ∈ Φ.tree, B.root = c.root)
      (h : RunExtends r b c) : Extends Φ b c := by
    rw [hΦ] at hb hc ⊢
    exact frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hb hc h
  -- the domain: viability on the line from the root to `a`'s block
  have hRooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B := by
    rw [hΦ]
    rintro _ ⟨B, hB, rfl⟩
    exact anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict .refl hB.2)
  have hT' : eraseBlock T ∈ Φ.viableTree Φ.tree :=
    outage_fg_viable_at_call clean hfail he hc hj hTst hTr hTst hFT' .refl hrows
  have hReady' : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B (eraseState e.acPre).holds (eraseState e.acPre).sampled id := by
    by_cases hxa : a = x
    · exact armed_call_ready clean.1 he hc (hReady hxa)
    · exact armed_call_ready_below clean.1 he hc (path haΦ hxΦ hax) hxa
  exact Or.inr ⟨hFa, path ⟨Φ.F, hΦ ▸ AC.erase_F_mem hr, rfl⟩ haΦ hFa,
    AC.domain_on_line_tree (hΦ ▸ AC.erase_injOn hr) hRooted hT' hTr.symm hReady'
      (fun hs => hTop hs _ hT'.1 hTr) a .refl, hxΦ⟩

/-! ### A retargeted lock keeps a FULL target's payload ready

An AC step moves an existing lock only to a live target (in the call's domain, whose FULL
clause is payload readiness) or to an unlock destination (a live target, or strictly below one
and so leaving by a FULL edge of the frame). Only a fresh write, of the current or the previous
slot, can name an unready FULL confirmation. -/

section ReadyTarget

variable {sp : Goldilocks.AC.ACParams}

/-- A FULL node's beacons in the frame have their payload ready in the state. -/
def FullReadyIn (Φ : Frame sp.n) (A : State sp.n) (x : Node) : Prop :=
  x.status = .full → ∀ B ∈ Φ.tree, B.root = x.root → ReadyPayload B A.holds A.sampled id

theorem fullReadyIn_iff {Φ : Frame sp.n} {A : State sp.n} {x : Node} :
    FullReadyIn Φ A x ↔
      (x.status = .full → ∀ B ∈ Φ.tree, B.root = x.root →
        ReadyPayload B A.holds A.sampled id) := Iff.rfl

theorem FullReadyIn.mono {Φ : Frame sp.n} {A A' : State sp.n} {x : Node}
    (h : FullReadyIn Φ A x) (he : ∀ y ∈ A.envelopes, y ∈ A'.envelopes)
    (ho : ∀ y ∈ A.observations, y ∈ A'.observations) : FullReadyIn Φ A' x :=
  fun hs C hC hr => readyPayload_mono (h hs C hC hr) he ho

private theorem FullReadyIn.of_pools {Φ : Frame sp.n} {A A' : State sp.n} {x : Node}
    (h : FullReadyIn Φ A x) (he : A'.envelopes = A.envelopes)
    (ho : A'.observations = A.observations) : FullReadyIn Φ A' x :=
  h.mono (fun _ hy => he ▸ hy) (fun _ hy => ho ▸ hy)

private theorem fullReady_of_domain {Φ : Frame sp.n} {A : State sp.n}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {x : Node}
    (h : AC.domain sp A Φ Φ.tree x) : FullReadyIn Φ A x := by
  intro hs C hC hr
  obtain ⟨B, hB, hBr, hp | ⟨hf, -⟩⟩ := h
  · rw [hs] at hp; cases hp
  · obtain rfl : B = C := hR hB.1 hC (hBr.trans hr.symm)
    exact hf hs

/-- Below a node with a ready payload every node has one: a strict FULL ancestor leaves by a
FULL edge of the frame. -/
private theorem fullReady_of_below {Φ : Frame sp.n} {A : State sp.n}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hFP : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full →
      ReadyPayload B A.holds A.sampled id)
    {x y : Node} (hy : FullReadyIn Φ A y) (h : Extends Φ x y) : FullReadyIn Φ A x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, ⟨B, hB, hBr, he⟩, -⟩
  · exact hy
  intro hs C hC hr
  obtain rfl := hR hB hC (hBr.trans hr.symm)
  rcases he with he | ⟨-, D, hD, -, hbind⟩
  · exact absurd he.1 (by rw [hs]; simp)
  · exact hFP B hB D hD (hs ▸ hbind)

private theorem fullReady_of_unlock {Φ : Frame sp.n} {A : State sp.n} {t : Time}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hFP : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full →
      ReadyPayload B A.holds A.sampled id)
    {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (AC.unlock sp A Φ t V batch).locks) : FullReadyIn Φ A l.target := by
  obtain ⟨l₀, hl₀, -, -, -, hk, hd⟩ := AC.unlock_locks hl
  obtain ⟨-, -, -, -, -, -, -, hdom, -⟩ := AC.mem_live hl₀
  have h0 := fullReady_of_domain hR hdom
  rcases Nat.lt_or_ge l₀.slot batch with hs | hs
  · rcases hd hs with h | ⟨x, hx, -, hxl, -⟩
    · intro hf; rw [h] at hf; cases hf
    · exact fullReady_of_below hR hFP h0 (hx ▸ hxl)
  · rw [hk hs]; exact h0

/-- **A lock after a HEAD attempt, of another slot than the attempt's, is an old lock or has a
FULL target ready in the attempt's input pools.** -/
private theorem tryHead_ready {Φ : Frame sp.n} {A : State sp.n} {t : Time}
    (hR : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hFP : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full →
      ReadyPayload B A.holds A.sampled id)
    (self : Fin sp.n) {l : Lock} (hl : l ∈ (AC.tryHead sp A Φ t self).1.locks)
    (hs : l.slot ≠ sp.slot t) : l ∈ A.locks ∨ FullReadyIn Φ A l.target := by
  rcases AC.tryHead_locks self hl with h | ⟨U, hU, h | h | h⟩
  · exact Or.inl h
  · exact Or.inr (fullReady_of_unlock hR hFP (hU ▸ h))
  · obtain ⟨l₀, h₀, -, -, -, -, -, -, hx⟩ := AC.mem_live h
    exact Or.inr (fullReady_of_below hR hFP (fullReady_of_unlock hR hFP (hU ▸ h₀)) hx)
  · exact absurd h.1 hs

/-- **An AC step keeps a FULL lock target's payload ready** for the locks of a slot `σ` other
than the step's that the step does not write afresh: `σ` is not the step's slot, and when it is
the slot before, the step is not the regular tick at `ts + 2Δ` (`hreg`). If every such lock
before the step has a ready FULL target, so does every such lock after it. The frame's FULL
edges must have ready payloads in the pre-state (`hFP`, as `precall_full_ready` gives at a
logged call). -/
theorem step_keeps_ready_target_of_tick (self : Fin sp.n) (c : (epbsAC sp).Call)
    {pre : State sp.n} {Ψ : Frame sp.n} {t : Time} {σ : Nat} :
    let Φ := eraseFrame Ψ
    let out := (epbsAC sp).step self pre Ψ t c
    Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    (∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full →
      ReadyPayload B pre.holds pre.sampled id) →
    σ ≠ sp.slot t → (σ + 1 = sp.slot t → c = .tick → t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) →
    (∀ l ∈ pre.locks, l.slot = σ → FullReadyIn Φ pre l.target) →
    ∀ l ∈ out.1.locks, l.slot = σ → FullReadyIn Φ out.1 l.target := by
  classical
  intro Φ out hR hFP hσ hreg hpre l hl hls
  have hs : l.slot ≠ sp.slot t := hls ▸ hσ
  by_cases hres : c = .restart
  · subst hres
    exact (hpre l hl hls).of_pools rfl rfl
  have keepE := (AC.envelopes_step pre Ψ t self c hres).1
  have keepO := AC.obs_step pre Ψ t self c hres
  have old (h : l ∈ pre.locks) : FullReadyIn Φ out.1 l.target := (hpre l h hls).mono keepE keepO
  -- a message or block call: an optimistic step and a HEAD attempt on the updated state
  have update (R : State sp.n) (hRl : R.locks = pre.locks)
      (hout : out.1 = (AC.tryHead sp (AC.optimistic sp R Φ t) Φ t self).1) :
      FullReadyIn Φ out.1 l.target := by
    let A' := AC.optimistic sp R Φ t
    have he : out.1.envelopes = A'.envelopes := by rw [hout, tryHead_envelopes]
    have ho : out.1.observations = A'.observations := by rw [hout, tryHead_observations]
    have hFP' : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full →
        ReadyPayload B A'.holds A'.sampled id := fun B hB C hC hb =>
      readyPayload_mono (hFP B hB C hC hb) (fun y hy => he ▸ keepE y hy)
        fun y hy => ho ▸ keepO y hy
    rw [hout] at hl
    rcases tryHead_ready hR hFP' self hl hs with h | h
    · rcases AC.optimistic_locks h with h | h | h
      · exact old (hRl ▸ h)
      · obtain ⟨-, -, -, -, -, -, -, hdom, -⟩ := AC.mem_live h
        exact (fullReady_of_domain hR hdom).of_pools (he.trans (optimistic_envelopes ..))
          (ho.trans (optimistic_observations ..))
      · exact absurd h.1 hs
    · exact h.of_pools he ho
  cases c with
  | tick =>
    change l ∈ (AC.tick sp (eraseState pre) Φ t self).1.locks at hl
    rcases AC.tick_locks self hl with h | h | ⟨ht, hpos, h⟩
    · exact old h
    · rcases tryHead_ready (A := eraseState pre) hR hFP self h hs with h | h
      · exact old h
      · exact h.mono keepE keepO
    · rcases AC.regular_locks_mem h with h | h | h
      · exact old h
      · obtain ⟨-, -, -, -, -, -, -, hdom, -⟩ := AC.mem_live h
        exact (fullReady_of_domain hR hdom).mono keepE keepO
      · exact absurd ht (hreg (by omega) rfl)
  | proposal =>
    change l ∈ (AC.proposal sp (eraseState pre) Φ t).1.locks at hl
    rw [AC.proposal_locks] at hl
    exact old hl
  | toFG => exact old hl
  | restart => exact absurd rfl hres
  | message m => exact update (AC.receive sp (eraseState pre) t m) (AC.receive_locks m).1 rfl
  | block B => exact update _ (by split <;> rfl) rfl

end ReadyTarget

/-- **A logged AC call keeps a FULL lock target's payload ready** for the locks of a slot `σ`
other than the call's that the call does not write afresh (when `σ` is the slot before, the call
is not the regular tick at `ts + 2Δ`): `step_keeps_ready_target_of_tick` at the call, with the
replayed store's FULL edges ready in the call's pre-state (`precall_full_ready`). -/
theorem entry_keeps_ready_target_of_tick (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ) {σ : Nat}
    (hσ : σ ≠ (params (Reads.atCut r y j)).slot (evtTime r j))
    (hreg : σ + 1 = (params (Reads.atCut r y j)).slot (evtTime r j) → ℓ.call = .tick →
      evtTime r j ≠ (params (Reads.atCut r y j)).ts ((params (Reads.atCut r y j)).slot
        (evtTime r j)) + 2 * (params (Reads.atCut r y j)).Δ)
    (hpre : ∀ l ∈ e.acPre.locks, l.slot = σ → FullReadyIn (eraseFrame ℓ.frame) e.acPre l.target) :
    ∀ l ∈ e.acPost.locks, l.slot = σ → FullReadyIn (eraseFrame ℓ.frame) e.acPost l.target := by
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hΦ : eraseFrame ℓ.frame = eraseFrame (fgBeforeCall r y j p).toFrame :=
    congrArg eraseFrame (acCall_frame_eq_replay he hc)
  have hFP : ∀ B ∈ (eraseFrame ℓ.frame).tree, ∀ C ∈ (eraseFrame ℓ.frame).tree,
      ChildBinds B C .full → ReadyPayload B e.acPre.holds e.acPre.sampled id := by
    rw [hΦ]
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hbind
    exact readyPayload_erase (precall_full_ready hv he hB.1 hC.1 hbind.1 hbind.2.2)
  have h := step_keeps_ready_target_of_tick (pre := e.acPre) (Ψ := ℓ.frame) (t := evtTime r j)
    self ℓ.call (hΦ ▸ AC.erase_injOn hr) hFP hσ hreg hpre
  rw [hstep] at h
  exact h

end Consensus.EpbsGoldilocks

end
