module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Interface
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Simulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ForwardingChain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Forward.Kept
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Witness wrappers of a released forwarding envelope

A node queues a forwarding wrapper at a block call that newly admits the block to `K`, from the
pre-call state: the parent's wrapper and the stored wrappers of the block's witness roots, read
against the kept parent's state. At such a call every witness root is kept (the gate) and has a
stored wrapper (`WrappersCover`) that decodes with the node's origin to a block of that root
(`WrappersDecoded`): `admission_witnesses_decoded`.

`delivery_released_forward_witnessed` and `tick_released_forward_witnessed` follow a decoded
envelope released at an engine event back to that call, and read the kept parent's state at a
state of the canonical trace: the event's last cut for a delivery (the pre-call state's `K` is
contained in it, `keptσ_eq_of_kept_le`), the event's first cut for a proposal (the proposal step
leaves the FG store unchanged).

`scheduled_proposal_child_decodes_at` supplies own-proposal wire validity to the engine-state
decoder invariant (`stateAt_decoded_kept_of_own`). -/

namespace Consensus.Goldilocks.Obligations.Growing
open AsChainShape Simulation Obligations

open Shape Blocks
open Consensus.Model

/-- The engine cut before an event is at a time no later than the event. -/
theorem cutTime_le_of_event {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
    (rho : Model.Run (compiled (goldilocks S)) E) (hv : rho.ExecutionValid) {i : Nat}
    {e : Model.Event V (protoOf (compiled (goldilocks S)) E).Object}
    (he : rho.events[i]? = some e) : rho.cutTime i ≤ e.time := by
  cases i with
  | zero => exact (hv.in_horizon _ (List.mem_of_getElem? he)).1
  | succ k =>
    have hk : k < rho.events.length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp he).1
    have hf : rho.events[k]? = some rho.events[k] := List.getElem?_eq_getElem hk
    simp only [Model.Run.cutTime, hf]
    rcases keyLe_of_lt S rho hv hf he (Nat.lt_succ_self k) with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

/-- A scheduled honest proposal's actual pre-record state supplies canonical child validity. -/
theorem scheduled_proposal_child_decodes_at {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V}
    (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (t : Time)
    (he : rho.events[i]? = some (.tick v t))
    (hp : Node.Proposes (P := (S.params (pubOf E) hn).toParams)
      (runProposer S rho hn) (rho.ownKey v) t) :
    let nd := atProposal S rho v (rho.stateBefore i v) t
    let r := Node.acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now
    ∀ d p, r.2.2 = some (d, p) →
      let B := Node.witnessedMkBlock (digestOf S rho) (rho.ownKey v) r.1.fg
        (shapeOf S hn nd).now (encodeTxs nd.st.2) d.head p
      decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash (blockObj _ B))
        (blockObj _ B) = some B := by
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  have hsim := simTraceAt_simulates S rho hn hv
  have ht0 : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hth : t ≤ rho.horizon := (hv.in_horizon _ (List.mem_of_getElem? he)).2
  have hvt : v ∉ rho.faultyAt t := hv.honest_only _ (List.mem_of_getElem? he)
  have run := hrun.upTo ht0
  have hhon : rho.ownKey v ∈ honestKeysAt S rho t := honest_ownKey_at S rho hvt hth
  have hpub := (S.params (pubOf E) hn).toParams.slotTime_public
    ((S.params (pubOf E) hn).toParams.slotOf t)
  rw [← hp.2.1] at hpub
  have hg₀ := (hsim.tick_public v i t he hpub).1
  have hcn : (simTraceAt S rho hn).time (cutMap S rho hn i) = t :=
    (hg₀.2.1 0 (List.length_pos_of_ne_nil hg₀.1)).2.1
  have hg := (RunTrace.upTo_groupAt hrun.time_mono (d := t)).mpr ⟨le_rfl, hg₀⟩
  obtain ⟨cfg, hr, hst, hs⟩ := Compose.group_step run.toLocalRun hhon hg
  rw [RunTrace.upTo_state_of_le hrun.time_mono hcn.le] at hst
  have hstate := hsim.state v i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1)
    (fun h => hvt (rho.faultyAt_mono (cutTime_le_of_event rho hv he) h))
  exact scheduled_proposal_child_decodes_of_step S rho hn hv v i t hp hr
    (simIni_voteStart S rho hn _) (hst.trans hstate.symm) hs run.genesis_root_ok

end Consensus.Goldilocks.Obligations.Growing

namespace Consensus.Goldilocks.Simulation
open AsChainShape Shape Blocks
open Consensus.Model Obligations

variable {binding : VoteBinding}

/-- **The witness wrappers of an admission decode.** At a block call that newly admits its block
to `K`, each witness root of the block (against the kept parent's state) has a wrapper among those
`witnessedQueueAccepted` collects, which decodes, with the same origin, to a block of that root,
stamped no
later than the clock. -/
theorem admission_witnesses_decoded {sp : AC.ACParams}
    {tables : Wire sp.n binding → List (Header Info × Nat)}
    (st : State sp binding) (B : Blk sp) (hd : WitnessedWrappersDecoded tables st)
    (hcover : WrappersCover st)
    (hr : st.node.fg.Reachable (goldilocksNode sp).genesisPayload)
    (hf : (st.node.fg.kept B.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome)
    {root : Nat} (hp : B.parent = some root) :
    ∀ w ∈ witnessRoots sp (st.node.fg.keptσ root) B,
      ∃ ow ∈ (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers,
        ∃ tw pw W, witnessedDecodeForward sp (tables ow) ow = some (st.self, tw, pw, W) ∧
          W.root = w ∧ tw ≤ st.now := by
  intro w hw
  have hw' := hw
  simp only [witnessRoots, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq] at hw'
  obtain ⟨ow, how⟩ := Option.isSome_iff_exists.mp
    ((wrappersCover_iff st).mp hcover w hw'.2
      (node_onBlock_fresh_gate st.self st.node st.now B hr hf hp w hw'.1))
  obtain ⟨tw, pw, W, hdec, hroot, htw⟩ := hd.stored w ow how
  exact ⟨ow, List.mem_filterMap.mpr ⟨w, hw, how⟩, tw, pw, W, hdec, hroot, htw⟩

/-- The forwarding queue after processing one object: the old queue, plus, when the object is
the canonical object of a block that its call newly admits to `K`, the entry
`witnessedQueueAccepted`
builds from the pre-call state. -/
theorem processOne_forward_entry {sp : AC.ACParams} (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) (st : State sp binding) (o : Wire sp.n binding)
    (q : Time × List (Wire sp.n binding)) (hq : q ∈ (processOne io hs st o).forwards) :
    q ∈ st.forwards ∨ ∃ B, canonEvent sp io hs o = some (.block B) ∧
      ((st.node.fg.kept B.root).isNone ∧
        ((Node.onBlock st.self st.node st.now B).1.fg.kept B.root).isSome) ∧
      ∃ root, ∃ p : Option (Wire sp.n binding), B.parent = some root ∧
        q = (st.now, p.toList ++
          (witnessRoots sp (st.node.fg.keptσ root) B).filterMap st.wrappers ++
            [blockObj sp B]) := by
  have hrelay : ∀ (s : State sp binding) (c : Prop) [Decidable c],
      (relayIf s c o).forwards = s.forwards := by
    intro s c _
    unfold relayIf
    split <;> rfl
  rcases canonEvent_cases io hs o with he | ⟨B, he⟩ | ⟨m, he⟩ | ⟨a, he⟩
  · exact Or.inl (by simpa only [AsChainShape.processOne_eq, he] using hq)
  · simp only [AsChainShape.processOne_eq, he, hrelay] at hq
    rcases witnessedApply_onBlock_forward_entry st B q hq with h | ⟨hf, root, p, hr, -, hq⟩
    · exact Or.inl h
    · exact Or.inr ⟨B, he, hf, root, p, hr, hq⟩
  · simp only [AsChainShape.processOne_eq, he] at hq
    rcases witnessedApply_forward_origin _ _ _ q hq with h | ⟨C, acc, p, ws, hm, -, -, -⟩
    · exact Or.inl h
    · have hx := Compose.event_of_mem_exec (A := goldilocksNode sp) (fun _ => st.self)
        (fun _ _ _ _ _ => 0) st.self st.node st.now (.message m) hm
      rcases hx with hx | ⟨_, _, hx⟩ <;> cases hx
  · simp only [AsChainShape.processOne_eq, he, hrelay] at hq
    rcases witnessedApply_forward_origin _ _ _ q hq with h | ⟨C, acc, p, ws, hm, -, -, -⟩
    · exact Or.inl h
    · simp [Node.onAttestation] at hm

/-- Processing a list of objects only grows the node's `K`. -/
private theorem foldl_processOne_keptSet {sp : AC.ACParams} (io : VoteAuth sp.n binding)
    (hs : List (Header Info × Nat)) :
    ∀ (os : List (Wire sp.n binding)) (st : State sp binding) {X : Blk sp},
      X ∈ st.node.fg.keptSet → X ∈ (os.foldl (processOne io hs) st).node.fg.keptSet
  | [], _, _, h => h
  | o :: os, st, _, h =>
    foldl_processOne_keptSet io hs os _ (processOne_kept_mono io hs st o h)

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- **A delivery's forwarding entries carry their witness wrappers.** Processing objects carried
by a receipt from a state with the decoder, kept-correspondence and covering invariants, every new
queue entry was built at a reachable intermediate state `s` whose `K` the end state contains, for
a block decoded in the receipt, with its parent kept in `s`: it carries, for every witness root of
the block against `s`'s kept parent state, a wrapper with the node's origin decoding to a block of
that root, stamped no later than the entry. -/
theorem foldl_processOne_forward_witnessed (io : VoteAuth (S.params (pubOf E) hn).n S.vote)
    (receipt : Wire (Fintype.card V) S.vote) (q : Time × List (Wire (Fintype.card V) S.vote)) :
    ∀ (os : List (Wire (Fintype.card V) S.vote)) (st : State (S.params (pubOf E) hn) S.vote),
      (∀ o ∈ os, Obj.Contains receipt o) →
      WitnessedWrappersDecoded (digests (P := Model.protoOf (compiled (goldilocks S)) E) rho.hash)
      st →
      Obligations.WrappersKept
        (digests (P := Model.protoOf (compiled (goldilocks S)) E) rho.hash) st →
      WrappersCover st →
      st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload →
      0 ≤ st.now →
      q ∈ (os.foldl (processOne io (digests rho.hash receipt)) st).forwards →
      q ∈ st.forwards ∨ ∃ (s : State (S.params (pubOf E) hn) S.vote)
        (B : Blk (S.params (pubOf E) hn)) (root : Nat) (p : Option (Wire (Fintype.card V) S.vote)),
        s.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload ∧
        (∀ X ∈ s.node.fg.keptSet,
          X ∈ (os.foldl (processOne io (digests rho.hash receipt)) st).node.fg.keptSet) ∧
        blockObj _ B ∈ os ∧
        decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash receipt)
          (blockObj _ B) = some B ∧
        B.parent = some root ∧ (s.node.fg.kept root).isSome ∧
        q = (st.now, p.toList ++ (witnessRoots (S.params (pubOf E) hn)
          (s.node.fg.keptσ root) B).filterMap s.wrappers ++ [blockObj _ B]) ∧
        ∀ w ∈ witnessRoots (S.params (pubOf E) hn) (s.node.fg.keptσ root) B,
          ∃ ow ∈ (witnessRoots (S.params (pubOf E) hn) (s.node.fg.keptσ root) B).filterMap
              s.wrappers, ∃ tw pw W,
            witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash ow) ow =
              some (st.self, tw, pw, W) ∧ W.root = w ∧ tw ≤ st.now := by
  intro os
  induction os with
  | nil => exact fun _ _ _ _ _ _ _ h => Or.inl h
  | cons o os ih =>
    intro st ho hd hh hc hr ht hq
    have hmem : Obj.Contains receipt o := ho o List.mem_cons_self
    have h1 := decoded_kept_processOne S rho hn io st hd hh hc hr receipt o hmem ht
    have hc1 := wrappersCover_processOne io st o (digests rho.hash receipt) hc
    have hr1 := processOne_reachable io (digests rho.hash receipt) st o hr
    have hs1 := processOne_self io (digests rho.hash receipt) st o
    have hn1 := processOne_now io (digests rho.hash receipt) st o
    simp only [List.foldl_cons] at hq ⊢
    rcases ih _ (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) h1.1 h1.2 hc1 hr1
        (hn1 ▸ ht) hq with h | ⟨s, B, root, p, hsr, hsub, hmB, hdB, hpar, hkr, hqe, hwit⟩
    · rcases processOne_forward_entry io _ st o q h with h | ⟨B, he, hf, root, p, hpar, hqe⟩
      · exact Or.inl h
      · have hdec := decodeBlock_of_canonEvent he
        have hoB := eq_blockObj_of_decodeBlock hdec
        obtain ⟨-, pr, σ', hpr, hkp, -⟩ := node_onBlock_fresh_facts st.self st.node st.now B hr hf
        obtain rfl : pr = root := Option.some.inj (hpr.symm.trans hpar)
        refine Or.inr ⟨st, B, pr, p, hr, fun X hX => foldl_processOne_keptSet io _ os _
          (processOne_kept_mono io _ st o hX), ?_, hoB ▸ hdec, hpar, hkp, hqe, ?_⟩
        · rw [← hoB]; exact List.mem_cons_self
        · exact admission_witnesses_decoded st B hd hc hr hf hpar
    · rw [hs1, hn1] at hwit
      rw [hn1] at hqe
      exact Or.inr ⟨s, B, root, p, hsr, hsub, List.mem_cons_of_mem _ hmB, hdB, hpar, hkr, hqe,
        hwit⟩

end Engine

section Released

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- An engine node's own proposals decode (the run laws on the prefix through each proposal). -/
private theorem ownProposalsDecode_of_valid (hv : rho.ExecutionValid) (v : V) :
    OwnProposalsDecode S rho hn v :=
  ⟨Obligations.Growing.scheduled_proposal_child_decodes_at S rho hn hv v⟩

/-- `on_attestation` leaves `K` unchanged. -/
private theorem foldl_onAttestation_kept {sp : AC.ACParams} :
    ∀ (as : List (FG.Att sp.n)) (nd : NodeState (goldilocksNode sp)),
      (as.foldl (fun n a => (Node.onAttestation n a).1) nd).fg.kept = nd.fg.kept
  | [], _ => rfl
  | a :: as, nd => by
    rw [List.foldl_cons, foldl_onAttestation_kept as]
    obtain ⟨atts, he⟩ := Store.onAttestation_eq nd.fg a
    simpa only [Node.onAttestation] using congrArg Store.kept he

omit [DecidableEq V] in
/-- The decoded block carried last by a forwarding object is the block a receipt decodes from the
same canonical object, once the receipt contains it. -/
private theorem forward_child_eq {receipt o : Wire (Fintype.card V) S.vote}
    {B B' : Blk (S.params (pubOf E) hn)} {x : Fin (Fintype.card V)} {t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash o) o = some (x, t, p, B))
    (hlast : blockObj (S.params (pubOf E) hn) (binding := S.vote) B' = blockObj _ B)
    (hc : Obj.Contains receipt (blockObj (S.params (pubOf E) hn) (binding := S.vote) B'))
    (hdB : decodeBlock (S.params (pubOf E) hn) (binding := S.vote) (digests rho.hash receipt)
      (blockObj _ B') = some B') : B' = B := by
  have hco : Obj.Contains o (blockObj (S.params (pubOf E) hn) (binding := S.vote) B') := by
    obtain ⟨ws, hws⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
    rw [hlast, hws]
    exact Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
      (Obj.Contains.refl _)
  have hroot (r : Wire (Fintype.card V) S.vote)
      (h : Obj.Contains r (blockObj (S.params (pubOf E) hn) (binding := S.vote) B')) :
      rootOf (digests rho.hash r) (headerOf (S.params (pubOf E) hn) B') =
        some (rho.hash (headerOf (S.params (pubOf E) hn) B')) :=
    rootOf_digests_of_mem S rho r _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  have h' := decodeBlock_transport hdB ((hroot o hco).trans (hroot receipt hc).symm)
  rw [hlast, (witnessedDecodeForward_child hd).1] at h'
  exact (Option.some.inj h').symm

/-- **The witness wrappers of a forwarding object released by a delivery.** A decoded forwarding
object that a delivery releases carries, for every witness root of its block against the kept
parent's state at the delivery's last cut, a wrapper with the node's origin decoding to a block of
that root, stamped no later than the object; the node keeps the parent there. -/
theorem delivery_released_forward_witnessed (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {receipt o : Wire (Fintype.card V) S.vote} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (he : rho.events[i]? = some (.deliver v receipt u)) (ho : o ∈ rho.releasesAt i)
    (hd : witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    {pr : Nat} (hpr : B.parent = some pr) :
    (∃ P : Blk (S.params (pubOf E) hn), P.root = pr ∧
      P ∈ ((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn (i + 1))).fg.keptSet) ∧
    ∀ w ∈ witnessRoots (S.params (pubOf E) hn)
        (((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn (i + 1))).fg.keptσ pr) B,
      ∃ qw ∈ o.carried, ∃ tw pw W,
        witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash o) qw =
          some (rho.ownKey v, tw, pw, W) ∧ W.root = w ∧ tw ≤ t := by
  have hq := delivery_released_forward_entry S rho hn hv he ho hd
  erw [AsChainShape.process_eq] at hq
  obtain ⟨hdec0, hkept0⟩ :=
    stateAt_decoded_kept_of_own S rho hn hv v (ownProposalsDecode_of_valid S rho hn hv v) i
  rcases foldl_processOne_forward_witnessed S rho hn _ receipt _ _ (stateAt S rho hn v i)
      (fun _ h => mem_delivered _ _ h) hdec0 hkept0 (stateAt_wrappersCover S rho hn v i)
      (stateAt_fg_reachable S rho hn v i) (stateAt_clock_bounds S rho hn hv v i).1 hq with
    h | ⟨s, B', root, p', hsr, hsub, hmB, hdB, hpar', hkr, hqe, hwit⟩
  · rw [forwards_empty S rho hn hv v i] at h
    exact absurd h List.not_mem_nil
  -- The entry's block is the object's block.
  obtain ⟨ws, hws⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
  have hcar : o.carried = p.toList ++ ws ++ [blockObj _ B] := by rw [hws]; rfl
  have hqt : t = (stateAt S rho hn v i).now := congrArg Prod.fst hqe
  have hqc : o.carried = p'.toList ++ (witnessRoots (S.params (pubOf E) hn)
      (s.node.fg.keptσ root) B').filterMap s.wrappers ++ [blockObj _ B'] := congrArg Prod.snd hqe
  have hlast : blockObj (S.params (pubOf E) hn) (binding := S.vote) B' = blockObj _ B := by
    have h := congrArg List.getLast? (hqc.symm.trans hcar)
    simpa using h
  obtain rfl := forward_child_eq S rho hn hd hlast (mem_delivered _ _ hmB) hdB
  obtain rfl : root = pr := Option.some.inj (hpar'.symm.trans hpr)
  -- The delivery's last cut contains the intermediate state's `K`.
  have hi : i + 1 ≤ rho.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hT := simTrace_state_event S rho hn hv v hi
  have hend : ∀ X ∈ s.node.fg.keptSet, X ∈ (stateAt S rho hn v (i + 1)).node.fg.keptSet := by
    rw [stateAt_succ_deliver S rho hn he]
    refine (deliver_pres S rho hn (fun st' => st'.fgDue = false ∧
      ∀ X ∈ s.node.fg.keptSet, X ∈ st'.node.fg.keptSet) ?_ ?_ v _ receipt u ?_).2
    · rintro st' t' ⟨hf, hk⟩
      refine ⟨pollBatch_fgDue st' t', fun X hX => ?_⟩
      rw [pollBatch_node_eq (fun _ => st'.self) (fun _ _ _ _ _ => 0) 0, hf]
      change (List.foldl _ st'.node _).fg.kept X.root = some X
      rw [foldl_onAttestation_kept]
      exact hk X hX
    · intro st' m cs hs' h
      rw [AsChainShape.recordOwn_eq]
      split
      · exact h
      · rename_i k s' header carried heq
        cases heq
      · exact h
    · refine ⟨?_, ?_⟩
      · erw [process_fgDue]
        simpa only [stateAt_eq] using fgDue_eq_false S rho hn v i
      · intro X hX
        have h := hsub X hX
        rw [stateAt_eq] at h
        exact h
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hkr
  have hProot : P.root = root := hsr.kept_root hP
  have hPs : P ∈ s.node.fg.keptSet := by
    change s.node.fg.kept P.root = some P
    rw [hProot]; exact hP
  have hσ := keptσ_eq_of_kept_le hsr (stateAt_fg_reachable S rho hn v (i + 1)) hend hPs
  rw [hProot] at hσ
  rw [hT]
  refine ⟨⟨P, hProot, hend P hPs⟩, fun w hw => ?_⟩
  rw [← hσ] at hw
  obtain ⟨ow, how, tw, pw, W, hdw, hW, htw⟩ := hwit w hw
  have hmo : ow ∈ o.carried := by
    rw [hqc]; exact List.mem_append_left _ (List.mem_append_right _ how)
  refine ⟨ow, hmo, tw, pw, W, ?_, hW, hqt ▸ htw⟩
  rw [witnessedDecodeForward_receipt_iff S rho hn (Obj.Contains.step hmo (.refl _)), ←
    self_eq_ownKey S rho hn v i]
  exact hdw

/-- **The witness wrappers of a forwarding object released by a tick.** A decoded forwarding
object that a tick releases is the wrapper of its own proposal: it carries, for every witness root
of its block against the kept parent's state at the tick's first cut, a wrapper with the node's
origin decoding to a block of that root, stamped no later than the object; the node keeps the
parent there. -/
theorem tick_released_forward_witnessed (hv : rho.ExecutionValid)
    {i : Nat} {v : V} {o : Wire (Fintype.card V) S.vote} {u t : Time}
    {p : Option (Wire (Fintype.card V) S.vote)} {B : Blk (S.params (pubOf E) hn)}
    (he : rho.events[i]? = some (.tick v u)) (ho : o ∈ rho.releasesAt i)
    (hd : witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    {pr : Nat} (hpr : B.parent = some pr) :
    (∃ P : Blk (S.params (pubOf E) hn), P.root = pr ∧
      P ∈ ((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.keptSet) ∧
    ∀ w ∈ witnessRoots (S.params (pubOf E) hn)
        (((simTrace S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.keptσ pr) B,
      ∃ qw ∈ o.carried, ∃ tw pw W,
        witnessedDecodeForward (S.params (pubOf E) hn) (digests rho.hash o) qw =
          some (rho.ownKey v, tw, pw, W) ∧ W.root = w ∧ tw ≤ t := by
  obtain ⟨s, hs, hone, hq⟩ := tick_forward_queue S rho hn hv he ho hd
  have htime : u = (S.params (pubOf E) hn).toParams.slotTime s := by
    rcases Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) u with
      ⟨hno, _⟩ | ⟨s', hs', hyes, ht⟩
    · rw [hno] at hone
      cases hone
    · have hh := List.singleton_inj.mp (hone.symm.trans hyes)
      cases hh
      exact ht.trans (slotTime_eq S hn s).symm
  have hpub : (S.params (pubOf E) hn).toParams.IsPublic u := by
    rw [htime]
    exact (S.params (pubOf E) hn).toParams.slotTime_public s
  have hsel := poll_selected S rho hv v
  set nd := atProposal S rho v (rho.stateBefore i v) u with hnd
  obtain ⟨hself, hnow, hcover⟩ := tick_proposal_state_at S rho hn hv v i u s
  rcases proposal_duty_forward_entry S rho hn v nd s hs
      (by rw [hnow, htime]; exact slotOf_slotTime _ s) _ hq with
    hq | ⟨B', hroot', hpar', h0, h1, root, p', hr, hqe⟩
  · rw [atProposal_forwards_nil S rho hn hv] at hq
    exact absurd hq List.not_mem_nil
  -- The state after `ac_proposal`, from which the entry is built.
  set st := (propose (shapeOf S hn nd) s).1 with hst
  have hstN : st.node = (Node.acProposal (shapeOf S hn nd).node (shapeOf S hn nd).now).1 := by
    rw [hst, propose_eq]; dsimp only; split <;> rfl
  have hsts : st.self = (shapeOf S hn nd).self := by
    rw [hst, propose_eq]; dsimp only; split <;> rfl
  have hstn : st.now = (shapeOf S hn nd).now := by
    rw [hst, propose_eq]; dsimp only; split <;> rfl
  have hstw : st.wrappers = (shapeOf S hn nd).wrappers := by
    rw [hst, propose_eq]; dsimp only; split <;> rfl
  have hnode : (shapeOf S hn nd).node =
      (Node.acCall (rho.ownKey v) (stateAt S rho hn v i).node u .tick).1 := by
    rw [hnd, atProposal_node S rho hn v _ u
      (by simpa only [stateAt_eq] using fgDue_eq_false S rho hn v i) hsel,
      nodeTick_node_public _ hpub, ← stateAt_eq S rho hn v i]
    exact congrArg (fun k => (Node.acCall k _ u .tick).1) (self_eq_ownKey S rho hn v i)
  have hfg : st.node.fg = (stateAt S rho hn v i).node.fg := by
    rw [hstN]
    change (shapeOf S hn nd).node.fg = _
    rw [hnode]
    rfl
  have hreach : st.node.fg.Reachable (goldilocksNode (S.params (pubOf E) hn)).genesisPayload := by
    rw [hfg]; exact stateAt_fg_reachable S rho hn v i
  -- The decoder invariant at that state.
  obtain ⟨hdec0, hkept0⟩ :=
    stateAt_decoded_kept_of_own S rho hn hv v (ownProposalsDecode_of_valid S rho hn hv v) i
  have hclock := (stateAt_clock_bounds S rho hn hv v i).2 i _ le_rfl he
  rw [stateAt_eq] at hdec0 hkept0 hclock
  have hpre := decoded_kept_atProposal S rho hn v (rho.stateBefore i v) u hdec0 hkept0 hclock hsel
  have hdec := (decoded_kept_propose _ s hpre.1 hpre.2).1
  have hf : (st.node.fg.kept B'.root).isNone ∧
      ((Node.onBlock st.self st.node st.now B').1.fg.kept B'.root).isSome := by
    rw [hstN, hsts, hstn]; exact ⟨h0, h1⟩
  have hwit := admission_witnesses_decoded st B' hdec hcover hreach hf hr
  obtain ⟨-, pr', σ', hpr', hkr, -⟩ := node_onBlock_fresh_facts st.self st.node st.now B' hreach hf
  obtain rfl : pr' = root := Option.some.inj (hpr'.symm.trans hr)
  rw [hstw, hsts, hstn, hself, hnow] at hwit
  -- The entry's block is the object's block.
  obtain ⟨ws, hws⟩ := witnessedForwardObj_of_witnessedDecodeForward _ _ _ _ _ _ hd
  have hcar : o.carried = p.toList ++ ws ++ [blockObj _ B] := by rw [hws]; rfl
  have hqt : t = (shapeOf S hn nd).now := congrArg Prod.fst hqe
  have hqc := congrArg Prod.snd hqe
  simp only at hqc
  have hlast : blockObj (S.params (pubOf E) hn) (binding := S.vote) B' = blockObj _ B := by
    have h := congrArg List.getLast? (hqc.symm.trans hcar)
    simpa using h
  have hcontains : Obj.Contains o (blockObj (S.params (pubOf E) hn) (binding := S.vote) B) := by
    rw [hws]
    exact Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
      (Obj.Contains.refl _)
  obtain ⟨hrB, hpB⟩ := decoded_block_root S rho hn hcontains (witnessedDecodeForward_child hd).1
  obtain rfl := blockObj_fields S rho hn hpar' hpB hroot' hrB hlast
  obtain rfl : pr' = pr := Option.some.inj (hr.symm.trans hpr)
  -- The parent's kept state is the tick's first cut's.
  have hi : i ≤ rho.events.length := (List.getElem?_eq_some_iff.mp he).1.le
  rw [simTrace_state_event S rho hn hv v hi, ← hfg]
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hkr
  have hProot : P.root = pr' := hreach.kept_root hP
  refine ⟨⟨P, hProot, ?_⟩, fun w hw => ?_⟩
  · change st.node.fg.kept P.root = some P
    rw [hProot]; exact hP
  obtain ⟨ow, how, tw, pw, W, hdw, hW, htw⟩ := hwit w hw
  rw [hstN] at how
  have hmo : ow ∈ o.carried := by
    rw [hqc]; exact List.mem_append_left _ (List.mem_append_right _ how)
  refine ⟨ow, hmo, tw, pw, W, ?_, hW, by rw [hqt, hnow]; exact htw⟩
  rw [witnessedDecodeForward_receipt_iff S rho hn (Obj.Contains.step hmo (.refl _))]
  exact hdw

end Released
end Consensus.Goldilocks.Simulation

end
