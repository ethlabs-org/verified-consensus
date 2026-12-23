module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLeanTest.EpbsGoldilocks.RequirementsRejection
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Store

@[expose] public section

/-! # A FULL child carries its parent's envelope

The node holds the slot-1 block `midBlk` (on genesis EMPTY) in its store. The slot-2 item
`fullGrand` binds `midBlk` FULL, so it must carry exactly `midBlk`'s binding envelope `env`
(`Wire.carried`). The rejection tests of the message rules:

* `full_child_without_envelope_refused`: without the envelope the child is refused, not queued.
* `contents_first_admits_full_child` (kept as `bundled_envelope_admits`): carried objects are
  processed before the block, so the carried envelope admits the child at its first copy. Local
  control `block_first_defers_full_child_without_second_copy`: taken block-first, the child is
  queued with its envelope unprocessed.
* `missing_parent_deferred` and `missing_parent_deferred_admitted_when_parent_lands`: a child whose
  parent is missing waits, and the retry admits it once the parent lands. Local control
  `refusing_missing_parent_loses_child`: with the first receipt refused, nothing admits it.
* `xy_non_binding_carried_envelope_refused_at_both`: a well-shaped envelope of the wrong slot is
  refused at a node holding the parent, with or without the true envelope. Local control
  `badEnv_shape_without_binding`.
* `full_genesis_child_refused`: a FULL binding of genesis has no valid carriage. Local control
  `full_genesis_child_would_wait_without_guard`. -/

namespace Consensus.EpbsGoldilocks.Singleton.Dependency

open Goldilocks Wire

/-- The store after admitting `midBlk` on genesis. -/
noncomputable abbrev stM : Store sp1.toParams (Header sp1.n) :=
  (solo.st0.onBlock midBlk).getD solo.st0

theorem stM_onBlock : solo.st0.onBlock midBlk = some stM ∧ solo.Store1 midBlk stM := by
  obtain ⟨st1, hon, hs1⟩ := SoloRun.onBlock_init (S := solo) (B := midBlk) (by decide)
    rfl rfl rfl []
  rw [show ({solo.st0 with atts := []} : Store sp1.toParams (Header sp1.n)) = solo.st0 from rfl]
    at hon
  have h : stM = st1 := by change Option.getD _ solo.st0 = st1; rw [hon]; rfl
  exact ⟨h ▸ hon, h ▸ hs1⟩

theorem stM_mid : stM.blocks 1 = some midBlk := by
  rw [stM_onBlock.2.1]; exact Function.update_self ..

theorem stM_two : stM.blocks 2 = none := by
  rw [stM_onBlock.2.1, SoloRun.blocks1, Function.update_of_ne (by decide)]; rfl

/-- The store holding `midBlk` accepts `fullGrand`, which binds `midBlk` FULL. -/
theorem onBlock_grand : ∃ st, stM.onBlock fullGrand = some st ∧ st.blocks 2 = some fullGrand := by
  classical
  obtain ⟨pr, σM, hp, ht, -, hσ⟩ := Kit.onBlock_fields stM_onBlock.1 rfl
  obtain rfl : pr = 0 := (Option.some.inj hp).symm
  obtain ⟨σ', ht', hs'⟩ := Kit.transition_empty sp1.toParams.fg (σ := solo.st0.σ 0)
    (B := midBlk.fgView) (by decide) rfl
  have hσs : (stM.σ 1).s = 1 := by
    have e := hσ.trans (Option.some.inj (ht.symm.trans ht'))
    erw [e]
    exact hs'
  obtain ⟨σG, htG, -⟩ := Kit.transition_empty sp1.toParams.fg (σ := stM.σ 1)
    (B := fullGrand.fgView) (by rw [hσs]; decide) rfl
  have hG : stM.blocks 0 = some G1 := by
    rw [stM_onBlock.2.1]; exact SoloRun.blocks1_G1 (by decide)
  have hanc : Goldilocks.Anc (insert fullGrand stM.tree) stM.F fullGrand := by
    rw [stM_onBlock.2.2]
    have hGm : G1 ∈ insert fullGrand stM.tree := Set.mem_insert_of_mem _ hG
    have hMm : midBlk ∈ insert fullGrand stM.tree := Set.mem_insert_of_mem _ stM_mid
    exact (Relation.ReflTransGen.single ⟨hGm, hMm, rfl⟩).tail ⟨hMm, Set.mem_insert _ _, rfl⟩
  have hsome : ∃ st, stM.onBlock fullGrand = some st := by
    unfold Store.onBlock
    dsimp only
    rw [ite_eq_right_iff.2 (fun h => absurd h (by
      simp only [stM_two, stM_mid, Option.isSome_none, Option.isNone_some, Bool.false_eq_true,
        false_or, not_not]
      exact hanc))]
    rw [show sp1.toParams.fg.stateTransition (stM.σ 1) fullGrand.fgView = some σG from htG]
    exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hsome
  obtain ⟨_, _, _, _, hb, _⟩ := Kit.onBlock_fields hst rfl
  exact ⟨st, hst, by rw [hb]; exact Function.update_self _ _ _⟩

noncomputable abbrev start : Family.Local ep1 pub1 :=
  let L := Family.init ep1 pub1 G1.proposer (fun _ => false)
  {L with
    time := 11
    node := {L.node with fg := stM}}
noncomputable abbrev item : Item sp1.n := ⟨some 0, 2, 0, [], fullGrand.acPayload⟩
noncomputable abbrev env : Object sp1.n :=
  .mk (.signed midEnv.signer .builder) (.data (.ac (.envelope midEnv))) []
noncomputable abbrev child (cs : List (Object sp1.n)) : Object sp1.n :=
  .mk (.signed G1.proposer (.proposer 2)) (.item item) cs
noncomputable abbrev ds := [(item, 1)]

private theorem current (L : Family.Local ep1 pub1) (o : Object sp1.n) {i : Item sp1.n}
    (hm : o.msg = .item i) (hs : i.slot ≤ 2) (ht : L.time = 11) : ¬ Family.futureSlot L o :=
  Family.not_futureSlot_item L hm (by
    rw [ht]; exact hs.trans (by change 2 ≤ sp1.toParams.slotOf 11; decide))

private theorem parent_mid (L : Family.Local ep1 pub1) (hf : L.node.fg = stM) :
    L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some midBlk := by
  rw [hf]; exact stM_mid

private theorem not_forwarding (o : Object sp1.n) {i : Item sp1.n} (hm : o.msg = .item i) :
    ¬ Forwarding o := by
  rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hm] at h <;> cases h

/-! ## The carriage of `fullGrand`

`fullGrand` binds `midBlk` FULL, so its item carries exactly `midBlk`'s envelope `env`. -/

theorem envelopeFor_mid : EnvelopeFor ep1.genesisRoot item (some midEnv) := ⟨rfl, rfl, rfl⟩

theorem midEnv_binds : midEnv.Binds midBlk id := ⟨rfl, rfl, rfl, rfl⟩

theorem carried_mid : Wire.carried G1.proposer item (some midEnv) = [env] := by
  rfl

/-- Without an envelope the item has no valid carriage: it binds its parent FULL. -/
private theorem no_carriage_without_env (env' : Option (Envelope sp1.n))
    (h : EnvelopeFor ep1.genesisRoot item env') (hc : ([] : List (Object sp1.n)) =
      Wire.carried G1.proposer item env') : False := by
  cases env' with
  | none => cases h
  | some e => simp [Wire.carried] at hc

private theorem binds_mem {e : Envelope sp1.n} (he : e ∈ some midEnv) : e.Binds midBlk id := by
  obtain rfl := Option.mem_some_iff.mp he; exact midEnv_binds

/-- `fullGrand` with its exact carriage, at a node holding `midBlk` but not its envelope, is
deferred for the payload. -/
private theorem waiting_env : Family.missingDependency start (child [env]) :=
  ⟨item, G1.proposer, 2, some midEnv, rfl, rfl, envelopeFor_mid, carried_mid.symm, by
    rw [parent_mid start rfl]
    exact ⟨fun _ he => binds_mem he, rfl, by rintro ⟨_, ⟨_, h⟩, _⟩; cases h⟩⟩

/-! ## A FULL child without its parent's envelope is refused -/

/-- **A FULL child that carries no envelope is refused, not queued**: it is marked seen and
changes neither store nor queue. (It replaces the old deferral of a bare FULL child.) -/
theorem full_child_without_envelope_refused :
    Family.ingest start (child []) ds = {start with seen := [child []]} := by
  classical
  unfold Family.ingest
  erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding (child []) rfl))]
  rw [ite_eq_right (by apply List.not_mem_nil),
    ite_eq_right (current start (child []) rfl (by decide) rfl)]
  rw [ite_eq_right (by
    rintro ⟨i, k, s, e, hi, ha, hE, hc, -⟩
    cases hi; cases ha; exact no_carriage_without_env e hE hc)]
  dsimp only [Model.Obj.msg, Model.Obj.auth, child]
  erw [show ds.lookup item = some 1 by simp [List.lookup]]
  dsimp only
  rw [ite_eq_right (by
    rintro ⟨-, -, -, ⟨_, e, -, -, hE, hc, -⟩, -⟩
    exact no_carriage_without_env e hE hc)]
  rfl

/-! ## Contents before the block: the carried envelope admits its FULL child -/

private theorem release_fields (L : Family.Local ep1 pub1) :
    (Family.release L).node = L.node ∧ (Family.release L).pending = L.pending ∧
      (Family.release L).seen = L.seen ∧ (Family.release L).time = L.time := by
  classical
  unfold Family.release; dsimp only; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem consumed (L : Family.Local ep1 pub1)
    (hf : L.node.fg = stM) (ht : L.time = 11)
    (he : ReadyPayload midBlk L.node.ac.holds L.node.ac.sampled id)
    (hn : child [env] ∉ L.seen) :
    (Family.ingest L (child [env]) ds).node.fg.blocks 2 = some fullGrand ∧
    (Family.ingest L (child [env]) ds).pending = L.pending := by
  classical
  have hp := parent_mid L hf
  have hd : ¬ Family.missingDependency L (child [env]) := by
    rintro ⟨i, k, s, e, hi, -, -, -, h⟩; cases hi; rw [hp] at h; exact h.2.2 he
  have hv : (L.node.fg.blocks (item.beacon ep1.genesisRoot 1 G1.proposer).root).isNone = true ∧
      item.slot = 2 ∧ item.header.bid.slot = 2 ∧
      (∃ P e, L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some P ∧
        (item.header.parentPayload = none ∨
          item.header.parentPayload = some P.acPayload.bid.digest) ∧
        EnvelopeFor ep1.genesisRoot item e ∧
        (child [env]).carried = Wire.carried G1.proposer item e ∧ ∀ x ∈ e, x.Binds P id) ∧
      (∀ a ∈ item.atts, a.WellFormed) :=
    ⟨by rw [hf]; change (stM.blocks 2).isNone = true; rw [stM_two]; rfl, rfl, rfl,
      ⟨midBlk, some midEnv, hp, Or.inr rfl, envelopeFor_mid, carried_mid.symm,
        fun _ he => binds_mem he⟩, by simp⟩
  obtain ⟨s,hs,hb⟩ := onBlock_grand
  have hs' : L.node.fg.onBlock fullGrand = some s := by rw [hf]; exact hs
  have hfut := current L (child [env]) rfl (by decide) ht
  generalize hW : Family.ingest L (child [env]) ds = W
  unfold Family.ingest at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding (child [env]) rfl))] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hfut)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hW
  dsimp only [Model.Obj.msg, Model.Obj.auth, child] at hW
  erw [show ds.lookup item = some 1 by simp [List.lookup]] at hW
  dsimp only at hW
  erw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hW
  have hsl : ¬ sp1.toParams.slotOf L.time < fullGrand.slot := by rw [ht]; decide
  have accept (K : Family.Local ep1 pub1) (hf' : K.node.fg = L.node.fg) (ht' : K.time = L.time) :
      (Family.transition K (Node.onBlock K.key K.node K.time fullGrand)).node.fg.blocks 2 =
        some fullGrand := by
    unfold Family.transition Node.onBlock
    erw [ht', ite_eq_right_of_eq_false _ _ (eq_false hsl), hf', hs']; exact hb
  split at hW <;> subst hW <;> exact ⟨accept _ rfl rfl, rfl⟩

noncomputable abbrev recv (queue := start.pending) (L := start) :=
  Family.release (Family.ingest {L with pending := queue} env ds)

private theorem recv_fields (queue := start.pending) (os : List (Object sp1.n) := []) :
    let L := Family.noteProposals start os ds
    (recv queue L).node.fg = stM ∧
    ((recv queue L).node.ac.holds midEnv ∧
      (recv queue L).node.ac.observations = [(⟨midEnv.slot, midEnv.root, midEnv.payload⟩, 11)]) ∧
    (recv queue L).seen = [env] ∧ (recv queue L).time = 11 ∧ (recv queue L).pending = queue := by
  classical
  let L := Family.noteProposals start os ds
  change (recv queue L).node.fg = _ ∧ _
  obtain ⟨hn,hp,hs,ht⟩ := release_fields (Family.ingest {L with pending := queue} env ds)
  unfold recv; rw [hn,hp,hs,ht]
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right (by apply List.not_mem_nil)]
  erw [ite_eq_right (Family.not_futureSlot_of_msg _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h))]
  rw [ite_eq_right (by rintro ⟨_, _, _, _, h, _⟩; cases h)]
  dsimp only [env, Model.Obj.msg, Model.Obj.auth, Model.Obj.carried]
  erw [ite_eq_left_of_eq_true _ _
    (eq_true (show authentic env (.envelope midEnv) ∧ env.carried = [] from ⟨rfl, rfl⟩))]
  refine ⟨rfl, ?_, rfl,rfl,rfl⟩
  let R := AC.receive sp1 (eraseState L.node.ac) 11 (.envelope midEnv)
  let Φ := eraseFrame (Node.frame start.node)
  change (AC.tryHead sp1 (AC.optimistic sp1 R Φ 11) Φ 11 L.key).1.holds midEnv ∧
    (AC.tryHead sp1 (AC.optimistic sp1 R Φ 11) Φ 11 L.key).1.observations =
      [(⟨midEnv.slot, midEnv.root, midEnv.payload⟩, 11)]
  unfold AC.tryHead; dsimp only
  rw [ite_eq_left (Or.inr (Or.inr (by decide)))]
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  have late : ¬ (AC.joined sp1 R 11 ∧ 0 < sp1.slot 11 ∧ 11 < sp1.ts (sp1.slot 11) + 2 * sp1.Δ) :=
    fun h => (by decide : ¬ (11 < sp1.ts (sp1.slot 11) + 2 * sp1.Δ)) h.2.2
  rw [ite_eq_right late, ite_eq_right late]; dsimp only
  have hg : ¬ midEnv.root = sp1.genesisRoot := by decide
  simp only [R, AC.receive, State.holds, show (eraseState L.node.ac).envelopes = [] from rfl,
    List.not_mem_nil, exists_false, hg, or_self, ite_false, List.mem_singleton, Prod.mk.injEq,
    true_and, show (eraseState L.node.ac).observations = [] from rfl]
  exact ⟨⟨11,rfl⟩,trivial⟩

/-- **Contents before the block let in a FULL child at its first copy** (an envelope carried
with the child, today's order). The carried envelope is processed first and stamps the payload,
so the child is admitted at once and nothing is queued. -/
theorem contents_first_admits_full_child :
    let L := Family.process start (child [env]) ds
    L.node.fg.blocks 2 = some fullGrand ∧ L.pending = [] := by
  classical
  let U := Family.noteProposals start (child [env]).parts ds
  let W := recv start.pending U
  obtain ⟨hf,he,hs,ht,hp⟩ := recv_fields (os := (child [env]).parts)
  change W.seen = [env] at hs
  have hn : child [env] ∉ W.seen := by
    rw [hs]; intro h; cases List.mem_singleton.mp h
  have hr : ReadyPayload midBlk W.node.ac.holds W.node.ac.sampled id :=
    ⟨midEnv, he.1, ⟨rfl,rfl,rfl,rfl⟩, 11, by rw [he.2]; exact List.mem_cons_self⟩
  have hc := consumed W hf ht hr hn
  obtain ⟨hv,hq,-⟩ := release_fields (Family.ingest W (child [env]) ds)
  have hq' : (Family.release (Family.ingest W (child [env]) ds)).pending = [] :=
    hq.trans (hc.2.trans hp)
  change (let U := Family.retry W.pending.length W
          let W := Family.release (Family.ingest U (child [env]) ds)
          let L := Family.retry W.pending.length W
          L.node.fg.blocks 2 = some fullGrand ∧ L.pending = [])
  rw [show W.pending = [] from hp]; dsimp only [List.length_nil, Family.retry]
  rw [hq']; dsimp only [List.length_nil, Family.retry]
  exact ⟨by rw [hv]; exact hc.1, hq'⟩

/-- The kept regression: an envelope bundled with its FULL child admits the child at once. -/
theorem bundled_envelope_admits :
    let L := Family.process start (child [env]) ds
    L.node.fg.blocks 2 = some fullGrand ∧ L.pending = [] :=
  contents_first_admits_full_child

/-- **Local control: block-first order would defer the child forever** (a test-local order, not
a run of the protocol). Taken before its contents, the same object is queued for the payload, and
its carried envelope has not been processed, so this copy never readies it; without a second copy
of the envelope it waits. -/
theorem block_first_defers_full_child_without_second_copy :
    Family.ingest start (child [env]) ds = {start with pending := [(child [env], ds)]} ∧
      ¬ (Family.ingest start (child [env]) ds).node.ac.holds midEnv := by
  classical
  have h : Family.ingest start (child [env]) ds = {start with pending := [(child [env], ds)]} := by
    unfold Family.ingest
    erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding (child [env]) rfl))]
    rw [ite_eq_right (by apply List.not_mem_nil),
      ite_eq_right (current start (child [env]) rfl (by decide) rfl), ite_eq_left waiting_env]
    rw [show start.pending = [] from rfl, ite_eq_right (by apply List.not_mem_nil)]; rfl
  refine ⟨h, ?_⟩
  rw [h]; rintro ⟨_, h⟩; cases h

/-! ## Missing parent: deferred, then admitted when the parent lands -/

/-- A node that holds genesis only. -/
noncomputable abbrev start0 : Family.Local ep1 pub1 :=
  let L := Family.init ep1 pub1 G1.proposer (fun _ => false)
  {L with time := 11}

/-- **A FULL child whose parent is missing is deferred, not refused** (the first receipt of `C`
in the missing-parent schedule): it waits in the queue with its exact carriage. -/
theorem missing_parent_deferred :
    Family.ingest start0 (child [env]) ds = {start0 with pending := [(child [env], ds)]} := by
  classical
  have hw : Family.missingDependency start0 (child [env]) :=
    ⟨item, G1.proposer, 2, some midEnv, rfl, rfl, envelopeFor_mid, carried_mid.symm, by
      erw [show start0.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = none from rfl]
      trivial⟩
  unfold Family.ingest
  erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding (child [env]) rfl))]
  rw [ite_eq_right (by apply List.not_mem_nil),
    ite_eq_right (current start0 (child [env]) rfl (by decide) rfl), ite_eq_left hw]
  rw [show start0.pending = [] from rfl, ite_eq_right (by apply List.not_mem_nil)]; rfl

/-- **Once the parent lands, the retry admits the queued child** (its carried envelope was
processed at the first receipt, so the payload is ready): after `midBlk` and the envelope are
held, retrying the queue stores `fullGrand` and empties the queue. -/
theorem missing_parent_deferred_admitted_when_parent_lands :
    let L := recv [(child [env], ds)]
    let W := Family.retry L.pending.length L
    W.node.fg.blocks 2 = some fullGrand ∧ W.pending = [] := by
  classical
  let e : Object pub1.n × List (Item pub1.n × Nat) := (child [env], ds)
  let U := recv [e]
  obtain ⟨hf,hE,hs,ht,hp⟩ := recv_fields [e]
  have he : ReadyPayload midBlk U.node.ac.holds U.node.ac.sampled id :=
    ⟨midEnv, hE.1, ⟨rfl,rfl,rfl,rfl⟩, 11, hE.2 ▸ List.mem_cons_self⟩
  have hd : ¬ Family.missingDependency U (child [env]) := by
    rintro ⟨i, k, s, x, hi, -, -, -, h⟩; cases hi; rw [parent_mid U hf] at h; exact h.2.2 he
  have hn : child [env] ∉ U.seen := by
    rw [show U.seen = [env] from hs]; intro h; cases List.mem_singleton.mp h
  change (Family.retry U.pending.length U).node.fg.blocks 2 = _ ∧
    (Family.retry U.pending.length U).pending = []
  have hp' : U.pending = [e] := hp
  rw [hp']; simp only [List.length_cons, List.length_nil, Family.retry]; rw [hp']
  simp only [e, List.find?_cons, hd, not_false_eq_true, decide_true, List.erase_cons_head]
  erw [decide_eq_true hd]; dsimp only; rw [List.erase_cons_head]
  let K := ({U with pending := []} : Family.Local ep1 pub1)
  have h := consumed K hf ht he hn
  have hv := release_fields (Family.ingest K (child [env]) ds)
  change (Family.release (Family.ingest K (child [env]) ds)).node.fg.blocks 2 = _ ∧ _
  exact ⟨hv.1 ▸ h.1, hv.2.1.trans h.2⟩

/-- **Local control: refusing a missing parent loses the child** (a test-local rule, not a run of
the protocol). Had the first receipt been refused, the queue would be empty, the retry after the
parent lands has nothing to let in, and the store never holds the child without another copy. -/
theorem refusing_missing_parent_loses_child :
    let L := ({recv [] with pending := []} : Family.Local ep1 pub1)
    Family.retry L.pending.length L = L ∧ L.node.fg.blocks 2 = none := by
  obtain ⟨hf, -⟩ := recv_fields []
  refine ⟨rfl, ?_⟩
  change (recv [] (Family.noteProposals start [] ds)).node.fg.blocks 2 = none
  erw [hf]; exact stM_two

/-! ## A non-binding carried envelope is refused at both nodes -/

/-- An envelope for `midBlk`'s root and payload, signed by `midBlk`'s builder, but for slot 5:
well-shaped, not binding. -/
noncomputable abbrev badEnv : Envelope sp1.n := {midEnv with slot := 5}
noncomputable abbrev bad : Object sp1.n := Wire.acObj badEnv.signer (.envelope badEnv)

private theorem carried_bad_eq {e : Option (Envelope sp1.n)}
    (hc : (child [bad]).carried = Wire.carried G1.proposer item e) : e = some badEnv := by
  cases e with
  | none =>
    have h0 : Wire.carried G1.proposer item none = [] := rfl
    erw [h0] at hc; exact (List.cons_ne_nil _ _ hc).elim
  | some x =>
    have h1 : Wire.carried G1.proposer item (some x) = [Wire.acObj x.signer (.envelope x)] := rfl
    erw [h1] at hc
    have h2 := congrArg (fun l : List (Object sp1.n) => l.head?.map Model.Obj.msg) hc
    simp only [List.head?_cons, Option.map_some, Model.Obj.msg, Wire.acObj, bad,
      Model.Obj.carried, Option.some.injEq, Model.Msg.data.injEq, Body.ac.injEq,
      Message.envelope.injEq] at h2
    rw [h2]

private theorem badEnv_not_binds : ¬ badEnv.Binds midBlk id := fun h => by
  have := h.2.1; simp at this

/-- At a node holding `midBlk` (whatever envelopes it holds), the non-binding carriage is
refused: marked seen, no store or queue change. -/
private theorem bad_refused (L : Family.Local ep1 pub1) (hf : L.node.fg = stM) (ht : L.time = 11)
    (hn : child [bad] ∉ L.seen) :
    Family.ingest L (child [bad]) ds = {L with seen := child [bad] :: L.seen} := by
  classical
  have hp := parent_mid L hf
  unfold Family.ingest
  erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding (child [bad]) rfl))]
  erw [ite_eq_right hn]
  rw [ite_eq_right (current L (child [bad]) rfl (by decide) ht)]
  rw [ite_eq_right (by
    rintro ⟨i, k, s, e, hi, ha, -, hc, h⟩
    cases hi; cases ha; obtain rfl := carried_bad_eq hc
    rw [hp] at h; exact badEnv_not_binds (h.1 _ rfl))]
  dsimp only [Model.Obj.msg, Model.Obj.auth, child]
  erw [show ds.lookup item = some 1 by simp [List.lookup]]
  dsimp only
  rw [ite_eq_right (by
    rintro ⟨-, -, -, ⟨P, e, hP, -, -, hc, h⟩, -⟩
    obtain rfl := carried_bad_eq hc
    rw [hp] at hP; cases hP; exact badEnv_not_binds (h _ rfl))]

/-- **A well-shaped but non-binding carried envelope is refused at both nodes.** Node `y` holds
`midBlk` only (`start`); node `x` also holds `midBlk`'s true envelope (`recv []`). Both refuse
the FULL child carrying `badEnv` at once: neither stores it, queues it, or forwards it (no
acceptance, so no wrapper). -/
theorem xy_non_binding_carried_envelope_refused_at_both :
    Family.ingest start (child [bad]) ds = {start with seen := [child [bad]]} ∧
      Family.ingest (recv []) (child [bad]) ds =
        {recv [] with seen := child [bad] :: (recv []).seen} := by
  obtain ⟨hf, -, hs, ht, -⟩ := recv_fields []
  refine ⟨bad_refused start rfl rfl (by apply List.not_mem_nil),
    bad_refused _ (by exact hf) (by exact ht) ?_⟩
  change child [bad] ∉ (recv [] (Family.noteProposals start [] ds)).seen
  erw [hs]; intro h; cases List.mem_singleton.mp h

/-- **Local control: the shape alone does not catch it.** `badEnv` has the item's root and
payload, so a shape-only check would pass it; only `Binds` (its slot) rejects it. -/
theorem badEnv_shape_without_binding :
    EnvelopeFor ep1.genesisRoot item (some badEnv) ∧ ¬ badEnv.Binds midBlk id :=
  ⟨⟨rfl, rfl, rfl⟩, badEnv_not_binds⟩

/-! ## A FULL binding of genesis is refused -/

/-- A slot-1 item on genesis that binds genesis FULL (digest `0`). -/
noncomputable abbrev genHeader : Header sp1.n :=
  {G1.acPayload with
    parentPayload := some G1.acPayload.bid.digest, bid := {G1.acPayload.bid with slot := 1}}
noncomputable abbrev genItem : Item sp1.n := ⟨none, 1, 0, [], genHeader⟩
noncomputable abbrev genEnvObj : Object sp1.n :=
  Wire.acObj genesisEnv.signer (.envelope genesisEnv)
noncomputable abbrev genChild : Object sp1.n :=
  .mk (.signed G1.proposer (.proposer 1)) (.item genItem) [genEnvObj]
noncomputable abbrev genDs := [(genItem, 1)]

private theorem no_genesis_carriage (e : Option (Envelope sp1.n))
    (h : EnvelopeFor ep1.genesisRoot genItem e) : False := by
  cases e with
  | none => cases h
  | some x => exact absurd h.1 (by decide)

/-- **A FULL binding of genesis is refused, not queued**, even with the canonical genesis
envelope carried: it has no valid carriage. It is marked seen and changes neither store nor
queue. -/
theorem full_genesis_child_refused :
    Family.ingest start genChild genDs = {start with seen := [genChild]} := by
  classical
  unfold Family.ingest
  erw [ite_eq_right_of_eq_false _ _ (eq_false (not_forwarding genChild rfl))]
  rw [ite_eq_right (by apply List.not_mem_nil),
    ite_eq_right (current start genChild rfl (by decide) rfl)]
  rw [ite_eq_right (by
    rintro ⟨i, k, s, e, hi, -, hE, -, -⟩; cases hi; exact no_genesis_carriage e hE)]
  dsimp only [Model.Obj.msg, Model.Obj.auth, genChild]
  erw [show genDs.lookup genItem = some 1 by simp [List.lookup]]
  dsimp only
  rw [ite_eq_right (by
    rintro ⟨-, -, -, ⟨_, e, -, -, hE, -⟩, -⟩; exact no_genesis_carriage e hE)]
  rfl

/-- **Local control: without the non-genesis guard it would wait forever.** The genesis
envelope has the shape a FULL binding asks for (root and payload) and binds genesis, but its
receipt never changes the AC state, so a node could never ready genesis's payload and a queued
genesis child would never be admitted. -/
theorem full_genesis_child_would_wait_without_guard :
    genItem.header.parentPayload = some genesisEnv.payload ∧
      genesisEnv.root = parentRoot ep1.genesisRoot genItem.parent ∧
      genesisEnv.Binds G1 id ∧
      ∀ (A : State sp1.n) t, AC.receive sp1 A t (.envelope genesisEnv) = A :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun A t => (genesisEnv_not_held A t).1⟩

end Consensus.EpbsGoldilocks.Singleton.Dependency
end
