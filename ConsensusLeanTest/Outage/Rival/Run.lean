module
public import ConsensusLeanTest.Outage.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import all ConsensusLeanTest.Outage.Goldilocks
import ConsensusLeanTest.Outage.Rival.Accept
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.SleepyRows
import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLeanTest.Outage.Rival.Store
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

@[expose] public section

/-! # An honest node holds a conflicting block in the outage, and the stable ledger survives

`goldilocks_rivalOutage`, for Goldilocks with five validators, at every message delay above 1 and
with the outage as late as wished. The validator `f` is faulty.

* Before the outage the honest node `w` reads a transaction `x` as stable (`stable`).
* During the outage `w` holds a block of `f` that it did not hold at that read. The block conflicts
  with every block, but genesis, that `w` held then, so also with the block that carries `x`
  (`rival`, `carried`). The conflict is stated in the tree of `w`, and it is a real one: a node
  holds the parent of every block that it holds, and it never removes a block.
* An honest message sent in the outage reaches `w` only after the outage (`late`). So `w` has the
  block of `f` before that message.
* No honest node ever reads anything as final (`notFinal`). This is what lets `w` take the block: a
  node refuses blocks that conflict with its finalized one.
* From the recovery point on, every ready node reads `x` as available (`survives`). This is the
  certified guarantee `SleepyRun.persists` applied to this run, not a computation of the run.

**What is true only of this construction**, and not stated by the theorem: `f` is the only faulty
validator, and one honest validator sleeps. `f` leads the slot before the outage and sends nothing
in it. Exactly when the outage starts, only `w` gets the block of `f` for that slot, an empty block
on genesis. `f` signs nothing else. Three of five validators vote, which is no quorum.

**What the theorem does not say:**

* Nobody is shown to vote for the block of `f`, and neither the head of `w` nor any read of `w` is
  shown to change in the outage. So this is not the strongest attack.
* No other honest node is shown to get the block.
* The theorem does not show that `x` would be lost without the protection.
* As in `Outage/Run`, transactions reach every awake node at once, and an honest message is late,
  not lost for good. -/

namespace Consensus.Outages
open Model Blocks Goldilocks Goldilocks.TableRule Goldilocks.AsChainShape

variable {F : ProtocolFamily schema} {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

/-- An outage in which the honest node `w` holds a block of the faulty leader `f` that conflicts
with every block, but genesis, that `w` held when it read `x` as stable. -/
structure RivalOutage (L : Leaders F) (K : Advert) (N : Host F (pubOf E)) (Δ : Time)
    (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V) (x : Tx) : Prop where
  clean : CleanAt Δ rho
  outage : Outage L K rho T b₀ b₁
  active : OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁
    rho.point
  faulty : ∀ t, f ∈ rho.point.faultyAt t
  awake : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true
  submitted : ∃ v t, t ≤ T ∧ rho.point.HonestAt v t ∧ E.awake v t = true ∧ x ∈ rho.submit v t
  stable : ∀ g, schema.output .stable = some g → x ∈ (reads rho).readAt g w T
  /-- A block that `w` held then carries `x`. -/
  carried : ∃ X ∈ (nodeAt N rho w ((reads rho).endCut T)).fg.tree, X.root ≠ N.P.genesisRoot ∧
    x ∈ decodeTxs X.input
  /-- In the outage `w` holds a block `Y` of `f`, the leader of its slot. It conflicts with every
  block, but genesis, that `w` held at `T`, so `w` did not hold it then. -/
  rival : ∃ i Y, HonestCut rho w i ∧ b₀ ≤ rho.cutTime i ∧ rho.cutTime i < b₁ ∧
    Y ∈ (nodeAt N rho w i).fg.tree ∧
    (∃ k, k.val = Y.proposer.val ∧ rho.key k = f ∧ rho.sel (L.role (pubOf E) Y.slot) = {k}) ∧
    ∀ X ∈ (nodeAt N rho w ((reads rho).endCut T)).fg.tree, X.root ≠ N.P.genesisRoot →
      X ∈ (nodeAt N rho w i).fg.tree ∧ ¬ Goldilocks.Compatible (nodeAt N rho w i).fg.tree X Y
  /-- An honest message sent in the outage does not reach `w` before it ends. -/
  late : LateTo rho b₀ b₁ w
  /-- No honest node ever reads anything as final. -/
  notFinal : ∀ v i, HonestCut rho v i → ∀ g, schema.output .final = some g →
    rho.readIdx g v i = []
  /-- Every ready node reads `x` from the recovery point on, and there is one. -/
  survives : (∀ v t, b₁ + delays rho K.params.recovery ≤ t → t ≤ rho.horizon →
      rho.point.Ready (delays rho K.params.catchUp) v t →
        ∀ g, schema.output .available = some g → x ∈ (reads rho).readAt g v t) ∧
    ∃ v t, b₁ + delays rho K.params.recovery ≤ t ∧ t ≤ rho.horizon ∧
      rho.point.Ready (delays rho K.params.catchUp) v t

end Consensus.Outages

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks Outages TableRule

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

private theorem compiled_rival [S.Stock] (A : ContractAssumptions S) (h5 : Fintype.card V = 5)
    (hn : 1 ≤ Fintype.card V) (correct : SleepyCorrect (shapeLeaders S) (goldilocksAdvert A))
    {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (compiled (goldilocks S)) E) (T b₀ b₁ : Time) (w f : V)
      (x : Tx),
      (k : Time) * Δ ≤ T ∧ RivalOutage (shapeLeaders S) (goldilocksAdvert A)
        (compiledHost S (pubOf E) hn) Δ rho T b₀ b₁ w f x := by
  classical
  let K := goldilocksAdvert A
  let L := shapeLeaders S
  have ha : K.params.Admissible := Obligations.meetsObligations_admissible S A
  have hroom : K.params.Room (Fintype.card V) :=
    (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.2 (by omega)
  have lead : ∀ E : Env V, CanLead L (pubOf E) := fun E => exists_lead_selection (goldilocks S)
    (shapeLeaders_observes S) (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E
    (Obligations.meetsObligations_progressFits S A .final ⟨1, A.deepAdmits_one⟩ (pubOf E)) hn
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ := exists_scene (L := L) (by omega) hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable i : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable i); have := nn K.params.lag
    dsimp only [T]; linarith
  let E : Env V := ⟨Δ, hΔ0, asleepAlways s⟩
  obtain ⟨m, hm⟩ := exists_slot (L.grid (pubOf E)) hT
  let b₀ := (L.grid (pubOf E)).slotTime (m + 1)
  let b₁ := b₀ + (K.params.budget : Time) * Δ
  have hslot : ∀ n, (L.grid (pubOf E)).slotTime n = (n : Time) * (4 * Δ) := fun n => by
    unfold L; rw [shapeLeaders_grid]; rfl
  have hmb : (L.grid (pubOf E)).slotTime m < b₀ := by
    dsimp only [b₀]; rw [hslot, hslot]; push_cast; linarith
  obtain ⟨base, S', hp, hsel⟩ := scene (fun _ => {f}) monotone_const (fun _ => Finset.Subset.refl _)
    (b₁ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else [])
    (by have := nn K.params.budget; have := nn K.params.recovery; have := nn K.params.lag
        dsimp only [b₁]; linarith)
    {m} (fun k t v => if t = b₀ ∧ v = w then [rivalObj S k m] else [])
    (fun m' hm' n h => by
      rw [shapeLeaders_role] at h
      obtain rfl := hm'
      exact ShapeRole.proposer.inj h)
    (fun k t v o ho => by
      split_ifs at ho
      · obtain rfl := List.mem_singleton.1 ho
        refine ⟨Finset.mem_singleton_self f, m, rfl, fun d hd => ?_⟩
        rw [shapeLeaders_role]
        rcases hd.cases with rfl | ⟨c, hc, -⟩
        · rfl
        · cases hc
      · cases ho)
  set kf := base.key.symm f
  let inj : Time → V → List (Model.protoOf (compiled (goldilocks S)) E).Object := fun t v =>
    if t = b₀ ∧ v = w then [rivalObj S kf m] else []
  let rho := base.blackout b₀ b₁ inj
  have hv : rho.ExecutionValid := S'.valid
  have hc : ¬ rho.HashCollision := S'.clean
  have hfa : ∀ t, rho.point.faultyAt t = {f} := fun t => by
    rw [Run.blackout_point, hp]
  have hh : rho.horizon = b₁ + (K.params.recovery : Time) * Δ :=
    (Run.withEvents_horizon _ _).trans (congrArg EnvPoint.horizon hp)
  have hkey : rho.key = base.key := Run.withEvents_key _ _
  have hsub : rho.submit = fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else [] :=
    (congrArg EnvPoint.submit Run.blackout_point).trans (congrArg EnvPoint.submit hp)
  have haw : ∀ v ≠ s, ∀ t, E.awake v t = true := fun v hv t => (S'.awake v t).trans (by simp [hv])
  have hon : ∀ v ≠ f, ∀ t, rho.point.HonestAt v t := fun v hv t h => by
    rw [hfa] at h; exact hv (Finset.mem_singleton.1 h)
  have l1 := nn k; have l2 := nn (K.params.latency .stable i); have l3 := nn K.params.lag
  have l4 := nn K.params.budget; have l5 := nn K.params.recovery
  have l6 : Δ ≤ (K.params.budget : Time) * Δ :=
    le_mul_of_one_le_left hΔ0.le (by exact_mod_cast ha.budget_pos)
  have hT0 : 0 ≤ T := by dsimp only [T]; linarith
  have hTm : T < (L.grid (pubOf E)).slotTime m := by linarith
  have hTb : T + (K.params.lag : Time) * Δ < b₀ := by linarith
  have hb1 : b₀ + Δ ≤ b₁ := by dsimp only [b₁]; linarith
  have hwr : ∀ t, rho.point.Ready ((K.params.catchUp : Time) * Δ) w t := fun t =>
    S'.ready hw.2.1 hw.2.2 _ t
  have mono : ∀ {i j}, i ≤ j → j ≤ rho.events.length → rho.cutTime i ≤ rho.cutTime j :=
    fun h h' => ((sysOf_laws schema (compiled (goldilocks S)) V).trace ⟨E, rho⟩ hv).cutTime_mono
      _ _ h h'
  -- the stable read
  have hread : 0 ∈ (reads rho).readAt .confirmed w T := by
    refine S'.live ha hroom correct (cap := .stable) (by decide) rfl i (t := (k : Time) * Δ)
      ⟨q, _, l1, le_rfl, ?_, haw q hq.2 _, ?_⟩ l1 le_rfl (by linarith) ?_ ?_ ?_
    · rw [hp]; exact fun h => hq.1 (Finset.mem_singleton.1 h)
    · rw [hp]; simp
    · rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith
    · rintro n rfl; exact hTm
    · rw [← Run.blackout_point (b₀ := b₀) (b₁ := b₁) (inj := inj)]; exact hwr T
  let j₀ := (reads rho).endCut T
  have hj₀ : j₀ ≤ rho.events.length := Nat.findGreatest_le _
  have hct : rho.cutTime j₀ ≤ T :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ T) (Nat.zero_le _) hT0
  obtain ⟨X, hX, hXg, hXx⟩ := read_held S rho hv hj₀ (hon w hw.2.1 _) hread hn
  -- the faulty block
  obtain ⟨ir, hir⟩ := Run.blackout_injected (b₀ := b₀) (b₁ := b₁) S'.injects (v := w) (t := b₀)
    (o := rivalObj S kf m) (by linarith)
    (by rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith)
    (fun h => hw.2.1 (Finset.mem_singleton.1 (S'.faulty _ h))) (haw w hw.2.2 _) (by
      dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact List.mem_singleton_self _)
  replace hir : rho.events[ir]? = some (.deliver w (rivalObj S kf m) b₀) := hir
  have hirl : ir < rho.events.length := (List.getElem?_eq_some_iff.1 hir).1
  have hirt : rho.cutTime (ir + 1) = b₀ := by
    unfold Run.cutTime; simp only [hir, Event.time]
  have hsel' : rho.sel (.proposer m) = {kf} := by
    have := hsel m rfl
    rw [shapeLeaders_role] at this
    exact (congrFun (Run.withEvents_sel _ _) _).trans this
  let sig : Finset (Fin (Fintype.card V)) := (Finset.univ.erase kf).erase (base.key.symm s)
  have hsig : sig.card < (S.params (pubOf E) hn).toParams.fg.q := by
    have h1 : sig.card = 3 := by
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, h5]
      exact Finset.mem_erase.2 ⟨base.key.symm.injective.ne hfs.symm, Finset.mem_univ _⟩
    rw [h1]
    change 3 < (2 * Fintype.card V + 2) / 3
    omega
  have hatt : ∀ v i (a : FG.Att (Fintype.card V)), attObj a ∈ rho.ViewIdx v i → a.val ∈ sig := by
    intro v i a hview
    rcases Run.blackout_origin S'.injects hview (u := rho.key a.val) rfl with
      ⟨t, j, hse, -⟩ | ⟨t, v', p, hp', hc'⟩
    · obtain ⟨e, he, hnode, htime⟩ := hse.exists_event
      have hmem := List.mem_of_getElem? he
      have h1 : rho.key a.val ≠ f := fun h => hv.honest_only e hmem (by
        change _ ∈ rho.point.faultyAt _
        rw [hfa, hnode, h]; exact Finset.mem_singleton_self f)
      have h2 : rho.key a.val ≠ s := fun h => by
        have : E.awake s t = true := by
          rw [← h]
          rcases hse with h' | ⟨o, h'⟩
          · exact hv.tick_awake _ _ (List.mem_of_getElem? h')
          · exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h')
        rw [S'.awake] at this
        simp at this
      rw [hkey] at h1 h2
      refine Finset.mem_erase.2 ⟨fun h => h2 ?_, Finset.mem_erase.2 ⟨fun h => h1 ?_,
        Finset.mem_univ _⟩⟩ <;> rw [h, Equiv.apply_symm_apply]
    · dsimp only at hp'
      split_ifs at hp'
      · obtain rfl := List.mem_singleton.1 hp'
        rcases hc'.cases with h | ⟨c, hc, -⟩
        · cases congrArg Obj.msg h
        · cases hc
      · cases hp'
  have hms : m ≤ (S.params (pubOf E) hn).toParams.slotOf b₀ := by
    have htime : (S.params (pubOf E) hn).toParams.slotTime m ≤ b₀ := by
      refine le_trans (le_of_eq ?_) hmb.le
      rw [hslot]
      change 4 * Δ * (m : Int) = (m : Int) * (4 * Δ)
      ring
    apply Nat.le_findGreatest _ htime
    have hcast := (le_slotTime (S.params (pubOf E) hn).toParams m).trans htime
    exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [hslot] at hTm; simp at hTm; linarith
    · exact h
  have hhash : Function.Injective rho.hash := by
    simp only [rho, Run.withEvents_eq]
    exact S'.hash
  have hY := rival_held (hn := hn) hv hhash hsel' hir hm0 hms hsig (hatt w ir)
  have hcY : HonestCut rho w (ir + 1) := ⟨hirl, hon w hw.2.1 _⟩
  have hj : j₀ ≤ ir + 1 := by
    by_contra h
    have := mono (not_le.1 h).le hj₀
    linarith
  have node : ∀ v i, i ≤ rho.events.length → (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg =
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg := fun v i h => by
    have := simTraceAt_state_all S rho hn hv v i h
    rw [stateAt_eq] at this
    exact congrArg Goldilocks.NodeState.fg this
  obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hirl hcY.2
  have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn (ir + 1))
  rw [hst] at hr
  have hsubt := Compose.tree_mono hrun.toLocalRun hy (cutMap_mono S rho hn hj)
  rw [hst, upTo_state_cutMap S rho hn hv hj hirl] at hsubt
  have hout : Outage L K rho T b₀ b₁ :=
    S'.outage ha hroom ⟨hT0, hTb.le, by dsimp only [b₀, b₁]; linarith, le_rfl⟩
  have live := (correct V E rho hv.toStructuralValid).resolve_right (not_or.2 ⟨hv.unforged, hc⟩)
  refine ⟨E, rho, T, b₀, b₁, w, f, 0, by dsimp only [T]; linarith, S'.cleanAt, hout,
    ⟨hT0, by linarith, hb1, ⟨w, hwr T⟩, ⟨s, b₀, le_rfl, by linarith, hon s hfs.symm _,
      (S'.awake s b₀).trans (by simp)⟩, ⟨w, rho.horizon, hh.ge, le_rfl, hwr _⟩⟩,
    fun t => (hfa t).symm ▸ Finset.mem_singleton_self f,
    fun t => ⟨hon w hw.2.1 t, haw w hw.2.2 t⟩,
    ⟨q, (k : Time) * Δ, by dsimp only [T]; linarith, hon q hq.1 _, haw q hq.2 _, by
      rw [hsub]; simp⟩, fun g hg => by cases hg; exact hread,
    ⟨X, by rw [node _ _ hj₀]; exact hX, hXg, hXx⟩,
    ⟨ir + 1, rival S rho hn kf m, hcY, hirt.ge, by rw [hirt]; linarith,
      by rw [node _ _ hirl]; exact hY,
      ⟨kf, by simp [rival, blockOf_eq], by rw [hkey]; exact Equiv.apply_symm_apply _ _, by
        rw [shapeLeaders_role]
        change rho.sel (.proposer (rival S rho hn kf m).slot) = _
        rw [rival_slot]; exact hsel'⟩,
      fun Z hZ hZg => ?_⟩, ?_, fun v i hi g hg => ?_, ⟨fun v t h1 h2 h3 g hg => ?_, w, rho.horizon,
        hh.ge, le_rfl, hwr _⟩⟩
  · have hstart := compiled_starts rho hn hv ⟨hj₀, hon w hw.2.1 _⟩ Z hZ
    rw [node _ _ hj₀] at hZ
    rw [node _ _ hirl]
    refine ⟨hsubt hZ, ProtocolBlocks.genesis_child_conflicts hr rival_parent (hsubt hZ) hZg ?_⟩
    rw [rival_slot]
    have h1 : 4 * Δ * (Z.slot : Int) ≤ T := hstart.trans hct
    rw [hslot] at hTm
    have h2 : (4 * Δ) * (Z.slot : Time) < (4 * Δ) * (m : Time) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_left h2 (by linarith)
  · exact S'.late (compiled_leadersSend (K := K) (Obligations.sleepyNumbers S A))
      (Nat.succ_pos m) (by simp) rfl hb1
      (by rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith) hw
  · cases hg
    exact read_final_nil hv hi.1 hi.2 hsig (hatt v i)
  · cases hg
    exact (live.persists .confirmed rfl T b₀ b₁ hout w (hwr T) t h1 h2 v h3).subset hread

/-- **In a Goldilocks outage an honest node holds a block of the faulty leader that conflicts with
the block of a stable transaction, and every ready node still reads the transaction after
recovery.** -/
theorem goldilocks_rivalOutage (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V] (h5 : Fintype.card V = 5)
    {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (w f : V) (x : Tx),
      (k : Time) * Δ ≤ T ∧ RivalOutage (goldilocksLeaders S) (goldilocksAdvert A)
        (goldilocksHost S (pubOf E) (by change 1 ≤ Fintype.card V; omega)) Δ rho T b₀ b₁ w f x := by
  have : S.Stock := ⟨hq⟩
  have hn : 1 ≤ Fintype.card V := by omega
  exact of_compiled_led S (p := fun F L N => SleepyCorrect L (goldilocksAdvert A) →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V) (x : Tx), (k : Time) * Δ ≤ T ∧
      RivalOutage L (goldilocksAdvert A) (N (pubOf E) hn) Δ rho T b₀ b₁ w f x)
    (fun correct => compiled_rival A h5 hn correct hΔ k)
    (Obligations.Growing.goldilocks_sleepyCorrect S (Obligations.sleepyNumbers S A))

end Consensus.Goldilocks
end
