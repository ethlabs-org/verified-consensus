module
public import ConsensusLean.Proofs.RegimesRealizable.Main
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! # An honest node holds a conflicting block in the outage, and the stable ledger survives

`goldilocks_rivalOutage` and `epbs_rivalOutage`, with five validators, at every message delay above
1 and with the outage as late as wished. The validator `f` is faulty.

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
validator, and one honest validator sleeps throughout. `f` leads the slot before the outage and
sends nothing in it. Exactly when the outage starts, only `w` gets the block of `f` for that slot,
an empty block on genesis. `f` signs nothing else. Three of five validators vote, which is no
quorum.

**What the theorem does not say:**

* Nobody is shown to vote for the block of `f`, and neither the head of `w` nor any read of `w` is
  shown to change in the outage. So this is not the strongest attack.
* No other honest node is shown to get the block.
* The theorem does not show that `x` would be lost without the protection.
* As in `Proofs/RegimesRealizable/LateOutage`, transactions reach every awake node at once, and an
  honest message is late, not lost for good.

The construction is shared (`exists_rivalOutage`). `RivalFacts` lists what it uses of a protocol: a
read transaction is in a held block, nothing is final with two silent validators, and a node takes
the block of `f`. -/

namespace Consensus.Outages
open Model Blocks Goldilocks Goldilocks.TableRule

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]

section Statement
variable {E : Env V}

/-- An outage in which the honest node `w` holds a block of the faulty leader `f` that conflicts
with every block, but genesis, that `w` held when it read `x` as stable. `carries X x` says
that the block `X` brings `x` into a read. -/
structure RivalOutage (L : Leaders F) (K : Advert) (N : Host F (pubOf E))
    (carries : N.A.Blk → Tx → Prop) (Δ : Time) (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V)
    (x : Tx) : Prop where
  clean : CleanAt Δ rho
  outage : Outage K rho T b₀ b₁
  active : OutageActive (delays rho K.params.catchUp) (delays rho K.params.recovery) T b₀ b₁
    rho.point
  faulty : ∀ t, f ∈ rho.point.faultyAt t
  awake : ∀ t, rho.point.HonestAt w t ∧ E.awake w t = true
  submitted : ∃ v t, t ≤ T ∧ rho.point.HonestAt v t ∧ E.awake v t = true ∧ x ∈ rho.submit v t
  stable : ∀ g, O.output .stable = some g → x ∈ (reads rho).readAt g w T
  /-- A block that `w` held then carries `x`. -/
  carried : ∃ X ∈ (nodeAt N rho w ((reads rho).endCut T)).fg.tree, X.root ≠ N.P.genesisRoot ∧
    carries X x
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
  notFinal : ∀ v i, HonestCut rho v i → ∀ g, O.output .final = some g →
    rho.readIdx g v i = []
  /-- Every ready node reads `x` from the recovery point on, and there is one. -/
  survives : (∀ v t, b₁ + delays rho K.params.recovery ≤ t → t ≤ rho.horizon →
      rho.point.Ready (delays rho K.params.catchUp) v t →
        ∀ g, O.output .available = some g → x ∈ (reads rho).readAt g v t) ∧
    ∃ v t, b₁ + delays rho K.params.recovery ≤ t ∧ t ≤ rho.horizon ∧
      rho.point.Ready (delays rho K.params.catchUp) v t

/-- The validators `f` and `s` sign nothing that anybody sees but `o`. -/
def SilentBut (rho : Model.Run F E) (f s : V) (o : (protoOf F E).Object) : Prop :=
  ∀ v i d u, d ∈ rho.ViewIdx v i → rho.signerOf d = some u → u = f ∨ u = s → d = o

end Statement

/-- What the run uses of a protocol whose nodes keep the store of Goldilocks. `obj E k m` is a block
of the key `k` for slot `m`, on genesis; `gs` and `gf` are the stable and the final output. -/
structure RivalFacts (L : Leaders F) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub)
    (hn : 1 ≤ Fintype.card V) (carries : ∀ E : Env V, (N (pubOf E) hn).A.Blk → Tx → Prop)
    (obj : ∀ E : Env V, Fin (Fintype.card V) → Slot → (protoOf F E).Object) (gs gf : O.Id) :
    Prop where
  role : ∀ pub m n, L.role pub n = L.role pub m → n = m
  auth : ∀ E k m, (obj E k m).auth = .signed k (L.role (pubOf E) m)
  leaf : ∀ E k m, (obj E k m).carried = []
  /-- What a node reads as stable is carried by a block that it holds. -/
  held : ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ∀ v i, HonestCut rho v i →
    ∀ x ∈ rho.readIdx gs v i, ∃ X ∈ (nodeAt (N (pubOf E) hn) rho v i).fg.tree,
      X.root ≠ (N (pubOf E) hn).P.genesisRoot ∧ carries E X x
  /-- With two silent validators nothing is final. -/
  final : ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → ∀ f s, f ≠ s → ∀ m,
    SilentBut rho f s (obj E (rho.ownKey f) m) → ∀ v i, HonestCut rho v i → rho.readIdx gf v i = []
  /-- A node that receives the block of `f` holds it from then on, and it conflicts with every
  block, but genesis, that the node held before slot `m`. -/
  takes : ∀ {E : Env V} (rho : Model.Run F E), rho.ExecutionValid → Function.Injective rho.hash →
    ∀ f s, f ≠ s → ∀ m, 0 < m → SilentBut rho f s (obj E (rho.ownKey f) m) →
    rho.sel (L.role (pubOf E) m) = {rho.ownKey f} → ∀ v i t,
    rho.events[i]? = some (.deliver v (obj E (rho.ownKey f) m) t) →
    (L.grid (pubOf E)).slotTime m ≤ t →
    let tree := fun j => (nodeAt (N (pubOf E) hn) rho v j).fg.tree
    ∃ Y ∈ tree (i + 1), (rho.ownKey f).val = Y.proposer.val ∧ Y.slot = m ∧
      ∀ j ≤ i + 1, HonestCut rho v j → rho.cutTime j < (L.grid (pubOf E)).slotTime m →
        ∀ X ∈ tree j, X.root ≠ (N (pubOf E) hn).P.genesisRoot →
          X ∈ tree (i + 1) ∧ ¬ Goldilocks.Compatible (tree (i + 1)) X Y

variable {L : Leaders F} {K : Advert} {R : ∀ pub, (F pub).Role → Prop}
  {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
  {hn : 1 ≤ Fintype.card V} {carries : ∀ E : Env V, (N (pubOf E) hn).A.Blk → Tx → Prop}
  {obj : ∀ E : Env V, Fin (Fintype.card V) → Slot → (protoOf F E).Object} {gs ga gf : O.Id}

/-- **The run**, at every delay above 1 and armed as late as wished. -/
theorem exists_rivalOutage (facts : RivalFacts L N hn carries obj gs gf)
    (ha : K.params.Admissible) (hroom : K.params.Room (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    (live : LiveOn L K R V [1])
    (correct : ∀ {E : Env V} (rho : Model.Run F E), rho.StructuralValid →
      (∃ Q, SleepyRun L K rho Q (Outage K rho)) ∨ rho.Forgery ∨ rho.HashCollision)
    (send : LeadersSend L K V) (lead : ∀ E : Env V, CanLead L R (pubOf E))
    (hgs : O.output .stable = some gs) (hga : O.output .available = some ga)
    (hgf : O.output .final = some gf) {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V) (x : Tx), (k : Time) * Δ ≤ T ∧
      RivalOutage L K (N (pubOf E) hn) (carries E) Δ rho T b₀ b₁ w f x := by
  classical
  have hΔ0 := zero_lt_one.trans hΔ
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨f, s, q, w, C, hq, hfs, hw, scene⟩ := exists_scene (L := L) h4 hΔ lead
  have nn : ∀ m : Nat, 0 ≤ (m : Time) * Δ := fun m => mul_nonneg (Int.natCast_nonneg m) hΔ0.le
  let T : Time := (k : Time) * Δ + Δ + (K.params.latency .stable i : Time) * Δ
  have hT : 0 ≤ T + (K.params.lag : Time) * Δ := by
    have := nn k; have := nn (K.params.latency .stable i); have := nn K.params.lag
    dsimp only [T]; linarith
  let E : Env V := ⟨Δ, hΔ0, Shape.asleepAlways s⟩
  obtain ⟨m, hm⟩ := exists_slot (L.grid (pubOf E)) hT
  let b₀ := (L.grid (pubOf E)).slotTime (m + 1)
  let b₁ := b₀ + (K.params.budget : Time) * Δ
  have hmb : (L.grid (pubOf E)).slotTime m < b₀ := by
    have := (L.grid (pubOf E)).slotLen_pos
    dsimp only [b₀, TimeGrid.slotTime]; push_cast; linarith
  obtain ⟨base, S', hp, hsel⟩ := scene (fun _ => {f}) monotone_const (fun _ => Finset.Subset.refl _)
    (b₁ + (K.params.recovery : Time) * Δ)
    (fun v t => if v = q ∧ t = (k : Time) * Δ then [0] else [])
    (by have := nn K.params.budget; have := nn K.params.recovery; have := nn K.params.lag
        dsimp only [b₁]; linarith)
    {m} (fun k t v => if t = b₀ ∧ v = w then [obj E k m] else [])
    (fun m' hm' n h => by obtain rfl := hm'; exact facts.role _ _ _ h)
    (fun k t v o ho => by
      split_ifs at ho
      · obtain rfl := List.mem_singleton.1 ho
        refine ⟨Finset.mem_singleton_self f, m, rfl, fun d hd => ?_⟩
        rcases hd.cases with rfl | ⟨c, hc, -⟩
        · exact facts.auth E k m
        · rw [facts.leaf] at hc; cases hc
      · cases ho)
  set kf := base.key.symm f
  let inj : Time → V → List (protoOf F E).Object := fun t v =>
    if t = b₀ ∧ v = w then [obj E kf m] else []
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
    fun h h' => ((sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_mono
      _ _ h h'
  -- the stable read
  have hread : 0 ∈ (reads rho).readAt gs w T := by
    refine S'.live ha hroom live (fun _ h => by cases h) (cap := .stable)
      (by decide) hgs i (t := (k : Time) * Δ)
      ⟨q, _, l1, le_rfl, ?_, haw q hq.2 _, ?_⟩ l1 le_rfl (by linarith) ?_
      (.inl (by rw [show base.faultyAt = _ from congrArg EnvPoint.faultyAt hp]; simp))
      (fun t ht v => ite_eq_right fun h => by linarith [h.1]) ?_ ?_
    · rw [hp]; exact fun h => hq.1 (Finset.mem_singleton.1 h)
    · rw [hp]; simp
    · rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith
    · rintro n rfl; exact hTm
    · rw [← Run.blackout_point (b₀ := b₀) (b₁ := b₁) (inj := inj)]; exact hwr T
  let j₀ := (reads rho).endCut T
  have hj₀ : j₀ ≤ rho.events.length := Nat.findGreatest_le _
  have hct : rho.cutTime j₀ ≤ T :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ T) (Nat.zero_le _) hT0
  have hcT : HonestCut rho w j₀ := ⟨hj₀, hon w hw.2.1 _⟩
  -- the faulty block
  obtain ⟨ir, hir⟩ := Run.blackout_injected (b₀ := b₀) (b₁ := b₁) S'.injects (v := w) (t := b₀)
    (o := obj E kf m) (by linarith)
    (by rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith)
    (fun h => hw.2.1 (Finset.mem_singleton.1 (S'.faulty _ h))) (haw w hw.2.2 _) (by
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact List.mem_singleton_self _)
  replace hir : rho.events[ir]? = some (.deliver w (obj E kf m) b₀) := hir
  have hirl : ir < rho.events.length := (List.getElem?_eq_some_iff.1 hir).1
  have hirt : rho.cutTime (ir + 1) = b₀ := by
    unfold Run.cutTime; simp only [hir, Event.time]
  have hown : rho.ownKey f = kf := by unfold Run.ownKey; rw [hkey]
  have hsel' : rho.sel (L.role (pubOf E) m) = {rho.ownKey f} :=
    (congrFun (Run.withEvents_sel _ _) _).trans ((hsel m rfl).trans (by rw [hown]))
  have silent : SilentBut rho f s (obj E (rho.ownKey f) m) := by
    intro v i d u hview hsig hu
    rcases Run.blackout_origin S'.injects hview hsig with
      ⟨t, j, hse, -⟩ | ⟨t, v', p, hp', hc'⟩
    · exfalso
      obtain ⟨e, he, hnode, htime⟩ := hse.exists_event
      have hmem := List.mem_of_getElem? he
      rcases hu with rfl | rfl
      · refine hv.honest_only e hmem ?_
        change _ ∈ rho.point.faultyAt _
        rw [hfa, hnode]; exact Finset.mem_singleton_self _
      · have : E.awake u t = true := by
          rcases hse with h' | ⟨o, h'⟩
          · exact hv.tick_awake _ _ (List.mem_of_getElem? h')
          · exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h')
        rw [S'.awake] at this
        simp at this
    · split_ifs at hp'
      · obtain rfl := List.mem_singleton.1 hp'
        rcases hc'.cases with h | ⟨c, hc, -⟩
        · rw [h, hown]
        · rw [facts.leaf] at hc; cases hc
      · cases hp'
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [TimeGrid.slotTime] at hTm; linarith
    · exact h
  have hhash : Function.Injective rho.hash := by
    simp only [rho, Run.withEvents_eq]
    exact S'.hash
  obtain ⟨Y, hY, hYf, hYm, hYc⟩ := facts.takes rho hv hhash f s hfs m hm0 silent hsel' w ir b₀
    (by rw [hown]; exact hir) hmb.le
  have hcY : HonestCut rho w (ir + 1) := ⟨hirl, hon w hw.2.1 _⟩
  have hj : j₀ ≤ ir + 1 := by
    by_contra h
    have := mono (not_le.1 h).le hj₀
    linarith
  have hout : Outage K rho T b₀ b₁ :=
    S'.outage ha hroom ⟨hT0, hTb.le, by dsimp only [b₀, b₁]; linarith, le_rfl⟩
  obtain ⟨_, safe⟩ := (correct rho hv.toStructuralValid).resolve_right (not_or.2 ⟨hv.unforged, hc⟩)
  refine ⟨E, rho, T, b₀, b₁, w, f, 0, by dsimp only [T]; linarith, S'.cleanAt, hout,
    ⟨hT0, by linarith, hb1, ⟨w, hwr T⟩, ⟨s, b₀, le_rfl, by linarith, hon s hfs.symm _,
      (S'.awake s b₀).trans (by simp)⟩, ⟨w, rho.horizon, hh.ge, le_rfl, hwr _⟩⟩,
    fun t => (hfa t).symm ▸ Finset.mem_singleton_self f,
    fun t => ⟨hon w hw.2.1 t, haw w hw.2.2 t⟩,
    ⟨q, (k : Time) * Δ, by dsimp only [T]; linarith, hon q hq.1 _, haw q hq.2 _, by
      rw [hsub]; simp⟩, fun g hg => by cases hgs.symm.trans hg; exact hread,
    facts.held rho hv w j₀ hcT 0 hread,
    ⟨ir + 1, Y, hcY, hirt.ge, by rw [hirt]; linarith, hY,
      ⟨rho.ownKey f, hYf, rho.key.apply_symm_apply f, by rw [hYm]; exact hsel'⟩,
      hYc j₀ hj hcT (hct.trans_lt hTm)⟩, ?_, fun v i hi g hg => ?_,
    ⟨fun v t h1 h2 h3 g hg => ?_, w, rho.horizon, hh.ge, le_rfl, hwr _⟩⟩
  · exact S'.late send (Nat.succ_pos m) (by simp) rfl hb1
      (by rw [show base.horizon = _ from congrArg EnvPoint.horizon hp]; linarith) hw
  · cases hgf.symm.trans hg
    exact facts.final rho hv f s hfs m silent v i hi
  · cases hga.symm.trans hg
    have h := safe.persists gs hgs T b₀ b₁ hout w (hwr T) t h1 h2 v h3
    rw [hga] at h
    exact h.subset hread

end Consensus.Outages
end
