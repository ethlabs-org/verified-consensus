module
public import ConsensusLeanLayers.Optimistic.NodesOutput
public import ConsensusLeanLayers.Slots.TodayRunCount
public import ConsensusLeanLayers.Slots.TodayRunReads
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic

public section

/-! # Both nodes confirm the same block early

With optimistic confirmation on, a node checks after each message whether it can confirm a block of
the current slot, and then writes a fast lock on it (`locks_check`). Both sides pick the deepest
block that three quarters of the committee back and that no live lock is against (`pick_same`).
Here depth counts all blocks below, and today only those down to the root. That differs by the same
number for every block (`depth_eq`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation
open Chain Framed

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} [Ordered S rho hn]
  {c Y η : Time} {n : NodeState (goldilocksNode (par E S hn))} {T : Nat} {t : Time}

section Depth

variable {Φ : TFrame E S hn} {K : Known (Name S rho hn)}

/-- The blocks below a block of the frame: those down to the root, and those below the root. -/
theorem depth_eq (hs : Sees S rho hn Φ K) (hfin : ∀ b : Name S rho hn, {a | a ≤ b}.Finite)
    {B : TBlock E S hn} (hB : B ∈ Φ.tree) :
    {A : Name S rho hn | A ≤ ⟨B.root⟩}.ncard = AC.depth Φ B + {A | A < K.root}.ncard := by
  have hBr := (hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩
  have e : {A : Name S rho hn | A ≤ ⟨B.root⟩} =
      (fun A : TBlock E S hn => (⟨A.root⟩ : Name S rho hn)) '' {A | Φ.Anc A B} ∪
        {A | A < K.root} := by
    ext a
    constructor
    · intro ha
      rcases hs.total _ hBr.1 _ hBr.2 a ha with h | h
      · obtain ⟨A, hA, e⟩ := hs.below hB h ha
        obtain rfl : (⟨A.root⟩ : Name S rho hn) = a := Name.ext e
        exact .inl ⟨A, (hs.le A hA B hB).1 ha, rfl⟩
      · rcases h.lt_or_eq with h | rfl
        · exact .inr h
        · obtain ⟨A, hA, e⟩ := hs.below hB le_rfl ha
          have e : (⟨A.root⟩ : Name S rho hn) = K.root := Name.ext e
          exact .inl ⟨A, (hs.le A hA B hB).1 (e ▸ ha), e⟩
    · rintro (⟨A, hA, rfl⟩ | h)
      · exact (hs.le A (AC.mem_of_anc hA hB) B hB).2 hA
      · exact (le_of_lt h).trans hBr.2
  have hsub : ((fun A : TBlock E S hn => (⟨A.root⟩ : Name S rho hn)) '' {A | Φ.Anc A B}).Finite :=
    (hfin ⟨B.root⟩).subset (e ▸ Set.subset_union_left)
  have hlow : {A : Name S rho hn | A < K.root}.Finite :=
    (hfin K.root).subset fun a (h : a < K.root) => le_of_lt h
  rw [e, Set.ncard_union_eq ?_ hsub hlow, Set.InjOn.ncard_image]
  · rfl
  · intro A hA A' hA' e
    exact hs.ok.coherent.1 (AC.mem_of_anc hA hB) (AC.mem_of_anc hA' hB) (congrArg Name.root e)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨A, hA, rfl⟩ h
    exact ((hs.chains ⟨A.root⟩).2 ⟨A, AC.mem_of_anc hA hB, rfl⟩).2.not_gt h

/-- **The deepest block is the same**, if both sides look among the same blocks. -/
theorem deepest_iff (hs : Sees S rho hn Φ K) (hfin : ∀ b : Name S rho hn, {a | a ≤ b}.Finite)
    {P : Set (Name S rho hn)} {Q : Set (TBlock E S hn)} (hQ : Q ⊆ Φ.tree)
    (hPQ : ∀ C, C ∈ P ↔ ∃ B ∈ Q, (⟨B.root⟩ : Name S rho hn) = C) (C : Name S rho hn) :
    Optimistic.Deepest Name.root P C ↔ ∃ B, AC.deepest Φ Q = some B ∧ ⟨B.root⟩ = C := by
  constructor
  · rintro ⟨hC, hmax⟩
    obtain ⟨B, hB, rfl⟩ := (hPQ C).1 hC
    obtain ⟨D, hD⟩ := AC.exists_deepest hs.ok hQ ⟨B, hB⟩
    refine ⟨D, hD, by_contra fun hne => ?_⟩
    obtain ⟨hDQ, hD⟩ := AC.deepest_mem hD
    have h1 := hmax _ ((hPQ _).2 ⟨D, hDQ, rfl⟩) hne
    have h2 := hD B hB fun e => hne (e ▸ rfl)
    rw [depth_eq hs hfin (hQ hDQ), depth_eq hs hfin (hQ hB)] at h1
    change _ ∨ _ ∧ B.root < D.root at h1
    omega
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hBQ, hmax⟩ := AC.deepest_mem hB
    refine ⟨(hPQ _).2 ⟨B, hBQ, rfl⟩, fun D hD hne => ?_⟩
    obtain ⟨D, hDQ, rfl⟩ := (hPQ D).1 hD
    have h2 := hmax D hDQ fun e => hne (e ▸ rfl)
    rw [depth_eq hs hfin (hQ hDQ), depth_eq hs hfin (hQ hBQ)]
    change _ ∨ _ ∧ B.root < D.root
    omega

end Depth

section Check

section On

variable {m : TodayCalls.State (protocol S rho hn c Y η true)} {j : Nat}

theorem LocksIn.any {A : AC.ACState (par E S hn).n} {i i' : Nat} (h : LocksIn rho true i A) :
    LocksIn rho true i' A :=
  ⟨nofun, h.expiry, nofun, h.chain⟩

/-- **Both nodes confirm the same block early**, if any. -/
theorem pick_same (ho : S.optimistic = true) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hT : (T - 1) / 4 = j + 1) (h : SameLocks c Y η n T m) {i : Nat}
    (hin : LocksIn rho true i n.ac) (ht : (par E S hn).slot t = j + 1)
    (hj : AC.joined (par E S hn) n.ac t)
    (hlt : t < (par E S hn).ts (j + 1 : Nat) + 2 * (par E S hn).Δ)
    (hfin : ∀ b : Name S rho hn, {a | a ≤ b}.Finite) {L : Look V (Name S rho hn)}
    (hb : ∀ B ∈ n.fg.toFrame.tree, ∀ x, x ∈ backers L (⟨B.root⟩ : Name S rho hn) ↔
      rho.ownKey x ∈ AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B)
    (hres : ∀ x X, (x, X) ∈ L.resolved → X ∈ m.known.chains) {C : Finset V}
    (hC : (par E S hn).committeeSize = C.card) (hpos : 0 < C.card)
    (hm : ∀ x X, (x, X) ∈ L.resolved → x ∈ C) :
    Optimistic.pick (fun _ A => A.ncard) (fun _ => ↑C) Name.root m.locks m.limits (j + 1) L =
      (AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t).map (⟨·.root⟩) := by
  classical
  have hcard {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
      (backers L (⟨B.root⟩ : Name S rho hn) ∩ ↑C).ncard =
        (AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B).ncard := by
    rw [← ncard_keys (rho := rho)]
    refine congrArg Set.ncard (Set.ext fun i => ?_)
    have e : rho.ownKey (rho.key i) = i := rho.key.symm_apply_apply i
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      exact (hb B hB x).1 hx
    · intro hi
      have hx := (hb B hB (rho.key i)).2 (e.symm ▸ hi)
      obtain ⟨X, hX, -⟩ := id hx
      exact ⟨rho.key i, ⟨hx, hm _ X hX⟩, e⟩
  have hPQ (D : Name S rho hn) :
      D ∈ Optimistic.may (fun _ A => A.ncard) (fun _ => ↑C) m.locks m.limits (j + 1) L ↔
        ∃ B ∈ {B | B ∈ n.fg.toFrame.tree ∧ 3 * (par E S hn).committeeSize ≤
          4 * (AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B).ncard ∧
            ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B},
              (⟨B.root⟩ : Name S rho hn) = D := by
    have key {B : TBlock E S hn} (hB : B ∈ n.fg.toFrame.tree) :
        ThreeQuarters (fun _ A => A.ncard) (fun _ => ↑C) (j + 1) L (⟨B.root⟩ : Name S rho hn) ↔
          3 * (par E S hn).committeeSize ≤
            4 * (AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B).ncard := by
      unfold ThreeQuarters
      dsimp only
      rw [hcard hB, Set.ncard_coe_finset, ← hC]
    unfold Optimistic.may
    rw [live_eq]
    constructor
    · rintro ⟨hr, h3, hf⟩
      obtain ⟨x, ⟨X, hX, hDX⟩, -⟩ : (backers L D ∩ (↑C : Set V)).Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero fun h => ?_
        change 3 * (↑C : Set V).ncard ≤ 4 * (backers L D ∩ ↑C).ncard at h3
        rw [Set.ncard_coe_finset] at h3
        omega
      obtain ⟨B, hB, e⟩ := (hs.chains D).1 ⟨hs.down _ (hres x X hX) _ hDX, hr⟩
      obtain rfl : (⟨B.root⟩ : Name S rho hn) = D := Name.ext e
      exact ⟨B, ⟨hB, (key hB).1 h3, (fits_iff hs hT h hin.any ht rfl hB).1 hf⟩, rfl⟩
    · rintro ⟨B, ⟨hB, h3, hf⟩, rfl⟩
      exact ⟨((hs.chains _).2 ⟨B, hB, rfl⟩).2, (key hB).2 h3,
        (fits_iff hs hT h hin.any ht rfl hB).2 hf⟩
  have hd := deepest_iff hs hfin (fun _ h => h.1) hPQ
  have hsel : AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t = AC.deepest n.fg.toFrame
      {B | B ∈ n.fg.toFrame.tree ∧ 3 * (par E S hn).committeeSize ≤
        4 * (AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B).ncard ∧
          ¬ AC.conflictsWithLock (par E S hn) n.ac.locks n.fg.toFrame t B} := by
    unfold AC.optimisticSelect
    dsimp only
    rw [ht, ite_eq_right]
    rintro (h | h | h | h)
    · exact h hj
    · exact absurd h (Nat.succ_ne_zero j)
    · exact absurd hlt h.not_gt
    · exact absurd (ho.symm.trans h) nofun
  rw [hsel]
  unfold Optimistic.pick
  split_ifs with hex
  · obtain ⟨B, hB, e⟩ := (hd _).1 hex.choose_spec
    rw [hB]
    exact congrArg some e.symm
  · cases hB : AC.deepest n.fg.toFrame _ with
    | none => rfl
    | some B => exact absurd ⟨_, (hd _).2 ⟨B, hB, rfl⟩⟩ hex

omit [DecidableEq V] in
theorem optConf_saved (A : AC.ACState (par E S hn).n) (Φ : TFrame E S hn) (t : Time) :
    (AC.optimisticConfirmation (par E S hn) A Φ t).saved = A.saved := by
  rw [AC.optimisticConfirmation_state]

omit [DecidableEq V] in
/-- The locks of today's node once it has confirmed `B` early. -/
theorem optConf_locks {A : AC.ACState (par E S hn).n} {Φ : TFrame E S hn} {B : TBlock E S hn}
    (h : AC.optimisticSelect (par E S hn) A Φ t = some B) :
    (AC.optimisticConfirmation (par E S hn) A Φ t).locks = AC.liveLocks (par E S hn) (A.locks ∪
      {⟨B.root, (par E S hn).slot t, true, AC.fastExpiry (par E S hn) A.locks Φ t
        ((par E S hn).slot t)⟩}) Φ t := by
  refine (AC.optimisticConfirmation_locks_of_some h).trans ?_
  unfold AC.addLocks
  refine congrArg (fun L => AC.liveLocks _ (A.locks ∪ L) _ _) (Set.ext fun l => ?_)
  exact ⟨fun ⟨p, hp, hl⟩ => by cases hp; exact hl, fun hl => ⟨_, rfl, hl⟩⟩

/-- **What is known of today's locks stays true** when a node checks whether it can confirm a block
early. -/
theorem LocksIn.check {on : Bool} (ho : S.optimistic = on) {Φ : TFrame E S hn}
    {K : Known (Name S rho hn)} (hs : Sees S rho hn Φ K) {A : AC.ACState (par E S hn).n} {i : Nat}
    (h : LocksIn rho on i A) (t : Time) :
    LocksIn rho on i (AC.optimisticConfirmation (par E S hn) A Φ t) := by
  cases on with
  | false => rwa [optimistic_off ho]
  | true =>
    cases hsel : AC.optimisticSelect (par E S hn) A Φ t with
    | none =>
      have hAl := AC.optimisticConfirmation_locks_of_none hsel
      exact ⟨nofun, hAl.symm ▸ h.expiry, nofun, hAl.symm ▸ h.chain⟩
    | some B =>
      refine h.added hs ?_ ?_ (optConf_locks hsel) le_rfl nofun nofun nofun
      · rintro _ rfl
        exact ⟨AC.fastExpiry_le .., B, AC.optimisticSelect_mem_tree hsel, rfl,
          AC.optimisticSelect_not_conflicts hsel⟩
      · rintro _ rfl _ rfl
        exact .inl le_rfl

/-- **Both nodes keep the same locks when they check** whether they can confirm a block early. -/
theorem locks_check (ho : S.optimistic = true) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hT : (T - 1) / 4 = j + 1) (h : SameLocks c Y η n T m) {i : Nat}
    (hin : LocksIn rho true i n.ac) (ht : (par E S hn).slot t = j + 1)
    (hj : AC.joined (par E S hn) n.ac t)
    (hlt : t < (par E S hn).ts (j + 1 : Nat) + 2 * (par E S hn).Δ)
    (hfin : ∀ b : Name S rho hn, {a | a ≤ b}.Finite) {L : Look V (Name S rho hn)}
    (hb : ∀ B ∈ n.fg.toFrame.tree, ∀ x, x ∈ backers L (⟨B.root⟩ : Name S rho hn) ↔
      rho.ownKey x ∈ AC.optimisticVoters (par E S hn) n.ac n.fg.toFrame (j + 1) B)
    (hres : ∀ x X, (x, X) ∈ L.resolved → X ∈ m.known.chains) {C : Finset V}
    (hC : (par E S hn).committeeSize = C.card) (hpos : 0 < C.card)
    (hm : ∀ x X, (x, X) ∈ L.resolved → x ∈ C) :
    let A' := AC.optimisticConfirmation (par E S hn) n.ac n.fg.toFrame t
    let l : Node.LockState (Name S rho hn) := Optimistic.check (addsUp S.k S.c)
      (fun _ A => A.ncard) (fun _ => ↑C) Name.root m.locks m.limits (j + 1) L
    let m' : TodayCalls.State (protocol S rho hn c Y η true) := { m with locks := l }
    SameLocks c Y η { n with ac := A' } T m' := by
  classical
  intro A' l m'
  have hpick := pick_same ho hs hT h hin ht hj hlt hfin hb hres hC hpos hm
  have hsaved : A'.saved = n.ac.saved := optConf_saved ..
  cases hsel : AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t with
  | none =>
    have hAl : A'.locks = n.ac.locks := AC.optimisticConfirmation_locks_of_none hsel
    have hm' : m' = m := by
      change { m with locks := Optimistic.check _ _ _ _ _ _ _ _ } = m
      unfold Optimistic.check
      rw [hpick, hsel]
      rfl
    rw [hm']
    refine ⟨?_, ?_, h.passed, ?_⟩
    · exact fun i L h1 h2 h3 => (h.fast i L h1 h2 h3).trans (by rw [hAl])
    · intro i x D h1 h2 h3
      change _ ↔ ∃ D', _ ∧ _ ∈ A'.locks
      rw [hAl]
      exact h.slow i x D h1 h2 h3
    · intro i hi
      change _ = (A'.saved i).map _
      rw [hsaved]
      exact h.results i hi
  | some B =>
    have hB := AC.optimisticSelect_mem_tree hsel
    have hBc := (hs.chains ⟨B.root⟩).2 ⟨B, hB, rfl⟩
    let e := AC.fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t (j + 1)
    let new : Chain.Lock (Name S rho hn) := ⟨"fast", ⟨B.root⟩, e⟩
    have hAl : A'.locks = AC.liveLocks (par E S hn)
        (n.ac.locks ∪ {⟨B.root, j + 1, true, e⟩}) n.fg.toFrame t := by
      have := optConf_locks hsel
      rwa [ht] at this
    have hm' : Node.LockState.locks m'.locks = (fun x => (x.1, m.limits.pull x.2 x.2)) ''
        ({x ∈ Node.LockState.locks m.locks | j < x.2.last} ∪ {(j + 1, new)}) := by
      change Node.LockState.locks (Optimistic.check _ _ _ _ _ _ _ _) = _
      unfold Optimistic.check
      rw [hpick, hsel, Set.image_union, Set.image_singleton]
      dsimp only [Option.map_some]
      rw [live_eq, expiry_eq hs hT h ht (j + 1)]
      rfl
    have hr' : Node.LockState.results m'.locks = Node.LockState.results m.locks := by
      change Node.LockState.results (Optimistic.check _ _ _ _ _ _ _ _) = _
      unfold Optimistic.check
      rw [hpick, hsel]
      rfl
    have hle : j + 1 ≤ e := (AC.le_fastExpiry (par E S hn) n.ac.locks n.fg.toFrame t (j + 1)
      hin.expiry ht.ge).trans' (by omega)
    have h₁ : SameLocks (on := true) c Y η
        { n with ac := { A' with locks := n.ac.locks ∪ {⟨B.root, j + 1, true, e⟩} } } T
        { m with locks := ⟨Node.LockState.results m.locks,
          {x ∈ Node.LockState.locks m.locks | j < x.2.last} ∪ {(j + 1, new)}⟩ } := by
      refine ⟨fun i L hr hl hk => ?_, fun i x D hD hr hl => ?_, fun i L hL => ?_, fun i hi => ?_⟩
      · refine or_congr ((and_iff_left (show j < L.last by omega)).trans (h.fast i L hr hl hk)) ?_
        constructor
        · intro hL
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hL
          rfl
        · intro hL
          obtain ⟨e₁, rfl, -, e₂⟩ := AC.Lock.mk.inj hL
          obtain ⟨k, ⟨b⟩, x⟩ := L
          obtain rfl : k = "fast" := hk
          obtain rfl : b = B.root := e₁
          obtain rfl : x = e := e₂
          rfl
      · constructor
        · rintro ⟨L, ⟨hL, -⟩ | hL, hk, rfl, hDL⟩
          · obtain ⟨D', h1, h2⟩ := (h.slow i L.last D hD hr hl).1 ⟨L, hL, hk, rfl, hDL⟩
            exact ⟨D', h1, .inl h2⟩
          · obtain ⟨-, rfl⟩ := Prod.mk.inj hL
            exact absurd (show "fast" = "slow" from hk) (by decide)
        · rintro ⟨D', hD', h2 | h2⟩
          · obtain ⟨L, hL, h3, h4, h5⟩ := (h.slow i x D hD hr hl).2 ⟨D', hD', h2⟩
            exact ⟨L, .inl ⟨hL, show j < L.last by omega⟩, h3, h4, h5⟩
          · cases (AC.Lock.mk.inj h2).2.2.1
      · rcases hL with ⟨hL, -⟩ | hL
        · exact h.passed i L hL
        · obtain ⟨-, rfl⟩ := Prod.mk.inj hL
          exact ⟨.inl rfl, hBc.1⟩
      · change _ = (A'.saved i).map _
        rw [hsaved]
        exact h.results i hi
    have hg := movesTo_viable hs
    refine h₁.moved hs (fun _ => hg) (mv := fun _ L => m.limits.pull L L) rfl
      (fun i L' => ?_) (fun l' => ?_) (fun _ _ => rfl) (fun _ L₀ hr => ⟨ite_eq_left hr,
        fun B hB e => pull_block hs hg (fun _ _ h => h) hB e fun A hA hAB => iff_of_true (.inr hA)
          (.inr (e ▸ (hs.le A hA.1 B hB).2 hAB))⟩) (fun _ L₀ hr => pull_passed _ hr)
        (fun i hi => ?_)
    · rw [hT, hm']
      constructor
      · rintro ⟨⟨i, L⟩, hL, e'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        refine ⟨L, hL, ?_, rfl⟩
        rcases hL with ⟨-, hL⟩ | hL
        · exact hL
        · obtain ⟨-, rfl⟩ := Prod.mk.inj hL
          exact hle
      · rintro ⟨L, hL, -, rfl⟩
        exact ⟨(i, L), hL, rfl⟩
    · change l' ∈ A'.locks ↔ _
      rw [hAl, hT, ← ht]
      exact Iff.rfl
    · rw [hr']
      exact h₁.results i hi

end On

variable {on : Bool} {m : TodayCalls.State (protocol S rho hn c Y η on)}

/-- **Both nodes keep the same locks when they check whether they can confirm a block early**, with
either setting of the switch, and at any time. -/
theorem check_same (hc : Faithful S rho on) (h0 : 0 ≤ t) (hw : Within E T t)
    (hk : SameKnown n m.known) (hm : SameTimes c Y η n m) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hh : AC.joined (par E S hn) n.ac t → Holds S rho hn n T)
    (hp : ∀ σ, ∀ v ∈ n.ac.pool σ, rho.key v.val ∈ (today S rho c Y η).committee σ)
    (hC : ∀ σ, (par E S hn).committeeSize = ((today S rho c Y η).committee σ).card)
    (h : SameLocks c Y η n T m) {i : Nat} (hin : LocksIn rho on i n.ac) :
    SameLocks c Y η { n with ac := AC.optimisticConfirmation (par E S hn) n.ac n.fg.toFrame t } T
      (m.confirm T) := by
  classical
  cases on with
  | false =>
    rw [optimistic_off hc.optimistic]
    have : m.confirm T = m := by
      unfold TodayCalls.State.confirm
      rfl
    rwa [this]
  | true =>
    have hsl : (par E S hn).slot t = (T - 1) / 4 := hw.slot h0
    let l : Node.LockState (Name S rho hn) := Optimistic.check (addsUp S.k S.c)
      (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) Name.root m.locks m.limits
        (T / 4) (m.had (T / 4) (T % 4) T)
    have hconf : m.confirm T =
        if (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T then { m with locks := l } else m := rfl
    by_cases hgo : (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T
    · obtain ⟨hd, hJ⟩ := id hgo
      obtain ⟨j, hj⟩ : ∃ j, T / 4 = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
        have := hJ.1
        omega)
      have ht : (par E S hn).slot t = j + 1 := by omega
      have hjoin := (joined_iff hm ht hj).1 hJ
      obtain ⟨d, rfl⟩ : ∃ d, T = 4 * (j + 1) + d := ⟨T % 4, by omega⟩
      have hd' : (4 * (j + 1) + d) % 4 = d := by omega
      have hsince : m.since < 4 * (j + 1) + d := by
        have := hJ.2
        omega
      rw [hconf, ite_eq_left hgo]
      dsimp only [l]
      rw [hj, hd']
      have hcard := hC (j + 1)
      refine locks_check hc.optimistic hs (by omega) h hin ht hjoin ?_ ?_
        (fun B hB x => backers_iff (hh hjoin) hk hm hsince hs.le hB x) (fun x X hX => hX.2.1.1)
          hcard ?_ fun x X hX => ?_
      · have h1 := hw.2.trans_le (time_le (show 4 * (j + 1) + d ≤ 4 * (j + 1) + 2 by omega))
        have h2 := ts_eq (S := S) (hn := hn) (E := E) (j + 1) 2
        exact h1.trans_eq h2.symm
      · have hv := textValid (hn := hn) hc
        exact hv.finite
      · have : 0 < S.vote.committeeSize (pubOf E) := S.committeeSize_pos (pubOf E) hn
        change S.vote.committeeSize (pubOf E) = _ at hcard
        omega
      · have := members_had (hh hjoin) hm hX
        rw [← rho.key.apply_symm_apply x]
        exact hp _ _ this
    · rw [hconf, ite_eq_right hgo]
      have hsel : AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t = none := by
        by_contra hne
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hne
        have h1 := AC.optimisticSelect_joined hB
        have h2 := AC.optimisticSelect_time_lt hB
        have h3 : (par E S hn).slot t ≠ 0 := fun e => by
          unfold AC.optimisticSelect at hB
          dsimp only at hB
          rw [ite_eq_left (.inr (.inl e))] at hB
          cases hB
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h3
        have h4 := ts_eq (S := S) (hn := hn) (E := E) ((par E S hn).slot t) 2
        have h5 := hw.le_iff.2 (h2.trans_eq h4)
        have h6 : T ≤ 4 * ((T - 1) / 4) + 2 := hsl ▸ h5
        have h7 : T / 4 = j + 1 := by omega
        exact hgo ⟨by omega, (joined_iff hm hj h7).2 h1⟩
      have hAl := AC.optimisticConfirmation_locks_of_none hsel
      refine ⟨fun i L h1 h2 h3 => (h.fast i L h1 h2 h3).trans (by rw [hAl]), ?_, h.passed, ?_⟩
      · intro i x D h1 h2 h3
        change _ ↔ ∃ D', _ ∧ _ ∈ (AC.optimisticConfirmation _ _ _ _).locks
        rw [hAl]
        exact h.slow i x D h1 h2 h3
      · intro i hi
        change _ = ((AC.optimisticConfirmation _ _ _ _).saved i).map _
        rw [optConf_saved]
        exact h.results i hi

/-! ## The record -/

variable (on) in
open Classical in
/-- **What a node confirms early now**, in step `T`, if anything. Without the switch it is
nothing. -/
@[expose] noncomputable def earlyOf : (on : Bool) →
    TodayCalls.State (protocol S rho hn c Y η on) → Nat → Option (Name S rho hn)
  | false, _, _ => none
  | true, m, T => if (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T then
      Optimistic.pick (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) Name.root
        m.locks m.limits (T / 4) (m.had (T / 4) (T % 4) T) else none

theorem earlyOf_on (m : TodayCalls.State (protocol S rho hn c Y η true)) (T : Nat) :
    earlyOf true m T = open Classical in if (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T then
      Optimistic.pick (fun _ A => A.ncard) (fun s => ↑((today S rho c Y η).committee s)) Name.root
        m.locks m.limits (T / 4) (m.had (T / 4) (T % 4) T) else none := rfl

/-- What this makes of the record `C`. -/
@[expose] noncomputable def renewsTo (m : TodayCalls.State (protocol S rho hn c Y η on)) (T : Nat)
    (C : Name S rho hn) : Name S rho hn :=
  match earlyOf on m T with
  | none => C
  | some B => Optimistic.renewed m.known C B

/-- A call that comes to the node renews the record in this way. -/
@[expose] noncomputable def recordCall (T : Nat)
    (m : TodayCalls.State (protocol S rho hn c Y η on)) (C : Name S rho hn)
    (a : TodayCalls.Call V (Name S rho hn)) : Name S rho hn :=
  renewsTo { m.take T a with locks := m.locks } T C

/-- And so do calls in a row. -/
@[expose] noncomputable def recordCalls (T : Nat) :
    TodayCalls.State (protocol S rho hn c Y η on) → Name S rho hn →
      List (TodayCalls.Call V (Name S rho hn)) → Name S rho hn
  | _, C, [] => C
  | m, C, a :: l => recordCalls T (m.take T a) (recordCall T m C a) l

theorem recordCalls_append {T : Nat} : ∀ {l l' : List (TodayCalls.Call V (Name S rho hn))}
    {m : TodayCalls.State (protocol S rho hn c Y η on)} {C : Name S rho hn},
    recordCalls T m C (l ++ l') =
      recordCalls T (l.foldl (TodayCalls.State.take T) m) (recordCalls T m C l) l'
  | [], _, _, _ => rfl
  | _ :: l, _, _, _ => recordCalls_append (l := l)

/-- **What a node confirms early depends only on what it knows, on its votes and on its locks.** -/
theorem renewsTo_congr {m m' : TodayCalls.State (protocol S rho hn c Y η on)} {T : Nat}
    {C : Name S rho hn} (h1 : m'.votes = m.votes) (h2 : m'.known = m.known)
    (h3 : m'.came = m.came) (h4 : m'.since = m.since) (h5 : m'.locks = m.locks) :
    renewsTo m' T C = renewsTo m T C := by
  obtain ⟨v, k, a, l, s, w, r⟩ := m
  obtain ⟨v', k', a', l', s', w', r'⟩ := m'
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  cases on <;> rfl

/-- A node that restarts confirms nothing. -/
theorem record_restart (m : TodayCalls.State (protocol S rho hn c Y η on)) (T : Nat)
    (C : Name S rho hn) : recordCall T m C .restart = C := by
  classical
  cases on with
  | false => rfl
  | true =>
    unfold recordCall renewsTo
    rw [earlyOf_on, ite_eq_right fun h => ?_]
    have h1 : T ≤ 4 * (T / 4 - 1) := h.2.2
    have := h.2.1
    omega

/-- **Both nodes renew the record alike** with a block that they confirm. -/
theorem record_renewed {K : Known (Name S rho hn)} {Φ : TFrame E S hn} (hs : Sees S rho hn Φ K)
    (A : AC.ACState (par E S hn).n) {B : TBlock E S hn} (hB : B ∈ Φ.tree) :
    (⟨(AC.updateLatestConfirmed (par E S hn) A Φ B).latestConfirmed⟩ : Name S rho hn) =
      Optimistic.renewed K ⟨A.latestConfirmed⟩ ⟨B.root⟩ := by
  have key : AC.AncR Φ B A.latestConfirmed ↔ (⟨B.root⟩ : Name S rho hn) ≤ ⟨A.latestConfirmed⟩ ∧
      Chain.InTree K.chains K.root (⟨A.latestConfirmed⟩ : Name S rho hn) := by
    constructor
    · rintro ⟨D, hD, e, h⟩
      have e : (⟨D.root⟩ : Name S rho hn) = ⟨A.latestConfirmed⟩ := Name.ext e
      exact e ▸ ⟨(hs.le B hB D hD).2 h, (hs.chains _).2 ⟨D, hD, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨D, hD, e⟩ := (hs.chains _).1 h2
      have e' : (⟨D.root⟩ : Name S rho hn) = ⟨A.latestConfirmed⟩ := Name.ext e
      exact ⟨D, hD, e, (hs.le B hB D hD).1 (e' ▸ h1)⟩
  unfold AC.updateLatestConfirmed Optimistic.renewed
  by_cases h : AC.AncR Φ B A.latestConfirmed
  · rw [ite_eq_left h, ite_eq_left (key.1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt key.2 h)]

/-- **Both nodes keep the same record when they check** whether they can confirm a block early. The
premises are those of `check_same`. -/
theorem record_check (hc : Faithful S rho on) (h0 : 0 ≤ t) (hw : Within E T t)
    (hk : SameKnown n m.known) (hm : SameTimes c Y η n m) (hs : Sees S rho hn n.fg.toFrame m.known)
    (hh : AC.joined (par E S hn) n.ac t → Holds S rho hn n T)
    (hp : ∀ σ, ∀ v ∈ n.ac.pool σ, rho.key v.val ∈ (today S rho c Y η).committee σ)
    (hC : ∀ σ, (par E S hn).committeeSize = ((today S rho c Y η).committee σ).card)
    (h : SameLocks c Y η n T m) {i : Nat} (hin : LocksIn rho on i n.ac) :
    (⟨(AC.optimisticConfirmation (par E S hn) n.ac n.fg.toFrame t).latestConfirmed⟩ :
      Name S rho hn) = renewsTo m T ⟨n.ac.latestConfirmed⟩ := by
  classical
  cases on with
  | false => rw [optimistic_off hc.optimistic]; rfl
  | true =>
    suffices key : earlyOf true m T =
        (AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t).map (⟨·.root⟩) by
      unfold renewsTo AC.optimisticConfirmation
      rw [key]
      cases hsel : AC.optimisticSelect (par E S hn) n.ac n.fg.toFrame t with
      | none => rfl
      | some B => exact record_renewed hs _ (AC.optimisticSelect_mem_tree hsel)
    have hsl : (par E S hn).slot t = (T - 1) / 4 := hw.slot h0
    rw [earlyOf_on]
    by_cases hgo : (T % 4 = 1 ∨ T % 4 = 2) ∧ m.Joined T
    · rw [ite_eq_left hgo]
      obtain ⟨hd, hJ⟩ := id hgo
      obtain ⟨j, hj⟩ : ∃ j, T / 4 = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
        have := hJ.1
        omega)
      have ht : (par E S hn).slot t = j + 1 := by omega
      have hjoin := (joined_iff hm ht hj).1 hJ
      obtain ⟨d, rfl⟩ : ∃ d, T = 4 * (j + 1) + d := ⟨T % 4, by omega⟩
      have hd' : (4 * (j + 1) + d) % 4 = d := by omega
      have hsince : m.since < 4 * (j + 1) + d := by
        have := hJ.2
        omega
      rw [hj, hd']
      have hcard := hC (j + 1)
      refine pick_same hc.optimistic hs (by omega) h hin ht hjoin ?_ ?_
        (fun B hB x => backers_iff (hh hjoin) hk hm hsince hs.le hB x) (fun x X hX => hX.2.1.1)
          hcard ?_ fun x X hX => ?_
      · have h1 := hw.2.trans_le (time_le (show 4 * (j + 1) + d ≤ 4 * (j + 1) + 2 by omega))
        have h2 := ts_eq (S := S) (hn := hn) (E := E) (j + 1) 2
        exact h1.trans_eq h2.symm
      · have hv := textValid (hn := hn) hc
        exact hv.finite
      · have : 0 < S.vote.committeeSize (pubOf E) := S.committeeSize_pos (pubOf E) hn
        change S.vote.committeeSize (pubOf E) = _ at hcard
        omega
      · have := members_had (hh hjoin) hm hX
        rw [← rho.key.apply_symm_apply x]
        exact hp _ _ this
    · rw [ite_eq_right hgo]
      symm
      rw [Option.map_eq_none_iff]
      by_contra hne
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hne
      have h1 := AC.optimisticSelect_joined hB
      have h2 := AC.optimisticSelect_time_lt hB
      have h3 : (par E S hn).slot t ≠ 0 := fun e => by
        unfold AC.optimisticSelect at hB
        dsimp only at hB
        rw [ite_eq_left (.inr (.inl e))] at hB
        cases hB
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h3
      have h4 := ts_eq (S := S) (hn := hn) (E := E) ((par E S hn).slot t) 2
      have h5 := hw.le_iff.2 (h2.trans_eq h4)
      have h6 : T ≤ 4 * ((T - 1) / 4) + 2 := hsl ▸ h5
      have h7 : T / 4 = j + 1 := by omega
      exact hgo ⟨by omega, (joined_iff hm hj h7).2 h1⟩

end Check

end Consensus.Layers.Slots.TodayRun
end
