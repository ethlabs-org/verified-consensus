module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Share

public section

/-! # One entry, one test; one height, one shared signer

The two facts about held chains, stated on the stock transition alone. Blocks do not carry parent
links here; `Unforked` says what the links give: one root names one block on one chain. -/

namespace Consensus.Goldilocks.DynastyRule
open FG

variable {n : Nat}

/-- On `c` and `d`, a root names one block with one history, and no block has the genesis root. -/
def Unforked (g : Nat) (c d : List (FGBlock n)) : Prop :=
  (∀ B ∈ c ++ d, B.root ≠ g) ∧
  ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
    B.root = B'.root → p = p' ∧ B = B'

theorem unforked_iff (g : Nat) (c d : List (FGBlock n)) : Unforked g c d ↔
    (∀ B ∈ c ++ d, B.root ≠ g) ∧
    ∀ p B p' B', (p ++ [B] <+: c ∨ p ++ [B] <+: d) → (p' ++ [B'] <+: c ∨ p' ++ [B'] <+: d) →
      B.root = B'.root → p = p' ∧ B = B' := Iff.rfl

/-- A chain with its parent links. -/
def link (r : Nat) : List (FGBlock n) → List (Dynasty.FGBlock n)
  | [] => []
  | B :: c => { toFGBlock := B, parent := r } :: link B.root c

theorem link_map (r : Nat) (c : List (FGBlock n)) : (link r c).map (·.toFGBlock) = c := by
  induction c generalizing r with
  | nil => rfl
  | cons B c ih => simp [link, ih]

private theorem link_linked (r : Nat) (c : List (FGBlock n)) :
    Dynasty.ParentLinked r (link r c) := by
  induction c generalizing r with
  | nil => trivial
  | cons B c ih => exact ⟨rfl, ih B.root⟩

def tip (r : Nat) (c : List (FGBlock n)) : Nat := (c.getLast?.map (·.root)).getD r

private theorem link_mem (r : Nat) (c : List (FGBlock n)) {X : Dynasty.FGBlock n}
    (h : X ∈ link r c) : ∃ p, p ++ [X.toFGBlock] <+: c ∧
      X = { toFGBlock := X.toFGBlock, parent := tip r p } := by
  induction c generalizing r with
  | nil => simp [link] at h
  | cons B c ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], ⟨c, rfl⟩, rfl⟩
    · obtain ⟨p, ⟨q, hq⟩, hX⟩ := ih B.root h
      refine ⟨B :: p, ⟨q, by simp [← hq]⟩, hX.trans ?_⟩
      congr 1
      cases p with
      | nil => rfl
      | cons D p =>
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp
          (show (D :: p).getLast? ≠ none by simp)
        simp [tip, List.getLast?_cons_cons, hy]

theorem authenticated {gp : FGParams} {c d : List (FGBlock gp.n)}
    (h : Unforked gp.genesis c d) : Dynasty.OuterAuthenticated (Dynasty.canon gp id)
      (link gp.genesis c) (link gp.genesis d) := by
  have key : ∀ X ∈ link gp.genesis c ++ link gp.genesis d, ∃ p,
      (p ++ [X.toFGBlock] <+: c ∨ p ++ [X.toFGBlock] <+: d) ∧
        X = { toFGBlock := X.toFGBlock, parent := tip gp.genesis p } := by
    intro X hX
    rcases List.mem_append.mp hX with hX | hX
    · obtain ⟨p, h1, h2⟩ := link_mem _ _ hX; exact ⟨p, Or.inl h1, h2⟩
    · obtain ⟨p, h1, h2⟩ := link_mem _ _ hX; exact ⟨p, Or.inr h1, h2⟩
  refine ⟨link_linked _ _, link_linked _ _, fun X hX => ?_, fun X hX Y hY hr => ?_⟩
  · obtain ⟨p, hp, -⟩ := key X hX
    refine h.1 X.toFGBlock ?_
    rcases hp with hp | hp
    · exact List.mem_append_left _ (hp.subset (by simp))
    · exact List.mem_append_right _ (hp.subset (by simp))
  · obtain ⟨p, hp, eX⟩ := key X hX
    obtain ⟨p', hp', eY⟩ := key Y hY
    obtain ⟨rfl, hB⟩ := h.2 p _ p' _ hp hp' hr
    rw [eX, eY, hB]

/-- The old replay of a linked chain, with the same state and tables. -/
theorem linked_same {gp : FGParams} {c : List (FGBlock gp.n)}
    {p : ChainState gp.n × Tables} (h : run gp c = some p) :
    ∃ s : Dynasty.ChainState gp.n Dynasty.CanonApp,
      Dynasty.replay (Dynasty.canon gp id) (link gp.genesis c) = some s ∧ Same gp c s p := by
  rcases same gp id (link gp.genesis c) with ⟨s, q, hs, hq, H⟩ | ⟨-, hq⟩
  · rw [link_map] at hq H
    obtain rfl := Option.some.inj (h.symm.trans hq)
    exact ⟨s, hs, H⟩
  · rw [link_map, h] at hq
    exact absurd hq (by simp)

/-- **One entry, one test** (`SameEntry`): chains at one height whose height was entered by the
same block are tested with the same tables. A block that keeps the height is a special case. -/
theorem same_entry (gp : FGParams) {c d : List (FGBlock gp.n)} {p q : ChainState gp.n × Tables}
    (hc : run gp c = some p) (hd : run gp d = some q) (hu : Unforked gp.genesis c d)
    (hh : p.1.h = q.1.h) (hT : p.1.Th = q.1.Th) (A : Finset (Fin gp.n)) :
    (quorum gp).On c A ↔ (quorum gp).On d A := by
  obtain ⟨s, hs, H⟩ := linked_same hc
  obtain ⟨t, ht, G⟩ := linked_same hd
  have eh : s.h = t.h := by
    have h1 := congrArg (·.h) H.state; have h2 := congrArg (·.h) G.state
    exact h1.symm.trans (hh.trans h2)
  have eT : s.Th = t.Th := by
    have h1 := congrArg (·.Th) H.state; have h2 := congrArg (·.Th) G.state
    exact h1.symm.trans (hT.trans h2)
  obtain ⟨e1, e2⟩ := Dynasty.installed_of_same_entry gp id hs ht (authenticated hu) eh eT
  have hw : snapshots gp c = snapshots gp d := by
    rw [snapshots_eq gp hc, snapshots_eq gp hd, H.previous, H.current, G.previous, G.current,
      e1, e2]
  rw [quorum_weighedBy, quorum_weighedBy, hw]

/-! ## Certificates of one height -/

/-- The parameters that count with their own dynasty rule. -/
abbrev counting (gp : FGParams) : FGParams := { gp with quorum := quorum gp }

private theorem transition_congr (gp : FGParams) (Q R : QuorumRule gp.n) (σ : ChainState gp.n)
    (B : FGBlock gp.n) (h : Q.On σ.chain = R.On σ.chain) :
    ({ gp with quorum := Q } : FGParams).stateTransition σ B =
      ({ gp with quorum := R } : FGParams).stateTransition σ B := by
  unfold FGParams.stateTransition
  split
  · exact congrArg some (QuorumStep.heightEvents_test_congr h _ _)
  · rfl

/-- The stock machine at the dynasty rule computes the state of `run`. -/
theorem chainState_eq (gp : FGParams) (c : List (FGBlock gp.n)) :
    (counting gp).chainState c = (run gp c).map (·.1) := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c B ih =>
    unfold FGParams.chainState at ih ⊢
    rw [List.foldl_append, ih, run_append]
    cases h : run gp c with
    | none => rfl
    | some p =>
      simp only [Option.map_some, List.foldl_cons, List.foldl_nil, Option.bind_some,
        Option.map_map]
      refine (transition_congr gp (quorum gp) p.2.rule p.1 B ?_).trans ?_
      · funext A
        rw [run_chain gp h]
        exact propext ((quorum_on gp h A).trans decide_eq_true_iff.symm)
      · cases ({ gp with quorum := p.2.rule } : FGParams).stateTransition p.1 B <;> rfl

theorem link_snoc (r : Nat) (c : List (FGBlock n)) (B : FGBlock n) :
    link r (c ++ [B]) = link r c ++ [{ toFGBlock := B, parent := tip r c }] := by
  induction c generalizing r with
  | nil => rfl
  | cons D c ih =>
    rw [List.cons_append, link, link, ih, List.cons_append]
    congr 3
    cases c with
    | nil => rfl
    | cons G c =>
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (show (G :: c).getLast? ≠ none by simp)
      simp [tip, List.getLast?_cons_cons, hy]

/-- The state in which `B` is counted: its votes are added, its height events have not run. -/
def tally (σ : ChainState n) (B : FGBlock n) : ChainState n :=
  B.atts.foldl ChainState.processAtt { σ with s := B.slot }

theorem tally_eq (σ : ChainState n) (B : FGBlock n) :
    tally σ B = B.atts.foldl ChainState.processAtt { σ with s := B.slot } := by rfl

/-- The block `B` on `c` finalizes the pair `(j, x)` with the signers `A`. -/
def Finalizes (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    (j, x) ∈ σ.pending ∧ A = (tally σ B).fin j ∧ σ'.hF = j ∧ σ'.F = x

/-- The block `B` on `c` justifies height `j`, whose entry is `x`, with the target votes `A`. -/
def Justifies (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.hj = j ∧ A = (tally σ B).target

/-- The block `B` on `c` leaves height `j`, whose entry is `x`, by its target or progress votes. -/
def Leaves (gp : FGParams) (c : List (FGBlock gp.n)) (B : FGBlock gp.n) (j x : Nat)
    (A : Finset (Fin gp.n)) : Prop :=
  Justifies gp c B j x A ∨
  ∃ σ σ', gp.chainState c = some σ ∧ gp.stateTransition σ B = some σ' ∧ gp.quorum.On c A ∧
    σ.h = j ∧ σ.Th = x ∧ σ'.h = j + 1 ∧ σ'.hj ≠ j ∧ A = (tally σ B).prog

/-- Both tables of every chain that `c` tested a block on charge `F` less than a third. -/
def Charged (gp : FGParams) (c : List (FGBlock gp.n)) (F : Finset (Fin gp.n)) : Prop :=
  ∀ pre B suf p, c = pre ++ B :: suf → run gp pre = some p →
    ∀ C ∈ p.2.installed, Valset.Below (C.weights gp.n) F (1 / 3)

/-- Nobody outside `F` signed a slashable pair, one half in each chain. -/
def NoPair (c d : List (FGBlock n)) (F : Finset (Fin n)) : Prop :=
  ∀ a ∈ c.flatMap (·.atts), ∀ b ∈ d.flatMap (·.atts), slashable a b → a.val ∈ F

open Dynasty in
/-- One counted block in the old replay of the linked chain. -/
private theorem counted_step {gp : FG.FGParams} {c : List (FG.FGBlock gp.n)} {B : FG.FGBlock gp.n}
    {σ σ' : FG.ChainState gp.n} (hσ : (counting gp).chainState c = some σ)
    (hσ' : (counting gp).stateTransition σ B = some σ') :
    ∃ (s t : Dynasty.ChainState gp.n CanonApp) (B' : Dynasty.FGBlock gp.n),
      link gp.genesis (c ++ [B]) = link gp.genesis c ++ [B'] ∧ B'.toFGBlock = B ∧
      replay (canon gp id) (link gp.genesis c) = some s ∧
      stateTransition (canon gp id) s B' = some t ∧
      σ = { s.toChainState with chain := c } ∧ σ' = { t.toChainState with chain := c ++ [B] } ∧
      (∀ A, (quorum gp).On c A ↔ dualQuorum s.cfg A) ∧
      (tally σ B).fin = (countingState s B').fin ∧
      (tally σ B).target = (countingState s B').target ∧
      (tally σ B).prog = (countingState s B').prog := by
  rw [chainState_eq] at hσ
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hσ
  obtain ⟨s, hs, H⟩ := linked_same hp
  have hQ : ∀ A, (quorum gp).On c A ↔ dualQuorum s.cfg A := by
    intro A
    have h := dynastyQuorum_on gp id hs A
    rwa [link_map, ← quorum_eq gp id] at h
  have hst := H.state
  have key := transition_eq gp id s { toFGBlock := B, parent := tip gp.genesis c } c (quorum gp)
    (funext fun A => propext (hQ A))
  rw [hst] at hσ'
  have hσ'' := key.symm.trans hσ'
  obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.mp hσ''
  have h := foldl_chain B.atts { s.toChainState with s := B.slot } c
  refine ⟨s, t, _, link_snoc _ _ _, rfl, hs, ht, hst, ht'.symm, hQ, ?_⟩
  rw [hst]
  exact ⟨congrArg (·.fin) h, congrArg (·.target) h, congrArg (·.prog) h⟩

open Dynasty in
private theorem counting_target {n : Nat} {App : Type} (s : Dynasty.ChainState n App)
    (B : Dynasty.FGBlock n) (v : Fin n) (hv : v ∈ (countingState s B).target) :
    v ∈ s.target ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = s.h ∧ a.T = s.Th ∧ a.timeout = false := by
  have key : ∀ (as : List (FG.Att n)) (u : FG.ChainState n),
      v ∈ (as.foldl FG.ChainState.processAtt u).target →
      v ∈ u.target ∨ ∃ a ∈ as, a.val = v ∧ a.h = u.h ∧ a.T = u.Th ∧ a.timeout = false := by
    intro as
    induction as with
    | nil => exact fun _ h => Or.inl h
    | cons a as ih =>
      intro u h
      have f : (u.processAtt a).h = u.h ∧ (u.processAtt a).Th = u.Th ∧
          (v ∈ (u.processAtt a).target → v ∈ u.target ∨
            a.val = v ∧ a.h = u.h ∧ a.T = u.Th ∧ a.timeout = false) := by
        unfold FG.ChainState.processAtt
        cases a.fin <;> dsimp only <;> split_ifs <;> simp_all [Finset.mem_insert] <;> tauto
      rcases ih _ h with h | ⟨b, hb, h⟩
      · rcases f.2.2 h with h | h
        exacts [Or.inl h, Or.inr ⟨a, List.mem_cons_self, h⟩]
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, by rwa [f.1, f.2.1] at h⟩
  exact key B.atts { s.toChainState with s := B.slot } hv

open Dynasty in
private theorem target_signers {gp : Dynasty.FGParams} {c : List (Dynasty.FGBlock gp.n)}
    {s : Dynasty.ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    ∀ v ∈ s.target, ∃ a ∈ c.flatMap (·.atts),
      a.val = v ∧ a.h = s.h ∧ a.T = s.Th ∧ a.timeout = false := by
  refine replay_induction gp (P := fun c s => ∀ v ∈ s.target, ∃ a ∈ c.flatMap (·.atts),
    a.val = v ∧ a.h = s.h ∧ a.T = s.Th ∧ a.timeout = false) (by simp [initial, FG.ChainState.init])
    ?_ hc
  intro c s B t _ ih ht v hv
  have hm := counting_target s B v
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  obtain ⟨F, hF, hf, _⟩ := finalizedCountingState_eq s.cfg (countingState s B)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩
  · simp [he, FG.ChainState.advance] at hv
  · simp [he, FG.ChainState.advance] at hv
  · simp only [he, hf] at hv ⊢
    simp only [(countingState_fields s B).1, (countingState_fields s B).2.1, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    rcases hm hv with h | ⟨a, ha, h⟩
    · obtain ⟨a, ha, h⟩ := ih v h; exact ⟨a, Or.inl ha, h⟩
    · exact ⟨a, Or.inr ha, h⟩

open Dynasty in
private theorem final_counted {gp : FG.FGParams} {c : List (FG.FGBlock gp.n)} {B : FG.FGBlock gp.n}
    {j x : Nat} {A : Finset (Fin gp.n)} (h : Finalizes (counting gp) c B j x A) :
    ∃ t cfg, replay (canon gp id) (link gp.genesis (c ++ [B])) = some t ∧
      CountedAt (canon gp id) (link gp.genesis (c ++ [B])) j cfg A (link gp.genesis (c ++ [B])) ∧
      ∀ v ∈ A, ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.fin = some (j, x) := by
  obtain ⟨σ, σ', hσ, hσ', hQ, hp, hA, rfl, rfl⟩ := h
  obtain ⟨s, t, B', hl, hB, hs, ht, rfl, rfl, hq, hf, -, -⟩ := counted_step hσ hσ'
  have hr : replay (canon gp id) (link gp.genesis (c ++ [B])) = some t := by
    rw [hl, replay_append, hs]; exact ht
  rcases stateTransition_finality _ ht with ⟨h1, -⟩ | hb
  · exact absurd ((replay_ordered _ hs).pending _ hp).1 (by dsimp only; omega)
  · refine ⟨t, s.cfg, hr, ?_, ?_⟩
    · rw [hl]
      exact ⟨_, B', [], s, t, by simp, rfl, hs, ht, rfl, (hq A).mp hQ,
        Or.inl ⟨_, hb, rfl, hA.trans (congrFun hf _)⟩⟩
    · intro v hv
      rw [hA, hf] at hv
      obtain ⟨a, ha, h⟩ := counting_named_finality _ hs B' hp v hv
      refine ⟨a, ?_, h⟩
      rw [← hl] at ha
      have := link_map gp.genesis (c ++ [B])
      rw [← this, List.flatMap_map]
      exact ha

open Dynasty in
private theorem leaves_counted {gp : FG.FGParams} {c : List (FG.FGBlock gp.n)}
    {B : FG.FGBlock gp.n} {j x : Nat} {A : Finset (Fin gp.n)}
    (h : Leaves (counting gp) c B j x A) :
    ∃ t cfg, replay (canon gp id) (link gp.genesis (c ++ [B])) = some t ∧
      CountedAt (canon gp id) (link gp.genesis (c ++ [B])) j cfg A (link gp.genesis (c ++ [B])) ∧
      ∀ v ∈ A, ∃ a ∈ (c ++ [B]).flatMap (·.atts), a.val = v ∧ a.h = j ∧ a.T = x ∧
        (Justifies (counting gp) c B j x A → a.timeout = false) := by
  have atts : ∀ B', link gp.genesis (c ++ [B]) = link gp.genesis c ++ [B'] →
      (link gp.genesis c ++ [B']).flatMap (·.atts) = (c ++ [B]).flatMap (·.atts) := by
    intro B' hl
    rw [← hl]
    conv_rhs => rw [← link_map gp.genesis (c ++ [B]), List.flatMap_map]
  rcases h with ⟨σ, σ', hσ, hσ', hQ, rfl, rfl, hj, hA⟩ | ⟨σ, σ', hσ, hσ', hQ, rfl, rfl, hh, hj, hA⟩
  · obtain ⟨s, t, B', hl, hB, hs, ht, rfl, rfl, hq, -, hf, -⟩ := counted_step hσ hσ'
    have hr : replay (canon gp id) (link gp.genesis (c ++ [B])) = some t := by
      rw [hl, replay_append, hs]; exact ht
    have ho := (replay_ordered _ hs).hj_lt_h
    have he := ((stateTransition_eq_some _).mp ht).2
    have hj' : (heightEvents (canon gp id).toFGParams s.cfg (countingState s B')).hj = s.h := by
      rw [← hj]; exact congrArg (fun u : Dynasty.ChainState gp.n CanonApp => u.hj) he
    have hh' : (heightEvents (canon gp id).toFGParams s.cfg (countingState s B')).h = t.h :=
      congrArg (fun u : Dynasty.ChainState gp.n CanonApp => u.h) he
    obtain ⟨F, hF, hpost, -⟩ := finalizedCountingState_eq s.cfg (countingState s B')
    have hfields := finalizedCountingState_fields s.cfg (countingState s B')
    have hcf := countingState_fields s B'
    refine ⟨t, s.cfg, hr, ?_, ?_⟩
    · rcases heightEvents_cases (canon gp id).toFGParams s.cfg (countingState s B') with
        ⟨hg, he⟩ | ⟨-, -, -, he⟩ | ⟨-, -, he⟩
      · rw [hl]
        refine ⟨_, B', [], s, t, by simp, rfl, hs, ht, rfl, (hq A).mp hQ, Or.inr ⟨rfl, ?_,
          Or.inl ⟨hg, hA.trans (hf.trans (congrArg (·.target) hpost).symm)⟩⟩⟩
        rw [← hh', he]
        simp only [FG.ChainState.advance, hfields.1, hcf.1]
        exact Nat.lt_succ_self _
      all_goals
        rw [he] at hj'
        simp only [FG.ChainState.advance, hfields.2.2, hcf.2.2.1] at hj'
        omega
    · intro v hv
      rw [hA, hf] at hv
      rw [← atts B' hl]
      rcases counting_target s B' v hv with h | ⟨a, ha, h⟩
      · obtain ⟨a, ha, h⟩ := target_signers hs v h
        exact ⟨a, by rw [List.flatMap_append]; exact List.mem_append_left _ ha, h.1, h.2.1, h.2.2.1,
          fun _ => h.2.2.2⟩
      · exact ⟨a, by rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using ha),
          h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
  · obtain ⟨s, t, B', hl, hB, hs, ht, rfl, rfl, hq, -, -, hf⟩ := counted_step hσ hσ'
    have hr : replay (canon gp id) (link gp.genesis (c ++ [B])) = some t := by
      rw [hl, replay_append, hs]; exact ht
    have he := ((stateTransition_eq_some _).mp ht).2
    have hj' : (heightEvents (canon gp id).toFGParams s.cfg (countingState s B')).hj ≠ s.h := by
      intro h
      exact hj ((congrArg (fun u : Dynasty.ChainState gp.n CanonApp => u.hj) he).symm.trans h)
    have hh' : (heightEvents (canon gp id).toFGParams s.cfg (countingState s B')).h = s.h + 1 :=
      (congrArg (fun u : Dynasty.ChainState gp.n CanonApp => u.h) he).trans hh
    obtain ⟨F, hF, hpost, -⟩ := finalizedCountingState_eq s.cfg (countingState s B')
    have hfields := finalizedCountingState_fields s.cfg (countingState s B')
    have hcf := countingState_fields s B'
    refine ⟨t, s.cfg, hr, ?_, ?_⟩
    · rcases heightEvents_cases (canon gp id).toFGParams s.cfg (countingState s B') with
        ⟨hg, he⟩ | ⟨hg, -, hd, he⟩ | ⟨-, -, he⟩
      · rw [he] at hj'
        simp only [FG.ChainState.advance, hfields.1, hcf.1, ne_eq, not_true_eq_false] at hj'
      · rw [hl]
        refine ⟨_, B', [], s, t, by simp, rfl, hs, ht, rfl, (hq A).mp hQ, Or.inr ⟨rfl, ?_,
          Or.inr ⟨hg, hd, hA.trans (hf.trans (congrArg (·.prog) hpost).symm)⟩⟩⟩
        have : t.h = s.h + 1 := hh
        omega
      · rw [he, hfields.1, hcf.1] at hh'
        omega
    · intro v hv
      rw [hA, hf] at hv
      rw [← atts B' hl]
      obtain ⟨a, ha, h⟩ := counting_named_progress _ hs B' v hv
      refine ⟨a, ha, h.1, h.2.1, h.2.2, fun hJ => ?_⟩
      obtain ⟨τ, τ', hτ, hτ', -, -, -, hj2, -⟩ := hJ
      obtain rfl := Option.some.inj (hσ.symm.trans hτ)
      obtain rfl := Option.some.inj (hσ'.symm.trans hτ')
      exact absurd hj2 hj

private theorem charged_tested {gp : FGParams} {c : List (FGBlock gp.n)} {F : Finset (Fin gp.n)}
    (h : Charged gp c F) : Dynasty.TestedBelow (Dynasty.canon gp id) (link gp.genesis c) F := by
  refine Dynasty.testedBelow_iff.mpr fun pre B suf s hc hs => ?_
  have hm := link_map gp.genesis c
  rw [hc, List.map_append, List.map_cons] at hm
  rcases same gp id pre with ⟨s', p, hs', hp, H⟩ | ⟨hs', -⟩
  · obtain rfl := Option.some.inj (hs.symm.trans hs')
    have hb := h _ B.toFGBlock _ p hm.symm hp
    have h1 := hb p.2.previous (by simp [Tables.installed])
    have h2 := hb p.2.current (by simp [Tables.installed])
    rw [← Capture.snapshot_weights, H.previous] at h1
    rw [← Capture.snapshot_weights, H.current] at h2
    exact ⟨h1, h2⟩
  · rw [hs] at hs'; exact absurd hs' (by simp)

private theorem noPair_noEvidence {g : Nat} {c d : List (FGBlock n)} {F : Finset (Fin n)}
    (h : NoPair c d F) : Dynasty.NoEvidence (link g c) (link g d) F := by
  refine Dynasty.noEvidence_iff.mpr fun a ha b hb => h a ?_ b ?_
  · rw [← link_map g c, List.flatMap_map]; exact ha
  · rw [← link_map g d, List.flatMap_map]; exact hb

/-- Two certificates of one height, the second a crossing, share a signer outside `F`. -/
private theorem share {gp : FGParams} {c d : List (FGBlock gp.n)} {F S T : Finset (Fin gp.n)}
    {s t cc cd a b j} (hu : Unforked gp.genesis c d) (hc : Charged gp c F) (hd : Charged gp d F)
    (hn : NoPair c d F)
    (h1 : Dynasty.replay (Dynasty.canon gp id) (link gp.genesis c) = some s)
    (h2 : Dynasty.replay (Dynasty.canon gp id) (link gp.genesis d) = some t)
    (hS : Dynasty.CountedAt (Dynasty.canon gp id) (link gp.genesis c) j a S cc)
    (hT : Dynasty.CountedAt (Dynasty.canon gp id) (link gp.genesis d) j b T cd) :
    ∃ v ∈ S ∩ T, v ∉ F :=
  Dynasty.counted_share_of_budget _ h1 h2 (authenticated hu) hS hT (charged_tested hc)
    (charged_tested hd) (noPair_noEvidence hn)

/-- **A finality count agrees with a crossing** (`CertsAgree.final`): on two chains whose tables
all charge `F` less than a third, where nobody outside `F` signed a slashable pair, a block that
finalizes `(j, x)` and one that leaves height `j` with entry `x'` name one entry. -/
theorem final_agrees (gp : FGParams) {c d : List (FGBlock gp.n)} {B D : FGBlock gp.n}
    {j x x' : Nat} {S T F : Finset (Fin gp.n)} (hu : Unforked gp.genesis (c ++ [B]) (d ++ [D]))
    (hc : Charged gp (c ++ [B]) F) (hd : Charged gp (d ++ [D]) F)
    (hn : NoPair (c ++ [B]) (d ++ [D]) F) (hS : Finalizes (counting gp) c B j x S)
    (hT : Leaves (counting gp) d D j x' T) : x = x' := by
  obtain ⟨s, a, h1, k1, n1⟩ := final_counted hS
  obtain ⟨t, b, h2, k2, n2⟩ := leaves_counted hT
  obtain ⟨v, hv, hF⟩ := share hu hc hd hn h1 h2 k1 k2
  obtain ⟨p, hp, e1, e2⟩ := n1 v (Finset.mem_inter.mp hv).1
  obtain ⟨q, hq, e3, e4, e5, -⟩ := n2 v (Finset.mem_inter.mp hv).2
  by_contra hx
  exact hF (e1 ▸ hn p hp q hq ⟨e1.trans e3.symm, Or.inl ⟨(j, x), by simp [e2], e4, by
    rw [e5]; exact fun h => hx h.symm⟩⟩)

/-- **Two justifications of one height agree** (`CertsAgree.justified`). -/
theorem justified_agrees (gp : FGParams) {c d : List (FGBlock gp.n)} {B D : FGBlock gp.n}
    {j x x' : Nat} {S T F : Finset (Fin gp.n)} (hu : Unforked gp.genesis (c ++ [B]) (d ++ [D]))
    (hc : Charged gp (c ++ [B]) F) (hd : Charged gp (d ++ [D]) F)
    (hn : NoPair (c ++ [B]) (d ++ [D]) F) (hS : Justifies (counting gp) c B j x S)
    (hT : Justifies (counting gp) d D j x' T) : x = x' := by
  obtain ⟨s, a, h1, k1, n1⟩ := leaves_counted (Or.inl hS)
  obtain ⟨t, b, h2, k2, n2⟩ := leaves_counted (Or.inl hT)
  obtain ⟨v, hv, hF⟩ := share hu hc hd hn h1 h2 k1 k2
  obtain ⟨p, hp, e1, e2, e3, e4⟩ := n1 v (Finset.mem_inter.mp hv).1
  obtain ⟨q, hq, f1, f2, f3, f4⟩ := n2 v (Finset.mem_inter.mp hv).2
  by_contra hx
  exact hF (e1 ▸ hn p hp q hq ⟨e1.trans f1.symm, Or.inr (Or.inr ⟨e2.trans f2.symm, e4 hS, f4 hT, by
    rw [e3, f3]; exact hx⟩)⟩)

end Consensus.Goldilocks.DynastyRule
end
