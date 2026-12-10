module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.KeptEntry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReceiptTraversal

public section

/-! # The relay of the dependency store `K` under growing faults

`forward_receipt_kept_at`: a receiver honest at `d ≥ 0` through its reading cut `j` (every cut
before `j` at a time `≤ d`) admits to its `K` every block of a received forwarding chain whose
wrappers were each admitted to `K` by their signer at a cut at which the signer was honest. There
is no premise on the receiver's `Σ.F`: admission to `K` reads only `K`, the kept states and the
gate. The traversal is dependency-first: a wrapper's parent and witness wrappers are processed
before its child; each step uses that an honest receiver and an honest signer record the same
state for a block both keep (`keptσ_eq_at`), since kept blocks of honest nodes are told apart by
their roots.

The envelope nests the parent's wrapper and the wrappers of the block's witness roots: under the
witnessed timeout a gated witness may lie off the parent's chain, and its wrapper, processed before
the child, supplies the receiver's gate.

`tree_of_kept_below_F` turns admission to `K` into acceptance into `Σ.T` for a block above the
receiver's finalized block. -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node

variable {binding : VoteBinding}

variable {sp : AC.ACParams}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- `K` of a node honest through `j` only grows between its cuts up to `j`. -/
theorem kept_mono_upTo
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {j m e : Nat} {d : Time} (hbj : ∀ k < j, tr.time k ≤ d)
    (hy : y ∈ H d) (hme : m ≤ e) (hej : e ≤ j) {X : Blk sp}
    (hX : (tr.state y m).fg.kept X.root = some X) :
    (tr.state y e).fg.kept X.root = some X := by
  induction e, hme using Nat.le_induction with
  | base => exact hX
  | succ i hmi ih =>
    have hi := ih (by omega)
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc]
      have hyi : y ∈ H (tr.time i) := hrun.antitone (hbj i (by omega)) hy
      rw [← cutPost_of_cutStep (hrun.cutLaw y i c hc hyi)]
      exact kept_foldl_mono (A := goldilocksNode sp) y (tr.time i) [c] _ hi
    · rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩]
      exact hi

/-- The genesis parent is `none`. -/
private theorem genesis_parent :
    (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).parent = none := rfl

/-- **Honest nodes record one state for a block both keep.** The kept blocks of honest nodes are
told apart by their roots, and a kept block's state is its kept parent's transition. -/
theorem keptσ_eq_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x y : Fin sp.n} {r s : Nat} {d e : Time}
    (hd : 0 ≤ d) (hb : ∀ m < r, tr.time m ≤ d) (hy : y ∈ H d)
    (he : 0 ≤ e) (hb' : ∀ m < s, tr.time m ≤ e) (hx : x ∈ H e) {X : Blk sp}
    (hXy : X ∈ (tr.state y r).fg.keptSet) (hXx : X ∈ (tr.state x s).fg.keptSet) :
    (tr.state y r).fg.keptσ X.root = (tr.state x s).fg.keptσ X.root := by
  have hRy := reachable_upTo hrun hd hb hy
  have hRx := reachable_upTo hrun he hb' hx
  have hKy : ∀ {Z : Blk sp}, Z ∈ (tr.state y r).fg.keptSet → Z ∈ Compose.Growing.honestKept tr H :=
    fun hZ => Compose.Growing.mem_honestKept.2 ⟨y, r, d, hd, hb, hy, hZ⟩
  have hKx : ∀ {Z : Blk sp}, Z ∈ (tr.state x s).fg.keptSet → Z ∈ Compose.Growing.honestKept tr H :=
    fun hZ => Compose.Growing.mem_honestKept.2 ⟨x, s, e, he, hb', hx, hZ⟩
  suffices ∀ n, ∀ X : Blk sp, X ∈ (tr.state y r).fg.keptSet → X ∈ (tr.state x s).fg.keptSet →
      ((tr.state y r).fg.keptσ X.root).s = n →
      (tr.state y r).fg.keptσ X.root = (tr.state x s).fg.keptσ X.root from this _ X hXy hXx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hXy hXx hn
    rcases hRy.kept_step hXy with rfl | ⟨Z, hZ, hpar, ht⟩
    · have hg := (Store.accepted_tree sp.toParams _ _ _ hRy).2.2.1
      have hg' := (Store.accepted_tree sp.toParams _ _ _ hRx).2.2.1
      rw [hRy.keptσ_eq (r := (sp.toParams.genesisBlock _).root) hg,
        hRx.keptσ_eq (r := (sp.toParams.genesisBlock _).root) hg',
        show (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root =
          sp.toParams.genesisRoot from rfl, hRy.σ_genesis, hRx.σ_genesis]
    · rcases hRx.kept_step hXx with hgx | ⟨Z', hZ', hpar', ht'⟩
      · rw [hgx, genesis_parent] at hpar; cases hpar
      obtain rfl : Z = Z' := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc (hKy hZ)
        (hKx hZ') (Option.some.inj (hpar.symm.trans hpar'))
      obtain ⟨-, hs, hlt⟩ := sp.toParams.fg.stateTransition_L_s ht
      rw [ih _ (by omega) Z hZ hZ' rfl] at ht
      exact Option.some.inj (ht.symm.trans ht')

/-- **Nested dependency stores record one state per block.** Two reachable FG stores, the `K` of
the first contained in the `K` of the second, record the same state for every block the first
keeps: a kept block's state is its kept parent's transition, and the second store keeps the same
parent block under that root. -/
theorem keptσ_eq_of_kept_le {f₁ f₂ : NodeState (goldilocksNode sp)}
    (h₁ : f₁.fg.Reachable (goldilocksNode sp).genesisPayload)
    (h₂ : f₂.fg.Reachable (goldilocksNode sp).genesisPayload)
    (hle : ∀ X ∈ f₁.fg.keptSet, X ∈ f₂.fg.keptSet) {X : Blk sp} (hX : X ∈ f₁.fg.keptSet) :
    f₁.fg.keptσ X.root = f₂.fg.keptσ X.root := by
  suffices ∀ n, ∀ X : Blk sp, X ∈ f₁.fg.keptSet → (f₁.fg.keptσ X.root).s = n →
      f₁.fg.keptσ X.root = f₂.fg.keptσ X.root from this _ X hX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hn
    have hX₂ := hle X hX
    rcases h₁.kept_step hX with rfl | ⟨Z, hZ, hpar, ht⟩
    · have hg := (Store.accepted_tree sp.toParams _ _ _ h₁).2.2.1
      have hg' := (Store.accepted_tree sp.toParams _ _ _ h₂).2.2.1
      rw [h₁.keptσ_eq (r := (sp.toParams.genesisBlock _).root) hg,
        h₂.keptσ_eq (r := (sp.toParams.genesisBlock _).root) hg',
        show (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root =
          sp.toParams.genesisRoot from rfl, h₁.σ_genesis, h₂.σ_genesis]
    · rcases h₂.kept_step hX₂ with hgx | ⟨Z', hZ', hpar', ht'⟩
      · rw [hgx, genesis_parent] at hpar; cases hpar
      have hZ₂ := hle Z hZ
      obtain rfl : Z = Z' := by
        have hr : Z.root = Z'.root := Option.some.inj (hpar.symm.trans hpar')
        have e₁ : f₂.fg.kept Z.root = some Z := hZ₂
        have e₂ : f₂.fg.kept Z'.root = some Z' := hZ'
        rw [hr, e₂] at e₁
        exact (Option.some.inj e₁).symm
      obtain ⟨-, hs, hlt⟩ := sp.toParams.fg.stateTransition_L_s ht
      rw [ih _ (by omega) Z hZ rfl] at ht
      exact Option.some.inj (ht.symm.trans ht')

/-- An honest ancestry ending in a block of an honest `K` lies in that `K`. -/
theorem anc_kept_of_honest
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {m : Nat} {d : Time}
    (hd : 0 ≤ d) (hb : ∀ k < m, tr.time k ≤ d) (hy : y ∈ H d) {a b : Blk sp}
    (hab : Anc (tr.HonestBlocksAt H) a b) (hbK : b ∈ (tr.state y m).fg.keptSet) :
    Anc (tr.state y m).fg.keptSet a b := by
  have hR := reachable_upTo hrun hd hb hy
  induction hab with
  | refl => exact .refl
  | @tail c b' hac hcb ih =>
    obtain ⟨hc, -, hp⟩ := hcb
    rcases hR.kept_step hbK with rfl | ⟨Z, hZ, hpZ, -⟩
    · rw [genesis_parent] at hp; cases hp
    obtain rfl : c = Z := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc
      (Compose.Growing.honestBlocks_subset_kept hrun.toLocalRun hc)
      (Compose.Growing.mem_honestKept.2 ⟨y, m, d, hd, hb, hy, hZ⟩)
      (Option.some.inj (hp.symm.trans hpZ))
    exact (ih hZ).tail ⟨hZ, hbK, hp⟩

/-- **Admission to `K` above `Σ.F` is acceptance into `Σ.T`.** A block of the `K` of a node honest
through `j`, above that node's finalized block at `j` in the blocks held while honest, is in its
tree at the same cut. -/
theorem tree_of_kept_below_F
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {m j : Nat} {d : Time}
    (hd : 0 ≤ d) (hbj : ∀ k < j, tr.time k ≤ d) (hy : y ∈ H d) (hmj : m ≤ j) {B : Blk sp}
    (hB : B ∈ (tr.state y m).fg.keptSet)
    (hF : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B) :
    B ∈ (tr.state y m).fg.tree := by
  have hbm : ∀ k < m, tr.time k ≤ d := fun k hk => hbj k (by omega)
  have hR := reachable_upTo hrun hd hbm hy
  have hFm := (Consensus.Goldilocks.Growing.LocalRun.finalized_mono_on_prefix hrun.toLocalRun
    hd hy hmj hbj).trans hF
  exact hR.kept_ext_F (anc_kept_of_honest hrun hnc hd hbm hy hFm hB)

/-- A non-genesis block of the `K` of a node honest through `e` was admitted to `K` by that node
at an earlier cut. -/
theorem keptAt_of_mem_kept
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {e : Nat} {d : Time} (hd : 0 ≤ d) (hbe : ∀ k < e, tr.time k ≤ d)
    (hy : y ∈ H d) {B : Blk sp} (hB : B ∈ (tr.state y e).fg.keptSet)
    (hg : B ≠ sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) :
    ∃ k < e, tr.KeptAt y k B := by
  rw [← Trace.upTo_state tr y hbe] at hB
  rcases Compose.kept_cases (hrun.upTo hd).toLocalRun hy hB with h | ⟨k, hk, acc, hc, hnew, hpost⟩
  · exact absurd h hg
  · rw [Trace.upTo_state tr y (fun m hm => hbe m (by omega))] at hnew
    exact ⟨k, hk, (RunTrace.keptAt_iff _ _ _ _).mpr
      ⟨acc, (Trace.upTo_callAt tr).mp hc |>.2, hnew, hpost⟩⟩

/-- **One step of the relay of `K`.** At a block call of `A` by a receiver honest through `j`,
when `A`'s parent `P` and the blocks of `A`'s gate are in the receiver's `K` and a signer honest at
its cut admitted `A` to its `K`, the receiver keeps `A` after the call. -/
theorem receipt_kept_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x y : Fin sp.n} {k r j : Nat} {d : Time}
    (hd : 0 ≤ d) (hbj : ∀ m < j, tr.time m ≤ d) (hy : y ∈ H d) (hrj : r < j)
    {A P : Blk sp} (hx : x ∈ H (tr.time k)) (hk : tr.KeptAt x k A)
    (hp : A.parent = some P.root) (hP : P ∈ (tr.state y r).fg.keptSet)
    (hW : ∀ w ∈ Store.gated ((tr.state y r).fg.keptσ P.root) A.fgView,
      ((tr.state y r).fg.kept w).isSome)
    (hcall : tr.BlockCallAt y r A) :
    (tr.state y (r + 1)).fg.kept A.root = some A := by
  have hbr : ∀ m < r, tr.time m ≤ d := fun m hm => hbj m (by omega)
  have hR := reachable_upTo hrun hd hbr hy
  -- The signer keeps `A` after its cut, as the transition of its kept parent `P`.
  obtain ⟨acc₀, hc₀, -, hpost₀⟩ := (RunTrace.keptAt_iff _ _ _ _).mp hk
  have hbk : ∀ m < k + 1, tr.time m ≤ tr.time k := fun m hm => hrun.time_mono (by omega)
  have hRx := reachable_upTo hrun (hrun.time_nonneg k) hbk hx
  have hAx : A ∈ (tr.state x (k + 1)).fg.keptSet := by
    change (tr.state x (k + 1)).fg.kept A.root = some A
    rw [tr.state_succ_of_call hc₀]; exact hpost₀
  have hAK : A ∈ Compose.Growing.honestKept tr H :=
    Compose.Growing.mem_honestKept.2 ⟨x, k + 1, tr.time k, hrun.time_nonneg k, hbk, hx, hAx⟩
  rcases hRx.kept_step hAx with hg | ⟨Z, hZ, hpZ, htZ⟩
  · rw [hg, genesis_parent] at hp; cases hp
  obtain rfl : Z = P := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc
    (Compose.Growing.mem_honestKept.2 ⟨x, k + 1, tr.time k, hrun.time_nonneg k, hbk, hx, hZ⟩)
    (Compose.Growing.mem_honestKept.2 ⟨y, r, d, hd, hbr, hy, hP⟩)
    (Option.some.inj (hpZ.symm.trans hp))
  have hσ : sp.toParams.fg.stateTransition ((tr.state y r).fg.keptσ Z.root) A.fgView =
      some ((tr.state x (k + 1)).fg.keptσ A.root) := by
    rw [keptσ_eq_at hrun hnc hd hbr hy (hrun.time_nonneg k) hbk hx hP hZ]
    exact htZ
  -- The receiver's call.
  obtain ⟨acc, hc⟩ := hcall
  have hyr : y ∈ H (tr.time r) := hrun.antitone (hbj r hrj) hy
  have hlaw := hrun.cutLaw y r _ hc hyr
  rw [tr.state_succ_of_call hc]
  cases hk0 : (tr.state y r).fg.kept A.root with
  | some X =>
    have hXr := hR.kept_root hk0
    obtain rfl : X = A := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc
      (Compose.Growing.mem_honestKept.2 ⟨y, r, d, hd, hbr, hy, by
        change (tr.state y r).fg.kept X.root = some X; rw [hXr]; exact hk0⟩) hAK hXr
    rw [← cutPost_of_cutStep hlaw]
    exact kept_foldl_mono (A := goldilocksNode sp) y (tr.time r) [_] _ hk0
  | none =>
    cases acc with
    | true =>
      rw [(Store.onBlock_kept hlaw.2.1).1, Function.update_self]
    | false =>
      obtain ⟨-, ⟨-, hpost⟩, -⟩ := hlaw
      rw [hpost]
      obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp
        (Store.keep_isSome_of_guards hp hk0 (by rw [show Z.root = Z.root from rfl, hP]; rfl)
          hW hσ)
      rw [hst', Option.getD_some]
      obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Store.keep_eq_some hst'
      exact Function.update_self _ _ _

/-- A canonical block object is not a forwarding envelope. -/
private theorem witnessedDecodeForward_blockObj {hs : List (Header Info × Nat)} (B : Blk sp) :
    witnessedDecodeForward sp hs (blockObj sp (binding := binding) B) = none := by
  cases h : witnessedDecodeForward sp hs (blockObj sp (binding := binding) B) with
  | none => rfl
  | some v =>
    obtain ⟨x, t, p, C⟩ := v
    obtain ⟨c, cs, he, -⟩ := witnessedDecodeForward_shape h
    rw [blockObj_eq] at he
    cases he

/-- **Relay of `K` under growing faults, with witness children.** A receiver honest at `d ≥ 0`
through its reading cut `j` admits to its `K` every block of a received forwarding envelope whose
contained wrappers were each admitted to `K` by their signer at a cut where it was honest, and
each carry a wrapper of every witness root of their block (read against the signer's kept state of
the parent), stamped no later than the carrying wrapper. No premise reads the receiver's `Σ.F`.

The traversal follows the envelope: the parent's wrapper and the witness wrappers are processed
before the child block, so at the child's call the receiver keeps its parent and, since honest
nodes record one state per kept block (`keptσ_eq_at`), every block its gate names. -/
theorem forward_receipt_kept_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x y : Fin sp.n} {j : Nat} {d : Time}
    (hd : 0 ≤ d) (hbj : ∀ k < j, tr.time k ≤ d) (hy : y ∈ H d)
    {io : VoteAuth sp.n binding} {hs : List (Header Info × Nat)} {u : Time} :
    ∀ (A : Blk sp) (o : Wire sp.n binding) (σ : State sp binding) (t : Time)
      (p : Option (Wire sp.n binding)) (r e : Nat),
      witnessedDecodeForward sp hs o = some (x, t, p, A) →
      DeliverSeq proposer tr dg io hs y u (visit io hs σ o).1 r e → e ≤ j → t ≤ u →
      (∀ q tq pq C, Model.Obj.Contains o q →
        witnessedDecodeForward sp hs q = some (x, tq, pq, C) →
          ∃ k, tr.KeptAt x k C ∧ x ∈ H (tr.time k) ∧
            ∀ pr, C.parent = some pr →
              ∀ w ∈ witnessRoots sp ((tr.state x (k + 1)).fg.keptσ pr) C,
                ∃ qw ∈ q.carried, ∃ tw pw W, witnessedDecodeForward sp hs qw = some (x, tw, pw, W) ∧
                  W.root = w ∧ tw ≤ tq) →
      A ∈ (tr.state y e).fg.keptSet := by
  intro A o
  induction hsz : sizeOf o using Nat.strong_induction_on generalizing A o with
  | h n ih =>
    intro σ t p r e hd' hseq hej htu hsource
    obtain ⟨k, hk, hxk, hwit⟩ := hsource o t p A (Model.Obj.Contains.refl _) hd'
    -- A carried wrapper whose visit ends by `b ≤ j` and whose stamp is at most `u` is kept by `b`.
    have sub : ∀ q ∈ o.carried, ∀ tq pq C (σq : State sp binding) a b,
        witnessedDecodeForward sp hs q = some (x, tq, pq, C) →
        DeliverSeq proposer tr dg io hs y u (visit io hs σq q).1 a b → b ≤ j → tq ≤ u →
        C ∈ (tr.state y b).fg.keptSet := by
      intro q hq tq pq C σq a b hdq hseqq hb htq
      have hlt : sizeOf q < n := by
        subst hsz
        obtain ⟨a, m, cs⟩ := o
        have := List.sizeOf_lt_of_mem (show q ∈ cs from hq)
        simp only [Model.Obj.mk.sizeOf_spec]
        omega
      exact ih _ hlt C q rfl σq tq pq a b hdq hseqq hb htq fun q' tq' pq' C' hc hdec =>
        hsource q' tq' pq' C' (Model.Obj.Contains.step hq hc) hdec
    obtain ⟨ws, ho⟩ := witnessedForwardObj_of_witnessedDecodeForward hs o x t p A hd'
    have hcarried : o.carried = p.toList ++ ws ++ [blockObj sp A] := by
      rw [ho]; rfl
    rw [ho] at hseq
    obtain ⟨m₁, m₂, σ₁, σ₂, σ₃, hpn, hps, hws, hblk⟩ := deliverSeq_forward_split hseq
    have hm₁₂ := (deliverSeq_cover hws).1
    have hm₂e := (deliverSeq_cover hblk).1
    have hbm₂ : ∀ m < m₂, tr.time m ≤ d := fun m hm => hbj m (by omega)
    have hR := reachable_upTo hrun hd hbm₂ hy
    -- The parent is kept by the receiver once the parent's wrapper is processed.
    obtain ⟨P, hpar, hP⟩ : ∃ P : Blk sp, A.parent = some P.root ∧
        P ∈ (tr.state y m₂).fg.keptSet := by
      rcases witnessedDecodeForward_parent_cases hd' with ⟨rfl, hgen⟩ |
        ⟨parent, pt, pp, P, rfl, hdec, hpar, -, -, hpt⟩
      · exact ⟨sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload, hgen,
          hR.tree_subset_kept (Store.accepted_tree sp.toParams _ _ _ hR).2.2.1⟩
      · have hm : parent ∈ o.carried := by simp [hcarried]
        have hPk := sub parent hm pt pp P σ₁ r m₁ hdec (hps parent rfl) (by omega)
          (hpt.trans htu)
        exact ⟨P, hpar, kept_mono_upTo hrun hbj hy hm₁₂ (by omega) hPk⟩
    -- The signer keeps `P` after its cut.
    obtain ⟨acc₀, hc₀, -, hpost₀⟩ := (RunTrace.keptAt_iff _ _ _ _).mp hk
    have hbk : ∀ m < k + 1, tr.time m ≤ tr.time k := fun m hm => hrun.time_mono (by omega)
    have hRx := reachable_upTo hrun (hrun.time_nonneg k) hbk hxk
    have hAx : A ∈ (tr.state x (k + 1)).fg.keptSet := by
      change (tr.state x (k + 1)).fg.kept A.root = some A
      rw [tr.state_succ_of_call hc₀]; exact hpost₀
    obtain ⟨Z, hZ, hpZ⟩ : ∃ Z : Blk sp, Z ∈ (tr.state x (k + 1)).fg.keptSet ∧
        A.parent = some Z.root := by
      rcases hRx.kept_step hAx with hg | ⟨Z, hZ, hpZ, -⟩
      · rw [hg, genesis_parent] at hpar; cases hpar
      · exact ⟨Z, hZ, hpZ⟩
    obtain rfl : Z = P := Compose.Growing.honestKept_root_inj hrun.toLocalRun hnc
      (Compose.Growing.mem_honestKept.2 ⟨x, k + 1, tr.time k, hrun.time_nonneg k, hbk, hxk, hZ⟩)
      (Compose.Growing.mem_honestKept.2 ⟨y, m₂, d, hd, hbm₂, hy, hP⟩)
      (Option.some.inj (hpZ.symm.trans hpar))
    have hσ := keptσ_eq_at hrun hnc hd hbm₂ hy (hrun.time_nonneg k) hbk hxk hP hZ
    -- Every block the gate names is kept by the receiver once the witness wrappers are processed.
    have hW : ∀ w ∈ Store.gated ((tr.state y m₂).fg.keptσ Z.root) A.fgView,
        ((tr.state y m₂).fg.kept w).isSome := by
      intro w hw
      by_cases hg : w = sp.genesisRoot
      · subst w
        have hgk := hR.tree_subset_kept (Store.accepted_tree sp.toParams _ _ _ hR).2.2.1
        change (tr.state y m₂).fg.kept
          (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root = some _ at hgk
        rw [show (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root =
          sp.toParams.genesisRoot from rfl] at hgk
        rw [hgk]; rfl
      have hwr : w ∈ witnessRoots sp ((tr.state x (k + 1)).fg.keptσ Z.root) A := by
        rw [← hσ]
        simp only [witnessRoots, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
        exact ⟨hw, hg⟩
      obtain ⟨qw, hqw, tw, pw, W, hdw, hWr, htw⟩ := hwit Z.root hpZ w hwr
      rw [← hWr]
      rw [hcarried] at hqw
      rcases List.mem_append.mp hqw with hqw | hqw
      · rcases List.mem_append.mp hqw with hqw | hqw
        · -- The witness is the parent.
          rcases witnessedDecodeForward_parent_cases hd' with ⟨rfl, -⟩ |
            ⟨parent, pt, pp, P', rfl, hdec, hpar', -, -, -⟩
          · cases hqw
          · obtain rfl : qw = parent := by simpa using hqw
            rw [hdec] at hdw
            simp only [Option.some.injEq, Prod.mk.injEq] at hdw
            obtain ⟨-, -, -, rfl⟩ := hdw
            have hroot : P'.root = Z.root := Option.some.inj (hpar'.symm.trans hpZ)
            rw [hroot, hP]; rfl
        · obtain ⟨σw, a, b, ha, hb, hseqw⟩ := deliverSeq_visitList_mem ws σ₂ hws qw hqw
          have hm : qw ∈ o.carried := by simp [hcarried, hqw]
          have hWk := sub qw hm tw pw W σw a b hdw hseqw (by omega) (htw.trans htu)
          rw [kept_mono_upTo hrun hbj hy hb (by omega) hWk]; rfl
      · obtain rfl := List.mem_singleton.mp hqw
        rw [witnessedDecodeForward_blockObj] at hdw
        cases hdw
    -- The receiver's call of `A`.
    have htime := (witnessedDecodeForward_child hd').2.trans htu
    have hslot' : A.slot ≤ sp.toParams.slotOf u := by
      apply Nat.le_findGreatest _ htime
      have hcast := (le_slotTime sp.toParams A.slot).trans htime
      exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
    obtain ⟨rest, hrest⟩ := visit_head io hs σ₃ (blockObj sp A (binding := binding))
    rw [hrest] at hblk
    obtain ⟨hcall, hlt⟩ := deliverSeq_block_call (witnessedDecodeForward_child hd').1 hblk
      (not_lt.mpr hslot')
    have hkept := receipt_kept_at hrun hnc hd hbj hy (by omega) hxk hk hpZ hP hW hcall
    exact kept_mono_upTo hrun hbj hy (Nat.succ_le_of_lt hlt) hej hkept

end Consensus.Goldilocks.Simulation

end
