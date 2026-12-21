module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # A passed quorum has a row that its signer released while honest

The one use of `FaultyFail`. The holder of a block accepted every block of its chain itself, while
it was honest. At the acceptance of the block that completed a certificate the faulty were not a
quorum, so one signer was honest then, and so was honest when it signed. The signer may have turned
faulty since. The theorems assume only the FG projection of a run (`Growing.FGLocalRun`), so every
family that has one can use them. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}

/-- An attestation with `R`, in a block below `W` in the tree of `y` at cut `i`, that its signer
signed while honest. -/
def RunTrace.SignedRow (tr : RunTrace A) (H : Time → Set (Fin P.n)) (y : Fin P.n) (i : Nat)
    (W : A.Blk) (R : FG.Att P.n → Prop) : Prop :=
  ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
    ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)

theorem RunTrace.signedRow_iff {y : Fin P.n} {i : Nat} {W : A.Blk} {R : FG.Att P.n → Prop} :
    tr.SignedRow H y i W R ↔
      ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
        ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by rfl

/-- The FG projection of a run holds the FG states of its nodes while they are honest. -/
def RunTrace.StoresFG (tr : RunTrace A) (H : Time → Set (Fin P.n)) : Prop :=
  ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t → tr.projFG.store y i = (tr.state y i).fg

theorem RunTrace.storesFG_iff : tr.StoresFG H ↔
    ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      tr.projFG.store y i = (tr.state y i).fg := by rfl

/-- A local run's projection holds the FG states: an AC cut leaves them. -/
theorem Growing.LocalRun.storesFG (h : Growing.LocalRun proposer dg H sg tr ini) :
    tr.StoresFG H := by
  intro y i t ht hi hy
  have h := Compose.projFG_state (h.upTo ht) hy i
  rw [RunTrace.upTo_projFG, Trace.upTo_state tr.projFG y hi, Trace.upTo_state tr y hi] at h
  exact congrArg Prod.fst h

namespace FaultyFail

variable {b : Time} {U : Set A.Blk}

/-- The stored FG state of a node honest at `t` is reachable. -/
private theorem reachable (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) {y : Fin P.n}
    {k : Nat} {u : Time} (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) :
    (tr.projFG.store y k).Reachable A.genesisPayload := by
  have h := Store.store_reachable_of_exec (hr.exec_upTo hu) hy k
  rwa [FGTrace.store, Trace.upTo_state tr.projFG y hk] at h

/-- **A certificate on a held chain has a row signed while honest.** -/
theorem signedRow (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n} {S : Finset (Fin P.n)}
    (hd : d ++ [D] <+: ((tr.state y i).fg.σ W.root).chain) (hQ : P.quorum.On d S)
    {R : FG.Att P.n → Prop}
    (hS : ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (d ++ [D]), a.val = v ∧ R a) :
    tr.SignedRow H y i W R := by
  classical
  rw [RunTrace.signedRow_iff]
  rw [← RunTrace.storesFG_iff.1 hst y i t ht hi hy] at hW hd ⊢
  have up : ∀ {k}, k ≤ i → (FGTrace.store (tr.projFG.upTo t) y k) = tr.projFG.store y k :=
    fun hk => congrArg Prod.fst (Trace.upTo_state tr.projFG y fun q hq => hi q (by omega))
  have cases_ : ∀ {k : Nat} {X : A.Blk}, k ≤ i → X ∈ (tr.projFG.store y k).tree →
      X = P.genesisBlock A.genesisPayload ∨ ∃ m < k, tr.projFG.AcceptAt y m X := by
    intro k X hk hX
    exact (Store.tree_accepted (hr.upTo ht) hy (up hk ▸ hX)).imp_right
      fun ⟨m, hm, hX⟩ => ⟨m, hm, ((Trace.upTo_callAt tr.projFG).mp hX).2⟩
  have held : ∀ {k r : Nat} {Z : A.Blk}, k ≤ i → (tr.projFG.store y k).blocks r = some Z →
      (tr.projFG.store y i).blocks r = some Z ∧
        (tr.projFG.store y i).σ r = (tr.projFG.store y k).σ r := by
    intro k r Z hk hZ
    have h := Store.held_mono (hr.upTo ht) hy hk (Z := Z) (r := r) (by rw [up hk]; exact hZ)
    rwa [up le_rfl, up hk] at h
  have hR := reachable hr ht hi hy
  obtain ⟨Y, hY, C, hC, hp, hCD, hCW, rfl⟩ := ProtocolBlocks.held_prefix hR hW hd
  rcases cases_ le_rfl hC with rfl | ⟨k, hk, hacc⟩
  · cases hp
  have hyk := hr.antitone (hi k hk) hy
  have hk0 := hr.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hr.time_mono hq.le
  have hle1 : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq =>
    hr.time_mono (Nat.lt_succ_iff.1 hq)
  -- the parent is held at the acceptance, and the test read its chain
  have hstep : (tr.projFG.store y k).onBlock C = some (tr.projFG.store y (k + 1)) := by
    obtain ⟨rfl, hl⟩ := hacc
    rcases hr.exec k _ hl hyk with ⟨-, h, -⟩ | ⟨h, -⟩
    · change _ = some (tr.projFG.state _ (k + 1)).1
      rw [tr.projFG.state_succ_of_call ⟨rfl, hl⟩]
      exact h
    · cases h
  obtain ⟨pr, σ', -, hs, hp', -, hb, -⟩ := Store.onBlock_fields hstep
  obtain rfl : Y.root = pr := Option.some.inj (hp.symm.trans hp')
  obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.1 hs
  obtain rfl : Y' = Y := Option.some.inj ((held hk.le hY').1.symm.trans hY)
  have hF := h y k C Y' hyk ((hi k hk).trans htb) (Compose.projFG_callAt.1 hacc)
    (by rw [← RunTrace.storesFG_iff.1 hst y k _ hk0 hle hyk]; exact hY') hp
  rw [← RunTrace.storesFG_iff.1 hst y k _ hk0 hle hyk, ← (held hk.le hY').2] at hF
  obtain ⟨v, hvS, hv⟩ := exists_honest_of_not_on hF hQ
  have hvk : v ∈ H (tr.time k) := by simpa using hv
  -- after that acceptance the holder has the signer's row
  have hC1 : C ∈ (tr.projFG.store y (k + 1)).tree := by
    change _ = _
    rw [hb, Function.update_self]
  obtain ⟨a, ha, rfl, hRa⟩ := hS v hvS
  subst hCD
  rw [← ProtocolBlocks.held_chain_step hR hY hC hp, (held hk hC1).2] at ha
  obtain ⟨Z, hZ, hZC, haZ⟩ := ProtocolBlocks.held_chainAtts (reachable hr hk0 hle1 hyk) hC1 ha
  refine ⟨Z, (held hk hZ).1, (Anc.mono (fun _ h => (held hk h).1) hZC).trans hCW, a, haZ, hRa, ?_⟩
  rcases cases_ hk hZ with rfl | ⟨m, hm, hZm⟩
  · cases haZ
  have hmk := hr.time_mono (Nat.lt_succ_iff.1 hm)
  obtain ⟨j, hj, src, hs⟩ := hr.unforgeable y m a (hr.antitone hmk hyk) ⟨_, hZm, haZ⟩
    (hr.antitone hmk hvk)
  exact ⟨j, by omega, ⟨src, Compose.projFG_callAt.1 hs⟩,
    hr.antitone ((hr.time_mono hj.le).trans hmk) hvk⟩

variable {y : Fin P.n} {i : Nat} {t : Time}

/-- A held chain has left the height of `E` with a row on the entry of `E`. -/
theorem left_row (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {E W : A.Blk} (hE : E ∈ (tr.state y i).fg.tree) (hW : W ∈ (tr.state y i).fg.tree)
    (hEW : (tr.state y i).fg.Anc E W)
    (hlt : ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h) :
    tr.SignedRow H y i W fun a =>
      a.h = ((tr.state y i).fg.σ E.root).h ∧ a.T = ((tr.state y i).fg.σ E.root).Th := by
  have hR := reachable hr ht hi hy
  rw [RunTrace.storesFG_iff.1 hst y i t ht hi hy] at hR
  have hE1 := (FG.chain_invariants P.fg _ _ (ProtocolBlocks.held_certified hR hE).1).1
  obtain ⟨d, D, x, S, hd, hS, -, hv⟩ :=
    (ProtocolBlocks.held_certified hR hW).2.leaves _ hE1 hlt
  obtain ⟨τ, hτ, hQ, eh, eT⟩ : ∃ τ, P.fg.chainState d = some τ ∧ P.quorum.On d S ∧
      τ.h = ((tr.state y i).fg.σ E.root).h ∧ τ.Th = x := by
    rcases hS with ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ | ⟨τ, _, h, _, hQ, e₁, e₂, _⟩ <;>
      exact ⟨τ, h, hQ, e₁, e₂⟩
  obtain ⟨Y, hY, C, hC, hp, -, hCW, rfl⟩ := ProtocolBlocks.held_prefix hR hW hd
  obtain rfl := Option.some.inj ((ProtocolBlocks.held_certified hR hY).1.symm.trans hτ)
  have hYW : (tr.state y i).fg.Anc Y W := .head ⟨hY, hC, hp⟩ hCW
  have hx : x = ((tr.state y i).fg.σ E.root).Th := by
    rcases Anc.total (Store.accepted_tree _ _ _ _ hR).2.1 hEW hYW with h | h
    · exact eT.symm.trans (Healing.Th_eq_of_anc hR h eh)
    · exact eT.symm.trans (Healing.Th_eq_of_anc hR h eh.symm).symm
  exact h.signedRow hr hst ht htb hi hy hW hd hQ (hx ▸ hv)

/-- The cached justified and finalized blocks are genesis or have a target vote. -/
theorem cache_row (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk), X.root = P.genesisRoot ∨
      ∃ W ∈ (tr.state y i).fg.tree,
        tr.SignedRow H y i W fun a => a.T = X.root ∧ a.timeout = false := by
  have hR := reachable hr ht hi hy
  rw [RunTrace.storesFG_iff.1 hst y i t ht hi hy] at hR
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hR
  rintro X (rfl | rfl)
  · obtain ⟨hc, hC⟩ := ProtocolBlocks.held_certified hR hBJ
    rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ BJ.root).hj with h0 | h0
    · exact .inl (hJ ▸ (FG.chain_invariants P.fg _ _ hc).2.2.2.1 h0)
    · obtain ⟨d, D, S, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := hC.justified h0
      exact .inr ⟨BJ, hBJ, h.signedRow hr hst ht htb hi hy hBJ hd hQ fun v hvS =>
        (hv v hvS).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1.trans hJ, h.2.2.2.2⟩⟩
  · obtain ⟨hc, hC⟩ := ProtocolBlocks.held_certified hR hBF
    rcases Nat.eq_zero_or_pos ((tr.state y i).fg.σ BF.root).hF with h0 | h0
    · exact .inl (hF ▸ (FG.chain_invariants P.fg _ _ hc).2.2.2.2.1 h0)
    · obtain ⟨d, D, S, hd, ⟨_, _, _, _, hQ, _⟩, hv⟩ := hC.final_justified h0
      exact .inr ⟨BF, hBF, h.signedRow hr hst ht htb hi hy hBF hd hQ fun v hvS =>
        (hv v hvS).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.1.trans hF, h.2.2.2.2⟩⟩

end FaultyFail

end Consensus.Goldilocks

end
