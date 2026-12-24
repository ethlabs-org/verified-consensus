module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FinalizedCases
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # Run-level inputs of the carry step

The two branches of the vote-domain disjunction of the carry step (stock's `hdomain`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43), at an honest cast of `a` at event `j`
with the voter's finalized block `F` at cut `j`:
* `P ⪯ F`: the cast is above `P`, since its target extends the cast frame's finalized block, which
  descends from `F` (stock's first branch, FastVotes.lean:83-85);
* `F ⪯ P`: every block above `P` is above `F`, which supplies the ancestry premises of
  `RelayedResolved` and `LineSampled`. -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A finalized block is on a high lock's line** (stock's `hdomain`,
Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185). Let `P` be held by a node honest
at cut `i` at a state height above the reset height `H`, every attestation above `H` of a signer
honest at its release be sourced by a lock of `Q`, and every lock of `Q` at a cut up to `n` be
comparable with `P`. Let `st` be a part of the store of an honest node whose certificates above `H`
have rows released before `n`. Then its finalized block `F` is comparable with `P`
(`finalized_cases`):
* if a row above `H` names the justified block `J`, it is sourced by a lock on `P`'s line, so `J`,
  and with it `F ⪯ J`, is comparable with `P` (stock's high case, VoteDomain.lean:138-176);
* otherwise `F` is below `P`, as below every block above `H`. -/
theorem finalized_comparable_of_sources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hag : HeldCertsAgree r) {g : Time} {H : Nat}
    {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q H) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : H < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {k : Nat}
    (hy : HonestCut r y k)
    {st : Goldilocks.Store (Family.params (Reads.atCut r y k)).toParams (Header (Fintype.card V))}
    (hst : st.Reachable (epbsAC (Family.params (Reads.atCut r y k))).genesisPayload)
    (hsub : st.tree ⊆ (Reads.atCut r y k).node.fg.tree) {n : Nat}
    (hG : st.CertRows fun a => H < a.h → ReleasedBefore r g n a)
    (hlines : ∀ l m, m ≤ n → Q l m → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P st.F ∨ Goldilocks.Anc (HonestBlocks r) st.F P := by
  have hcoh := heldBlocks_coherent hv hnc
  have hH₁ : st.tree ⊆ HonestBlocks r := hsub.trans (store_subset_honestBlocks hv hy.1 hy.2)
  have hH₂ := store_subset_honestBlocks hv hi hx
  have hheld : st.tree ⊆ HeldBlocks r := fun _ h => honestBlocks_subset_held (hH₁ h)
  obtain ⟨hFm, hJm, hFJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hst
  rcases finalized_cases hv hnc hag hy hst hsub hG with
    ⟨a, hah, haT, j', hj', t, o, hs, ho, hom, hw⟩ | hlow
  · obtain ⟨l, hl, T, hT, hTr, L, hL, hLr, hTL⟩ :=
      attSourcedByLock_iff.mp hA j' _ t o hs ho hw a hom hah
    obtain rfl : T = st.J := hcoh.1 hT (hheld hJm) (hTr.trans haT)
    have hJP := comparable_of_anc_comparable hcoh.1 hTL
      (rootsComparable_iff.mp (hlines l (j' + 1) hj' hl) L hL hLr P
        (honestBlocks_subset_held (hH₂ hPx)) rfl)
    rcases comparable_of_anc_comparable hcoh.1 (hFJ.mono hheld) hJP with h | h
    · exact Or.inr ((store_anc_of_held_anc hcoh h hPx).mono hH₂)
    · exact Or.inl ((store_anc_of_held_anc hcoh h (hsub hFm)).mono
        (store_subset_honestBlocks hv hy.1 hy.2))
  · exact Or.inr ((hlow x i ⟨hi, hx⟩ P hPx hPh).mono hH₂)

/-- **The voter's finalized block is on a high lock's line**: `finalized_comparable_of_sources` at a
cut. -/
theorem voterFinalized_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedFrom r g rh aR u z) {Q : Lock → Nat → Prop}
    (hA : AttSourcedByLock r (resetCut r g) Q rh) {P : Beacon (Fintype.card V)} {x : V}
    {i : Nat} (hi : i ≤ r.2.events.length) (hx : r.2.point.HonestAt x (r.2.cutTime i))
    (hPx : P ∈ (Reads.atCut r x i).node.fg.tree)
    (hPh : rh < ((Reads.atCut r x i).node.fg.σ P.root).h) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) (hy : r.2.point.HonestAt y (r.2.cutTime j))
    (hlines : ∀ l n, n ≤ j → Q l n → RootsComparable r l.target.root P.root) :
    Goldilocks.Anc (HonestBlocks r) P (Reads.atCut r y j).node.fg.F ∨
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F P :=
  finalized_comparable_of_sources hv hnc hD.healthy.certsAgree hA hi hx hPx hPh ⟨hj, hy⟩
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1 (fun _ h => h)
    (hD.bound.certRows_atCut hv ⟨hj, hy⟩) hlines

/-- **An honest regular read of slot `s` counts an honest strict majority of its participants**
(stock's honest-participation count, Goldilocks/Lemmas/Growing/Healing/Clean/ResetSuppliers.lean,
`honest_votes_carry_reset_at`). Let an honest `v` record a regular tally `q` of slot `s ≥ 1` at
event `i`, with the GST `g` at or before `ts(s-1)` and the freeze `ts(s) + 3Δ` within the service
horizon `z`, and let `v`'s finalized block after the read be an ancestor of every honest block
named by an honest slot-`s` HEAD (stock's `hFB`, ResetSuppliers.lean:304-312), and let each such
block be of at most the ballot's slot, the ballot PENDING when equal (`headStamp`'s shape gate,
Spec/AC.lean:104-106; stock targets carry no status). Then a set `H` of `q`'s participants, more
than half of them, each has exactly one held ballot in `q`, of slot `s`, which is in `q`'s
resolved support and was emitted honestly at an event up to `i`. -/
def HonestReadMajority (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
    q.kind = .regular → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
        (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j ≤ i, EmittedAt r a j

theorem honestReadMajority_iff {g z : Time} : HonestReadMajority r g z ↔
    ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
      q.kind = .regular → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      (∀ a j, EmittedAt r a j → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j ≤ i, EmittedAt r a j :=
  Iff.rfl

/-- **`HonestViewMajority` with the target premises at horizon-honest signers only** (`hFB`
and the target shape for slot-`s` ballots whose signer is honest at the horizon). The proof uses
them only at the honest seats' casts; `HonestViewMajority` follows. -/
def HonestViewMajorityH (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
    r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
    q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
    (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
    ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
      (r.2.sel (.c1 s)).card < 2 * H.card ∧
      ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
          (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
          (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j

theorem honestViewMajorityH_iff {g z : Time} : HonestViewMajorityH r g z ↔
    ∀ (v : V) (i : Nat) (q : Tally (Fintype.card V)) (s : Nat), i < r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) → q ∈ Reads.talliesAt r v i →
      q.kind = .voter → q.slot = s → 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root →
          Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i + 1)).node.fg.F B) →
      (∀ a j, EmittedAt r a j → a.slot = s → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
        ∀ B ∈ HonestBlocks r, B.root = a.target.root →
          B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) →
      ∃ H ⊆ q.heads.participants, q.heads.participants.card < 2 * H.card ∧
        (r.2.sel (.c1 s)).card < 2 * H.card ∧
        ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
          ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
            (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
            (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j :=
  Iff.rfl

end Consensus.EpbsGoldilocks

end
