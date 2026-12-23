module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockFloorGlobal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.LockKeepGlobal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage lock bases and extending majorities

* `ExtendingMajorityAt tr H K B q d`: the extending majority of label `q`, with the opponents
  charged at `d` in the slot-`q` committee of `K` (`(H d)ᶜ` and the slot-`q` casters honest at `d`
  whose vote does not extend `B`).

The receiver service after GST, `ReceiverServiceAfterAt`, is in `Outage/Service`. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)


section VoteCompat

variable {FGP : Type} {n : Nat}

/-- The head of the vote `v` is a block of `U` compatible with `B` (the conclusion of
`Growing.outage_s5_step_at_with`: regression votes with head below `B` satisfy it). -/
def VoteCompat (U : Set (AC.Blk n FGP)) (v : Vote n) (B : AC.Blk n FGP) : Prop :=
  ∃ Hd ∈ U, Hd.root = v.head ∧ Compatible U Hd B

theorem voteCompat_iff {U : Set (AC.Blk n FGP)} {v : Vote n} {B : AC.Blk n FGP} :
    VoteCompat U v B ↔ ∃ Hd ∈ U, Hd.root = v.head ∧ Compatible U Hd B :=
  Iff.rfl

/-- A vote that extends `B` is compatible with it. -/
theorem _root_.Consensus.Goldilocks.AC.VoteExtends.voteCompat {sp : ACParams}
    {U : Set (AC.Blk sp.n FGP)} {v : Vote sp.n} {B : AC.Blk sp.n FGP}
    (h : AC.VoteExtends U v B) : VoteCompat U v B :=
  let ⟨Hd, hHd, hr, hB⟩ := h
  ⟨Hd, hHd, hr, Or.inr hB⟩

end VoteCompat

end Consensus.Goldilocks.Compose

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}

/-- The base of the label-`(j₀ − 1)` protection at `x`'s update at cut `c`: root cover, or a
fresh lock of label `j` and expiry `j + k` on a frame block above `P`. -/
def PrevBaseAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (P : AC.Blk sp.n (List (FG.Att sp.n)))
    (j : Nat) (x : Fin sp.n) (c : Nat) (ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))) :
    Prop :=
  Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
    ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks

/-- The base of the label-`j₀` protection at `x`'s first label-`j₀` update at cut `c`: root
cover, or a fresh label-`j` lock of expiry `j + k` on a frame block above `P`. -/
def CoverBaseAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (P : AC.Blk sp.n (List (FG.Att sp.n)))
    (j : Nat) (x : Fin sp.n) (c : Nat) (ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))) :
    Prop :=
  Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
    ∃ L f, ℓ.frame.Anc P L ∧
      (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks

theorem prevBaseAt_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {j : Nat} {x : Fin sp.n} {c : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} :
    PrevBaseAt tr H P j x c ℓ ↔ Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
      ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc P L ∧
        (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks :=
  Iff.rfl

theorem coverBaseAt_iff {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {j : Nat} {x : Fin sp.n} {c : Nat}
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} :
    CoverBaseAt tr H P j x c ℓ ↔ Anc (tr.HonestBlocksAt H) P (tr.state x c).fg.F ∨
      ∃ L f, ℓ.frame.Anc P L ∧
        (⟨L.root, j, f, j + sp.k⟩ : AC.Lock) ∈ (tr.state x (c + 1)).ac.locks :=
  Iff.rfl

variable {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

/-- The slot-`q` casters still honest at `d` (and honest at their cast) whose vote extends `B`. -/
def ExtendingCastersAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (q : Nat) (d : Time) : Set (Fin sp.n) :=
  {x | x ∈ H d ∧ ∃ k e, HVoteAt tr H x k e ∧ e.msg.slot = q ∧
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B}

/-- The validators compromised by `d`, and the slot-`q` casters still honest at `d` whose vote
does not extend `B`. -/
def OpponentsAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (B : AC.Blk sp.n (List (FG.Att sp.n))) (q : Nat) (d : Time) : Set (Fin sp.n) :=
  (H d)ᶜ ∪ {x | x ∈ H d ∧ ∃ k e, HVoteAt tr H x k e ∧ e.msg.slot = q ∧
    ¬ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B}

/-- **The extending majority of label `q` charged at `d`**: the extending casters still honest
at `d` outnumber the opponents at `d` in the slot-`q` committee of `K`. -/
def ExtendingMajorityAt (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (K : AC.CommitteeDict sp.n) (B : AC.Blk sp.n (List (FG.Att sp.n))) (q : Nat) (d : Time) :
    Prop :=
  (K.committee q ∩ OpponentsAt tr H B q d).ncard < (ExtendingCastersAt tr H B q d).ncard

theorem extendingCastersAt_iff {B : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d : Time}
    {x : Fin sp.n} :
    x ∈ ExtendingCastersAt tr H B q d ↔ x ∈ H d ∧ ∃ k e, HVoteAt tr H x k e ∧
      e.msg.slot = q ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B :=
  Iff.rfl

theorem opponentsAt_iff {B : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d : Time}
    {x : Fin sp.n} :
    x ∈ OpponentsAt tr H B q d ↔ x ∈ (H d)ᶜ ∨ (x ∈ H d ∧ ∃ k e, HVoteAt tr H x k e ∧
      e.msg.slot = q ∧ ¬ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B) :=
  Iff.rfl

theorem extendingMajorityAt_iff {K : AC.CommitteeDict sp.n} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {q : Nat} {d : Time} :
    ExtendingMajorityAt tr H K B q d ↔
      (K.committee q ∩ OpponentsAt tr H B q d).ncard < (ExtendingCastersAt tr H B q d).ncard :=
  Iff.rfl

end Consensus.Goldilocks.Compose.Growing

end
