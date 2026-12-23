module
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
import ConsensusLean.Lemmas.Model.OneRun

public section

/-! # Correct while the validator set changes, in the groups of `Spec/Correct`

`Split.Correct` says what `TableRule.Correct` says, with the guarantees in the groups of a fixed
validator set (`AlwaysRun`, `SleepyRun`, `HealthyRun`) instead of the property table, and on every
run, also one with a forged signature. The proofs establish this form; `Split.Correct.table` gives
the stated one. -/

namespace Consensus.Goldilocks.TableRule.Split
noncomputable section
open Model FG

section Run

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (L : Leaders F) (K : Advert) (M : Mechanism) (D : K.Idx → Nat → Nat)
  (N : Host F (pubOf E)) (rho : Run F E)

/-- What is true of the requests on every run. -/
structure RequestsKept : Prop where
  /-- An honest proposer makes up no request: its block carries only what its own inbox gave it from
  time zero to the block's slot.
  The proposer is excused only if its key was already compromised when the block was held; from
  then on the key can sign blocks for past slots. -/
  included : (∀ v i, HonestCut rho v i → ∀ B, (nodeAt N rho v i).fg.blocks B.root = some B →
    B.parent.isSome → ∀ k, k.val = B.proposer.val → rho.point.HonestAt (rho.key k) (rho.cutTime i) →
      ∀ x ∈ Blocks.decodeTxs B.input, ∃ s, 0 ≤ s ∧ s ≤ N.P.slotTime B.slot ∧
        x ∈ rho.inbox (rho.key k) s) ∨
    rho.Forgery ∨ rho.HashCollision
  /-- The final read contains every transaction of the finalized chain's inputs. -/
  read : ∀ g, O.output .final = some g → (∀ v i, HonestCut rho v i →
    ∀ x ∈ txs (finalChain (nodeAt N rho v i)), x ∈ rho.readIdx g v i) ∨ rho.HashCollision

/-- What is true of a changing validator set on a healthy run. -/
structure SetCorrect : Prop where
  /-- Every request submitted to an honest awake node is on the finalized chain of every ready node
  by the final deadline. -/
  requested : ∀ i gst, HealthyService L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ x t t', rho.point.SubmittedToSome x t →
      (Valset.Request.decode (Fintype.card V) x).isSome →
      max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (K.params.latency .final i) ≤ t' →
      t' ≤ rho.horizon → ∀ v, rho.point.Ready (delays rho K.params.catchUp) v t' →
        x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))
  /-- **Every request takes effect by its deadline.** Once an honest node has a chain finalized,
  every table of every ready node's head applies all its requests, in the chain's order and before
  any other, from the deadline on. -/
  effective : ∀ i gst, HealthyService L K rho gst → FaultsBelow K M N rho →
    LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
    ∀ u k v j, HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      takesEffect K M D N rho i gst u k ≤ rho.cutTime j →
      tablesOf M N (headAt N rho v j) ≠ [] ∧ ∀ H ∈ tablesOf M N (headAt N rho v j),
        requests (finalChain (nodeAt N rho u k)) <+: H

end Run

/-- The rules of a run, and cryptography did not fail. -/
abbrev Clean {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (rho : Run F E) : Prop :=
  rho.StructuralValid ∧ ¬ rho.Forgery ∧ ¬ rho.HashCollision

/-- Changes really happen, on clean runs: a fresh positive deposit and a fresh exit take effect, and
the sleepy and outage regimes occur on runs that use changed tables, in the outage before its
stable output is read. In `beyond`, a healthy run goes on while the faulty are `β` or more of all
validators by number: after some have exited, the bound is on those that remain. -/
structure ChangesOccur {O : OutputSchema} {F : ProtocolFamily O} (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub)
    (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V) : Prop where
  deposit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho fun k => ∃ a, 0 < a ∧ k = .deposit a
  exit : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    TakesEffect L K M D (N (pubOf E) hn) rho (· = .exit)
  sleepy : ∃ (E : Env V) (rho : Run F E), Clean rho ∧
    (weighted L K M N).sleepy rho ∧ TablesUsed M (N (pubOf E) hn) rho rho.horizon
  outage : ∃ (E : Env V) (rho : Run F E) (T b₀ b₁ : Time), Clean rho ∧
      (weighted L K M N).outage rho T b₀ b₁ ∧ TablesUsed M (N (pubOf E) hn) rho T
  beyond : ∃ (E : Env V) (rho : Run F E) (i : K.Idx) (g : Time) (v : V) (j : Nat),
    Clean rho ∧ (weighted L K M N).healthy rho g ∧
      LedOn L K rho .final i (readyFrom K rho g) rho.horizon ∧
      (∃ c b, FirstAccepts (N (pubOf E) hn) rho v j c b) ∧
      healFrom K rho .final i g ≤ rho.cutTime (j + 1) ∧
      K.params.β * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ)

/-- **Correct while the validator set changes by `M`**, with the guarantees in the groups of
`Spec/Correct`. -/
structure Correct {O : OutputSchema} {F : ProtocolFamily O}
    (txs : ∀ pub, (F pub).Object → List Tx) (L : Leaders F) (K : Advert)
    (M : Mechanism) (D : K.Idx → Nat → Nat) (N : ∀ pub : Public, 1 ≤ pub.n → Host F pub) :
    Prop where
  admissible : K.params.Admissible
  optimal : K.params.OptimalFaultTolerance
  serves : (O.output .final).isSome
  forward : M.Forward
  counts : ∀ pub hn, (N pub hn).P.n = pub.n ∧ (N pub hn).P.fg.quorum = M.quorum (N pub hn).P.fg
  runs : ∀ (V : Type) [Fintype V] [DecidableEq V] (hn : 1 ≤ Fintype.card V),
    (∀ (E : Env V) (rho : Run F E), rho.StructuralValid →
      AlwaysRun rho (txs (pubOf E)) (WeightAccountable K M (N (pubOf E) hn) rho) ∧
      RequestsKept (N (pubOf E) hn) rho ∧
      (SleepyRun L K rho ((weighted L K M N).sleepy rho) ((weighted L K M N).outage rho) ∧
        HealthyRun L K rho ((weighted L K M N).healthy rho) ∧
        SetCorrect L K M D (N (pubOf E) hn) rho ∨ rho.Forgery ∨ rho.HashCollision)) ∧
    (K.params.Room (Fintype.card V) →
      Occurs L K (weighted L K M N) V ∧ ChangesOccur L K M D N V hn)

section Table

variable {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert} {M : Mechanism}
  {D : K.Idx → Nat → Nat}

/-- The two parts about requests give the stated one, on a run without a forged signature. -/
theorem setCorrect {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {N : Host F (pubOf E)}
    {rho : Run F E} (hf : ¬ rho.Forgery) (k : RequestsKept N rho)
    (r : SetCorrect L K M D N rho ∨ rho.HashCollision) : TableRule.SetCorrect L K M D N rho where
  included := k.included.imp_right fun h => h.resolve_left hf
  read := k.read
  requested i gst h b l := r.imp_left fun q => q.requested i gst h b l
  effective i gst h b l := r.imp_left fun q => q.effective i gst h b l

theorem ChangesOccur.table {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} {V : Type} [Fintype V]
    [DecidableEq V] {hn : 1 ≤ Fintype.card V} (h : ChangesOccur L K M D N V hn) :
    TableRule.ChangesOccur L K M D N V hn := by
  obtain ⟨⟨E₁, r₁, c₁, t₁⟩, ⟨E₂, r₂, c₂, t₂⟩, ⟨E₃, r₃, c₃, t₃⟩, ⟨E₄, r₄, T, b₀, b₁, c₄, t₄⟩,
    ⟨E₅, r₅, i, g, v, j, c₅, t₅⟩⟩ := h
  exact ⟨⟨E₁, r₁, ⟨c₁.1, c₁.2.1⟩, c₁.2.2, t₁⟩, ⟨E₂, r₂, ⟨c₂.1, c₂.2.1⟩, c₂.2.2, t₂⟩,
    ⟨E₃, r₃, ⟨c₃.1, c₃.2.1⟩, c₃.2.2, t₃⟩, ⟨E₄, r₄, T, b₀, b₁, ⟨c₄.1, c₄.2.1⟩, c₄.2.2, t₄⟩,
    ⟨E₅, r₅, i, g, v, j, ⟨c₅.1, c₅.2.1⟩, c₅.2.2, t₅⟩⟩

/-- **The stated form follows.** -/
theorem Correct.table {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub}
    {txs : ∀ pub, (F pub).Object → List Tx} (H : Correct txs L K M D N) :
    TableRule.Correct L K M D N := by
  refine ⟨H.admissible, H.optimal, H.serves, H.forward, H.counts, fun V _ _ hn =>
    ⟨fun E rho hv => ?_, fun hr => ((H.runs V hn).2 hr).imp_right ChangesOccur.table⟩⟩
  obtain ⟨a, k, r⟩ := (H.runs V hn).1 E rho hv.toStructuralValid
  exact ⟨.of_groups hv a (r.imp_left fun q => ⟨q.1, q.2.1⟩),
    setCorrect hv.unforged k (r.imp (fun q => q.2.2) fun h => h.resolve_left hv.unforged)⟩

end Table
end
end Consensus.Goldilocks.TableRule.Split
end
