module
public import ConsensusLeanLayers.Combined.TodayFinality
public import ConsensusLeanLayers.Optimistic.Recovery

@[expose] public section

/-! # Finality keeps growing with optimistic confirmation: the statement

`Combined/TodayFinality` for the level with early confirmations. The claim is the same, with the
same numbers. Three things about locks change (`signerLocks`):

* **A validator can sign with an optimistic lock**, already 1 delay into its slot, or at its start
  if it is the whole committee (`Quick.signs`). Such a lock is a fast lock for the source, and it is
  on one chain with the others, so it can only bring the source higher. The votes for it do no harm:
  when the next leader proposes, three quarters of a committee have voted for the block, so his
  block extends it.
* **The count writes its new lock where no lock is against it**, also none from an early
  confirmation. A leader's block for which all have voted is below all of these.
* **Each early confirmation moves the locks.** So a validator signs at or above a block only if the
  block has fitted what it knew at these moments too. -/

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Today

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **The fast locks that node `v` writes** when it counts slot `j` (`Quick.counted`). `T` are its
locks at the count, where its limits move them. If the count has no result it writes none. `e` says
how new locks last, and `b` what a voter does with proposals. -/
noncomputable def newLocks (k c : Nat) (committee : Nat → Set V) (Φ : V → Nat → Limits B)
    (e : Fresh B) (b : Ballot V B) (q : Quick V B) (r : Run V B) (v : V) (j : Nat) :
    Set (Lock B) :=
  let size := fun (_ : Nat) (A : Set V) => A.ncard
  let Λ := locks size committee k c
  let T := ((q v (j + 1) 2).foldl (Stock.write e (j + 1))
    (q.after Λ Φ e b r v j (q.stock Λ Φ e b r v j))).stored (Φ v (4 * j + 6))
  {L ∈ Lock.backTo (fun X => ∀ M ∈ T.all, OneChain X M.block) ''
    fastLocks size committee e.last j (fun i _ => r.notes v i) T.older | L.block ≠ ⊥}

/-- **The locks of this level**, for signing. -/
noncomputable def signerLocks (k c : Nat) (committee : Nat → Set V) (rank : B → Nat)
    (f : Record V B) (K : V → Nat → Known B) (q : Quick V B) (r : Run V B) : SignerLocks V B :=
  let Φ := fun v t => (K v t).limits f
  { holds := q.signs (goldilocks k c committee rank Φ r.domain q) r
    writes := fun v j C => ∃ L ∈ newLocks k c committee Φ (.fast k c) twoProposals q r v j,
      C ≤ L.block
    early := fun v s => {l | ∃ w ∈ q.all v s, l = w.limits} }

/-- **Finality keeps growing**, as in `Today.FinalityGrows`, if the others are few in every
committee from slot `g` on. -/
def FinalityGrows (V B : Type) [PartialOrder B] [OrderBot B] (k c : Nat) : Prop :=
  ∀ (committee : Nat → Set V) (rank : B → Nat) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (honest : Set V) (q : Quick V B)
    (e : FinalityRun V B) (g H a z : Nat),
      let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain q
      let o := q.outcome P r
      Runs k c committee rank r f justified K honest q → (∀ s, (committee s).Nonempty) →
        Today.FewOthers committee r g →
        Growing committee (signerLocks k c committee rank f K q r) r f justified K honest e g z →
          Renewed f P q r g H a o → Finalizes o r f K e g a z

end Consensus.Layers.Optimistic
end
