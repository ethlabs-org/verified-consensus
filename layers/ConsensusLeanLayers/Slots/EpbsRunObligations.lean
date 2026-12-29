module
public import ConsensusLeanLayers.Slots.EpbsRun

@[expose] public section

/-! # A run of today's ePBS engine is a run of the paper level: the statement

`EngineRuns` is the statement, for the run that `EpbsRun` reads off. With it the claims of
`Combined/TodayEpbsQuick` hold in the engine, for its nodes and for its payload committees. It is
proved in `EpbsEngine`. Not stated here: which situations give good slots, and that what users see
is what a node confirms. -/

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- **A run of the engine**, whatever its quorum rule: it follows the rules, no signature is forged
and no two observed headers have one digest. -/
structure Faithful : Prop where
  valid : r.2.StructuralValid
  signed : ¬ r.2.Forgery
  digests : ¬ r.2.HashCollision

/-- **The runs that this is about**: also, the quorums are today's. -/
structure Clean : Prop extends Faithful r where
  quorum : ∀ gp, ep.quorum gp = .stock gp.n gp.hn

instance : Coe (Clean r) (Faithful r) := ⟨Clean.toFaithful⟩

variable [Nonempty V]

/-- **A run of today's ePBS engine is a run of `Combined/TodayEpbsQuick`**, and its payload
committees follow the rules of `Combined/TodayEpbsMembers`. More than a third of the validators stay
honest. The look-ahead covers the 4 delays from the read of the voters to the count. With a
look-back this covers the 2 delays before the read. -/
def EngineRuns : Prop := ∀ c W η : Time, Clean r → 4 * r.1.ΔAC ≤ W → (η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) →
  3 * (honest r)ᶜ.ncard < 2 * Nat.card V → ∃ _ : Ordered r,
    let R := run r c W η
    let Φ := fun v t => (knows r v t).limits (record r)
    let G := TodayEpbsQuick.protocol slot Slots.Name.root ep.k ep.c (committee r c W η) Φ R (mail r)
      (quick r)
    TodayEpbsQuick.Runs ep.k ep.c (committee r c W η) slot Slots.Name.root R (mail r) (record r)
        justified (knows r) (honest r) (quick r) ∧
      Reports slot Slots.Name.root Φ R (mail r)
          (TodayEpbsQuick.memberLocks ep.k ep.c (committee r c W η) Φ G.ballot R (quick r))
          (members r c W η) ∧
        ∀ s, (params r).committeeSize = (committee r c W η s).ncard

end Consensus.Layers.Slots.EpbsRun
end
