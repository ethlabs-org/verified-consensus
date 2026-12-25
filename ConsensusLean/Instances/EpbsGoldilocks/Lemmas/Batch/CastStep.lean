module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The next-slot cast step

An honest HEAD cast of a slot after the candidate's names a node at or above the candidate
`⟨b, i⟩` (`castBallot_above`), in the honest refined tree. It instantiates
`AC.tryHead_target_extends` at the cast: the voter's store at the call (`Family.castStore_in_cut`)
and the state the emitting `tryHead` reads (`walkInput_of_head_cast_lower`). The walk domain and the
readiness of the line are asked of every store and state that the cast can have read (`CastRead`),
so that any regime can supply them. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

/-- **The walk domain recorded at `t` holds the line up to `x`**: every node between the finalized
root and `x`. -/
def AC.LineWalked (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (x : Node) : Prop :=
  ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
    ∀ y, Extends Φ ⟨Φ.F.root, .pending⟩ y → Extends Φ y x → d y

theorem AC.lineWalked_iff {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time} {x : Node} :
    AC.LineWalked sp A Φ t x ↔
      ∀ a d, (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
        ∀ y, Extends Φ ⟨Φ.F.root, .pending⟩ y → Extends Φ y x → d y := Iff.rfl

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **What a cast can have read.** `st` and `A` are a store and a pre-cast state that the cast of
`v` at event `j` with the tally `q` can have read: `st` lies between `v`'s stores at the cuts around
the event, agrees with the later one on ancestry and FG states, and has the tally's frame; `A` keeps
the pools of the cut before the event and is the input of the recorded walk. -/
structure CastRead (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (q : Tally (Fintype.card V))
    (st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V)))
    (A : State (Fintype.card V)) : Prop where
  reachable : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload
  bound : BoundTree st.tree
  frame : q.frame = eraseFrame st.toFrame
  lower : (Reads.atCut r v j).node.fg.tree ⊆ st.tree
  upper : st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree
  floor : (Reads.atCut r v (j + 1)).node.fg.Anc st.F (Reads.atCut r v (j + 1)).node.fg.F
  anc : ∀ X ∈ st.tree, ∀ Y ∈ st.tree, (Reads.atCut r v (j + 1)).node.fg.Anc X Y → st.Anc X Y
  state : ∀ B ∈ st.tree, st.σ B.root = (Reads.atCut r v (j + 1)).node.fg.σ B.root
  blocks : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
    e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks
  envelopes : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes
  observations : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations
  walk : WalkInput (Family.params (Reads.atCut r v j)) q false A

/-- A block of the read store below which the voter's finalized block lies after the event is above
the store's finalized block. -/
theorem CastRead.anchored {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    {A : State (Fintype.card V)} (h : CastRead r v j q st A) {b : Beacon (Fintype.card V)}
    (hb : b ∈ st.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b) :
    st.Anc st.F b :=
  h.anc _ (Goldilocks.Store.cache_invariants _ _ _ st h.reachable).1 _ hb (h.floor.trans hbF)

/-- **An honest next-slot cast is at or above the candidate `⟨b, i⟩`.** Let `v`, honest after event
`j`, emit the HEAD `a` with the tally `q` at `j`, with `b` held before the event, above the voter's
finalized block after it, and of an earlier slot (two slots earlier for a resolved `i`). Given the
candidate's line in the walk domain and its FULL nodes sampled before the deadline, for every store
and state the cast can have read, a seat quorum of held, resolved, unique votes at or above the
candidate in the recorded views, and the recorded walk anchor on its line, `a`'s target is at or
above the candidate. -/
theorem castBallot_above (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} {i : Status} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b)
    (hbs : b.slot < (Family.params (Reads.atCut r v j)).slot q.time)
    (hi : i ≠ .pending → b.slot + 1 < (Family.params (Reads.atCut r v j)).slot q.time)
    (hRead : let sp := Family.params (Reads.atCut r v j)
      ∀ st A, CastRead r v j q st A →
        AC.LineWalked sp A (eraseFrame st.toFrame) q.time ⟨b.root, i⟩ ∧
        ∀ C ∈ (eraseFrame st.toFrame).tree,
          Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, i⟩ →
          ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (seats Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ seats)
    (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : q.heads.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, i⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hAnchor : ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, i⟩ x ∨ Extends q.frame x ⟨b.root, i⟩) :
    RunExtends r ⟨b.root, i⟩ a.target := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hFF, hanc, hσ⟩ := Family.castStore_in_cut hq ha
  obtain ⟨A, ⟨-, l2, l3, l4⟩, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hR : CastRead r v j q st A := ⟨hr, hbt, hf, hlo, hhi, hFF, hanc, hσ, l2, l3, l4, hWI⟩
  have hbst : b ∈ st.tree := hlo hb
  have hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, ⟨hbst, hR.anchored hbst hbF⟩, rfl⟩
  obtain ⟨hDom, hReady⟩ := hRead st A hR
  -- the recorded views and walk domain are the walk's
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hWI).1
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hAnchor hVotes
  have hext := AC.tryHead_target_extends (A := A) (t := q.time) (b := eraseBlock b)
    (AC.erase_finite hr) (AC.erase_injOn hr) (AC.erase_F_mem hr) hbΦ hbs hi
    (AC.erase_anchored hbt _ ⟨_, hbΦ, rfl⟩) seats Hn hHs hFault (hV ▸ hPart) (hV ▸ hVotes)
    (fun x d hd => ⟨hAnchor x d (hwd.symm.trans hd), hDom x d hd⟩) (AC.erase_anchored hbt) hReady
    self e (hf ▸ he) a hem
  have hsub := store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length from hjl) hvh
  exact runExtends_of_local hsub (hsub (hhi hbst)) (localExtends_iff.mpr
    (extends_of_erase (Ψ := st.toFrame)
      (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
      (fun X hX => hhi hX.1) hext))

end Consensus.EpbsGoldilocks

end
