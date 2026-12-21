module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReaderCarrierFacts

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

/-- Later finalized ancestry authenticates the completed receipt traversal.
Fresh and already-held blocks both yield actual AC acceptance before the deadline. -/
theorem delivered_parent_first_reader_accepts_before (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i r j : Nat} {u D : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver (rho.key y) o u))
    (hir : i < r) (hrj : nativeCutMap S epochOf rho hn r ≤ j) (huD : u < D)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (B : Blk (S.params (pubOf E) hn)) (x : Fin (Fintype.card V)) (t : Time)
    (p : Option (Wire (Fintype.card V) S.vote))
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (x, t, p, B))
    (ht : t ≤ (stateAt S epochOf rho hn (rho.key y) i).envelope.now)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) q =
        some (x, tq, pq, C) →
      ∃ src : Store (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))
          (canonicalRegistry (Fintype.card V) epochOf),
        Store.Reachable AsChainShape.encodeAC
          (goldilocksNode (S.params (pubOf E) hn)).genesisPayload src ∧
        src.tree ⊆ U ∧ C ∈ src.tree)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  let st := stateAt S epochOf rho hn (rho.key y) i
  let post := NodeAsChainShape.visit
    (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
    (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
    (Model.digests rho.hash o) st o
  let q := nativeCutMap S epochOf rho hn i +
    (visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o).length
  have hq : q ≤ j := delivery_visit_before_reader S epochOf rho hn he hir hrj
  have heq : (nativeTrace S epochOf rho hn).state y q = post.node := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
      nativeTrace_delivery_visit S epochOf rho hn he
  have hsub : ((nativeTrace S epochOf rho hn).state y q).fg.tree ⊆ U :=
    (nativeTrace_tree_mono S epochOf rho hn y hq).trans hreader
  have hanc : Goldilocks.Anc U post.fg.F B := by
    have h := (nativeTrace_finalized_anc S epochOf rho hn y hq).mono hreader
    rw [heq] at h
    exact h.trans hFB
  have hclock : st.envelope.now < D :=
    (now_le_event S epochOf rho hn hv (rho.key y) he).trans_lt huD
  by_cases hb : B ∈ st.fg.tree
  · obtain ⟨k, hk, ha, ht⟩ := held_nativeACTrace_before S epochOf rho hn hv he huD B hg hb
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir.le).trans hrj), ?_, ht⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using ha
  · have hheld := delivered_parent_first_reader_held S epochOf rho hn he hU B x t p hd ht
      (j := q) le_rfl hsub hsource (by rwa [heq])
    have hpost : B ∈ post.fg.tree := by
      change B ∈ post.node.fg.tree
      rwa [← heq]
    have hcuts := List.mem_iff_getElem?.mp
      ((visit_mem_origin st st.envelope.voteIO
        (Model.digests rho.hash o) o B hpost).resolve_left hb)
    obtain ⟨k, hk, ha, ht⟩ := delivered_carrier_accepts_before S epochOf rho hn he B hcuts hir
        hclock
    refine ⟨k, hk.trans_le hrj, ?_, ht⟩
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using ha

/-- Holding service splits once into receipt traversal and self-publication.
The source boundary supplies its own prior-acceptance witness separately. -/
theorem carrier_service_reader_accepts_before_of_own (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {r j : Nat} {d t D : Time}
    {e : Model.Event V
        (dynastyProto S epochOf E).Object}
    (he : rho.events[r]? = some e)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v a).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot)
    (hh : rho.log.Held rho.point (rho.key y) o d)
    (hdD : d < D) (hDe : D ≤ e.time)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    (hrj : nativeCutMap S epochOf rho hn r ≤ j)
    (hown : v = rho.key y → ∃ k < j,
      (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
        (nativeACTrace S epochOf rho hn).time k < D)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v a).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨i, hir, u, hud, hservice⟩ := held_source_before_reader S epochOf rho hv he hh
    (hdD.trans_le hDe)
  have hb := carrier_decoded_child_held S epochOf rho hn hv v a ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v a hb hs
  rcases hservice with ⟨hsend, hrelease⟩ | hdelivery
  · have hkey := released_carrier_signer S epochOf rho hn hsend hrelease hd
    exact hown (rho.key.symm.injective hkey)
  · exact delivered_parent_first_reader_accepts_before S epochOf rho hn hv hdelivery hir hrj
      (hud.trans_lt hdD) hU B (rho.ownKey v) t p hd
      (receipt_source_clock S epochOf rho hn hv hdelivery (ha i u hdelivery)) hg hreader
      (carrier_source_stores S epochOf rho hn hv v a ho hsrc) hFB

end Consensus.Goldilocks.Dynasty.Simulation
