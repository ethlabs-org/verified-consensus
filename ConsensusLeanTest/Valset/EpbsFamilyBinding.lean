module
public import ConsensusLean.Dynamic.Lemmas.FamilyRequest
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Composition.RequestSource

/-! # The ePBS request source instantiates the family request binding

A weighted ePBS family adds observation readers to the unchanged ePBS protocol, so its weighted
system has exactly the runs and output identifiers of `epbsSystem` (`rfl`). The model-owned
beacon request source then fits `FamilyRequestBinding` with `root := B.root` and
`input := B.input`. Under the binding and the execution extraction, the adapter's decoder
decodes exactly the source's requests along the read, and a decoder whose input is empty cannot
satisfy the binding at a read whose source holds a beacon request. -/

@[expose] public section
namespace Consensus.EpbsGoldilocks.FamilyBindingTest
noncomputable section
open Valset

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Observation readers for the ePBS protocol of each population. -/
abbrev EpbsWeights (ep : EpbsParams) :=
  (pub : Model.Public) → StateWeights (Fin pub.n) epbsSchema.Id (epbsFamily ep pub).State

/-- The weighted ePBS family with observation readers `w`; each population's protocol is the
ePBS protocol itself. -/
abbrev epbsWFamily (ep : EpbsParams)
    (w : EpbsWeights ep) : Model.WProtocolFamily epbsSchema :=
  fun pub => { toProtocol := epbsFamily ep pub, weights := w pub }

/-- The weighted ePBS system has exactly the runs of `epbsSystem`. -/
theorem wsys_run_eq
    (w : EpbsWeights ep) :
    (Model.wsysOf epbsSchema (epbsWFamily ep w) V).Run = (epbsSystem ep V).Run :=
  rfl

/-- The weighted ePBS system has the ePBS output schema. -/
theorem wsys_schema_eq
    (w : EpbsWeights ep) :
    (Model.wsysOf epbsSchema (epbsWFamily ep w) V).schema = (epbsSystem ep V).schema :=
  rfl

/-- Under the binding with the beacon request source and the execution extraction, the requests
the adapter's root-keyed input decodes along the source are exactly the source's requests. -/
theorem familyRequestBinding_adapterRequests
    {w : EpbsWeights ep}
    {I : Interface (Model.wsysOf epbsSchema (epbsWFamily ep w) V)}
    (B : ExecutionBinding (Model.wsysOf epbsSchema (epbsWFamily ep w) V) I)
    {r : (Model.wsysOf epbsSchema (epbsWFamily ep w) V).Run}
    (h : FamilyRequestBinding _ I (fun b : Beacon (Fintype.card V) => b.root)
      (fun b : Beacon (Fintype.card V) => b.input) (beaconRequestSource (ep := ep)) r)
    {g : epbsSchema.Id} {v : V} {i : Nat}
    (hi : i ≤ ((Model.wsysOf epbsSchema (epbsWFamily ep w) V).trace r).cuts) :
    adapterRequests (B.decoder r).input (beaconRequestSource r g v i) =
      beaconRequests (beaconRequestSource r g v i) := by
  obtain ⟨hread, hfin, hreq⟩ := h g v i hi
  have hproj := B.requestProjection r (I.readChain r g v i)
  rw [← hfin, hreq, (B.extraction r _).2, hread, List.flatMap_map] at hproj
  simp only [(B.decoder r).approved] at hproj
  rw [adapterRequests_eq, beaconRequests_eq]
  exact hproj.symm

/-- **Regression: the binding rejects the empty adapter.** At a read whose source holds a beacon
request `t`, the binding puts `t` on the finalized log as a request, and no execution binding
whose decoder input is the empty adapter goes with it. -/
theorem familyBinding_rejects_emptyAdapter
    {w : EpbsWeights ep}
    {I : Interface (Model.wsysOf epbsSchema (epbsWFamily ep w) V)}
    {r : (Model.wsysOf epbsSchema (epbsWFamily ep w) V).Run}
    (h : FamilyRequestBinding _ I (fun b : Beacon (Fintype.card V) => b.root)
      (fun b : Beacon (Fintype.card V) => b.input) (beaconRequestSource (ep := ep)) r)
    {g : epbsSchema.Id} {v : V} {i : Nat}
    (hi : i ≤ ((Model.wsysOf epbsSchema (epbsWFamily ep w) V).trace r).cuts)
    {b : Beacon (Fintype.card V)} (hb : b ∈ beaconRequestSource r g v i) {t : Tx}
    (ht : t ∈ Blocks.decodeTxs b.input) :
    (∃ e, Entry.request t e ∈ I.finalLog r g v i) ∧
      ∀ B : ExecutionBinding (Model.wsysOf epbsSchema (epbsWFamily ep w) V) I,
        (B.decoder r).input ≠ emptyAdapter := by
  refine ⟨h.request_mem hi hb ht, fun B hE => ?_⟩
  have hreq := familyRequestBinding_adapterRequests B h hi
  rw [hE] at hreq
  have hm : t ∈ adapterRequests emptyAdapter (beaconRequestSource r g v i) := by
    rw [hreq]
    exact mem_beaconRequests.mpr ⟨b, hb, ht⟩
  exact (emptyAdapter_drops (ep := ep) r g v i hb ht).2.1 hm

end
end Consensus.EpbsGoldilocks.FamilyBindingTest
end
