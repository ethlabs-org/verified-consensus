module
public import ConsensusLean.Dynamic.Spec.Binding

/-! # Requests under a family request binding

With the approved execution extraction, `FamilyRequestBinding` makes the finalized log carry
every request decoded from a header of the source: each one is in the log at its header's
inclusion epoch, and the log's request projection is the source's decoded header inputs, in
read order with multiplicity. -/

public section

namespace Consensus.Valset
variable {V : Type} [Fintype V] {S : WSystem V} {I : Interface S} {H : Type}
  {root input : H → Nat} {src : S.Run → S.schema.Id → V → Nat → List H} {r : S.Run}

private theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The request projection of the finalized log is exactly the decoded inputs of the source's
headers, in read order with multiplicity. -/
theorem FamilyRequestBinding.requests_eq (B : ExecutionBinding S I)
    (h : FamilyRequestBinding S I B.toExecutionData root input src r) {g : S.schema.Id}
    {v : V} {i : Nat} (hi : i ≤ (S.trace r).cuts) :
    (I.finalLog r g v i).filterMap requestTx =
      (src r g v i).flatMap fun b => Blocks.decodeTxs (input b) := by
  obtain ⟨hread, hin, hfin⟩ := h g v i hi
  rw [hfin, B.requestProjection, (B.extraction r _).2, hread, List.flatMap_map]
  refine flatMap_congr_mem fun b hb => ?_
  have hb' := List.map_eq_map_iff.mp hin b hb
  simp only [Function.comp_apply] at hb'
  simp only [(B.decoder r).approved, hb']

/-- Non-droppability: a request decoded from a header of the source is in the finalized log,
stamped with its header's inclusion epoch. -/
theorem FamilyRequestBinding.request_mem (B : ExecutionBinding S I)
    (h : FamilyRequestBinding S I B.toExecutionData root input src r) {g : S.schema.Id}
    {v : V} {i : Nat} (hi : i ≤ (S.trace r).cuts) {b : H} (hb : b ∈ src r g v i) {x : Tx}
    (hx : x ∈ Blocks.decodeTxs (input b)) :
    Entry.request x ((B.decoder r).epochOf ((B.decoder r).slot (root b))) ∈
      I.finalLog r g v i := by
  obtain ⟨hread, hin, hfin⟩ := h g v i hi
  have hb' := List.map_eq_map_iff.mp hin b hb
  simp only [Function.comp_apply] at hb'
  rw [hfin, (B.extraction r _).1, hread, List.flatMap_map]
  refine List.mem_flatMap_of_mem hb ?_
  simp only [Decoder.entries, List.mem_append, List.mem_map]
  left
  exact ⟨x, by rw [(B.decoder r).approved, hb']; exact hx, rfl⟩

end Consensus.Valset
end
