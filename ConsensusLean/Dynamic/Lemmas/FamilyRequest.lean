module
public import ConsensusLean.Dynamic.Spec.Binding

/-! # Requests under a family request binding

`FamilyRequestBinding` makes the finalized log carry every request decoded from a header of the
source, whatever the adapter's decoder: the requests clause reads the headers' own inputs. -/

public section

namespace Consensus.Valset
variable {V : Type} [Fintype V] {S : WSystem V} {I : Interface S} {H : Type}
  {root input : H → Nat} {src : S.Run → S.schema.Id → V → Nat → List H} {r : S.Run}

/-- Non-droppability: a request decoded from the input of a header of the source is a request
entry of the finalized log. -/
theorem FamilyRequestBinding.request_mem (h : FamilyRequestBinding S I root input src r)
    {g : S.schema.Id} {v : V} {i : Nat} (hi : i ≤ (S.trace r).cuts) {b : H}
    (hb : b ∈ src r g v i) {x : Tx} (hx : x ∈ Blocks.decodeTxs (input b)) :
    ∃ t, Entry.request x t ∈ I.finalLog r g v i := by
  obtain ⟨-, -, hreq⟩ := h g v i hi
  have hmem : x ∈ (I.finalLog r g v i).filterMap requestTx := by
    rw [hreq]
    exact List.mem_flatMap.2 ⟨b, hb, hx⟩
  obtain ⟨e, he, hex⟩ := List.mem_filterMap.1 hmem
  cases e with
  | request y t =>
    simp only [requestTx, Option.some.injEq] at hex
    subst hex
    exact ⟨t, he⟩
  | handoff _ _ => simp [requestTx] at hex

end Consensus.Valset
end
