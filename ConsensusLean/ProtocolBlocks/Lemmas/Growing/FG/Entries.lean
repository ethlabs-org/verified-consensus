module
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Growing
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Quorum-free entries with faults charged at consumption

Retain only through the receiving cut. Every namer of that retained run is faulty there or a
genuine early-signing namer.
-/

namespace Consensus.Goldilocks.Store.Growing

variable (P : Params) (ACP : Type)

/-- G1.10, with the namers charged at the acceptance. -/
theorem quorum_free_entries : QuorumFreeEntries P ACP := by
  classical
  intro acp₀ H U tr 𝓔 T₀ T y hr hT₀ hT hquiet i X hy hX ht E hE hK h
  have hs := Trace.upTo_state tr y (i := i + 1) fun l hl => hr.time_mono (Nat.lt_succ_iff.1 hl)
  have hnamers : ∀ {v}, v ∈ Store.namers P ACP (H (tr.time i)) (tr.upTo (tr.time i)) T₀ E →
      v ∈ namers P ACP H tr T₀ (tr.time i) E := Or.imp_right
    fun ⟨j, a, ⟨src, hc⟩, hj, ha⟩ => ⟨j, a, ⟨src, ((Trace.upTo_callAt tr).mp hc).2⟩, hj, ha⟩
  have hq := Store.quorum_free_entries P ACP acp₀ (H (tr.time i)) U
    (tr.upTo (tr.time i)) 𝓔 T₀ T y (hr.upTo (hr.time_nonneg i)) hT₀ hT hy
    (fun v hv j a ha hjT₀ hjT E hE => by
      obtain ⟨src, hc⟩ := ha
      obtain ⟨hji, hc⟩ := (Trace.upTo_callAt tr).mp hc
      exact hquiet v j a (hr.antitone hji hv) ⟨src, hc⟩ hjT₀ hjT E hE)
    i X ((Trace.upTo_callAt tr).mpr ⟨le_rfl, hX⟩) ht E hE
  simp only [FGTrace.store, hs] at hq
  exact hq (fun Y hY hYX hYT hQ => hK Y hY hYX hYT (P.fg.quorum.mono
    (Finset.monotone_filter_right _ fun _ _ => hnamers) hQ)) h

end Consensus.Goldilocks.Store.Growing

end
