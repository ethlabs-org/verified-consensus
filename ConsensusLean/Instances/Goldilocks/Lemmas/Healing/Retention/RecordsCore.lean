module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientRule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.CutSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store

public section

/-! # Client-record provenance over any node run

The client record starts empty and changes only by recording an attestation the node signs.
These facts use no retention premise or Goldilocks AC operation.
-/

namespace Consensus.Goldilocks.Healing

open Node

variable {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {proposer : Nat → Fin P.n} {H : Set (Fin P.n)} {sg : A.Msg → Fin P.n}
  {tr : RunTrace A} {ini : Fin P.n → A.State} {y : Fin P.n}

/-- **A record step under the cut law**: when every call at `(y, i)` obeys the cut law, the
record at `i + 1` is the record at `i` or records an attestation signed at `i`. -/
theorem record_step_of_cutLaw {law : OnBlockLaw P A.Payload} {client : FG.ClientRule P.n}
    (hattest : ∀ st Λ v C, law.attest st Λ v C = client.create Λ v (st.σ (st.σ C.root).Th))
    (y : Fin P.n) (i : Nat)
    (hlaw : ∀ c, tr.CallAt y i c →
      Node.CutStepWith law y (tr.time i) (tr.state y i) c (tr.post i)) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att := by
  by_cases hc : ∃ c, tr.CallAt y i c
  · obtain ⟨c, hc⟩ := hc
    have hlaw := hlaw c hc
    have hsucc := tr.state_succ_of_call hc
    cases c with
    | ac ℓ => exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
    | fg ℓ =>
      rcases ℓ with ⟨B, _ | _⟩ | a' | ⟨C, _ | a'⟩
      · exact Or.inl (by rw [hsucc, hlaw.2.2])
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2.2)
      · exact Or.inl (by rw [hsucc]; exact hlaw.2.2)
      · exact Or.inl (by rw [hsucc, hlaw.2])
      · exact Or.inr ⟨a', ⟨C, hc⟩, hsucc ▸ (client.create_some ((hattest _ _ _ _).symm.trans hlaw.1)).2.1⟩
  · exact Or.inl (by rw [tr.state_succ_of_not fun c hc' => hc ⟨c, hc'⟩])

/-- An honest record changes only by recording an attestation signed at that cut. -/
theorem record_step_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) (i : Nat) :
    (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att :=
  record_step_of_cutLaw (client := FG.ClientRule.witnessed P.n)
    (fun _ _ _ _ => by rw [FG.ClientRule.witnessed_create]; rfl) y i fun c hc =>
      hrun.cutLaw y hy i c hc

/-- **Client-record provenance from record steps**: a record that starts empty and changes at
each cut before `n` only by recording an attestation signed at that cut has, at `n`, an earlier
signing for each recorded target, timeout and lock. -/
theorem client_record_origin_of_steps (y : Fin P.n) (h r : Nat)
    (hinit : (tr.state y 0).record = FG.Record.empty) : ∀ n,
    (∀ i < n, (tr.state y (i + 1)).record = (tr.state y i).record ∨
      ∃ att, tr.SignAt y i att ∧
        (tr.state y (i + 1)).record = (tr.state y i).record.recordAtt att) →
    ((tr.state y n).record.target h = some r ∨ r ∈ (tr.state y n).record.timeout h →
      ∃ k < n, ∃ att, tr.SignAt y k att ∧ att.h = h ∧ att.T = r) ∧
    ((tr.state y n).record.lock h = some r →
      ∃ k < n, ∃ att, tr.SignAt y k att ∧ att.fin = some (h, r))
  | 0, _ => by
    rw [hinit]
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> simp [FG.Record.empty] at hx
  | i + 1, hstep => by
    have ih := client_record_origin_of_steps y h r hinit i
    obtain ⟨ih₁, ih₂⟩ := ih fun j hj => hstep j (by omega)
    rcases hstep i (by omega) with he | ⟨a', hs, he⟩ <;> rw [he]
    · exact ⟨fun hx => let ⟨k, hk, att, h'⟩ := ih₁ hx; ⟨k, by omega, att, h'⟩,
        fun hx => let ⟨k, hk, att, h'⟩ := ih₂ hx; ⟨k, by omega, att, h'⟩⟩
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have key : (tr.state y i).record.target h = some r ∨
            r ∈ (tr.state y i).record.timeout h ∨ (a'.h = h ∧ a'.T = r) := by
          rcases hx with hx | hx
          · dsimp only [FG.Record.recordAtt] at hx
            split_ifs at hx
            · rw [Function.update_apply] at hx
              split_ifs at hx with hh
              · exact Or.inr (Or.inr ⟨hh.symm, Option.some.inj hx⟩)
              · exact Or.inl hx
            · exact Or.inl hx
          · dsimp only [FG.Record.recordAtt] at hx
            split_ifs at hx
            · rw [Function.update_apply] at hx
              split_ifs at hx with hh
              · rcases Finset.mem_insert.1 hx with rfl | hx
                · exact Or.inr (Or.inr ⟨hh.symm, rfl⟩)
                · exact Or.inr (Or.inl (by rw [hh]; exact hx))
              · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inl hx)
        rcases key with hx | hx | ⟨h₁, h₂⟩
        · obtain ⟨k, hk, att, h'⟩ := ih₁ (Or.inl hx)
          exact ⟨k, by omega, att, h'⟩
        · obtain ⟨k, hk, att, h'⟩ := ih₁ (Or.inr hx)
          exact ⟨k, by omega, att, h'⟩
        · exact ⟨i, by omega, a', hs, h₁, h₂⟩
      · dsimp only [FG.Record.recordAtt] at hx
        rcases hf : a'.fin with _ | ⟨p₁, p₂⟩
        · rw [hf] at hx
          dsimp only at hx
          obtain ⟨k, hk, att, h'⟩ := ih₂ hx
          exact ⟨k, by omega, att, h'⟩
        · rw [hf] at hx
          dsimp only at hx
          rw [Function.update_apply] at hx
          split_ifs at hx with hh
          · cases Option.some.inj hx
            exact ⟨i, by omega, a', hs, by rw [hf, hh]⟩
          · obtain ⟨k, hk, att, h'⟩ := ih₂ hx
            exact ⟨k, by omega, att, h'⟩

/-- Target, timeout and lock records have their actual earlier signing witnesses. -/
theorem client_record_origin_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (h r : Nat) (i : Nat) :
    ((tr.state y i).record.target h = some r ∨ r ∈ (tr.state y i).record.timeout h →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.h = h ∧ att.T = r) ∧
    ((tr.state y i).record.lock h = some r →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.fin = some (h, r)) :=
  client_record_origin_of_steps y h r (by rw [Trace.state, hrun.init y hy]; rfl) i
    fun j _ => record_step_from hrun hy j

/-- An honest signature is well formed at its signing cut. -/
theorem signAt_wellFormed_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) {k : Nat}
    {att : FG.Att P.n} (hs : tr.SignAt y k att) : att.WellFormed := by
  obtain ⟨src, hc⟩ := hs
  have hcl := (hrun.cutLaw y hy k _ hc).1
  have hr := Compose.fg_reachable hrun hy k
  change (tr.state y k).record.witnessedCreateAtt y ((tr.state y k).fg.σ
    ((tr.state y k).fg.σ src.root).Th) = some (att, _) at hcl
  rcases hsrc : (tr.state y k).fg.blocks src.root with _ | X
  · have hg : ((tr.state y k).fg.σ src.root).Th = P.genesisRoot := by
      rw [Store.σ_of_blocks_none hr hsrc]; rfl
    rw [hg, Store.σ_genesis hr] at hcl
    exact Compose.witnessedCreateAtt_wellFormed le_rfl Nat.one_pos (by simp [FG.ChainState.init]) hcl
  · have hXr := Goldilocks.Store.Reachable.blocks_root hr hsrc
    have hX : X ∈ (tr.state y k).fg.tree := by
      change (tr.state y k).fg.blocks X.root = some X
      rw [hXr]; exact hsrc
    obtain ⟨⟨E, hE, hEr, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr X hX
    obtain ⟨c, -, -, -, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr E hE
    obtain ⟨h1, -, h3, -, -, -, -, h8, -⟩ := FG.chain_invariants P.fg _ _ hcs
    rw [hXr] at hEr
    rw [← hEr] at hcl
    exact Compose.witnessedCreateAtt_wellFormed h1 h3 (fun p hp => lt_of_le_of_lt (h8 p hp).2 h3) hcl

/-- A recorded timeout root has its own earlier timeout signing at that height. -/
theorem client_timeout_origin_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H)
    (h r : Nat) : ∀ i, r ∈ (tr.state y i).record.timeout h →
      ∃ k < i, ∃ att, tr.SignAt y k att ∧ att.h = h ∧ att.T = r ∧ att.timeout = true
  | 0 => by
    rw [Trace.state, hrun.init y hy]
    intro hx
    simp [Node.initWith, FG.Record.empty] at hx
  | i + 1 => by
    intro hx
    have ih := client_timeout_origin_from hrun hy h r i
    rcases record_step_from hrun hy i with he | ⟨a', hs, he⟩ <;> rw [he] at hx
    · obtain ⟨k, hk, att, h'⟩ := ih hx
      exact ⟨k, by omega, att, h'⟩
    · dsimp only [FG.Record.recordAtt] at hx
      split_ifs at hx with hto
      · rw [Function.update_apply] at hx
        split_ifs at hx with hh
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact ⟨i, by omega, a', hs, hh.symm, rfl, hto⟩
          · obtain ⟨k, hk, att, h'⟩ := ih (hh ▸ hx)
            exact ⟨k, by omega, att, h'⟩
        · obtain ⟨k, hk, att, h'⟩ := ih hx
          exact ⟨k, by omega, att, h'⟩
      · obtain ⟨k, hk, att, h'⟩ := ih hx
        exact ⟨k, by omega, att, h'⟩

/-- The finality pair that `finality_pair` returns is permitted. -/
private theorem finalityPair_permits {n : Nat} {Λ : FG.Record} {σe : FG.ChainState n}
    {p : Nat × Nat} (hp : Λ.finalityPair σe = some p) : Λ.permits p.1 p.2 := by
  unfold FG.Record.finalityPair at hp
  split_ifs at hp with hb hper
  · cases hp
    exact hper
  · rcases FG.Record.foldl_newest_mem_or_initial hp with h | h
    · cases h
    · rw [List.mem_filter, decide_eq_true_iff] at h
      exact h.2

/-- Recording a signed attestation keeps every recorded lock permitted, when the attestation's
finality pair is permitted and below its height, it is locked nowhere else at its height, and a
timeout is signed only at a free lock. -/
private theorem recordAtt_lock_permits {n : Nat} {Λ : FG.Record} {a : FG.Att n}
    (hwf : ∀ p ∈ a.fin.toList, p.1 < a.h) (hfp : ∀ p ∈ a.fin.toList, Λ.permits p.1 p.2)
    (hlock : Λ.lock a.h = none ∨ Λ.lock a.h = some a.T)
    (htl : a.timeout = true → Λ.lock a.h = none)
    (hinv : ∀ h L, Λ.lock h = some L → Λ.permits h L) :
    ∀ h L, (Λ.recordAtt a).lock h = some L → (Λ.recordAtt a).permits h L := by
  intro h L hl
  have key : (Λ.recordAtt a).target h = Λ.target h ∨
      (a.h = h ∧ (Λ.recordAtt a).target h = some a.T) := by
    simp only [FG.Record.recordAtt]
    split_ifs
    · rw [Function.update_apply]
      split_ifs with he
      · exact Or.inr ⟨he.symm, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  have keyto : (Λ.recordAtt a).timeout h = Λ.timeout h ∨ (a.h = h ∧ a.timeout = true) := by
    simp only [FG.Record.recordAtt]
    split_ifs with hto
    · rw [Function.update_apply]
      split_ifs with he
      · exact Or.inr ⟨he.symm, hto⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  have keylock : (Λ.recordAtt a).lock h = Λ.lock h ∨
      ∃ p ∈ a.fin.toList, p.1 = h ∧ (Λ.recordAtt a).lock h = some p.2 := by
    rcases hf : a.fin with _ | p
    · exact Or.inl (by simp [FG.Record.recordAtt, hf])
    · simp only [FG.Record.recordAtt, hf, Function.update_apply]
      split_ifs with he
      · exact Or.inr ⟨p, by simp, he.symm, rfl⟩
      · exact Or.inl rfl
  rcases keylock with hk | ⟨p, hp, rfl, hk⟩
  · rw [hk] at hl
    obtain ⟨ht, hto, -⟩ := hinv h L hl
    refine ⟨?_, ?_, Or.inr (hk.trans hl)⟩
    · rcases key with e | ⟨rfl, e⟩
      · rw [e]; exact ht
      · rcases hlock with h0 | h0
        · rw [h0] at hl; cases hl
        · rw [h0] at hl
          rw [e, Option.some.inj hl]
          exact Or.inr rfl
    · rcases keyto with e | ⟨rfl, hτ⟩
      · rw [e]; exact hto
      · rw [htl hτ] at hl; cases hl
  · rw [hk] at hl
    cases hl
    obtain ⟨ht, hto, -⟩ := hfp p hp
    have hne : a.h ≠ p.1 := (hwf p hp).ne'
    refine ⟨?_, ?_, Or.inr hk⟩
    · rcases key with e | ⟨he, -⟩
      · rw [e]; exact ht
      · exact absurd he hne
    · rcases keyto with e | ⟨he, -⟩
      · rw [e]; exact hto
      · exact absurd he hne

/-- **A recorded lock is permitted**: at a height where the record holds a finality pair's target,
the recorded target is none or that target, and no timeout is recorded. -/
theorem client_lock_permits_from (hrun : LocalRun proposer dg H sg tr ini) (hy : y ∈ H) :
    ∀ i h L, (tr.state y i).record.lock h = some L → (tr.state y i).record.permits h L
  | 0 => by
    rw [Trace.state, hrun.init y hy]
    intro h L hl
    simp [Node.initWith, FG.Record.empty] at hl
  | i + 1 => by
    have ih := client_lock_permits_from hrun hy i
    rcases record_step_from hrun hy i with he | ⟨a', hs, he⟩ <;> rw [he]
    · exact ih
    · have hwf := (signAt_wellFormed_from hrun hy hs).2
      obtain ⟨src, hc⟩ := hs
      have hcl := (hrun.cutLaw y hy i _ hc).1
      rw [OnBlockLaw.stock_client, FG.ClientRule.witnessed_create] at hcl
      obtain ⟨-, -, -, -, hfin, hlock, -⟩ := FG.Record.witnessedCreateAtt_some hcl
      obtain ⟨-, htl⟩ := FG.Record.witnessedCreateAtt_some_timeout hcl
      refine recordAtt_lock_permits hwf (fun p hp => ?_) hlock htl ih
      rw [hfin] at hp
      exact finalityPair_permits (Option.mem_toList.1 hp)

end Consensus.Goldilocks.Healing

end
