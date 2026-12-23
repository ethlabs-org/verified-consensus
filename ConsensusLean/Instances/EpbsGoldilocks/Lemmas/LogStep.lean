module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.EventInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

public section

/-! # What handling can do to the seen objects and the call log

Each step of a node either leaves its `seen` list alone (`LogStep.own`) or marks one new object as
seen (`LogStep.take`), and then the log says what became of it (`Handled`). A property of the state
and the log that both kinds of step keep holds from cut to cut (`logStep_next`), whatever the
handlers do in between. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- What became of a newly seen object is in the log `ℓ`: a bare authentic message has its message
call, and a bare, well-formed, signed attestation has its attestation call. -/
structure Handled {sp : Goldilocks.AC.ACParams} (o : Object sp.n) (ℓ : List (LogEntry sp)) :
    Prop where
  message : ∀ m, o.msg = .data (.ac m) → authentic o m → o.carried = [] →
    ∃ e ∈ ℓ, ∃ c, e.cut = .ac c ∧ c.call = .message m
  attestation : ∀ a, o.msg = .data (.fg a) → o.auth = .signed a.val .fg → a.WellFormed →
    o.carried = [] → ∃ e ∈ ℓ, e.cut = .fg (.attestation a)

theorem Handled.mono {sp : Goldilocks.AC.ACParams} {o : Object sp.n} {ℓ ℓ' : List (LogEntry sp)}
    (h : Handled o ℓ) (hs : ℓ ⊆ ℓ') : Handled o ℓ' :=
  ⟨fun m h₁ h₂ h₃ => let ⟨e, he, x⟩ := h.message m h₁ h₂ h₃; ⟨e, hs he, x⟩,
    fun a h₁ h₂ h₃ h₄ => let ⟨e, he, x⟩ := h.attestation a h₁ h₂ h₃ h₄; ⟨e, hs he, x⟩⟩

/-- One step of a node, with the calls it logs. -/
inductive LogStep (L : Local ep p) : Local ep p → List (LogEntry (params L)) → Prop
  | own {U ℓ} (hs : U.seen = L.seen) : LogStep L U ℓ
  | take {U ℓ} (o : Object p.n) (hs : U.seen = o :: L.seen)
      (h : Handled (sp := params L) o ℓ) : LogStep L U ℓ

theorem ingestLog_step (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (g : Origin p.n) : LogStep L (ingestLog L o ds g).1 (ingestLog L o ds g).2 := by
  classical
  have ac {x} (h : o.msg = x) (hx : ∀ m, x ≠ .data (.ac m)) (m) : o.msg ≠ .data (.ac m) :=
    fun hm => hx m (h.symm.trans hm)
  have fg {x} (h : o.msg = x) (hx : ∀ a, x ≠ .data (.fg a)) (a) : o.msg ≠ .data (.fg a) :=
    fun hm => hx a (h.symm.trans hm)
  unfold ingestLog
  dsimp only
  split
  · exact .own rfl
  split
  · exact .own rfl
  split
  · exact .own rfl
  split
  · exact .own rfl
  split
  · rename_i m hm
    split
    · refine .take o rfl ⟨fun m' h _ _ => ?_, fun a h => (fg hm nofun a h).elim⟩
      cases hm.symm.trans h
      exact ⟨_, List.mem_singleton_self _, _, rfl, rfl⟩
    · rename_i hc
      refine .take o rfl ⟨fun m' h ha hb => ?_, fun a h => (fg hm nofun a h).elim⟩
      cases hm.symm.trans h
      exact (hc ⟨ha, hb⟩).elim
  · rename_i a ha
    split
    · refine .take o rfl ⟨fun m h => (ac ha nofun m h).elim, fun a' h _ _ _ => ?_⟩
      cases ha.symm.trans h
      exact ⟨_, List.mem_singleton_self _, rfl⟩
    · rename_i hc
      refine .take o rfl ⟨fun m h => (ac ha nofun m h).elim, fun a' h hs hw hb => ?_⟩
      cases ha.symm.trans h
      exact (hc ⟨hs, hw, hb⟩).elim
  · rename_i b h₁ h₂ hb
    exact .take o rfl ⟨fun m h => by cases hb.symm.trans h; exact (h₁ m rfl).elim,
      fun a h => by cases hb.symm.trans h; exact (h₂ a rfl).elim⟩
  · rename_i i hi
    have h : ∀ ℓ, Handled (sp := params L) o ℓ := fun _ =>
      ⟨fun m h => (ac hi nofun m h).elim, fun a h => (fg hi nofun a h).elim⟩
    split
    · split
      · split <;> exact .take o rfl (h _)
      · exact .take o rfl (h _)
    · exact .take o rfl (h _)

theorem release_seen (L : Local ep p) : (release L).seen = L.seen := by
  unfold release
  dsimp only
  split <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **From cut to cut.** A property of the state and the calls since cut `k` that every `LogStep`
keeps holds at the next cut with the event's log. -/
theorem logStep_next {r : (epbsSystem ep V).Run} {y : V} {k : Nat}
    {I : Local ep (Model.pubOf r.1) → List (LogEntry (params (Reads.atCut r y k))) → Prop}
    (step : ∀ L ℓ U ℓ', LogStep L U ℓ' → I L ℓ → I U (ℓ ++ ℓ')) (h : I (Reads.atCut r y k) []) :
    I (Reads.atCut r y (k + 1)) (eventLog r y k) := by
  classical
  have quiet {L U : Local ep (Model.pubOf r.1)} {ℓ} (hs : U.seen = L.seen) (hI : I L ℓ) :
      I U ℓ := by
    simpa only [List.append_nil] using step L ℓ U [] (.own hs) hI
  have hS : Steps (Reads.atCut r y k) (fun _ _ => True) I :=
    { note := fun _ _ _ _ => quiet rfl
      ingest := fun L ℓ o ds g _ hI => step L ℓ _ _ (ingestLog_step L o ds g) hI
      release := fun L _ => quiet (release_seen L)
      pop := fun _ _ _ => quiet rfl
      take := fun _ _ _ => quiet rfl
      drain := fun _ _ => quiet rfl
      own := fun L ℓ d h₁ h₂ hI => step L ℓ _ _ (.own (by
        cases d with
        | receive t => exact (h₁ t rfl).elim
        | retry => exact (h₂ rfl).elim
        | tick t => rfl
        | release => exact release_seen L
        | offer s => simp only [actLog, act]; split <;> rfl
        | propose s => simp only [actLog]; split <;> rfl
        | attest =>
          simp only [actLog]
          split
          · rfl
          split
          · rfl
          split <;> rfl)) hI }
  exact hS.next_cut ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) h
    (fun t tx => quiet (L := Reads.atCut r y k)
      (U := (Model.protoOf (epbsFamily ep) r.1).clock (Reads.atCut r y k) t tx) rfl h)
    (fun o => quiet (L := Reads.atCut r y k)
      (U := (Model.protoOf (epbsFamily ep) r.1).process (Reads.atCut r y k) o _) rfl h)
    fun t => by
      have := step _ [] (restartLog r.2 (r.2.stateBefore k y) y t).1.st
        (restartLog r.2 (r.2.stateBefore k y) y t).2 (.own rfl) h
      rwa [List.nil_append] at this

/-- **A newly seen object was handled in the event that added it.** -/
theorem handled_of_seen {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {o : Object (Fintype.card V)}
    (h₁ : o ∈ (Reads.atCut r y (k + 1)).seen) (h₀ : o ∉ (Reads.atCut r y k).seen) :
    Handled (sp := params (Reads.atCut r y k)) o (eventLog r y k) := by
  refine logStep_next (I := fun U ℓ => ∀ o ∈ U.seen, o ∉ (Reads.atCut r y k).seen →
    Handled (sp := params (Reads.atCut r y k)) o ℓ) ?_ (fun _ h hn => (hn h).elim) o h₁ h₀
  intro L ℓ U ℓ' hs h x hx hn
  cases hs with
  | own hs => exact (h x (hs ▸ hx) hn).mono (List.subset_append_left _ _)
  | take z hs hz =>
    rcases List.mem_cons.mp (hs ▸ hx) with rfl | hx
    · exact Handled.mono hz (List.subset_append_right _ _)
    · exact (h x hx hn).mono (List.subset_append_left _ _)

end Consensus.EpbsGoldilocks.CallLog

end
