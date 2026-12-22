module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding

public section

/-! # New block wrappers are logged acceptances that nest their parent's wrapper

A node queues a signed `forward` wrapper for every block it accepts from a processed item object
(`queueAccepted`), only when it holds its own wrapper of the block's non-genesis parent; the new
wrapper carries that parent wrapper and the processed object. So every wrapper a handler adds is
for a block whose acceptance is in the handler's call log, carries the item object that names
the block, and carries a wrapper of the parent that is in the node's wrapper map (`WrapNew`).
Stock Goldilocks forwards the same nested wrappers (its `forwardAtAcceptance`). -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The wrapper's item names `A` and its carried envelope binds the stored parent. -/
def ItemOf (hash : Item p.n → Nat) (L : Local ep p) (o : Object p.n) (A : Beacon p.n) : Prop :=
  ∃ i key s env, o.msg = .item i ∧ o.auth = .signed key (.proposer s) ∧
    ItemCheck ep.genesisRoot o i key s env ∧ i.beacon ep.genesisRoot (hash i) key = A ∧
    ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧ ∀ e ∈ env, e.Binds P id

theorem itemOf_iff (hash : Item p.n → Nat) (L : Local ep p) (o : Object p.n) (A : Beacon p.n) :
    ItemOf hash L o A ↔ ∃ i key s env, o.msg = .item i ∧ o.auth = .signed key (.proposer s) ∧
      ItemCheck ep.genesisRoot o i key s env ∧ i.beacon ep.genesisRoot (hash i) key = A ∧
      ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
        ∀ e ∈ env, e.Binds P id := Iff.rfl

theorem ItemOf.mono {hash : Item p.n → Nat} {L U : Local ep p} {o A} (h : ItemOf hash L o A)
    (hb : ∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) :
    ItemOf hash U o A := by
  obtain ⟨i, k, s, env, hm, ha, hc, he, P, hp, hb'⟩ := h
  exact ⟨i, k, s, env, hm, ha, hc, he, P, hb _ _ hp, hb'⟩

variable {hash : Item p.n → Nat}

/-- The wrapper entry `e` of `U`: for a block `A` accepted in `log`, a signed `forward` wrapper
carrying an item object naming `A` and a wrapper, in `U`'s map, of `A`'s non-genesis parent. -/
def WrapEntry (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L)))
    (e : Nat × Object p.n) : Prop :=
  ∃ A : Beacon p.n, A.root = e.1 ∧ (∃ le ∈ log, le.cut = .fg (.block A true)) ∧
    ∃ t parts, e.2 = .mk (.signed U.key .localDuty) (.data (.forward t)) parts ∧
      (∃ o ∈ parts, ItemOf hash U o A) ∧
      ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot → ∃ W ∈ parts, (ρ, W) ∈ U.wrappers

theorem wrapEntry_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) (e) :
    WrapEntry hash L U log e ↔ ∃ A : Beacon p.n, A.root = e.1 ∧
      (∃ le ∈ log, le.cut = .fg (.block A true)) ∧
      ∃ t parts, e.2 = .mk (.signed U.key .localDuty) (.data (.forward t)) parts ∧
        (∃ o ∈ parts, ItemOf hash U o A) ∧
        ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot → ∃ W ∈ parts, (ρ, W) ∈ U.wrappers :=
  Iff.rfl

/-- `U`'s wrapper map extends `L`'s, with the same key, and every new entry is a `WrapEntry`. -/
def WrapNew (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop :=
  L.wrappers ⊆ U.wrappers ∧ U.key = L.key ∧
    ∀ e ∈ U.wrappers, e ∉ L.wrappers → WrapEntry hash L U log e

theorem wrapNew_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) :
    WrapNew hash L U log ↔ L.wrappers ⊆ U.wrappers ∧ U.key = L.key ∧
      ∀ e ∈ U.wrappers, e ∉ L.wrappers → WrapEntry hash L U log e := Iff.rfl

theorem WrapEntry.mono {L U U' : Local ep p} {log log' : List (LogEntry (params L))} {e}
    (h : WrapEntry hash L U log e) (hw : U.wrappers ⊆ U'.wrappers) (hk : U'.key = U.key)
    (hb : ∀ ρ X, U.node.fg.blocks ρ = some X → U'.node.fg.blocks ρ = some X)
    (hl : log ⊆ log') : WrapEntry hash L U' log' e := by
  obtain ⟨A, hr, ⟨le, hle, hc⟩, t, parts, he, ho, hp⟩ := h
  exact ⟨A, hr, ⟨le, hl hle, hc⟩, t, parts, hk ▸ he,
    ho.imp fun _ h => ⟨h.1, h.2.mono hb⟩,
    fun ρ h1 h2 => (hp ρ h1 h2).imp fun W hW => ⟨hW.1, hw hW.2⟩⟩

theorem WrapNew.of_eq {L U : Local ep p} (hw : U.wrappers = L.wrappers) (hk : U.key = L.key)
    (log : List (LogEntry (params L))) : WrapNew hash L U log :=
  ⟨hw ▸ List.Subset.refl _, hk, fun _ he hn => absurd (hw ▸ he) hn⟩

theorem WrapNew.refl (L : Local ep p) (log : List (LogEntry (params L))) : WrapNew hash L L log :=
  .of_eq rfl rfl log

theorem WrapNew.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : WrapNew hash L M l₁) (h₂ : WrapNew hash M U l₂)
    (hb : ∀ ρ X, M.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) :
    WrapNew hash L U (l₁ ++ l₂) := by
  refine ⟨fun x hx => h₂.1 (h₁.1 hx), h₂.2.1.trans h₁.2.1, fun e he hn => ?_⟩
  by_cases hM : e ∈ M.wrappers
  · exact (h₁.2.2 e hM hn).mono h₂.1 h₂.2.1 hb (List.subset_append_left _ _)
  · obtain ⟨A, hr, ⟨le, hle, hc⟩, t, parts, he', ho, hp⟩ := h₂.2.2 e he hM
    exact ⟨A, hr, ⟨le, List.mem_append_right _ hle, hc⟩, t, parts, he', ho, hp⟩

theorem WrapNew.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : WrapNew hash L U l) (hl : l ⊆ l') : WrapNew hash L U l' :=
  ⟨h.1, h.2.1, fun e he hn => (h.2.2 e he hn).mono (List.Subset.refl _) rfl (fun _ _ h => h) hl⟩

theorem WrapNew.pre {L L' U : Local ep p} (hw : L'.wrappers = L.wrappers) (hk : L'.key = L.key)
    {log : List (LogEntry (params L))} (h : WrapNew hash L' U log) : WrapNew hash L U log :=
  ⟨hw ▸ h.1, h.2.1.trans hk, fun e he hn => by
    obtain ⟨A, hr, hl, t, parts, he', ho, hp⟩ := h.2.2 e he (hw ▸ hn)
    exact ⟨A, hr, hl, t, parts, he', ho, hp⟩⟩

theorem WrapNew.post {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : WrapNew hash L U log) (hw : U'.wrappers = U.wrappers) (hk : U'.key = U.key)
    (hb : U'.node.fg.blocks = U.node.fg.blocks) :
    WrapNew hash L U' log :=
  ⟨hw ▸ h.1, hk.trans h.2.1, fun e he hn =>
    (h.2.2 e (hw ▸ he) hn).mono (hw ▸ List.Subset.refl _) hk (fun _ _ h => hb ▸ h)
      (List.Subset.refl _)⟩

theorem WrapNew.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : WrapNew hash L a.1 a.2)
    (hb : WrapNew hash L b.1 b.2) :
    WrapNew hash L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

private theorem lookup_mem_self {β : Type} :
    ∀ (l : List (Nat × β)) {a : Nat} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      have : a = k := by simpa using hk
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_self l h)

/-- Queueing wrappers for accepted blocks of the processed object `o`. -/
private theorem foldl_queueAccepted (L : Local ep p) (o : Object p.n) (acc : List (Beacon p.n))
    (W : List (Nat × Object p.n) × List (Forward p.n)) :
    W.1 ⊆ (acc.foldl (queueAccepted L o) W).1 ∧
      ∀ e ∈ (acc.foldl (queueAccepted L o) W).1, e ∉ W.1 → ∃ A ∈ acc, A.root = e.1 ∧
        ∃ parts, e.2 = .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts ∧
          o ∈ parts ∧ ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot →
            ∃ X ∈ parts, (ρ, X) ∈ (acc.foldl (queueAccepted L o) W).1 := by
  classical
  induction acc generalizing W with
  | nil => exact ⟨List.Subset.refl _, fun e he hn => absurd he hn⟩
  | cons B acc ih =>
    simp only [List.foldl_cons]
    obtain ⟨ih₁, ih₂⟩ := ih (queueAccepted L o W B)
    have step : W.1 ⊆ (queueAccepted L o W B).1 ∧
        ∀ e ∈ (queueAccepted L o W B).1, e ∉ W.1 → e.1 = B.root ∧
          ∃ parts, e.2 = .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts ∧
            o ∈ parts ∧ ∀ ρ, B.parent = some ρ → ρ ≠ ep.genesisRoot →
              ∃ X ∈ parts, (ρ, X) ∈ W.1 := by
      unfold queueAccepted
      dsimp only
      split
      · exact ⟨List.Subset.refl _, fun e he hn => absurd he hn⟩
      · rename_i q hq
        refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun e he hn => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨rfl, _, rfl, List.mem_append_right _ List.mem_cons_self, fun ρ hρ hg => ?_⟩
          rw [hρ] at hq
          simp only [hg, ite_false] at hq
          obtain ⟨X, hl, rfl⟩ := Option.map_eq_some_iff.mp hq
          exact ⟨X, List.mem_append_left _ (by simp), lookup_mem_self _ hl⟩
        · exact absurd he hn
    refine ⟨fun x hx => ih₁ (step.1 hx), fun e he hn => ?_⟩
    by_cases hq : e ∈ (queueAccepted L o W B).1
    · obtain ⟨hr, parts, he', ho, hp⟩ := step.2 e hq hn
      exact ⟨B, List.mem_cons_self, hr.symm, parts, he', ho,
        fun ρ h1 h2 => (hp ρ h1 h2).imp fun X hX => ⟨hX.1, ih₁ (step.1 hX.2)⟩⟩
    · obtain ⟨A, hA, rest⟩ := ih₂ e he hq
      exact ⟨A, List.mem_cons_of_mem _ hA, rest⟩

/-- **Publishing a handler call's result** adds wrappers only for its accepted blocks, each named
by the processed object. -/
theorem publish_wrapNew (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (o' : Origin p.n)
    (hB : ∀ o B, origin = some o → .fg (.block B true) ∈ r.2 →
      ItemOf hash (publish L origin r) o B) :
    WrapNew hash L (publish L origin r) (entries L o' r) := by
  classical
  cases origin with
  | none => refine WrapNew.of_eq ?_ ?_ _ <;> rfl
  | some o =>
    let acc : List (Beacon p.n) := r.2.filterMap fun c => match c with
      | .fg (.block B true) => some B
      | _ => none
    have hacc : ∀ B ∈ acc, .fg (.block B true) ∈ r.2 := by
      intro B hB'
      obtain ⟨c, hc, hcB⟩ := List.mem_filterMap.mp hB'
      cases c with
      | ac l => simp at hcB
      | fg l =>
        cases l with
        | block C b =>
          cases b with
          | false => simp at hcB
          | true =>
            obtain rfl : C = B := Option.some.inj hcB
            exact hc
        | attestation a => simp at hcB
        | attest C s => simp at hcB
    obtain ⟨h₁, h₂⟩ := foldl_queueAccepted L o acc (L.wrappers, L.forwards)
    refine ⟨h₁, rfl, fun e he hn => ?_⟩
    obtain ⟨A, hA, hr, parts, he', ho, hp⟩ := h₂ e he hn
    have hAr := hacc A hA
    exact ⟨A, hr, ⟨_, List.mem_map_of_mem hAr, rfl⟩, L.time, parts, he',
      ⟨o, ho, hB o A rfl hAr⟩, hp⟩

private theorem onBlock_accepted {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B C : Beacon sp.n)
    (h : Goldilocks.Cut.fg (.block C true) ∈ (Goldilocks.Node.onBlock k st t B).2) : C = B := by
  unfold Goldilocks.Node.onBlock at h
  split at h
  · cases h
  split at h
  · rcases List.mem_singleton.mp h with h
    injection h with h
    injection h with _ h
  · rcases List.mem_cons.mp h with h | h
    · injection h with h
      injection h
    all_goals simp [Goldilocks.Node.acCall] at h

private theorem onMessage_noBlock {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m) (C : Beacon sp.n) :
    Goldilocks.Cut.fg (.block C true) ∉ (Goldilocks.Node.onMessage k st t m).2 := by
  simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall]

open Classical in
/-- Ingesting, for any `hash` agreeing with the digests `ds` lists for `o`'s item. -/
theorem ingestLog_wrapNew_of (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : ∀ i dg, o.msg = .item i → ds.lookup i = some dg → dg = hash i) :
    WrapNew hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  by_cases fwd : Forwarding o
  · simp only [fwd, ite_true]; exact WrapNew.refl L _
  by_cases seen : o ∈ L.seen
  · simp only [fwd, seen, ite_true, ite_false]; exact WrapNew.refl L _
  by_cases fut : futureSlot L o
  · simp only [fwd, seen, fut, ite_true, ite_false]; exact WrapNew.refl L _
  by_cases dep : missingDependency L o
  · simp only [fwd, seen, fut, dep, ite_true, ite_false]; exact WrapNew.of_eq rfl rfl _
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m _
    split
    · refine WrapNew.pre ?_ ?_ (publish_wrapNew _ _ _ _
        fun o' B _ hB => absurd hB (onMessage_noBlock _ _ _ _ _))
      · rfl
      · rfl
    · exact WrapNew.of_eq rfl rfl _
  · split
    · refine WrapNew.of_eq ?_ ?_ _ <;> rfl
    · exact WrapNew.of_eq rfl rfl _
  · exact WrapNew.of_eq rfl rfl _
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      have hdg : dg = hash i := hds i dg hm hlook
      subst hdg
      split
      · rename_i hcond
        obtain ⟨P, env, hp, -, he, hw, hb⟩ := hcond.2.2.2.1
        have hchk := (itemCheck_iff ep.genesisRoot o i k s env).mpr
          ⟨hcond.2.1, hcond.2.2.1, he, hw, hcond.2.2.2.2⟩
        refine WrapNew.ite ?_ ?_
        · refine WrapNew.post
            (WrapNew.pre ?_ ?_ (publish_wrapNew _ (some o) _ origin ?_)) rfl rfl rfl
          · rfl
          · rfl
          intro o' C ho hC
          cases ho
          obtain rfl := onBlock_accepted _ _ _ _ _ hC
          exact ⟨i, k, s, env, hm, hauth, hchk, rfl, P, nodeOnBlock_mono _ _ _ _ _ _ hp, hb⟩
        · refine WrapNew.pre ?_ ?_ (publish_wrapNew _ (some o) _ origin ?_)
          · rfl
          · rfl
          intro o' C ho hC
          cases ho
          obtain rfl := onBlock_accepted _ _ _ _ _ hC
          exact ⟨i, k, s, env, hm, hauth, hchk, rfl, P, nodeOnBlock_mono _ _ _ _ _ _ hp, hb⟩
      · exact WrapNew.of_eq rfl rfl _
    · exact WrapNew.refl L _

theorem ingestLog_wrapNew (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : DsFor hash o ds) :
    WrapNew hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 :=
  ingestLog_wrapNew_of L o ds origin fun i _ hm hl =>
    Option.some.inj (hl.symm.trans ((dsFor_iff _ _ _).mp hds i hm))

theorem release_wrappers_key (L : Local ep p) :
    (release L).wrappers = L.wrappers ∧ (release L).key = L.key := by
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem WrapNew.release {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : WrapNew hash L U log) : WrapNew hash L (Family.release U) log :=
  h.post (release_wrappers_key U).1 (release_wrappers_key U).2
    (by unfold Family.release; dsimp only; split <;> rfl)

theorem wrapSteps (hash : Item p.n → Nat) (L₀ : Local ep p) :
    Steps L₀ (DsFor hash) (WrapNew hash L₀) where
  note _ _ _ _ h := h.post rfl rfl rfl
  ingest L _ o ds g ho h := h.trans (ingestLog_wrapNew L o ds g ho)
    ((itemLogged_iff _ _ _ _).mp (ingestLog_itemLogged L o ds g ho)).1
  release _ _ h := h.release
  pop _ _ _ h := h.post rfl rfl rfl
  take _ _ _ h := h.post rfl rfl rfl
  drain _ _ h := h.post rfl rfl rfl
  own L _ d h₁ h₂ h :=
    h.trans (hb := fun ρ _ h => ((actLog_own_fields L d h₁ h₂).1 ρ).trans h) <| by
      classical
      cases d with
      | retry => exact absurd rfl h₂
      | receive t => exact absurd rfl (h₁ t)
      | tick t => exact (publish_wrapNew L none _ _ (fun _ _ h => by cases h)).post rfl rfl rfl
      | release => exact (WrapNew.refl L _).release.post rfl rfl rfl
      | propose s => simp only [actLog]; split <;> exact WrapNew.of_eq rfl rfl _
      | offer s => simp only [actLog, act]; split <;> exact WrapNew.of_eq rfl rfl _
      | attest =>
        simp only [actLog]
        repeat' split
        all_goals exact WrapNew.of_eq rfl rfl _

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem eventLog_wrapNew (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    WrapNew r.2.hash (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) :=
  next_cut_ds (wrapSteps r.2.hash _) (.refl _ _) (fun _ _ => .of_eq rfl rfl _)
    (fun _ => .of_eq rfl rfl _) fun _ => .of_eq rfl rfl _

end Consensus.EpbsGoldilocks

end
