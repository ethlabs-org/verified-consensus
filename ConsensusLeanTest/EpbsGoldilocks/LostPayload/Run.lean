module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
public import ConsensusLean.Lemmas.Model.Canonical.Inject
public import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Model.Adequate
import ConsensusLean.Lemmas.Model.Causal
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # A late payload: the run

Four honest validators, awake throughout. Validator `0` proposes every block and is the only member
of every payload committee; all four are in every HEAD committee. Every message takes exactly `d`
(`run`, `source`), so the run is synchronous for `d < Δ` (`sync`). `Empty` has the result. -/

namespace Consensus.EpbsGoldilocks.LostPayload
open Model

/-- The parameters: every committee of HEAD votes is everybody, one validator votes on payloads, and
a builder waits for votes. -/
def par (Δ : Time) : EpbsParams where
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 2
  genesisRoot := 0
  headSeats := 4
  ptcSeats := 1
  headSeats_pos := by decide
  ptcSeats_pos := by decide
  builderDelay := Δ.toNat

variable {Δ : Time} (hΔ : 0 < Δ)

/-- Four validators, awake throughout. -/
def env : Env (Fin 4) := ⟨Δ, hΔ, fun _ _ => true⟩

/-- Validator `0` proposes every block and votes on every payload. -/
def sel : Role → Finset (Fin 4)
  | .ptc _ | .proposer _ => {0}
  | _ => Finset.univ

/-- The data of the run: nobody is ever faulty. -/
noncomputable def base : Model.Run (epbsFamily (par Δ)) (env hΔ) :=
  Model.Run.mk (F := epbsFamily (par Δ)) (E := env hΔ) (fun _ => ∅) (fun _ _ _ => le_rfl) (16 * Δ)
    [] (Equiv.refl (Fin 4)) sel (fun _ _ => [])
    (eagerRelay (env hΔ) (fun _ => ∅) fun _ _ => [])
    (Classical.choose (Countable.exists_injective_nat (Wire.Item 4)))

/-- The run: every message takes `d`. -/
noncomputable def run (d : Time) : Model.Run (epbsFamily (par Δ)) (env hΔ) :=
  (base hΔ).injectRun (fun _ => d) fun _ _ => []

variable {hΔ} {d : Time}

theorem run_faulty (t : Time) : (run hΔ d).faultyAt t = ∅ := by
  rw [run, Run.withEvents_faultyAt]; rfl

theorem honest (v : Fin 4) (t : Time) : (run hΔ d).point.HonestAt v t := by
  change v ∉ (run hΔ d).faultyAt t
  rw [run_faulty]; exact Finset.notMem_empty _

theorem run_horizon : (run hΔ d).horizon = 16 * Δ := Run.withEvents_horizon _ _

theorem run_key : (run hΔ d).key = Equiv.refl _ := Run.withEvents_key _ _

theorem run_sel : (run hΔ d).sel = sel := Run.withEvents_sel _ _

theorem run_hash : Function.Injective (run hΔ d).hash := by
  simp only [run, Run.injectRun, Run.withEvents_eq]
  exact Classical.choose_spec (Countable.exists_injective_nat (Wire.Item 4))

theorem valid (hd : 0 ≤ d) : (run hΔ d).ExecutionValid := by
  refine (base hΔ).injectEvents_valid _ _ ?_ ?_ (fun _ => hd)
    (fun _ _ _ h => absurd h List.not_mem_nil) fun _ _ _ h => absurd h List.not_mem_nil
  · change 0 ≤ 16 * Δ; linarith
  · intro r
    cases r <;> first | exact ⟨rfl, trivial⟩ | rfl | decide

theorem sync (hd : 0 ≤ d) (hdΔ : d < Δ) (h1 : 1 < Δ) :
    (run hΔ d).log.PSync (run hΔ d).point 0 :=
  (base hΔ).injectEvents_psync _ _ (fun _ _ _ h => absurd h List.not_mem_nil)
    (by change 0 ≤ 16 * Δ; linarith) h1 (fun _ => ⟨hd, hdΔ⟩)
    (eagerRelay_txs _ (by rw [Run.injectRun, Run.withEvents_eq]; rfl))

theorem clean : ¬ (run hΔ d).HashCollision :=
  Run.not_hashCollision_of_injective (Run.injectiveHash_iff.2 run_hash)

/-- **Every message takes `d`**: what arrives was sent `d` earlier, or before that. -/
theorem source {i : Nat} {w : Fin 4} {o : (protoOf (epbsFamily (par Δ)) (env hΔ)).Object} {t : Time}
    (h : (run hΔ d).events[i]? = some (.deliver w o t)) :
    ∃ j < i, ∃ e, (run hΔ d).events[j]? = some e ∧ e.time + d ≤ t ∧ o ∈ (run hΔ d).releasesAt j :=
  ((base hΔ).injectEvents_source _ _ (fun _ _ _ h => absurd h List.not_mem_nil) h).resolve_left
    List.not_mem_nil

/-- **What a node has seen that another validator signed, that validator released `d` earlier.** `T`
bounds the times of the deliveries to the node so far. -/
theorem seen_other (hd : 0 ≤ d) {w : Fin 4} {i : Nat} {T : Time}
    (hT : ∀ k < i, ∀ o t, (run hΔ d).events[k]? = some (.deliver w o t) → t ≤ T)
    {o : (protoOf (epbsFamily (par Δ)) (env hΔ)).Object} (ho : o ∈ (run hΔ d).ViewIdx w i)
    {u : Fin 4} (hs : (run hΔ d).signerOf o = some u) (hu : u ≠ w) :
    ∃ t, t + d ≤ T ∧ (run hΔ d).releases u o t := by
  let r := run hΔ d
  have hv : r.ExecutionValid := valid hd
  let G : Nat → Prop := fun k => ∃ e, r.events[k]? = some e ∧
    (e.time + d ≤ T ∨ e.node = w ∧ k < i)
  let P : Nat → (protoOf (epbsFamily (par Δ)) (env hΔ)).Object → Prop := fun _ o =>
    ∀ u, r.signerOf o = some u → u ≠ w → ∃ t, t + d ≤ T ∧ r.releases u o t
  have hcl := r.closed_of_sources P G (fun _ h => h)
    (by
      rintro k j ei ej ⟨e, he, h⟩ hj hei hej hn
      obtain rfl := Option.some.inj (he.symm.trans hei)
      have hle := r.time_le_of_lt hv.sorted hj hei hej
      exact ⟨ej, hej, h.imp (le_trans (by gcongr)) fun h => ⟨hn.trans h.1, hj.trans h.2⟩⟩)
    (by
      rintro k ⟨e, he, h⟩ o ho u hs hu
      have key : ∀ v t, e.node = v → e.time = t → r.SendsAt v k t →
          (r.signerOf o = none ∨ r.signerOf o = some v) → ∃ t, t + d ≤ T ∧ r.releases u o t := by
        rintro v t rfl rfl hse (hs' | hs')
        · exact absurd (hs'.symm.trans hs) (by simp)
        · obtain rfl := Option.some.inj (hs'.symm.trans hs)
          exact ⟨_, h.resolve_right fun h => hu h.1, k, hse, ho⟩
      cases e with
      | tick v t =>
        have ho' := ho
        simp only [Run.releasesAt, he] at ho'
        exact key v t rfl rfl (Or.inl he) (r.tick_signerOf _ v t ho')
      | deliver v p t =>
        have ho' := ho
        simp only [Run.releasesAt, he] at ho'
        exact key v t rfl rfl (Or.inr ⟨p, he⟩) (r.deliver_signerOf _ v p t ho')
      | restart v t => simp [Run.releasesAt, he] at ho)
    (by
      rintro k x o t ⟨e, he, h⟩ hk
      obtain rfl := Option.some.inj (he.symm.trans hk)
      obtain ⟨j, hj, e', he', hle, ho⟩ := source hk
      refine Or.inr ⟨j, hj, ⟨e', he', Or.inl (hle.trans ?_)⟩, ho⟩
      rcases h with h | ⟨rfl, h⟩
      · change t + d ≤ T at h; linarith
      · exact hT k h o t hk)
  obtain ⟨k, p, hk, h, hpo⟩ := r.mem_viewIdx_iff.1 ho
  rcases h with ⟨t, hse, hr⟩ | ⟨t, he⟩
  · obtain ⟨e, he, hn, -⟩ := hse.exists_event
    exact hcl k ⟨e, he, Or.inr ⟨hn, hk⟩⟩ p hr o hpo u hs hu
  · obtain ⟨j, hj, e', he', hle, hr⟩ := source he
    exact hcl j ⟨e', he', Or.inl (hle.trans (hT k hk p t he))⟩ p hr o hpo u hs hu

/-- The deliveries before a cut are not after its time. -/
theorem deliver_le (hd : 0 ≤ d) {i : Nat} (hi : i ≤ (run hΔ d).events.length) :
    ∀ k < i, ∀ w o t, (run hΔ d).events[k]? = some (.deliver w o t) →
      t ≤ (run hΔ d).cutTime i := by
  intro k hk w o t he
  rw [← show (run hΔ d).cutTime (k + 1) = t by unfold Run.cutTime; simp only [he, Event.time]]
  exact ((sysOf_laws epbsSchema (epbsFamily (par Δ)) (Fin 4)).trace ⟨env hΔ, run hΔ d⟩
    (valid hd)).cutTime_mono (k + 1) i hk hi

/-- The deliveries before a tick are of earlier times. -/
theorem deliver_lt (hd : 0 ≤ d) {i : Nat} {v : Fin 4} {T : Time}
    (hi : (run hΔ d).events[i]? = some (.tick v T)) :
    ∀ k < i, ∀ w o t, (run hΔ d).events[k]? = some (.deliver w o t) → t < T := by
  intro k hk w o t he
  obtain ⟨hil, e2⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hkl, e1⟩ := List.getElem?_eq_some_iff.1 he
  have := List.pairwise_iff_getElem.1 (valid (hΔ := hΔ) hd).sorted k i hkl hil hk
  rw [e1, e2] at this
  rcases this with h | ⟨-, h⟩
  · exact h
  · exact absurd h (by simp [Event.phase])

end Consensus.EpbsGoldilocks.LostPayload
end
