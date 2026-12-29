module
public import ConsensusLeanTest.Outage.Rival.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.TableRule.Statement
public import ConsensusLean.Instances.Goldilocks.TableRule.Host
public import ConsensusLean.Instances.Goldilocks.Statements.Correct
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.LeaderFacts
import ConsensusLeanTest.Outage.Rival.Accept
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.ReadSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SleepyNumbers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.OutageSupply
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVotes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReadTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Base
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.SignCalendar
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.QuerySlot
import ConsensusLean.Lemmas.Model.Constant
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SentForward
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PreparationReset
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyPreparationTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.CoefficientAdapters
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.Confirmed
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Members
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedProtection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutagePostStop
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Accountable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.ProposalHeight
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Queries.HealthyRunStock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GuardIdle
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLeanTest.Outage.Rival.Store
import ConsensusLeanTest.Outage.Sleepy

@[expose] public section

/-! # The run with a conflicting block, for Goldilocks

`goldilocks_rivalOutage`: `Rival/Run` says what it shows and what it does not. A block carries the
transactions of its input. -/

namespace Consensus.Goldilocks
open Model AsChainShape Shape Simulation Blocks Outages TableRule

variable {S : Setup} {V : Type} [Fintype V] [DecidableEq V]

/-- With `f` and `s` silent, three of five validators sign attestations, which is no quorum. -/
private theorem few_signers {E : Env V} (rho : Model.Run (compiled (goldilocks S)) E)
    (h5 : Fintype.card V = 5) (hn : 1 ≤ Fintype.card V) {f s : V} (hfs : f ≠ s) {m : Slot}
    (h : SilentBut rho f s (rivalObj S (rho.ownKey f) m)) :
    ∃ sig : Finset (Fin (Fintype.card V)), sig.card < (S.params (pubOf E) hn).toParams.fg.q ∧
      ∀ v i (a : FG.Att (Fintype.card V)), attObj a ∈ rho.ViewIdx v i → a.val ∈ sig := by
  refine ⟨(Finset.univ.erase (rho.ownKey f)).erase (rho.ownKey s), ?_, fun v i a ha => ?_⟩
  · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, h5]
    · change 5 - 1 - 1 < (2 * Fintype.card V + 2) / 3
      omega
    · exact Finset.mem_erase.2 ⟨rho.key.symm.injective.ne hfs.symm, Finset.mem_univ _⟩
  · have key : ∀ u, u = f ∨ u = s → a.val ≠ rho.ownKey u := fun u hu e => by
      have hsig : rho.signerOf (attObj a) = some u := by
        change some (rho.key a.val) = _
        rw [e]; exact congrArg some (rho.key.apply_symm_apply u)
      cases congrArg Obj.msg (h v i _ u ha hsig hu)
    exact Finset.mem_erase.2 ⟨key s (Or.inr rfl), Finset.mem_erase.2 ⟨key f (Or.inl rfl),
      Finset.mem_univ _⟩⟩

private theorem compiled_rivalFacts [S.Stock] (h5 : Fintype.card V = 5) (hn : 1 ≤ Fintype.card V) :
    RivalFacts (V := V) (shapeLeaders S) (compiledHost S) hn (fun _ X x => x ∈ decodeTxs X.input)
      (fun _ k m => rivalObj S k m) .confirmed .finalized where
  role pub m n h := by rw [shapeLeaders_role] at h; exact ShapeRole.proposer.inj h
  auth E k m := by rw [shapeLeaders_role]; rfl
  leaf _ _ _ := rfl
  held {E} rho hv v i hi x hx := by
    obtain ⟨X, hX, hg, hx⟩ := read_held S rho hv hi.1 hi.2 hx hn
    refine ⟨X, ?_, hg, hx⟩
    have := simTraceAt_state_all S rho hn hv v i hi.1
    rw [stateAt_eq] at this
    exact (congrArg (X ∈ ·) (congrArg (fun st => st.fg.tree) this)).mpr hX
  final {E} rho hv f s hfs m h v i hi := by
    obtain ⟨sig, hsig, hatt⟩ := few_signers rho h5 hn hfs h
    exact read_final_nil hv hi.1 hi.2 hsig (hatt v i)
  takes {E} rho hv hash f s hfs m hm h hsel v i t he ht := by
    obtain ⟨sig, hsig, hatt⟩ := few_signers rho h5 hn hfs h
    have node : ∀ i, i ≤ rho.events.length → (nodeAt (compiledHost S (pubOf E) hn) rho v i).fg =
        ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg := fun i h => by
      have := simTraceAt_state_all S rho hn hv v i h
      rw [stateAt_eq] at this
      exact congrArg Goldilocks.NodeState.fg this
    have hil : i < rho.events.length := (List.getElem?_eq_some_iff.1 he).1
    have hvt : v ∉ rho.faultyAt (rho.cutTime (i + 1)) := by
      have : rho.cutTime (i + 1) = t := by unfold Run.cutTime; simp only [he, Event.time]
      rw [this]; exact hv.honest_only _ (List.mem_of_getElem? he)
    rw [shapeLeaders_role] at hsel
    have hslot : ∀ n, (S.params (pubOf E) hn).toParams.slotTime n =
        ((shapeLeaders S).grid (pubOf E)).slotTime n := fun n => by
      rw [shapeLeaders_grid]
      change 4 * E.ΔAC * (n : Int) = (n : Int) * (4 * E.ΔAC)
      ring
    have hms : m ≤ (S.params (pubOf E) hn).toParams.slotOf t := by
      have htime := (hslot m).trans_le ht
      apply Nat.le_findGreatest _ htime
      have hcast := (le_slotTime (S.params (pubOf E) hn).toParams m).trans htime
      exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
    have hY := rival_held (hn := hn) hv hash hsel he hm hms hsig (hatt v i)
    obtain ⟨hrun, hy, hst⟩ := prefix_reader_at S rho hn hv hil hvt
    have hr := Compose.fg_reachable hrun.toLocalRun hy (cutMap S rho hn (i + 1))
    rw [hst] at hr
    refine ⟨rival S rho hn (rho.ownKey f) m, by
        dsimp only; rw [node _ hil]; exact hY,
      by simp [rival, blockOf_eq], rival_slot, fun j hj hcut hjm X hX hXg => ?_⟩
    have hstart := compiled_starts rho hn hv hcut X hX
    have hsub := Compose.tree_mono hrun.toLocalRun hy (cutMap_mono S rho hn hj)
    rw [hst, upTo_state_cutMap S rho hn hv hj hil] at hsub
    dsimp only at hX ⊢
    rw [node _ hcut.1] at hX
    rw [node _ hil]
    refine ⟨hsub hX, ProtocolBlocks.genesis_child_conflicts hr rival_parent (hsub hX) hXg ?_⟩
    rw [rival_slot]
    refine (Params.slotTime_strictMono (S.params (pubOf E) hn).toParams).lt_iff_lt.1 ?_
    rw [hslot m]
    exact hstart.trans_lt hjm

private theorem compiled_rival [S.Stock] (A : ContractAssumptions S) (h5 : Fintype.card V = 5)
    (hn : 1 ≤ Fintype.card V) (correct : SleepyCorrect (shapeLeaders S) (goldilocksAdvert A))
    {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (compiled (goldilocks S)) E) (T b₀ b₁ : Time) (w f : V)
      (x : Tx), (k : Time) * Δ ≤ T ∧ RivalOutage (shapeLeaders S) (goldilocksAdvert A)
        (compiledHost S (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) Δ rho T b₀ b₁ w f x := by
  have hroom : (goldilocksAdvert A).params.Room (Fintype.card V) :=
    (Obligations.meetsObligations_optimalFaultTolerance S A).room_iff _ |>.2 (by omega)
  have lead : ∀ E : Env V, CanLead (shapeLeaders S) (fun _ _ => False) (pubOf E) := fun E =>
    canLead_of_committee (by omega) (exists_lead_selection (goldilocks S)
      (fun pub s => congrFun (congrFun (shapeLeaders_role S) pub) s) E
      (Obligations.meetsObligations_progressFits S A .final ⟨1, A.deepAdmits_one⟩ (pubOf E)) hn)
  exact exists_rivalOutage (compiled_rivalFacts h5 hn) (Obligations.meetsObligations_admissible S A)
    hroom (by omega) (correct.liveOn _ V [1]) (fun rho hv => (correct V _ rho hv).imp_left
      fun h => ⟨_, h⟩) (compiled_leadersSend (K := goldilocksAdvert A)
    (Obligations.sleepyNumbers S A)) lead rfl rfl rfl hΔ k

/-- **In a Goldilocks outage an honest node holds a block of the faulty leader that conflicts with
the block of a stable transaction, and every ready node still reads the transaction after
recovery.** -/
theorem goldilocks_rivalOutage (S : Setup) (hq : ∀ gp, S.quorum gp = .stock gp.n gp.hn)
    (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V] (h5 : Fintype.card V = 5)
    {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (goldilocksFamily S) E) (T b₀ b₁ : Time) (w f : V) (x : Tx),
      (k : Time) * Δ ≤ T ∧ RivalOutage (goldilocksLeaders S) (goldilocksAdvert A)
        (goldilocksHost S (pubOf E) (by change 1 ≤ Fintype.card V; omega))
        (fun X x => x ∈ decodeTxs X.input) Δ rho T b₀ b₁ w f x := by
  have : S.Stock := ⟨hq⟩
  have hn : 1 ≤ Fintype.card V := by omega
  exact of_compiled_led S (p := fun F L N => SleepyCorrect L (goldilocksAdvert A) →
    ∃ (E : Env V) (rho : Model.Run F E) (T b₀ b₁ : Time) (w f : V) (x : Tx), (k : Time) * Δ ≤ T ∧
      RivalOutage L (goldilocksAdvert A) (N (pubOf E) hn) (fun X x => x ∈ decodeTxs X.input) Δ rho
        T b₀ b₁ w f x)
    (fun correct => compiled_rival A h5 hn correct hΔ k)
    (sleepyCorrect_of_assumptions S hq A)

end Consensus.Goldilocks
end
