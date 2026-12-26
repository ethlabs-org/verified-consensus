module
public import ConsensusLeanTest.Outage.Rival.Run
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.TableHost
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.LeaderFacts
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReadSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.TableRule.Link
import ConsensusLeanTest.Outage.Rival.Store
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

@[expose] public section

/-! # The run with a conflicting block, for ePBS

`epbs_rivalOutage`: `Rival/Run` says what it shows and what it does not. The block of the faulty
leader is a beacon block with a bid of its own. A block carries the transactions of its input and
those of the payload that its bid commits to. -/

namespace Consensus.EpbsGoldilocks
open Goldilocks Model Family Wire FGProjection FGProjection.Calls FGProjection.RunCuts Outages
  Goldilocks.TableRule

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- An empty block on genesis for slot `m`, with a bid of its proposer `k`. -/
def rivalItem {n : Nat} (k : Fin n) (m : Nat) : Item n :=
  ⟨none, m, Blocks.encodeTxs [], [], ⟨none, ⟨m, k, Blocks.encodeTxs [], 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- Its object: `k` signs it as the proposer of slot `m`, and it carries nothing. -/
def rivalObj {n : Nat} (k : Fin n) (m : Nat) : Object n :=
  .mk (.signed k (.proposer m)) (.item (rivalItem k m)) []

/-- The transactions that a block carries. -/
def Carries {n : Nat} (X : Beacon n) (x : Tx) : Prop :=
  x ∈ Blocks.decodeTxs X.input ∨ x ∈ Blocks.decodeTxs X.acPayload.bid.digest

variable {E : Env V} (rho : Model.Run (epbsFamily ep) E) (hn : 1 ≤ Fintype.card V)

/-- Every transaction that a node reads is carried by a block that it holds. -/
private theorem read_held {g : epbsSchema.Id} {v : V} {i : Nat} {x : Tx}
    (hx : x ∈ rho.readIdx g v i) :
    ∃ D ∈ (rho.stateBefore i v).st.node.fg.tree, D.slot ≠ 0 ∧ Carries D x := by
  change x ∈ Family.out (Reads.atCut ⟨E, rho⟩ v i) g at hx
  unfold Family.out at hx
  obtain ⟨⟨B, s⟩, hB, hx⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx)
  dsimp only at hx
  split at hx
  · cases hx
  rename_i hslot
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_collect _ _ _ hB)
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff _).1 (headers_atCut ⟨E, rho⟩ v i) e he
  have hroot : D.root = e.1.root := by rw [← hDe]; rfl
  have hDt : D ∈ (rho.stateBefore i v).st.node.fg.tree := by
    change _ = some D
    rw [hroot]; exact hD
  rw [← hDe] at hx hslot
  refine ⟨D, hDt, hslot, ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact Or.inl hx
  · split at hx
    swap
    · cases hx
    obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
    have hbind := List.find?_some (Option.mem_toList.1 hP)
    have hpay : P.1.payload = D.acPayload.bid.digest := (@of_decide_eq_true _ (_) hbind).2.2.2
    rw [hpay] at hx
    exact Or.inr hx

/-- A block with a slot is not genesis. -/
private theorem root_ne {v : V} {i : Nat} {D : Beacon (Fintype.card V)}
    (hD : D ∈ (rho.stateBefore i v).st.node.fg.tree) (h : D.slot ≠ 0) :
    D.root ≠ ep.genesisRoot := fun e => by
  obtain ⟨-, hU, hg, -⟩ := Store.accepted_tree _ _ _ _ (reachable_atCut (r := ⟨E, rho⟩) v i)
  obtain rfl := hU.1 hD hg e
  exact h rfl

/-- With `f` and `s` silent, three of five validators sign attestations, which is no quorum. -/
private theorem few_signers (h5 : Fintype.card V = 5) {f s : V} (hfs : f ≠ s) {m : Nat}
    (h : SilentBut rho f s (rivalObj (rho.ownKey f) m)) :
    ∃ sig : Finset (Fin (Fintype.card V)), sig.card < (2 * Fintype.card V + 2) / 3 ∧
      ∀ v i, ∀ B ∈ (rho.stateBefore i v).st.node.fg.tree, ∀ a ∈ B.fgPayload, a.val ∈ sig := by
  have hn : 0 < (pubOf E).n := by change 0 < Fintype.card V; omega
  refine ⟨(Finset.univ.erase (rho.ownKey f)).erase (rho.ownKey s), ?_, fun v i B hB a ha => ?_⟩
  · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, h5]
    · decide
    · exact Finset.mem_erase.2 ⟨rho.key.symm.injective.ne hfs.symm, Finset.mem_univ _⟩
  · obtain rfl | ⟨o, ho, it, -, -, -, hat, -⟩ :=
      prov_iff.1 ((treeFrom_stateBefore rho (hn' := hn) i v).prov hB)
    · cases ha
    obtain ⟨x, hx, hxa, hxm⟩ := hat a ha
    have hview := part_in_view rho ho hx
    have key : ∀ u, u = f ∨ u = s → a.val ≠ rho.ownKey u := fun u hu e => by
      have hsig : rho.signerOf x = some u := by
        obtain ⟨auth, msg, cs⟩ := x
        change auth = _ at hxa
        subst auth
        change some (rho.key a.val) = _
        rw [e]; exact congrArg some (rho.key.apply_symm_apply u)
      have := h v i x u hview hsig hu
      rw [this] at hxm
      cases hxm
    exact Finset.mem_erase.2 ⟨key s (Or.inr rfl), Finset.mem_erase.2 ⟨key f (Or.inl rfl),
      Finset.mem_univ _⟩⟩

/-- The block of `rivalObj`. -/
private noncomputable def rival (k : Fin (Fintype.card V)) (m : Nat) : Beacon (Fintype.card V) :=
  (rivalItem k m).beacon ep.genesisRoot (rho.hash (rivalItem k m)) k

variable {rho} {f : Fin (Fintype.card V)} {m : Nat}

/-- A held block with the root of `rival` is `rival`, when the hash is injective and `f` leads slot
`m`. -/
private theorem eq_rival_of_root (hash : Function.Injective rho.hash)
    (hsel : rho.sel (.proposer m) = {f}) {v : V} {i : Nat}
    (hi : Goldilocks.TableRule.HonestCut rho v i) {C : Beacon (Fintype.card V)}
    (hC : C ∈ (rho.stateBefore i v).st.node.fg.tree) (hr : C.root = (rival rho f m).root) :
    C = rival rho f m := by
  have hn : 0 < (pubOf E).n := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain rfl | ⟨o, ho, it, -, ha, hCi, -, -⟩ :=
    prov_iff.1 ((treeFrom_stateBefore rho (hn' := hn) i v).prov hC)
  · have h1 : ep.genesisRoot = taggedRoot ep.genesisRoot (rho.hash (rivalItem f m)) := hr
    unfold taggedRoot at h1
    split_ifs at h1 <;> omega
  have h1 : taggedRoot ep.genesisRoot (rho.hash it) =
      taggedRoot ep.genesisRoot (rho.hash (rivalItem f m)) :=
    (congrArg (·.root) hCi).symm.trans hr
  have h2 : it = rivalItem f m := hash (by
    unfold taggedRoot at h1; split_ifs at h1 <;> omega)
  subst h2
  have h3 : C.slot = m := congrArg (·.slot) hCi
  have h4 : C.proposer = f := by
    have hview := part_in_view rho ho (Obj.Contains.refl o)
    have := rho.selected_of_observed ⟨v, i, hi.1, hi.2, hview⟩ (Obj.Contains.refl o) ha
    rw [h3] at this
    exact Finset.mem_singleton.1 (hsel ▸ this)
  rw [hCi, h4]
  rfl

/-- **An honest node takes the faulty leader's block.** -/
private theorem rival_held [ep.Stock] (hv : rho.ExecutionValid) (hash : Function.Injective rho.hash)
    (hsel : rho.sel (.proposer m) = {f}) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.deliver v (rivalObj f m) t)) (hm : 0 < m)
    (ht : 4 * E.ΔAC * (m : Int) ≤ t) {sig : Finset (Fin (Fintype.card V))}
    (hs : sig.card < (2 * Fintype.card V + 2) / 3)
    (hatt : ∀ i, ∀ B ∈ (rho.stateBefore i v).st.node.fg.tree, ∀ a ∈ B.fgPayload, a.val ∈ sig) :
    rival rho f m ∈ (rho.stateBefore (i + 1) v).st.node.fg.tree := by
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  have hv' : (epbsSystem ep V).Valid r := hv
  have hslot : (rivalItem f m).slot ≤ (Family.params (Reads.atCut r v i)).slot t := by
    apply Nat.le_findGreatest _ ht
    have hcast : (m : Int) ≤ t := by
      have := E.ΔAC_pos
      have h1 : (1 : Int) * m ≤ 4 * E.ΔAC * m :=
        mul_le_mul_of_nonneg_right (by dsimp only [Time] at *; omega) (Int.natCast_nonneg m)
      dsimp only [Time] at *; omega
    exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
  have hT := tracked_of_deliver hv' (r := r) he (x := rivalObj f m) rfl (Obj.Contains.refl _) hslot
  have hgen : ∀ k, (Reads.atCut r v k).node.fg.blocks ep.genesisRoot =
      some ((Family.params (Reads.atCut r v k)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r v k))).genesisPayload) := fun k =>
    (Store.accepted_tree _ _ _ _ (reachable_atCut (r := r) v k)).2.2.1
  have hseen := seen_of_tracked_ready hv' v (i + 1) (x := rivalObj f m) rfl hT (hgen (i + 1)) hm
    (fun h => by cases h)
  have h0 : rivalObj f m ∉ (Reads.atCut r v 0).seen := by
    rw [show (Reads.atCut r v 0).seen = [] from rfl]; exact List.not_mem_nil
  obtain ⟨l, hl, hl0, hl1⟩ := exists_first_step
    (P := fun k => rivalObj f m ∈ (Reads.atCut r v k).seen) h0 hseen
  refine held_atCut_mono (r := r) v (show l + 1 ≤ i + 1 by omega) ?_
  have hlog := ((CallLog.itemLogged_iff _ _ _ _).mp (eventLog_itemLogged r v l)).2 _ hl1 hl0
    (rivalItem f m) f m rfl rfl none
    ((CallLog.itemCheck_iff _ _ _ _ _ _).2 ⟨rfl, rfl, rfl, by simp [rivalObj, rivalItem,
      Wire.carried, Obj.carried], by simp [rivalItem]⟩)
    (fun P _ => ⟨Or.inl rfl, by simp⟩)
  have hil : i < rho.events.length := (List.getElem?_eq_some_iff.1 he).1
  have hcut : ∀ k ≤ i + 1, Goldilocks.TableRule.HonestCut rho v k := fun k hk => by
    refine ⟨hk.trans hil, fun h => hv.honest_only _ (List.mem_of_getElem? he) ?_⟩
    have hct : rho.cutTime (i + 1) = t := by unfold Run.cutTime; simp only [he, Event.time]
    have hle := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r
      hv).cutTime_mono k (i + 1) hk hil
    change rho.cutTime k ≤ rho.cutTime (i + 1) at hle
    rw [hct] at hle
    exact rho.faultyAt_mono hle h
  have found : ∀ {k X}, k ≤ i + 1 →
      (Reads.atCut r v k).node.fg.blocks (rival rho f m).root = some X →
      rival rho f m ∈ (Reads.atCut r v k).node.fg.tree := by
    intro k X hk hX
    have hXr := Store.Reachable.blocks_root (reachable_atCut v k) hX
    have hXt : X ∈ (Reads.atCut r v k).node.fg.tree := by
      change (Reads.atCut r v k).node.fg.blocks X.root = some X
      rw [hXr]; exact hX
    exact eq_rival_of_root hash hsel (hcut k hk) hXt hXr ▸ hXt
  rcases hlog with ⟨X, hX⟩ | ⟨e, hel, acc, hce⟩
  · exact found (by omega) hX
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hel
  have hll := lt_length_of_mem_eventLog hel
  cases acc with
  | true => exact accept_tree hv' ⟨hll, e, hel, hce⟩
  | false =>
    have hb := fgBeforeCall_tree_bounds (r := r) v l p
    have hr := reachable_fgBeforeCall (r := r) v l p
    cases hnew : (fgBeforeCall r v l p).blocks (rival rho f m).root with
    | some X =>
      have hXr := Store.Reachable.blocks_root hr hnew
      have hXt : X ∈ (fgBeforeCall r v l p).tree := by
        change (fgBeforeCall r v l p).blocks X.root = some X
        rw [hXr]; exact hnew
      exact eq_rival_of_root hash hsel (hcut (l + 1) (by omega)) (hb.2 hXt) hXr ▸ hb.2 hXt
    | none =>
      have hF := ProtocolBlocks.finalized_eq_genesis hr hs fun B hB a ha =>
        hatt (l + 1) B (hb.2 hB) a ha
      obtain ⟨st', hst⟩ := ProtocolBlocks.onBlock_genesis_child hr hF (B := rival rho f m) rfl hnew
        hm rfl
      have := fgBeforeCall_of_refused_block hp hce
      cases hst.symm.trans this

/-- With too few signers of attestations nothing is read as final. -/
private theorem read_final_nil [ep.Stock] {v : V} {i : Nat} {sig : Finset (Fin (Fintype.card V))}
    (hs : sig.card < (2 * Fintype.card V + 2) / 3)
    (hatt : ∀ B ∈ (rho.stateBefore i v).st.node.fg.tree, ∀ a ∈ B.fgPayload, a.val ∈ sig) :
    rho.readIdx .finalized v i = [] := by
  have hr := reachable_atCut (r := ⟨E, rho⟩) v i
  have hF := ProtocolBlocks.finalized_eq_genesis hr hs hatt
  obtain ⟨-, hU, hg, -⟩ := Store.accepted_tree _ _ _ _ hr
  have key : ∀ k s, ∀ y ∈ refinedPath.collect
      ((Reads.atCut ⟨E, rho⟩ v i).node.ac.blocks.map Prod.fst) k ⟨ep.genesisRoot, s⟩,
      y.1.slot = 0 := by
    intro k s y hy
    cases k with
    | zero => cases hy
    | succ k =>
      rw [refinedPath.collect] at hy
      split at hy
      · cases hy
      rename_i B hB
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hB)
      obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff _).1 (headers_atCut ⟨E, rho⟩ v i) e he
      have hroot : e.1.root = ep.genesisRoot := by
        simpa using List.find?_some hB
      have hDr := Store.Reachable.blocks_root hr hD
      have hDt : D ∈ (Reads.atCut ⟨E, rho⟩ v i).node.fg.tree := by
        change _ = some D
        rw [hDr]; exact hD
      obtain rfl := hU.1 hDt hg (hDr.trans hroot)
      rw [← hDe] at hy
      obtain rfl := List.mem_singleton.1 hy
      rfl
  change Family.out (Reads.atCut ⟨E, rho⟩ v i) .finalized = []
  unfold Family.out
  rw [List.flatMap_eq_nil_iff.2 fun y hy => ?_]
  · rfl
  · change y ∈ refinedPath _ ⟨(Reads.atCut ⟨E, rho⟩ v i).node.fg.F.root, .pending⟩ at hy
    rw [hF] at hy
    exact ite_eq_left (key _ _ y hy)

private theorem epbs_rivalFacts [ep.Stock] (h5 : Fintype.card V = 5) (hn : 1 ≤ Fintype.card V) :
    RivalFacts (V := V) (epbsLeaders ep) (epbsHost ep) hn (fun _ => Carries)
      (fun _ k m => rivalObj k m) .confirmed .finalized where
  role pub m n h := Role.proposer.inj h
  auth _ _ _ := rfl
  leaf _ _ _ := rfl
  held rho _ v i _ x hx := by
    obtain ⟨D, hD, h0, hx⟩ := read_held rho hx
    exact ⟨D, hD, root_ne rho hD h0, hx⟩
  final rho _ f s hfs m h v i _ := by
    obtain ⟨sig, hsig, hatt⟩ := few_signers rho h5 hfs h
    exact read_final_nil hsig (hatt v i)
  takes {E} rho hv hash f s hfs m hm h hsel v i t he ht := by
    obtain ⟨sig, hsig, hatt⟩ := few_signers rho h5 hfs h
    have hslot : ∀ n : Nat, 4 * E.ΔAC * (n : Int) = ((epbsLeaders ep).grid (pubOf E)).slotTime n :=
      fun n => by
        change _ = (n : Int) * (4 * E.ΔAC)
        ring
    have hY := rival_held hv hash hsel he hm ((hslot m).trans_le ht) hsig (hatt v)
    refine ⟨rival rho (rho.ownKey f) m, hY, rfl, rfl, fun j hj hcut hjm X hX hXg => ?_⟩
    have hstart := epbs_starts rho hn hv hcut X hX
    have hX' := held_atCut_mono (r := ⟨E, rho⟩) v hj hX
    refine ⟨hX', ProtocolBlocks.genesis_child_conflicts
      (reachable_atCut (r := ⟨E, rho⟩) v (i + 1)) rfl hX' hXg ?_⟩
    refine (Params.slotTime_strictMono (clock ep (pubOf E) hn).toParams).lt_iff_lt.1 ?_
    exact hstart.trans_lt (hjm.trans_eq (hslot m).symm)

variable (ep V) in
/-- **In an ePBS outage an honest node holds a block of the faulty leader that conflicts with the
block of a stable transaction, and every ready node still reads the transaction after recovery.** -/
theorem epbs_rivalOutage (hq : ∀ gp, ep.quorum gp = .stock gp.n gp.hn)
    (h5 : Fintype.card V = 5) {Δ : Time} (hΔ : 1 < Δ) (k : Nat) :
    ∃ (E : Env V) (rho : Model.Run (epbsFamily ep) E) (T b₀ b₁ : Time) (w f : V) (x : Tx),
      (k : Time) * Δ ≤ T ∧ RivalOutage (epbsLeaders ep) (epbsAdvert ep)
        (epbsHost ep (pubOf E) (by change 1 ≤ Fintype.card V; omega)) Carries Δ rho T b₀ b₁
        w f x := by
  have : ep.Stock := ⟨hq⟩
  have hn : 1 ≤ Fintype.card V := by omega
  have hroom : (epbsAdvert ep).params.Room (Fintype.card V) := by
    rw [h5]
    change (1 / 2 : ℚ) * (5 : Nat) < (5 : Nat) - 2 ∧
      1 < (1 / 3 : ℚ) * ((5 : Nat) - 1) ∧ 1 < (1 / 2 : ℚ) * ((5 : Nat) - 1)
    norm_num
  have a := Correct.admissible (ep := ep)
  obtain ⟨E, rho, T, b₀, b₁, w, f, x, hT, h⟩ := exists_rivalOutage (K := epbsTxAdvert ep 1)
    (epbs_rivalFacts h5 hn) ⟨a.catchUp_pos, a.θ_range, a.β_range, a.α_range, a.budget_pos⟩ hroom
    (by omega) (Correct.liveOn (by omega) fun hv hc _ h => Correct.runSleepy_of_stock hv hc h)
    (fun rho hv => (Correct.sleepyCorrect V _ rho hv).imp_left fun h => ⟨_, h.2 1⟩)
    Correct.leadersSend (Correct.canLead (by omega)) rfl rfl rfl hΔ k
  exact ⟨E, rho, T, b₀, b₁, w, f, x, hT, h.clean, h.outage, h.active, h.faulty, h.awake,
    h.submitted, h.stable, h.carried, h.rival, h.late, h.notFinal, h.survives⟩

end Consensus.EpbsGoldilocks
end
