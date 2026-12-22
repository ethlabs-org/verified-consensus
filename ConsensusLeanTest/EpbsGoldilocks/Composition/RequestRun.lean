module
public import ConsensusLeanTest.EpbsGoldilocks.G5Rejection.Counterexample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Composition.RequestSource
public import ConsensusLean.Dynamic.Spec.Membership
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # A validator-set request on a finalized ePBS read

The request run `RX` is the G5 run (`G5Rejection.Run`) with the exit request `exitTx` of key slot
`1` in the beacon inputs of `B` and `C` (`R3 reqs`). It is valid and has no excuse
(`requestRun_valid`). At the end cut `3` the honest reader `0` has finalized `C` (finalized by the
faulty FG supermajority), and both of its read chains are `G, (B, FULL), (C, PENDING)`. It holds
`B`'s signed envelope, whose payload decodes to the transaction `2`, and no envelope of `C`: `C`'s
payload is withheld.

The theorems below instantiate the lemmas of `Lemmas.Composition.RequestSource` on this run, so
each premise is reached:

* `requestRun_source`: the source of either output is `[B, C]`, and its requests are
  `[exitTx, exitTx]`.
* `requestRun_repeated`: the request occurs in a parent and its child. The source keeps both
  occurrences (`count_beaconHeaders` at `B` and at `C`), and the read holds it once.
* `requestRun_read`: the read is `[exitTx, 2]`.
* `requestRun_withheld_request`, `requestRun_emptyAdapter_drops`, `requestRun_pins_do_not_bind`:
  `C` is PENDING with its payload withheld and carries the request on the finalized chain, so
  `emptyAdapter_drops` and `pins_do_not_bind` apply at `.finalized`.
* `requestRun_payload_only`: `2` is a FULL-payload transaction of `B`, in the read and not a
  request (`payload_only_not_requested`).
* `requestRun_exit`: canonical membership of the source's requests zeroes slot `1`; the second
  occurrence is a replay and changes nothing.
* `sibling_source`: a concrete state, not a reachable one: the reader's state with an extra
  sibling `bB'` of `B` carrying the same request. The finalized source is unchanged and does not
  contain the sibling. -/

namespace Consensus.EpbsGoldilocks.Composition.RequestRun

open Goldilocks Model G5Rejection

/-- The exit of key slot `1` with nonce `0`, in the format `Valset.Request.decode` reads. -/
def exitTx : Tx := Nat.pair 2 (Nat.pair 0 0)

/-- The transactions in the beacon inputs of `B` and `C`. -/
abbrev reqs : List Tx := [exitTx]

/-- The G5 run with `exitTx` in the beacon inputs of `B` and `C`. -/
noncomputable abbrev RX : (epbsSystem ep3 V3).Run := R3 reqs

/-- The beacon type of the run's reads. -/
abbrev Bcn := Beacon (Fintype.card V3)

/-- Genesis, `B` and `C` of the request run at the beacon type of its reads. -/
noncomputable def xG : Bcn := bG
/-- `B`, carrying `exitTx`. -/
def xB : Bcn := bB reqs
/-- `C`, carrying `exitTx`. -/
def xC : Bcn := bC reqs

/-- The honest reader's state at the end cut `3`. -/
noncomputable abbrev LX : Loc := Reads.atCut RX 0 3

theorem inv_LX : Inv reqs 4 true true LX := inv3

theorem decode_reqs : Blocks.decodeTxs (Blocks.encodeTxs reqs) = reqs := by
  simp only [Blocks.decodeTxs, Blocks.encodeTxs, Encodable.encodek, Option.getD_some]

theorem decode_payload : Blocks.decodeTxs envP.payload = [2] := by
  rw [show envP.payload = Blocks.encodeTxs [2] by decide]
  simp only [Blocks.decodeTxs, Blocks.encodeTxs, Encodable.encodek, Option.getD_some]

theorem exitTx_ne : exitTx ≠ 2 := by decide

/-- **The request run is valid**, has no excuse, and reader `0` is honest at `16`. -/
theorem requestRun_valid : (epbsSystem ep3 V3).Valid RX ∧ ¬ (epbsSystem ep3 V3).Excuse RX ∧
    RX.2.point.HonestAt 0 16 :=
  ⟨run3_valid, run3_noExcuse, by change (0 : V3) ∉ ({1, 2} : Finset V3); decide⟩

/-- Both read chains of the reader: genesis EMPTY, `B` FULL, `C` PENDING. -/
theorem chain_LX (g : Output) :
    Family.chain LX g = [(xG, .empty), (xB, .full), (xC, .pending)] := by
  cases g
  · change refinedPath (LX.node.ac.blocks.map Prod.fst)
      (AC.refinedTip (Family.params LX) LX.node.ac (Node.frame LX.node) LX.time) = _
    rw [inv_LX.tip, inv_LX.blocks, path4]
    rfl
  · obtain ⟨as, has⟩ := inv_LX.fg
    change refinedPath (LX.node.ac.blocks.map Prod.fst) ⟨LX.node.fg.F.root, .pending⟩ = _
    rw [has, inv_LX.blocks]
    exact path4

theorem entries_LX (g : Output) :
    Family.beaconEntries LX g = [(xB, .full), (xC, .pending)] := by
  refine (Family.beaconEntries_eq LX g).trans ?_
  rw [chain_LX]
  rfl

theorem headers_LX (g : Output) : Family.beaconHeaders LX g = [xB, xC] := by
  refine (Family.beaconHeaders_eq LX g).trans ?_
  rw [chain_LX]
  rfl

/-- **The source** of either output: `B` then `C`, each carrying `exitTx`. -/
theorem requestRun_source (g : Output) :
    beaconRequestSource RX g 0 3 = [xB, xC] ∧
      beaconRequests (beaconRequestSource RX g 0 3) = [exitTx, exitTx] := by
  have h : beaconRequestSource RX g 0 3 = [xB, xC] :=
    (beaconRequestSource_eq RX g 0 3).trans (headers_LX g)
  refine ⟨h, ?_⟩
  rw [h]
  refine (beaconRequests_eq _).trans ?_
  change Blocks.decodeTxs (Blocks.encodeTxs reqs) ++ (Blocks.decodeTxs (Blocks.encodeTxs reqs) ++
    []) = _
  rw [decode_reqs]
  rfl

theorem binds_B : envP.Binds (xB) id := ⟨rfl, rfl, rfl, rfl⟩

theorem payloadTxs_B : Family.payloadTxs LX (xB, .full) = [2] := by
  rw [Family.payloadTxs_eq, inv_LX.env]
  simp only [↓reduceIte]
  erw [List.find?_cons_of_pos]
  · change Blocks.decodeTxs envP.payload ++ [] = [2]
    rw [decode_payload]
    rfl
  · simp only [decide_eq_true_eq]
    exact binds_B

theorem payloadTxs_C : Family.payloadTxs LX (xC, .pending) = [] := by
  rw [Family.payloadTxs_eq]
  simp

/-- **The read** of either output: `exitTx` once, then `B`'s payload transaction `2`. -/
theorem requestRun_read (g : Output) :
    ((epbsSystem ep3 V3).trace RX).read g 0 3 = [exitTx, 2] := by
  refine (read_eq_beaconRequestSource RX g 0 3).1.trans ?_
  change ((Family.beaconEntries LX g).flatMap fun x =>
    Blocks.decodeTxs x.1.input ++ Family.payloadTxs LX x).eraseDups = _
  rw [entries_LX]
  change (Blocks.decodeTxs (Blocks.encodeTxs reqs) ++ Family.payloadTxs LX (xB, .full) ++
    (Blocks.decodeTxs (Blocks.encodeTxs reqs) ++ Family.payloadTxs LX (xC, .pending) ++
      [])).eraseDups = _
  rw [decode_reqs, payloadTxs_B, payloadTxs_C]
  decide

theorem beacon_ne {n : Nat} {X Y : Beacon n} (h : X.root ≠ Y.root) : X ≠ Y :=
  fun e => h (e ▸ rfl)

open Classical in
/-- **A repeated request.** `exitTx` is in the beacon inputs of the parent `B` and of its child
`C`. The source holds each block exactly as often as the read chain (`count_beaconHeaders`), so
its requests keep both occurrences, while the deduplicated read holds `exitTx` once. -/
theorem requestRun_repeated (g : Output) :
    (beaconRequestSource RX g 0 3).count xB = 1 ∧
      (beaconRequestSource RX g 0 3).count xC = 1 ∧
      (beaconRequests (beaconRequestSource RX g 0 3)).count exitTx = 2 ∧
      (((epbsSystem ep3 V3).trace RX).read g 0 3).count exitTx = 1 := by
  have key (B : Bcn) : (beaconRequestSource RX g 0 3).count B =
      if B.slot = 0 then 0 else ((Family.chain LX g).map Prod.fst).count B :=
    (congrArg (List.count B) (beaconRequestSource_eq RX g 0 3)).trans
      (count_beaconHeaders (Reads.atCut RX 0 3) g B)
  refine ⟨(key _).trans ?_, (key _).trans ?_, ?_, ?_⟩
  · rw [ite_eq_right_iff.2 (fun h => absurd h (by decide)), chain_LX]
    simp only [List.map_cons, List.map_nil]
    rw [List.count_cons_of_ne, List.count_cons_self, List.count_cons_of_ne, List.count_nil]
    all_goals exact beacon_ne (by decide)
  · rw [ite_eq_right_iff.2 (fun h => absurd h (by decide)), chain_LX]
    simp only [List.map_cons, List.map_nil]
    rw [List.count_cons_of_ne, List.count_cons_of_ne, List.count_cons_self, List.count_nil]
    all_goals exact beacon_ne (by decide)
  · rw [(requestRun_source g).2]
    decide
  · rw [requestRun_read]
    decide

/-- **A request in a block whose payload is withheld.** `C` carries `exitTx` and is PENDING on
the reader's finalized chain, and the reader holds no envelope binding `C`. -/
theorem requestRun_withheld_request :
    xC ∈ beaconRequestSource RX .finalized 0 3 ∧
      exitTx ∈ Blocks.decodeTxs (xC).input ∧
      (xC, Status.pending) ∈ Family.chain LX .finalized ∧
      ∀ e ∈ LX.node.ac.envelopes, ¬ e.1.Binds (xC) id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(requestRun_source .finalized).1]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · change exitTx ∈ Blocks.decodeTxs (Blocks.encodeTxs reqs)
    rw [decode_reqs]
    exact List.mem_singleton_self _
  · rw [chain_LX]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  · intro e he hb
    rw [inv_LX.env] at he
    obtain rfl := List.mem_singleton.1 he
    exact absurd hb.2.2.1 (by decide)

/-- **`emptyAdapter_drops` at `.finalized`**, at the withheld block `C`: the request is in the
read, the empty adapter decodes no request and fails `ReadsSource`. -/
theorem requestRun_emptyAdapter_drops :
    exitTx ∈ ((epbsSystem ep3 V3).trace RX).read .finalized 0 3 ∧
      exitTx ∉ adapterRequests emptyAdapter (beaconRequestSource RX .finalized 0 3) ∧
      ¬ ReadsSource emptyAdapter (beaconRequestSource RX .finalized 0 3) :=
  emptyAdapter_drops RX .finalized 0 3 requestRun_withheld_request.1
    requestRun_withheld_request.2.1

/-- **`pins_do_not_bind` at `.finalized`**: the empty adapter pins to itself at the same read. -/
theorem requestRun_pins_do_not_bind :
    Pins emptyAdapter emptyAdapter (beaconRequestSource RX .finalized 0 3) ∧
      ¬ ReadsSource emptyAdapter (beaconRequestSource RX .finalized 0 3) :=
  pins_do_not_bind RX .finalized 0 3 requestRun_withheld_request.1
    requestRun_withheld_request.2.1

/-- **`payload_only_not_requested`** at `B`: its FULL payload transaction `2` is in the read of
either output, and no beacon input of the source carries it. -/
theorem requestRun_payload_only (g : Output) :
    2 ∈ Family.out LX g ∧ 2 ∉ beaconRequests (Family.beaconHeaders LX g) := by
  refine payload_only_not_requested LX g (x := (xB, .full))
    (by rw [entries_LX]; exact List.mem_cons_self ..)
    (by rw [payloadTxs_B]; exact List.mem_singleton_self _) fun B hB h => ?_
  rw [headers_LX] at hB
  have hi : B.input = Blocks.encodeTxs reqs := by
    rcases List.mem_pair.1 hB with rfl | rfl <;> rfl
  rw [hi, decode_reqs, List.mem_singleton] at h
  exact exitTx_ne h.symm

/-- **An exit through the source.** Canonical membership of the source's requests, in order,
zeroes slot `1` and leaves the others at their genesis unit. The second occurrence is a replay
of the same owner and nonce, so the log with one occurrence gives the same table. -/
theorem requestRun_exit :
    (Valset.members ((beaconRequests (beaconRequestSource RX .finalized 0 3)).map
        (Valset.Entry.request · 0)) : Weight (Fin 3)) = ![1, 0, 1] ∧
      (Valset.members [Valset.Entry.request exitTx 0] : Weight (Fin 3)) = ![1, 0, 1] := by
  rw [(requestRun_source .finalized).2]
  constructor <;>
  · funext i
    fin_cases i <;>
      simp [Valset.members, Valset.membersOn, List.zipIdx, Valset.memberStep, exitTx,
        Valset.Request.decode, Valset.applyRequest, Valset.genesis, Function.update]

/-- A sibling of `B`: the same parent, slot and beacon input, another root. -/
def bB' : Bcn := { xB with root := 6 }

/-- The reader's state with the sibling `bB'` also held. A concrete state, not a reachable one. -/
noncomputable def LS : Loc :=
  { LX with node := { LX.node with ac := { LX.node.ac with
    blocks := (bB', 16) :: LX.node.ac.blocks } } }

open Classical in
/-- **Identical siblings.** The sibling `bB'` carries the same request as `B` and is held by the
node, yet the finalized source is still `[B, C]` and holds the sibling zero times
(`count_beaconHeaders`): only the read chain's copy counts. -/
theorem sibling_source :
    (bB', (16 : Time)) ∈ LS.node.ac.blocks ∧ bB'.input = xB.input ∧ bB' ≠ xB ∧
      Family.beaconHeaders LS .finalized = [xB, xC] ∧
      (Family.beaconHeaders LS .finalized).count bB' = 0 := by
  have hc : Family.chain LS .finalized =
      [(xG, .empty), (xB, .full), (xC, .pending)] := by
    obtain ⟨as, has⟩ := inv_LX.fg
    change refinedPath (((bB', (16 : Time)) :: LX.node.ac.blocks).map Prod.fst)
      ⟨LX.node.fg.F.root, .pending⟩ = _
    rw [has, inv_LX.blocks]
    rfl
  have hh : Family.beaconHeaders LS .finalized = [xB, xC] := by
    refine (Family.beaconHeaders_eq LS _).trans ?_
    rw [hc]
    rfl
  refine ⟨List.mem_cons_self .., rfl, beacon_ne (by decide), hh,
    (count_beaconHeaders LS .finalized _).trans ?_⟩
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide)), hc]
  simp only [List.map_cons, List.map_nil]
  rw [List.count_cons_of_ne, List.count_cons_of_ne, List.count_cons_of_ne, List.count_nil]
  all_goals exact beacon_ne (by decide)

end Consensus.EpbsGoldilocks.Composition.RequestRun

end
