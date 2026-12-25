module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.FinalAnc
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The model-owned request source of an ePBS read

A validator-set request counts only if the beacon chain itself carries it: the source of a read is
the list of non-genesis beacon headers on the node's read chain, oldest first, taken from the same
node state and the same chain (`Family.chain`) as the read (`Family.out`). It is defined from the
model alone, with no decoder or adapter, and its requests are the decoded beacon inputs
(`beaconRequests`).

* **Exact occurrences.** Before deduplication, a read is, block by block in chain order, each
  non-genesis block's beacon input followed, only for a FULL block, by its payload
  (`out_eq_beaconEntries`, `read_eq_beaconRequestSource`). So the source's requests are exactly the
  beacon part of the read, with every occurrence kept (`beaconRequests_beaconHeaders`,
  `count_beaconHeaders`), and the finalized source only grows along a node's cuts
  (`beaconRequestSource_prefix`).
* **Withheld payloads.** The source ignores payload statuses (`beaconHeaders_relabel`), and the
  finalized source depends only on the retained beacons and the finalized root, so receiving or
  withholding envelopes leaves it unchanged (`finalized_beaconHeaders_envelopes`). A transaction
  carried only in a builder payload is in the read but not in the source
  (`payload_only_not_requested`): the beacon input is the proposer's own input, a builder's data
  rides only in its envelope (`Spec/AC.lean`, `AC.proposal`), and one withholding builder can
  starve it, so it must not change the validator set.
* **Non-droppability.** An adapter reading inputs by root must return the source's inputs at every
  occurrence (`ReadsSource`). The empty adapter fails this at every read holding a real beacon
  request, although that request is in the read, and pinning two adapter-chosen lists to each
  other does not detect it (`emptyAdapter_drops`, `pins_do_not_bind`).

The Goldilocks dynasty instance reads requests from its FG store chain through a root lookup, and
its read is the deduplicated block inputs of that chain, so a read equals the decoded inputs of
its read chain (`Valset.ReadBinding`). An ePBS read also holds FULL payloads, and its chain is
rebuilt from retained beacons with statuses carried by child headers, so requests must come from
this source, not from the read. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {p : Model.Public} {n : Nat}

namespace Family

/-- The non-genesis entries of the `o` read chain of node state `L`, oldest first, each with its
payload status. Genesis is the slot-0 block, which `out` skips. -/
noncomputable def beaconEntries (L : Local ep p) (o : Output) : List (Beacon p.n × Status) :=
  (chain L o).filter fun x => x.1.slot ≠ 0

/-- The beacon headers of the `o` read chain of `L`: its non-genesis blocks, oldest first. -/
noncomputable def beaconHeaders (L : Local ep p) (o : Output) : List (Beacon p.n) :=
  (beaconEntries L o).map Prod.fst

open Classical in
/-- The payload transactions that `out` reads for an entry: those of the held envelope binding
its beacon, for a FULL entry only. -/
noncomputable def payloadTxs (L : Local ep p) (x : Beacon p.n × Status) : List Tx :=
  if x.2 = .full then
    (L.node.ac.envelopes.find? (fun e => decide (e.1.Binds x.1 id))).toList.flatMap
      (fun e => Blocks.decodeTxs e.1.payload)
  else []

open Classical in
theorem payloadTxs_eq (L : Local ep p) (x : Beacon p.n × Status) :
    payloadTxs L x = if x.2 = .full then
      (L.node.ac.envelopes.find? (fun e => decide (e.1.Binds x.1 id))).toList.flatMap
        (fun e => Blocks.decodeTxs e.1.payload)
    else [] := by rfl

theorem beaconEntries_eq (L : Local ep p) (o : Output) :
    beaconEntries L o = (chain L o).filter fun x => x.1.slot ≠ 0 := by rfl

theorem beaconHeaders_eq (L : Local ep p) (o : Output) :
    beaconHeaders L o = ((chain L o).map Prod.fst).filter fun B => B.slot ≠ 0 := by
  rw [beaconHeaders, beaconEntries, List.filter_map]
  rfl

end Family

/-- The requests a list of beacon headers carries: their decoded inputs, in order, every
occurrence kept. -/
def beaconRequests (hs : List (Beacon n)) : List Tx :=
  hs.flatMap fun B => Blocks.decodeTxs B.input

theorem beaconRequests_eq (hs : List (Beacon n)) :
    beaconRequests hs = hs.flatMap fun B => Blocks.decodeTxs B.input := by rfl

theorem mem_beaconRequests {hs : List (Beacon n)} {x : Tx} :
    x ∈ beaconRequests hs ↔ ∃ B ∈ hs, x ∈ Blocks.decodeTxs B.input := by
  rw [beaconRequests, List.mem_flatMap]

theorem beaconRequests_prefix {hs hs' : List (Beacon n)} (h : hs <+: hs') :
    beaconRequests hs <+: beaconRequests hs' := by
  obtain ⟨t, rfl⟩ := h
  rw [beaconRequests, beaconRequests, List.flatMap_append]
  exact List.prefix_append _ _

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The request source.** At run `r`, output `g`, reader `v` and cut `i`: the non-genesis beacon
headers on `v`'s `g` read chain at cut `i`, oldest first, from the state that produces the read. -/
noncomputable def beaconRequestSource (r : (epbsSystem ep V).Run)
    (g : (epbsSystem ep V).schema.Id) (v : V) (i : Nat) : List (Beacon (Fintype.card V)) :=
  Family.beaconHeaders (Reads.atCut r v i) g

theorem beaconRequestSource_eq (r : (epbsSystem ep V).Run) (g : (epbsSystem ep V).schema.Id)
    (v : V) (i : Nat) :
    beaconRequestSource r g v i = Family.beaconHeaders (Reads.atCut r v i) g := by rfl

section Occurrences

private theorem flatMap_ite_nil {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → List β) :
    l.flatMap (fun x => if P x then [] else f x) = (l.filter fun x => ¬ P x).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

/-- **A read, occurrence by occurrence.** Before deduplication, the read of `L` is, for each
non-genesis block of its read chain in order, the block's beacon input, then its payload if FULL. -/
theorem out_eq_beaconEntries (L : Family.Local ep p) (o : Output) :
    Family.out L o = ((Family.beaconEntries L o).flatMap fun x =>
      Blocks.decodeTxs x.1.input ++ Family.payloadTxs L x).eraseDups := by
  rw [Family.out, Family.beaconEntries,
    ← flatMap_ite_nil _ (fun x : Beacon p.n × Status => x.1.slot = 0)]
  rfl

/-- `out_eq_beaconEntries` at every run, output, reader and cut: the L0 read is the source's
entries' beacon inputs, each followed by its FULL payload, deduplicated. -/
theorem read_eq_beaconRequestSource (r : (epbsSystem ep V).Run)
    (g : (epbsSystem ep V).schema.Id) (v : V) (i : Nat) :
    ((epbsSystem ep V).trace r).read g v i =
      ((Family.beaconEntries (Reads.atCut r v i) g).flatMap fun x =>
        Blocks.decodeTxs x.1.input ++ Family.payloadTxs (Reads.atCut r v i) x).eraseDups ∧
      (Family.beaconEntries (Reads.atCut r v i) g).map Prod.fst = beaconRequestSource r g v i :=
  ⟨out_eq_beaconEntries (Reads.atCut r v i) g, rfl⟩

/-- The source's requests are exactly the beacon part of the read before deduplication: the
beacon input of each non-genesis read block, in order, with nothing dropped, duplicated or added. -/
theorem beaconRequests_beaconHeaders (L : Family.Local ep p) (o : Output) :
    beaconRequests (Family.beaconHeaders L o) =
      (Family.chain L o).flatMap fun x =>
        if x.1.slot = 0 then [] else Blocks.decodeTxs x.1.input := by
  rw [flatMap_ite_nil _ (fun x : Beacon p.n × Status => x.1.slot = 0), beaconRequests,
    Family.beaconHeaders, Family.beaconEntries, List.flatMap_map]

open Classical in
/-- Every non-genesis block occurs in the source exactly as often as on the read chain;
genesis never occurs. -/
theorem count_beaconHeaders (L : Family.Local ep p) (o : Output) (B : Beacon p.n) :
    (Family.beaconHeaders L o).count B =
      if B.slot = 0 then 0 else ((Family.chain L o).map Prod.fst).count B := by
  rw [Family.beaconHeaders_eq]
  split
  · rename_i h
    exact List.count_eq_zero.mpr fun hm => by simpa [h] using (List.mem_filter.mp hm).2
  · rename_i h
    exact List.count_filter (p := fun B : Beacon p.n => decide (B.slot ≠ 0)) (by simpa using h)

end Occurrences

section Monotone

/-- The entry list whose concatenation is the source: a non-genesis beacon, whatever its status. -/
private def headerOf (x : Beacon n × Status) : List (Beacon n) :=
  if x.1.slot = 0 then [] else [x.1]

private theorem flatMap_headerOf (L : Family.Local ep p) (o : Output) :
    (Family.chain L o).flatMap headerOf = Family.beaconHeaders L o := by
  rw [Family.beaconHeaders, Family.beaconEntries]
  induction Family.chain L o with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_cons, ih]
    by_cases h : a.1.slot = 0 <;> simp [headerOf, h]

/-- Finalized sources of two readers compare as prefixes under the hypotheses of
`LedgerPrefix.finalized_ledger_prefix`: a coherent super-tree and ancestry of the finalized tips. -/
theorem finalized_beaconHeaders_prefix (r : (epbsSystem ep V).Run) (v w : V) (i j : Nat)
    {T : Set (Beacon (Fintype.card V))} (coherent : Goldilocks.Coherent T)
    (left : (Reads.atCut r v i).node.fg.tree ⊆ T)
    (right : (Reads.atCut r w j).node.fg.tree ⊆ T)
    (held : (Reads.atCut r v i).node.fg.F ∈ (Reads.atCut r w j).node.fg.tree)
    (anc : Goldilocks.Anc (Reads.atCut r w j).node.fg.tree (Reads.atCut r v i).node.fg.F
      (Reads.atCut r w j).node.fg.F) :
    beaconRequestSource r .finalized v i <+: beaconRequestSource r .finalized w j := by
  change Family.beaconHeaders (Reads.atCut r v i) .finalized <+:
    Family.beaconHeaders (Reads.atCut r w j) .finalized
  rw [← flatMap_headerOf, ← flatMap_headerOf]
  exact finalized_path_prefix r v w i j coherent left right held anc headerOf
    fun _ _ => by simp only [headerOf]; exact List.prefix_rfl

open Goldilocks Model FGProjection.RunCuts in
/-- **Prefix-monotone along cuts.** On every run, a reader's finalized source at a cut is a prefix
of its finalized source at every later cut, restarts included. -/
theorem beaconRequestSource_prefix (r : (epbsSystem ep V).Run) (v : V) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ ((epbsSystem ep V).trace r).cuts) :
    beaconRequestSource r .finalized v i <+: beaconRequestSource r .finalized v j := by
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hj' : j ≤ r.2.events.length := hj
  have hr := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn j)
  rw [store_offs r.2 hn v hj'] at hr
  have hco := (Store.accepted_tree _ _ _ _ hr).2.1
  have sub := fg_tree_mono r.2 hn (r.2.ownKey v) (offs_mono r.2 hn hij)
  rw [store_offs r.2 hn v (hij.trans hj'), store_offs r.2 hn v hj'] at sub
  exact finalized_beaconHeaders_prefix r v v i j hco sub (fun _ h => h)
    (sub (F_mem_stateBefore r.2 hn (hij.trans hj') v)) (final_anc r.2 hn v hij hj')

end Monotone

section Withheld

/-- **Status-blind.** Relabelling payload statuses (FULL, EMPTY or PENDING) leaves the headers of
a path unchanged. -/
theorem beaconHeaders_relabel (path : List (Beacon n × Status)) (f : Beacon n × Status → Status) :
    ((path.map fun x => (x.1, f x)).filter fun x => x.1.slot ≠ 0).map Prod.fst =
      (path.filter fun x => x.1.slot ≠ 0).map Prod.fst := by
  rw [List.filter_map, List.map_map]
  rfl

/-- The finalized source of a node state depends only on its retained beacons and finalized root. -/
theorem finalized_beaconHeaders_eq {L L' : Family.Local ep p}
    (blocks : L.node.ac.blocks.map Prod.fst = L'.node.ac.blocks.map Prod.fst)
    (root : L.node.fg.F.root = L'.node.fg.F.root) :
    Family.beaconHeaders L .finalized = Family.beaconHeaders L' .finalized := by
  have h (M : Family.Local ep p) : Family.chain M .finalized =
      refinedPath (M.node.ac.blocks.map Prod.fst) ⟨M.node.fg.F.root, .pending⟩ := rfl
  rw [Family.beaconHeaders_eq, Family.beaconHeaders_eq, h, h, blocks, root]

/-- **Withheld payloads.** Receiving or withholding payload envelopes, and their receipt stamps,
leaves the finalized source unchanged. -/
theorem finalized_beaconHeaders_envelopes (L : Family.Local ep p)
    (envelopes : List (Envelope p.n × Time)) (observations : List (SampleObs × Time)) :
    Family.beaconHeaders {L with node := {L.node with ac :=
      {L.node.ac with envelopes, observations}}} .finalized =
      Family.beaconHeaders L .finalized :=
  finalized_beaconHeaders_eq rfl rfl

/-- **Payload-only requests are not requests.** A transaction of a read block's FULL payload is
in the read, but if no beacon input of the source carries it, it is not among the source's
requests. -/
theorem payload_only_not_requested (L : Family.Local ep p) (o : Output)
    {x : Beacon p.n × Status} (hx : x ∈ Family.beaconEntries L o) {t : Tx}
    (ht : t ∈ Family.payloadTxs L x)
    (only : ∀ B ∈ Family.beaconHeaders L o, t ∉ Blocks.decodeTxs B.input) :
    t ∈ Family.out L o ∧ t ∉ beaconRequests (Family.beaconHeaders L o) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [out_eq_beaconEntries, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨x, hx, List.mem_append_right _ ht⟩
  · obtain ⟨B, hB, hB'⟩ := mem_beaconRequests.mp h
    exact only B hB hB'

end Withheld

section Adapters

/-- **Non-droppability.** A root-keyed adapter input map (the shape of a decoder's block input)
reads the source exactly: at every occurrence, the input it returns for the header's root is the
header's own beacon input. A binding must require this at every read and cut. -/
def ReadsSource (input : Nat → Nat) (hs : List (Beacon n)) : Prop :=
  hs.map (fun B => input B.root) = hs.map (·.input)

theorem readsSource_iff {input : Nat → Nat} {hs : List (Beacon n)} :
    ReadsSource input hs ↔ ∀ B ∈ hs, input B.root = B.input := by
  rw [ReadsSource, List.map_inj_left]

/-- The requests an adapter decodes along the source's headers. -/
def adapterRequests (input : Nat → Nat) (hs : List (Beacon n)) : List Tx :=
  hs.flatMap fun B => Blocks.decodeTxs (input B.root)

theorem adapterRequests_eq (input : Nat → Nat) (hs : List (Beacon n)) :
    adapterRequests input hs = hs.flatMap fun B => Blocks.decodeTxs (input B.root) := by rfl

/-- An adapter that reads the source decodes exactly the source's requests. -/
theorem ReadsSource.requests {input : Nat → Nat} {hs : List (Beacon n)}
    (h : ReadsSource input hs) : adapterRequests input hs = beaconRequests hs := by
  induction hs with
  | nil => rfl
  | cons B hs ih =>
    simp only [ReadsSource, List.map_cons, List.cons.injEq] at h
    simp only [adapterRequests, beaconRequests, List.flatMap_cons] at ih ⊢
    rw [h.1, ih h.2]

/-- Input pinning between two adapter-chosen maps: both decode the same requests along the source.
It compares the adapter with itself, not with the model. -/
def Pins (a b : Nat → Nat) (hs : List (Beacon n)) : Prop :=
  adapterRequests a hs = adapterRequests b hs

theorem pins_iff {a b : Nat → Nat} {hs : List (Beacon n)} :
    Pins a b hs ↔ adapterRequests a hs = adapterRequests b hs := Iff.rfl

/-- The adapter that hides every request behind an empty block input. -/
def emptyAdapter : Nat → Nat := fun _ => Blocks.encodeTxs []

theorem emptyAdapter_eq (root : Nat) : emptyAdapter root = Blocks.encodeTxs [] := by rfl

private theorem adapterRequests_empty (hs : List (Beacon n)) :
    adapterRequests emptyAdapter hs = [] := by
  have h : Blocks.decodeTxs (Blocks.encodeTxs []) = [] := by
    simp only [Blocks.decodeTxs, Blocks.encodeTxs, Encodable.encodek, Option.getD_some]
  simp [adapterRequests, emptyAdapter, h]

/-- **Regression: the empty adapter drops real requests.** At any run, output, reader and cut
whose source holds a beacon request `t`, the request is in the L0 read, the empty adapter decodes
no request at all, and so it does not read the source. -/
theorem emptyAdapter_drops (r : (epbsSystem ep V).Run) (g : (epbsSystem ep V).schema.Id)
    (v : V) (i : Nat) {B : Beacon (Fintype.card V)} (hB : B ∈ beaconRequestSource r g v i)
    {t : Tx} (ht : t ∈ Blocks.decodeTxs B.input) :
    t ∈ ((epbsSystem ep V).trace r).read g v i ∧
      t ∉ adapterRequests emptyAdapter (beaconRequestSource r g v i) ∧
      ¬ ReadsSource emptyAdapter (beaconRequestSource r g v i) := by
  refine ⟨?_, by simp [adapterRequests_empty], fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    rw [(read_eq_beaconRequestSource r g v i).1, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨x, hx, List.mem_append_left _ ht⟩
  · have hreq := h.requests
    rw [adapterRequests_empty] at hreq
    have : t ∈ beaconRequests (beaconRequestSource r g v i) := mem_beaconRequests.mpr ⟨B, hB, ht⟩
    rw [← hreq] at this
    exact List.not_mem_nil this

/-- **Regression: pinning two adapter lists does not bind them to the model.** At the same reads,
the empty adapter pins to itself while failing `ReadsSource`. -/
theorem pins_do_not_bind (r : (epbsSystem ep V).Run) (g : (epbsSystem ep V).schema.Id)
    (v : V) (i : Nat) {B : Beacon (Fintype.card V)} (hB : B ∈ beaconRequestSource r g v i)
    {t : Tx} (ht : t ∈ Blocks.decodeTxs B.input) :
    Pins emptyAdapter emptyAdapter (beaconRequestSource r g v i) ∧
      ¬ ReadsSource emptyAdapter (beaconRequestSource r g v i) :=
  ⟨rfl, (emptyAdapter_drops r g v i hB ht).2.2⟩

end Adapters

end Consensus.EpbsGoldilocks

end
