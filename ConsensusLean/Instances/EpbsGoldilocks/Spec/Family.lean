module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Spec.Model.System
public import ConsensusLean.ProtocolBlocks.Spec.Blocks
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Consensus.EpbsGoldilocks

inductive Role where
  | c1 (s : Nat) | ptc (s : Nat) | proposer (s : Nat)
  | builder | fg | localDuty
  deriving DecidableEq

inductive Duty where
  | tick (t : Time) | receive (t : Time) | propose (s : Nat) | offer (s : Nat) | release | attest
  | retry

inductive Output where
  | confirmed | finalized

def epbsSchema : OutputSchema :=
  ⟨Output, fun c => some (if c = .final then .finalized else .confirmed)⟩

def selection (ep : EpbsParams) (n : Nat) : Role → Model.SelSpec n
  | .c1 _ => .sized ep.headSeats
  | .ptc _ => .sized ep.ptcSeats
  | .proposer _ => .sized 1
  | _ => .fixed Finset.univ

def clock (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) : Goldilocks.AC.ACParams where
  toParams := {
    n := p.n, hn := hn, Δ := p.ΔAC, hΔ := p.ΔAC_pos, δt := ep.timeout, genesisRoot := ep.genesisRoot
    quorum := ep.quorum { n := p.n, hn := hn, δt := ep.timeout, genesis := ep.genesisRoot }
    slotTime := fun s => 4 * p.ΔAC * s
    slotTime_zero := by simp
    slotTime_strictMono := fun _ _ h => Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h)
      (Int.mul_pos (by decide) p.ΔAC_pos)
    slotTime_public := fun s => ⟨4*s, by simp only [← mul_assoc, mul_comm p.ΔAC 4]⟩ }
  slotTime_eq := fun _ => rfl
  k := ep.k
  two_le_k := ep.two_le_k
  c := ep.c
  two_le_c := ep.two_le_c
  committeeSize := min p.n ep.headSeats

namespace Wire

deriving instance Countable for Status, Node, Sample, Ballot, Declaration, Bid
deriving instance Countable for PaymentEvidence, Header
deriving instance Countable for Goldilocks.FG.Att

/-- Reserve the genesis root; all other roots injectively encode raw engine digests. -/
def taggedRoot (g h : Nat) := if h < g then h else h + 1

def rawRoot (g r : Nat) := if r < g then r else r - 1

def parentRef (g r : Nat) : Option Nat := if r = g then none else some (rawRoot g r)

def parentRoot (g : Nat) (ref : Option Nat) := ref.elim g (taggedRoot g)

/-- Rootless signed content. The engine supplies the digest; a sender cannot assert a root. -/
structure Item (n : Nat) where
  parent : Option Nat
  slot : Nat
  input : Nat
  atts : List (Goldilocks.FG.Att n)
  header : Header n
  deriving Countable

inductive Body (n : Nat) where
  | ac (m : Message n) | fg (a : Goldilocks.FG.Att n)
  /-- The unsigned compatibility relay wrapper; nothing is certified from it. -/
  | forwarded
  /-- A block acceptance at `acceptedAt`, signed by the accepting node. It carries the node's own
  wrapper of the parent (none for a genesis parent), then the block object. -/
  | forward (acceptedAt : Time)
  /-- A fresh AC pool admission of `m` at `admittedAt`, signed by the admitting node. It carries
  the exact signed object of `m`. -/
  | messageForward (admittedAt : Time) (m : Message n)

abbrev Object (n : Nat) := Model.Obj n Role (Item n) (Body n)

/-- A signed forwarding wrapper. Processing visits its carried objects; the wrapper itself is not
marked seen, so it is never carried as evidence. -/
def Forwarding {n : Nat} (o : Object n) : Prop :=
  ∃ t, o.msg = .data (.forward t) ∨ ∃ m, o.msg = .data (.messageForward t m)

def msgRole {n : Nat} : Message n → Role
  | .head v => .c1 v.slot
  | .ptc v => .ptc v.slot
  | .bid _ | .envelope _ => .builder
  | .observation _ => .localDuty

/-- A message to sign, with the role it is signed in: its own, whatever duty sends it. -/
def withRole {n : Nat} : Model.Msg (Item n) (Body n) × List (Object n) →
    Role × Model.Msg (Item n) (Body n) × List (Object n)
  | (m, cs) => (match m with
      | .item i => .proposer i.slot | .data (.ac m) => msgRole m
      | .data (.fg _) => .fg | _ => .localDuty, m, cs)

def authentic {n : Nat} (o : Object n) (msg : Message n) : Prop := match msg with
  | .head v => o.auth = .signed v.signer (.c1 v.slot)
  | .ptc v => o.auth = .signed v.signer (.ptc v.slot)
  | .bid b => o.auth = .signed b.builder .builder
  | .envelope p => o.auth = .signed p.signer .builder
  | .observation _ => False

def backed {n : Nat} (objects : List (Object n)) (v : Message n) : Prop :=
  ∃ o ∈ objects, o.msg = .data (.ac v) ∧ authentic o v

/-- The canonical object of an AC message: signed by `k` in the message's role, carrying nothing.
Honest nodes send AC messages only in this form, and only this form gets an AC call. -/
def acObj {n : Nat} (k : Fin n) (m : Message n) : Object n :=
  .mk (.signed k (msgRole m)) (.data (.ac m)) []

/-- The canonical object of an FG attestation: signed by its validator in the `.fg` role,
carrying nothing. Only this form gets an FG call. -/
def attObj {n : Nat} (a : Goldilocks.FG.Att n) : Object n :=
  .mk (.signed a.val .fg) (.data (.fg a)) []

/-- The wire order of HEAD votes: signer, then slot, then target root, then target status,
lexicographic at every level. -/
def ballotKey {n : Nat} (v : HeadVote n) : Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) :=
  toLex (v.signer.val, toLex (v.slot, toLex (v.target.root, match v.target.status with
    | .pending => 0 | .full => 1 | .empty => 2)))

theorem ballotKey_injective {n : Nat} : Function.Injective (ballotKey (n := n)) := by
  rintro ⟨a, s, r, x⟩ ⟨b, s', r', x'⟩ h
  simp only [ballotKey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases x <;> cases x' <;> simp_all [Fin.ext_iff]

/-- The linear order of HEAD votes by `ballotKey`, used only to put a payment certificate's votes
in a fixed wire order. -/
abbrev ballotOrder (n : Nat) : LinearOrder (HeadVote n) :=
  LinearOrder.lift' ballotKey ballotKey_injective

/-- A payment certificate's votes in their wire order (`ballotKey`). -/
def evidenceVotes {n : Nat} (e : PaymentEvidence n) : List (HeadVote n) :=
  letI := ballotOrder n
  e.votes.sort (· ≤ ·)

/-- The shape of the parent envelope an item carries: none for an EMPTY binding; for a FULL
binding of a non-genesis parent, an envelope for the parent root whose payload is the committed
digest. A FULL binding of genesis has no valid shape, since genesis has no payload. That the
envelope binds the parent block itself (its builder and slot) is checked once the parent is held. -/
def EnvelopeFor {n : Nat} (g : Nat) (i : Item n) : Option (Envelope n) → Prop
  | none => i.header.parentPayload = none
  | some e => i.parent.isSome ∧ i.header.parentPayload = some e.payload ∧
      e.root = parentRoot g i.parent

/-- What a block signed by `k` carries, in order: the parent's binding envelope (for a FULL
binding), the canonical objects of its attestations, the external bid (none for a self-build), and
the HEAD votes its payment evidence names. Nothing else. -/
def carried {n : Nat} (k : Fin n) (i : Item n) (env : Option (Envelope n)) : List (Object n) :=
  env.toList.map (fun e => acObj e.signer (.envelope e)) ++ i.atts.map attObj ++
  (if i.header.bid.builder = k then [] else [acObj i.header.bid.builder (.bid i.header.bid)]) ++
  i.header.paymentEvidence.flatMap fun e => (evidenceVotes e).map fun w => acObj w.signer (.head w)

/-- A signed FG attestation object: an FG attestation body signed by its validator in the `.fg`
role (whatever it carries). -/
def IsFGAttObj {n : Nat} (o : Object n) : Prop :=
  ∃ a, o.msg = .data (.fg a) ∧ o.auth = .signed a.val .fg

/-- **The FG attestation objects**, the slow messages of ePBS (`Model.Protocol.slow`): a signed
FG attestation object (`IsFGAttObj`), and an unsigned relay wrapper whose
carried list is nonempty and consists of signed FG attestation objects only. Every other object is
delivered strictly before `ΔAC`, including the empty relay wrapper and a relay wrapper that also
carries AC objects. As in stock Goldilocks, attestations relayed together with an AC object get
the bound of the bundle. Unlike stock, the class also covers attestation objects that carry
something, which `ingest` does not handle. -/
def isFGAtt {n : Nat} : Object n → Prop
  | .mk .none (.data .forwarded) cs => cs ≠ [] ∧ ∀ c ∈ cs, IsFGAttObj c
  | o => IsFGAttObj o

/-- ROOT identity depends only on signed item content, not the carrier's proof bundle. -/
def Item.beacon {n : Nat} (i : Item n) (g digest : Nat) (signer : Fin n) : Beacon n :=
  ⟨taggedRoot g digest,some (parentRoot g i.parent),i.slot,signer,i.input,i.atts,
    {i.header with paymentEvidence := []}⟩

end Wire

namespace Family

open Wire

abbrev Candidate (n : Nat) := Model.Msg (Item n) (Body n) × List (Object n)

/-- A queued signed forwarding wrapper: its time, the forwarded message (`none` for a block
acceptance) and its carried objects. -/
abbrev Forward (n : Nat) := Time × Option (Message n) × List (Object n)

/-- The candidate of a queued wrapper: a `forward` body for a block, else a `messageForward`. -/
def forwardCandidate {n : Nat} : Forward n → Candidate n
  | (t, none, cs) => (.data (.forward t), cs)
  | (t, some m, cs) => (.data (.messageForward t m), cs)

/-- Durable release observation. The exact count is `signers.card`. -/
structure ReleaseCheck (n : Nat) where
  root : Nat
  slot : Nat
  time : Time
  signers : Finset (Fin n)
  fired : Bool

/-- Empty rosters have no key and no initial node. The same role and wire types are
used even then. A key, when present, witnesses the positive size the FG node needs. -/
structure Local (ep : EpbsParams) (p : Model.Public) where
  key : Fin p.n
  node : Goldilocks.NodeState (epbsAC (clock ep p (Nat.zero_lt_of_lt key.isLt)))
  time : Time := 0
  /-- Items deferred for a missing dependency, with the digests of their delivery. Only `retry`
  takes them, alone: their carried objects were processed once, on delivery. -/
  pending : List (Object p.n × List (Item p.n × Nat)) := []
  /-- Delivered objects not yet processed; the next `.receive` processes each once, with its
  carried parts. -/
  inbox : List (Object p.n × List (Item p.n × Nat)) := []
  seen : List (Object p.n) := []
  outbox : List (Candidate p.n) := []
  reservations : List (Bid p.n × Nat) := []
  releaseChecks : List (ReleaseCheck p.n) := []
  released : List (Bid p.n) := []
  offered : List (Bid p.n × Nat) := []
  relay : List (Object p.n) := []
  certificates : List (Nat × PaymentEvidence p.n) := []
  /-- Tick releases defer orphan processing until the duty after attestation. Delivery
  releases have no such duty and retry immediately. -/
  atTick : Bool := false
  /-- Own signed block wrappers by node root, newest first, retained across restarts. -/
  wrappers : List (Nat × Object p.n) := []
  /-- Signed forwarding candidates awaiting the next draining duty, in queue order, retained
  across restarts. -/
  forwards : List (Forward p.n) := []
  /-- When the node first held each transaction, retained across restarts. -/
  arrivals : List (Tx × Time) := []

variable {ep : EpbsParams} {p : Model.Public}

abbrev params (L : Local ep p) := clock ep p (Nat.zero_lt_of_lt L.key.isLt)

/-- Note the time `t` for each transaction of the mempool `tx` that the node has not held before. -/
def noteArrivals (A : List (Tx × Time)) (t : Time) (tx : List Tx) : List (Tx × Time) :=
  tx.foldl (fun A x => if ∃ e ∈ A, e.1 = x then A else (x, t) :: A) A

/-- Some transaction that the node has held for three slots is not on the chain through `tip`, by
beacon input or by payload. The node's own payload would list it: that payload is its whole
mempool. -/
def Overdue (L : Local ep p) (tip : Node) : Prop :=
  ∃ e ∈ L.arrivals, e.2 + 12 * p.ΔAC ≤ L.time ∧
    ∀ q ∈ refinedPath (L.node.ac.blocks.map Prod.fst) tip, q.1.slot ≠ 0 →
      e.1 ∉ Blocks.decodeTxs q.1.input ∧
        (q.2 = .full → e.1 ∉ Blocks.decodeTxs q.1.acPayload.bid.digest)

open Classical in
/-- The bid of the proposal at slot `s` on the block `root`, for the header `h` of the available
chain: an overdue transaction makes the proposer build the payload itself. -/
noncomputable def chosenBid (L : Local ep p) (s root : Nat) (h : Header p.n) : Bid p.n :=
  if Overdue L ⟨root, if h.parentPayload.isSome then .full else .empty⟩ then
    ⟨s, L.key, L.node.ac.input, 0⟩ else h.bid

noncomputable def init (ep : EpbsParams) (p : Model.Public) (key : Fin p.n)
    (own : Role → Bool) : Local ep p :=
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt key.isLt))
  { key, node := Goldilocks.Node.initWith a {a.initial with
      proposerKey := key, mayHead := fun s => own (.c1 s), mayPtc := fun s => own (.ptc s)} }

open Classical in
/-- Queue a signed `forward` wrapper of node `L` for the accepted block `B` of the processed object
`o` into the wrapper map and forwarding queue `W`: the node's own wrapper of the parent (none for a
genesis parent), then `o`. A missing non-genesis parent wrapper queues nothing. -/
noncomputable def queueAccepted (L : Local ep p) (o : Object p.n)
    (W : List (Nat × Object p.n) × List (Forward p.n)) (B : Beacon p.n) :
    List (Nat × Object p.n) × List (Forward p.n) :=
  let parent : Option (Option (Object p.n)) := match B.parent with
    | none => none
    | some root => if root = ep.genesisRoot then some none else (W.1.lookup root).map some
  match parent with
  | none => W
  | some q =>
    let parts := q.toList ++ [o]
    ((B.root, .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts) :: W.1,
      W.2 ++ [(L.time, none, parts)])

open Classical in
noncomputable def transition (L : Local ep p) (r : Goldilocks.NodeState (epbsAC (params L)) ×
    List (Goldilocks.Cut (epbsAC (params L)))) : Local ep p :=
  { L with node := r.1, outbox := L.outbox ++ r.2.flatMap fun c => match c with
      | .fg _ => []
      | .ac l => l.emits.map fun e => (.data (.ac e.msg),[]) }

open Classical in
/-- `transition`, then queue signed wrappers for successful block acceptances of `origin` and for
fresh networked pool insertions. Candidate messages are the message call and the own emissions.
A fresh received message is forwarded with the exact object it arrived in (`origin`), a fresh own
emission with its own signed object. Refused and duplicate calls queue nothing. -/
noncomputable def publish (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Local ep p :=
  let own := r.2.flatMap fun c => match c with
    | .fg _ => []
    | .ac l => l.emits.map (·.msg)
  let candidates := r.2.flatMap fun c => match c with
    | .fg _ => []
    | .ac l => (match l.call with
        | .message m => [m]
        | _ => []) ++ l.emits.map (·.msg)
  let admitted := candidates.dedup.filter fun m => (∀ x, m ≠ .observation x) ∧
    ¬ (epbsAC (params L)).holdsMsg L.node.ac m ∧ (epbsAC (params L)).holdsMsg r.1.ac m
  let objOf := fun (m : Message p.n) =>
    if m ∈ own then some (acObj L.key m) else origin
  let accepted : List (Beacon p.n) := r.2.filterMap fun c => match c with
    | .fg (.block B true) => some B
    | _ => none
  let queued := origin.elim (L.wrappers, L.forwards) fun o =>
    accepted.foldl (queueAccepted L o) (L.wrappers, L.forwards)
  let fwd := admitted.filterMap fun m =>
    (objOf m).map fun o => ((L.time, some m, [o]) : Forward p.n)
  { transition L r with wrappers := queued.1, forwards := queued.2 ++ fwd }

abbrev backed {n : Nat} := @Wire.backed n

/-- A block waits only for a missing parent, or for the payload of a parent it binds FULL. Only a
proposer-signed item that carries exactly its contents waits, and, once the parent is held, only if
its carried envelope binds that parent; anything else is invalid, not a dependency that later
delivery can satisfy. A mismatched digest is invalid too. -/
def missingDependency (L : Local ep p) (o : Object p.n) : Prop :=
  ∃ i k s env, o.msg = .item i ∧ o.auth = .signed k (.proposer s) ∧
    EnvelopeFor ep.genesisRoot i env ∧ o.carried = Wire.carried k i env ∧
    match L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
    | none => True
    | some P => (∀ e ∈ env, e.Binds P id) ∧
        i.header.parentPayload = some P.acPayload.bid.digest ∧
        ¬ ReadyPayload P L.node.ac.holds L.node.ac.sampled id

/-- An object of a slot after the node's current slot: a HEAD or PTC ballot, or a block item.
It is ignored on receipt, before it is marked seen, relayed or queued, so a later in-window copy
is processed normally. Lean clocks are exact, so the clock-disparity window is zero: no next-slot
ballot is admitted early. -/
def futureSlot (L : Local ep p) (o : Object p.n) : Prop :=
  (∃ v, o.msg = .data (.ac (.head v)) ∧ (params L).slot L.time < v.slot) ∨
  (∃ v, o.msg = .data (.ac (.ptc v)) ∧ (params L).slot L.time < v.slot) ∨
  (∃ i, o.msg = .item i ∧ (params L).slot L.time < i.slot)

open Classical in
noncomputable def ingest (L : Local ep p) (o : Object p.n)
    (digests : List (Item p.n × Nat)) : Local ep p :=
  if Forwarding o then L else
  if o ∈ L.seen then L else
  if futureSlot L o then L else
  if missingDependency L o then
    {L with pending := if (o,digests) ∈ L.pending then L.pending else L.pending ++ [(o,digests)]}
  else
  let L := {L with seen := o :: L.seen}
  match o.msg with
  | .data (.ac m) => if authentic o m ∧ o.carried = [] then
      let L := {L with relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay}
      publish L (some o) (Goldilocks.Node.onMessage L.key L.node L.time m) else L
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed ∧ o.carried = [] then
      transition {L with relay := o :: L.relay} (Goldilocks.Node.onAttestation L.node a) else L
  | .data _ => L
  | .item i => match o.auth, digests.lookup i with
    | .signed k (.proposer s), some digest =>
      let B := i.beacon ep.genesisRoot digest k
      let root := B.root
      if (L.node.fg.blocks root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
          (∃ P env, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
            (i.header.parentPayload = none ∨
              i.header.parentPayload = some P.acPayload.bid.digest) ∧
            EnvelopeFor ep.genesisRoot i env ∧ o.carried = Wire.carried k i env ∧
            ∀ e ∈ env, e.Binds P id) ∧
          (∀ a ∈ i.atts, a.WellFormed) then
        let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let decl : Declaration p.n Node := ⟨held,i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations root decl}
        let L := {L with node := {L.node with ac := A}}
        let U := publish L (some o) (Goldilocks.Node.onBlock L.key L.node L.time B)
        if U.node.fg.blocks root = some B then
          let certs := i.header.paymentEvidence.filterMap fun e => some (root,
            {e with votes := e.votes.filter fun w => backed o.parts (.head w)})
          {U with relay := o :: U.relay, certificates := certs ++ U.certificates, reservations :=
            if ep.eager L.key.val ∧ i.header.bid.builder = L.key ∧
                (U.reservations.lookup i.header.bid).isNone then
              U.reservations ++ [(i.header.bid,root)] else U.reservations}
        else U
      else L
    | _,_ => L

open Classical in
/-- Queue the first qualifying root immediately after each object; its envelope is signed
by the engine in the next emission duty. The slot guard survives subsequent objects. -/
noncomputable def release (L : Local ep p) : Local ep p :=
  let s := (params L).slot L.time
  let U := L.node.ac
  let Φ := Goldilocks.Node.frame L.node
  let V := U.headView Φ s ⊤
  let candidates := (U.blocks.map Prod.fst).filter fun B =>
    B.acPayload.bid.builder == L.key && B.slot == s && B.parent.isSome
  let keys := fun root => (V.support.filter (fun v => v.target.root = root)).image Ballot.signer
  -- The admitted block log is newest first. Its first own build for this slot reserves
  -- the signed root and the proposer's recorded input together, even across a restart.
  let own := candidates.reverse.find? fun B => B.proposer == L.key
  let eligible (B : Beacon p.n) := if B.proposer = L.key then own = some B else
      (L.offered.lookup B.acPayload.bid).isSome ∧
      (if ep.eager L.key.val then L.reservations.lookup B.acPayload.bid = some B.root else
        L.time ≤ (params L).ts s + p.ΔAC + min p.ΔAC (ep.builderDelay : Time) ∧
        releaseCount (params L).committeeSize ≤ (keys B.root).card)
  let chosen := if L.released.any (·.slot == s) then none else candidates.find? fun B =>
    decide (eligible B)
  let checks := candidates.map fun B => (⟨B.root,s,L.time,keys B.root,
    chosen.any (·.root == B.root)⟩ : ReleaseCheck p.n)
  let L := {L with releaseChecks := checks.reverse ++ L.releaseChecks}
  match chosen with
  | none => L
  | some B =>
    let b := B.acPayload.bid
    let data := if B.proposer = L.key then B.input else (L.offered.lookup b).getD B.input
    let m : Candidate p.n := (.data (.ac (.envelope ⟨L.key,s,B.root,data⟩)), [])
    {L with released := b :: L.released, outbox := L.outbox ++ [m]}

open Classical in
/-- Retry unblocked items in queue order. Each retry removes one deferred item;
its admission may in turn enable an earlier grandchild. Parts were already processed. -/
noncomputable def retry : Nat → Local ep p → Local ep p
  | 0, L => L
  | k+1, L => match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
    | none => L
    | some e => retry k (release (ingest {L with pending := L.pending.erase e} e.1 e.2))

open Classical in
/-- Note the authenticated item content before processing any part can trigger a vote.
The engine supplies the item's digest and checks eligibility for the signed role. -/
noncomputable def noteProposals (L : Local ep p) (objects : List (Object p.n))
    (ds : List (Item p.n × Nat)) : Local ep p :=
  let receipts := objects.foldl (fun acc o => match o.auth, o.msg with
    | .signed _ (.proposer s), .item i =>
      match ds.lookup i with
      | some d => if i.slot = s then acc.insert (s,taggedRoot ep.genesisRoot d) else acc
      | none => acc
    | _,_ => acc) L.node.ac.proposalReceipts
  {L with node := {L.node with ac := {L.node.ac with proposalReceipts := receipts}}}

noncomputable def process (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Local ep p :=
  o.parts.reverse.foldl (fun u x =>
    let v := release (ingest u x ds)
    retry v.pending.length v) (noteProposals L o.parts ds)

/-- The sender processes its own released object at actual authenticated release, so a released
envelope is received, and its payload stamped, by its own sender. Its carried parts authenticate
and back it, but are not processed again (incoming objects go through `process`). -/
noncomputable def recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :=
  let v := release (ingest (noteProposals L [o] ds) o ds)
  retry (if L.atTick then 0 else v.pending.length) v

open Classical in
noncomputable def act (L : Local ep p) (d : Duty) : Local ep p × List (Candidate p.n) :=
  match d with
  | .retry =>
    let U := retry L.pending.length L
    ({U with outbox := [], forwards := []},U.outbox ++ U.forwards.map forwardCandidate)
  | .receive t =>
    let U := L.inbox.foldl (fun u (o,ds) => process u o ds) {L with time := t, inbox := []}
    ({U with outbox := [], forwards := []},U.outbox ++ U.forwards.map forwardCandidate)
  | .tick t =>
    let r := Goldilocks.Node.acCall L.key L.node t .tick
    let U := publish L none (r.1,[r.2])
    ({U with outbox := [], forwards := []},U.outbox ++ U.forwards.map forwardCandidate)
  | .propose s =>
    let r := Goldilocks.Node.acProposal L.node L.time
    match r.2.2 with
    | none => ({L with node := r.1},[])
    | some (d,h) =>
      let evidence := AC.proposalEvidence (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time
      let i : Item p.n := ⟨parentRef ep.genesisRoot d.head.root,s,L.node.ac.input,
        L.node.fg.proposalAttestations d.head,{h with
          bid := (chosenBid L s d.head.root h), paymentEvidence := evidence}⟩
      -- A FULL binding carries the parent's held binding envelope.
      let env := if h.parentPayload.isSome then
        (L.node.ac.envelopes.find? fun e => decide (e.1.Binds d.head id)).map Prod.fst else none
      ({L with node := r.1},[(.item i,Wire.carried L.key i env)])
  | .offer s =>
    let b : Bid p.n := ⟨s,L.key,L.node.ac.input,ep.bidValue L.key.val⟩
    if b.value ≤ ep.collateral L.key.val then
      ({L with offered := (b,L.node.ac.input) :: L.offered},[(.data (.ac (.bid b)),[])])
    else (L,[])
  | .release =>
    let U := release L
    ({U with outbox := [], forwards := []},U.outbox ++ U.forwards.map forwardCandidate)
  | .attest =>
    -- The FG update of composition.tex: only at a public time with `sign(y, t)`, which for
    -- ePBS is the stock default calendar (every public time may sign); otherwise the whole
    -- update, including the AC source read, is skipped.
    if ¬ (params L).toParams.IsPublic L.time then (L,[]) else
    let r := Goldilocks.Node.acToFG L.node L.time
    match r.2.2 with
    | none => ({L with node := r.1},[])
    | some B => match r.1.fg.attest r.1.record L.key B with
      | none => ({L with node := r.1},[])
      | some (a,record) => ({L with node := {r.1 with record}},[(.data (.fg a),[])])

noncomputable def chain (L : Local ep p) : Output → List (Beacon p.n × Status)
  | o =>
    let tip := match o with
      | .confirmed => AC.refinedTip (params L) L.node.ac (Goldilocks.Node.frame L.node) L.time
      | .finalized => ⟨L.node.fg.F.root,.pending⟩
    refinedPath (L.node.ac.blocks.map Prod.fst) tip

open Classical in
noncomputable def out (L : Local ep p) (o : Output) : Consensus.Ledger :=
  ((chain L o).flatMap fun (B,s) => if B.slot = 0 then [] else Blocks.decodeTxs B.input ++
    (if s = .full then (L.node.ac.envelopes.find? (fun e => decide (e.1.Binds B id))).toList.flatMap
      (fun e => Blocks.decodeTxs e.1.payload) else [])).eraseDups

end Family

open Classical in
/-- Direct L1 family. A delivery is buffered only until its first, time-carrying delivery
duty, so signature validation and first receipt stamps use the arrival time. -/
noncomputable def epbsFamily (ep : EpbsParams) : Model.ProtocolFamily epbsSchema := fun p =>
  let slot := fun t : Time => (t / (4*p.ΔAC)).toNat
  { State := Family.Local ep p
    Role := Role, Duty := Duty, Item := Wire.Item p.n, Body := Wire.Body p.n
    decRole := inferInstance, decItem := Classical.decEq _, decBody := Classical.decEq _
    cntItem := inferInstance
    selSpec := selection ep p.n
    role := fun d => match d with
      | .propose s => .proposer s | .offer _ | .release => .builder
      | .attest => .fg | _ => .localDuty
    participationRole := fun t => some (.c1 (slot t))
    duties := fun t => [.tick t] ++
      (if t > 0 ∧ t % (4*p.ΔAC) = 0 then [.propose (slot t)] else []) ++
      (if t % (4*p.ΔAC) = 2*p.ΔAC then [.offer (slot t+1)] else []) ++
      [.receive t,.release,.attest,.retry]
    deliverDuties := fun t => [.receive t,.release]
    init := Family.init ep p
    clock := fun L t tx => {L with
      time := t, relay := [], atTick := true, arrivals := Family.noteArrivals L.arrivals t tx
      node := {L.node with ac := {L.node.ac with input := Blocks.encodeTxs tx}}}
    act := fun L d => let a := Family.act L d; (a.1, a.2.map Wire.withRole)
    process := fun L o ds => {L with atTick := false, relay := [], inbox := L.inbox ++ [(o,ds)]}
    recordOwn := Family.recordOwn
    gossip := fun L _ => if L.relay.isEmpty then [] else [(.data .forwarded,L.relay)]
    restart := fun k L t => {L with
      time := t, pending := [], inbox := [], outbox := [], atTick := false
      node := (Goldilocks.Node.restart k L.node t).1}
    out := fun o L => Family.out L o
    conflicts := fun o u => match o.msg,u.msg with
      | .data (.fg a),.data (.fg b) => decide (Goldilocks.FG.slashable a b)
      | _,_ => false
    slow := Wire.isFGAtt }

end Consensus.EpbsGoldilocks

end
