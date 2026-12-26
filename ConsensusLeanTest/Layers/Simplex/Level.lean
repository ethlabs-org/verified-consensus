module
public import ConsensusLeanTest.Layers.Generic.Correct
public import Mathlib.Data.Set.Card
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! # Simplex: a protocol with a final ledger only

One of the three protocols of the generic layer (`Layers/Members`). The protocol of Chan and Pass
runs in iterations 1, 2, …, each with a leader. There are no slots: a node starts the next iteration
as soon as it has seen the end of the last one. A quorum is at least two thirds of all validators.
In iteration `h` a node votes once for a block of height `h`. It votes to skip `h` if the iteration
has not ended 3 delays after the node started it, also if it voted for a block. And it votes to
finalize `h` when the iteration ends, if it did not vote to skip. The rules leave a node a few
choices that the paper does not, and the claim holds for each of them.

Nothing is said about repeated transactions. -/

namespace Consensus.Layers.Simplex

variable {V B Tx : Type} [PartialOrder B] [OrderBot B]

/-- What a validator signs. -/
inductive Vote (B : Type) where
  | block (b : B)
  | skip (h : Nat)
  | final (h : Nat)

/-- What is known of the blocks. `⊥` is genesis, of height 0, and `a ≤ b` says that `b` extends `a`.
A block's height is the iteration that it was proposed in. -/
structure Chain (B Tx : Type) where
  height : B → Nat
  /-- The transactions that a block adds. -/
  txs : B → Set Tx

/-- What happens. Time is counted from 0. -/
structure Run (V B Tx : Type) where
  chain : Chain B Tx
  /-- One message delay. -/
  delay : Nat
  faulty : Set V
  leader : Nat → V
  /-- The votes that a node has seen by a time, with their signers. -/
  votes : V → Nat → Set (V × Vote B)
  /-- The proposals that a node has seen by a time. -/
  blocks : V → Nat → Set B
  /-- An honest validator signs a vote at a time. -/
  signs : V → Vote B → Nat → Prop
  /-- An honest leader sends a proposal at a time. -/
  proposes : V → B → Nat → Prop
  /-- The transactions that users gave a node by a time. -/
  asked : V → Nat → Set Tx
  /-- The transactions that a node knows by a time, from users or from other nodes. -/
  known : V → Nat → Set Tx

/-- At least two thirds of all validators signed the vote. -/
def Quorum (S : Set (V × Vote B)) (x : Vote B) : Prop :=
  2 * Nat.card V ≤ 3 * {v | (v, x) ∈ S}.ncard

/-- **A notarized chain of height `h`.** Every height up to `h` has a block with a quorum, or was
skipped with a quorum, and `b` is the last block. The paper puts a dummy block at every height that
was skipped. -/
inductive Notarized (c : Chain B Tx) (S : Set (V × Vote B)) : B → Nat → Prop where
  | genesis : Notarized c S ⊥ 0
  | block {p b : B} {h : Nat} : Notarized c S p h → p ⋖ b → c.height b = h + 1 →
      Quorum S (.block b) → Notarized c S b (h + 1)
  | skip {b : B} {h : Nat} : Notarized c S b h → Quorum S (.skip (h + 1)) → Notarized c S b (h + 1)

/-- The block `b` stands on a notarized chain that reaches up to the height below. -/
def Stands (c : Chain B Tx) (S : Set (V × Vote B)) (b : B) : Prop :=
  ∃ p h, Notarized c S p h ∧ p ⋖ b ∧ c.height b = h + 1

/-- **Finalized**: genesis from the start, and a block that is the last one of a notarized chain,
with a quorum to finalize the height of this chain. As in the paper the chain may end with skipped
heights. -/
def Finalized (c : Chain B Tx) (S : Set (V × Vote B)) (b : B) : Prop :=
  b = ⊥ ∨ ∃ h, Notarized c S b h ∧ Quorum S (.final h)

namespace Run

variable (r : Run V B Tx)

/-- The node has seen a notarized chain that covers every iteration before `h`. -/
def Reached (v : V) (t h : Nat) : Prop := 1 ≤ h ∧ ∃ b, Notarized r.chain (r.votes v t) b (h - 1)

/-- The node starts iteration `h` at time `t`. -/
def Starts (v : V) (h t : Nat) : Prop := r.Reached v t h ∧ ∀ t' < t, ¬ r.Reached v t' h

/-- **The rules**, for honest validators. -/
structure Follows : Prop where
  tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a
  delay_pos : 0 < r.delay
  genesis : r.chain.height ⊥ = 0
  /-- Signatures are not forged, and nothing is forgotten. Votes take time: a vote is seen only
  after it was signed, also by the validator itself. Otherwise a run could finish every iteration at
  once. -/
  genuine : ∀ v t u x, u ∉ r.faulty → (u, x) ∈ r.votes v t → ∃ t' < t, r.signs u x t'
  keeps : ∀ v t t', t ≤ t' → r.votes v t ⊆ r.votes v t' ∧ r.blocks v t ⊆ r.blocks v t' ∧
    r.known v t ⊆ r.known v t'
  /-- An honest node knows what users gave it, and nothing that they gave to no honest node by then.
  A transaction that a faulty node made up counts as one that a user gave to the first honest node
  that hears of it. -/
  given : ∀ v ∉ r.faulty, ∀ t, r.asked v t ⊆ r.known v t ∧
    ∀ x ∈ r.known v t, ∃ t' ≤ t, ∃ u ∉ r.faulty, x ∈ r.asked u t'
  /-- **Proposing**: a leader proposes when it starts its iteration, and includes all it knows. -/
  propose : ∀ v ∉ r.faulty, ∀ h t, r.leader h = v → r.Starts v h t →
    ∃ b, r.proposes v b t ∧ r.chain.height b = h ∧ Stands r.chain (r.votes v t) b ∧
      ∀ x ∈ r.known v t, ∃ a ≤ b, x ∈ r.chain.txs a
  /-- An honest block adds only transactions that its leader knew. Genesis has none. -/
  noneInvented : r.chain.txs ⊥ = ∅ ∧ ∀ v ∉ r.faulty, ∀ b t, r.proposes v b t →
    r.chain.txs b ⊆ r.known v t
  /-- **Proposals are not forged either**: a block of an honest leader's height that somebody has
  seen was proposed by that leader before. -/
  authentic : ∀ v t b, r.leader (r.chain.height b) ∉ r.faulty → b ∈ r.blocks v t →
    ∃ t' < t, r.proposes (r.leader (r.chain.height b)) b t'
  /-- Honest validators propose only as leaders, when they start the iteration of the block. -/
  proposeOnTime : ∀ v ∉ r.faulty, ∀ b t, r.proposes v b t →
    r.leader (r.chain.height b) = v ∧ r.Starts v (r.chain.height b) t
  /-- An honest leader proposes one block for its iteration. -/
  proposeOnce : ∀ v ∉ r.faulty, ∀ a b t t', r.proposes v a t → r.proposes v b t' →
    r.chain.height a = r.chain.height b → a = b
  /-- **Voting for a block**: at most one at each height, and only one that stands. The paper also
  asks that the node is in the iteration of the block. -/
  voteOnce : ∀ v ∉ r.faulty, ∀ a b t t', r.signs v (.block a) t → r.signs v (.block b) t' →
    r.chain.height a = r.chain.height b → a = b
  voteStands : ∀ v ∉ r.faulty, ∀ b t, r.signs v (.block b) t →
    b ∈ r.blocks v t ∧ Stands r.chain (r.votes v t) b
  /-- A node that sees the block of an honest leader stand, and has not finished the iteration,
  votes for it, unless it voted to skip. In the paper it votes also then. There it looks only at the
  first proposal of a leader, valid or not. An honest leader sends just one, and it is valid. If the
  leader is faulty, a node here may vote for any block that stands, or for none. -/
  vote : ∀ v ∉ r.faulty, ∀ b t, r.leader (r.chain.height b) ∉ r.faulty → b ∈ r.blocks v t →
    Stands r.chain (r.votes v t) b → ¬ r.Reached v t (r.chain.height b + 1) →
      (∃ t' ≤ t, r.signs v (.skip (r.chain.height b)) t') ∨ ∃ t' ≤ t, r.signs v (.block b) t'
  /-- **Skipping**: 3 delays after the start, if the iteration has not ended by then. If it ends at
  this very moment, the node does not skip. -/
  skip : ∀ v ∉ r.faulty, ∀ h t, r.signs v (.skip h) t ↔
    ∃ t₀, r.Starts v h t₀ ∧ t = t₀ + 3 * r.delay ∧ ¬ r.Reached v t (h + 1)
  /-- **Finalizing**: when the iteration ends, and the node did not vote to skip it. As in the paper
  it does so also if others skipped the iteration. No node votes both to skip a height and to
  finalize it. -/
  final : ∀ v ∉ r.faulty, ∀ h t, r.signs v (.final h) t ↔
    1 ≤ h ∧ r.Starts v (h + 1) t ∧ ∀ t', ¬ r.signs v (.skip h) t'

/-- **From time `g` until time `e` the network delivers** within one delay the votes and
proposals of honest nodes, and the votes and transactions that they have. What they had before `g`
arrives by one delay after `g`. A proposal of a faulty leader need not be passed on.

In this variant a node passes on every vote that it has seen, also votes to finalize. In the paper
it passes on the notarized chain only. That `Lasts` holds after one delay rests on this: without it
a faulty validator could send its vote to finalize to one node only, and this node alone would see
the block as final. -/
structure Delivers (g e : Nat) : Prop where
  signed : ∀ u ∉ r.faulty, ∀ x t, r.signs u x t → max t g + r.delay ≤ e → ∀ v ∉ r.faulty,
    (u, x) ∈ r.votes v (max t g + r.delay)
  seen : ∀ u ∉ r.faulty, ∀ v ∉ r.faulty, ∀ t, max t g + r.delay ≤ e →
    r.votes u t ⊆ r.votes v (max t g + r.delay) ∧ r.known u t ⊆ r.known v (max t g + r.delay)
  proposed : ∀ u ∉ r.faulty, ∀ b t, r.proposes u b t → max t g + r.delay ≤ e →
    ∀ v ∉ r.faulty, b ∈ r.blocks v (max t g + r.delay)

end Run

/-! ## What users see, and the claim -/

/-- The offences: two blocks of one height, or finalizing a height and skipping it. -/
def Conflict (c : Chain B Tx) : Vote B → Vote B → Prop
  | .block a, .block b => a ≠ b ∧ c.height a = c.height b
  | .final h, .skip h' => h = h'
  | _, _ => False

/-- The validators that committed an offence, as what two readers have seen shows. -/
def Offenders (r : Run V B Tx) (u : V) (i : Nat) (v : V) (j : Nat) : Set V :=
  {x | ∃ a b, (x, a) ∈ r.votes u i ∪ r.votes v j ∧ (x, b) ∈ r.votes u i ∪ r.votes v j ∧
    Conflict r.chain a b}

/-- They are at least a third of all validators. -/
def Convict (r : Run V B Tx) (u : V) (i : Nat) (v : V) (j : Nat) : Prop :=
  Nat.card V ≤ 3 * (Offenders r u i v j).ncard

/-- **Simplex as a system.** A ledger is a set of blocks: every block up to any that the node sees
finalized. If a third is faulty it can have two blocks that conflict, and then it is not `proper`.

Iterations have no fixed times. So the schedule has come as far as the last iteration that an honest
node has started. -/
noncomputable def system (V B Tx : Type) [PartialOrder B] [OrderBot B] : System V (Set B) Tx where
  Run := Run V B Tx
  Rules r := r.Follows
  broken _ _ := False
  shown r :=
    { ledgers := ⟨(· ⊆ ·), fun l x => ∃ b ∈ l, x ∈ r.chain.txs b,
        fun l => ∀ a ∈ l, ∀ b ∈ l, a ≤ b ∨ b ≤ a⟩
      occurs := fun _ => True
      time := fun i => i
      last := Int.toNat
      delay := r.delay
      honest := fun v _ => v ∉ r.faulty
      ready := fun v _ => v ∉ r.faulty
      offered := fun x t => ∃ (s : Nat) (v : V), (s : Int) ≤ t ∧ v ∉ r.faulty ∧ x ∈ r.asked v s }
  read := fun
    | .final => some fun r v i => {a | ∃ b, a ≤ b ∧ Finalized r.chain (r.votes v i) b}
    | _ => none
  Draw := (Nat → V) × Set V
  draw r := (r.leader, r.faulty)
  reached r t := (sSup {h | ∃ v ∉ r.faulty, r.Reached v t.toNat h} : Nat)

/-- Fewer than a third is faulty, and the network delivers from `g` until `t`. -/
def Healthy (r : Run V B Tx) (g t : Int) : Prop :=
  3 * r.faulty.ncard < Nat.card V ∧ r.Delivers g.toNat t.toNat

/-- **An outage from `b₀` to `b₁`**: the network delivers from `b₁` until `t`. Before that nothing
need arrive, also before `b₀`, and the read at `T` may be as late as `b₀`. -/
def Outage (r : Run V B Tx) (T b₀ b₁ t : Int) : Prop :=
  0 ≤ T ∧ T ≤ b₀ ∧ b₀ ≤ b₁ ∧ r.Delivers b₁.toNat t.toNat

/-- Of any `i + 1` leaders in a row from iteration `a` until `b` one is honest. With `i` the number
of faulty validators this always holds when the leaders take turns. The draw of a run is its leaders
and its faulty validators.

The paper draws leaders at random. Then a long stretch is almost surely not lucky for a small `i`.
But a transaction needs luck only until it is due, so a larger `i` makes a failure as rare as
wished. The claim itself gives no probability. -/
def Lucky : Luck ((Nat → V) × Set V) Nat :=
  ⟨fun d i a b => ∀ h : Nat, 1 ≤ h → a ≤ h → (h + i : Int) ≤ b → ∃ j ≤ i, d.1 (h + j) ∉ d.2,
    fun h ha hb k h1 h2 h3 => h k h1 (ha.trans h2) (h3.trans hb)⟩

/-- The iterations with a faulty leader. -/
def Missed (d : (Nat → V) × Set V) (duty : Int) : Prop :=
  ∃ h : Nat, 1 ≤ h ∧ duty = h ∧ d.1 h ∈ d.2

/-- A transaction that a faulty leader put into a block that the node reads: no honest validator
proposed this block by then. -/
def Planted (r : Run V B Tx) (v : V) (i : Nat) (x : Tx) : Prop :=
  ∃ a b, a ≤ b ∧ Finalized r.chain (r.votes v i) b ∧ x ∈ r.chain.txs a ∧
    ∀ u ∉ r.faulty, ∀ t ≤ i, ¬ r.proposes u a t

/-- An item is final within `5 * i + 11` delays after it was offered, or after `g` and one delay if
that is later: the latency, and one more delay that `LiveAgain` adds. This is not tight. Once the
network delivers and all have started an iteration, it ends within 4 delays, whoever leads it. -/
def pace : Pace Nat := ⟨fun i => 5 * i + 10, fun _ _ => 1, 0⟩

/-- An infinite chain of blocks from genesis on. -/
def Endless (f : Nat → B) : Prop := f 0 = ⊥ ∧ ∀ n, f n ⋖ f (n + 1)

/-- **The claim.**
* Final blocks that conflict convict a third of the validators, on every run, whether two nodes read
  them or one. An honest validator is never convicted.
* With fewer than a third faulty final ledgers are safe at all times, whatever the network does.
* Once the network delivers, transactions become final, if fewer than a third of the validators are
  faulty and honest leaders come often enough until the transaction is due.
* What one node has read as final, every honest node has one delay after an outage, however long
  that was.
* What a node reads users gave to an honest node before, or a faulty leader put it in.
* The situations may end earlier, and a healthy run may start later.

There is a final ledger, and nothing is said about others. So `SafeAgain` is not in the claim: this
ledger needs no recovery.

The situations occur for finitely many validators, at least four, a transaction, and blocks that
form a tree with an infinite chain from genesis, each block right above the last (`Endless`). They
occur at every pace and from every time, after a disturbance until then. And at every pace above 0
they occur in a run that goes past a faulty leader. At pace 0 all leaders have to be honest.

Read it for blocks with many children each. If all blocks are on one chain, no two conflict, and
safety says nothing about conflicts. -/
def Claim (V B Tx : Type) [PartialOrder B] [OrderBot B] : Prop :=
  let S := system V B Tx
  S.Serves .final ∧ (∀ r, S.Rules r → (S.shown r).Sound) ∧
    S.StartsLater Healthy ∧ (∀ g, S.EndsEarlier (Healthy · g ·)) ∧
    (∀ T b₀ b₁, S.EndsEarlier (Outage · T b₀ b₁ ·)) ∧
    S.Always .final (NeverBack Convict) ∧
    (∀ r, S.Rules r → ∀ u i v j, Offenders r u i v j ⊆ r.faulty) ∧
    S.Always .final (fun r f => 3 * r.faulty.ncard < Nat.card V → ∀ t, (S.shown r).Safe f 0 t) ∧
    S.Always .final (LiveAgain Healthy Lucky pace) ∧
    S.Always .final (Lasts .final Outage 1) ∧
    S.Always .final (fun r f => (S.shown r).NoneInvented (Planted r) f) ∧
    (∀ i g, 0 ≤ g → LiveAgain.Occurs S Healthy Lucky pace .final i g) ∧
    (∀ i g, 1 ≤ i → 0 ≤ g → LiveAgain.OccursPast S Healthy Lucky pace Missed .final i g) ∧
    Lasts.Occurs S Outage 1 .final

end Consensus.Layers.Simplex
end
