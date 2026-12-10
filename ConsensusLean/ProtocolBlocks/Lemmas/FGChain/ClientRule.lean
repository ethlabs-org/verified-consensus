module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep

public section

/-! # Goldilocks FG: client rules

A client rule is the signing function of an honest client (`create_attestation`) with the
slashing relation it avoids. Two are in use: today's targeted client (`createAtt`, `slashable`),
which the dynasty instances keep, and the witnessed timeout's client (`witnessedCreateAtt`,
`witnessedSlashable`), which the stock instance uses. A selected block law signs with a client
rule when its `attest` arm is that rule's `create` at the source's entry state; the healing
leaves read only the laws below. -/

namespace Consensus.Goldilocks.FG

namespace Record

/-- A client run with the signing function `create`: `run` for `createAtt`, `witnessedRun` for
`witnessedCreateAtt`. -/
def runWith {n : Nat} (create : Record → Fin n → ChainState n → Option (Att n × Record))
    (v : Fin n) : Record → List (ChainState n) → Record × List (Att n)
  | Λ, [] => (Λ, [])
  | Λ, σe :: rest =>
      match create Λ v σe with
      | none => runWith create v Λ rest
      | some (a, Λ') => let r := runWith create v Λ' rest; (r.1, a :: r.2)

@[simp] theorem runWith_nil {n : Nat} (create : Record → Fin n → ChainState n → Option (Att n × Record))
    (v : Fin n) (Λ : Record) : runWith create v Λ [] = (Λ, []) := by rfl

theorem runWith_createAtt {n : Nat} : runWith (n := n) createAtt = run := by
  funext v Λ ins
  induction ins generalizing Λ with
  | nil => rfl
  | cons σe rest ih =>
    rcases h : Λ.createAtt v σe with _ | ⟨a, Λ'⟩ <;> simp [runWith, run, h, ih]

theorem runWith_witnessedCreateAtt {n : Nat} :
    runWith (n := n) witnessedCreateAtt = witnessedRun := by
  funext v Λ ins
  induction ins generalizing Λ with
  | nil => rfl
  | cons σe rest ih =>
    rcases h : Λ.witnessedCreateAtt v σe with _ | ⟨a, Λ'⟩ <;> simp [runWith, witnessedRun, h, ih]

/-- A run over one more entry state signs at most once more, at the end. -/
theorem runWith_append {n : Nat} (create : Record → Fin n → ChainState n → Option (Att n × Record))
    (v : Fin n) (Λ : Record) (l : List (ChainState n)) (σe : ChainState n) :
    runWith create v Λ (l ++ [σe]) = match create (runWith create v Λ l).1 v σe with
      | none => runWith create v Λ l
      | some (a, Λ') => (Λ', (runWith create v Λ l).2 ++ [a]) := by
  induction l generalizing Λ with
  | nil =>
    rcases h : create Λ v σe with _ | ⟨a, Λ'⟩ <;> simp [runWith, h]
  | cons x l ih =>
    rcases h : create Λ v x with _ | ⟨a, Λ'⟩ <;>
      simp only [List.cons_append, runWith, h, ih]
    split <;> rfl

end Record

/-- A client signing function with the laws the healing leaves read. -/
structure ClientRule (n : Nat) where
  /-- `create_attestation` from a record, a validator and an entry state. -/
  create : Record → Fin n → ChainState n → Option (Att n × Record)
  /-- The slashing relation the client avoids. -/
  slash : Att n → Att n → Prop
  /-- A slashable pair has one signer. -/
  slash_val : ∀ a b, slash a b → a.val = b.val
  create_some : ∀ {Λ Λ' : Record} {v : Fin n} {σe : ChainState n} {a : Att n},
    create Λ v σe = some (a, Λ') →
      a.val = v ∧ Λ' = Λ.recordAtt a ∧ a.h = σe.h ∧ a.T = σe.Th ∧ a.fin = Λ.finalityPair σe
  /-- A client run from the empty record sends no slashable pair. -/
  safe : ∀ (v : Fin n) (ins : List (ChainState n)),
    (∀ σe ∈ ins, σe.hj < σe.h ∧ ∀ p ∈ σe.pending, p.1 < σe.h) →
    ∀ a ∈ (Record.runWith create v Record.empty ins).2,
      ∀ b ∈ (Record.runWith create v Record.empty ins).2, ¬ slash a b

/-- `C` with its data fields replaced by equal ones and its laws transported (as
`CountingRule.withData`). -/
abbrev ClientRule.withData {n : Nat} (C : ClientRule n)
    (create : Record → Fin n → ChainState n → Option (Att n × Record))
    (slash : Att n → Att n → Prop) (hc : C.create = create) (hs : C.slash = slash) :
    ClientRule n where
  create := create
  slash := slash
  slash_val := by subst hc hs; exact C.slash_val
  create_some := by subst hc hs; exact C.create_some
  safe := by subst hc hs; exact C.safe

/-- Today's targeted client with its law proofs; use `targeted`, whose fields unfold. -/
def ClientRule.targetedLaws (n : Nat) : ClientRule n where
  create := Record.createAtt
  slash := slashable
  slash_val _ _ h := h.1
  create_some h := let ⟨h1, h2, h3, h4, h5, _⟩ := Record.createAtt_some h; ⟨h1, h2, h3, h4, h5⟩
  safe v ins hin := by
    rw [Record.runWith_createAtt]
    exact targeted_client_safety v ins hin

/-- The witnessed timeout's client with its law proofs; use `witnessed`, whose fields unfold. -/
def ClientRule.witnessedLaws (n : Nat) : ClientRule n where
  create := Record.witnessedCreateAtt
  slash := witnessedSlashable
  slash_val _ _ h := h.1
  create_some h :=
    let ⟨h1, h2, h3, h4, h5, _⟩ := Record.witnessedCreateAtt_some h; ⟨h1, h2, h3, h4, h5⟩
  safe v ins hin := by
    rw [Record.runWith_witnessedCreateAtt]
    exact witnessed_client_safety v ins hin

/-- Today's targeted client. Its fields are the shared definitions (an `abbrev`, so they unfold
at use sites); the law proofs are `targetedLaws`', which are not exported (`docs/decisions.md`). -/
abbrev ClientRule.targeted (n : Nat) : ClientRule n :=
  (ClientRule.targetedLaws n).withData Record.createAtt slashable (by rfl) (by rfl)

/-- The witnessed timeout's client. Fields and laws as for `targeted`. -/
abbrev ClientRule.witnessed (n : Nat) : ClientRule n :=
  (ClientRule.witnessedLaws n).withData Record.witnessedCreateAtt witnessedSlashable (by rfl)
    (by rfl)

@[simp] theorem ClientRule.targeted_create (n : Nat) :
    (ClientRule.targeted n).create = Record.createAtt := by rfl
@[simp] theorem ClientRule.targeted_slash (n : Nat) :
    (ClientRule.targeted n).slash = slashable := by rfl
@[simp] theorem ClientRule.witnessed_create (n : Nat) :
    (ClientRule.witnessed n).create = Record.witnessedCreateAtt := by rfl
@[simp] theorem ClientRule.witnessed_slash (n : Nat) :
    (ClientRule.witnessed n).slash = witnessedSlashable := by rfl

end Consensus.Goldilocks.FG

end
