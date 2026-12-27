# FG logical ownership and boundary preparation

Goldilocks and EpbsGoldilocks can share FG results through `ConsensusLean/ProtocolBlocks`.
This separates the shared proofs from the stock Goldilocks AC; it does not yet separate them
from the shared vocabulary under `ConsensusLean/Instances/Goldilocks`.

| Logical role | Current source groups (under `ConsensusLean/`) | Classification |
| --- | --- | --- |
| FG protocol definitions | `Instances/Goldilocks/Spec/FG`, with prerequisites in `Instances/Goldilocks/Spec/Common` | protected instance definitions |
| FG and store vocabulary | `Instances/Goldilocks/Milestones/Spec/FG` (including `FG/Store`) | untrusted definitions |
| FG and store statements | `ProtocolBlocks/Milestones/Statements/FGSafety.lean`, `ProtocolBlocks/Milestones/Statements/FGStore` | untrusted statements |
| Chain/store and frame results | `ProtocolBlocks/Lemmas/{Common,Frame,FG/Chain,FG/Store}`, `ProtocolBlocks/Proofs/{FGSafety,FGStore}` | untrusted proofs |
| Growing FG results | `ProtocolBlocks/Lemmas/FG/{Run,FinalWindow}`, `ProtocolBlocks/Proofs/Growing/FGStore`; statements in `ProtocolBlocks/Milestones/Statements/FGStore/Growing.lean` | untrusted proofs/statements |
| AnyAC composition | `ProtocolBlocks/Lemmas/{AC,Compose}`, `ProtocolBlocks/Milestones/Statements/Compose/{Interface,Node}.lean`, `ProtocolBlocks/Proofs/ComposeAnyAC` | untrusted proofs/statements |
| Block finality rows | `Instances/Goldilocks/Milestones/Statements/Regimes/BlockFinality.lean` | untrusted statements; concrete specialisations remain instance-side |

The growing FG rows can import `Trace.upTo` through the narrow `TraceUpTo` layer, but cannot
import the stock AC or run layers. The protected instance Spec and Statements layers cannot
import `ProtocolBlocks` proofs. Concrete run projections, Service, Sleepy, Simulation,
AsChainShape and Obligations remain instance-side.

## Enforceable preparation, not completed separation

The layer matrix governs which `Instances` layers `ProtocolBlocks` may use, directly and through other
modules. Most `ProtocolBlocks` modules still reach the shared Goldilocks vocabulary there, so no rule keeps them
off `Instances` as a whole. No module lies under `ConsensusLean.Blocks`, and a module there would be in no layer,
which fails. A future migration to `Blocks` must add the independence rule for it and demonstrate a nonempty
dependency-closed block inventory, no backward Blocks → Instances forwarding, no cycles, exact
module ownership/import effects, preserved replay leaf coverage and per-declaration trust metadata.
Old forwarding paths may point toward Blocks; Blocks may not point back to them.

Served and RecordWrites packages are outside this FG extraction.
No semantic/proof changes or silent ownership allowances belong in a physical move.
