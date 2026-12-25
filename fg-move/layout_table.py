def x(title,intro,*a): return ((title,intro),list(a))
LAYOUT={
'Arithmetic/FinalWindow':x('Times and slots of the final window','Where the final window fits after a healed start. Arithmetic only.','FinalWindow/FinalHealHorizon','FinalWindow/WindowPlacement'),
'Arithmetic/ConstantWindow':x('A window in which a bounded key does not change','A pigeonhole argument over eligible observations, without any protocol notion.','Healing/FG/FrameWindow'),
'FG/Chain/Transition':x('One block of the finality gadget','What one accepted block does to the chain state: which votes it counts, and whether it finalizes,\njustifies or times out.','FGChain/Transition'),
'FG/Chain/Invariants':x('What holds in every chain state','The order of the heights, the pending pairs and the vote sets in every state that a chain of blocks\nreaches, and which blocks of the chain the state names.','FGChain/Invariants','FGChain/Entry'),
'FG/Chain/Certificates':x('The quorums behind a chain state','Every height that a chain left, justified or finalized rests on a quorum of votes on that chain, for\nany quorum rule. A common signer of two conflicting quorums has cast a slashable pair.','FGChain/Certificates'),
'FG/Chain/Accountable':x('Accountable safety','If two chains finalize conflicting blocks, at least `2q − n` validators have cast a slashable pair.','FGChain/Quorum','FGChain/Accountable'),
'FG/Chain/Client':x('What a validator signs','One signing step of a validator client, and the proof that a client never signs a slashable pair.','FGChain/FinalityPair','FGChain/ClientStep','FGChain/Client'),
'FG/Chain/Progress':x('How a chain justifies and finalizes','Which votes make one block, or a run of blocks, justify a height and finalize the one before it.','FGChain/Finality','FGChain/Live'),
'FG/Store/Handlers':x('What a handler changes in the store','Which fields of a node\'s store accepting a block, adding a vote and updating finality write.','FGStore/Handlers','Healing/FG/UpdateFinality'),
'FG/Store/Steps':x('One step, seen from the store','How one block moves the height, the entry and the vote sets, and which fields a signed vote has.','FGStore/StepBits'),
'FG/Store/Invariant':x('What holds in every reachable store','The blocks of a store form a tree from genesis, each with the state of its chain, and the stored\nfinalized and justified blocks come from held states.','FGStore/Invariant'),
'FG/Store/Frame':x('The tree that a store hands to the available chain','Accepting a block moves the frame forward, and the finalized block of a store is finalized by a chain\nthat the store holds.','FGStore/Frame','FGStore/Safety'),
'FG/Store/Chains':x('The chain of a held block','Every held block has its whole chain held. States, entries and ancestry can be read along it.','FGStore/HeldChains','Healing/FG/CutStore'),
'FG/Store/Certificates':x('Certificates in a store','The quorums behind the held states, for any quorum rule. If the certificates of two stores agree, so do\ntheir finalized blocks.','FGStore/HeldCertificates','FGStore/Convicted','Healing/FG/Records'),
'FG/Store/Cache':x('The stored justification','The justification that a store keeps is a held entry, lies below the maximal height, and is the highest\none that the store could take.','Healing/FG/Cache','Healing/FG/Quorum','FinalWindow/FinPair','Healing/FG/Geo'),
'FG/Store/Finalized':x('The stored finalized block','Stores with equal justified heights have the same justification, and the finalized block lies strictly\nbelow the block that finalized it.','Healing/FG/StoreCache','Healing/FG/Strict','Healing/FG/FrameLag'),
'FG/Store/Viability':x('When a held block is viable','Conditions under which a block of a store can still be the head: it is high enough, and it lies above\nevery high entry that the chain left.','FGStore/ViableEntry','Healing/FG/SeedCandidacy','Growing/FG/ProposalViability'),
'FG/Store/LineViability':x('Viability along a line of blocks','If honest votes name only entries on one line of blocks, the blocks of that line stay viable, also in an\nearlier or smaller store.','Healing/FG/LineViable','Healing/FG/LineViableHead','Healing/FG/RelayViable','Healing/FG/FinalizedComparable'),
'FG/Store/Client':x('What a validator signs from its store','The entry and the finality pair in a vote are held and justified in the store of its signer.','FGStore/Client','Healing/FG/ClientSteps'),
'FG/Run/HealingCut':x('The slots around the healing cut','The slot of the healing cut and its bounds on the slot grid.','Healing/FG/Arith'),
'FG/Run/FixedFaults':x('A run with a fixed set of faulty validators','The store of an honest node is reachable at every step, and the honest votes in it were signed\nearlier. The runs in which more validators turn faulty reduce to this case.','FGStore/Run','FGStore/CutBase','Healing/FG/HeldSafety','Healing/FG/Crossing'),
'FG/Run/Heights':x('Heights along a held chain, and cache acceptance (G1.9 (a))','How the height, the entry and the counted votes move along a chain that an honest node holds, and when\n`update_finality` stores a finalized block.','FGStore/Service','Healing/FG/ChainRows'),
'FG/Run/Honest':x('Validators that turn faulty later','A run cut at a time `d`, seen by the validators still honest then, is a run with a fixed set of faulty\nvalidators.','Growing/Trace/UpTo','Growing/FG/Retention','Growing/FG/Run'),
'FG/Run/Safety':x('Finalized safety (G1.4)','The finalized blocks of two nodes, each honest when it is read, are compatible if few enough validators\nare faulty by the later reading.','Growing/FG/Safety'),
'FG/Run/QuorumFree':x('Entries without a quorum are never left (G1.10)','A chain stays at the height of an entry as long as those who voted for it, together with the faulty\nvalidators, are no quorum.','FGStore/Entries','Growing/FG/Entries'),
'FG/Run/Window':x('A good window justifies its entry','If an honest proposal finds a quorum of votes for the current entry, its chain justifies that entry.','FGStore/Window'),
'FG/Run/ProposalHeight':x('The height of a proposal on a viable parent','A block on a viable parent lies at height at least `h_max - 1`. If it carries the attestations that the\nstore has for it, it also lies above the justified height.','Healing/FG/ProposalHeight'),
'FG/Run/Replay':x('A finalization on a held chain reaches the store','When a node accepts a block whose chain finalizes a target, its stored finalized block moves there.','Healing/FG/Finality'),
'FG/Run/SameState':x('Two honest nodes agree on a block','Nodes that hold the same block give it the same chain state and ancestry, so one accepts what the other\naccepted.','Growing/FG/State','Growing/FG/Delivery'),
'FG/Run/Service':x('Finality in good windows (G1.6–G1.8)','What one or two good windows give: an entry is justified, the pair before it is finalized, and a height\nis left in bounded time.','Growing/FG/Service','Growing/FG/Crossing'),
'FG/FinalWindow':x('The window that brings finality after healing','Four proposals a bounded distance apart finalize a block above the first one.','FinalWindow/DrainedAnchorSlot','FinalWindow/WindowAnchors','FinalWindow/WindowEntry','FinalWindow/WindowAnchorRoute'),
'Frame':x('The tree that the finality gadget hands to the available chain','Ancestry and viable blocks in a frame, as the available chain reads them.','Frame/Ancestry','Frame/Viability'),
}
E_='FGStore/Entries'; S_='Healing/FG/SeedCandidacy'
MOVES={('Healing/FG/Finality','fin_pair_self_entry'):'FG/Store/Certificates',
('FGStore/Safety','finalized_chain'):'FG/Run/FixedFaults',('FGStore/Window','anc_parent'):'FG/Store/Chains'}
for n in 'onAttestation_fields addAtts_fields onBlock_fieldsWith onBlock_fields'.split(): MOVES[(E_,n)]='FG/Store/Handlers'
for n in 'store_zero accept_onBlock store_stepWith held_mono store_tree_mono pool_processed step_σ σ_genesis'.split(): MOVES[(E_,n)]='FG/Run/FixedFaults'
MOVES[('FGStore/Run','_root_.Consensus.ProtocolBlocks.σ_of_blocks_none')]='FG/Store/Chains'
ORDER_NOTE=''
AFTER={('FG/Store/Chains','FGStore/Run'):'FGStore/HeldChains',('FG/Run/FixedFaults',E_):'FGStore/Run'}
T_='ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace'
EXTRA={'FG/Store/Certificates':['Mathlib.Data.Set.Card'],'FG/Store/Handlers':[T_]}
