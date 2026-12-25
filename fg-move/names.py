"""usage: names.py - <edges.tsv> <out>: old name -> new name, for const-dump --map. Module names, and the names of
private declarations, which contain the module."""
import re,sys
from layout_table import LAYOUT,MOVES
M='ConsensusLean.ProtocolBlocks.Lemmas.'; P='ConsensusLean/ProtocolBlocks/Lemmas/'
new={M+o.replace('/','.'):M+n.replace('/','.') for n,(h,olds) in LAYOUT.items() for o in olds}
moved={}
for (o,nm),n in MOVES.items(): moved.setdefault(M+o.replace('/','.'),[]).append((nm.replace('_root_.',''),M+n.replace('/','.')))
out=dict(new)
for l in open(sys.argv[2]):
    x=l.split('\t',1)[0]
    if not x.startswith('_private.'): continue
    m,_,rest=x[9:].partition('.0.')
    if m not in new: continue
    to=next((n for nm,n in moved.get(m,[]) if ('.'+nm+'.') in ('.'+rest+'.')),new[m])
    out[x]=f'_private.{to}.0.{rest}'
with open(sys.argv[3],'w') as f:
    for a,b in out.items():
        if a!=b: f.write(f'{a}\t{b}\n')
print(len(out),'names')
