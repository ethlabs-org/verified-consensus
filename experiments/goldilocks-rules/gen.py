"""Generate Mutants.lean: one copy of a trusted definition per weakened rule, plus the replay command."""
import re,sys
R='ConsensusLean/Instances/Goldilocks/Spec/'  # run from the repository root
from muts import M
src={}
def load(f):
    if f not in src: src[f]=open(R+f).read()
    return src[f]
out=['import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Obligations.Main','import ConsensusLean.Instances.Goldilocks.Proofs.Always.Main','set_option linter.all false','set_option autoImplicit false']
names=[]
for mid,f,d,subs,_ in M:
    q=d; d=d if d=='Lock.LiveAt' else d.split('.')[-1]
    t=load(f); ns=re.search(r'(?m)^namespace (\S+)',t)[1]
    # sub-namespaces opened before the definition
    pos=re.search(r'(?m)^(?:noncomputable |abbrev |@\[[^\]]*\] )*(?:def|abbrev) '+re.escape(d)+r'(?![\w.])',t)
    assert pos,(mid,d)
    pre=t[:pos.start()]; stack=[]
    for m in re.finditer(r'(?m)^(namespace|section|end)(?: (\S+))?$',pre):
        if m[1]=='end':
            if stack: stack.pop()
        else: stack.append((m[1],m[2],m.start()))
    nss=[s[1] for s in stack if s[0]=='namespace']
    # variables and opens in scope
    scope=[]
    code=re.sub(r'/-.*?-/',lambda m:re.sub(r'[^\n]',' ',m[0]),pre,flags=re.S)
    depth=[]
    items=[]
    for m in re.finditer(r'(?ms)^(namespace \S+|(?:public )?section(?: \S+)?|end(?: \S+)?|variable [^\n]*(?:\n[ ]+[^\n]*)*|open (?!Classical in)[^\n]*)',code):
        x=m[1]
        if re.search(r' in\s*$',x): continue
        if x.startswith('end'):
            if depth: items=items[:depth.pop()]
        elif 'section' in x.split('\n')[0].split()[:2] or x.startswith('namespace'): depth.append(len(items)); items.append(x if x.startswith('namespace') else None)
        else: items.append(x)
    body=t[pos.start():]; e=re.search(r'\n\n(?=\S)',body); body=body[:e.start()]
    cl='open Classical in\n' if re.search(r'open Classical in\n(?:set_option[^\n]*\n)?(?:/--(?:(?!-/).)*-/\n)?\Z',pre,re.S) else ''
    mv=re.search(r'\n(variable [^\n]*(?:\n[ ]+[^\n]*)* in)\n(?:/--(?:(?!-/).)*-/\n)?\Z',pre,re.S)
    if mv: cl=mv[1]+'\n'+cl
    for a,b in subs:
        assert a in body,(mid,a); body=body.replace(a,b,1)
    body=re.sub(r'\b(def|abbrev) '+re.escape(d)+r'(?![\w.])','def '+d+'.mut_'+mid,body,count=1)
    if not body.startswith('noncomputable'): body='noncomputable '+body
    full='.'.join(nss+[d])
    o=['','section','open Consensus' if 'open Consensus.Model' not in code and 'open Model' not in code else '']
    for x in items:
        if x: o.append(x)
    o.append(cl+body)
    for x in reversed(items):
        if x and x.startswith('namespace'): o.append('end '+x.split()[1])
    o.append('end'); out+=o
    names.append((mid,full,full+'.mut_'+mid))
out.append(open(__import__('os').path.dirname(__file__)+'/replay.lean.in').read().replace('@@LIST@@',',\n  '.join('("%s", `%s, `%s)'%n for n in names)))
open(sys.argv[1],'w').write('\n'.join(out))
print(len(names))
