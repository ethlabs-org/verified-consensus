#!/usr/bin/env python3
"""Move the finality-gadget proofs into ProtocolBlocks/Lemmas/FG. Usage: move.py <worktree> [check|run|map]"""
import textwrap,re,sys,os,subprocess,collections
W=sys.argv[1]; MODE=sys.argv[2]; DATA=sys.argv[3].rstrip('/')+'/'
os.chdir(W)
P='ConsensusLean/ProtocolBlocks/Lemmas/'; M='ConsensusLean.ProtocolBlocks.Lemmas.'
from layout_table import LAYOUT, MOVES, AFTER, EXTRA
OLD2NEW={o:n for n,(h,os_) in LAYOUT.items() for o in os_}
IMP=re.compile(r'^(public )?import (?:all (?=\S))?(\S+)[ \t]*\n',re.M)
def strip_comments(s):
    out=[];i=0;d=0
    while i<len(s):
        if s.startswith('/-',i): d+=1;out.append('  ');i+=2;continue
        if d and s.startswith('-/',i): d-=1;out.append('  ');i+=2;continue
        out.append(s[i] if not d or s[i]=='\n' else ' ');i+=1
    return ''.join(out)
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+(\S+)')
class F: pass
def parse(o):
    """split a file into imports, header, and blocks (namespace, [items]); an item is (kind,name,text,context)"""
    s=open(P+o+'.lean').read(); f=F(); f.o=o
    f.imports=[(bool(a),b) for a,b in IMP.findall(s)]
    k=[m.end() for m in IMP.finditer(s)][-1]; body=s[k:]
    c=strip_comments(body); L=body.split('\n'); C=c.split('\n')
    # paragraphs: maximal pieces starting at a col-0 token; group lines into items
    items=[];i=0;n=len(L)
    starts=[]
    for j,(l,cl) in enumerate(zip(L,C)):
        if l and not l[0].isspace() and (cl[:1].strip() or l.startswith('/-')): starts.append(j)
    # merge: docstring/attribute/"... in" lines belong to the next item
    segs=[]
    for a,b in zip(starts,starts[1:]+[n]): segs.append((a,b))
    out=[];pend=None
    for a,b in segs:
        first=L[a]; code='\n'.join(C[a:b]).strip(); text=L[a:b]
        a0=pend if pend is not None else a
        if first.startswith('/--') and not code: pend=a0; continue
        if first.startswith('@[') and not DECL.match(code): pend=a0; continue
        if re.match(r'(omit|open|variable|set_option)\b',first) and code.endswith(' in'): pend=a0; continue
        if first.startswith('-/') : continue
        if first.startswith(('where','termination_by','decreasing_by','|','-- ')) and out and pend is None and not first.startswith('-- '):
            out[-1]=(out[-1][0],b); continue
        if first.startswith('-- '): pend=a0; continue
        out.append((a0,b)); pend=None
    f.header=None; f.blocks=[]; stack=[]; cur=None
    for a,b in out:
        t='\n'.join(L[a:b]).rstrip('\n'); code='\n'.join(C[a:b]).strip()
        if t.startswith('/-!') and not code:
            if f.header is None and not f.blocks and cur is None: f.header=t; continue
            if cur is not None: cur['items'].append(('note',None,t,None)); 
            continue
        if re.match(r'public section\b|@\[expose\] public section\b',code) :
            if cur is not None: cur['pub']=True
            continue
        m=re.match(r'namespace (\S+)',code)
        if m and cur is None: cur={'ns':m.group(1),'items':[],'pub':False}; ctx=[[]]; stack=[('ns',m.group(1))]; f.blocks.append(cur); continue
        if m or re.match(r'(noncomputable )?section\b',code):
            stack.append(('sec',code)); ctx.append([code if m else '']); cur['items'].append(('open',None,t,None)); continue
        if re.match(r'end\b',code):
            if len(stack)>1: stack.pop(); ctx.pop(); cur['items'].append(('end',None,t,None)); continue
            if cur is not None: 
                if cur['pub'] and code=='end': continue
                cur=None; stack=[]; continue
            continue
        if cur is None: 
            m2=[DECL.match(x) for x in code.split('\n')]; 
            raise SystemExit(f'{o}: top-level item outside namespace: {t[:80]}')
        if re.match(r'(variable|open|universe|set_option|attribute|local|include|omit)\b',code):
            ctx[-1].append(t); cur['items'].append(('ctx',None,t,None)); continue
        dm=None
        for x in code.split('\n'):
            dm=dm or DECL.match(x)
        assert dm,(o,t[:200])
        cur['items'].append(('decl',dm.group(2),t,[y for z in ctx for y in z if y]))
    return f
FILES={o:parse(o) for o in OLD2NEW if os.path.exists(P+o+'.lean')}
def dest(o,name): return MOVES.get((o,name),OLD2NEW[o])
if MODE=='check':
    D=DATA
    mod={};rows=[]
    for l in open(D+'edges.tsv'):
        x=l.rstrip('\n').split('\t'); rows.append(x); mod.setdefault(x[0],x[1])
    loc={}
    for o,f in FILES.items():
        for b in f.blocks:
            for k,n,t,c in b['items']:
                if k=='decl':
                    ns=b['ns']; full=n[7:] if n.startswith('_root_.') else ns+'.'+n
                    loc[(o,n)]=dest(o,n); loc[full]=(o,n)
    names_by_file=collections.defaultdict(dict)
    for k in list(loc):
        if isinstance(k,tuple): names_by_file[k[0]][k[1]]=1
    def find(c):
        m=mod.get(c,'')
        if not m.startswith(M): return None
        o=m[len(M):].replace('.','/')
        if o not in FILES: return None
        base=c.split('.0.',1)[1] if c.startswith('_private') else c
        while base:
            for ns in ('Consensus.Goldilocks.Store.Growing.','Consensus.Goldilocks.Growing.','Consensus.Goldilocks.Healing.','Consensus.Goldilocks.Store.','Consensus.Goldilocks.FG.Record.','Consensus.Goldilocks.FG.','Consensus.Goldilocks.Frame.','Consensus.Goldilocks.AC.','Consensus.Goldilocks.Compose.','Consensus.ProtocolBlocks.Frame.','Consensus.ProtocolBlocks.','Consensus.Goldilocks.'):
                if base.startswith(ns):
                    r=base[len(ns):]
                    for nn in names_by_file[o]:
                        if r==nn or r.endswith('.'+nn): return (o,nn)
                        if nn.startswith('_root_') and nn[7:]==base: return (o,nn)
            if '.' not in base: break
            base=base.rsplit('.',1)[0]
        return None
    dep=collections.defaultdict(lambda:collections.defaultdict(set)); lost=set()
    for x in rows:
        if not x[1].startswith(M): continue
        a=find(x[0])
        if not a: continue
        for d in x[8].split():
            b=find(d)
            if not b: continue
            ga,gb=dest(*a),dest(*b)
            if ga!=gb: dep[ga][gb].add((a[1],b[1],a[0],b[0]))
    order=list(LAYOUT); pos={n:i for i,n in enumerate(order)}
    bad=0
    for a in order:
        for b in dep[a]:
            if pos[b]>pos[a]: bad+=1; print('BACK',a,'->',b,sorted(dep[a][b])[:6])
    print('decls',sum(isinstance(k,tuple) for k in loc),'back edges',bad)
    sz=collections.Counter()
    for o,f in FILES.items():
        for b in f.blocks:
            for k,n,t,c in b['items']: sz[dest(o,n) if n else OLD2NEW[o]]+=t.count('\n')+2
    for n in order: print(n,sz[n],end=' | ')
    print()
    for (o,n) in MOVES:
        if (o,n) not in loc: print('MOVE target missing',o,n)

MODMAP={M+o.replace('/','.'):M+n.replace('/','.') for o,n in OLD2NEW.items()}
def render_block(b,keep):
    """the block with only the items for which keep is true; empty sections go away"""
    out=[]
    for it in b['items']:
        k,n,t,c=it
        if k=='decl' and not keep(n): continue
        if k=='end' and out:
            # drop a section that holds only context
            j=len(out)-1
            while j>=0 and out[j][0] in('ctx','note'): j-=1
            if j>=0 and out[j][0]=='open': del out[j:]; continue
        out.append(it)
    if not any(x[0]=='decl' for x in out): return None
    while out and out[-1][0] in('ctx','note'): out.pop()
    return f"namespace {b['ns']}\n\n"+'\n\n'.join(x[2] for x in out)+f"\n\nend {b['ns']}"
def moved_blocks(o,n):
    res=[]
    for b in FILES[o].blocks:
        last=None
        for k,nm,t,c in b['items']:
            if k=='decl' and MOVES.get((o,nm))==n:
                if last is None or last[0]!=c: last=[c,[]]; res.append((b['ns'],last))
                last[1].append(t)
    return [f"namespace {ns}\n\n"+'\n\n'.join(l[0]+l[1])+f"\n\nend {ns}" for ns,l in res]
def wrap(l):
    if len(l)<=100: return l
    k=l.rindex(' ',0,100); return l[:k]+'\n'+wrap(l[k+1:])
def demote(h,title):
    t=h[h.index('/-!')+3:h.rindex('-/')].strip()
    t=re.sub(r'^#+ *','',t)
    first,_,rest=t.partition('\n\n')
    t='/-! ## '+t+' -/' if '\n' not in first else '/-! '+t+' -/'
    return '\n'.join(wrap(l) for l in t.split('\n'))
if MODE=='run':
    order=list(LAYOUT); pos={n:i for i,n in enumerate(order)}
    movedfrom=collections.defaultdict(list)
    for (o,nm),n in MOVES.items():
        if o not in movedfrom[n]: movedfrom[n].append(o)
    # what the statements of a new file name, by new file
    D=DATA
    mod={}; trow=[]
    for l in open(D+'tedges.tsv'):
        x=l.rstrip('\n').split('\t'); mod.setdefault(x[0],x[1]); trow.append((x[0],x[1],x[8]))
    where={}
    for (o,nm),n in MOVES.items():
        for b in FILES[o].blocks:
            if any(k=='decl' and a==nm for k,a,t,c in b['items']): where[nm[7:] if nm.startswith('_root_.') else b['ns']+'.'+nm]=M+n.replace('/','.')
    def home(c):
        return where.get(c) or MODMAP.get(mod.get(c,''),mod.get(c,''))
    SIG=collections.defaultdict(set)
    for n,mm,d in trow:
        if mm in MODMAP and not n.startswith('_private'):
            for c in d.split(): SIG[home(n)].add(home(c))
    new={}; imports={}
    for n,((title,intro),olds) in LAYOUT.items():
        parts=[]; im=collections.OrderedDict()
        def addimp(o):
            for p,i in FILES[o].imports: im[i]=im.get(i,False) or p
        single=len(olds)==1 and not movedfrom[n]
        for o in olds:
            addimp(o)
            f=FILES[o]; bl=[render_block(b,lambda nm:dest(o,nm)==n) for b in f.blocks]; bl=[x for x in bl if x]
            if f.header and len(f.header.strip('/-! \n').split('\n'))>1 or (f.header and not single): parts.append(demote(f.header,title))
            parts+=bl
            for a in [m for m in movedfrom[n] if AFTER.get((n,m))==o]: addimp(a); parts+=moved_blocks(a,n)
        for a in movedfrom[n]:
            if (n,a) not in AFTER: addimp(a); parts+=moved_blocks(a,n)
        for i in EXTRA.get(n,[]): im[i]=True
        res=collections.OrderedDict(); me=M+n.replace('/','.')
        for i,p in im.items():
            j=MODMAP.get(i,i)
            if j==me: continue
            if j in MODMAP.values() and pos[j[len(M):].replace('.','/')]>pos[n]: continue
            res[j]=(res.get(j,False) or p) if j not in MODMAP.values() else (j in SIG[me] or (p and not SIG[me]))
        # the new homes of what left the old files stay visible
        for o in olds:
            for (oo,nm),d in MOVES.items():
                k=M+d.replace('/','.')
                if oo==o and pos[d]<pos[n]: res[k]=k in SIG[me]
        imports[n]=res
        new[n]=(title,intro,parts)
    for o in FILES: os.remove(P+o+'.lean')
    for n,(title,intro,parts) in new.items():
        t='module\n'+''.join(f"{'public ' if p else ''}import {i}\n" for i,p in sorted(imports[n].items(),key=lambda x:(not x[1],x[0])))
        intro='\n'.join(textwrap.wrap(' '.join(intro.split()),98,break_long_words=False,break_on_hyphens=False)); t+=f"\npublic section\n\n/-! # {title}\n\n{intro} -/\n\n"+'\n\n'.join(parts)+'\n\nend\n'
        os.makedirs(os.path.dirname(P+n),exist_ok=True); open(P+n+'.lean','w').write(t)
    # importers
    n_i=0; n_f=0
    allf=[f for f in subprocess.run(['git','ls-files','*.lean'],capture_output=True,text=True).stdout.split() if os.path.exists(f)]
    allf+=[P+n+'.lean' for n in new]
    for f in dict.fromkeys(allf):
        if f in('ConsensusLean.lean',) : continue
        s=open(f).read(); hit=[i for p,i in IMP.findall(s) if i in MODMAP]
        if not hit or f[len(P):-5] in new: continue
        have={}
        for p,i in IMP.findall(s): j=MODMAP.get(i,i); have[j]=have.get(j,False) or bool(p)
        done=set()
        def rep(m):
            j=MODMAP.get(m.group(2),m.group(2))
            if j in done: return ''
            done.add(j); return f"{'public ' if have[j] else ''}import {'all ' if ' all ' in m.group(0) else ''}{j}\n"
        open(f,'w').write(IMP.sub(rep,s)); n_i+=len(hit); n_f+=1
    # imports that a file needs by the constants it uses and does not reach
    import functools
    D=DATA
    mod={}; rows=[]
    for l in open(D+'edges.tsv'):
        x=l.rstrip('\n').split('\t'); rows.append((x[0],x[1],x[8])); mod.setdefault(x[0],x[1])
    aux=re.compile(r'(\.|^)(_|eq_|congr_simp|match_|noConfusion|rec|casesOn|ctorIdx|mk|injEq|sizeOf)')
    NEW={M+n.replace('/','.') for n in LAYOUT}
    where={}
    for (o,nm),n in MOVES.items():
        for b in FILES[o].blocks:
            if any(k=='decl' and a==nm for k,a,t,c in b['items']): where[nm[7:] if nm.startswith('_root_.') else b['ns']+'.'+nm]=M+n.replace('/','.')
    def home(c):
        return where.get(c) or MODMAP.get(mod.get(c,''),mod.get(c,''))
    need=collections.defaultdict(set)
    EX={o:[(a[7:] if a.startswith('_root_.') else a) for b in f.blocks for k,a,t,c in b['items'] if k=='decl'] for o,f in FILES.items()}
    for n,m,d in rows:
        if m in MODMAP:
            o=m[len(M):].replace('.','/')
            base=n.split('.0.',1)[1] if n.startswith('_private') else n
            if o not in FILES or not any(('.'+e+'.') in ('.'+base+'.') for e in EX[o]): continue
        me=home(n)
        for c in d.split():
            if c.startswith('_private') or aux.search(c.split('.')[-1] if '.' in c else c): continue
            h=home(c)
            if h and h!=me: need[me].add(h)
    src={}
    def text(mm):
        if mm not in src:
            f=mm.replace('.','/')+'.lean'; src[mm]=open(f).read() if os.path.exists(f) else ''
        return src[mm]
    @functools.lru_cache(None)
    def pubc(mm):
        r={mm}
        for p,i in IMP.findall(text(mm)):
            if p and i.startswith('Consensus') and i!='ConsensusLean': r|=pubc(i)
        return frozenset(r)
    todo=[M+n.replace('/','.') for n in LAYOUT]+[mm for mm in need if mm not in NEW]
    for mm in todo:
        t=text(mm)
        if not t or not (need[mm] or SIG[mm]): continue
        if mm not in NEW and not any(h in NEW for h in need[mm]): continue
        reach=set()
        for p,i in IMP.findall(t):
            if i.startswith('Consensus') and i!='ConsensusLean': reach|=pubc(i)
        if mm in NEW:
            pr=set()
            for p,i in IMP.findall(t):
                if p and i.startswith('Consensus') and i!='ConsensusLean': pr|=pubc(i)
            for h in sorted(SIG[mm],key=lambda h:(-pos.get(h[len(M):].replace('.','/'),-1),h)):
                if h==mm or h in pr or not h.startswith('Consensus') or not text(h): continue
                if h in NEW and pos[h[len(M):].replace('.','/')]>pos[mm[len(M):].replace('.','/')]: print('SKIPSIG',mm[37:],h[37:]); continue
                if '\nimport '+h+'\n' in t: t=t.replace('\nimport '+h+'\n','\npublic import '+h+'\n')
                else:
                    k=[x for x in IMP.finditer(t)][-1]; t=t[:k.end()]+f'public import {h}\n'+t[k.end():]
                pr|=pubc(h); reach|=pubc(h)
            pubc.cache_clear()
            # public imports first, in alphabetical order
            ims=[(bool(p),i) for p,i in IMP.findall(t)]; ks=[x for x in IMP.finditer(t)]
            t=t[:ks[0].start()]+''.join(f"{'public ' if p else ''}import {i}\n" for p,i in sorted(set(ims),key=lambda x:(not x[0],x[1])))+t[ks[-1].end():]
            src[mm]=t; open(mm.replace('.','/')+'.lean','w').write(t)
        add=[]
        for h in sorted(need[mm],key=lambda h:(-pos.get(h[len(M):].replace('.','/'),-1),h)):
            if h in reach or not text(h): continue
            if mm not in NEW and h not in NEW and not h.startswith(M): continue
            if mm in NEW and (('.Lemmas.' in h and 'Instances' in h) or (h in NEW and pos[h[len(M):].replace('.','/')]>pos[mm[len(M):].replace('.','/')])): print('SKIP',mm[37:],h[14:]); continue
            add.append(h); reach|=pubc(h)
        if add:
            k=[x for x in IMP.finditer(t)][-1]
            t=t[:k.end()]+''.join(f"{'public ' if mm in NEW and h in SIG[mm] else ''}import {h}\n" for h in add)+t[k.end():]
            open(mm.replace('.','/')+'.lean','w').write(t); src[mm]=t
            print('ADD',mm[14:],[h[14:] for h in add])
    print('files with changed imports',n_f,'lines',n_i,'new files',len(new))
if MODE=='run':
    # only the ancestry lemma that moved to Store/Chains was used from here; the file is at the length limit
    p='ConsensusLean/Instances/EpbsGoldilocks/Lemmas/Outage/Arming.lean'; s=open(p).read()
    s=s.replace('import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Viability\n','')
    if s.count('\n')>=1499 and 'longFile' not in s: s=s.replace('\npublic section\n','\nset_option linter.style.longFile 1700\n\npublic section\n',1); print('Arming: line limit')
    open(p,'w').write(s)
    p='scripts/rule-contracts.toml'; s=open(p).read(); assert 'Lemmas/Frame/Viability.lean' in s
    open(p,'w').write(s.replace('Lemmas/Frame/Viability.lean','Lemmas/Frame.lean'))
    p='scripts/boundaries.toml'; s=open(p).read()
    old=s[s.index(" ProtocolBlocks.Lemmas.HealingFG holds"):]; old=old[:old.index('already inside this one')+len('already inside this one')]
    s=s.replace(old," ProtocolBlocks.Lemmas.FG.Run holds the finality-gadget\nfacts about runs that the generic leaves read; its own allow list is already inside this one")
    bl=re.split(r'(?=^\[\[)',s,flags=re.M); out=[]
    L='ProtocolBlocks.Lemmas.'
    MK='ConsensusLean.ProtocolBlocks.Lemmas.'
    new_layers=f'''[[layer]]
name = "{L}FG.Chain"
prefixes = ["{MK}FG.Chain"]
allow = ["ProtocolBlocks.Milestones.Statements.FG"]
about = "finality gadget, one chain of blocks: no store, no run"

[[layer]]
name = "{L}FG.Store"
prefixes = ["{MK}FG.Store"]
allow = ["{L}Common", "ProtocolBlocks.Milestones.Statements.FGStore",
         "{L}FG.Chain", "Instances.Goldilocks.Spec.Node"]
about = "finality gadget, what one node holds: no run"

[[layer]]
name = "{L}FG.Run"
prefixes = ["{MK}FG.Run"]
allow = ["Instances.Goldilocks.Milestones.Spec.TraceUpTo", "Instances.Goldilocks.Milestones.Statements.Compose",
         "{L}FG.Store", "{L}Schedule"]
about = "finality gadget, several nodes over time"

[[layer]]
name = "{L}FG.FinalWindow"
prefixes = ["{MK}FG.FinalWindow"]
allow = ["{L}FG.Run"]
about = "finality gadget, the window that finalizes after healing"

'''
    DROP={L+x for x in('FGChain','HealingFG','FinalWindow.Store','FGStore','Growing')}
    REN={L+'FGChain':L+'FG.Chain',L+'HealingFG':L+'FG.Run',L+'FinalWindow.Store':L+'FG.FinalWindow',L+'FGStore':L+'FG.Run',L+'Growing':L+'FG.Run'}
    put=False
    for b in bl:
        m=re.search(r'^name = "([^"]+)"',b,re.M)
        if b.startswith('[[layer]]') and m and m.group(1) in DROP:
            if not put: out.append(new_layers); put=True
            continue
        def strs(mm):
            x=mm.group(1)
            if x in REN: return '"'+REN[x]+'"'
            if x in MODMAP: return '"'+MODMAP[x]+'"'
            return mm.group(0)
        b2=re.sub(r'"([^"\n]+)"',strs,b)
        if m and m.group(1)==L+'RunArithmetic': b2=b2.replace('prefixes = [',f'prefixes = ["{MK}Arithmetic.ConstantWindow",\n            ')
        # an array that names one entry twice
        def dedupe(mm):
            it=re.findall(r'"[^"\n]+"',mm.group(2)); u=list(dict.fromkeys(it))
            if len(u)==len(it): return mm.group(0)
            ls=[];cur=mm.group(1)+'['
            for k,x in enumerate(u):
                piece=x+(', ' if k<len(u)-1 else ']')
                if len(cur)+len(piece)>110: ls.append(cur.rstrip()); cur='         '
                cur+=piece
            return '\n'.join(ls+[cur])
        b2=re.sub(r'^((?:allow|prefixes|to|from) = )\[(.*?)\]',dedupe,b2,flags=re.M|re.S)
        if b.startswith('[[exception]]'): b2=re.sub(r',\s*"'+re.escape(MK)+r'FG\.Run\.Safety"','',b2)
        b2=b2.replace('reason = "Four imports, one step each.','reason = "Three imports, one step each.').replace(' Growing.FG.Safety: FGLocalRun.certsAgreeWith, two certificates of a run agree.','')
        out.append(b2)
    open(p,'w').write(''.join(out))
    subprocess.run(['scripts/mk-roots.sh'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    r=subprocess.run(['python3','-I','scripts/check-boundaries.py'],capture_output=True,text=True); print(r.stdout[-3500:])
if MODE=='run':
    PB_='ConsensusLean/ProtocolBlocks/'; GL_='ConsensusLean/Instances/Goldilocks/Lemmas/'
    TEXT=[
    (P+'FG/Run/Heights.lean','(`Lemmas/Growing/FG/{Service,Crossing}`)','(`FG/Run/Service`)'),
    (P+'FG/Chain/Accountable.lean','on its chain (`Certificates`)','on its chain (`Certificates`)'),
    (PB_+'Proofs/FGSafety/Main.lean','`Lemmas/FGChain/`','`Lemmas/FG/Chain/`'),
    (PB_+'Proofs/FGStore/Main.lean','`FGStoreLocal` from `Lemmas/FGStore/`','`FGStoreLocal` from `Lemmas/FG/Store/`'),
    (PB_+'Proofs/FGStore/Main.lean','row lemmas stay in `Lemmas/FGStore/`','row lemmas are in `Lemmas/FG/Run/`'),
    ('docs/goldilocks-mapping.md','the definition is in `Lemmas/FGStore/Frame`','the definition is in `Lemmas/FG/Store/Frame`'),
    ('docs/fg-block-manifest.md','`ProtocolBlocks/Lemmas/{Common,FGChain,FGStore,Frame}`, `ProtocolBlocks/Proofs/{FGSafety,FGStore}`','`ProtocolBlocks/Lemmas/{Common,Frame,FG/Chain,FG/Store}`, `ProtocolBlocks/Proofs/{FGSafety,FGStore}`'),
    ('docs/fg-block-manifest.md','`ProtocolBlocks/Lemmas/Growing/{FG,Trace}`','`ProtocolBlocks/Lemmas/FG/{Run,FinalWindow}`'),
    ('docs/layout.md','`ProtocolBlocks/Lemmas/<part>`: `FGChain` for the state of one chain, `FGStore` for a node\'s store, `Growing/FG` when the honest set depends on time','`ProtocolBlocks/Lemmas/<part>`. For the finality gadget: `FG/Chain`, `FG/Store` or `FG/Run`, whichever comes first and has what the proof needs'),
    ('docs/layout.md','## Where a new file goes\n','''## Inside the finality gadget's proofs

The proofs about the finality gadget that Goldilocks and ePBS share are in `ProtocolBlocks/Lemmas/FG`. Read its parts in
this order; each uses only the parts before it.

| Part | What it proves | Start with |
|---|---|---|
| `Chain` | One chain of blocks: what a block changes, which votes a chain rests on, accountable safety | `Transition`, then `Certificates` |
| `Store` | What one node holds: its blocks, their chain states, the stored justification, viable blocks | `Invariant`, then `Certificates` |
| `Run` | Several honest nodes over time: finalized safety, and finality in good windows | `FixedFaults`, then `Safety` and `Service` |
| `FinalWindow.lean` | The window of proposals that brings finality after healing | |

`Frame.lean`, next to `FG`, is about the block tree that the finality gadget hands to the available chain. `Frame`,
`ProtocolBlocks/Lemmas/AC` and the Goldilocks folder `Lemmas/AC` do not use `FG`. The ePBS folder `Lemmas/AC` and the
Goldilocks folder `Lemmas/Growing/AC` do.

## Where a new file goes
'''),
    ]
    # paths of moved files in comments
    COM={o:n for o,n in OLD2NEW.items() if o.startswith(('Healing/FG/','Growing/FG/','Growing/Trace/','FinalWindow/','FGChain/'))}
    for f in subprocess.run(['git','ls-files','*.lean'],capture_output=True,text=True).stdout.split()+[P+n+'.lean' for n in LAYOUT]:
        if not os.path.exists(f): continue
        s=t=open(f).read()
        for o,n in COM.items(): t=re.sub(r'(?<![\w/.])((?:ProtocolBlocks/)?(?:Lemmas/)?)'+re.escape(o)+r'(?![\w/])',lambda m:m.group(1)+n,t)
        if t!=s: open(f,'w').write(t); print('COMMENT',f)
    for f,a,b in TEXT:
        if not os.path.exists(f): print('TEXT no file',f); continue
        s=open(f).read()
        if a not in s: print('TEXT not found',f,a[:60]); continue
        open(f,'w').write(s.replace(a,b,1))
