# Simulates the rules of the paper chain on a tree with genesis '-' and two blocks A, B. Good slots from g on.
import itertools
le=lambda x,y: x=='-' or x==y
chain=lambda x,y: le(x,y) or le(y,x)
BL='-AB'
def supp(early,all_,C):
    return {x for (x,X) in early if le(C,X) and len({Y for (y,Y) in all_ if y==x})==1}
def heard(a): return {x for x,_ in a}
def maj(e,a,C): return len(heard(a))<2*len(supp(e,a,C))
def run(voters,others,awake,ovote,first,com,k,c,giveup,T,g):
    # slot g-1 is bad: node v sees only first[v]; slots >= g are good: everybody awake sees every vote
    res={}; fast={}; view={}; conf=[]; votes={}
    opp=lambda vw,X: {x for x,Y in vw if not chain(X,Y)}|{x for x in heard(vw) if len({Y for y,Y in vw if y==x})>1}
    def held(v,j,s):   # blocks on which locks written after slot j hold v in slot s
        out=set()
        if s<=j+k and all(res.get((v,i)) for i in range(j-k+1,j+1)):
            out|={X for X in BL if all(le(X,res[v,i]) for i in range(j-k+1,j+1))}
        if (v,j) in fast and s<=j+c: out|={X for X in BL if le(X,fast[v,j])}
        if giveup: out={X for X in out if not any(v in awake(t) and com<=2*len(opp(view[v,t],X)) for t in range(j+1,s))}
        return out
    locked=lambda v,s:{X for j in range(g-1,s-1) for X in held(v,j,s)}
    for s in range(g-1,T):
        vs=voters(s)
        if s==g-1: votes[s]={(v,first[v][0]) for v in vs}
        else:
            votes[s]=set()
            for v in vs:
                assert v in awake(s-1)
                L=locked(v,s); vw=view[v,s-1]
                cand=L|{C for C in BL if maj(vw,vw,C) and all(chain(C,X) for X in L)}|{'-'}
                H=[C for C in cand if all(le(D,C) for D in cand)]; assert len(H)==1
                votes[s].add((v,H[0]))
            assert len(others(s))<len(vs) and 2*len(others(s))<com
        allv=votes[s]|{(o,ovote(s)) for o in others(s) if ovote(s)}
        for v in awake(s):
            view[v,s]=set(first[v][1]) if s==g-1 else allv
            m=[C for C in BL if maj(view[v,s],view[v,s],C)]
            top=[C for C in m if all(le(D,C) for D in m)]
            if m: res[v,s]=top[0]
        new={}
        for v in awake(s):
            if (v,s) not in res: continue
            half=[C for C in BL if le(C,res[v,s]) and com<=2*len(supp(view[v,s],view[v,s],C))]
            if half:
                X=[C for C in half if all(le(D,C) for D in half)][0]
                if all(chain(X,Y) for i in range(g-1,s) for Y in held(v,i,s+1)): new[v,s]=X
            if all(chain(res[v,s],X) for X in locked(v,s+1)): conf.append((s,v,res[v,s]))
        fast.update(new)
    return conf
def show(name,conf,T):
    late=[x for x in conf if x[0]>=T-8]
    print(name,'conflict in the last 8 slots:',{x[2] for x in late}>={'A','B'},sorted(late)[:8])
T=400
# 1. everybody awake; committee of 4: a, b, one faulty o, one that never votes
first={'a':('A',{('a','A'),('o','A')}),'b':('B',{('b','B'),('o','B')})}
for c in (2,3,4):
  for gu in (False,True):
    conf=run(lambda s:'ab',lambda s:'o',lambda s:'ab',lambda s:'AB'[s%2],first,4,4,c,gu,T,2)
    show(f'awake c={c} giveup={gu}',conf,T)
# 2. sleepers; committee of 6: a a' b b', o, one that never votes. slot 2 mod 4: A camp writes; 0 mod 4: B camp
A=['a1','a2'];Bc=['b1','b2']
f2={v:('A',{('a1','A'),('a2','A'),('o','A')}) for v in A}|{v:('B',{('b1','B'),('b2','B'),('o','B')}) for v in Bc}
voters=lambda s: A+Bc if s==1 else (A if s%4 in(2,3) else Bc)
aw=lambda s: A+Bc if s==1 else {0:Bc,1:A,2:A,3:Bc}[s%4]
for c in (2,3,4,5):
    conf=run(voters,lambda s:['o'],aw,lambda s:{2:'A',0:'B'}.get(s%4),f2,6,5,c,True,T,2)
    show(f'sleepers c={c} giveup=True',conf,T)
