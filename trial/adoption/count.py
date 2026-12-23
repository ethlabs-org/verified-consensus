import re
p='trial/adoption/'
def decls(f):
    s=open(p+f).read(); L=s.split('\n'); out=[];cur=None
    st=re.compile(r'^(@\[[^\]]*\] )?(private )?(noncomputable )?(abbrev|def|theorem|structure) (\S+)')
    i=0
    idx=[k for k,l in enumerate(L) if st.match(l)]
    for a,k in enumerate(idx):
        # body end: until next blank-line followed by top-level
        e=k
        while e+1<len(L) and (L[e+1].startswith((' ','  ')) or (L[e+1]=='' and e+2<len(L) and L[e+2].startswith('  '))): e+=1
        b=k
        while b>0 and (L[b-1].startswith(('open Classical in','include','omit'))): b-=1
        # docstring
        if b>0 and L[b-1].rstrip().endswith('-/'):
            b-=1
            while not L[b].startswith('/--'): b-=1
        out.append((st.match(L[k]).group(5),e-k+1,e-b+1))
    return out
T=0
for f in ['Batch.lean','EpbsPart.lean','EpbsControl.lean','StockPart.lean','StockControl.lean']:
    d=decls(f); import sys
    if len(sys.argv)>1:
        for x in d: print('   ',x)
    print(f,'decl lines',sum(x[1] for x in d),'with docs',sum(x[2] for x in d)); 

