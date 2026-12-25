"""merge the copies of one name whose modules became one file; a merged copy must have had equal axioms, or it is listed"""
import sys
a,b=sys.argv[1:]; n=0;un=[]
with open(b,'w') as o:
    for l in open(a):
        x=l.rstrip('\n').split('\t')
        if len(x)==9 and ';' in x[7] or (len(x)==9 and ':' in x[7]):
            d={}
            for e in x[7].split(';'):
                m,_,s=e.partition(':')
                if m in d:
                    n+=1
                    if d[m]!=s: un.append((x[0],m,d[m],s)); s=','.join(sorted((set(d[m].split(','))|set(s.split(',')))-{''}))
                d[m]=s
            x[7]=';'.join(f'{m}:{s}' for m,s in sorted(d.items())) if len(d)>1 else next(iter(d.values()))
        o.write('\t'.join(x)+'\n')
print('merged copies',n,'with different axioms',len(un)); print(un[:5])
