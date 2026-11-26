import itertools, sys
exec(open('maps.py').read().split("for n in range(1,int(sys.argv[1])+1):")[0])
def check(n):
    N=2*n; D=list(range(N)); al={d:d^1 for d in D}
    bad=0; tot=0
    for perm in itertools.permutations(D):
        sig=dict(zip(D,perm))
        if not planar(sig,al,D): continue
        subsets=[set().union(*[{2*j,2*j+1} for j in range(n) if m>>j&1]) if m else set() for m in range(2**n)]
        trees=[Tt for Tt in subsets if spanning(sig,al,Tt,D)]
        for r in D:
            for T in subsets:
                t=tour(sig,al,T)
                # L0 and dist
                L0=[r]; x=t[r]
                while x!=r: L0.append(x); x=t[x]
                dist={y:i for i,y in enumerate(L0)}
                cands=[y for y in L0 if al[y] not in dist]
                xstar=max(cands,key=lambda y:dist[y]) if cands else None
                # find encodings: Tt and admissible flips
                encs=[]
                for Tt in trees:
                    w,ds=mullin(sig,al,r,Tt,N)
                    pos={d:i for i,d in enumerate(ds)}
                    p={i:pos[al[ds[i]]] for i in range(N)}
                    Phi=[e for e in range(n) if ((2*e in T)!=(2*e in Tt))]
                    ok=True; J=[]
                    for e in Phi:
                        i,j=sorted((pos[2*e],pos[2*e+1]))
                        if any(p[k]>j for k in range(i+1,j)): ok=False
                        J.append((i,j))
                    if ok: encs.append((Tt,J,ds))
                tot+=1
                if len(encs)!=1: bad+=1; continue
                Tt,J,ds=encs[0]
                if J:
                    i,j=max(J,key=lambda q:q[1])
                    if ds[i]!=xstar: bad+=1
                else:
                    if xstar is not None: bad+=1
    print(n,'cases',tot,'bad',bad)
for n in range(1,int(sys.argv[1])+1): check(n)
