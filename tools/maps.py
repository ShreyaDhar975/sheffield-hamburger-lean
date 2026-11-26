import itertools, sys
from collections import defaultdict

def cycles(f, D):
    seen=set(); c=0
    for d in D:
        if d in seen: continue
        c+=1; x=d
        while x not in seen:
            seen.add(x); x=f[x]
    return c

def comps(D, rels):
    par={d:d for d in D}
    def find(x):
        while par[x]!=x:
            par[x]=par[par[x]]; x=par[x]
        return x
    for a,b in rels:
        par[find(a)]=find(b)
    return len({find(d) for d in D})

def planar(sig, al, D):
    n=len(D)//2
    if comps(D,[(d,sig[d]) for d in D]+[(d,al[d]) for d in D])!=1: return False
    phi={d:sig[al[d]] for d in D}
    return cycles(sig,D)-n+cycles(phi,D)==2

def canon(sig, al, r, T, D):
    # canonical relabeling via BFS from root
    lab={r:0}; order=[r]; i=0
    while i<len(order):
        d=order[i]; i+=1
        for e in (sig[d], al[d]):
            if e not in lab:
                lab[e]=len(order); order.append(e)
    return (tuple(lab[sig[d]] for d in order), tuple(lab[al[d]] for d in order), tuple(d in T for d in order))

def tour(sig, al, T):
    return {d: sig[al[d]] if d in T else sig[d] for d in sig}

def mullin(sig, al, r, T, N):
    t=tour(sig,al,T); ds=[]; x=r
    for i in range(N):
        ds.append(x); x=t[x]
    w=[]
    for i,d in enumerate(ds):
        first = al[d] not in ds[:i]
        if d in T: w.append('H' if first else 'h')
        else: w.append('C' if first else 'c')
    return ''.join(w), ds

def matchrun(w):
    stack=[]; pairs=[]; orders=[]
    for j,s in enumerate(w):
        if s in 'CH': stack.append((j,s))
        else:
            want = {'c':'C','h':'H','F':None}[s]
            k=None
            for idx in range(len(stack)-1,-1,-1):
                if want is None or stack[idx][1]==want: k=idx; break
            if k is None: orders.append(j)
            else:
                pairs.append((stack[k][0],j)); del stack[k]
    return pairs, orders, stack

def reduces_empty(w):
    p,o,s=matchrun(w); return not o and not s

def resolve(w):
    p,_,_=matchrun(w); m={j:i for i,j in p}
    return ''.join(({'C':'c','H':'h'}[w[m[j]]] if (s=='F' and j in m) else s) for j,s in enumerate(w))

def spanning(sig, al, T, D):
    nv=cycles(sig,D)
    c=comps(D,[(d,sig[d]) for d in D]+[(d,al[d]) for d in T])
    return c==1 and len(T)//2+1==nv

def Qmap(sig, al, D, variant):
    QD=[('l',d) for d in D]+[('r',d) for d in D]
    s={}
    for d in D:
        s[('l',d)]=('l',sig[d])
        if variant==0: s[('r',d)]=('r',al[sig[d]])
        else:
            sinv={v:k for k,v in sig.items()}
            s[('r',d)]=('r',sinv[al[d]])
    a={('l',d):('r',d) for d in D}; a.update({('r',d):('l',d) for d in D})
    return s,a,QD

for n in range(1,int(sys.argv[1])+1):
    N=2*n; D=list(range(N))
    al={d: d^1 for d in D}
    maps=set(); pairsT={}; pairsAll={}
    qok=[True,True]
    for perm in itertools.permutations(D):
        sig=dict(zip(D,perm))
        if not planar(sig,al,D): continue
        for variant in (0,1):
            s,a,QD=Qmap(sig,al,D,variant)
            phiq={d:s[a[d]] for d in QD}
            # faces of degree 4
            okdeg=all(phiq[phiq[phiq[phiq[d]]]]==d and phiq[d]!=d and phiq[phiq[d]]!=d for d in QD)
            if not (planar(s,a,QD) and okdeg): qok[variant]=False
        edges=[(2*k,2*k+1) for k in range(n)]
        for r in D:
            for mask in range(2**n):
                T=set()
                for k in range(n):
                    if mask>>k&1: T|={2*k,2*k+1}
                key=canon(sig,al,r,T,D)
                if spanning(sig,al,T,D):
                    w,ds=mullin(sig,al,r,T,N)
                    pairsT.setdefault(key,set()).add(w)
                pairsAll.setdefault(key,(sig,r,frozenset(T)))
    words=set()
    for k,ws in pairsT.items():
        assert len(ws)==1
        words|=ws
    assert len(words)==len(pairsT), (len(words),len(pairsT))
    allw={''.join(w) for w in itertools.product('CHch',repeat=N) if reduces_empty(w)}
    print(n,'tree-rooted classes',len(pairsT),'words',len(allw), words==allw, 'Q ok variants', qok)
    # check tour single cycle
    # generalized: tree map lookup by (word)-> class
    byword={}
    for k,ws in pairsT.items(): byword[next(iter(ws))]=k
    # encode relation
    enc=defaultdict(set)
    allW=[''.join(w) for w in itertools.product('CHchF',repeat=N) if reduces_empty(w)]
    tabfail=0; tabpaper=0
    for k,(sig,r,T) in pairsAll.items():
        nv=cycles(sig,D)
        for w in allW:
            for Tt in [set().union(*[{2*j,2*j+1} for j in range(n) if m>>j&1]) if m else set() for m in range(2**n)]:
                if not spanning(sig,al,Tt,D): continue
                if mullin(sig,al,r,Tt,N)[0]!=resolve(w): continue
                _,ds=mullin(sig,al,r,Tt,N)
                fl=set()
                for j,s_ in enumerate(w):
                    if s_=='F': fl|={ds[j],al[ds[j]]}
                Tn=set(Tt)^fl
                if Tn!=set(T): continue
                enc[k].add(w)
                # table
                p,_,_=matchrun(w)
                mc=lambda a,b: sum(1 for i,j in p if w[i]==a and w[j]==b)
                t=tour(sig,al,T); loops=cycles(t,D)
                compT=comps(D,[(d,sig[d]) for d in D]+[(d,al[d]) for d in T])
                phi={d:sig[al[d]] for d in D}
                compTd=comps(D,[(d,phi[d]) for d in D]+[(d,al[d]) for d in D if d not in T])
                ok = (len(Tt)//2==w.count('H') and (N-len(Tt))//2==w.count('C') and loops==1+w.count('F')
                      and compT==1+mc('H','F') and compTd==1+mc('C','F')
                      and len(T)//2==mc('H','h')+mc('C','F') and (N-len(T))//2==mc('C','c')+mc('H','F'))
                okp = compT==1+mc('C','F') and compTd==1+mc('H','F')
                if not ok: tabfail+=1
                if not okp: tabpaper+=1
    ws=set()
    good=all(len(v)==1 for v in enc.values()) and len(enc)==len(pairsAll)
    for v in enc.values(): ws|=v
    print(' general classes',len(pairsAll),'words',len(allW),'encode-unique',good,'bij',len(ws)==len(allW)==len(enc),'corrected-table fails',tabfail,'paper-table fails',tabpaper)
