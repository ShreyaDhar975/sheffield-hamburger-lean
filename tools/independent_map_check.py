# Independent brute-force check of the Section 4 definitions (DefsBlocksMaps.lean), transcribing the Lean defs literally.
import itertools, sys
from collections import Counter

def orbits(D, rel):  # rel: list of (a,b) pairs; number of classes of generated equivalence
    par={d:d for d in D}
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for a,b in rel: par[f(a)]=f(b)
    return len({f(d) for d in D})

def numV(D,s,a): return orbits(D,[(d,s[d]) for d in D])
def numF(D,s,a): return orbits(D,[(d,s[a[d]]) for d in D])
def numE(D,s,a): return orbits(D,[(d,a[d]) for d in D])
def isPlanar(D,s,a):
    if any(a[d]==d or a[a[d]]!=d for d in D): return False
    if orbits(D,[(d,s[d]) for d in D]+[(d,a[d]) for d in D])!=1: return False
    return numV(D,s,a)-numE(D,s,a)+numF(D,s,a)==2
def numComp(D,s,a,T): return orbits(D,[(d,s[d]) for d in D]+[(d,a[d]) for d in D if d in T])
def isST(D,s,a,T): return all(a[d] in T for d in T) and numComp(D,s,a,T)==1 and len(T)//2+1==numV(D,s,a)
def tour(D,s,a,T): return {d: s[a[d] if d in T else d] for d in D}
def numLoops(D,s,a,T):
    t=tour(D,s,a,T); return orbits(D,[(d,t[d]) for d in D])
def it(t,r,i):
    x=r
    for _ in range(i): x=t[x]
    return x
def mullin(D,s,a,r,T):
    t=tour(D,s,a,T); vis=[it(t,r,i) for i in range(len(D))]
    w=[]
    for i,d in enumerate(vis):
        first = a[d] not in vis[:i]
        w.append(('H' if first else 'h') if d in T else ('C' if first else 'c'))
    return ''.join(w), vis
def matchRun(w):
    orders=[]; stack=[]; pairs=[]
    for i,x in enumerate(w):
        if x in 'CH': stack.append((i,x)); continue
        fills=(lambda b: b=='C') if x=='c' else (lambda b: b=='H') if x=='h' else (lambda b: True)
        k=None
        for idx in range(len(stack)-1,-1,-1):
            if fills(stack[idx][1]): k=idx; break
        if k is None: orders.append((i,x))
        else: pairs.append((stack[k][0],i)); del stack[k]
    return orders,stack,pairs
def reduceEmpty(w):
    o,s,_=matchRun(w); return not o and not s
def resolve(w):
    _,_,pairs=matchRun(w); out=[]
    for j,x in enumerate(w):
        if x=='F':
            pr=[p for p in pairs if p[1]==j]
            out.append({'C':'c','H':'h'}[w[pr[0][0]]] if pr else 'F')
        else: out.append(x)
    return ''.join(out)
def matchCount(w,x,y):
    _,_,pairs=matchRun(w); return sum(1 for i,j in pairs if w[i]==x and w[j]==y)
def canon(D,s,a,r,T=frozenset()):
    lab={r:0}; order=[r]; i=0
    while i<len(order):
        d=order[i]; i+=1
        for e in (s[d],a[d]):
            if e not in lab: lab[e]=len(order); order.append(e)
    return (tuple(lab[s[d]] for d in order), tuple(lab[a[d]] for d in order), tuple(d in T for d in order))

N=int(sys.argv[1])
for n in range(1,N+1):
    D=list(range(2*n)); a={d:d^1 for d in D}
    rooted={}
    for perm in itertools.permutations(D):
        s=dict(zip(D,perm))
        if not isPlanar(D,s,a): continue
        # dual / quad checks
        sd={d:s[a[d]] for d in D}
        assert isPlanar(D,sd,a)
        QD=[('l',d) for d in D]+[('r',d) for d in D]
        sinv={v:k for k,v in s.items()}
        sq={}
        for d in D: sq[('l',d)]=('l',s[d]); sq[('r',d)]=('r',sinv[a[d]])
        aq={('l',d):('r',d) for d in D}; aq.update({('r',d):('l',d) for d in D})
        assert isPlanar(QD,sq,aq)
        for x in QD:
            y=x; per=0
            while True:
                y=sq[aq[y]]; per+=1
                if y==x: break
            assert per==4
        assert numF(QD,sq,aq)==numE(D,s,a) and numV(QD,sq,aq)==numV(D,s,a)+numF(D,s,a)
        for r in D:
            key=canon(D,s,a,r)
            if key not in rooted: rooted[key]=(s,r)
    edges=[frozenset({2*k,2*k+1}) for k in range(n)]
    subsets=[frozenset().union(*[edges[k] for k in range(n) if m>>k&1]) for m in range(2**n)]
    # Mullin
    mw={}
    for key,(s,r) in rooted.items():
        for T in subsets:
            if isST(D,s,a,T):
                w,vis=mullin(D,s,a,r,T)
                assert len(vis)==len(set(vis))==2*n and it(tour(D,s,a,T),r,2*n)==r
                assert reduceEmpty(w) and 'F' not in w
                # match_iff
                _,_,pairs=matchRun(w)
                P=set(pairs)
                for i in range(2*n):
                    for j in range(2*n):
                        assert ((i,j) in P) == (i<j and vis[j]==a[vis[i]])
                # dual spanning tree
                sd={d:s[a[d]] for d in D}
                assert isST(D,sd,a,frozenset(D)-T)
                mw.setdefault(w,[]).append(canon(D,s,a,r,T))
    allW4=[''.join(w) for w in itertools.product('CHch',repeat=2*n) if reduceEmpty(''.join(w))]
    mullin_ok = set(mw)==set(allW4) and all(len(v)==1 for v in mw.values())
    # generalized
    enc={}  # word -> list of class keys
    perclass=Counter(); stats_fail=Counter(); paper_fail=0; fk_fail=0
    for key,(s,r) in rooted.items():
        sd={d:s[a[d]] for d in D}
        for T in subsets:
            cnt=0
            for Tt in subsets:
                if not isST(D,s,a,Tt): continue
                mwt,vis=mullin(D,s,a,r,Tt)
                flipE=[e for e in edges if (e<=T)!=(e<=Tt)]
                w=list(mwt)
                for j in range(2*n):
                    if mwt[j] in 'ch' and any(vis[j] in e for e in flipE): w[j]='F'
                w=''.join(w)
                # EncodesVia check literally
                if not reduceEmpty(w) or resolve(w)!=mwt: continue
                fl=set()
                for j in range(len(w)):
                    if w[j]=='F': fl|={vis[j],a[vis[j]]}
                if not all((d in T)==((d in Tt)!=(d in fl)) for d in D): continue
                cnt+=1
                enc.setdefault(w,[]).append(canon(D,s,a,r,T))
                st={'H':len(Tt)//2==w.count('H'),'C':(2*n-len(Tt))//2==w.count('C'),
                    'loops':numLoops(D,s,a,T)==1+w.count('F'),
                    'compT':numComp(D,s,a,T)==1+matchCount(w,'H','F'),
                    'compTd':numComp(D,sd,a,frozenset(D)-T)==1+matchCount(w,'C','F'),
                    'eT':len(T)//2==matchCount(w,'H','h')+matchCount(w,'C','F'),
                    'eTd':(2*n-len(T))//2==matchCount(w,'C','c')+matchCount(w,'H','F')}
                for k,v in st.items():
                    if not v: stats_fail[k]+=1
                if not (numComp(D,s,a,T)==1+matchCount(w,'C','F') and numComp(D,sd,a,frozenset(D)-T)==1+matchCount(w,'H','F')): paper_fail+=1
            perclass[cnt]+=1
    allW=[''.join(w) for w in itertools.product('CHchF',repeat=2*n) if reduceEmpty(''.join(w))]
    gen_ok = set(enc)==set(allW) and all(len(v)==1 for v in enc.values())
    print(f"n={n}: rooted maps={len(rooted)}, mullin bijection={mullin_ok} ({len(mw)} vs {len(allW4)}), "
          f"#Tt per (M,r,T)={dict(perclass)}, gen bijection={gen_ok} ({len(enc)} words vs {len(allW)}), "
          f"corrected-table fails={dict(stats_fail)}, paper comp rows fail on {paper_fail} of {sum(perclass.values())}")
