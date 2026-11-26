import re,sys,glob
def thms(path):
    s=open(path).read()
    out={}
    for m in re.finditer(r'(?m)^(?:theorem|lemma)\s+(\S+)(.*?):=',s,re.S):
        out[m.group(1)]=re.sub(r'\s+',' ',m.group(2)).strip()
    return out
st=thms('SheffieldHamburger/Statements.lean'); st.update(thms('SheffieldHamburger/Statements2.lean'))
tot=0;bad=[]
for f in sorted(glob.glob('SheffieldHamburger/Proofs/*.lean')):
    for n,t in thms(f).items():
        if n in st:
            tot+=1
            if st[n]!=t: bad.append((f.split('/')[-1],n))
print('matched names:',tot,'mismatched:',bad)
