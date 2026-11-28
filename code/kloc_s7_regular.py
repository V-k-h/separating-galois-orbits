"""K_c versus K_loc: S_7 in its regular action, dessins with local classes (6.1, 6.1, 7).
K_loc = 1 but K_c = M; the K_loc-invariant splits the 38 dessins 23/15 in both double covers (python3 kloc_s7_regular.py).
"""
# S_7 regular, local classes (6.1, 6.1, 7); count generating triples by the
# lifting value in 2.S_7^+ and 2.S_7^-, with the same lifted class over 6.1 at 0 and 1 and the order-7 lift at infinity.
import itertools, numpy as np
n = 7
X = np.array([[0,1],[1,0]],complex); Y = np.array([[0,-1j],[1j,0]],complex); Z = np.diag([1,-1]).astype(complex); I2 = np.eye(2)
def kron(ms):
    out = np.eye(1)
    for m in ms: out = np.kron(out, m)
    return out
G = []
for k in range(4):
    for P in (X, Y): G.append(kron([Z]*k + [P] + [I2]*(3-k)))
G = G[:n]
def comp(s, t): return tuple(s[t[x]] for x in range(n))      # s o t
def inv(s):
    o=[0]*n
    for x in range(n): o[s[x]]=x
    return tuple(o)
def trans(s):
    p=list(s); out=[]
    for i in range(n):
        if p[i]!=i:
            j=p[i]; out.append((i,j)); p=[j if v==i else (i if v==j else v) for v in p]
    return out
def lift(s, eps):
    M = np.eye(16, dtype=complex)
    for i,j in trans(s):
        t = (G[i]-G[j])/np.sqrt(2)
        M = M @ (t if eps==1 else 1j*t)
    return M
def cycles(s):
    seen=set(); out=[]
    for x in range(n):
        if x not in seen:
            c=[];y=x
            while y not in seen: seen.add(y); c.append(y); y=s[y]
            out.append(c)
    return out
def ctype(s): return tuple(sorted(len(c) for c in cycles(s)))
def conjugator(r, s):
    cr=sorted(cycles(r),key=len,reverse=True); cs=sorted(cycles(s),key=len,reverse=True); g=[None]*n
    for a,b in zip(cr,cs):
        for x,y in zip(a,b): g[x]=y
    return tuple(g)
def generates(a, b):
    # closure of <a,b> size
    seen={tuple(range(n))}; frontier=[tuple(range(n))]
    while frontier:
        new=[]
        for g in frontier:
            for h in (a,b):
                k=comp(g,h)
                if k not in seen: seen.add(k); new.append(k)
        frontier=new
        if len(seen)>2520: return True
    return len(seen)==5040
def sgn_mat(P):
    if np.allclose(P, np.eye(16)): return 1
    if np.allclose(P, -np.eye(16)): return -1
    raise ValueError
sinf = tuple([1,2,3,4,5,6,0])          # a 7-cycle (x -> x+1)
t61 = (1,6)  # cycle type of 6.1 sorted
perms = [p for p in itertools.permutations(range(n)) if ctype(p)==t61]
triples=[]
for s0 in perms:
    s1 = inv(comp(s0, sinf))           # s0 o s1 o sinf = id  =>  s1 = (sinf o ... ) ; use left-composition product s0 s1 sinf = 1
    s1 = comp(inv(s0), inv(sinf))
    assert comp(comp(s0,s1),sinf)==tuple(range(n))
    if ctype(s1)==t61 and generates(s0,s1):
        triples.append((s0,s1))
print("generating triples with this s_inf:", len(triples), "-> dessins", len(triples)/7)
ref = triples[0][0]
for eps in (1,-1):
    Lref = lift(ref, eps)
    Linf = lift(sinf, eps)
    if sgn_mat(np.linalg.matrix_power(Linf,7)) == -1: Linf = -Linf
    cnt={1:0,-1:0}
    for s0,s1 in triples:
        L=[]
        for s in (s0,s1):
            g=conjugator(ref,s); Lg=lift(g,eps); L.append(Lg@Lref@np.linalg.inv(Lg))
        cnt[sgn_mat(L[0]@L[1]@Linf)]+=1
    print("2.S_7^%s: value 1 on %d triples (%g dessins), value z on %d (%g dessins)" % ("+" if eps==1 else "-", cnt[1], cnt[1]/7, cnt[-1], cnt[-1]/7))
