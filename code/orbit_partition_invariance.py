"""Regression checks for orbit_partition_exact.py: each invariant is unchanged under a source coordinate change
(genus 0, 2: x -> (2x+3)/(x+2); genus 1: a long Weierstrass change), on every stored model; and the peripheral
words of the extra degree-4 recursion. Run after orbit_partition_exact.py."""
import orbit_partition_exact as o
from sage.all import PolynomialRing,QQ
from monodromy import reduce_word
from perm import mul,cycles
census=o.json.loads((o.REPO/'data/census.json').read_text())
db={r['name']:r for r in o.json.loads((o.REPO/'data/belyidb_orbits.json').read_text())}
known={r['name'] for r in census}
for result in o.json.loads((o.ROOT/'orbit_results.json').read_text()):
    for m in result['auxiliary_maps']:
        if m['source_passport'] not in known:
            census.append(db[m['source_passport']]);known.add(m['source_passport'])
counts={0:0,1:0,2:0}
for row in census:
    name,g=row['name'],row['genus'];seen=set()
    recs=o.raw_maps(name) if g==0 else o.curve_maps(name,g)
    for rec in recs:
        key=o.normalized_key(rec,g)
        if key in seen:continue
        seen.add(key)
        if g==0:
            K,b=o.sage_map(rec);x=b.parent().gen();b2=b((2*x+3)/(x+2))
            va,ea=o.rational_analysis(K,b);vb,eb=o.rational_analysis(K,b2)
            assert va==vb,(name,rec['index'],'PGL2 invariance')
        elif g==1:
            data=o.normal_form(*o.curve_data(*rec));K=data[0]
            P,h,f,A,B,Q=o.univariate(data);x=P.gen();u=K(2);r=K(3);s=K(5);t=K(7)
            xx=u*u*x+r;yy=s*x+t
            hn=(2*yy+h(xx))/u**3
            fn=(f(xx)-yy*yy-h(xx)*yy)/u**6
            aa=[hn[1],fn[2],hn[0],fn[1],fn[0]]
            # Use original multivariate ring solely for safe symbolic substitution.
            R=data[1];X,Y,T=R.gens()
            poly=lambda p:sum(c*X**i for i,c in enumerate(p.list()))
            beta=(poly(A(xx))*(u**3*Y+poly(yy))+poly(B(xx)))/poly(Q(xx))
            change=lambda st:st.replace('nu','nu1')
            new=(1,rec[1],('ainvs',','.join(change(str(a)) for a in aa)),change(str(beta)))
            before=o.curve_analysis(rec,1,row['degree']);after=o.curve_analysis(new,1,row['degree'])
            assert before['invariant_minpolys']==after['invariant_minpolys'],(name,rec[0],'long Weierstrass covariance')
        else:
            from sage.schemes.hyperelliptic_curves.invariants import igusa_clebsch_invariants
            data=o.normal_form(*o.curve_data(*rec));K=data[0];P,h,f,A,B,Q=o.univariate(data);x=P.gen()
            F=f+h*h/4
            FF=sum(F[i]*(2*x+3)**i*(x+2)**(6-i) for i in range(F.degree()+1))
            J=igusa_clebsch_invariants(F);JJ=igusa_clebsch_invariants(FF)
            assert o.weighted([(str(w),a,w) for w,a in zip([2,4,6,10],J)])==o.weighted([(str(w),a,w) for w,a in zip([2,4,6,10],JJ)])
            for rat in [P.fraction_field()((2*B-A*h)/Q),P.fraction_field()((B*B-h*A*B-f*A*A)/(Q*Q))]:
                xx=rat.parent().gen()
                assert o.rational_analysis(K,rat)[0]==o.rational_analysis(K,rat((2*xx+3)/(xx+2)))[0]
        counts[g]+=1
    print(name,'coordinate checks passed',flush=True)

R=[[[2,0,3,1],[[],[],[],[]]],[[1,0,3,2],[[-2],[2],[1],[-1]]]]
p,q=R[0][0],R[1][0]
def cyclic(w):
    w=reduce_word(w)
    while len(w)>1 and w[0]==-w[-1]:w=w[1:-1]
    return min((tuple(w[k:]+w[:k]) for k in range(len(w))),default=())
faces=[]
for color,perm in enumerate([p,q,mul(p,q)]):
    for cy in cycles(perm):
        w=[]
        for j in cy:w+=R[0][1][j] if color==0 else R[1][1][j] if color==1 else R[0][1][j]+R[1][1][p[j]]
        if color==2:w=[-a for a in w[::-1]]
        faces.append((color,len(cy),cyclic(w)))
assert all(not w for color,e,w in faces if color!=2)
assert sorted(w for color,e,w in faces if color==2)==sorted([(1,),(2,),(-2,-1)])
print('LIBRARY50_PERIPHERALS',faces)
print('ALL_COORDINATE_CHECKS',counts)
