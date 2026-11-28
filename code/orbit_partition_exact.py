#!/usr/bin/env python3
"""Orbit partition of the census without path tracking (sage -python orbit_partition_exact.py).

For each passport: Galois-invariant classes of dessins from the triples (refined passport, |Aut|, Moebius
stabiliser, cartographic orders, Wood fingerprints, joint lifting invariant); for each stored Belyi map an exact
invariant v of the Belyi pair (genus 0: coefficients in a canonical coordinate, or weight-zero ratios when only
two points are canonical; genus 1: j and weight-zero coefficient ratios when infinity is canonical; genus 2:
absolute Igusa-Clebsch ratios and the genus-0 invariants of beta + iota(beta), beta * iota(beta)), so that
[Q(v):Q] divides the orbit size, which divides [K:Q]; constraints from complex conjugation and exact real-circle
profiles (real_profiles.py); then every placement of the orbits of pairwise disjoint map families is enumerated,
and a passport is proved when every placement forces the database partition. No path tracking.
Writes data/orbit_partition_exact/{orbit_results.json, orbit_summary.tsv, evidence_manifest.json}.
"""
import os, sys, json, re, time, argparse, hashlib, signal
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd, lcm
HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
REPO = HERE.parent
ROOT = REPO / 'data' / 'orbit_partition_exact'
ROOT.mkdir(exist_ok=True)
sys.path.insert(0, str(HERE))
from sage.all import QQ, PolynomialRing, EllipticCurve, gcd as sgcd
from belyidb_maps import raw_maps, sage_map, path_of
from census_belyi_check import curve_maps, curve_data, normal_form, at_infinity, _nu
from belyidb import lmfdb_label
from census import convert
from invariants import is_real, aut, mobius_stab, _REC
# These degree-one recursions just permute the three peripheral classes.
# Populate explicitly so no repository cache miss can invoke a tracker or write.
for _name,(_a,_b) in {
    'id':([1],[2]), '1-z':([2],[1]), '1/z':([-2,-1],[2]),
    'z/(z-1)':([1],[-2,-1]), '1/(1-z)':([-2,-1],[1]),
    '(z-1)/z':([2],[-2,-1])}.items():
    _REC[_name]=[((0,),[_a]),((0,),[_b])]


def js(v):
    if isinstance(v, dict): return {str(k):js(x) for k,x in v.items()}
    if isinstance(v, (list, tuple)): return [js(x) for x in v]
    if isinstance(v, (str, bool, int, float)) or v is None: return v
    try: return int(v) if v in __import__('sage.all',fromlist=['ZZ']).ZZ else str(v)
    except Exception: return str(v)


def polynomial_key(v):
    return tuple(str(c) for c in v.minpoly().monic().list())


def invariant_data(K, vals):
    """An explicit primitive combination proves the degree of the joint field."""
    vals = {k: K(v) for k,v in vals.items()}
    sig = {k: polynomial_key(v) for k,v in vals.items()}
    deg = int(K.degree())
    best, witness = 1, None
    for k,v in vals.items():
        n = len(sig[k])-1
        if n > best: best,witness=n,k
    # In these data individual invariants usually suffice. Try small primitive sums.
    acc = K(0)
    if best < deg:
        for k,v in vals.items():
            for a in [1,2,3]:
                w = acc+a*v
                n = int(w.minpoly().degree())
                if n > best: best,witness=n,'primitive sum through '+k+' coefficient '+str(a)
                if n >= int(acc.minpoly().degree()): acc=w; break
            if best == deg: break
    return dict(lower_degree=best, definition_degree=deg, witness=witness,
                invariant_minpolys=sig, real_embeddings=int(K.signature()[0]) if K is not QQ else 1)


def weighted(vals):
    """Weight-zero monomials, with stable keys across models."""
    out = {}
    vals = [(str(k),v,int(w)) for k,v,w in vals]
    for k,v,w in vals:
        out['zero:'+k] = 0 if v == 0 else 1
        if w == 0: out['value:'+k]=v
    nz = [(k,v,w) for k,v,w in vals if v and w]
    # Every pair, not just a chosen pivot: covers vanishing strata uniformly.
    for (k,a,u),(j,b,v) in combinations(nz,2):
        h=gcd(abs(u),abs(v))
        out['ratio:'+k+':'+j] = a**(v//h)/b**(u//h)
    return out


def rational_analysis(K, beta, d=None):
    P=beta.numerator().parent(); x=P.gen()
    belyi = d is not None
    if d is None: d=max(beta.numerator().degree(),beta.denominator().degree())
    if d==0:return {}, {"profiles":[],"invariant_method":"constant function","canonical_labels":[]}
    N,D=beta.numerator(),beta.denominator()
    assert max(N.degree(),D.degree())==d
    profiles=[]; canonical=[]
    for color,F in enumerate([N,N-D,D]):
        fac=list(F.factor()); prof=[]; points=defaultdict(list)
        for q,e in fac:
            prof += [int(e)]*int(q.degree())
            if q.degree()==1: points[int(e)].append(-q[0]/q[1])
        if F.degree()<d:
            e=d-int(F.degree());prof.append(e);points[e].append(None)
        profiles.append(sorted(prof,reverse=True))
        for e in sorted(set(prof),reverse=True):
            if prof.count(e)==1:
                assert len(points[e])==1
                canonical.append((color,e,points[e][0]))
    if belyi: assert sum(map(len,profiles))==d+2
    vals={}; method='no two canonical points'
    if len(canonical)>=2:
        a,b=[p[2] for p in canonical[:2]]
        # x=(u*t+v)/(w*t+z), sending t=0 to a and t=infinity to b.
        if a is None: u,v,w,z= b,1,1,0
        elif b is None: u,v,w,z=1,a,0,1
        else: u,v,w,z=b,a,1,1
        u,v,w,z=map(K,(u,v,w,z))
        if len(canonical)>=3:
            c=canonical[2][2]
            scale= -z/w if c is None else (v-c*z)/(c*w-u)
            u*=scale;w*=scale
        def subst(F):
            return sum(F[i]*(u*x+v)**i*(w*x+z)**(d-i) for i in range(F.degree()+1))
        g=beta.parent()(subst(N)/subst(D)); A,B=g.numerator(),g.denominator()
        lc=B.leading_coefficient(); A/=lc;B/=lc
        if len(canonical)>=3:
            vals={f'{tag}:{i}':F[i] for tag,F in [('N',A),('D',B)] for i in range(d+1)}
            method='three canonical special points'
        else:
            vals=weighted([(f'{tag}:{i}',F[i],i-B.degree()) for tag,F in [('N',A),('D',B)] for i in range(d+1)])
            method='two canonical points; scaling invariants'
    return vals,dict(profiles=profiles, invariant_method=method, canonical_labels=[p[:2] for p in canonical[:3]])


def genus0_analysis(rec,d):
    K,beta=sage_map(rec)
    vals,extra=rational_analysis(K,beta,d)
    return dict(invariant_data(K,vals),**extra)


def univariate(data):
    K,R,gens,h,f,N,D=data; x,y,t=gens
    P=PolynomialRing(K,'X')
    def conv(F):
        assert F.degree(y)<=0 and F.degree(t)<=0
        return P([F.coefficient({x:i}).constant_coefficient() for i in range(max(0,F.degree(x))+1)])
    return P,conv(h),conv(f),conv(N.coefficient({y:1})),conv(N.coefficient({y:0})),conv(D)


def local_orders(data, only_zero=False):
    """All orders of beta and beta-1, counted geometrically, by norm valuations."""
    P,h,f,A,B,Q=univariate(data); x=P.gen(); disc=h*h+4*f
    assert sgcd(disc,disc.derivative()).degree()==0
    out=[]
    for v in [0,1]:
        C=B-v*Q; norm=C*C-h*A*C-f*A*A
        assert norm
        if only_zero: factors=[x]
        else: factors=list(set(q.monic() for q,e in (norm*Q).factor()))
        orders=[]
        for q in factors:
            def val(F): return int(F.valuation(q)) if F else 10**6
            n,a,c,z=val(norm),val(A),val(C),val(Q)
            if val(disc)>0:
                orders += [n-2*z]*int(q.degree())
            else:
                m=min(a,c)
                orders += [m-z,n-m-z]*int(q.degree())
        out.append(orders)
    return out


def curve_analysis(rec,genus,d):
    data=normal_form(*curve_data(*rec))
    atinf=normal_form(*at_infinity(*data,genus))
    finite=local_orders(data); infinity=local_orders(atinf,True)
    orders=[a+b for a,b in zip(finite,infinity)]
    profiles=[sorted([e for e in orders[0] if e>0],reverse=True),
              sorted([e for e in orders[1] if e>0],reverse=True),
              sorted([-e for e in orders[0] if e<0],reverse=True)]
    assert all(sum(p)==d for p in profiles),(profiles,d)
    assert sorted(e for e in orders[0] if e<0)==sorted(e for e in orders[1] if e<0)
    assert sum(map(len,profiles))==d+2-2*genus
    K=data[0];P,h,f,A,B,Q=univariate(data);x=P.gen(); vals={}
    method=[]
    if genus==1:
        ff=f+h*h/4
        assert ff.degree()==3 and ff[3]==1
        shift=ff[2]/3
        short=ff(x-shift)
        E=EllipticCurve(K,[short[1],short[0]])
        vals['j']=E.j_invariant();method.append('j')
        # Coefficient invariants require infinity to be a canonical marked point.
        assert len(infinity[0])==1
        ord0,ord1=infinity[0][0],infinity[1][0]
        target,e=(0,ord0) if ord0>0 else ((2,-ord0) if ord0<0 else (1,ord1))
        if e>0 and profiles[target].count(e)==1:
            aa=P(A(x-shift));bb=P((B-A*h/2)(x-shift));qq=P(Q(x-shift))
            F=P.fraction_field();aa=F(aa/qq);bb=F(bb/qq)
            wvals=[('curveA',short[1],-4),('curveB',short[0],-6)]
            # Laurent series at infinity; coefficients transform with their pole weights.
            from sage.all import LaurentSeriesRing
            L=LaurentSeriesRing(K,'s',default_prec=6);s=L.gen()
            for tag,rat,offset in [('Ay',aa,3),('B',bb,0)]:
                if not rat: continue
                power=int(rat.numerator().degree()-rat.denominator().degree())
                def rev(F): return L(list(reversed(F.list())))
                series=rev(rat.numerator())/rev(rat.denominator())
                for j in range(4):
                    wvals.append((tag+':'+str(power-j),series[j],2*(power-j)+offset))
            vals.update({f'marked:{target}:{e}:'+k:v for k,v in weighted(wvals).items()})
            method.append('canonical infinity; short-Weierstrass weights')
    else:
        from sage.schemes.hyperelliptic_curves.invariants import igusa_clebsch_invariants
        J=igusa_clebsch_invariants(f+h*h/4)
        vals.update(weighted([(f'I{w}',a,w) for a,w in zip(J,[2,4,6,10])]))
        method.append('absolute Igusa-Clebsch ratios')
        F=P.fraction_field()
        for tag,rat in [('hyperelliptic_trace',F((2*B-A*h)/Q)),('hyperelliptic_norm',F((B*B-h*A*B-f*A*A)/(Q*Q)))]:
            vv,info=rational_analysis(K,rat)
            vals.update({tag+':'+key:value for key,value in vv.items()})
            method.append(tag+': '+info['invariant_method'])
    ans=invariant_data(K,vals)
    ans.update(profiles=profiles,infinity_orders=infinity,invariant_method='; '.join(method))
    return ans


def normalized_key(rec,g):
    if g==0: return (str(rec['field']),_nu(rec['expr'],rec['index']))
    k,fc,cv,ex=rec
    return (str(fc),cv[0],_nu(cv[1],k),_nu(ex,k))


def classes(row,lift,extra=None):
    """No block-orbit labels (which would be circular). W uses its exact partition."""
    n=len(row['orbit_sizes']); W={i:k for k,c in enumerate(row['combos']['W']['partition']) for i in c}
    assert all(row['constant'][key]['constant'] for key in ['refined','aut','mobius','cart','wood'])
    bags=defaultdict(list)
    for i in range(n):
        key=(row['refined'][i],row['aut'][i],tuple(row['mobius'][i]),tuple(row['cart_orders'][i]),W[i])
        if extra is not None:key+=(extra[i],)
        if lift and lift.get('constant_on_orbits'):
            key+=(json.dumps(lift['joint'][i]),)
        bags[key].append(i)
    return [dict(blocks=b,size=sum(row['orbit_sizes'][i] for i in b),real=sum(row['real_counts'][i] for i in b)) for b in bags.values()]


def disjoint(a,b):
    A=a['invariant_minpolys'];B=b['invariant_minpolys']
    return next((k for k in A.keys() & B.keys() if A[k]!=B[k]),None)


def mirror_units(row, db):
    from perm import canonical, inv
    byform={}; blocks=[]; pairs=[]; n=0
    for orb in db['orbits']:
        block=[]
        for t in orb:
            D=convert(t);byform[canonical(D)[0]]=n;pairs.append(D);block.append(n);n+=1
        blocks.append(frozenset(block))
    mirror=[byform[canonical((inv(D[0]),inv(D[1])))[0]] for D in pairs]
    units=[]
    for i,j in enumerate(mirror):
        assert mirror[j]==i
        if i<=j:units.append(frozenset([i,j]))
    return blocks,units


def outsiders(row,db,expected):
    from census_completeness import enumerate_all
    from perm import canonical
    path=ROOT/'outside_analysis.json'
    cache=json.loads(path.read_text()) if path.exists() else {}
    name=row['name']
    if name not in cache:
        known={canonical(convert(t))[0] for orb in db['orbits'] for t in orb}
        allf=enumerate_all(row['degree'],*map(tuple,expected))
        extra=[D for k,D in allf.items() if k not in known]
        cache[name]=dict(size=len(extra),real=sum(is_real(D) for D in extra))
        path.write_text(json.dumps(cache,indent=2))
    return cache[name]


def close(row, cls, maps, outside, db):
    blocks,units=mirror_units(row,db)
    elementary=all(len(c['blocks'])==1 and (c['size']==1 or c['size']==2 and c['real']==0) for c in cls)
    if elementary: return 'proved','invariant classes: singletons or nonreal pairs',{}
    if any(not m['ramification_matches'] for m in maps):
        return 'not closed','one or more exact ramification analyses failed',{}
    # Choose a pairwise disjoint subcollection; unused models require no unproved identification.
    candidates=[]
    for count in range(1,len(maps)+1):
        for ix in combinations(range(len(maps)),count):
            if all(disjoint(maps[i],maps[j]) for i,j in combinations(ix,2)):
                candidates.append(ix)
    candidates.sort(key=lambda ix:sum(maps[i]['lower_degree'] for i in ix),reverse=True)
    targets=set(blocks)
    classsets=[frozenset().union(*(blocks[i] for i in c['blocks'])) for c in cls]
    possibilities={};too_many=False
    for i,m in enumerate(maps):
        lower,upper=m['lower_degree'],m['definition_degree']
        opts=[]
        for size in range(lower,upper+1,lower):
            if upper%size:continue
            realnums=[m['real_embeddings']] if size==upper else range(size%2,size+1,2)
            for nr in realnums:
                if nr>size or (size-nr)%2:continue
                if m['real_embeddings']>0 and nr==0:continue
                np=(size-nr)//2
                for j,C in enumerate(classsets):
                    rs=[u for u in units if len(u)==1 and u<=C]
                    ps=[u for u in units if len(u)==2 and u<=C]
                    if nr>len(rs) or np>len(ps):continue
                    from math import comb
                    if comb(len(rs),nr)*comb(len(ps),np)>10000:
                        too_many=True;continue
                    for rr in combinations(rs,nr):
                        for pp in combinations(ps,np):
                            S=frozenset().union(*rr,*pp)
                            if 'real_matches' in m and any(not (set(matches)&S) for matches in m['real_matches']):continue
                            opts.append((S,0,0,j,size,nr))
                if size<=outside['size'] and nr<=outside['real'] and size-nr<=outside['size']-outside['real'] and m.get('real_outside_possible',True):
                    opts.append((frozenset(),size,nr,-1,size,nr))
        possibilities[i]=opts
    if too_many:return 'not closed','subset enumeration safety cap; finer triple invariants required',{}
    best_detail={}
    for ix in candidates:
        states=0;valid=0;bad=None;example=None;used_outside=False;outside_families=set()
        def visit(k,used,on,orr,placed):
            nonlocal states,valid,bad,example,used_outside
            states+=1
            if bad is not None or states>200000:return
            if k==len(ix):
                valid+=1
                if example is None:example=placed[:]
                rest=[C-used for C in classsets]
                # Every uncovered class must be intrinsically one orbit, or empty.
                remainder_ok=all(not S or (S in targets and (len(S)==1 or len(S)==2 and S in units)) for S in rest)
                placed_ok=all(not S or S in targets for S,o,r,j,size,nr in placed)
                if not (remainder_ok and placed_ok):bad=placed[:]
                used_outside |= on>0
                outside_families.update(i for i,opt in zip(ix,placed) if opt[1]>0)
                return
            for opt in possibilities[ix[k]]:
                S,o,r,j,size,nr=opt
                if S & used or on+o>outside['size'] or orr+r>outside['real'] or on+o-orr-r>outside['size']-outside['real']:continue
                visit(k+1,used|S,on+o,orr+r,placed+[opt])
        visit(0,frozenset(),0,0,[])
        def display(pl):
            return [dict(family=i,vertices=sorted(opt[0]),outside=opt[1]>0,size=opt[4],real=opt[5]) for i,opt in zip(ix,pl or [])]
        detail=dict(witness_families=ix,states=states,valid_assignments_checked=valid,
                    one_assignment=display(example),counterexample_to_forcing=display(bad),outside=outside,
                    disjointness=[[i,j,disjoint(maps[i],maps[j])] for i,j in combinations(ix,2)],
                    families_ever_outside=sorted(outside_families))
        if not best_detail:best_detail=detail
        if valid and bad is None and states<=200000:
            return 'proved','exact invariant degrees, disjointness, exhaustive conjugation-stable subset counting',detail
    reason='triple-block placement or orbit-size ambiguity'
    if outside['size']:reason+='; competing monodromy groups retained as an outside class'
    return 'not closed',reason,best_detail


def add_real_profiles(row,db,records,maps):
    from real_profiles import map_profiles,elliptic_profiles,triple_profiles
    from census_completeness import enumerate_all
    from perm import canonical
    g=row['genus']
    forms=[triple_profiles(convert(t),g==1) for orb in db['orbits'] for t in orb]
    known={canonical(convert(t))[0] for orb in db['orbits'] for t in orb}
    expected=[tuple(sorted(p,reverse=True)) for p in lmfdb_label(row['name'])[1]]
    other=[triple_profiles(D,g==1) for k,D in enumerate_all(row['degree'],*expected).items() if k not in known]
    byindex={r['index'] if g==0 else r[0]:r for r in records}
    path=ROOT/'real_profile_cache.json';cache=json.loads(path.read_text()) if path.exists() else {}
    for m in maps:
        k=m['indices'][0];key=row['name']+':'+str(k)
        if key not in cache:
            pp=map_profiles(byindex[k]) if g==0 else elliptic_profiles(byindex[k])
            cache[key]=dict(real_matches=[[i for i,ss in enumerate(forms) if p in ss] for p in pp],
                real_outside_possible=all(any(p in ss for ss in other) for p in pp),
                real_circle_profiles=pp)
        m.update(cache[key])
    path.write_text(json.dumps(cache,indent=2))


def extra_library50(row,db):
    if row['name']!='7T7-[10,10,5]-52-52-511-g1':return None
    from monodromy import compose
    from invariants import group_fingerprint
    R=[[[2,0,3,1],[[],[],[],[]]],[[1,0,3,2],[[-2],[2],[1],[-1]]]]
    ans=[]
    for orb in db['orbits']:
        values=[group_fingerprint(compose(R,*convert(t))) for t in orb]
        assert len(set(values))==1
        ans.append(values[0])
    return ans


def auxiliary_maps(row,db,cache,timeout_seconds):
    out=[];g=row['genus'];expected=[sorted(p,reverse=True) for p in lmfdb_label(row['name'])[1]]
    for name,r in db.items():
        if name==row['name'] or r['genus']!=g:continue
        if [sorted(p,reverse=True) for p in lmfdb_label(name)[1]]!=expected:continue
        records=raw_maps(name) if g==0 else curve_maps(name,g)
        seen=set()
        for rec in records:
            key=normalized_key(rec,g)
            if key in seen:continue
            seen.add(key);k=rec['index'] if g==0 else rec[0];ck=name+':'+str(k)
            if ck not in cache:
                signal.alarm(timeout_seconds)
                try:cache[ck]=js(genus0_analysis(rec,row['degree']) if g==0 else curve_analysis(rec,g,row['degree']))
                except Exception as e:cache[ck]=dict(error=type(e).__name__+': '+str(e))
                finally:signal.alarm(0)
            m=dict(cache[ck],indices=[k],source_passport=name)
            m['ramification_matches']=m.get('profiles')==expected
            if m['ramification_matches']:out.append(m)
    return out


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--only',nargs='*');ap.add_argument('--refresh',action='store_true',help='recompute all exact caches (the default)');ap.add_argument('--reuse-cache',action='store_true',help='reuse locally generated caches; do not use after changing inputs or code');ap.add_argument('--timeout',type=int,default=90)
    args=ap.parse_args()
    if args.refresh or not args.reuse_cache:
        for filename in ['map_analysis.json','outside_analysis.json','real_profile_cache.json']:
            (ROOT/filename).unlink(missing_ok=True)
    census=json.loads((REPO/'data/census.json').read_text())
    complete={r['passport']:r for r in json.loads((REPO/'data/census_completeness.json').read_text())}
    lift={r['name']:r for r in json.loads((REPO/'data/lifting_joint.json').read_text())}
    triples={r['name']:r for r in json.loads((REPO/'data/belyidb_orbits.json').read_text())}
    cachepath=ROOT/'map_analysis.json';cache=json.loads(cachepath.read_text()) if cachepath.exists() and not args.refresh else {}
    out=[];start=time.monotonic()
    def timeout(*args): raise TimeoutError('per-model time limit')
    signal.signal(signal.SIGALRM,timeout)
    for row in census:
        name,g,d=row['name'],row['genus'],row['degree']
        if args.only and name not in args.only: continue
        co=complete[name];assert co['complete'] and co['distinct'] and co['disjoint']
        # Real counts, automorphisms and Mobius stabilisers recomputed from every triple.
        for i,orb in enumerate(triples[name]['orbits']):
            ds=[convert(t) for t in orb]
            assert len(ds)==row['orbit_sizes'][i]
            assert sum(is_real(D) for D in ds)==row['real_counts'][i]
            assert all(aut(D)==row['aut'][i] for D in ds)
            assert all(list(mobius_stab(D))==row['mobius'][i] for D in ds)
        records=raw_maps(name) if g==0 else curve_maps(name,g)
        groups={}
        for r in records: groups.setdefault(normalized_key(r,g),[]).append(r)
        maps=[]
        expected=[sorted(p,reverse=True) for p in lmfdb_label(name)[1]]
        for key,recs in groups.items():
            indices=[r['index'] if g==0 else r[0] for r in recs]
            ck=name+':'+str(indices[0]); rec=recs[0]
            if ck not in cache:
                signal.alarm(args.timeout);ts=time.monotonic()
                try: result=genus0_analysis(rec,d) if g==0 else curve_analysis(rec,g,d)
                except Exception as e: result={'error':type(e).__name__+': '+str(e)}
                finally:signal.alarm(0)
                result['seconds']=round(time.monotonic()-ts,3);cache[ck]=js(result)
                cachepath.write_text(json.dumps(cache,indent=2))
            result=dict(cache[ck],indices=indices,source_passport=name)
            result['ramification_matches']=result.get('profiles')==expected
            maps.append(result)
        extra=extra_library50(row,triples[name])
        cls=classes(row,lift.get(name),extra)
        outside=outsiders(row,triples[name],expected) if co['other_groups'] else dict(size=0,real=0)
        assert outside['size']==co['other_groups']
        status,reason,detail=close(row,cls,maps,outside,triples[name])
        if status!='proved' and g in (0,1):
            add_real_profiles(row,triples[name],records,maps)
            status,reason,detail=close(row,cls,maps,outside,triples[name])
            if status=='proved':reason+='; exact real-circle profiles'
        aux=[]
        if status!='proved' and co['other_groups']:
            aux=auxiliary_maps(row,triples,cache,args.timeout)
            cachepath.write_text(json.dumps(cache,indent=2))
            status,reason,detail=close(row,cls,maps+aux,outside,triples[name])
            if status=='proved':reason+='; additional maps with the same ramification profiles'
        result=dict(name=name,genus=g,status=status,argument=reason,classes=cls,
                    other_group_dessins=co['other_groups'],maps=maps,counting=detail,library50=extra,auxiliary_maps=aux)
        for i,m in enumerate(maps):
            lower,upper=m.get('lower_degree',1),m.get('definition_degree',0)
            outside_possible=any(upper%size==0 and size<=outside['size'] and
                (size!=upper or (m['real_embeddings']<=outside['real'] and size-m['real_embeddings']<=outside['size']-outside['real']))
                for size in range(lower,upper+1,lower))
            proved_membership=m['ramification_matches'] and (not outside_possible or not m.get('real_outside_possible',True))
            if status=='proved' and i in detail.get('witness_families',[]) and i not in detail.get('families_ever_outside',[]):proved_membership=True
            m['named_group_membership']='proved' if proved_membership else 'not separately closed; not assumed in partition proof'
        fixes={
          '7T6-[7,7,6]-7-7-322-g2':'Identify the rational dessin in the three-element totally real class, or separate database blocks 0 and 3 by a proved triple invariant.',
          '7T7-[6,6,5]-61-61-511-g1':'Separate the two cubic orbits (blocks 1 and 2) within the six-element class; their field degrees and disjointness are already proved.',
          '7T7-[7,4,10]-7-4111-52-g1':'Identify the two real dessins in the quadratic orbit, or separate the 6+2 blocks by a proved triple invariant.',
          '8T48-[7,4,4]-71-4211-44-g1':'Prove exact monodromy-group membership for both quartic map families; the competing group is 8T49.',
          '8T48-[7,7,3]-71-71-3311-g1':'Prove exact 8T48 membership of the quartic family; both nonreal two-element triple classes are already single orbits.',
          '8T50-[12,12,3]-431-431-3311-g0':'Identify the quadratic conjugate pair inside the seven-element class, or certify a triple invariant separating its 5+2 blocks.',
          '8T50-[8,4,6]-8-41111-62-g1':'Identify the nonreal conjugate pair belonging to the quartic family, or separate the 4+7 blocks by a proved triple invariant.'}
        result['would_close']=fixes.get(name,reason) if status!='proved' else None
        out.append(result)
        print(name,status,reason,'degrees',[(m.get('lower_degree'),m.get('definition_degree')) for m in maps],flush=True)
        (ROOT/'orbit_results.json').write_text(json.dumps(out,indent=2))
    summary={g:dict(proved=sum(r['status']=='proved' for r in out if r['genus']==g),total=sum(r['genus']==g for r in out)) for g in [0,1,2]}
    elapsed=round(time.monotonic()-start,2)
    print('SUMMARY',summary,'seconds',elapsed,flush=True)
    import csv
    with (ROOT/'orbit_summary.tsv').open('w') as stream:
        writer=csv.writer(stream,delimiter='\t')
        writer.writerow(['passport','genus','status','argument','database_orbit_sizes','invariant_class_blocks','other_group_dessins','would_close'])
        byname={r['name']:r for r in census}
        for r in out:writer.writerow([r['name'],r['genus'],r['status'],r['argument'],byname[r['name']]['orbit_sizes'],[c['blocks'] for c in r['classes']],r['other_group_dessins'],r['would_close']])
    files=[]
    files += [REPO/'data'/name for name in ['census.json','lifting_joint.json','census_completeness.json','belyidb_orbits.json']]
    files += sorted((REPO/'code').glob('*.py'))
    source_names={m['source_passport'] for r in out for m in r['maps']+r['auxiliary_maps']}
    files += [Path(path_of(name)) for name in sorted(source_names)]
    manifest=dict(summary=summary,seconds=elapsed,
        statement='Exact proof relative to the supplied completeness, refined/Wood and joint-lifting computations; no tracking used.',
        hashes={(str(p.relative_to(REPO)) if p.is_relative_to(REPO) else p.name):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    (ROOT/'evidence_manifest.json').write_text(json.dumps(manifest,indent=2))

if __name__=='__main__':main()
