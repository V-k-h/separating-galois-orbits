"""Exact real-circle profiles. No numerical approximation or continuation."""
from itertools import product
from collections import defaultdict
from sage.all import AA, QQ, PolynomialRing
from perm import inv,mul,cycles
from belyidb_maps import sage_map

def canonical_circle(seq):
    seq=tuple(seq)
    if not seq:return ()
    return min(v[i:]+v[:i] for v in [seq,seq[::-1]] for i in range(len(v)))

def conjugacies(p,q,r,s):
    for root in range(len(p)):
        a={0:root};todo=[0];ok=True
        while todo and ok:
            j=todo.pop()
            for v,w in ((p[j],r[a[j]]),(q[j],s[a[j]])):
                if v in a:
                    if a[v]!=w:ok=False;break
                else:a[v]=w;todo.append(v)
        if ok and len(a)==len(p) and len(set(a.values()))==len(p):yield tuple(a[j] for j in range(len(p)))

def triple_profiles(D, components=False):
    p,q=D;ip,iq=inv(p),inv(q);fs=[];loc={}
    for color,perm in enumerate([p,q,mul(p,q)]):
        for cy in cycles(perm):
            for j in cy:loc[color,j]=len(fs)
            fs.append((color,len(cy)))
    out=set()
    for r in conjugacies(p,q,ip,iq):
        if any(r[r[j]]!=j for j in range(len(p))):continue
        edges=[]
        for j in range(len(p)):
            if r[j]==j:edges.append((loc[0,j],loc[1,j]))
            if r[j]==p[j]:edges.append((loc[0,j],loc[2,j]))
            if r[j]==iq[j]:edges.append((loc[1,j],loc[2,j]))
        adj=defaultdict(list)
        for k,(a,b) in enumerate(edges):adj[a].append((b,k));adj[b].append((a,k))
        if not adj:continue
        assert all(len(v)==2 for v in adj.values())
        circles=[];unvisited=set(adj)
        while unvisited:
            start=min(unvisited);cur,previous=adj[start][0];seq=[start]
            while cur!=start and len(seq)<=len(adj):
                seq.append(cur);cur,previous=next((v,e) for v,e in adj[cur] if e!=previous)
            assert len(seq)<=len(adj)
            unvisited.difference_update(seq)
            circles.append(canonical_circle([fs[v] for v in seq]))
        if components:out.add(tuple(sorted(circles)))
        elif len(circles)==1:out.add(circles[0])
    return out

def map_profiles(rec):
    K,beta=sage_map(rec);N,D=beta.numerator(),beta.denominator();d=max(N.degree(),D.degree())
    embs=[lambda x:AA(x)] if K is QQ else K.embeddings(AA)
    profiles=[]
    for emb in embs:
        P=PolynomialRing(AA,'x');points=[];infinity=[]
        for color,F in enumerate([N,N-D,D]):
            # Factor over K first; multiplicities need no absolute root computations.
            for fac,e in F.factor():
                poly=P([emb(c) for c in fac.list()])
                for root,m in poly.roots():
                    assert m==1;points.append((root,(color,int(e))))
            if F.degree()<d:infinity.append((color,int(d-F.degree())))
        points.sort(key=lambda p:p[0]);assert len(infinity)<=1
        profiles.append(canonical_circle([tag for root,tag in points]+infinity))
    return profiles


def elliptic_profiles(rec):
    from orbit_partition_exact import normal_form,curve_data,univariate,at_infinity,local_orders
    data=normal_form(*curve_data(*rec));P,h,f,A,B,Q=univariate(data)
    inf=local_orders(normal_form(*at_infinity(*data,1)),True)
    K=data[0];F=f+h*h/4;assert F.degree()==3 and F[3]==1
    embs=[lambda x:AA(x)] if K is QQ else K.embeddings(AA)
    profiles=[]
    for emb in embs:
        S=PolynomialRing(AA,'x')
        def pol(p):return S([emb(c) for c in p.list()])
        hh,FF=pol(h),pol(F);pts={}
        for color in [0,1]:
            C=B-color*Q;norm=C*C-h*A*C-f*A*A
            for q,_ in (norm*Q).factor():
                def val(p):return int(p.valuation(q)) if p else 10**6
                n,m,z=val(norm),min(val(A),val(C)),val(Q)
                branch=val(F)>0
                aa,cc=pol(A//q**m),pol(C//q**m)
                for root,mult in pol(q).roots():
                    assert mult==1
                    v=FF(root)
                    if v<0:continue
                    signs=[0] if branch else [1,-1]
                    for sign in signs:
                        if branch:order=n-2*z
                        else:
                            y=-hh(root)/2+sign*v.sqrt()
                            order=(n-m if aa(root)*y+cc(root)==0 else m)-z
                        tag=(color,order) if order>0 else ((2,-order) if color==0 and order<0 else None)
                        if tag is not None:
                            key=(root,sign)
                            assert key not in pts or pts[key]==tag
                            pts[key]=tag
        branches=sorted(root for root,m in FF.roots())
        assert len(branches) in (1,3)
        intervals=[(branches[0],branches[1]),(branches[2],None)] if len(branches)==3 else [(branches[0],None)]
        oo0,oo1=inf[0][0],inf[1][0]
        ootag=(0,oo0) if oo0>0 else ((2,-oo0) if oo0<0 else ((1,oo1) if oo1>0 else None))
        circles=[]
        for lo,hi in intervals:
            selected=[key for key in pts if key[0]>=lo and (hi is None or key[0]<=hi)]
            up=sorted((key for key in selected if key[1]>=0),key=lambda key:key[0])
            down=sorted((key for key in selected if key[1]<=0),key=lambda key:key[0],reverse=True)
            seq=[];seen=set()
            for key in up:
                seq.append(pts[key]);seen.add(key)
            if hi is None and ootag is not None:seq.append(ootag)
            for key in down:
                if key not in seen:seq.append(pts[key]);seen.add(key)
            assert seq
            circles.append(canonical_circle(seq))
        profiles.append(tuple(sorted(circles)))
    return profiles
