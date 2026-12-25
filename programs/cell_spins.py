"""Test of the theorem on the leading part, in floating point, with the operator at finite spins.

The operator T of the paper is built at a vertex of valence three from Clebsch-Gordan coefficients with one spin 1/2 and from the volumes
|Q|^(1/2), for arcs with class angle l = 0 on the functions that do not change under a common right rotation. There is one state for each
triangle (j1, j2, j3). Left invariants are highest weight vectors in V_j1 x V_j2 x (C^2)^n. a, b, c are twice the spins.
For six pairs of angles the sums  sum_delta T^delta e^{i delta.angles}  are divided by  lam^(1/4) j3^(7/4) gamma_z  and compared with
-kappa d_N and with o_N (N+1)^(1/2) |Lambda|^(1/2), at j3 = 1000 and 2000 and extrapolated in 1/j3.
"""
import numpy as np
from functools import lru_cache
from itertools import product
S=np.sqrt
@lru_cache(None)
def lst(a,b,c,n):
    if (a+b-c+n)%2 or min(a,b,c)<0: return (),{}
    L=[]
    for s in product((0,1),repeat=n):
        t=(a+b-c+n)//2-sum(s)
        for n1 in range(max(0,t-b),min(a,t)+1): L.append((n1,t-n1,s))
    return tuple(L),{v:i for i,v in enumerate(L)}
fl=lambda s,p,v:s[:p]+(v,)+s[p+1:]
def lower(v,a,b,n,edges=None):   # total J_- on a basis vector, list of (vector, coefficient)
    n1,n2,s=v; o=[]
    if n1<a: o.append(((n1+1,n2,s),S((n1+1)*(a-n1))))
    if n2<b: o.append(((n1,n2+1,s),S((n2+1)*(b-n2))))
    for p in range(n):
        if s[p]==0: o.append(((n1,n2,fl(s,p,1)),1.))
    return o
@lru_cache(None)
def hw(a,b,c,n):   # orthonormal basis of the highest weight vectors
    L,_=lst(a,b,c,n); H,hi=lst(a,b,c+2,n)
    if not L: return np.zeros((0,0))
    M=np.zeros((max(len(H),1),len(L)))
    ix={v:i for i,v in enumerate(L)}
    for v,k in hi.items():
        for w,x in lower(v,a,b,n):
            if w in ix: M[k,ix[w]]=x          # J_+ = (J_-)^T
    u,sv,vt=np.linalg.svd(M); r=(sv>1e-9*max(1,sv.max())).sum(); B=vt[r:].T
    if n==0 and B.shape[1]==1: B=B*np.sign(B[0,0])
    return B
def ladder(v,a,b,q):   # q = '1','2', or spinor index: (Jz, J+ image, J- image)
    n1,n2,s=v
    if q=='1': return a/2-n1,((n1-1,n2,s),S(n1*(a-n1+1))) if n1>0 else None,((n1+1,n2,s),S((n1+1)*(a-n1))) if n1<a else None
    if q=='2': return b/2-n2,((n1,n2-1,s),S(n2*(b-n2+1))) if n2>0 else None,((n1,n2+1,s),S((n2+1)*(b-n2))) if n2<b else None
    return .5-s[q],((n1,n2,fl(s,q,0)),1.) if s[q]==1 else None,((n1,n2,fl(s,q,1)),1.) if s[q]==0 else None
@lru_cache(None)
def dotp(a,b,c,n,q,r):   # J_q . J_r on the highest weight space
    L,ix=lst(a,b,c,n); M=np.zeros((len(L),)*2)
    for v,k in ix.items():
        M[k,k]+=ladder(v,a,b,q)[0]*ladder(v,a,b,r)[0]
        for x,y in ((1,2),(2,1)):
            e=ladder(v,a,b,r)[y]
            if e:
                f=ladder(e[0],a,b,q)[x]
                if f and f[0] in ix: M[ix[f[0]],k]+=.5*e[1]*f[1]
    B=hw(a,b,c,n); return B.T@M@B
@lru_cache(None)
def vol(a,b,c,n,asg):   # |(J1'xJ2').J'|^(1/2); asg[p] = edge that carries spinor p (0 = none); J' = J1'+J2'+J3' = -(sum of free spinors)
    d=hw(a,b,c,n).shape[1]; e1=['1']+[p for p in range(n) if asg[p]==1]; e2=['2']+[p for p in range(n) if asg[p]==2]; fr=[p for p in range(n) if asg[p]==0]
    AB=sum(dotp(a,b,c,n,x,y) for x in e1 for y in e2); BC=-sum((dotp(a,b,c,n,x,y) for x in e2 for y in fr),np.zeros((d,d)))
    Q=1j*(AB@BC-BC@AB); w,u=np.linalg.eigh((Q+Q.conj().T)/2); w=np.where(abs(w)<1e-9*max(abs(w).max(),1.),0,abs(w)); return (u*S(w))@u.conj().T
@lru_cache(None)
def emb(i,a,b,c,n,dl,p):   # standard isometry V_i -> V_i' x C2 (spin i changes by dl/2, new spinor at place p), in highest weight coordinates
    K=[a,b,c]; K[i-1]+=dl; K=tuple(K)
    L,_=lst(a,b,c,n); M,ix=lst(*K,n+1)
    if not L or not M: return K,None
    E=np.zeros((len(M),len(L))); ins=lambda s,v:s[:p]+(v,)+s[p:]
    def put(v,k,x):
        if v in ix: E[ix[v],k]+=x
        elif abs(x)>1e-12: raise ValueError('lost')
    for k,(n1,n2,s) in enumerate(L):
        if i<3:
            m,q=((n1,a) if i==1 else (n2,b)); up=lambda t:(t,n2) if i==1 else (n1,t)
            if dl==1: put((*up(m+1),ins(s,0)),k,-S((m+1)/(q+2))); put((*up(m),ins(s,1)),k,S((q+1-m)/(q+2)))
            else:
                if q-m>0: put((*up(m),ins(s,0)),k,S((q-m)/q))
                if m>0: put((*up(m-1),ins(s,1)),k,S(m/q))
        elif dl==1: put((n1,n2,ins(s,0)),k,-1.)
        else:
            put((n1,n2,ins(s,1)),k,S(c/(c+1)))
            for (w1,w2,t),x in lower((n1,n2,s),a,b,n): put((w1,w2,ins(t,0)),k,-x/S(c*(c+1)))
    return K,hw(*K,n+1).T@E@hw(a,b,c,n)
@lru_cache(None)
def gop(i,j,a,b,c,n,p):   # multiplication by g_ij = h_i h_j^-1 on spinor p: list of (new block, matrix)
    o=[]; k=(a,b,c)
    for dj in (1,-1):
        k1,r1=emb(j,*k,0,dj,0) if len(lst(*k,0)[0]) else (None,None); k1=list(k); k1[j-1]+=dj; k1=tuple(k1)
        if min(k1)<0 or r1 is None: continue
        _,L1=emb(j,*k1,n-1,-dj,p)
        if L1 is None or not L1.size: continue
        for di in (1,-1):
            k2=list(k1); k2[i-1]+=di; k2=tuple(k2)
            if min(k2)<1 or not len(lst(*k2,0)[0]) or hw(*k2,0).size==0: continue
            _,r2=emb(i,*k2,0,-di,0); _,L2=emb(i,*k1,n-1,di,p)
            if r2 is None or L2 is None or not r2.size: continue
            o.append((k2,(-1 if di==1 else 1)*(-1 if dj==-1 else 1)*(r2.T@r1)[0,0]*(L2@L1.T)))
    return o
def add(d,k,v): d[k]=d[k]+v if k in d else v
def G(st,i,j,n,p):   # G_ij . sigma_p = -i(g_ij-g_ji)
    o={}
    for k,v in st.items():
        for k2,M in gop(i,j,*k,n,p): add(o,k2,-1j*(M@v))
        for k2,M in gop(j,i,*k,n,p): add(o,k2,1j*(M@v))
    return o
def Vv(st,n,asg): return {k:vol(*k,n,asg)@v for k,v in st.items()}
@lru_cache(None)
def sing(a,b,c,n):   # add a singlet of two spinors at the places n, n+1
    L,_=lst(a,b,c,n); M,ix=lst(a,b,c,n+2); E=np.zeros((len(M),len(L)))
    for k,(x,y,s) in enumerate(L): E[ix[(x,y,s+(0,1))],k]=S(.5); E[ix[(x,y,s+(1,0))],k]=-S(.5)
    return hw(a,b,c,n+2).T@E@hw(a,b,c,n)
def H(st,n,asg):   # H = sum_cyc tr{G_ij.sigma, V_k}, all volumes with the outer shifts asg
    s2={k:sing(*k,n)@v for k,v in st.items()}; o={}
    for i,j,k in ((1,2,3),(2,3,1),(3,1,2)):
        A=asg+(k,0)
        for w in (G(Vv(s2,n+2,A),i,j,n+2,n),Vv(G(s2,i,j,n+2,n),n+2,A)):
            for q,v in w.items(): add(o,q,2*(sing(*q,n).T@v))
    return o
def Phi(f):   # K_k |e f>, k = 1,2,3
    e={f:sing(*f,0)@np.ones(1)}; r=[]
    for k in (1,2,3):
        A=(k,0); x=Vv(H(e,2,A),2,A); y=H(Vv(e,2,A),2,A); o={}
        for q,v in x.items(): add(o,q,1j*v)
        for q,v in y.items(): add(o,q,-1j*v)
        r.append(o)
    return r
def Tel(P1,P0):   # <f'|T|f> = 2 i eps^{ijk} <K_i e f'|(V-V_j)|K_k e f>
    t=0
    for (i,j,k),sg in (((1,2,3),1),((2,3,1),1),((3,1,2),1),((3,2,1),-1),((2,1,3),-1),((1,3,2),-1)):
        for q,v in P0[k-1].items():
            if q in P1[i-1]: t+=2j*sg*(P1[i-1][q].conj()@((vol(*q,2,(0,0))-vol(*q,2,(j,0)))@v))
    return t
bad=0
def check(text,ok):
    global bad; bad+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
# 1. the operator itself at small spins
k=(5,4,5); rng=np.random.default_rng(1); st={k:rng.normal(size=hw(*k,2).shape[1])}
def ap(st,i,j,p):
    o={}
    for q,v in st.items():
        for k2,M in gop(i,j,*q,2,p): add(o,k2,M@v)
    return o
dist=lambda x,y:max(abs(x[q]-y.get(q,0)).max() for q in x)
check('g12 g21 = 1 and g23 g31 g12 = 1',max(dist(ap(ap(st,1,2,0),2,1,0),st),dist(ap(ap(ap(st,1,2,0),3,1,0),2,3,0),st))<1e-13)
check('g12 and g23 commute',dist(ap(ap(st,1,2,0),2,3,1),ap(ap(st,2,3,1),1,2,0))<1e-13)
F=[(a,b,c) for a in range(4,8) for b in range(4,8) for c in range(4,8) if (a+b+c)%2==0 and hw(a,b,c,0).size]; P={f:Phi(f) for f in F}; T=np.array([[Tel(P[g],P[f]) for f in F] for g in F])
check('T is symmetric on %d triangles with spins between 2 and 7/2'%len(F),abs(T-T.conj().T).max()<1e-12 and abs(T).max()>.1)
# 2. large spins
v4=lambda n:n**.25; w4=lambda n:(2*(2*n+1))**.25; pn=lambda n:(v4(n+1)-v4(n))*w4(n)/2
def closed(N):
    L=N+1; u1=L**.5*pn(L-1); u2=L**.5*pn(L); e1=u1*(2*L-2)/(2*L-1); e2=u2*(2*L+2)/(2*L+1)
    s1=-(v4(L+1)-v4(L))*(u1+e2)+(w4(L)-v4(L+1))*(u1-u2)+(w4(L)-v4(L))*(e1-e2); s2=-(v4(L)-v4(L-1))*(u2+e1)+(w4(L-1)-v4(L-1))*(u1-u2)+(w4(L-1)-v4(L))*(e1-e2)
    return 2**.25*(2*N+1)**.5*(v4(N+1)-v4(N))**3,2**.75*abs(u2*s1-u1*s2)/L**.5
ang=np.random.default_rng(1).uniform(-np.pi,np.pi,(6,2)); res={}; x=.375; Nm=2
for J in (1000,2000):
    a0,c0=int(round(2*x*J)),2*J; a0+=a0%2; P={}
    def get(f):
        if f not in P: P[f]=Phi(f)
        return P[f]
    for N in range(Nm+1):
        b0=c0-a0+2*N; f=(a0,b0,c0); xx=a0/c0; lam=xx*(1-xx); pre=lam**.25*(c0/2)**1.75
        for dN in (0,1,2):
            Z=np.zeros(len(ang),complex)
            for b1 in range(-4,5):
                for b2 in range(-4,5):
                    b3=b1+b2-2*dN; g=(a0+b1,b0+b2,c0+b3)
                    if abs(b3)>4 or (b1+b2+b3)%2: continue
                    Z+=Tel(get(g),get(f))*np.exp(1j*(-b1*ang[:,1]+b2*ang[:,0]))      # ang = (B, C), third angle zero
            B,C=ang.T; A=-B-C; gz=2*(np.sin(A)+np.sin(B)+np.sin(C)); kap=np.cos(A)-xx*np.cos(B)-(1-xx)*np.cos(C); La=kap**2+(np.sin(A)+xx*np.sin(B)+(1-xx)*np.sin(C))**2-4*lam*np.sin(B)*np.sin(C)
            res[J,N,dN]=Z/(pre*gz*kap) if dN==0 else abs(Z)/(pre*abs(gz)*S(abs(La))*S(N+1))
wrong=[]
for N in range(Nm+1):
    d,o=closed(N); D=(2*res[2000,N,0]-res[1000,N,0]); Oo=2*res[2000,N,1]-res[1000,N,1]
    print('        N = %d: d_N extrapolated %s closed form %.6f'%(N,np.round(D.real,6),d)); print('               o_N extrapolated %s closed form %.6f'%(np.round(Oo,6),o))
    check('N = %d: d_N agrees for all six pairs of angles, relative error < 4e-3'%N,abs(D/d-1).max()<4e-3)
    check('N = %d: o_N agrees for at least four of six pairs, median relative error < 1e-2'%N,sorted(abs(Oo/o-1))[3]<1e-2 and np.median(abs(Oo/o-1))<1e-2)
    check('N = %d: the entry N -> N+2 falls at least like 1/j3'%N,(res[2000,N,2]/res[1000,N,2]).max()<.56); wrong.append(abs(D/(d*((2*N+2)/(2*N+1))**.5)-1).min())
print('controls: wrong statements that have to be rejected')
check('(2N+2)^(1/2) in place of (2N+1)^(1/2) in d_N disagrees for N = 0, 1, 2',min(wrong)>.05)
check('without extrapolation, at j3 = 1000, d_1 disagrees by more than 4e-3',abs(res[1000,1,0]/closed(1)[0]-1).max()>4e-3)
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED'%bad)
