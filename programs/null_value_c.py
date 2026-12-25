"""Closed forms for d_N, beta_N against the operators, and the eigenvalue near 1.16035627 (third program, ball arithmetic).

(1) d_N and beta_N for N < 60 from the action of the operators of the paper (section on the leading part) on states |N; sigma, tau>:
    |q|^(1/2) = q^2 (2(2m+1))^(-3/4) on each block, V_0, W, h^+, h^-, X^z. No eigenvectors and no closed form are used. The result is
    compared with the closed forms.
(2) Another bound for the tail: c_N(M) = (1/2)(1+M y)^(1/2) G(y), y = 1/(N+1), where G is analytic for |y| <= 1/4 and G(0) = 1/2.
    With S = sup |G| on the circle |y| = 1/4 Cauchy's estimate gives |G(y)-1/2| <= S q/(1-q), q = 4y.
(3) Existence: the residual of a finite vector. Uniqueness: two eigenvalues near s0 would give a vector that vanishes at the site 4, but C_31
    without this site has no spectrum there, by an approximate inverse. C_30 and C_32: the same without removing a site.
"""
from flint import arb, acb, arb_mat, ctx
ctx.prec=256; A=arb; UP,DN=0,1; K=60
bad=0
def check(text,ok):
    global bad; bad+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
r4=lambda z:z.sqrt().sqrt()
def put(d,k,c):
    d[k]=d[k]+c if k in d else c
def lin(*terms):
    r={}
    for f,d in terms:
        for k,c in d.items(): put(r,k,f*c)
    return r
sq=[A(n).sqrt() for n in range(K+12)]; V4=[r4(A(n)) for n in range(K+12)]; LAM=[1/(A(2*(2*m+1)).sqrt()*r4(A(2*(2*m+1)))) for m in range(K+12)]
def flip(k,i,to): return k[:i]+(to,)+k[i+1:]
def Dop(d,i,j):      # a^+ T_+ - a T_-, T = sum of the spins at places i, j of the key (N, sigma, tau, tau'')
    r={}
    for k,c in d.items():
        N=k[0]
        for p in (i,j):
            if k[p]==DN: put(r,(N+1,)+flip(k,p,UP)[1:],c*sq[N+1])
            elif N>0: put(r,(N-1,)+flip(k,p,DN)[1:],-c*sq[N])
    return r
def Xop(d,i,j):      # |q|^(1/2) for total spin T: q^2 lam^(-3/4)
    r=Dop(Dop(d,i,j),i,j); o={}
    for k,c in r.items():
        m=k[0]-(1 if k[i]==k[j]==UP else -1 if k[i]==k[j]==DN else 0)
        if m<0: assert c.contains(0) and float(abs(c).upper())<1e-60; continue
        o[k]=-c*LAM[m]
    return o
V0=lambda d:{k:c*V4[k[0]+(k[2]==DN)] for k,c in d.items()}
U=lambda d:Xop(d,1,2)
def hpm(d,sgn):      # h^- = -4 <up''|X|dn''>, h^+ = -4 <dn''|X|up''>
    a,b=(DN,UP) if sgn<0 else (UP,DN); r=Xop({k+(a,):c for k,c in d.items()},2,3); o={}
    for k,c in r.items():
        if k[3]==b: put(o,k[:3],-4*c)
    return o
hm=lambda d:hpm(d,-1); hp=lambda d:hpm(d,1)
an=lambda d:{(k[0]-1,)+k[1:]:c*sq[k[0]] for k,c in d.items() if k[0]>0}
cr=lambda d:{(k[0]+1,)+k[1:]:c*sq[k[0]+1] for k,c in d.items()}
Sp=lambda d:{flip(k,1,UP):c for k,c in d.items() if k[1]==DN}
Sm=lambda d:{flip(k,1,DN):c for k,c in d.items() if k[1]==UP}
W=lambda d:lin((1,an(Sm(d))),(-1,cr(Sp(d))))
com=lambda P,Q:(lambda d:lin((1,P(Q(d))),(-1,Q(P(d)))))
half=A(1)/2; V1=com(W,V0); KZ=com(V0,lambda d:lin((-1,Sp(hm(d))),(-1,Sm(hp(d)))))
hm1=com(W,hm); hp1=com(W,hp)
acm=lambda P,Q:(lambda d:lin((1,P(Q(d))),(1,Q(P(d)))))
H0=lambda d:lin((half/2,acm(an,hm)(d)),(-half/2,acm(cr,hp)(d))); H1=lambda d:lin((half/2,acm(an,hm1)(d)),(-half/2,acm(cr,hp1)(d)))
def Zpart(P,P1):     # (U-V0) K' + V' K_0 for K = [V, P]
    k0=com(V0,P); k1=lambda d:lin((1,com(V1,P)(d)),(1,com(V0,P1)(d)))
    def f(d): a=k1(d); return lin((1,U(a)),(-1,V0(a)),(1,V1(k0(d))))
    return f
E=lambda N:{(N,UP,DN):A(1),(N,DN,UP):A(-1)}
ip=lambda a,b:sum((c*b[k] for k,c in a.items() if k in b),A(0))
Zc,Zm,Zp=Zpart(H0,H1),Zpart(hm,hm1),Zpart(hp,hp1); q4=r4(A(2))
def d_of(N): return ip(E(N),KZ(Zc(E(N))))/2/q4                       # d_N = 2^(-1/4) z_N
def b_of(N): return -(ip(E(N+1),KZ(Zm(E(N))))/2-ip(E(N),KZ(Zp(E(N+1))))/2)/2/4      # the B-part of H is h^-/2
D=[d_of(N) for N in range(K+1)]; B=[b_of(N) for N in range(K)]
def closed(N):
    L=N+1; v=lambda n:r4(A(n)); w=lambda n:r4(A(2*(2*n+1))); p=lambda n:(v(n+1)-v(n))*w(n)/2; u1=A(L).sqrt()*p(L-1); u2=A(L).sqrt()*p(L); e1=u1*(2*L-2)/(2*L-1); e2=u2*(2*L+2)/(2*L+1); De=v(L+1)-v(L); D0=v(L)-v(L-1)
    sp=-De*(u1+e2)+(w(L)-v(L+1))*(u1-u2)+(w(L)-v(L))*(e1-e2); sm=-D0*(u2+e1)+(w(L-1)-v(L-1))*(u1-u2)+(w(L-1)-v(L))*(e1-e2)
    return q4*A(2*N+1).sqrt()*D0**3,(u2*sp-u1*sm)/A(L).sqrt()
agree=[N for N in range(K) if D[N].overlaps(closed(N)[0]) and B[N].overlaps(closed(N)[1])]
err=max(max(float(abs(D[N]/closed(N)[0]-1).upper()),float(abs(B[N]/closed(N)[1]-1).upper())) for N in range(K))
print('        d_0 .. d_2',[float(x) for x in D[:3]],' beta_0 .. beta_2',[float(x) for x in B[:3]])
check('(1) operators and closed forms agree for all N < 60, relative width of the balls below 1e-60',len(agree)==K and err<1e-60)
check('    d_N > 0 for N < 60, beta_0 < 0, beta_N > 0 for 1 <= N < 60',all(x>0 for x in D) and bool(B[0]<0) and all(x>0 for x in B[1:]))
o=[r4(A(8))*abs(x) for x in B]
def G(x):            # x complex ball; f/x^2/(r ((A+/x)(A-/x))^(1/2)), notation of the lemma on the tail
    p=(1+x).sqrt().sqrt(); m=(1-x).sqrt().sqrt(); ax=1/((1+p)*(1+p*p)); bx=1/((1+m)*(1+m*m)); om=(2*(2+x)).sqrt().sqrt(); omp=(2*(2-x)).sqrt().sqrt(); a=ax*x; b=bx*x; e1=x/(2-x); e2=x/(2+x); r=ax/bx*om/omp
    f=-(omp-r*om)*(2-e1-r*(2+e2))+(2-e1*(1+b))-r*(4-2*(b-a)-(e1-e2))+r*r*(2+e2*(1-a)); return f/(x*x)/(r*(ax*bx).sqrt())
n=12000; S=A(0); pi=A.pi()
for i in range(n):
    th=(A(2*i+1)/n+A(0,1.0/n+1e-12))*pi; S=S.max(abs(G(acb(th.cos()/4,th.sin()/4))))
q=A(4)/(K+1); Gm=half+S*q/(1-q); cbar=lambda M:half*(1+A(M)/(K+1)).sqrt()*Gm
cs=lambda M:[o[N]*A(N+M+1).sqrt()/(D[N]*D[N+1]).sqrt() for N in range(K)]
print('        sup |G| on |y| = 1/4: %.4f ; c_N(31) <= %.4f and c_N(47) <= %.4f for N >= 60'%(float(S.upper()),float(cbar(31).upper()),float(cbar(47).upper())))
check('(2) tail bound: c_N(M) <= 0.37 for N >= 60, M <= 47, and G at y = 1/60 agrees with the closed forms at N = 59',bool(cbar(47)<A('0.37')) and G(acb(A(1)/60)).real.overlaps(2*cs(31)[59]/(1+A(31)/60).sqrt()))
def schur(c,M,s,skip=None):       # s - C on the sites 0..59, tail eliminated (its resolvent entry lies in [1/(s+2 cbar), 1/(s-2 cbar)])
    m=arb_mat(K,K); cb=cbar(M); t=(1/(s+2*cb)).union(1/(s-2*cb))
    for i in range(K):
        m[i,i]=s
        if i+1<K and skip not in (i,i+1): m[i,i+1]=-c[i]; m[i+1,i]=-c[i]
    if skip is not None: m[skip,skip]=A(1)
    m[K-1,K-1]=m[K-1,K-1]-c[K-1]**2*t; return m
midm=lambda m:arb_mat(m.nrows(),m.ncols(),[A(x.mid()) for x in m.entries()])
one=arb_mat(K,K,[1 if i==j else 0 for i in range(K) for j in range(K)])
def defect(m):                    # < 1 proves that m is invertible
    R=one-midm(midm(m).inv())*m; return max(float(sum((abs(R[i,j]) for j in range(K)),A(0)).upper()) for i in range(K))
s0=A('1.1603562706'); c=cs(31); m=midm(schur(c,31,s0+A('1e-7'))); v=arb_mat(K,1,[1]*K)
for _ in range(9): v=midm(m.solve(v)); nn=max(float(abs(x)) for x in v.entries()); v=arb_mat(K,1,[A((x/nn).mid()) for x in v.entries()])
x=v.entries(); n2=sum((t*t for t in x),A(0)); Cx=[(c[i-1]*x[i-1] if i else A(0))+(c[i]*x[i+1] if i+1<K else A(0)) for i in range(K)]+[c[K-1]*x[K-1]]
s1=A((sum((a*b for a,b in zip(Cx,x)),A(0))/n2).mid()); res=(sum(((Cx[i]-s1*(x[i] if i<K else 0))**2 for i in range(K+1)),A(0))/n2).sqrt()
print('        eigenvalue of C_31 within %.1e of %s'%(float(res.upper()),s1.str(24,radius=False)))
check('(3) C_31 has an eigenvalue within 1e-20 of 1.16035627059864534886',bool(res+abs(s1-A('1.16035627059864534886'))<A('1e-20')))
wide=s0+A(0,1.1e-6)
check('    and only one within 1.1e-6 of 1.1603562706',defect(schur(c,31,wide,4))<1)
check('    C_30 and C_32 have none there',defect(schur(cs(30),30,wide))<1 and defect(schur(cs(32),32,wide))<1)
print('controls: wrong statements that have to be rejected')
check('(2N+2)^(1/2) in place of (2N+1)^(1/2) agrees with the operators for no N < 60',not any(D[N].overlaps(closed(N)[0]*(A(2*N+2)/A(2*N+1)).sqrt()) for N in range(K)))
check('the test "no eigenvalue" does not hold for C_31 itself',not defect(schur(c,31,wide))<1)
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED'%bad)
