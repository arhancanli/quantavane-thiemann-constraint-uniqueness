"""Test of the theorem on the leading part, in floating point, with finite matrices.

T = 2i <e| eps^{ijk} K_i (V-V_j) K_k |e> is evaluated for small mu = (2 lam j)^(-1/2) with the oscillators a (number N) and b (number n) as
finite matrices: all volumes V_ik, all index types, the vectors gamma, gamma', no family and no conjugation. The volumes are the operators
|q_i|^(1/2) with the shifts of the paper. The values for mu and mu/2 are extrapolated to mu = 0 and compared with
    T / mu^4 -> 2^(13/4) lam gamma_z [ -kappa d_N ;  N -> N+1: i 2^(1/4) beta_N (2 Lambda)^(1/2) (n+1)^(1/2) ].
"""
import numpy as np
NM,BM=11,5; n,nb=NM+1,BM+1
sp=np.array([[0,1],[0,0]],complex); sm=sp.T.copy(); sz=np.diag([.5,-.5]).astype(complex); one=np.eye(2,dtype=complex)
def kr(*m):
    r=np.eye(1)
    for x in m: r=np.kron(r,x)
    return r
an=np.diag(np.sqrt(np.arange(1,n)),1).astype(complex); idn=np.eye(n)
def ops(ns):     # operators on N (x) ns spins
    a=kr(an,*[one]*ns); S=[[kr(idn,*[(o if k==i else one) for k in range(ns)]) for o in (sp,sm,sz)] for i in range(ns)]; return a,S
def root(q):     # |q|^(1/2); eigenvalues below .3 are the exact zeros of Q
    w,v=np.linalg.eigh((q+q.conj().T)/2); w=np.where(abs(w)<.3,0,abs(w))**.5; return (v*w)@v.conj().T
def run(h,x,c0,Yz,La,gz,G1,G2,drop=False):
    y=1-x; lam=x*y; ij=2*lam*h*h; t=(y,-x,0.); s=(1.,1.,0.)
    def q(a,Rz,T,sh):
        b=a.copy(); ex=0
        for i,(Sp,Sm,Sz) in sh: b=b+t[i]*h*Sp+s[i]*ij*(Sz@a-h*Rz@Sp); ex=ex-1j*s[i]*ij*(a.conj().T@Sp-a@Sm)@T[2]*(0 if drop else 1)
        r=1j*(b.conj().T@T[0]-b@T[1])+ex; return r
    a2,S2=ops(2); Rz2=kr(np.diag(x-y*np.arange(n)),one,one); a4,S4=ops(4); Rz4=kr(np.diag(x-y*np.arange(n)),*[one]*4)
    U=root(q(a2,Rz2,[S2[0][k]+S2[1][k] for k in range(3)],[])); V=[root(q(a2,Rz2,S2[1],[(j,S2[0])])) for j in range(3)]
    e=np.array([0,1,-1,0])/2**.5; P=kr(idn,one,one,e.reshape(4,1)); T4=[S4[1][k]+S4[3][k] for k in range(3)]; sg=[S4[2][0]+S4[2][1],-1j*(S4[2][0]-S4[2][1]),2*S4[2][2]]
    A=[[[P.T@sg[v]@Vik@P for v in range(3)] for Vik in [root(q(a4,Rz4,T4,[(i,S4[0]),(k,S4[2])])) for k in range(3)]] for i in range(3)]
    # positions on N (x) n_b
    b=np.diag(np.sqrt(np.arange(1,nb)),1).astype(complex); aa=np.kron(an,np.eye(nb)); I=np.eye(n*nb); mu=2**.5*h; gp=mu*(-1j*2**.5*(c0-1j*Yz)*aa+(2*La)**.5*np.kron(idn,b.conj().T)); g=[(gp+gp.conj().T)/2,(gp-gp.conj().T)/2j,gz*I]
    Gk=[[G1[v]*I for v in range(3)],[G2[v]*I for v in range(3)],[g[v]-(G1[v]+G2[v])*I for v in range(3)]]
    ext=lambda M:np.einsum('aibj,kl->akiblj',M.reshape(n,4,n,4),np.eye(nb)).reshape(n*nb*4,n*nb*4); pos=lambda M:np.kron(M,np.eye(4))
    Ue=ext(U); Ve=[ext(v) for v in V]; K=[]
    for i in range(3):
        H=0
        for k in range(3):
            for v in range(3): M=ext(A[i][k][v]); X=pos(Gk[k][v])@M; H=H+2*(X+X.conj().T)
        K.append(1j*(Ve[i]@H-H@Ve[i]))
    R=0
    for i,j,k,sgn in ((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)): R=R+sgn*K[i]@(Ue-Ve[j])@K[k]
    pe=np.kron(np.eye(n*nb),e.reshape(4,1)); return 2j*(pe.T@R@pe)/h**4
def closed(N):
    L=N+1; v=lambda m:m**.25; w=lambda m:(2*(2*m+1))**.25; p=lambda m:(v(m+1)-v(m))*w(m)/2; u1=L**.5*p(L-1); u2=L**.5*p(L); e1=u1*(2*L-2)/(2*L-1); e2=u2*(2*L+2)/(2*L+1)
    s1=-(v(L+1)-v(L))*(u1+e2)+(w(L)-v(L+1))*(u1-u2)+(w(L)-v(L))*(e1-e2); s2=-(v(L)-v(L-1))*(u2+e1)+(w(L-1)-v(L-1))*(u1-u2)+(w(L-1)-v(L))*(e1-e2)
    return 2**.25*(2*N+1)**.5*(v(N+1)-v(N))**3,(u2*s1-u1*s2)/L**.5
bad=0
def check(text,ok):
    global bad; bad+=not ok; print(('ok      ' if ok else 'FAILED  ')+text)
def compare(x,c0,Yz,La,gz,G1,G2,hs=(.02,.01),**kw):
    T=[run(h,x,c0,Yz,La,gz,G1,G2,**kw) for h in hs]; E=(4*T[1]-T[0])/3; f=2**3.25*x*(1-x)*gz; pos=lambda N,m:N*nb+m; err=0
    for N in range(4):
        d,be=closed(N); dn=[(E[pos(N,m),pos(N,m)]/(-c0*f)) for m in (0,1)]; on=[E[pos(N+1,m+1),pos(N,m)]/(1j*f*(2*La*(m+1))**.5*2**.25) for m in (0,1)]
        print('        N = %d: d_N %.6f %.6f closed form %.6f ; beta_N %.6f %.6f closed form %.6f'%(N,dn[0].real,dn[1].real,d,on[0].real,on[1].real,be)); err=max([err]+[abs(t-d) for t in dn]+[abs(t-be) for t in on])
    return err,abs(E-E.conj().T).max()
data=((.375,.3,.2,.17,.7,(.11,-.2,.3),(-.15,.07,.25)),(.6,-.45,.35,.4,.5,(.3,.1,-.2),(.05,-.25,.4)))
for k,p in enumerate(data):
    e,h=compare(*p); check('data set %d (x, kappa, Y_z, Lambda, gamma_z = %s): d_N, beta_N for N <= 3 and n = 0, 1 agree to 1e-5; T symmetric'%(k+1,p[:5]),e<1e-5 and h<1e-7)
print('controls: wrong statements that have to be rejected')
e,h=compare(*data[0],drop=True); check('without the term (a* S_+ - a S_-) F_z in q_i there is no agreement (largest difference %.2f)'%e,e>.1)
check('(2N+2)^(1/2) in place of (2N+1)^(1/2) in d_1 would differ by more than 1e-3',abs(closed(1)[0]*((4/3)**.5-1))>1e-3)
print('RESULT ALL CHECKS PASSED' if not bad else 'RESULT %d FAILED'%bad)
