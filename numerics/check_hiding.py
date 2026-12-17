# Multi-outcome device hiding its nonlinearity.  psi=(a,phi) in C^{1+n}, n=4^r
# f_t(psi)=Re(conj(a) * sum_k (1/n)H[k,t] phi_k log|phi_k|);  f_s = sum_t s_t f_t = Re(conj(a) sum_k shat_k phi_k log|phi_k|)
import numpy as np
rng=np.random.default_rng(0)
h=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]); d4=np.array([1,1,1,-1])
def xl(x): 
    a=abs(x); return x*np.log(np.where(a>0,a,1))
for r in (1,2,3,4):
    H=np.ones((1,1),int); D=np.ones(1,int)
    for _ in range(r): H=np.kron(H,h); D=np.kron(D,d4)
    n=4**r
    assert (H@H.T==n*np.eye(n)).all()
    W=H@np.diag(D)@H.T
    assert set(np.unique(abs(W)))=={2**r}, np.unique(W)
    # 1) f_s is close to a Born expectation E_s (coefficients shat*log|shat|): sup over psi and s
    worst=0
    for _ in range(4000):
        kind=rng.integers(4)
        s=rng.choice([-1,1],n) if kind<2 else (H[rng.integers(n)] if kind==2 else D*H[rng.integers(n)])
        sh=H@s/n
        ph=rng.normal(size=n)+1j*rng.normal(size=n)
        if rng.random()<.6: ph*= rng.random(n)**rng.integers(1,12)
        if rng.random()<.3: ph=sh*np.exp(rng.normal()*rng.normal(size=n))
        psi=np.r_[rng.normal()*np.linalg.norm(ph),ph]; psi=psi/np.linalg.norm(psi); a,ph=psi[0],psi[1:]
        worst=max(worst,abs((np.conj(a)*(sh*xl(ph)).sum()).real-(np.conj(a)*(xl(sh)*ph).sum()).real))
    # 2) analytic lower bound on sup|f_s-L_s| for every linear L
    D_low=(np.log(2*n)/4-np.log(2)/4)/2
    print(f"n={n:4d} sup|f_s-E_s|~{worst:.3f} (bound 2/e={2/np.e:.3f})  => |signal_s|<= {4/np.e:.3f};  dist to ANY linear >= {D_low:.3f};  ratio >= {D_low/(4/np.e):.3f}")
for n in (1e3,1e6,1e12,1e30): print(n, 'ratio lower bound', (np.log(n)/8)/(4/np.e))
