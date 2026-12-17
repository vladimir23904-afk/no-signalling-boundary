"""Is the Laplace approximation of the Bayes factor in cmb_deficit_cosmo.py good enough?  The same integral by importance sampling over the
six LCDM parameters and the calibration (likelihood still linearised in them).  Made after the analysis.  Usage: cmb_bayes_check.py PACKAGES_DIR WORK_DIR"""
import sys, os
main = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cmb_deficit_cosmo.py'); src = open(main, encoding='utf-8').read(); sys.argv = [main, sys.argv[1], sys.argv[2], '50']
exec(src[:src.index("def run(L, tag")])          # data, theory grids and likelihood of the main script, without its tests
ld=lambda H: np.linalg.slogdet(H)[1]; r2=np.random.default_rng(11); M=4000; G=r2.standard_t(6,size=(M,7)); lt=-(6+1)/2*np.log1p(G**2/6).sum(1)
def lnlike(sJ,x):
    p,J=sJ; h=L.W@np.c_[p[:NH],J[:NH]]; R=(L.W@X)[None]-h[:,0][None]-x@h[:,1:].T; v=(R*R).sum(1)+(x[:,6]/.0025)**2
    ct=np.maximum(p[NH:NH+28]+x@J[NH:NH+28].T,1.); v+=f_lowT(np.log(ct))[0]-off; return -.5*(v+f_lowE(np.maximum(p[NH+28:]+x@J[NH+28:].T,0))[0])
def evid(sJ):
    v,x,H=L.fit(sJ,Yo,z28,th[3],full=True); cov=np.linalg.inv(H[0]/2); C_=np.linalg.cholesky(cov); w=lnlike(sJ,x[0]+G@C_.T)-lt+np.log(np.diag(C_)).sum(); m=w.max(); e=np.exp(w-m); return np.log(e.mean())+m, -.5*v[0]-.5*ld(H[0]/2), e.sum()**2/(e*e).sum()
e0=evid(sJ); sub=range(0,81,2); A2=als[::2]; a=np.zeros((len(sub),len(A2))); b=a.copy(); E=a.copy()
for i,q in enumerate(sub):
    for j,al in enumerate(range(0,21,2)): e=evid(modB(q*als.size+al)); a[i,j]=e[0]-e0[0]; b[i,j]=e[1]-e0[1]; E[i,j]=e[2]
lk=np.log(kci[list(sub)])
for n,g in (('direct sampling',a),('Laplace',b)): ia=np.trapezoid(np.exp(g),A2,axis=1); I=np.trapezoid(ia,lk); lo=(I+18-np.log(1e5))/19; say(f'{n}: between {lo:.3f} and {lo+(np.log(10)+1)/19:.3f}; largest alpha-averaged {ia.max():.2f} at {np.exp(lk[ia.argmax()]):.0f} Mpc; best point ratio {np.exp(g).max():.2f}')
k=a>-5; say(f'grid points with ln B > -5 (the others do not contribute): {k.sum()}, largest |difference of ln B| there {abs(a-b)[k].max():.3f}, smallest effective sample size {E[k].min():.0f} of {M}')
