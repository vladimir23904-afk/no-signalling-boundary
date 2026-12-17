# Numerical check of A and B on random qubit/qutrit state sets with scipy LP
import numpy as np
from scipy.optimize import linprog, minimize
rng=np.random.default_rng(1)
def feats(psi):
    d=len(psi); r=np.outer(psi,psi.conj()); v=[r[i,i].real for i in range(d)]
    for i in range(d):
        for j in range(i): v+= [2*r[i,j].real, 2*r[i,j].imag]
    return np.array(v)
def sig(F,f):          # max E_P f - E_Q f, same density matrix
    N=len(f); A=np.hstack([F.T,-F.T]); A=np.vstack([A,np.r_[np.ones(N),np.zeros(N)]])
    b=np.r_[np.zeros(F.shape[1]),1]
    r=linprog(-np.r_[f,-f],A_eq=A,b_eq=b,bounds=(0,None)); return -r.fun
def dist(F,f):         # min sup |f - <E>|
    N,k=F.shape; A=np.vstack([np.c_[F,-np.ones(N)],np.c_[-F,-np.ones(N)]]); b=np.r_[f,-f]
    r=linprog(np.r_[np.zeros(k),1],A_ub=A,b_ub=b,bounds=[(None,None)]*k+[(0,None)]); return r.fun
for d in (2,3):
  for name in ('random','smooth','clip'):
    X=rng.normal(size=(150,d))+1j*rng.normal(size=(150,d)); X/=np.linalg.norm(X,axis=1)[:,None]
    F=np.array([feats(x) for x in X]); p=abs(X[:,0])**2
    f={'random':rng.random(150),'smooth':p**2,'clip':np.clip(.5+1.5*(2*p-1),0,1)}[name]
    s=sig(F,f);q=dist(F,f);print(d,name,'sig=%.6f 2*dist=%.6f'%(s,2*q))
# B: sharpness for a qubit, effect constraint via Bloch vector: E = c + v.n, |v|<=min(c,1-c)
for eps in (.1,.3,.5,.8):
    t=(1+eps)/(2*(1-eps)); z=np.linspace(-1,1,4001); f=np.clip(.5+t*z,0,1)
    F=np.c_[np.ones_like(z),z]; s=2*dist(F,f)
    N=len(z);A=np.vstack([np.c_[F,-np.ones(N)],np.c_[-F,-np.ones(N)],[[ -1,1,0],[-1,-1,0],[1,1,0],[1,-1,0]]]);b=np.r_[f,-f,0,0,1,1]
    r=linprog([0,0,1],A_ub=A,b_ub=b,bounds=[(None,None)]*2+[(0,None)])
    print('eps',eps,'sig=%.5f'%s,'dist to effects=%.5f'%r.fun,'eps/(1+eps)=%.5f'%(eps/(1+eps)))
