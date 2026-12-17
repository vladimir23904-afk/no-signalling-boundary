"""Sensitivity of the deficit search: simulated skies WITH a deficit go through tests D2-A and D2-B of cmb_deficit_cosmo.py.
Made AFTER the analysis (not part of PREREG.md).  p-values use the 4000 LCDM simulations saved by cmb_deficit_cosmo.py.
Usage: cmb_deficit_power.py PACKAGES_DIR WORK_DIR [SKIES_PER_CASE]"""
import sys, os
main = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cmb_deficit_cosmo.py'); N = int(sys.argv[3]) if len(sys.argv) > 3 else 200
src = open(main, encoding='utf-8').read(); sys.argv = [main, sys.argv[1], sys.argv[2], '50']
exec(src[:src.index("def run(L, tag")])          # data, theory grids and likelihood of the main script, without its tests
z=np.load(WORK+'/deficit_result.npz'); null={'A':np.sort(z['nullA'][1:]),'B':np.sort(z['nullB'][1:])}; cC=np.linalg.cholesky(C)
pv=lambda k,d:(null[k][None]>=d[:,None]).mean(1); ia=lambda q,a:(abs(kci-q).argmin())*als.size+abs(als-a).argmin(); iA=lambda k,x:(abs(k0s-k).argmin())*x0s.size+abs(x0s-x).argmin()
for nm,i,mod,lab in (('none (LCDM)',None,None,None),('jump 400 Mpc, alpha 0.8',ia(400,.8),modB,labB),('jump 400 Mpc, alpha 0.6',ia(400,.6),modB,labB),('deficit k0=1e-3, xi0=0.2',iA(1e-3,.2),modA,labA),('deficit k0=2.5e-4, xi0=0',iA(2.5e-4,.001),modA,labA)):
    s=s0 if i is None else mod(i)[0]; u=pivots(N)+np.log(C0)-np.log(s[NH:NH+28]); Y=(s[:NH]+rng.normal(size=(N,NH))@cC.T)@L.W.T; b=L.fit(sJ,Y,u,th[3]); out=[]
    for k,lb,md in (('A',labA,modA),('B',labB,modB)): best=np.min([L.fit(md(j),Y,u,th[3]) for j in range(len(lb))],axis=0); d=np.maximum(b-best,0); p=pv(k,d); out.append(f'test {k}: median delta chi2 {np.median(d):5.1f}, median p {np.median(p):.4f}, share with p<0.0125: {(p<.0125).mean():.2f}')
    say(f'{nm:28s}', ' | '.join(out), '' if i is None else lab[i])
