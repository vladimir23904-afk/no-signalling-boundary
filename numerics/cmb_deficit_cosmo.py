"""Power deficit in the Planck 2018 spectra with the cosmology refitted (tests D2-A and D2-B of PREREG.md).
Data: plik_lite TTTEEE (l = 30-2508, full covariance), Commander TT and SimAll EE (l = 2-29), native files of Cobaya.
Every model is linearised in the six LCDM parameters and the calibration with its own derivatives (CAMB, lensing included).
Usage: cmb_deficit_cosmo.py PACKAGES_DIR WORK_DIR [NSIMS]"""
import sys, os, time, numpy as np, camb
from camb import initialpower
from scipy.io import FortranFile
from scipy.interpolate import InterpolatedUnivariateSpline as Spl
PK, WORK = sys.argv[1:3]; NS = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
D = PK+'/data/'; LMAX = 2508; t0 = time.time(); say = lambda *a: print(*a, flush=True)
# ---- data ------------------------------------------------------------------------------------------------------------
d = D+'planck_2018_pliklite_native/'; X = np.loadtxt(d+'cl_cmb_plik_v22.dat')[:, 1]; nb = (215, 199, 199); NH = sum(nb)
bl, bh = (np.loadtxt(d+f).astype(int)+30 for f in ('blmin.dat', 'blmax.dat')); w = np.loadtxt(d+'bweight.dat'); ls = np.arange(len(w))+30; w = np.r_[np.zeros(30), w*2*np.pi/ls/(ls+1)]
C = FortranFile(d+'c_matrix_plik_v22.dat', 'r').read_reals(dtype=float).reshape(NH, NH); C = np.tril(C)+np.tril(C, -1).T
B = np.zeros((215, LMAX+1)); 
for i in range(215): B[i, bl[i]:bh[i]+1] = w[bl[i]:bh[i]+1]
d = D+'planck_2018_lowT_native/'; n = slice(0, 28); cv = np.linalg.inv(np.loadtxt(d+'cov.txt')[n, n]); mu = np.loadtxt(d+'mu.txt')[n]; sx, sy = (np.loadtxt(d+f)[:, n] for f in ('cl2x_1.txt', 'cl2x_2.txt')); musig = np.loadtxt(d+'mu_sigma.txt')[n]
NU = 6000; U0 = np.zeros(28); dU = np.zeros(28); tabs = np.zeros((4, 28, NU))         # x, dx/du, ln dx/dC, d(ln dx/dC)/du on a grid in u = ln C
for i in range(28):
    j = 0
    while abs(sy[j, i]+5) < 1e-4: j += 1
    k = 999
    while abs(sy[k, i]-5) < 1e-4: k -= 1
    s = Spl(sx[:, i], sy[:, i]); u = np.linspace(np.log(sx[j+2, i]), np.log(sx[k-2, i]), NU); c = np.exp(u); q = np.log(s.derivative()(c)); U0[i] = u[0]; dU[i] = u[1]-u[0]
    tabs[:, i] = s(c), np.gradient(s(c), u), q, np.gradient(q, u)
I28 = np.arange(28)
def lowT(u):
    """x and ln dx/dC with derivatives in u = ln C; linear continuation outside the tabulated range. u: (N, 28)"""
    p = (u-U0)/dU; i = np.clip(p.astype(int), 0, NU-2); f = p-i; t = lambda a: tabs[a][I28, i]; o = np.clip(f, 0, 1); e = (f-o)*dU; g = lambda a: t(a)+o*(tabs[a][I28, i+1]-t(a))
    return g(0)+e*g(1), g(1), g(2)+e*g(3), g(3)
def f_lowT(u): x, dx, q, dq = lowT(u); r = x-mu; return -2*q.sum(1)+((r@cv)*r).sum(1), dx, -2*dq+2*(r@cv)*dx
off = f_lowT(np.log(musig)[None])[0][0]
EE = -2*np.loadtxt(D+'planck_2018_lowE_native/prob_table.txt').T                        # (28, 3000), step 1e-4 muK^2
ker = np.exp(-.5*(np.arange(-40, 41)/12.)**2); ker /= ker.sum(); sm = lambda a: np.array([np.convolve(np.pad(v, 40, mode='edge'), ker, 'valid') for v in a]); dE = np.gradient(sm(EE), 1e-4, axis=1); ddE = np.clip(np.gradient(sm(dE), 1e-4, axis=1), 0, None)
def f_lowE(c): p = np.clip(c/1e-4, 0, 2997.); i = p.astype(int); f = p-i; return (EE[I28, i]*(1-f)+EE[I28, i+1]*f).sum(1), dE[I28, i], ddE[I28, i]
# ---- theory ----------------------------------------------------------------------------------------------------------
KS = np.logspace(-6, 1.5, 4000); names = ['ombh2', 'omch2', '100theta', 'tau', 'logA', 'ns', 'Acal']; step = np.array([1.5e-4, 1.2e-3, 3e-4, 5e-3, .01, .004])
def transfers(th, boost=1.):
    p = camb.set_params(ombh2=th[0], omch2=th[1], cosmomc_theta=th[2]/100, tau=th[3], As=2.1e-9, ns=.965, mnu=.06, lmax=2650, lens_potential_accuracy=1)
    if boost != 1: p.set_accuracy(lSampleBoost=boost)
    r = camb.get_results(p); return r
def spec(tr, lA, ns, f):
    ip = initialpower.SplinedInitialPower(); ip.set_scalar_table(KS, np.exp(lA)*1e-10*(KS/.05)**(ns-1)*f); tr.power_spectra_from_transfer(ip, silent=True)
    c = tr.get_total_cls(LMAX, CMB_unit='muK'); return np.r_[B@c[:, 0], B[:199]@c[:, 3], B[:199]@c[:, 1], c[2:30, 0], c[2:30, 1]]
def lin(TR, th, f, lA=0., dn=0.):
    """Prediction and derivatives for the primordial spectrum times f (with ln A, n_s shifted by lA, dn)."""
    a, n = th[4]+lA, th[5]+dn; s = spec(TR[0], a, n, f); J = np.zeros((s.size, 7))
    for i in range(4): J[:, i] = (spec(TR[1+2*i], a, n, f)-spec(TR[2+2*i], a, n, f))/(2*step[i])
    J[:, 4] = (spec(TR[0], a+step[4], n, f)-spec(TR[0], a-step[4], n, f))/(2*step[4]); J[:, 5] = (spec(TR[0], a, n+step[5], f)-spec(TR[0], a, n-step[5], f))/(2*step[5]); J[:, 6] = -2*s
    return s, J
def allT(th): return [transfers(th)]+[transfers(th+np.eye(6)[i]*step[i]*e) for i in range(4) for e in (1, -1)]
# ---- likelihood, minimised over the 7 parameters for many data sets at once --------------------------------------------
class Like:
    def __init__(s, use=slice(0, NH), ee=True, tau=None): s.use, s.ee, s.tau = use, ee, tau; s.W = np.linalg.inv(np.linalg.cholesky(C[use, use])); 
    def fit(s, sJ, Y, lr, tau0, it=7, full=False):
        """Y: whitened high-l data (N, n); lr: shift of ln C for the low-l TT likelihood (N, 28)."""
        p, J = sJ; h = s.W@np.c_[p[:NH], J[:NH]][s.use]; N = len(Y); YY = (Y*Y).sum(1); G = Y@h; H0 = h.T@h; c0 = YY-2*G[:, 0]+H0[0, 0]; g0 = -2*(G[:, 1:]-H0[0, 1:]); Hh = 2*H0[1:, 1:].copy(); Hh[6, 6] += 2/.0025**2
        pt, Jt, pe, Je = p[NH:NH+28], J[NH:NH+28], p[NH+28:], J[NH+28:]; x = np.zeros((N, 7)); best = np.full(N, np.inf); bx = x.copy(); H = None
        for k in range(it):
            ct = np.maximum(pt+x@Jt.T, 1.); f, dx, df = f_lowT(np.log(ct)+lr); v = c0+(g0*x).sum(1)+.5*((x@Hh)*x).sum(1)+f-off; g = g0+x@Hh+(df/ct)@Jt; A = (dx/ct)[:, :, None]*Jt[None]; H = Hh+2*np.einsum('nia,ij,njb->nab', A, cv, A, optimize=True)
            if s.ee: f, df, ddf = f_lowE(pe+x@Je.T); v = v+f; g = g+df@Je; H = H+np.einsum('ni,ia,ib->nab', ddf, Je, Je, optimize=True)
            if s.tau: t, e = s.tau; v = v+((x[:, 3]+tau0-t)/e)**2; g[:, 3] += 2*(x[:, 3]+tau0-t)/e**2; H[:, 3, 3] += 2/e**2
            b = v < best; best = np.where(b, v, best); bx[b] = x[b]; x = bx+np.linalg.solve(H, -g[:, :, None])[:, :, 0] if b.all() else np.where(b[:, None], x-np.linalg.solve(H, g[:, :, None])[:, :, 0], (x+bx)/2)
        return (best, bx, H) if full else best
L = Like(); Yo = (L.W@X)[None]; z28 = np.zeros((1, 28)); one = np.ones_like(KS)
th = np.array([.02236, .1202, 1.0409, .0544, 3.045, .9649])
for i in range(3): TR = allT(th); sJ = lin(TR, th, one); c, x, _ = L.fit(sJ, Yo, z28, th[3], full=True); say(f'LCDM step {i}: chi2 = {c[0]:.2f}  shift/step = {np.round(x[0][:6]/step, 2)}'); th = th+x[0][:6]
TR = allT(th); sJ = lin(TR, th, one); c0, x0, _ = L.fit(sJ, Yo, z28, th[3], full=True); s0 = sJ[0]
say('LCDM best fit:', dict(zip(names, np.round(np.r_[th, 1+x0[0][6]], 5))), f'chi2 = {c0[0]:.2f}  H0 = {TR[0].Params.H0:.2f}')
r = L.W@(X-s0[:NH]); say(f'   plik_lite {r@r:.1f} / {NH}, low TT {f_lowT(np.log(s0[NH:NH+28])[None])[0][0]-off:.2f}, low EE {f_lowE(s0[None, NH+28:])[0][0]:.2f}')
for q in ('lowT', 'lowE', 'pliklite'):                                                   # Cobaya wants a version file; only a data folder unpacked by hand lacks it
    v = f'{D}planck_2018_{q}_native/version.dat'
    if not os.path.exists(v): open(v, 'w').write('v1'); say('   wrote the missing file', v)
try:                                                                                      # cross-check with Cobaya's own likelihood classes
    from cobaya.likelihoods.planck_2018_lowl.TT import TT; from cobaya.likelihoods.planck_2018_lowl.EE import EE as cEE; from cobaya.likelihoods.planck_2018_highl_plik.TTTEEE_lite_native import TTTEEE_lite_native as PL
    spec(TR[0], th[4], th[5], one); cl = TR[0].get_total_cls(LMAX, CMB_unit='muK'); a = PL({}, packages_path=PK).get_chi_squared(0, cl[:, 0], cl[:, 3], cl[:, 1], 1.); b = -2*TT({}, packages_path=PK).log_likelihood(cl[:, 0]); e = -2*cEE({}, packages_path=PK).log_likelihood(cl[:, 1]); say(f'   the same from Cobaya: {a:.1f}, {b:.2f}, {e:.2f}')
except Exception as ex: say('   Cobaya cross-check failed:', repr(ex)[:300])
# ---- models ----------------------------------------------------------------------------------------------------------
xi = lambda k0, x: np.arctan(KS/k0+np.tan(x+np.pi/2-1))-np.pi/2+1
k0s = np.logspace(-5, -1, 41); x0s = np.array([.001, .1, .2, .3, .4, .5, .6, .7, .8, .9, .95, .99]); kci = np.logspace(1, 5, 81); als = np.linspace(0, 1, 21)
f = WORK+'/deficit_grid.npz'; win = (KS > .003) & (KS < .2)
def absorb(D): b, a = np.polyfit(np.log(KS[win]/.05), np.log(D[win]), 1); return -a, -b       # power law part of D: moved into A_s, n_s before linearising
if os.path.exists(f) and np.allclose(np.load(f)['th'], th, atol=1e-7): z = np.load(f); SA, JA, SB, JB = z['SA'], z['JA'], z['SB'], z['JB']
else:
    A = [lin(TR, th, xi(a, b), *absorb(xi(a, b))) for a in k0s for b in x0s]; say(f'   grid A done, {time.time()-t0:.0f} s')
    Bm = [lin(TR, th, np.where(KS <= 1/q, a, 1.)) for q in kci for a in (0., .5)]; say(f'   grid B done, {time.time()-t0:.0f} s')
    SA, JA, SB, JB = np.array([a[0] for a in A]), np.array([a[1] for a in A]), np.array([a[0] for a in Bm]), np.array([a[1] for a in Bm]); np.savez(f, th=th, SA=SA, JA=JA, SB=SB, JB=JB)
labA = [(a, b) for a in k0s for b in x0s]; labB = [(q, a) for q in kci for a in als]
def modB(i):
    q, a = divmod(i, als.size); a = als[a]; m = lambda V, o: V[2*q]*(2*a-1)*(a-1)+V[2*q+1]*4*a*(1-a)+o*a*(2*a-1); return m(SB, s0), m(JB, sJ[1])
modA = lambda i: (SA[i], JA[i])
# ---- simulations -----------------------------------------------------------------------------------------------------
rng = np.random.default_rng(20261217); cL = np.linalg.cholesky(np.linalg.inv(cv)); C0 = s0[NH:NH+28]
def pivots(N):
    """ln(C_draw/C0): a mock low-l likelihood is L(C) = L_obs(C*C_draw/C0); C_draw from L_obs with a flat prior in ln C."""
    inv = lambda x: np.array([np.interp(x[:, i], tabs[0, i], U0[i]+dU[i]*np.arange(NU)) for i in range(28)]).T
    x = mu+rng.normal(size=(N, 28))@cL.T; u = inv(x)
    for _ in range(400): y = mu+np.sqrt(1-.16)*(x-mu)+.4*rng.normal(size=(N, 28))@cL.T; v = inv(y); a = np.log(rng.random(N)) < (u-v).sum(1); x[a] = y[a]; u[a] = v[a]
    return u-np.log(C0)
lr = pivots(NS); Z = rng.normal(size=(NS, NH)); sims = s0[:NH]+Z@np.linalg.cholesky(C).T
say(f'   simulated low-l power / LCDM, mean at l = 2, 5, 10, 29: {np.round(np.exp(-lr).mean(0)[[0, 3, 8, 27]]*(musig/C0)[[0, 3, 8, 27]], 3)} (should be near 1)')
def run(L, tag, obs_only=False):
    Yo = (L.W@X[L.use])[None]; Ys = sims[:, L.use]@L.W.T; Y = np.r_[Yo, Ys]; R = np.r_[z28, lr]; base = L.fit(sJ, Y, R, th[3]); out = {}
    for nm, lab, mod in (('A (Colin-Valentini)', labA, modA), ('B (jump)', labB, modB)):
        best = np.full(len(Y), np.inf); obs = np.zeros(len(lab))
        for i in range(len(lab)): v = L.fit(mod(i), Y, R, th[3]+0.); obs[i] = v[0]; best = np.minimum(best, v)
        d = np.maximum(base-best, 0); i = obs.argmin(); say(f'{tag} {nm}: chi2(LCDM) = {base[0]:.2f}, best {lab[i][0]:.3g}, {lab[i][1]:.3g}, delta chi2 = {d[0]:.2f}, p = {(d[1:] >= d[0]).mean():.4f} ({NS} sims; null median {np.median(d[1:]):.2f}, 95% {np.quantile(d[1:], .95):.2f})   [{time.time()-t0:.0f} s]'); out[nm[0]] = (base[0]-obs, i, d)
    return out
o = run(L, 'PRIMARY'); np.savez(WORK+'/deficit_result.npz', A=o['A'][0], B=o['B'][0], nullA=o['A'][2], nullB=o['B'][2], k0s=k0s, x0s=x0s, kci=kci, als=als)
# ---- direct CAMB check of both best models ------------------------------------------------------------------------------
def direct(F, x, dA=0., dn=0.):
    p = np.r_[th, 1.]+x; p[4] += dA; p[5] += dn; out = []
    for b in (1., 4.): s = spec(transfers(p[:6], b), p[4], p[5], F); r = L.W@(X-s[:NH]/p[6]**2); out.append(r@r+((p[6]-1)/.0025)**2+f_lowT(np.log(s[NH:NH+28]/p[6]**2)[None])[0][0]-off+f_lowE(s[None, NH+28:]/p[6]**2)[0][0])
    return p, out
_, cc = direct(one, x0[0]); say(f'direct CAMB, LCDM: chi2 = {cc[0]:.2f} (finer l sampling {cc[1]:.2f}), linearised {c0[0]:.2f}')
for nm, lab, mod in (('A', labA, modA), ('B', labB, modB)):
    i = o[nm][1]; v, x, _ = L.fit(mod(i), Yo, z28, th[3], full=True); F = xi(*lab[i]) if nm == 'A' else np.where(KS <= 1/lab[i][0], lab[i][1], 1.); p, c = direct(F, x[0], *(absorb(F) if nm == 'A' else (0, 0)))
    say(f'direct CAMB, best {nm} {np.round(lab[i], 6)}: chi2 = {c[0]:.2f} (finer {c[1]:.2f}), linearised {v[0]:.2f}; parameters', dict(zip(names, np.round(p, 4))))
# ---- secondary -------------------------------------------------------------------------------------------------------
run(Like(slice(0, 215), False, (.0544, .0073)), 'secondary, TT only + tau prior')
ld = lambda H: np.linalg.slogdet(H)[1]; _, _, H0 = L.fit(sJ, Yo, z28, th[3], full=True); lb = np.zeros(len(labB))
for i in range(len(labB)): v, _, H = L.fit(modB(i), Yo, z28, th[3], full=True); lb[i] = -.5*(v[0]-c0[0])-.5*(ld(H[0])-ld(H0[0]))
g = np.exp(lb).reshape(81, 21); ia = np.trapezoid(g, als, axis=1); I = np.trapezoid(ia, np.log(kci)); lo = (I+18-np.log(1e5))/19       # 1/k_c > 1e5 Mpc: ratio 1; 1/k_c < 10 Mpc (degenerate with A_s): between 0 and 1
say(f'Bayes factor jump / LCDM, prior -1 < ln(1/k_c) < 18, 0 < alpha < 1: between {lo:.2f} and {lo+(np.log(10)+1)/19:.2f}; largest alpha-averaged value {ia.max():.2f} at 1/k_c = {kci[ia.argmax()]:.0f} Mpc')
