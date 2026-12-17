"""Statistical anisotropy of the CMB (tests D3-L1 and D3-L2 of PREREG.md).
Quadratic estimator of P(k,khat) = P(k)[xi + sum_i f_i(x) g_i(khat)], x = 2k/H0, f_1 = x/(1+(c1 x+c2)^2), f_2 = 1/(1+(c1 x+c2)^2),
f_3 = 1 (arXiv:1510.02523, c1 = 0.5, c2 = 3), with g_i a dipole (L=1) or quadrupole (L=2), compared with isotropic masked simulations.
Usage: cmb_anisotropy.py THEORY_FILE RAW_DIR WORK_DIR selftest | run [NSIMS]      (RAW_DIR: Planck FITS files; needs ducc0, astropy, camb)"""
import sys, os, numpy as np, ducc0, camb
from scipy import sparse
THEORY, RAW, WORK, MODE = sys.argv[1:5]; NS = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
LM, LS, LW, NSIDE, NT = 64, 256, 190, 128, 4
geom = lambda n: ducc0.healpix.Healpix_Base(n, "RING").sht_info()
nalm = lambda L: (L+1)*(L+2)//2
def synth(alm, L, n): return ducc0.sht.synthesis(alm=np.atleast_2d(alm), spin=0, lmax=L, nthreads=NT, **geom(n))[0]
def anal(m, L, n): return ducc0.sht.adjoint_synthesis(map=np.atleast_2d(m), spin=0, lmax=L, nthreads=NT, **geom(n))[0]*4*np.pi/(12*n*n)
def lm(L): l = np.concatenate([np.arange(m, L+1) for m in range(L+1)]); m = np.concatenate([np.full(L+1-m, m) for m in range(L+1)]); return l, m
def vec(n): b = ducc0.healpix.Healpix_Base(n, "RING"); return b.pix2vec(np.arange(12*n*n))

# ---- templates -------------------------------------------------------------------------------------------------------
idx = lambda l, m: l*l+l+m
def couplings(L):
    """n_x, n_y, n_z as matrices on full (l,m) vectors up to L+2 (so that products are exact up to L)."""
    K = L+2; r, c, zv, pv = [], [], [], []
    A = lambda l, m: np.sqrt((l*l-m*m)/(4.*l*l-1)); up = [[], [], []]; zz = [[], [], []]
    for l in range(K+1):
        for m in range(-l, l+1):
            if l < K:
                zz[0].append(idx(l+1, m)); zz[1].append(idx(l, m)); zz[2].append(A(l+1, m))                       # cos Y_lm
                up[0].append(idx(l+1, m+1)); up[1].append(idx(l, m)); up[2].append(-np.sqrt((l+m+1)*(l+m+2)/((2*l+1.)*(2*l+3))))
            if l > 0 and abs(m) <= l-1: zz[0].append(idx(l-1, m)); zz[1].append(idx(l, m)); zz[2].append(A(l, m))
            if l > 0 and abs(m+1) <= l-1: up[0].append(idx(l-1, m+1)); up[1].append(idx(l, m)); up[2].append(np.sqrt((l-m)*(l-m-1)/((2*l-1.)*(2*l+1))))
    n = (K+1)**2; Z = sparse.csr_matrix((zz[2], (zz[0], zz[1])), (n, n)).astype(complex); U = sparse.csr_matrix((up[2], (up[0], up[1])), (n, n)).astype(complex)
    return (U+U.getH())/2, (U-U.getH())/2j, Z                                                                     # U = (n_x + i n_y)
def transfer():
    p = camb.set_params(H0=67.36, ombh2=0.02237, omch2=0.1200, tau=0.0544, As=2.1e-9, ns=0.9649, lmax=400); p.set_accuracy(lSampleBoost=50)
    d = camb.get_results(p); t = d.get_cmb_transfer_data('scalar')
    ls = t.L; k = t.q; T = t.delta_p_l_k[0]; P = 2.1e-9*(k/0.05)**(0.9649-1); x = 2*k/(67.36/299792.458)
    i = [int(np.where(ls == l)[0][0]) for l in range(2, LM+1)]; T = T[i]; w = np.gradient(np.log(k))*P; f1 = x/(1+(.5*x+3)**2); f2 = 1/(1+(.5*x+3)**2)
    return [np.einsum('ak,bk,k->ab', T, T, w*f) for f in (f1, f2, np.ones_like(x))]
def templates(L):
    N = couplings(LM); n = (LM+1)**2; F = transfer(); out = []
    if L == 1: ops = [("x", N[0]), ("y", N[1]), ("z", N[2])]
    else:
        pr = lambda a, b: (N[a]@N[b]+N[b]@N[a])/2
        ops = [("xy", pr(0, 1)), ("yz", pr(1, 2)), ("xz", pr(0, 2)), ("xx-yy", pr(0, 0)-pr(1, 1)), ("2zz-xx-yy", 2*pr(2, 2)-pr(0, 0)-pr(1, 1))]
    l = np.floor(np.sqrt(np.arange(n))).astype(int); lab = []
    for i, f in enumerate(F):
        g = np.zeros((LM+1, LM+1)); g[2:, 2:] = f/np.sqrt(np.outer(np.diag(F[2]), np.diag(F[2])))                 # in units of sqrt(C_l C_l')
        for name, O in ops:
            O = O.tocsr()[:n, :n].tocoo(); keep = (l[O.row] >= 2) & (l[O.col] >= 2) & (np.abs(O.data) > 1e-14); r, c = O.row[keep], O.col[keep]
            dl = np.abs(l[r]-l[c]); s = np.where(dl == 2, -1., 1.)                                                   # i^(l'-l); for L=1 the real form (PREREG)
            out.append(sparse.csr_matrix((O.data[keep]*g[l[r], l[c]]*s, (r, c)), (n, n))); lab.append((i+1, name))
    return out, lab
l_, m_ = lm(LM); fl = idx(l_, m_); fn = idx(l_, -m_)
def full(a): v = np.zeros((LM+1)**2, complex); v[fl] = a; v[fn] = np.where(m_ % 2, -1, 1)*np.conj(a); return v

# ---- sky -------------------------------------------------------------------------------------------------------------
th = np.loadtxt(THEORY); Cl = np.zeros(LS+1); Cl[2:] = th[:LS-1, 1]*2*np.pi/(th[:LS-1, 0]*(th[:LS-1, 0]+1)); assert th[0, 0] == 2
lS, mS = lm(LS); sS = np.sqrt(Cl[lS])
def rand(rng): z = rng.normal(size=(2, lS.size)); return sS*np.where(mS == 0, z[0], (z[0]+1j*z[1])/np.sqrt(2))
def mask_alm():
    f = WORK+'/mask_alm.npy'
    if os.path.exists(f): return np.load(f)
    M = read('COM_Mask_CMB-common-Mask-Int_2048_R3.00.fits', 0, NSIDE); b = (M > .5).astype(float); L = LW
    sm = lambda x, deg: synth(anal(x, L, NSIDE)*np.exp(-lm(L)[0]*(lm(L)[0]+1)*(np.radians(deg)/2.3548)**2/2), L, NSIDE)
    e = (sm(b, 4.) > .9).astype(float); a = anal(e, L, NSIDE)*np.exp(-lm(L)[0]*(lm(L)[0]+1)*(np.radians(2.)/2.3548)**2/2); np.save(f, a); return a
def read(name, col, nout=None):
    """One column of a Planck FITS map, converted to RING order (and averaged down to nout)."""
    from astropy.io import fits
    with fits.open(RAW+'/'+name, memmap=True) as h:
        d = h[1].data; n = h[1].header['NSIDE']; nest = h[1].header['ORDERING'].strip().upper().startswith('NEST'); c = h[1].columns.names[col]; print('  ', name, h[1].columns.names, n, 'NEST' if nest else 'RING', '->', c, flush=True)
        m = np.empty(12*n*n, np.float32); s = 1 << 20
        v = d[c]; assert v.ndim == 1 and v.size == m.size, v.shape
        for i in range(0, m.size, s): m[i:i+s] = v[i:i+s]
        del v, d
    assert np.isfinite(m).all() and np.abs(m).max() < 1e20
    if nest:
        if nout: r = (n//nout)**2; m = m.reshape(-1, r).mean(1); n = nout
        b = ducc0.healpix.Healpix_Base(n, "NEST"); o = np.empty_like(m)
        for i in range(0, m.size, 1 << 20): j = np.arange(i, min(i+(1 << 20), m.size)); o[b.nest2ring(j)] = m[j]
        m = o
    return m
def pseudo(T, W, V, n):
    """Filtered pseudo-a_lm (W T with monopole and dipole fitted out, divided by sqrt C_l)."""
    A = np.vstack([np.ones(len(W)), V.T]); G = (A*W)@A.T; T = T-np.linalg.solve(G, (A*W)@T)@A
    a = anal(W*T, LM, n); return np.where(l_ >= 2, a/np.sqrt(np.maximum(Cl[l_], 1e-99)), 0)
def pseudo_big(T, wa, n):
    """Same as pseudo for one full-resolution map, in single precision and by chunks (memory)."""
    w = synth(wa.astype(np.complex64), LW, n); b = ducc0.healpix.Healpix_Base(n, "RING"); G = np.zeros((4, 4)); r = np.zeros(4); st = 1 << 20
    A = lambda i: np.vstack([np.ones(min(st, T.size-i)), b.pix2vec(np.arange(i, min(i+st, T.size))).T])
    for i in range(0, T.size, st): x = A(i); y = x*w[i:i+st]; G += y@x.T; r += y@T[i:i+st]
    c = np.linalg.solve(G, r); print('   monopole, dipole removed (muK):', np.round(c, 2))
    for i in range(0, T.size, st): T[i:i+st] = (T[i:i+st]-c@A(i))*w[i:i+st]
    return np.where(l_ >= 2, anal(T, LM, n)/np.sqrt(np.maximum(Cl[l_], 1e-99)), 0)
def white(a, ref):                                          # secondary: rescale each l to the mean simulated power
    p = np.bincount(l_, np.abs(a)**2*np.where(m_ == 0, 1, 2)); return a*np.sqrt(ref/np.maximum(p, 1e-99))[l_]
class Est:
    def __init__(s, L): s.T, s.lab = templates(L); s.S = None
    def q(s, a, lmax=LM): v = full(np.where(l_ <= lmax, a, 0)); return np.array([np.vdot(v, M@v).real for M in s.T])
stat = lambda q, mu, Si: np.einsum('...i,ij,...j', q-mu, Si, q-mu)

if MODE == 'selftest':
    # full-sky check of the coupling matrices, then null and injection tests with a toy galactic cut
    E = {L: Est(L) for L in (1, 2)}; V = vec(NSIDE); rng = np.random.default_rng(7)
    N = couplings(LM); a = rand(rng); k = lS <= LM; b = a[k]; Tm = synth(b, LM, NSIDE); z2 = anal(Tm*V[:, 0]*V[:, 2], LM, NSIDE); n = (LM+1)**2
    o = ((N[0]@N[2]+N[2]@N[0])/2).tocsr()[:n, :n]@full(b); sel = l_ <= LM-2; print('coupling check', np.abs(full(z2)[fl][sel]-o[fl][sel]).max()/np.abs(o).max())
    W = 1/(1+np.exp(-(np.abs(V[:, 2])-.3)/.03))
    for L in (1, 2):
        e = E[L]; sims = np.array([e.q(pseudo(synth(rand(rng), LS, NSIDE), W, V, NSIDE)) for _ in range(NS)]); h = NS//2; mu = sims[:h].mean(0); Si = np.linalg.inv(np.cov(sims[:h].T)); s0 = stat(sims[h:], mu, Si)
        new = np.array([stat(e.q(pseudo(synth(rand(rng), LS, NSIDE), W, V, NSIDE)), mu, Si) for _ in range(400)]); p = np.array([(s0 >= x).mean() for x in new])
        print(f'L={L}: null p-values in fifths', np.histogram(p, 5, (0, 1))[0], flush=True)
        M = e.T[-1]; si = np.sqrt(Cl[2:LM+1]).min()
        for eps in (.05, .1, .2, .4):
            ps = []
            for _ in range(60):
                a = rand(rng); u = np.where(l_ >= 2, a[k]/np.sqrt(np.maximum(Cl[l_], 1e-99)), 0); v = full(u); u = u+eps/2*(M@v)[fl]; a[k] = u*np.sqrt(Cl[l_])
                ps.append((s0 >= stat(e.q(pseudo(synth(a, LS, NSIDE), W, V, NSIDE)), mu, Si)).mean())
            print(f'   injected scale-free {e.lab[-1][1]} amplitude {eps}: median p = {np.median(ps):.4f}', flush=True)
else:
    V = vec(NSIDE); wa = mask_alm(); W = synth(wa, LW, NSIDE); fs = W.mean(); print(f'f_sky = {fs:.3f}, f_sky,eff = {W.mean()**2/(W**2).mean():.3f}, min W = {W.min():.4f}')
    sky = {}
    for name in ('commander', 'smica'):
        f = WORK+f'/alm_{name}.npy'
        if not os.path.exists(f):
            from astropy.io import fits
            F = f'COM_CMB_IQU-{name}_2048_R3.00_full.fits'
            with fits.open(RAW+'/'+F, memmap=True) as h: c = h[1].columns.names.index('I_STOKES_INP')
            T = read(F, c); T *= 1e6; np.save(f, pseudo_big(T, wa, 2048)); del T
        sky[name] = np.load(f)
    E = {L: Est(L) for L in (1, 2)}; rng = np.random.default_rng(20261217); A = np.array([pseudo(synth(rand(rng), LS, NSIDE), W, V, NSIDE) for _ in range(2*NS)])
    ref = np.bincount(l_, (np.abs(A)**2).mean(0)*np.where(m_ == 0, 1, 2)); d = {k: np.bincount(l_, np.abs(v)**2*np.where(m_ == 0, 1, 2))/np.maximum(ref, 1e-99) for k, v in sky.items()}
    print('power / LCDM, l = 2..10:', {k: np.round(v[2:11], 2) for k, v in d.items()}, ' mean l=2-64:', {k: round(v[2:].mean(), 3) for k, v in d.items()})
    for L in (1, 2):
        for tag, lmax, wh in (('PRIMARY l=2-64', LM, 0), ('l=2-20', 20, 0), ('l=2-64, power-normalised', LM, 1)):
            g = (lambda a: white(a, ref)) if wh else (lambda a: a); Q = np.array([E[L].q(g(a), lmax) for a in A]); mu = Q[:NS].mean(0); C = np.cov(Q[:NS].T); cor = np.linalg.cond(C/np.sqrt(np.outer(np.diag(C), np.diag(C)))); Si = np.linalg.inv(C); s0 = stat(Q[NS:], mu, Si)
            for name in sky:
                q = E[L].q(g(sky[name]), lmax); s = stat(q, mu, Si); r = [f'f{i+1}: {(stat(Q[NS:][:, j], mu[j], np.linalg.inv(C[np.ix_(j, j)])) >= stat(q[j], mu[j], np.linalg.inv(C[np.ix_(j, j)]))).mean():.3f}' for i in range(3) for j in [np.arange(i*len(mu)//3, (i+1)*len(mu)//3)]]
                print(f'L={L} {tag:26s} {name:9s} S = {s:6.2f} for {len(mu)} amplitudes, p = {(s0 >= s).mean():.4f}   single templates: {"  ".join(r)}   (cond {cor:.0e})', flush=True)
