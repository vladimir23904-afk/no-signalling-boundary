"""Summary of data/relax/ (produced by run_relax.sh): relaxation time, its stability, dependence on the number of modes, and the
decay of the superluminal signal.  Usage: analyse_relax.py [DIR]
Columns of neq/eq files: t, H and TV on 32^2 cells, lost points, H and TV on 16^2, H and TV on 64^2 cells."""
import sys, glob, os, re, numpy as np
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'relax')
rd = lambda p: [(os.path.basename(f)[:-4], np.loadtxt(f)) for f in sorted(glob.glob(os.path.join(D, p))) if len(open(f).readlines()) == 17]
col = {32: 1, 16: 4, 64: 6}; nbin = lambda c, N: c*c/(2*N)                        # plug-in bias of H for N points on c^2 cells
def tau(t, h, floor=0.01): k = h > floor; return -1/np.polyfit(t[k], np.log(h[k]), 1)[0] if k.sum() > 3 else np.nan
def line(tag, a, N): t = a[:, 0]; return f'{tag:18s} N={N:6d} lost={int(a[-1, 3]):3d}  ' + '  '.join(f'{c}^2: H {a[0, i]-nbin(c, N):.3f} -> {a[-1, i]-nbin(c, N):.3f}, tau {tau(t, a[:, i]-nbin(c, N)):5.2f}' for c, i in col.items())
M = rd('neq_s?.txt'); N = 40000; t = M[0][1][:, 0]
print(f'== main set, {len(M)} runs'); [print(line(n, a, N)) for n, a in M]
H = np.array([a[:, 1]-nbin(32, N) for _, a in M]); TV = np.array([a[:, 2] for _, a in M]); T = np.array([tau(t, h) for h in H])
print(f'tau(32^2) = {T.mean():.2f} +- {T.std(ddof=1)/np.sqrt(len(T)):.2f} (mean, s.e.), spread {T.min():.2f} .. {T.max():.2f};  from the mean H: {tau(t, H.mean(0)):.2f}')
print('    t    <H>    min    max   <TV>'); [print(f'{t[i]:6.2f} {H[:, i].mean():6.3f} {H[:, i].min():6.3f} {H[:, i].max():6.3f} {TV[:, i].mean():6.3f}') for i in range(0, 17, 2)]
E = rd('eq_s?.txt')
if E: h = np.array([a[:, 1]-nbin(32, 20000) for _, a in E]); v = np.array([a[:, 2] for _, a in E]); print(f'== control from |psi|^2, {len(E)} runs: |H - bias| <= {np.abs(h).max():.4f}, TV (sampling noise) {v.min():.3f} .. {v.max():.3f}, first / last {v[:, 0].mean():.3f} / {v[:, -1].mean():.3f}')
print('== stability, seed 1'); [print(line(n, a, int(m.group(1)) if (m := re.search(r'_n(\d+)', n)) else N)) for n, a in [x for x in M if x[0] == 'neq_s1']+rd('neq_s1_*.txt')]
print('== number of modes m^2 (seeds 1-4; N = 20000, for m = 4 N = 40000)')
for m in (2, 3, 4, 5, 6):
    R = [(n, a, 20000) for n, a in rd(f'neq_m{m}_s?.txt')] if m != 4 else [(n, a, N) for n, a in M[:4]]
    if R: h = np.array([a[:, 1]-nbin(32, k) for _, a, k in R]); x = np.array([tau(t, q) for q in h]); print(f'm = {m}: H(end)/H(0) = {np.round(h[:, -1]/h[:, 0], 3)}, tau = {np.round(x, 2)}, mean {np.nanmean(x):.2f}')
S, Q = rd('sig_neq_s?.txt'), rd('sig_eq_s?.txt')
if S:
    a = np.array([x for _, x in S]); z = np.array([x for _, x in Q]) if Q else None; n = [z[:, :, i].mean() for i in (1, 2, 3)] if Q else [0]*3
    print(f'== signal of B seen by A, {len(S)} runs.  Equilibrium (pure sampling noise): TV {n[0]:.3f}, signal {n[1]:.4f}, shift {n[2]:.4f}'+(f'; largest signal there {z[:, :, 2].max():.4f}' if Q else ''))
    print('  tw    TV    signal  shift'); [print(f'{a[0, i, 0]:6.2f} {a[:, i, 1].mean():6.3f} {a[:, i, 2].mean():7.4f} {a[:, i, 3].mean():7.4f}') for i in range(0, 17, 2)]
    b = a[:, :, 2]/(2*a[:, :, 1]); print(f'signal / (2 TV): largest {b.max():.3f} (theorem for exact measures: <= 1)')
    s = a[:, :, 2].mean(0)-n[1]; v = a[:, :, 1].mean(0)-n[0]; print(f'decay time of mean signal {tau(t, s, .005):.2f}, of mean TV {tau(t, v, .005):.2f} (noise level subtracted)')
