<!-- Text for the form https://lefttosolve.com/submit, field: Physics. -->

## Title

How well can a many-outcome quantum device hide its nonlinearity from no-signalling tests: log n or √n?

## The problem, stated precisely

Let $P_d$ be the set of unit vectors of $\mathbb C^d$ and $\Delta_m$ the probability simplex with $m$ vertices. A *device* is any function
$f:P_d\to\Delta_m$ (outcome probabilities after an arbitrary, possibly nonlinear, evolution and measurement). Write
$\|p-q\|_{TV}=\frac12\sum_x|p_x-q_x|$.

- **Signal.** $\varepsilon(f)=\sup\|\sum_i\lambda_i f(\psi_i)-\sum_j\mu_j f(\chi_j)\|_{TV}$ over all pairs of finite ensembles with the same density
  matrix, $\sum_i\lambda_i|\psi_i\rangle\langle\psi_i|=\sum_j\mu_j|\chi_j\rangle\langle\chi_j|$. This is the largest superluminal signal obtainable by steering.
- **Nonlinearity.** $D(f)=\inf_L\sup_{\psi\in P_d}\frac12\sum_{x=1}^m|f_x(\psi)-\langle\psi|L_x|\psi\rangle|$ over all $m$-tuples $L$ of Hermitian matrices.
- **Hiding constant.** $C(n)=\sup\{D(f)/\varepsilon(f)\}$ over all devices with $d\le n+1$, $m\le 2n$ and $\varepsilon(f)>0$.

**Question.** Determine the growth of $C(n)$ up to constant factors. In particular, is $C(n)=O(\log n)$, or is $C(n)\ge n^{c}$ for some $c>0$
and infinitely many $n$?

What would count as an answer: a proof of $C(n)\le K\log n$; or a family of devices with $D/\varepsilon\ge n^{c}$; or any other matching pair of bounds.

## Why it is still open

Known to us:

- *Lower bound* $C(n)\ge\frac1{32}\ln n$ for $n=4^r$, machine-checked in Lean 4 (device built from a Hadamard matrix and $\phi\ln|\phi|$, i.e. a
  Kalton–Peck type map).
- *Upper bound* $C(n)\le\frac12\lambda(\ell_1^{2n})\le\sqrt{n/2}$, where $\lambda$ is the absolute projection constant: $f$ has norm $\varepsilon$ on the
  kernel of $\ell_1(P_d)\to S_1^d$, so it extends with norm $\lambda\varepsilon$, and the difference is linear (paper argument, Kadec–Snobar).
- Trivial side: $D\ge\varepsilon/2$ for every device, and with two outcomes there is no hiding at all: $D=\varepsilon/2$ exactly (both in Lean 4).
- The same mechanism is known for maps between pure states: Cuesta and Wolf show that almost-symmetries can be far from linear in high dimension
  (a logarithmic spiral), and Cuesta bounds the distance from above with type and cotype constants. We do not see how to get the order of $C(n)$ from there.

The question is the finite-dimensional, quantitative form of an extension problem for the trace class with values in $\ell_1$. For real-valued
approximately affine functions the growth is understood (Laczkovich; Cabello Sánchez–Castillo–Kalton). We found no statement covering
$\ell_1$-valued maps on quantum states, but our literature search was not exhaustive: a specialist in twisted sums of Banach spaces may know the answer.

## References

- https://arxiv.org/abs/math/0505291 (Seven views on approximate convexity and the geometry of K-spaces)
- https://arxiv.org/abs/1307.4382 (Stability constants and the homology of quasi-Banach spaces)
- https://arxiv.org/abs/1208.4755 (Kochanek, stability of vector measures)
- https://arxiv.org/abs/1812.10019 (Cuesta, Wolf, Are almost-symmetries almost linear?)
- https://arxiv.org/abs/1907.05733 (Cuesta, (Co-)type and the linear stability of Wigner's symmetry theorem)
- M. Laczkovich, The local stability of convexity, affinity and of the Jensen equation, Aequationes Math. 58 (1999) 135–142
- C. Simon, V. Bužek, N. Gisin, Phys. Rev. Lett. 87, 170405 (2001) (no-signalling and linearity)
- https://github.com/vladimir23904-afk/no-signalling-boundary (Lean proofs of the lower bound and of the two-outcome case)

## Note added on 2026-12-17, after submission

This section is not part of the submitted text. Up to constant factors, $C(n)$ is the constant $K^{(1)}[X,\ell_1^{m}]$ for 1-linear maps, where $X$ is the space of
Hermitian matrices with the trace norm (F. Cabello Sánchez, J. M. F. Castillo, *Homological Methods in Banach Space Theory*, Cambridge University Press, 2023, Sections 3.8 and
5.2). That $C(n)$ is unbounded follows from Propositions 5.2.18, 5.2.20 and 5.2.22 and Lemma 5.2.15 there, since $\ell_2^n$ is complemented in $X$ uniformly in $n$ (our deduction). We found no
growth rate in the book, but did not read all of it. A simpler question of the same kind: how fast does $K^{(1)}[\ell_2^n,\ell_1^m]$ grow? Power growth there would give power
growth of $C(n)$.
