# The exact boundary between no-signalling and superluminal signalling

Lean 4 / Mathlib proofs of *how much* superluminal signalling a given departure from quantum mechanics would allow: nonlinear evolution, or
pilot-wave ensembles with ρ ≠ |ψ|². Nothing here shows that superluminal communication is possible. The theorems give the exchange rate between a
hypothetical deviation and the signal it would cause.

**Status.** Every theorem below is checked by Lean 4.33.1 without `sorry`, using only the axioms `propext`, `Classical.choice`,
`Quot.sound`. Proofs, code and audit were written by Claude (Anthropic) under human direction. **No expert has reviewed the physics, the
choice of definitions or the novelty claims.** Corrections are welcome as issues.

## Main results

| | Statement | Lean |
|---|---|---|
| 1 | A yes/no device is an arbitrary function of the pure state. The supremum of the signal over the protocols described below is 2 × the distance to the nearest linear function ⟨ψ\|E\|ψ⟩, E self-adjoint, in any Hilbert space. If the signal is at most ε, a genuine effect 0 ≤ F ≤ 1 lies within ε/(1+ε), sharp for dim H ≥ 2 and ε < 1 | `exact_boundary`, `max_signal_eq`, `near_effect_of_weak_signal`, `effect_constant_sharp` |
| 2 | A norm-preserving evolution never signals ⇔ up to state-dependent phases it is constant, a linear isometry or an antilinear isometry. No continuity or finite dimension assumed | `silent_structure` |
| 3 | Many outcomes: nonlinearity can hide. Distance / signal is always ≥ 1/2, and ≥ ln(n)/32 for explicit devices with n modes, so there is no dimension-free bound | `multi_outcome_lower`, `no_dimension_free_bound` |
| 4 | Deterministic hidden-variable models with two settings and two outcomes per side and a non-signalling equilibrium: at total variation distance τ from equilibrium the signal is ≤ 2τ. If the CHSH value is S > 2, this is attained for τ ≤ (S−2)/16, and the threshold is optimal. For densities the maximum is min(2τ, p + τ, 1), where p > 0 is the equilibrium weight of the upward flips of Alice's or Bob's outcome | `signal_le_measure`, `nonequilibrium_signals`, `threshold_optimal`, `max_signal_curve` |
| 5 | An exactly solvable pilot-wave model of one Bell test: one-dimensional pointers, impulsive measurements, Bob first. Guidance equation, trajectories, Born rule and S = 2√2 are derived. Among densities within distance τ of \|ψ\|² the largest signal from Bob to Alice, who measures σ_x, is min(2τ, √2/4 + τ, 1); the other signals of this experiment vanish | `bohm_signal_curve`, `bohm_trajectory_signal`, `bohmBell_other_silent` |

**Illustrations** (elementary or textbook facts, formalised for completeness). The qubit evolution exp(−iη⟨σ_z⟩σ_z) signals for every small η ≠ 0: some
protocol gives exactly sin(√2 η)/(2√2), none gives more than 2|η| (`kerr_signal`, `kerr_signal_le`). Random collapse with finitely many branches
ΣL_k†L_k = 1 is nonlinear in each run and never signals; this includes the jump probabilities 1 − e^(−Γt) of the Diósi–Penrose model, where Γ is
just a number (`collapse_model_silent`, `dp_silent`). Devices that see only the reduced density matrix never signal (`reduced_device_silent`).

## Assumptions that matter

- **Instant collapse.** Bob's measurement at once gives Alice a pure conditional state, and her device acts on it.
- **Protocols.** Alice and Bob share a pure entangled state in H ⊗ ℂⁿ, n finite and arbitrary. Bob chooses one of two orthonormal bases. Any two finite
  ensembles of pure states with the same density matrix arise this way (`exists_protocol`), so rank-one POVMs add nothing. Mixed conditional states
  (a mixed shared state, coarse POVMs) are outside the model, and so is a system at Alice's side entangled with the input of the device.
- **Vectors and rays.** Devices are written as functions of unit *vectors*. The theorems hold for all such functions. A physical device ignores the phase,
  f(cψ) = f(ψ); then Alice's statistics depend only on Bob's projectors (`aliceProb_physical`). For a function that reads the phase, the formal "signal"
  also counts unobservable phases of Bob's basis vectors. The devices behind the sharpness in result 1 and behind result 3 ignore the phase.
- **Free choice.** Hidden variables are independent of the settings.
- **Idealisations.** The pilot-wave model neglects the free motion of the pointers and fixes the order of measurements. It is not a theorem about general
  Bohmian trajectories. For collapse there is no continuous stochastic equation and no derivation of Γ from gravity.

## What is known and what may be new

A targeted literature search was made, not an exhaustive one.

- Result 1: the qualitative statement is due to Gisin (1989) and Simon, Bužek, Gisin (2001). Cuesta and Wolf ([1812.10019](https://arxiv.org/abs/1812.10019)) use the
  same Hahn–Banach argument for functions on pure states. The exact constants may be new.
- Result 2 is close to Wigner's theorem without bijectivity (Bargmann; Gehér, [1407.0527](https://arxiv.org/abs/1407.0527)). Wilson and Ormrod
  ([2305.20063](https://arxiv.org/abs/2305.20063)) derive linearity from a stronger locality requirement in finite dimension.
- Result 3: the mechanism, a logarithmic nonlinearity that looks almost linear in high dimension, is known from Kalton–Peck maps and from
  Cuesta–Wolf, Theorem 3. That no dimension-free bound exists is essentially known too: up to a constant factor the ratio is the constant K⁽¹⁾[X, ℓ₁ᵐ] for
  1-linear maps, X being the Hermitian matrices with the trace norm, and its unboundedness follows from Cabello Sánchez and Castillo, *Homological Methods in
  Banach Space Theory* (Cambridge, 2023), Propositions 5.2.18, 5.2.20 and 5.2.22 with Lemma 5.2.15 (our deduction, not checked in Lean). What may be new is the explicit
  device, the bound ln(n)/32, and the version for outcome probabilities and signals. We found no growth rate there, but did not read the whole book.
- Result 4: Valentini ([quant-ph/0106098](https://arxiv.org/abs/quant-ph/0106098)) proved the qualitative theorem. The underlying bound on the weight of nonlocal dependence,
  (S−2)/2 (`sum_flip_ge`), is the number found by Pironio ([quant-ph/0304176](https://arxiv.org/abs/quant-ph/0304176)) for communication; see also Hall
  ([1006.3680](https://arxiv.org/abs/1006.3680)). The curve and the threshold may be new.

## Open question

How fast can the ratio in result 3 grow? Between ln(n)/32 (proved in Lean) and √(n/2) (paper argument). See `left-to-solve-proposal.md`.

## Check it yourself

```
cd lean
lake exe cache get
lake build                              # prints the axioms of every main theorem
bash ../check.sh                        # no sorry, no extra axioms, runs all files of Audit/
```

`Audit/Exact.lean`, `ExactNew.lean` and `ExactMore.lean` restate 17 statements with Mathlib definitions, so they can be read without the project's own
definitions (one exception is marked in `Audit/README.md`).

## Appendix: numerics

These are illustrations and a null search with limited power, not new physical results.

**Relaxation to the Born rule** (pilot-wave dynamics in a 2D box, a reproduction of Valentini–Westman). With 16 modes and 32² cells the
relaxation time is 5.44 ± 0.22 (8 phase sets). It depends strongly on the number of modes (about 10 for 9 modes, 1.9 for 36), and almost no relaxation
happens with 4 modes. For two entangled particles the superluminal signal decays together with the nonequilibrium, within the bound of result 4.

**Search in Planck 2018 data.** Test statistics and thresholds were written down before the analysis (`numerics/PREREG.md`). No evidence found:

| Test | p |
|---|---|
| Colin–Valentini power deficit, six ΛCDM parameters refitted | 0.47 |
| Sharp drop of primordial power below k_c (best: 15 % at 1/k_c ≈ 400 Mpc) | 0.16 |
| Dipolar modulation with the templates of arXiv:1510.02523, ℓ = 2–64 | 0.11 |
| Quadrupolar anisotropy, same templates | 0.97 |

A null result here is not an exclusion. In simulated skies (made after the analysis, `numerics/cmb_deficit_power.py`) a 40 % drop at 400 Mpc
passes the threshold p < 0.0125 in 99 % of cases, but a 20 % drop in only 35 %. Anisotropy amplitudes below roughly 0.1–0.2 are beyond the reach of
the test. The likelihood is linearised in the cosmological parameters around the best fit; no MCMC or nested sampling was run. The dipolar test uses a real
version of the templates, because the original ℓ–(ℓ+1) term vanishes for a real sky; it overlaps with the known hemispherical asymmetry.

Usage is in the file headers of `numerics/`. Maps and likelihood files are not included. They come from the
[Planck Legacy Archive](https://pla.esac.esa.int) and [CobayaSampler/planck_native_data](https://github.com/CobayaSampler/planck_native_data).

`RESULT.md` is the full report (in Russian).

## References

Gisin, Helv. Phys. Acta 62, 363 (1989); Simon, Bužek, Gisin, PRL 87, 170405 (2001); Valentini, [quant-ph/0106098](https://arxiv.org/abs/quant-ph/0106098),
[quant-ph/0112151](https://arxiv.org/abs/quant-ph/0112151), [1510.02523](https://arxiv.org/abs/1510.02523); Vitenti, Peter, Valentini, [1901.08885](https://arxiv.org/abs/1901.08885);
Bielińska, Eckstein, Horodecki, [2412.20854](https://arxiv.org/abs/2412.20854); Cuesta, [1907.05733](https://arxiv.org/abs/1907.05733); Kalton–Roberts (1983);
Kochanek, [1208.4755](https://arxiv.org/abs/1208.4755).

## Acknowledgement

Based on observations obtained with [Planck](https://www.esa.int/Planck), an ESA science mission with instruments and contributions directly funded
by ESA Member States, NASA, and Canada.

## Licence

Apache License 2.0, see `LICENSE`.
