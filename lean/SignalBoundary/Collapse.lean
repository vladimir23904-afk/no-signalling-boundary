import SignalBoundary.Boundary

/-! # Two kinds of nonlinearity that do not signal

1. A device that sees only Alice's *reduced* density matrix never signals, however nonlinear it is.
   So the boundary of `exact_boundary` rests on the assumption that Bob's measurement leaves Alice's
   device with a pure conditional state.
2. Stochastic collapse of the GRW / Diósi–Penrose type (in discrete time) is nonlinear on every
   single run, but its ensemble average is linear, so it never signals. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Reduced-state devices are silent.**  Any function `D`, linear or not, of Alice's reduced
density matrix takes the same value for both choices of Bob. -/
theorem reduced_device_silent {α : Type*} (D : (H →L[ℂ] H) → α) (π : Protocol H) :
    D (∑ k, proj (collapse (π.b₀ k) π.Ψ)) = D (∑ k, proj (collapse (π.b₁ k) π.Ψ)) :=
  congrArg D (density_indep _ _ _)

/-- Probability of the outcome "yes" of the effect `E` after one random collapse: the branch `k`
occurs with probability `‖L k ψ‖²` and leaves the normalised state `L k ψ / ‖L k ψ‖`. -/
noncomputable def collapseProb {ι : Type*} [Fintype ι] (L : ι → H →L[ℂ] H) (E : H →L[ℂ] H) (ψ : H) :
    ℝ := ∑ k, ‖L k ψ‖ ^ 2 * born E (normalized (L k ψ))

lemma norm_sq_mul_born_normalized (E : H →L[ℂ] H) (v : H) :
    ‖v‖ ^ 2 * born E (normalized v) = born E v := by
  by_cases hv : v = 0
  · subst hv; simp [born]
  · rw [normalized, born_scale, Complex.norm_real, norm_inv, norm_norm, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_pow, one_mul]

/-- The branch probabilities sum to one. -/
lemma sum_branch [CompleteSpace H] {ι : Type*} [Fintype ι] (L : ι → H →L[ℂ] H)
    (hL : ∑ k, (ContinuousLinearMap.adjoint (L k)).comp (L k) = 1) (ψ : H) :
    ∑ k, ‖L k ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h : (inner ℂ ψ ((∑ k, (ContinuousLinearMap.adjoint (L k)).comp (L k)) ψ) : ℂ).re
      = ∑ k, ‖L k ψ‖ ^ 2 := by
    rw [sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (L k ψ)
  rw [← h, hL]; exact born_one ψ

/-- **Random collapse is silent.**  A collapse process with Kraus operators `L k`
(`∑ Lₖ* Lₖ = 1`) never signals, whatever effect is measured afterwards. -/
theorem collapse_model_silent [CompleteSpace H] {ι : Type*} [Fintype ι] (L : ι → H →L[ℂ] H)
    (hL : ∑ k, (ContinuousLinearMap.adjoint (L k)).comp (L k) = 1)
    (E : H →L[ℂ] H) (h0 : 0 ≤ E) (h1 : E ≤ 1) (π : Protocol H) :
    π.signal (collapseProb L E) = 0 := by
  let F : H →L[ℂ] H := ∑ k, (ContinuousLinearMap.adjoint (L k)).comp (E.comp (L k))
  have hF : ∀ ψ, collapseProb L E ψ = born F ψ := by
    intro ψ
    simp only [collapseProb, norm_sq_mul_born_normalized]
    simp only [born, F, sum_apply, inner_sum, Complex.re_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hle : ∀ v : H, born E v ≤ ‖v‖ ^ 2 := fun v => by
    have := born_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).2
      ((ContinuousLinearMap.le_def _ _).1 h1)) v
    rw [born_sub, born_one] at this; linarith
  have hI : ∀ ψ : H, ‖ψ‖ = 1 → collapseProb L E ψ ∈ Set.Icc 0 1 := by
    intro ψ hψ
    simp only [collapseProb, norm_sq_mul_born_normalized]
    refine ⟨Finset.sum_nonneg fun k _ => born_nonneg h0 _, ?_⟩
    calc ∑ k, born E (L k ψ) ≤ ∑ k, ‖L k ψ‖ ^ 2 := Finset.sum_le_sum fun k _ => hle _
      _ = 1 := by rw [sum_branch L hL, hψ, one_pow]
  have hEsa : IsSelfAdjoint E :=
    ((ContinuousLinearMap.nonneg_iff_isPositive E).1 h0).isSelfAdjoint
  have hFsa : IsSelfAdjoint F := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hE := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hEsa
    intro x y
    simp only [F, ContinuousLinearMap.coe_coe, sum_apply, sum_inner, inner_sum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_congr rfl fun k _ => hE _ _
  refine (no_signalling_iff_born _ hI).2 ⟨F, ?_, ?_, fun ψ _ => hF ψ⟩ π
  · exact nonneg_of_born hFsa fun ψ hψ => by rw [← hF]; exact (hI ψ hψ).1
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    refine nonneg_of_born ((IsSelfAdjoint.one _).sub hFsa) fun ψ hψ => ?_
    rw [born_sub, born_one, hψ, ← hF]; linarith [(hI ψ hψ).2]

/-! ### The Diósi–Penrose collapse of a superposition of mass configurations

`b i` are the distinguishable mass configurations and `Γ = E_G / ℏ` is the Diósi–Penrose rate (the
gravitational self-energy of the difference, the same for every pair here).  The collapse happens at
a random exponentially distributed moment, so by the time `t` it has occurred with probability
`1 - exp (-Γ t)`. -/

/-- Branches at time `t`: `none` — no collapse yet, `some i` — collapse onto `b i`. -/
noncomputable def dpBranch {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (Γ t : ℝ) :
    Option ι → H →L[ℂ] H
  | none => ((Real.sqrt (Real.exp (-(Γ * t))) : ℝ) : ℂ) • 1
  | some i => ((Real.sqrt (1 - Real.exp (-(Γ * t))) : ℝ) : ℂ) • proj (b i)

lemma dp_exp_le {Γ t : ℝ} (h : 0 ≤ Γ * t) : 0 ≤ 1 - Real.exp (-(Γ * t)) := by
  have := Real.exp_le_one_iff.2 (neg_nonpos.2 h); linarith

/-- **Statistics of the Diósi–Penrose model.**  The coherences decay as `exp (-Γ t)`; the collapsed
part occupies the configurations `b i` with the Born probabilities `|⟨b i, ψ⟩|²`. -/
theorem dp_prob {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) {Γ t : ℝ} (h : 0 ≤ Γ * t)
    (E : H →L[ℂ] H) (ψ : H) : collapseProb (dpBranch b Γ t) E ψ
      = Real.exp (-(Γ * t)) * born E ψ
        + (1 - Real.exp (-(Γ * t))) * ∑ i, ‖(inner ℂ (b i) ψ : ℂ)‖ ^ 2 * born E (b i) := by
  simp only [collapseProb, norm_sq_mul_born_normalized, Fintype.sum_option, dpBranch, smul_apply,
    one_apply_eq_self, born_scale, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (dp_exp_le h), proj, rankOne_apply,
    Finset.mul_sum]

/-- **The Diósi–Penrose collapse does not signal**, at any time and for any later measurement. -/
theorem dp_silent [CompleteSpace H] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) {Γ t : ℝ}
    (h : 0 ≤ Γ * t) (E : H →L[ℂ] H) (h0 : 0 ≤ E) (h1 : E ≤ 1) (π : Protocol H) :
    π.signal (collapseProb (dpBranch b Γ t) E) = 0 := by
  classical
  refine collapse_model_silent _ ?_ E h0 h1 π
  have sa : ∀ i, ContinuousLinearMap.adjoint (proj (b i)) = proj (b i) := fun i => by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [proj, inner_smul_left, inner_smul_right, mul_comm]
  ext v
  have e1 : ((Real.sqrt (Real.exp (-(Γ * t))) : ℝ) : ℂ) * ((Real.sqrt (Real.exp (-(Γ * t))) : ℝ) : ℂ)
      = (Real.exp (-(Γ * t)) : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.exp_pos _).le]
  have e2 : ((Real.sqrt (1 - Real.exp (-(Γ * t))) : ℝ) : ℂ)
      * ((Real.sqrt (1 - Real.exp (-(Γ * t))) : ℝ) : ℂ) = (1 - Real.exp (-(Γ * t)) : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (dp_exp_le h)]
  have bb : ∀ i, (inner ℂ (b i) (b i) : ℂ) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have a0 : (ContinuousLinearMap.adjoint (dpBranch b Γ t none)) (dpBranch b Γ t none v)
      = ((Real.exp (-(Γ * t)) : ℝ) : ℂ) • v := by
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [dpBranch, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← e1]
    ring
  have a1 : ∀ i, (ContinuousLinearMap.adjoint (dpBranch b Γ t (some i))) (dpBranch b Γ t (some i) v)
      = ((1 - Real.exp (-(Γ * t)) : ℝ) : ℂ) • ((inner ℂ (b i) v : ℂ) • b i) := by
    intro i
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [dpBranch, smul_apply, proj, rankOne_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, bb, ← e2, inner_conj_symm]
    ring
  rw [sum_apply, Fintype.sum_option]
  simp only [ContinuousLinearMap.comp_apply, a0, a1, one_apply_eq_self]
  have rep : ∑ i, (inner ℂ (b i) v : ℂ) • b i = v := by
    have := b.sum_repr v
    simpa only [b.repr_apply_apply] using this
  rw [← Finset.smul_sum, rep, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one,
    one_smul]

end SignalBoundary
