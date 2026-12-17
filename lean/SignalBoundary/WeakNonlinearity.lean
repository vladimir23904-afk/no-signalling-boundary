import SignalBoundary.Boundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Arbitrarily weak nonlinear evolution

Upper side: an evolution within `δ` of a linear isometry signals by at most `2δ`.
Lower side: the mean-field evolution `ψ ↦ exp(-iη⟨σ_z⟩σ_z) ψ` of a qubit signals by
`sin(√2 η)/(2√2) ≈ η/2`.  So the signal is proportional to the nonlinearity and has no threshold. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate TensorProduct

section general
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma born_abs_le [CompleteSpace H] {S : H →L[ℂ] H} (hS : ∀ v : H, |born S v| ≤ ‖v‖ ^ 2)
    (hsa : IsSelfAdjoint S) (a b : H) : |born S a - born S b| ≤ ‖a - b‖ * ‖a + b‖ := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hsa
  set q := a - b with hq
  set p := a + b with hp
  -- `born S a - born S b = Re ⟨q, S p⟩`
  have e1 : born S a - born S b = (inner ℂ q (S p) : ℂ).re := by
    have h1 : (inner ℂ b (S a) : ℂ).re = (inner ℂ a (S b) : ℂ).re := by
      have : inner ℂ (S b) a = inner ℂ b (S a) := hsym b a
      rw [← this, ← inner_conj_symm, Complex.conj_re]
    simp only [hq, hp, born, map_add, inner_sub_left, inner_add_right, Complex.add_re,
      Complex.sub_re]
    rw [h1]; ring
  have sym : ∀ x y : H, (inner ℂ y (S x) : ℂ).re = (inner ℂ x (S y) : ℂ).re := by
    intro x y
    have : inner ℂ (S y) x = inner ℂ y (S x) := hsym y x
    rw [← this, ← inner_conj_symm, Complex.conj_re]
  -- polarisation: `4 Re ⟨x, S y⟩ = born (x+y) - born (x-y)`
  have pol : ∀ x y : H, |(inner ℂ x (S y) : ℂ).re| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    intro x y
    have h4 : 4 * (inner ℂ x (S y) : ℂ).re = born S (x + y) - born S (x - y) := by
      simp only [born, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, Complex.add_re, Complex.sub_re]
      rw [sym x y]; ring
    have p1 := abs_le.1 (hS (x + y))
    have p2 := abs_le.1 (hS (x - y))
    have p3 := parallelogram_law_with_norm ℂ x y
    rw [abs_le]; constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2]
  rw [e1]
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hp0 : p = 0
  · simp [hp0]
  have nq : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have np : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hu : ∀ v : H, 0 < ‖v‖ → ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := fun v hv => by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  have h := pol (((‖q‖⁻¹ : ℝ) : ℂ) • q) (((‖p‖⁻¹ : ℝ) : ℂ) • p)
  rw [hu q nq, hu p np, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc, abs_mul,
    abs_of_pos (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h
  linarith

/-- The statistics of an effect are 1-Lipschitz in the unit vector. -/
lemma effect_lipschitz [CompleteSpace H] {E : H →L[ℂ] H} (h0 : 0 ≤ E) (h1 : E ≤ 1) {a b : H}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |born E a - born E b| ≤ ‖a - b‖ := by
  have hEsa : IsSelfAdjoint E :=
    ((ContinuousLinearMap.nonneg_iff_isPositive E).1 h0).isSelfAdjoint
  have hle : ∀ v : H, born E v ≤ ‖v‖ ^ 2 := fun v => by
    have := born_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).2
      ((ContinuousLinearMap.le_def _ _).1 h1)) v
    rw [born_sub, born_one] at this; linarith
  -- `S = 2E - 1`
  have hb' : ∀ v, born ((2 : ℝ) • E - 1) v = 2 * born E v - ‖v‖ ^ 2 := fun v => by
    rw [born_sub, born_smul, born_one]
  have h := born_abs_le (S := (2 : ℝ) • E - 1) (fun v => by
    rw [hb', abs_le]; constructor <;> linarith [hle v, born_nonneg h0 v])
    (((IsSelfAdjoint.all _).smul hEsa).sub (IsSelfAdjoint.one _)) a b
  rw [hb', hb', ha, hb, show 2 * born E a - 1 ^ 2 - (2 * born E b - 1 ^ 2)
    = 2 * (born E a - born E b) by ring, abs_mul, abs_two] at h
  have : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by rw [ha, hb]; norm_num)
  nlinarith [norm_nonneg (a - b), norm_nonneg (a + b)]

/-- **Weak nonlinearity, weak signal.**  If a norm-preserving evolution `φ` stays within `δ` of a
linear isometry `U` on pure states, no protocol signals by more than `2δ`. -/
theorem signal_le_of_near_isometry [CompleteSpace H] (φ : H → H)
    (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1) (U : H →ₗᵢ[ℂ] H) {δ : ℝ}
    (h : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ - U ψ‖ ≤ δ) (E : H →L[ℂ] H) (h0 : 0 ≤ E) (h1 : E ≤ 1)
    (π : Protocol H) : π.signal (fun ψ => born E (φ ψ)) ≤ 2 * δ := by
  have hEsa : IsSelfAdjoint E :=
    ((ContinuousLinearMap.nonneg_iff_isPositive E).1 h0).isSelfAdjoint
  have hle : ∀ v : H, born E v ≤ ‖v‖ ^ 2 := fun v => by
    have := born_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).2
      ((ContinuousLinearMap.le_def _ _).1 h1)) v
    rw [born_sub, born_one] at this; linarith
  let V : H →L[ℂ] H := U.toContinuousLinearMap
  refine (exact_boundary (C := 1) _ (fun ψ hψ => ?_) δ).2
    ⟨(ContinuousLinearMap.adjoint V).comp (E.comp V), ?_, fun ψ hψ => ?_⟩ π
  · rw [abs_of_nonneg (born_nonneg h0 _)]
    simpa [hφ ψ hψ] using hle (φ ψ)
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hE := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hEsa
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    exact hE _ _
  · have e : born ((ContinuousLinearMap.adjoint V).comp (E.comp V)) ψ = born E (U ψ) := by
      simp only [born, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [e]
    exact (effect_lipschitz h0 h1 (hφ ψ hψ) (by rw [U.norm_map, hψ])).trans (h ψ hψ)

end general

/-! ### The qubit example -/

/-- One qubit. -/
abbrev Qubit := EuclideanSpace ℂ (Fin 2)

/-- Vector with the given amplitudes. -/
noncomputable def qvec (x y : ℂ) : Qubit := WithLp.toLp 2 ![x, y]

/-- `⟨ψ|σ_z|ψ⟩`. -/
noncomputable def meanZ (ψ : Qubit) : ℝ := ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2

/-- Mean-field (Weinberg / Gross–Pitaevskii type) evolution `ψ ↦ exp(-iη⟨σ_z⟩σ_z) ψ`. -/
noncomputable def kerr (η : ℝ) (ψ : Qubit) : Qubit :=
  qvec (Complex.exp (((-(η * meanZ ψ) : ℝ) : ℂ) * Complex.I) * ψ 0)
    (Complex.exp (((η * meanZ ψ : ℝ) : ℂ) * Complex.I) * ψ 1)

lemma qubit_norm_sq (ψ : Qubit) : ‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma kerr_norm (η : ℝ) (ψ : Qubit) : ‖kerr η ψ‖ = ‖ψ‖ := by
  have : ‖kerr η ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [qubit_norm_sq, qubit_norm_sq]
    simp only [kerr, qvec, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- `kerr η` is within `|η|` of the identity on pure states. -/
lemma kerr_near (η : ℝ) {ψ : Qubit} (hψ : ‖ψ‖ = 1) : ‖kerr η ψ - ψ‖ ≤ |η| := by
  have hn := qubit_norm_sq ψ
  rw [hψ, one_pow] at hn
  have hz : |meanZ ψ| ≤ 1 := by
    unfold meanZ; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖ψ 0‖, sq_nonneg ‖ψ 1‖]
  have ph : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := fun x => by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rwa [mul_comm, Real.norm_eq_abs] at this
  have hx : |η * meanZ ψ| ≤ |η| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  have a0 : ‖(kerr η ψ - ψ) 0‖ ≤ |η| * ‖ψ 0‖ := by
    have : (kerr η ψ - ψ) 0 = (Complex.exp (((-(η * meanZ ψ) : ℝ) : ℂ) * Complex.I) - 1) * ψ 0 := by
      simp [kerr, qvec]; ring
    rw [this, norm_mul]
    refine mul_le_mul_of_nonneg_right ((ph _).trans ?_) (norm_nonneg _)
    rwa [abs_neg]
  have a1 : ‖(kerr η ψ - ψ) 1‖ ≤ |η| * ‖ψ 1‖ := by
    have : (kerr η ψ - ψ) 1 = (Complex.exp (((η * meanZ ψ : ℝ) : ℂ) * Complex.I) - 1) * ψ 1 := by
      simp [kerr, qvec]; ring
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_right ((ph _).trans hx) (norm_nonneg _)
  have : ‖kerr η ψ - ψ‖ ^ 2 ≤ |η| ^ 2 := by
    rw [qubit_norm_sq]
    have b0 := pow_le_pow_left₀ (norm_nonneg _) a0 2
    have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    rw [mul_pow] at b0 b1
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 this

/-- **Upper bound.**  The evolution `kerr η` signals by at most `2|η|`. -/
theorem kerr_signal_le (η : ℝ) (E : Qubit →L[ℂ] Qubit) (h0 : 0 ≤ E) (h1 : E ≤ 1)
    (π : Protocol Qubit) : π.signal (fun ψ => born E (kerr η ψ)) ≤ 2 * |η| :=
  signal_le_of_near_isometry (kerr η) (fun ψ hψ => by rw [kerr_norm, hψ]) LinearIsometry.id
    (fun ψ hψ => kerr_near η hψ) E h0 h1 π

/-- An even mixture of two pure states. -/
noncomputable def half {H : Type*} [NormedAddCommGroup H] (a b : PureState H) :
    Ensemble (PureState H) where
  w := Finsupp.single a (1 / 2) + Finsupp.single b (1 / 2)
  nonneg x := by
    classical
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> norm_num
  total := by
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]; norm_num

lemma half_avg {H W : Type*} [NormedAddCommGroup H] [AddCommGroup W] [Module ℝ W]
    (a b : PureState H) (T : PureState H → W) :
    (half a b).avg T = (1 / 2 : ℝ) • T a + (1 / 2 : ℝ) • T b := by
  rw [Ensemble.avg, half, map_add, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single]

lemma qvec_norm {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖qvec x y‖ = 1 := by
  have : ‖qvec x y‖ ^ 2 = 1 := by rw [qubit_norm_sq]; simpa [qvec] using h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The two states `(x,y)` and `(-y,x)` mixed evenly give the maximally mixed state. -/
lemma half_density {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (h' : (-y) ^ 2 + x ^ 2 = 1) (v : Qubit) :
    (half ⟨qvec x y, qvec_norm h⟩ ⟨qvec ((-y : ℝ) : ℂ) x, qvec_norm h'⟩).density v
      = ((1 / 2 : ℝ) : ℂ) • v := by
  have hc : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [Ensemble.density, half_avg]
  ext i
  simp only [proj, add_apply, smul_apply, rankOne_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, qvec, smul_eq_mul, Complex.real_smul]
  fin_cases i
  · simp; linear_combination (1 / 2 : ℂ) * v 0 * hc
  · simp; linear_combination (1 / 2 : ℂ) * v 1 * hc

/-- The analyser `|+y⟩ = (1, i)/√2`. -/
noncomputable def yPlus : Qubit := qvec ((1 / Real.sqrt 2 : ℝ) : ℂ) (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)

lemma yPlus_norm : ‖yPlus‖ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : ‖yPlus‖ ^ 2 = 1 := by
    rw [qubit_norm_sq]
    simp only [yPlus, qvec, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, h2]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- Statistics of `σ_y` after the nonlinear evolution of a real qubit state. -/
lemma kerr_stat (η : ℝ) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    born (proj yPlus) (kerr η (qvec x y)) = 1 / 2 + x * y * Real.sin (2 * (η * (x ^ 2 - y ^ 2))) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  set α := η * (x ^ 2 - y ^ 2) with hα
  have hz : meanZ (qvec x y) = x ^ 2 - y ^ 2 := by simp [meanZ, qvec]
  have hk : kerr η (qvec x y) = qvec (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * x)
      (Complex.exp ((α : ℂ) * Complex.I) * y) := by
    unfold kerr; rw [hz]; rfl
  have e : inner ℂ yPlus (kerr η (qvec x y)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (((x * Real.cos α + y * Real.sin α : ℝ) : ℂ)
        + ((-(x * Real.sin α) - y * Real.cos α : ℝ) : ℂ) * Complex.I) := by
    rw [hk, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [yPlus, qvec, RCLike.inner_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.exp_mul_I, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    linear_combination (-((1 / (Real.sqrt 2 : ℂ)) * y * Complex.sin α)) * Complex.I_sq
  rw [born_proj, e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Real.sin_two_mul]
  have e2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq, h2]
  rw [e2]
  have cs := Real.sin_sq_add_cos_sq α
  linear_combination (1 / 2 : ℝ) * (Real.sin α ^ 2 + Real.cos α ^ 2) * h + (1 / 2 : ℝ) * cs

/-- **Lower bound: an explicit signal for arbitrarily weak nonlinearity.**  Some protocol and some
effect turn the evolution `kerr η` into the signal `sin(√2 η)/(2√2)`. -/
theorem kerr_signal (η : ℝ) : ∃ (π : Protocol Qubit) (E : Qubit →L[ℂ] Qubit), 0 ≤ E ∧ E ≤ 1 ∧
    π.signal (fun ψ => born E (kerr η ψ)) = Real.sin (Real.sqrt 2 * η) / (2 * Real.sqrt 2) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  set c := Real.cos (Real.pi / 8) with hc
  set s := Real.sin (Real.pi / 8) with hs'
  have cs : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have cs' : (-s) ^ 2 + c ^ 2 = 1 := by linarith [neg_sq s]
  have dbl : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have c2 : c ^ 2 - s ^ 2 = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, ← dbl, Real.cos_two_mul']
  have s2 : 2 * s * c = Real.sqrt 2 / 2 := by
    rw [← Real.sin_pi_div_four, ← dbl, Real.sin_two_mul]
  set r := 1 / Real.sqrt 2 with hr
  have rr : r ^ 2 + r ^ 2 = 1 := by rw [hr, div_pow, one_pow, sq, h2]; norm_num
  have rr' : (-r) ^ 2 + r ^ 2 = 1 := by rw [neg_sq]; exact rr
  obtain ⟨π, hπ⟩ := exists_protocol
    (half ⟨qvec c s, qvec_norm cs⟩ ⟨qvec ((-s : ℝ) : ℂ) c, qvec_norm cs'⟩)
    (half ⟨qvec r r, qvec_norm rr⟩ ⟨qvec ((-r : ℝ) : ℂ) r, qvec_norm rr'⟩)
    (by ext1 v; rw [half_density cs cs', half_density rr rr'])
  refine ⟨π, proj yPlus, ?_, ?_, ?_⟩
  · refine nonneg_of_born ?_ fun ψ _ => by rw [born_proj]; positivity
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp [proj, inner_smul_left, inner_smul_right, mul_comm]
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    refine nonneg_of_born ((IsSelfAdjoint.one _).sub ?_) fun ψ hψ => ?_
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y; simp [proj, inner_smul_left, inner_smul_right, mul_comm]
    · have := norm_inner_le_norm (𝕜 := ℂ) yPlus ψ
      rw [yPlus_norm, hψ, one_mul] at this
      rw [born_sub, born_one, born_proj, hψ]
      nlinarith [norm_nonneg (inner ℂ yPlus ψ)]
  · rw [hπ, half_avg, half_avg]
    simp only [smul_eq_mul]
    rw [kerr_stat η cs, kerr_stat η cs', kerr_stat η rr, kerr_stat η rr']
    have a1 : 2 * (η * (c ^ 2 - s ^ 2)) = Real.sqrt 2 * η := by rw [c2]; ring
    have a2 : 2 * (η * ((-s) ^ 2 - c ^ 2)) = -(Real.sqrt 2 * η) := by
      rw [neg_sq, show s ^ 2 - c ^ 2 = -(c ^ 2 - s ^ 2) by ring, c2]; ring
    rw [a1, a2, neg_sq, sub_self, mul_zero, mul_zero, Real.sin_zero, Real.sin_neg]
    have a3 : s * c = Real.sqrt 2 / 4 := by linarith
    have a4 : Real.sin (Real.sqrt 2 * η) / (2 * Real.sqrt 2)
        = Real.sqrt 2 / 4 * Real.sin (Real.sqrt 2 * η) := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-(1 / 2 : ℝ) * Real.sin (Real.sqrt 2 * η)) * h2
    rw [a4, ← a3]; ring

/-- **No threshold.**  For every nonzero `|η| ≤ 1` the nonlinearity is detected by some protocol
with a signal of at least `|η|/5`, while `kerr_signal_le` caps every signal at `2|η|`. -/
theorem kerr_signal_pos {η : ℝ} (h0 : η ≠ 0) (h1 : |η| ≤ 1) :
    ∃ (π : Protocol Qubit) (E : Qubit →L[ℂ] Qubit), 0 ≤ E ∧ E ≤ 1 ∧
      |η| / 5 ≤ |π.signal (fun ψ => born E (kerr η ψ))| ∧ 0 < |η| / 5 := by
  obtain ⟨π, E, a, b, e⟩ := kerr_signal η
  refine ⟨π, E, a, b, ?_, by positivity⟩
  have s0 : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_four
  have s15 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hx : Real.sqrt 2 * |η| ≤ Real.pi / 2 := by nlinarith [abs_nonneg η]
  have j := Real.mul_le_sin (x := Real.sqrt 2 * |η|) (by positivity) hx
  have e2 : |Real.sin (Real.sqrt 2 * η)| = Real.sin (Real.sqrt 2 * |η|) := by
    have nn : 0 ≤ Real.sin (Real.sqrt 2 * |η|) := le_trans (by positivity) j
    rcases abs_cases η with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at nn ⊢; exact abs_of_nonneg nn
    · rw [h, mul_neg, Real.sin_neg] at nn ⊢; exact abs_of_nonpos (by linarith)
  rw [e, abs_div, e2, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2), le_div_iff₀ (by positivity)]
  refine le_trans ?_ j
  have : 2 / Real.pi ≥ 2 / 5 := by
    apply div_le_div_of_nonneg_left <;> linarith
  nlinarith [mul_nonneg s0.le (abs_nonneg η)]

end SignalBoundary
