import SignalBoundary.Operator

/-! Rounding the nearest observable to a genuine quantum effect `0 ≤ F ≤ 1`, with sharp constant. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma born_add (A B : H →L[ℂ] H) (v : H) : born (A + B) v = born A v + born B v := by
  simp [born, inner_add_right]

lemma born_sub (A B : H →L[ℂ] H) (v : H) : born (A - B) v = born A v - born B v := by
  simp [born, inner_sub_right]

lemma born_smul (r : ℝ) (A : H →L[ℂ] H) (v : H) : born (r • A) v = r * born A v := by
  simp only [born, smul_apply]
  rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]

lemma born_one (v : H) : born (1 : H →L[ℂ] H) v = ‖v‖ ^ 2 := by
  simp only [born, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma born_scale (A : H →L[ℂ] H) (c : ℂ) (v : H) : born A (c • v) = ‖c‖ ^ 2 * born A v := by
  simp only [born, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- parallelogram identity for the quadratic form -/
lemma born_parallelogram (A : H →L[ℂ] H) (x y : H) :
    born A (x + y) + born A (x - y) = 2 * born A x + 2 * born A y := by
  simp only [born, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-- A lower bound on unit vectors gives an operator inequality. -/
lemma nonneg_of_born [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (h : ∀ ψ : H, ‖ψ‖ = 1 → 0 ≤ born A ψ) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hA, fun v => ?_⟩
  have e : A.reApplyInnerSelf v = born A v := by
    unfold ContinuousLinearMap.reApplyInnerSelf born
    rw [← inner_conj_symm]; exact Complex.conj_re _
  rw [e]
  by_cases hv : v = 0
  · subst hv; simp [born]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h2 := h _ h1
  rw [born_scale, Complex.norm_real, norm_inv, norm_norm] at h2
  have : (0 : ℝ) < ‖v‖⁻¹ ^ 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left this).1 h2

lemma born_nonneg [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) (v : H) : 0 ≤ born A v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA
  have := hA.re_inner_nonneg_right v
  simpa [born] using this

/-- **Rounding.**  A `[0,1]`-valued device within `ε/2` of an observable is within `ε/(1+ε)` of a
genuine effect. -/
theorem exists_effect [CompleteSpace H] {f : H → ℝ} (hf : ∀ ψ : H, ‖ψ‖ = 1 → f ψ ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) {E : H →L[ℂ] H} (hE : IsSelfAdjoint E)
    (h : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born E ψ| ≤ ε / 2) :
    ∃ F : H →L[ℂ] H, 0 ≤ F ∧ F ≤ 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born F ψ| ≤ ε / (1 + ε) := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hone : IsSelfAdjoint (1 : H →L[ℂ] H) := IsSelfAdjoint.one _
  let F : H →L[ℂ] H := (1 + ε)⁻¹ • (E + (ε / 2) • (1 : H →L[ℂ] H))
  have hF : IsSelfAdjoint F :=
    (IsSelfAdjoint.all _).smul (hE.add ((IsSelfAdjoint.all _).smul hone))
  have val : ∀ ψ : H, ‖ψ‖ = 1 → born F ψ = (born E ψ + ε / 2) / (1 + ε) := by
    intro ψ hψ
    simp only [F, born_smul, born_add, born_one, hψ]; field_simp
  refine ⟨F, nonneg_of_born hF fun ψ hψ => ?_, ?_, fun ψ hψ => ?_⟩
  · have a := abs_le.1 (h ψ hψ); have b := hf ψ hψ
    rw [val ψ hψ]; apply div_nonneg _ h1ε.le; linarith [b.1, a.2]
  · rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
    refine nonneg_of_born (hone.sub hF) fun ψ hψ => ?_
    have a := abs_le.1 (h ψ hψ); have b := hf ψ hψ
    rw [born_sub, born_one, hψ, val ψ hψ, one_pow, sub_nonneg, div_le_one h1ε]
    linarith [b.2, a.1]
  · have a := abs_le.1 (h ψ hψ); have b := hf ψ hψ
    rw [val ψ hψ, abs_le]
    constructor
    · rw [← sub_nonneg]
      have : f ψ - (born E ψ + ε / 2) / (1 + ε) - -(ε / (1 + ε))
          = ((1 + ε) * f ψ - born E ψ + ε / 2) / (1 + ε) := by field_simp; ring
      rw [this]; apply div_nonneg _ h1ε.le
      nlinarith [b.1, a.1, mul_nonneg hε b.1]
    · rw [← sub_nonneg]
      have : ε / (1 + ε) - (f ψ - (born E ψ + ε / 2) / (1 + ε))
          = (ε - (1 + ε) * f ψ + born E ψ + ε / 2) / (1 + ε) := by field_simp; ring
      rw [this]; apply div_nonneg _ h1ε.le
      nlinarith [b.2, a.2, mul_nonneg hε (sub_nonneg.2 b.2)]

/-- `⟨σ_z⟩` on the qubit spanned by `e₀, e₁`. -/
noncomputable def sz (e₀ e₁ ψ : H) : ℝ := ‖inner ℂ e₀ ψ‖ ^ 2 - ‖inner ℂ e₁ ψ‖ ^ 2

/-- The extremal nonlinear detector: a steepened, clipped `σ_z` measurement. -/
noncomputable def clipDevice (ε : ℝ) (e₀ e₁ ψ : H) : ℝ :=
  max 0 (min 1 (1 / 2 + (1 + ε) / (2 * (1 - ε)) * sz e₀ e₁ ψ))

lemma born_proj (e ψ : H) : born (proj e) ψ = ‖inner ℂ e ψ‖ ^ 2 := by
  simp only [born, proj, rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm ψ e, Complex.mul_conj']
  norm_cast

/-- **Sharpness.**  In every Hilbert space of dimension at least two and for every `0 ≤ ε < 1`
the device `clipDevice ε` is `ε/2`-close to an observable (so signals with bias at most `ε`),
yet every genuine effect misses it by at least `ε/(1+ε)`. -/
theorem effect_constant_sharp [CompleteSpace H] {e₀ e₁ : H} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1)
    (h01 : inner ℂ e₀ e₁ = 0) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ ψ : H, clipDevice ε e₀ e₁ ψ ∈ Set.Icc 0 1) ∧
    (∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧
      ∀ ψ : H, ‖ψ‖ = 1 → |clipDevice ε e₀ e₁ ψ - born E ψ| ≤ ε / 2) ∧
    ∀ F : H →L[ℂ] H, 0 ≤ F → F ≤ 1 →
      ∃ ψ : H, ‖ψ‖ = 1 ∧ ε / (1 + ε) ≤ |clipDevice ε e₀ e₁ ψ - born F ψ| := by
  have p1 : (0 : ℝ) < 1 - ε := by linarith
  have p2 : (0 : ℝ) < 1 + ε := by linarith
  have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have i00 : inner ℂ e₀ e₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, h0]; simp
  have i11 : inner ℂ e₁ e₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have hsa : ∀ e : H, IsSelfAdjoint (proj e) := fun e => by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [proj, inner_smul_left, inner_smul_right, mul_comm]
  refine ⟨fun ψ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_, ?_⟩
  · refine ⟨(1 / 2 : ℝ) • 1 + ((1 + ε) / 2) • (proj e₀ - proj e₁), ?_, fun ψ hψ => ?_⟩
    · exact ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add
        ((IsSelfAdjoint.all _).smul ((hsa _).sub (hsa _)))
    · have hz : born ((1 / 2 : ℝ) • 1 + ((1 + ε) / 2) • (proj e₀ - proj e₁)) ψ
          = 1 / 2 + (1 + ε) / 2 * sz e₀ e₁ ψ := by
        simp only [born_add, born_smul, born_sub, born_one, born_proj, hψ, sz]; ring
      rw [hz]
      have bd : ∀ e : H, ‖e‖ = 1 → ‖inner ℂ e ψ‖ ^ 2 ≤ 1 := fun e he => by
        have := norm_inner_le_norm (𝕜 := ℂ) e ψ
        rw [he, hψ, one_mul] at this
        exact pow_le_one₀ (norm_nonneg _) this
      have z1 : sz e₀ e₁ ψ ≤ 1 := by
        unfold sz; linarith [bd e₀ h0, sq_nonneg ‖inner ℂ e₁ ψ‖]
      have z2 : -1 ≤ sz e₀ e₁ ψ := by
        unfold sz; linarith [bd e₁ h1, sq_nonneg ‖inner ℂ e₀ ψ‖]
      unfold clipDevice
      generalize sz e₀ e₁ ψ = z at *
      set t := (1 + ε) / (2 * (1 - ε)) with ht
      have ht' : t * (2 * (1 - ε)) = 1 + ε := by rw [ht]; field_simp
      have tpos : 0 < t := by positivity
      rcases le_total 1 (1 / 2 + t * z) with c | c
      · rw [min_eq_left c, max_eq_right zero_le_one, abs_le]
        have : (1 - ε) ≤ (1 + ε) * z := by nlinarith
        constructor <;> nlinarith
      · rw [min_eq_right c]
        rcases le_total 0 (1 / 2 + t * z) with d | d
        · rw [max_eq_right d, abs_le]
          have a1 : (1 + ε) * z ≤ 1 - ε := by nlinarith
          have a2 : -(1 - ε) ≤ (1 + ε) * z := by nlinarith
          have key : t * z * (2 * (1 - ε)) = (1 + ε) * z := by rw [← ht']; ring
          constructor
          · by_contra hc; push Not at hc; nlinarith
          · by_contra hc; push Not at hc; nlinarith
        · rw [max_eq_left d, abs_le]
          have : (1 + ε) * z ≤ -(1 - ε) := by nlinarith
          constructor <;> nlinarith
  · intro F hF0 hF1
    by_contra hcon
    push Not at hcon
    -- amplitudes
    set z₀ := (1 - ε) / (1 + ε) with hz₀
    have hz0 : 0 < z₀ := by positivity
    have hz1 : z₀ ≤ 1 := by rw [hz₀, div_le_one p2]; linarith
    set a := Real.sqrt ((1 + z₀) / 2) with ha
    set b := Real.sqrt ((1 - z₀) / 2) with hb
    have ha2 : a ^ 2 = (1 + z₀) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (1 - z₀) / 2 := Real.sq_sqrt (by linarith)
    have nrm : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → ‖(x : ℂ) • e₀ + (y : ℂ) • e₁‖ = 1 := by
      intro x y hxy
      have : ‖(x : ℂ) • e₀ + (y : ℂ) • e₁‖ ^ 2 = 1 := by
        rw [← Complex.ofReal_inj, Complex.ofReal_pow]
        refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((x : ℂ) • e₀ + (y : ℂ) • e₁)).symm.trans ?_
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, i00, i11,
          h01, h10, Complex.conj_ofReal]
        rw [← hxy]; push_cast; ring
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have szv : ∀ x y : ℝ, sz e₀ e₁ ((x : ℂ) • e₀ + (y : ℂ) • e₁) = x ^ 2 - y ^ 2 := by
      intro x y
      simp only [sz, inner_add_right, inner_smul_right, i00, i11, h01, h10, mul_one, mul_zero,
        add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have tz : (1 + ε) / (2 * (1 - ε)) * z₀ = 1 / 2 := by rw [hz₀]; field_simp
    have up : ∀ y : ℝ, y ^ 2 = b ^ 2 → 1 - ε / (1 + ε) < born F ((a : ℂ) • e₀ + (y : ℂ) • e₁) := by
      intro y hy
      have u := hcon _ (nrm a y (by rw [hy, ha2, hb2]; ring))
      have : clipDevice ε e₀ e₁ ((a : ℂ) • e₀ + (y : ℂ) • e₁) = 1 := by
        unfold clipDevice; rw [szv, hy, ha2, hb2]
        rw [show (1 + z₀) / 2 - (1 - z₀) / 2 = z₀ by ring, tz]; norm_num
      rw [this] at u; linarith [(abs_lt.1 u).2]
    have dn : ∀ y : ℝ, y ^ 2 = a ^ 2 → born F ((b : ℂ) • e₀ + (y : ℂ) • e₁) < ε / (1 + ε) := by
      intro y hy
      have u := hcon _ (nrm b y (by rw [hy, ha2, hb2]; ring))
      have : clipDevice ε e₀ e₁ ((b : ℂ) • e₀ + (y : ℂ) • e₁) = 0 := by
        unfold clipDevice; rw [szv, hy, ha2, hb2]
        rw [show (1 - z₀) / 2 - (1 + z₀) / 2 = -z₀ by ring, mul_neg, tz]; norm_num
      rw [this] at u; linarith [(abs_lt.1 u).1]
    have para : ∀ x y : ℝ, born F ((x : ℂ) • e₀ + (y : ℂ) • e₁)
        + born F ((x : ℂ) • e₀ + ((-y : ℝ) : ℂ) • e₁)
        = 2 * (x ^ 2 * born F e₀) + 2 * (y ^ 2 * born F e₁) := by
      intro x y
      have := born_parallelogram F ((x : ℂ) • e₀) ((y : ℂ) • e₁)
      simp only [born_scale, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      rw [← this, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    have s1 := para a b
    have s2 := para b a
    have g1 := up b rfl
    have g2 := up (-b) (by ring)
    have g3 := dn a rfl
    have g4 := dn (-a) (by ring)
    have f1 : 0 ≤ born F e₁ := born_nonneg hF0 e₁
    have f0 : born F e₀ ≤ 1 := by
      have := born_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).2
        ((ContinuousLinearMap.le_def _ _).1 hF1)) e₀
      rw [born_sub, born_one, h0] at this; linarith
    have hz : z₀ = 1 - 2 * (ε / (1 + ε)) := by rw [hz₀]; field_simp; ring
    rw [ha2, hb2] at s1 s2
    nlinarith [mul_nonneg hz0.le f1, mul_nonneg hz0.le (sub_nonneg.2 f0)]

end SignalBoundary
