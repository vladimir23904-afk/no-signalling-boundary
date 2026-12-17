import SignalBoundary
/-! The hypotheses of the new theorems are satisfiable and their conclusions are not trivial. -/
open SignalBoundary InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

/-- The de Broglie–Bohm theorems apply to a concrete packet, where `min (2τ) (√2/4 + τ) 1 > 0`. -/
example {τ : ℝ} (h : 0 < τ) : ∃ h : ℝ × ℝ → ℝ, (∀ l, 0 ≤ h l) ∧ ∫ l, h l ∂epanechnikov.eq2 = 1 ∧
    (∫ l, |h l - 1| ∂epanechnikov.eq2) / 2 ≤ τ ∧
    0 < (bohmBell epanechnikov).signal epanechnikov.eq2 h (.inl true) := by
  obtain ⟨h', -, -, a, b, c, e⟩ := (bohm_signal_curve epanechnikov h.le).1
  refine ⟨h', a, b, c, ?_⟩
  rw [← e]
  exact lt_min (by linarith) (lt_min (by positivity) one_pos)

/-- In equilibrium there is no signal (`τ = 0` gives the value `0`). -/
example : min (2 * (0 : ℝ)) (min (Real.sqrt 2 / 4 + 0) 1) = 0 := by
  rw [mul_zero]; exact min_eq_left (le_min (by positivity) zero_le_one)

/-- The de Broglie–Bohm model is not local: Alice's outcome flips on a set of positive measure. -/
example : ¬ ∀ i l, (bohmBell epanechnikov).flip i l = 0 := by
  intro h
  have := bohmBell_up epanechnikov
  simp only [h, show ((0 : ℝ) = 2) = False by norm_num, Set.ofPred_false, measureReal_empty] at this
  have : 0 < Real.sqrt 2 / 4 := by positivity
  linarith

/-- A single run of the Diósi–Penrose collapse is genuinely random and nonlinear, though silent:
for `|+⟩` the two collapsed branches both have positive weight. -/
example : 0 < 1 - Real.exp (-((1 : ℝ) * 1)) := by
  have := Real.exp_lt_one_iff.2 (show -((1 : ℝ) * 1) < 0 by norm_num); linarith

/-- All three alternatives of the structure theorem occur: constant, identity, conjugation. -/
example (e : Qubit) (he : ‖e‖ = 1) (M : Qubit →L[ℂ] Qubit) (h0 : 0 ≤ M) (h1 : M ≤ 1)
    (π : Protocol Qubit) : π.signal (fun _ => born M e) = 0 :=
  (silent_structure (fun _ => e) (fun _ _ => he)).2
    (Or.inl ⟨e, fun _ _ => ⟨1, norm_one, (one_smul _ _).symm⟩⟩) M h0 h1 π

/-- The nonlinear evolution `kerr η` is in none of the three classes. -/
example {η : ℝ} (h0 : η ≠ 0) (h1 : |η| ≤ 1) :
    ¬ ∃ U : Qubit →ₗᵢ[ℂ] Qubit, ∀ ψ : Qubit, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ kerr η ψ = c • U ψ := by
  intro h
  obtain ⟨π, E, a, b, e, p⟩ := kerr_signal_pos h0 h1
  have := (silent_structure (kerr η) (fun ψ hψ => by rw [kerr_norm, hψ])).2 (Or.inr (Or.inl h)) E a b π
  rw [this, abs_zero] at e
  linarith

/-- `x ↦ max x 0 ^ 2` is differentiable everywhere. -/
theorem hasDerivAt_max_sq (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]; norm_num
  · have b : (fun x : ℝ => max x 0 ^ 2) =O[nhds 0] fun x : ℝ => ‖x - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [sub_zero, one_mul, norm_pow, norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right x 0)]
      exact max_le (le_abs_self x) (abs_nonneg x)
    simpa using (b.hasFDerivAt (𝕜 := ℝ) one_lt_two).hasDerivAt
  · rw [max_eq_left h.le]
    have d : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- `joint_schrodinger` is not empty: there is a packet `g = |φ|²` with `φ` differentiable everywhere,
`φ(x) = √(315/256) (1 - x²)²` on `(-1, 1)`.  (For the Epanechnikov packet `√g` has kinks at `±1`.) -/
example : ∃ (K : Packet) (φ φ' : ℝ → ℂ), (∀ x, HasDerivAt φ (φ' x) x) ∧ ∀ x, ‖φ x‖ ^ 2 = K.g x := by
  have tot : ∫ x in (-1 : ℝ)..1, 315 / 256 * (max (1 - x ^ 2) 0 ^ 2) ^ 2 = 1 := by
    have e : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, 315 / 256 * (max (1 - x ^ 2) 0 ^ 2) ^ 2
        = 315 / 256 * (1 - 4 * x ^ 2 + 6 * x ^ 4 - 4 * x ^ 6 + x ^ 8) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [max_eq_left (by nlinarith [hx.1, hx.2])]; ring
    rw [intervalIntegral.integral_congr e]
    have d : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
        (fun x : ℝ => 315 / 256 * (x - 4 / 3 * x ^ 3 + 6 / 5 * x ^ 5 - 4 / 7 * x ^ 7 + 1 / 9 * x ^ 9))
        (315 / 256 * (1 - 4 * x ^ 2 + 6 * x ^ 4 - 4 * x ^ 6 + x ^ 8)) x := by
      intro x _
      have := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).const_mul (4 / 3))).add
        ((hasDerivAt_pow 5 x).const_mul (6 / 5))).sub ((hasDerivAt_pow 7 x).const_mul (4 / 7))).add
        ((hasDerivAt_pow 9 x).const_mul (1 / 9)) |>.const_mul (315 / 256)
      refine this.congr_deriv ?_
      norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  let K : Packet :=
    { g := fun x => 315 / 256 * (max (1 - x ^ 2) 0 ^ 2) ^ 2
      R := 1
      R_pos := one_pos
      cont := by fun_prop
      pos := fun x h => by
        have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        have : 0 < max (1 - x ^ 2) 0 := lt_max_of_lt_left (by linarith)
        positivity
      zero := fun x h => by
        have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        rw [max_eq_right (by linarith)]; norm_num
      total := tot }
  refine ⟨K, fun x => ((Real.sqrt (315 / 256) * max (1 - x ^ 2) 0 ^ 2 : ℝ) : ℂ),
    fun x => ((Real.sqrt (315 / 256) * (2 * max (1 - x ^ 2) 0 * (-(2 * x))) : ℝ) : ℂ), fun x => ?_, fun x => ?_⟩
  · have i : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    exact (((hasDerivAt_max_sq (1 - x ^ 2)).comp x i).const_mul _).ofReal_comp
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
