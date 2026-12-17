import SignalBoundary
/-! Further statements written with Mathlib only (no project definition occurs in any TYPE below):
the exact curve and the optimal threshold (B2), the de Broglie–Bohm signal curve with explicit weights,
packet and guidance equation (B3), the exact signal of the weak nonlinearity (B4), and the
Diósi–Penrose instance (B6). -/
open InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

/-- B2, curve.  `A y` is Alice's outcome (at her fixed setting) when Bob's setting is `y`; the signal is
the change of the probability of the outcome `+1`. -/
theorem B2_curve_raw {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    (A : Bool → Λ → ℝ) (hA : ∀ y, Measurable (A y)) (vA : ∀ y l, A y l = 1 ∨ A y l = -1)
    (ns : μ.real {l | A false l = 1} = μ.real {l | A true l = 1}) {p τ : ℝ}
    (hp : μ.real {l | A false l = 1 ∧ A true l = -1} = p) (p0 : 0 < p) (h0 : 0 ≤ τ) :
    IsGreatest {s | ∃ h : Λ → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ l, 0 ≤ h l) ∧ ∫ l, h l ∂μ = 1 ∧
      (∫ l, |h l - 1| ∂μ) / 2 ≤ τ ∧
        s = (∫ l in {l | A false l = 1}, h l ∂μ) - ∫ l in {l | A true l = 1}, h l ∂μ}
      (min (2 * τ) (min (p + τ) 1)) := by
  let M : SignalBoundary.HVModel Λ := ⟨fun _ b => A b, fun _ _ _ => 1, fun _ b => hA b,
    fun _ _ => measurable_const, fun _ b l => vA b l, fun _ _ _ => Or.inl rfl⟩
  have ms : ∀ y, MeasurableSet {l | A y l = 1} := fun y => hA y (measurableSet_singleton 1)
  have key : ∀ h : Λ → ℝ, Integrable h μ → M.signal μ h (.inl false)
      = (∫ l in {l | A false l = 1}, h l ∂μ) - ∫ l in {l | A true l = 1}, h l ∂μ := by
    intro h hi
    rw [← integral_indicator (ms false), ← integral_indicator (ms true),
      ← integral_sub (hi.indicator (ms false)) (hi.indicator (ms true)), SignalBoundary.HVModel.signal,
      ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    change (A false l - A true l) * h l / 2 = _
    have ind : ∀ y, Set.indicator {l | A y l = 1} h l = (A y l + 1) / 2 * h l := by
      intro y
      rcases vA y l with a | a
      · rw [Set.indicator_of_mem (show l ∈ {l | A y l = 1} from a), a]; ring
      · have n : l ∉ {l | A y l = 1} := fun e => by
          have e' : A y l = 1 := e
          rw [a] at e'; norm_num at e'
        rw [Set.indicator_of_notMem n, a]; ring
    beta_reduce
    rw [ind, ind]; ring
  have heq : ∀ i, ∫ l, M.flip i l ∂μ = 0 := by
    have one : Integrable (fun _ : Λ => (1 : ℝ)) μ := integrable_const 1
    have k := key (fun _ => 1) one
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ns,
      sub_self, SignalBoundary.HVModel.signal] at k
    rintro (a | b)
    · have h : ∫ l, M.flip (.inl a) l * 1 ∂μ = 0 := by
        change ∫ l, M.flip (.inl false) l * 1 ∂μ = 0
        linarith
      simpa only [mul_one] using h
    · have : ∀ l, M.flip (.inr b) l = 0 := fun l => sub_self (1 : ℝ)
      simp [this]
  have hp' : μ.real {l | M.flip (.inl false) l = 2} = p := by
    rw [← hp]; congr 1; ext l
    change A false l - A true l = 2 ↔ _
    rcases vA false l with a | a <;> rcases vA true l with b | b <;>
      simp only [a, b, Set.mem_ofPred_eq] <;> norm_num
  have k := M.max_signal_curve μ heq (.inl false) hp' p0 h0
  constructor
  · obtain ⟨h, a, b, c, d, e, f⟩ := k.1
    exact ⟨h, a, b, c, d, e, f.trans (key h b)⟩
  · rintro _ ⟨h, a, b, c, d, e, rfl⟩
    exact k.2 ⟨h, a, b, c, d, e, (key h b).symm⟩

/-- B2, threshold. -/
theorem B2_threshold_raw {S : ℝ} (h2 : 2 < S) (h4 : S ≤ 4) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (A B : Bool → Bool → Λ → ℝ) (μ : Measure Λ),
      (∀ a b, Measurable (A a b)) ∧ (∀ a b, Measurable (B a b)) ∧
      (∀ a b l, A a b l = 1 ∨ A a b l = -1) ∧ (∀ a b l, B a b l = 1 ∨ B a b l = -1) ∧
      IsProbabilityMeasure μ ∧
      (∀ a, ∫ l, A a false l - A a true l ∂μ = 0) ∧ (∀ b, ∫ l, B false b l - B true b l ∂μ = 0) ∧
      ∫ l, (A false false l * B false false l + A false true l * B false true l
        + A true false l * B true false l - A true true l * B true true l) ∂μ = S ∧
      ∀ h : Λ → ℝ, Integrable h μ → (∀ l, 0 ≤ h l) → ∫ l, h l ∂μ = 1 →
        (S - 2) / 16 < (∫ l, |h l - 1| ∂μ) / 2 →
          (∀ a, |(∫ l, (A a false l - A a true l) * h l ∂μ) / 2| < 2 * ((∫ l, |h l - 1| ∂μ) / 2)) ∧
          ∀ b, |(∫ l, (B false b l - B true b l) * h l ∂μ) / 2| < 2 * ((∫ l, |h l - 1| ∂μ) / 2) := by
  obtain ⟨Λ, i, M, μ, a, b, c, d⟩ := SignalBoundary.threshold_optimal h2 h4
  exact ⟨Λ, i, M.A, M.B, μ, M.A_meas, M.B_meas, M.A_val, M.B_val, a, fun x => b (.inl x),
    fun x => b (.inr x), c, fun h h1 h2 h3 h4 => ⟨fun x => d h h1 h2 h3 h4 (.inl x),
      fun x => d h h1 h2 h3 h4 (.inr x)⟩⟩

/-- B3, curve.  Pointer packets `g(y) = (3/4) max (1 - y², 0)`; Alice measures at the angle `π/4`, Bob at
`±π/8`; the Born weights of `(|00⟩ + |11⟩)/√2` are `cos²/2` (equal outcomes) and `sin²/2`. -/
theorem B3_curve_raw {T τ : ℝ} (hT : 1 ≤ T) (h0 : 0 ≤ τ) :
    let g : ℝ → ℝ := fun y => 3 / 4 * max (1 - y ^ 2) 0
    let μ : Measure (ℝ × ℝ) := (volume.withDensity fun y => ENNReal.ofReal (g y)).prod
      (volume.withDensity fun y => ENNReal.ofReal (g y))
    let σ : Bool → ℝ := fun s => if s then 1 else -1
    let θ : Bool → ℝ := fun y => Real.pi / 4 - (if y then -(Real.pi / 8) else Real.pi / 8)
    let P : Bool → Bool → Bool → ℝ := fun y s t =>
      if s = t then Real.cos (θ y) ^ 2 / 2 else Real.sin (θ y) ^ 2 / 2
    let ρ : Bool → ℝ → ℝ → ℝ → ℝ → ℝ := fun y tA tB yA yB =>
      ∑ s : Bool, ∑ t : Bool, P y s t * g (yA - σ s * tA) * g (yB - σ t * tB)
    let Run : Bool → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun y yA yB =>
      (∀ r, 0 ≤ r → r ≤ T → 0 < ρ y 0 r (yA 0) (yB r) ∧ HasDerivAt yB
        ((∑ s : Bool, ∑ t : Bool, σ t * (P y s t * g (yA 0 - σ s * 0) * g (yB r - σ t * r)))
          / ρ y 0 r (yA 0) (yB r)) r) ∧
      (∀ r, 0 ≤ r → r ≤ T → 0 < ρ y r T (yA r) (yB T) ∧ HasDerivAt yA
        ((∑ s : Bool, ∑ t : Bool, σ s * (P y s t * g (yA r - σ s * r) * g (yB T - σ t * T)))
          / ρ y r T (yA r) (yB T)) r)
    let plus : Bool → Set (ℝ × ℝ) := fun y =>
      {l | ∃ yA yB : ℝ → ℝ, yA 0 = l.1 ∧ yB 0 = l.2 ∧ Run y yA yB ∧ 0 < yA T}
    IsGreatest {s | ∃ h : ℝ × ℝ → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ l, 0 ≤ h l) ∧
      ∫ l, h l ∂μ = 1 ∧ (∫ l, |h l - 1| ∂μ) / 2 ≤ τ ∧
        s = (∫ l in plus false, h l ∂μ) - ∫ l in plus true, h l ∂μ}
      (min (2 * τ) (min (Real.sqrt 2 / 4 + τ) 1)) := by
  intro g μ σ θ P ρ Run plus
  let C := SignalBoundary.epanechnikov
  have hT' : C.R ≤ T := hT
  have hP : ∀ y s t, P y s t = (SignalBoundary.bellTable true y).P s t := by
    intro y s t
    have d := SignalBoundary.bellTable_same true y
    have q := SignalBoundary.bellTable_q true y t
    have c := Real.sin_sq_add_cos_sq (θ y)
    have e : SignalBoundary.angA true - SignalBoundary.angB y = θ y := by
      simp [SignalBoundary.angA, SignalBoundary.angB, θ]
    simp only [e] at d
    have dt := d true
    have df := d false
    unfold SignalBoundary.Table.q at q
    cases s <;> cases t <;> simp only [P, if_true, reduceCtorEq, if_false] at q ⊢ <;> linarith
  have hplus : ∀ y, plus y = SignalBoundary.plusSet C T y := by
    intro y
    have hrun : ∀ yA yB, Run y yA yB ↔ C.Run (SignalBoundary.bellTable true y) T yA yB := by
      intro yA yB
      have hP' : P y = (SignalBoundary.bellTable true y).P := funext fun s => funext fun t => hP y s t
      simp only [Run, ρ, hP']
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    ext l
    simp only [plus, SignalBoundary.plusSet, Set.mem_ofPred_eq, hrun]
  have k := SignalBoundary.bohm_signal_curve C h0
  rw [hplus, hplus]
  constructor
  · obtain ⟨h, a, b, c, d, e, f⟩ := k.1
    exact ⟨h, a, b, c, d, e, f.trans (SignalBoundary.bohm_trajectory_signal C hT' b).symm⟩
  · rintro _ ⟨h, a, b, c, d, e, rfl⟩
    exact k.2 ⟨h, a, b, c, d, e, SignalBoundary.bohm_trajectory_signal C hT' b⟩

/-- B4, the exact value: some protocol turns `ψ ↦ exp (-i η ⟨σ_z⟩ σ_z) ψ` into the signal
`sin (√2 η) / (2√2)`. -/
theorem B4_exact_raw (η : ℝ) :
    let Q := EuclideanSpace ℂ (Fin 2)
    let z : Q → ℝ := fun ψ => ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2
    let φ : Q → Q := fun ψ => !₂[Complex.exp (((-(η * z ψ) : ℝ) : ℂ) * Complex.I) * ψ 0,
      Complex.exp (((η * z ψ : ℝ) : ℂ) * Complex.I) * ψ 1]
    ∃ M : Q →L[ℂ] Q, M.IsPositive ∧ (1 - M).IsPositive ∧
      ∃ (n : ℕ) (Ψ : Q ⊗[ℂ] EuclideanSpace ℂ (Fin n))
        (b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))), ‖Ψ‖ = 1 ∧
        (let c := fun e => TensorProduct.rid ℂ Q (LinearMap.lTensor Q (innerₛₗ ℂ e) Ψ)
         let f := fun ψ => (inner ℂ (φ ψ) (M (φ ψ))).re
         (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
          - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k)))
        = Real.sin (Real.sqrt 2 * η) / (2 * Real.sqrt 2) := by
  intro Q z φ
  obtain ⟨π, E, a, b, e⟩ := SignalBoundary.kerr_signal η
  exact ⟨E, (ContinuousLinearMap.nonneg_iff_isPositive _).1 a, (ContinuousLinearMap.le_def _ _).1 b,
    π.n, π.Ψ, π.b₀, π.b₁, π.norm_one, e⟩

/-- B6, Diósi–Penrose: with probability `exp (-Γ t)` nothing happened, otherwise the state jumped to the
configuration `b i` with probability `|⟨b i, ψ⟩|²`.  No protocol signals. -/
theorem B6_dp_raw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) {Γ t : ℝ} (h : 0 ≤ Γ * t)
    (M : H →L[ℂ] H) (m0 : M.IsPositive) (m1 : (1 - M).IsPositive)
    (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)) (hΨ : ‖Ψ‖ = 1)
    (b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
    let nrm := fun v : H => ((‖v‖⁻¹ : ℝ) : ℂ) • v
    let f := fun ψ => Real.exp (-(Γ * t)) * (inner ℂ ψ (M ψ)).re
      + (1 - Real.exp (-(Γ * t))) * ∑ i, ‖(inner ℂ (b i) ψ : ℂ)‖ ^ 2 * (inner ℂ (b i) (M (b i))).re
    (∑ k, ‖c (b₀ k)‖ ^ 2 * f (nrm (c (b₀ k)))) - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (nrm (c (b₁ k))) = 0 := by
  intro c nrm f
  have k := SignalBoundary.dp_silent b h M ((ContinuousLinearMap.nonneg_iff_isPositive _).2 m0)
    ((ContinuousLinearMap.le_def _ _).2 m1) ⟨n, Ψ, hΨ, b₀, b₁⟩
  have e : SignalBoundary.collapseProb (SignalBoundary.dpBranch b Γ t) M = f :=
    funext fun ψ => SignalBoundary.dp_prob b h M ψ
  rw [e] at k
  exact k

#print axioms B2_curve_raw
#print axioms B2_threshold_raw
#print axioms B3_curve_raw
#print axioms B4_exact_raw
#print axioms B6_dp_raw
