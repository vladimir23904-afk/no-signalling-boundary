import SignalBoundary
/-! Statements of the plan items B1–B7 written with Mathlib only: no project definition occurs in any
TYPE below (explicit exceptions are named).  Each is then closed by the project theorem. -/
open InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

/-- B1: signal of an arbitrary (possibly singular) nonequilibrium probability measure `ρ`. -/
theorem B1_raw {Λ : Type*} [MeasurableSpace Λ] (A B : Bool → Bool → Λ → ℝ)
    (hA : ∀ a b, Measurable (A a b)) (hB : ∀ a b, Measurable (B a b))
    (vA : ∀ a b l, A a b l = 1 ∨ A a b l = -1) (vB : ∀ a b l, B a b l = 1 ∨ B a b l = -1)
    (μ ρ : Measure Λ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (nsA : ∀ a, ∫ l, A a false l - A a true l ∂μ = 0)
    (nsB : ∀ b, ∫ l, B false b l - B true b l ∂μ = 0)
    (τ : ℝ) (hτ : ∀ s, MeasurableSet s → |ρ.real s - μ.real s| ≤ τ) :
    (∀ a, |(∫ l, A a false l - A a true l ∂ρ) / 2| ≤ 2 * τ) ∧
      ∀ b, |(∫ l, B false b l - B true b l ∂ρ) / 2| ≤ 2 * τ := by
  have h := SignalBoundary.HVModel.signal_le_measure ⟨A, B, hA, hB, vA, vB⟩ μ
    (by rintro (a | b); exacts [nsA a, nsB b]) ρ hτ
  exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩

/-- B3 (equilibrium): for every unit vector `Ψ` of any two two-level systems and all pairs of
measurement bases, and the packet `g(y) = (3/4) max (1 - y², 0)`: for almost every pair of initial
pointer positions there are trajectories solving the two-stage de Broglie guidance equation, written
out explicitly; and the positions from which the pointers end at the sides `(s, t)` have
`|Ψ₀|²`-measure equal to the Born probability. -/
theorem B3_born_raw {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Ψ : H ⊗[ℂ] K) (hΨ : ‖Ψ‖ = 1)
    (a : OrthonormalBasis Bool ℂ H) (b : OrthonormalBasis Bool ℂ K) (T : ℝ) (hT : 1 ≤ T) :
    let g : ℝ → ℝ := fun y => 3 / 4 * max (1 - y ^ 2) 0
    let μ₁ : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (g y)
    let σ : Bool → ℝ := fun s => if s then 1 else -1
    let P : Bool → Bool → ℝ := fun s t =>
      ‖(inner ℂ (a s) (TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ (b t)) Ψ)) : ℂ)‖ ^ 2
    let ρ : ℝ → ℝ → ℝ → ℝ → ℝ := fun tA tB yA yB =>
      ∑ s : Bool, ∑ t : Bool, P s t * g (yA - σ s * tA) * g (yB - σ t * tB)
    let Run : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun yA yB =>
      (∀ τ, 0 ≤ τ → τ ≤ T → 0 < ρ 0 τ (yA 0) (yB τ) ∧ HasDerivAt yB
        ((∑ s : Bool, ∑ t : Bool, σ t * (P s t * g (yA 0 - σ s * 0) * g (yB τ - σ t * τ)))
          / ρ 0 τ (yA 0) (yB τ)) τ) ∧
      (∀ τ, 0 ≤ τ → τ ≤ T → 0 < ρ τ T (yA τ) (yB T) ∧ HasDerivAt yA
        ((∑ s : Bool, ∑ t : Bool, σ s * (P s t * g (yA τ - σ s * τ) * g (yB T - σ t * T)))
          / ρ τ T (yA τ) (yB T)) τ)
    (∀ᵐ l ∂(μ₁.prod μ₁), ∃ yA yB : ℝ → ℝ, yA 0 = l.1 ∧ yB 0 = l.2 ∧ Run yA yB) ∧
      ∀ s t : Bool, (μ₁.prod μ₁).real {l | ∃ yA yB : ℝ → ℝ, yA 0 = l.1 ∧ yB 0 = l.2 ∧ Run yA yB ∧
        0 < σ s * yA T ∧ 0 < σ t * yB T} = P s t := by
  intro g μ₁ σ P ρ Run
  let C := SignalBoundary.epanechnikov
  let W := SignalBoundary.bornTable Ψ hΨ a b
  have hT' : C.R ≤ T := hT
  have iff : ∀ yA yB, Run yA yB ↔ C.Run W T yA yB := fun yA yB =>
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have ae := C.ae_run W hT'
  constructor
  · filter_upwards [ae] with l hl
    obtain ⟨yA, yB, h1, h2, h3, -⟩ := hl
    exact ⟨yA, yB, h1, h2, (iff _ _).2 h3⟩
  · intro s t
    refine Eq.trans ?_ (C.born_table W s t)
    refine measureReal_congr ?_
    filter_upwards [ae] with l hl
    obtain ⟨yA, yB, a0, b0, r, oB, oA⟩ := hl
    have sgn : ∀ (u s : Bool) (z : ℝ), (if u then 0 < z else z < 0) → (0 < σ s * z ↔ u = s) := by
      intro u s z hz
      cases u <;> cases s <;> simp only [σ, if_true, Bool.false_eq_true, if_false, one_mul,
        neg_one_mul, iff_true, iff_false, not_lt, Left.neg_pos_iff,
        Bool.true_eq_false] at hz ⊢ <;> linarith
    refine propext ⟨?_, ?_⟩
    · rintro ⟨zA, zB, c0, d0, r', h1, h2⟩
      have o := C.run_outcome hT' ((iff _ _).1 r')
      rw [c0, d0] at o
      exact ⟨(sgn _ _ _ o.2).1 h1, (sgn _ _ _ o.1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨yA, yB, a0, b0, (iff _ _).2 r, (sgn _ _ _ oA).2 h1, (sgn _ _ _ oB).2 h2⟩

/-- B3 (nonequilibrium): the exact curve in terms of trajectories; `plusSet` is the set of initial
positions from which Alice's pointer ends at the `+` side. -/
theorem B3_curve (C : SignalBoundary.Packet) {T τ : ℝ} (hT : C.R ≤ T) (h0 : 0 ≤ τ) :
    IsGreatest {s | ∃ h : ℝ × ℝ → ℝ, Measurable h ∧ Integrable h C.eq2 ∧ (∀ l, 0 ≤ h l) ∧
      ∫ l, h l ∂C.eq2 = 1 ∧ (∫ l, |h l - 1| ∂C.eq2) / 2 ≤ τ ∧
        s = (∫ l in SignalBoundary.plusSet C T false, h l ∂C.eq2)
          - ∫ l in SignalBoundary.plusSet C T true, h l ∂C.eq2}
      (min (2 * τ) (min (Real.sqrt 2 / 4 + τ) 1)) := by
  have k := SignalBoundary.bohm_signal_curve C h0
  constructor
  · obtain ⟨h, a, b, c, d, e, f⟩ := k.1
    exact ⟨h, a, b, c, d, e, f.trans (SignalBoundary.bohm_trajectory_signal C hT b).symm⟩
  · rintro _ ⟨h, a, b, c, d, e, rfl⟩
    exact k.2 ⟨h, a, b, c, d, e, SignalBoundary.bohm_trajectory_signal C hT b⟩

/-- B4: the evolution `ψ ↦ exp (-i η ⟨σ_z⟩ σ_z) ψ` signals for every `0 < |η| ≤ 1`, with strength
between `|η|/5` and `2|η|`. -/
theorem B4_raw (η : ℝ) (h0 : η ≠ 0) (h1 : |η| ≤ 1) :
    let Q := EuclideanSpace ℂ (Fin 2)
    let z : Q → ℝ := fun ψ => ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2
    let φ : Q → Q := fun ψ => !₂[Complex.exp (((-(η * z ψ) : ℝ) : ℂ) * Complex.I) * ψ 0,
      Complex.exp (((η * z ψ : ℝ) : ℂ) * Complex.I) * ψ 1]
    let sig : (Q →L[ℂ] Q) → (n : ℕ) → (Q ⊗[ℂ] EuclideanSpace ℂ (Fin n)) →
        OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) →
        OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) → ℝ := fun M _ Ψ b₀ b₁ =>
      let c := fun e => TensorProduct.rid ℂ Q (LinearMap.lTensor Q (innerₛₗ ℂ e) Ψ)
      let f := fun ψ => (inner ℂ (φ ψ) (M (φ ψ))).re
      (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))
    (∃ M : Q →L[ℂ] Q, M.IsPositive ∧ (1 - M).IsPositive ∧ ∃ n Ψ b₀ b₁, ‖Ψ‖ = 1 ∧
      |η| / 5 ≤ |sig M n Ψ b₀ b₁|) ∧
    ∀ M : Q →L[ℂ] Q, M.IsPositive → (1 - M).IsPositive → ∀ n Ψ b₀ b₁, ‖Ψ‖ = 1 →
      sig M n Ψ b₀ b₁ ≤ 2 * |η| := by
  intro Q z φ sig
  constructor
  · obtain ⟨π, E, a, b, e, -⟩ := SignalBoundary.kerr_signal_pos h0 h1
    exact ⟨E, (ContinuousLinearMap.nonneg_iff_isPositive _).1 a, (ContinuousLinearMap.le_def _ _).1 b,
      π.n, π.Ψ, π.b₀, π.b₁, π.norm_one, e⟩
  · intro M m0 m1 n Ψ b₀ b₁ hΨ
    exact SignalBoundary.kerr_signal_le η M ((ContinuousLinearMap.nonneg_iff_isPositive _).2 m0)
      ((ContinuousLinearMap.le_def _ _).2 m1) ⟨n, Ψ, hΨ, b₀, b₁⟩

/-- B6: random collapse `ψ ↦ L k ψ / ‖L k ψ‖` with probability `‖L k ψ‖²`. -/
theorem B6_raw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] (L : ι → H →L[ℂ] H)
    (hL : ∑ k, (ContinuousLinearMap.adjoint (L k)).comp (L k) = 1)
    (M : H →L[ℂ] H) (m0 : M.IsPositive) (m1 : (1 - M).IsPositive)
    (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)) (hΨ : ‖Ψ‖ = 1)
    (b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
    let nrm := fun v : H => ((‖v‖⁻¹ : ℝ) : ℂ) • v
    let f := fun ψ => ∑ k, ‖L k ψ‖ ^ 2 * (inner ℂ (nrm (L k ψ)) (M (nrm (L k ψ)))).re
    (∑ k, ‖c (b₀ k)‖ ^ 2 * f (nrm (c (b₀ k)))) - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (nrm (c (b₁ k))) = 0 :=
  SignalBoundary.collapse_model_silent L hL M ((ContinuousLinearMap.nonneg_iff_isPositive _).2 m0)
    ((ContinuousLinearMap.le_def _ _).2 m1) ⟨n, Ψ, hΨ, b₀, b₁⟩

/-- B7: silent evolutions are constant, linear isometries or antilinear isometries, up to phase. -/
theorem B7_raw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : H → H) (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1) :
    (∀ M : H →L[ℂ] H, M.IsPositive → (1 - M).IsPositive →
      ∀ (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)), ‖Ψ‖ = 1 →
      ∀ b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      (let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
       let f := fun ψ => (inner ℂ (φ ψ) (M (φ ψ))).re
       (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))) = 0) ↔
      (∃ f, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • f) ∨
      (∃ U : H →ₗᵢ[ℂ] H, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • U ψ) ∨
      (∃ U : H →ₛₗᵢ[starRingEnd ℂ] H, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • U ψ) := by
  rw [← SignalBoundary.silent_structure φ hφ]
  constructor
  · intro h M a b π
    exact h M ((ContinuousLinearMap.nonneg_iff_isPositive _).1 a) ((ContinuousLinearMap.le_def _ _).1 b)
      π.n π.Ψ π.norm_one π.b₀ π.b₁
  · intro h M a b n Ψ hΨ b₀ b₁
    exact h M ((ContinuousLinearMap.nonneg_iff_isPositive _).2 a) ((ContinuousLinearMap.le_def _ _).2 b)
      ⟨n, Ψ, hΨ, b₀, b₁⟩

#print axioms B1_raw
#print axioms B3_born_raw
#print axioms B3_curve
#print axioms B4_raw
#print axioms B6_raw
#print axioms B7_raw
