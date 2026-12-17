import SignalBoundary
/-! Statements re-written from the informal text of RESULT.md using Mathlib only
(no project definition occurs in any TYPE below), then closed by the project theorem. -/
open InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- T1 -/
theorem T1_raw [CompleteSpace H] (f : H → ℝ) (C : ℝ) (hf : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ C) (δ : ℝ) :
    (∀ (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)), ‖Ψ‖ = 1 →
      ∀ b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      (let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
       (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))) ≤ 2 * δ) ↔
    ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - (inner ℂ ψ (E ψ)).re| ≤ δ :=
  ⟨fun h => (SignalBoundary.exact_boundary f hf δ).1 fun π => h π.n π.Ψ π.norm_one π.b₀ π.b₁,
   fun h n Ψ hΨ b₀ b₁ => (SignalBoundary.exact_boundary f hf δ).2 h ⟨n, Ψ, hΨ, b₀, b₁⟩⟩

/-- T2, existence -/
theorem T2_raw [CompleteSpace H] (f : H → ℝ) (hf : ∀ ψ : H, ‖ψ‖ = 1 → 0 ≤ f ψ ∧ f ψ ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)), ‖Ψ‖ = 1 →
      ∀ b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      (let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
       (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))) ≤ ε) :
    ∃ F : H →L[ℂ] H, F.IsPositive ∧ (1 - F).IsPositive ∧
      ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - (inner ℂ ψ (F ψ)).re| ≤ ε / (1 + ε) := by
  obtain ⟨F, a, b, c⟩ := SignalBoundary.near_effect_of_weak_signal f hf hε
    (fun π => h π.n π.Ψ π.norm_one π.b₀ π.b₁)
  exact ⟨F, (ContinuousLinearMap.nonneg_iff_isPositive _).1 a, (ContinuousLinearMap.le_def _ _).1 b, c⟩
end

/-- T5: deterministic two-setting model given by raw ±1-valued functions -/
theorem T5_raw {Λ : Type*} [MeasurableSpace Λ] (A B : Bool → Bool → Λ → ℝ)
    (hA : ∀ a b, Measurable (A a b)) (hB : ∀ a b, Measurable (B a b))
    (vA : ∀ a b l, A a b l = 1 ∨ A a b l = -1) (vB : ∀ a b l, B a b l = 1 ∨ B a b l = -1)
    (μ : Measure Λ) [IsProbabilityMeasure μ]
    (nsA : ∀ a, ∫ l, A a false l - A a true l ∂μ = 0)
    (nsB : ∀ b, ∫ l, B false b l - B true b l ∂μ = 0)
    (hS : ∫ l, A false false l * B false false l + A false true l * B false true l
      + A true false l * B true false l - A true true l * B true true l ∂μ = 2 * Real.sqrt 2)
    (τ : ℝ) (h0 : 0 ≤ τ) (hτ : τ ≤ (Real.sqrt 2 - 1) / 8) :
    ∃ h : Λ → ℝ, Measurable h ∧ (∀ l, 0 ≤ h l ∧ h l ≤ 2) ∧ ∫ l, h l ∂μ = 1 ∧
      (∫ l, |h l - 1| ∂μ) / 2 = τ ∧
      ((∃ a, (∫ l, (A a false l - A a true l) * h l ∂μ) / 2 = 2 * τ) ∨
       (∃ b, (∫ l, (B false b l - B true b l) * h l ∂μ) / 2 = 2 * τ)) := by
  obtain ⟨h, m, r, i, t, s, hs⟩ := SignalBoundary.quantum_nonequilibrium_signals
    ⟨A, B, hA, hB, vA, vB⟩ μ (by rintro (a | b); exacts [nsA a, nsB b]) hS h0 hτ
  refine ⟨h, m, r, i, t, ?_⟩
  rcases s with a | b
  · exact Or.inl ⟨a, hs⟩
  · exact Or.inr ⟨b, hs⟩

/-- T4 -/
theorem T4_raw (C : ℝ) : ∃ (G : Type) (_ : Fintype G)
    (p : G × Bool → EuclideanSpace ℂ (Option G) → ℝ) (ε : ℝ), 0 < ε ∧
    (∀ ψ, ‖ψ‖ = 1 → (∀ x, 0 ≤ p x ψ) ∧ ∑ x, p x ψ = 1) ∧
    (∀ (c : ℂ) ψ x, ‖c‖ = 1 → p x (c • ψ) = p x ψ) ∧
    (∀ (n : ℕ) (Ψ : EuclideanSpace ℂ (Option G) ⊗[ℂ] EuclideanSpace ℂ (Fin n)), ‖Ψ‖ = 1 →
      ∀ b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      (let c := fun e => TensorProduct.rid ℂ _ (LinearMap.lTensor _ (innerₛₗ ℂ e) Ψ)
       (∑ x, |(∑ k, ‖c (b₀ k)‖ ^ 2 * p x (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * p x (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))|) / 2) ≤ ε) ∧
    ∀ L : G × Bool → EuclideanSpace ℂ (Option G) →L[ℂ] EuclideanSpace ℂ (Option G),
      (∀ x, IsSelfAdjoint (L x)) →
      ∃ ψ, ‖ψ‖ = 1 ∧ C * ε < (∑ x, |p x ψ - (inner ℂ ψ (L x ψ)).re|) / 2 := by
  obtain ⟨G, i, p, ε, h0, h1, hc, h2, h3⟩ := SignalBoundary.no_dimension_free_bound C
  exact ⟨G, i, p, ε, h0, h1, hc, fun n Ψ hΨ b₀ b₁ => h2 ⟨n, Ψ, hΨ, b₀, b₁⟩, h3⟩
/-- T3 -/
theorem T3_raw {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : H → H) (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1) :
    (∀ M : H →L[ℂ] H, M.IsPositive → (1 - M).IsPositive →
      ∀ (n : ℕ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)), ‖Ψ‖ = 1 →
      ∀ b₀ b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      (let c := fun e => TensorProduct.rid ℂ H (LinearMap.lTensor H (innerₛₗ ℂ e) Ψ)
       let f := fun ψ => (inner ℂ (φ ψ) (M (φ ψ))).re
       (∑ k, ‖c (b₀ k)‖ ^ 2 * f (((‖c (b₀ k)‖⁻¹ : ℝ) : ℂ) • c (b₀ k)))
        - ∑ k, ‖c (b₁ k)‖ ^ 2 * f (((‖c (b₁ k)‖⁻¹ : ℝ) : ℂ) • c (b₁ k))) = 0) ↔
    ∀ M : H →L[ℂ] H, M.IsPositive → (1 - M).IsPositive → ∃ F : H →L[ℂ] H, F.IsPositive ∧
      (1 - F).IsPositive ∧ ∀ ψ : H, ‖ψ‖ = 1 → (inner ℂ (φ ψ) (M (φ ψ))).re = (inner ℂ ψ (F ψ)).re := by
  have key := SignalBoundary.evolution_silent_iff_born φ hφ
  simp only [ContinuousLinearMap.le_def, sub_zero] at key
  exact ⟨fun h => key.1 fun M a b π => h M a b π.n π.Ψ π.norm_one π.b₀ π.b₁,
    fun h M a b n Ψ hΨ b₀ b₁ => key.2 h M a b ⟨n, Ψ, hΨ, b₀, b₁⟩⟩

/-- T6 -/
theorem T6_raw {Λ : Type*} [MeasurableSpace Λ] (A B : Bool → Bool → Λ → ℝ)
    (hA : ∀ a b, Measurable (A a b)) (hB : ∀ a b, Measurable (B a b))
    (vA : ∀ a b l, A a b l = 1 ∨ A a b l = -1) (vB : ∀ a b l, B a b l = 1 ∨ B a b l = -1)
    (μ : Measure Λ) [IsProbabilityMeasure μ] :
    (∀ h : Λ → ℝ, Measurable h → (∀ l, 0 ≤ h l ∧ h l ≤ 2) → ∫ l, h l ∂μ = 1 →
      (∀ a, (∫ l, (A a false l - A a true l) * h l ∂μ) / 2 = 0) ∧
      ∀ b, (∫ l, (B false b l - B true b l) * h l ∂μ) / 2 = 0) ↔
    (∀ a, ∀ᵐ l ∂μ, A a false l - A a true l = 0) ∧ ∀ b, ∀ᵐ l ∂μ, B false b l - B true b l = 0 := by
  have key := SignalBoundary.HVModel.immune_iff_local ⟨A, B, hA, hB, vA, vB⟩ μ
  constructor
  · intro h
    have k := key.1 fun d m r i => by
      rintro (a | b); exacts [(h d m r i).1 a, (h d m r i).2 b]
    exact ⟨fun a => k (.inl a), fun b => k (.inr b)⟩
  · rintro ⟨a, b⟩ d m r i
    have k := key.2 (by rintro (x | x); exacts [a x, b x]) d m r i
    exact ⟨fun x => k (.inl x), fun x => k (.inr x)⟩
#print axioms T3_raw
#print axioms T6_raw
#print axioms T1_raw
#print axioms T2_raw
#print axioms T4_raw
#print axioms T5_raw
