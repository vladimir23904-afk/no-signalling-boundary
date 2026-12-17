import SignalBoundary.Effect
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Entanglement-assisted protocols and the finite Schrödinger–HJW steering theorem. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Bob projects his half onto `e`: `(1 ⊗ ⟨e|) Ψ`, the unnormalised conditional state of Alice. -/
noncomputable def collapse (e : K) : H ⊗[ℂ] K →ₗ[ℂ] H :=
  (TensorProduct.rid ℂ H).toLinearMap ∘ₗ LinearMap.lTensor H (innerₛₗ ℂ e)

@[simp] lemma collapse_tmul (e : K) (h : H) (k : K) :
    collapse e (h ⊗ₜ[ℂ] k) = inner ℂ e k • h := by
  simp [collapse]

/-- Alice projects onto `x`: `(⟨x| ⊗ 1) Ψ`. -/
noncomputable def slice (x : H) : H ⊗[ℂ] K →ₗ[ℂ] K :=
  (TensorProduct.lid ℂ K).toLinearMap ∘ₗ LinearMap.rTensor K (innerₛₗ ℂ x)

@[simp] lemma slice_tmul (x h : H) (k : K) :
    slice x (h ⊗ₜ[ℂ] k) = inner ℂ x h • k := by
  simp [slice]

lemma inner_collapse (x : H) (e : K) (Ψ : H ⊗[ℂ] K) :
    inner ℂ x (collapse e Ψ) = inner ℂ e (slice x Ψ) := by
  induction Ψ with
  | zero => simp
  | tmul h k => simp [inner_smul_right, mul_comm]
  | add a b ha hb => simp [inner_add_right, ha, hb]

variable {ι : Type*} [Fintype ι]

lemma expand_collapse (b : OrthonormalBasis ι ℂ K) (Ψ : H ⊗[ℂ] K) :
    Ψ = ∑ k, collapse (b k) Ψ ⊗ₜ[ℂ] b k := by
  induction Ψ with
  | zero => simp
  | tmul h k =>
    conv_lhs => rw [← b.sum_repr' k]
    rw [tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [collapse_tmul, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, add_tmul]

/-- Probabilities of Bob's outcomes sum to the squared norm of the shared state. -/
lemma sum_norm_collapse (b : OrthonormalBasis ι ℂ K) (Ψ : H ⊗[ℂ] K) :
    ∑ k, ‖collapse (b k) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  classical
  have h : (inner ℂ Ψ Ψ : ℂ) = ∑ k, inner ℂ (collapse (b k) Ψ) (collapse (b k) Ψ) := by
    conv_lhs => rw [expand_collapse b Ψ]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_tmul, b.inner_eq_one, mul_one]
    · intro j _ hj
      rw [inner_tmul, b.inner_eq_zero (Ne.symm hj), mul_zero]
    · simp
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

lemma inner_reduced (c : OrthonormalBasis ι ℂ K) (Ψ : H ⊗[ℂ] K) (x y : H) :
    inner ℂ x ((∑ k, proj (collapse (c k) Ψ)) y) = inner ℂ (slice y Ψ) (slice x Ψ) := by
  rw [sum_apply, inner_sum, ← c.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [proj, rankOne_apply, inner_smul_right, inner_collapse, ← inner_conj_symm _ y,
    inner_collapse, inner_conj_symm]

/-- Alice's reduced density matrix does not depend on Bob's measurement. -/
lemma density_indep {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι ℂ K)
    (b' : OrthonormalBasis ι' ℂ K) (Ψ : H ⊗[ℂ] K) :
    ∑ k, proj (collapse (b k) Ψ) = ∑ k, proj (collapse (b' k) Ψ) := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [inner_reduced, inner_reduced]

/-- **Steering (finite Schrödinger–HJW theorem).**  Two families of vectors with the same
density matrix are obtained from one shared vector by two choices of Bob's basis. -/
theorem steering [DecidableEq ι] (v w : ι → H) (h : ∑ i, proj (v i) = ∑ i, proj (w i)) :
    ∃ (Ψ : H ⊗[ℂ] EuclideanSpace ℂ ι) (b b' : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)),
      (∀ i, collapse (b i) Ψ = v i) ∧ ∀ i, collapse (b' i) Ψ = w i := by
  let A : (ι → H) → H →ₗ[ℂ] EuclideanSpace ℂ ι := fun u =>
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap ∘ₗ LinearMap.pi fun i => innerₛₗ ℂ (u i)
  have Aapp : ∀ u x i, A u x i = inner ℂ (u i) x := fun u x i => rfl
  have nsq : ∀ u x, ((‖A u x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x ((∑ i, proj (u i)) x) := by
    intro u x
    rw [EuclideanSpace.norm_sq_eq, sum_apply, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Aapp, proj, rankOne_apply, inner_smul_right, ← inner_conj_symm x, Complex.mul_conj']
  have hn : ∀ x, ‖A v x‖ = ‖A w x‖ := by
    intro x
    have : ((‖A v x‖ ^ 2 : ℝ) : ℂ) = ((‖A w x‖ ^ 2 : ℝ) : ℂ) := by rw [nsq, nsq, h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (Complex.ofReal_injective this)
  have hker : LinearMap.ker (A v) ≤ LinearMap.ker (A w) := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, ← hn, hx, norm_zero]
  -- the partial isometry on the range, extended to a unitary
  let L₀ : LinearMap.range (A v) →ₗ[ℂ] EuclideanSpace ℂ ι :=
    (LinearMap.ker (A v)).liftQ (A w) hker ∘ₗ (A v).quotKerEquivRange.symm.toLinearMap
  have L₀app : ∀ x, L₀ ⟨A v x, LinearMap.mem_range_self _ x⟩ = A w x := by
    intro x
    have : (A v).quotKerEquivRange.symm ⟨A v x, LinearMap.mem_range_self _ x⟩
        = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  let L₁ : LinearMap.range (A v) →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := L₀
      norm_map' := by
        rintro ⟨_, x, rfl⟩
        rw [L₀app, ← hn]; rfl }
  let U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    L₁.extend.toLinearIsometryEquiv rfl
  have hU : ∀ x, U (A v x) = A w x := by
    intro x
    have := L₁.extend_apply ⟨A v x, LinearMap.mem_range_self _ x⟩
    exact this.trans (L₀app x)
  let ε := EuclideanSpace.basisFun ι ℂ
  -- Bob's second basis: complex conjugate of `U⁻¹ ε`
  let c : ι → EuclideanSpace ℂ ι := fun j => WithLp.toLp 2 fun i => conj (U.symm (ε j) i)
  have hc : Orthonormal ℂ c := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : inner ℂ (c i) (c j) = conj (inner ℂ (U.symm (ε i)) (U.symm (ε j)) : ℂ) := by
      simp only [c, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul]
    rw [h1, LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.1 ε.orthonormal i j]
    split_ifs <;> simp
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range c) := by
    rw [hc.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  let b' : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := OrthonormalBasis.mk hc hspan
  refine ⟨∑ i, v i ⊗ₜ[ℂ] ε i, ε, b', fun i => ?_, fun j => ?_⟩
  · rw [map_sum, Finset.sum_eq_single i]
    · rw [collapse_tmul, ε.inner_eq_one, one_smul]
    · intro k _ hk
      rw [collapse_tmul, ε.inner_eq_zero (Ne.symm hk), zero_smul]
    · simp
  · refine ext_inner_right ℂ fun x => ?_
    have e1 : inner ℂ (w j) x = inner ℂ (U.symm (ε j)) (A v x) := by
      rw [← LinearIsometryEquiv.inner_map_map U, hU, LinearIsometryEquiv.apply_symm_apply,
        ← Aapp w x j]
      simp [ε, EuclideanSpace.inner_single_left]
    have e2 : ∀ i, inner ℂ (b' j) (ε i) = U.symm (ε j) i := by
      intro i
      have : b' j = c j := by simp [b']
      rw [this]; simp [c, ε, EuclideanSpace.inner_single_right]
    rw [e1, map_sum, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [collapse_tmul, e2, inner_smul_left, Aapp]
    simp [mul_comm]

end SignalBoundary
