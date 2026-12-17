import SignalBoundary.Duality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Positive

/-! From linear functionals of the density matrix to bounded self-adjoint operators and effects. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projector `|v⟩⟨v|` (unnormalised). -/
noncomputable def proj (v : H) : H →L[ℂ] H := rankOne ℂ v v

/-- Pure states: unit vectors. -/
abbrev PureState (H : Type*) [NormedAddCommGroup H] := {ψ : H // ‖ψ‖ = 1}

/-- Born expectation `⟨ψ|E|ψ⟩`. -/
noncomputable def born (E : H →L[ℂ] H) (ψ : H) : ℝ := (inner ℂ ψ (E ψ)).re

/-- symmetrised form `ℓ(|v⟩⟨u| + |u⟩⟨v|)` -/
noncomputable def symForm (ℓ : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (u v : H) : ℝ :=
  ℓ (rankOne ℂ v u + rankOne ℂ u v)

section form
variable (ℓ : (H →L[ℂ] H) →ₗ[ℝ] ℝ)

lemma symForm_comm (u v : H) : symForm ℓ u v = symForm ℓ v u := by
  unfold symForm; rw [add_comm]

lemma symForm_add_right (u v w : H) : symForm ℓ u (v + w) = symForm ℓ u v + symForm ℓ u w := by
  unfold symForm
  rw [← map_add]; congr 1
  simp only [map_add, add_apply]; abel

lemma symForm_smul_right (r : ℝ) (u v : H) :
    symForm ℓ u ((r : ℂ) • v) = r * symForm ℓ u v := by
  unfold symForm
  rw [← smul_eq_mul, ← map_smul]; congr 1
  ext x
  simp only [add_apply, smul_apply, rankOne_apply, inner_smul_left, Complex.conj_ofReal, smul_add,
    smul_smul, ← Complex.coe_smul]
  rw [mul_comm (inner ℂ u x) (r : ℂ)]

lemma symForm_I_I (u v : H) : symForm ℓ (Complex.I • u) (Complex.I • v) = symForm ℓ u v := by
  unfold symForm; congr 1
  ext x
  simp [smul_smul]

lemma symForm_neg_right (u v : H) : symForm ℓ u (-v) = - symForm ℓ u v := by
  have := symForm_smul_right ℓ (-1) u v
  simpa using this

lemma symForm_I_left (u v : H) : symForm ℓ (Complex.I • u) v = - symForm ℓ u (Complex.I • v) := by
  have h := symForm_I_I ℓ u (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, symForm_neg_right] at h
  linarith

lemma symForm_self (v : H) : symForm ℓ v v = 2 * ℓ (proj v) := by
  unfold symForm proj; rw [map_add]; ring

lemma symForm_self_I (v : H) : symForm ℓ v (Complex.I • v) = 0 := by
  have h1 := symForm_I_left ℓ v v
  have h2 := symForm_comm ℓ v (Complex.I • v)
  linarith

lemma symForm_smul_c (c : ℂ) (u v : H) :
    symForm ℓ u (c • v) = c.re * symForm ℓ u v + c.im * symForm ℓ u (Complex.I • v) := by
  have : c • v = (c.re : ℂ) • v + (c.im : ℂ) • (Complex.I • v) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [this, symForm_add_right, symForm_smul_right, symForm_smul_right]

/-- The complex sesquilinear form whose diagonal is `ℓ(|v⟩⟨v|)`. -/
noncomputable def cform (u v : H) : ℂ :=
  (1 / 2 : ℂ) * (symForm ℓ u v - Complex.I * symForm ℓ u (Complex.I • v))

lemma cform_add_right (u v w : H) : cform ℓ u (v + w) = cform ℓ u v + cform ℓ u w := by
  unfold cform; rw [smul_add, symForm_add_right, symForm_add_right]; push_cast; ring

lemma cform_smul_right (c : ℂ) (u v : H) : cform ℓ u (c • v) = c * cform ℓ u v := by
  unfold cform
  rw [smul_comm Complex.I c v, symForm_smul_c ℓ c u v, symForm_smul_c ℓ c u (Complex.I • v),
    smul_smul, Complex.I_mul_I, neg_one_smul, symForm_neg_right]
  apply Complex.ext <;> simp <;> ring

lemma cform_conj (u v : H) : cform ℓ u v = conj (cform ℓ v u) := by
  unfold cform
  have h := symForm_I_left ℓ u v
  rw [symForm_comm] at h
  rw [symForm_comm ℓ v u, h]
  apply Complex.ext <;> simp

lemma cform_add_left (u v w : H) : cform ℓ (u + v) w = cform ℓ u w + cform ℓ v w := by
  rw [cform_conj, cform_add_right, map_add, ← cform_conj, ← cform_conj]

lemma cform_smul_left (c : ℂ) (u v : H) : cform ℓ (c • u) v = conj c * cform ℓ u v := by
  rw [cform_conj, cform_smul_right, map_mul, ← cform_conj]

lemma cform_self (v : H) : cform ℓ v v = (ℓ (proj v) : ℂ) := by
  unfold cform; rw [symForm_self, symForm_self_I]; push_cast; ring

lemma proj_smul (c : ℂ) (v : H) : proj (c • v) = (‖c‖ ^ 2 : ℝ) • proj v := by
  ext x
  simp only [proj, rankOne_apply, inner_smul_left, smul_apply, smul_smul]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  rw [← Complex.conj_mul']
  ring

lemma quad_bound {C : ℝ} (hC : ∀ ψ : H, ‖ψ‖ = 1 → |ℓ (proj ψ)| ≤ C) (v : H) :
    |ℓ (proj v)| ≤ C * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [proj]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h2 := hC _ h1
  rw [proj_smul, map_smul, smul_eq_mul, abs_mul, Complex.norm_real, norm_inv, norm_norm,
    abs_of_nonneg (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
  linarith

lemma symForm_bound {C : ℝ} (hC : ∀ ψ : H, ‖ψ‖ = 1 → |ℓ (proj ψ)| ≤ C) (u v : H) :
    |symForm ℓ u v| ≤ 2 * C * ‖u‖ * ‖v‖ := by
  have base : ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 → |symForm ℓ a b| ≤ 2 * C := by
    intro a b ha hb
    have e1 : 2 * symForm ℓ a b = ℓ (proj (a + b)) - ℓ (proj (a - b)) := by
      unfold symForm proj
      rw [← map_sub, two_mul, ← map_add]; congr 1
      simp only [map_add, map_sub, add_apply, sub_apply]
      abel
    have p := parallelogram_law_with_norm ℂ a b
    have b1 := quad_bound ℓ hC (a + b)
    have b2 := quad_bound ℓ hC (a - b)
    rw [ha, hb] at p
    rw [abs_le] at *
    constructor <;> nlinarith
  by_cases hu : u = 0
  · subst hu; simp [symForm]
  by_cases hv : v = 0
  · subst hv; simp [symForm]
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have unit : ∀ w : H, ‖w‖ ≠ 0 → ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 := fun w hw => by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hw]
  have h := base _ _ (unit u hnu) (unit v hnv)
  rw [symForm_smul_right, symForm_comm, symForm_smul_right, symForm_comm, ← mul_assoc, abs_mul,
    abs_of_nonneg (by positivity), ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h
  linarith

/-- A functional linear in the density matrix and bounded on pure states is given by a
bounded self-adjoint operator. -/
theorem exists_operator [CompleteSpace H] {C : ℝ}
    (hC : ∀ ψ : H, ‖ψ‖ = 1 → |ℓ (proj ψ)| ≤ C) :
    ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ v, inner ℂ (E v) v = (ℓ (proj v) : ℂ) := by
  let B₀ : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (cform ℓ)
    (cform_add_left ℓ) (fun c u v => by simpa using cform_smul_left ℓ c u v)
    (cform_add_right ℓ) (fun c u v => by simpa using cform_smul_right ℓ c u v)
  have hB : ∀ u v, ‖B₀ u v‖ ≤ 2 * C * ‖u‖ * ‖v‖ := by
    intro u v
    change ‖cform ℓ u v‖ ≤ _
    unfold cform
    have h1 := symForm_bound ℓ hC u v
    have h2 := symForm_bound ℓ hC u (Complex.I • v)
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    rw [norm_mul]
    have h3 := norm_sub_le (symForm ℓ u v : ℂ) (Complex.I * symForm ℓ u (Complex.I • v))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]; linarith
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := B₀.mkContinuous₂ (2 * C) hB
  have hE : ∀ v, inner ℂ (continuousLinearMapOfBilin B v) v = (ℓ (proj v) : ℂ) := by
    intro v
    rw [continuousLinearMapOfBilin_apply]
    exact cform_self ℓ v
  refine ⟨continuousLinearMapOfBilin B, ?_, hE⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  change conj (inner ℂ (continuousLinearMapOfBilin B v) v) = _
  rw [hE]; simp [hE]

end form

/-- The density matrix of an ensemble of pure states. -/
noncomputable def Ensemble.density (P : Ensemble (PureState H)) : H →L[ℂ] H :=
  P.avg fun ψ => proj (ψ : H)

/-- If a charge on pure states has zero density matrix, every Born expectation of it vanishes
(valid in any dimension; no trace on bounded operators is needed). -/
lemma born_of_density_zero (E : H →L[ℂ] H) (μ : PureState H →₀ ℝ)
    (h : Finsupp.linearCombination ℝ (fun ψ : PureState H => proj (ψ : H)) μ = 0) :
    Finsupp.linearCombination ℝ (fun ψ : PureState H => born E ψ) μ = 0 := by
  classical
  let S : Submodule ℂ H := Submodule.span ℂ ((μ.support.image Subtype.val : Finset H) : Set H)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_finset ℂ _
  let b := stdOrthonormalBasis ℂ S
  have hmem : ∀ ψ ∈ μ.support, (ψ : H) ∈ S := fun ψ hψ =>
    Submodule.subset_span (by simpa using ⟨ψ.2, by simpa using hψ⟩)
  -- `⟨ψ|E|ψ⟩ = ∑ₖ ⟨bₖ| (|ψ⟩⟨ψ|) E |bₖ⟩`
  have expand : ∀ ψ ∈ μ.support, inner ℂ (ψ : H) (E ψ) =
      ∑ k, inner ℂ (b k : H) (proj (ψ : H) (E (b k : H))) := by
    intro ψ hψ
    have h1 : (ψ : H) = ∑ k, inner ℂ (b k : H) (ψ : H) • (b k : H) := by
      have := congrArg (Subtype.val) (b.sum_repr' ⟨(ψ : H), hmem ψ hψ⟩)
      simpa using this.symm
    calc inner ℂ (ψ : H) (E ψ)
        = inner ℂ (ψ : H) (E (∑ k, inner ℂ (b k : H) (ψ : H) • (b k : H))) := by rw [← h1]
      _ = ∑ k, inner ℂ (b k : H) (proj (ψ : H) (E (b k : H))) := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [proj, rankOne_apply, map_smul, inner_smul_right]
          ring
  have hsum : (∑ ψ ∈ μ.support, (μ ψ : ℂ) * inner ℂ (ψ : H) (E ψ)) = 0 := by
    calc (∑ ψ ∈ μ.support, (μ ψ : ℂ) * inner ℂ (ψ : H) (E ψ))
        = ∑ ψ ∈ μ.support, ∑ k, (μ ψ : ℂ) *
            inner ℂ (b k : H) (proj (ψ : H) (E (b k : H))) :=
          Finset.sum_congr rfl fun ψ hψ => by rw [expand ψ hψ, Finset.mul_sum]
      _ = ∑ k, inner ℂ (b k : H)
            ((Finsupp.linearCombination ℝ (fun ψ : PureState H => proj (ψ : H)) μ)
              (E (b k : H))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [smul_apply, ← Complex.coe_smul, inner_smul_right]
      _ = 0 := by rw [h]; simp
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have := congrArg Complex.re hsum
  simpa [born, Complex.re_sum] using this

/-- The no-communication theorem for linear (Born-rule) devices, in ensemble form. -/
lemma avg_born_eq (E : H →L[ℂ] H) (P Q : Ensemble (PureState H)) (h : P.density = Q.density) :
    P.avg (fun ψ => born E ψ) = Q.avg (fun ψ => born E ψ) := by
  have := born_of_density_zero E (P.w - Q.w) (by
    rw [map_sub]; exact sub_eq_zero.2 h)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

/-- `f` is the response function of Alice's device.  It signals with bias at most `2δ` between
ensembles with equal density matrix iff it is `δ`-close to the Born rule of some observable. -/
theorem ensemble_duality [CompleteSpace H] (f : H → ℝ) {C : ℝ} (hf : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ C)
    (δ : ℝ) :
    (∀ P Q : Ensemble (PureState H), P.density = Q.density →
        P.avg (fun ψ => f ψ) - Q.avg (fun ψ => f ψ) ≤ 2 * δ) ↔
      ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born E ψ| ≤ δ := by
  have key := duality (X := PureState H) (W := (H →L[ℂ] H) × ℝ) (fun ψ => (proj (ψ : H), 1))
    (LinearMap.snd ℝ _ ℝ) (fun _ => rfl) (fun ψ => f ψ) δ
  have havg : ∀ P : Ensemble (PureState H),
      P.avg (fun ψ => ((proj (ψ : H), 1) : (H →L[ℂ] H) × ℝ)) = (P.density, 1) := by
    intro P
    apply Prod.ext
    · simp only [Ensemble.avg, Ensemble.density, Finsupp.linearCombination_apply, Finsupp.sum,
        Prod.fst_sum, Prod.smul_fst]
    · refine Eq.trans ?_ P.total
      simp only [Ensemble.avg, Finsupp.linearCombination_apply, Finsupp.sum,
        Prod.snd_sum, Prod.smul_snd]
  constructor
  · intro h
    obtain ⟨ℓ, hℓ⟩ := key.1 fun P Q hPQ => h P Q (by
      rw [havg, havg] at hPQ; exact congrArg Prod.fst hPQ)
    let ℓ₁ : (H →L[ℂ] H) →ₗ[ℝ] ℝ := ℓ ∘ₗ LinearMap.inl ℝ _ ℝ
    let c : ℝ := ℓ (0, 1)
    have hsplit : ∀ ψ : H, ℓ (proj ψ, 1) = ℓ₁ (proj ψ) + c := by
      intro ψ
      simp only [ℓ₁, c, LinearMap.comp_apply, LinearMap.inl_apply]
      rw [← map_add]; simp
    have hb : ∀ ψ : H, ‖ψ‖ = 1 → |ℓ₁ (proj ψ)| ≤ C + δ + |c| := by
      intro ψ hψ
      have h1 := hℓ ⟨ψ, hψ⟩
      have h2 := hf ψ hψ
      simp only [hsplit] at h1
      have h3 := neg_abs_le c
      have h4 := le_abs_self c
      rw [abs_le] at *
      constructor <;> linarith
    obtain ⟨E, hE, hE'⟩ := exists_operator ℓ₁ hb
    refine ⟨E + c • ContinuousLinearMap.id ℂ H, ?_, fun ψ hψ => ?_⟩
    · refine hE.add ?_
      exact (IsSelfAdjoint.all c).smul (IsSelfAdjoint.one (H →L[ℂ] H))
    · have h1 := hℓ ⟨ψ, hψ⟩
      simp only [hsplit] at h1
      have : born (E + c • ContinuousLinearMap.id ℂ H) ψ = ℓ₁ (proj ψ) + c := by
        unfold born
        rw [add_apply, inner_add_right, Complex.add_re, ← inner_conj_symm, hE']
        simp only [smul_apply, ContinuousLinearMap.id_apply]
        rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
        simp
      rw [this]; exact h1
  · rintro ⟨E, -, hE⟩ P Q hPQ
    have hB := avg_born_eq E P Q hPQ
    refine (duality (X := PureState H) (W := ℝ × ℝ) (fun ψ => (born E ψ, 1))
      (LinearMap.snd ℝ _ ℝ) (fun _ => rfl) (fun ψ => f ψ) δ).2
      ⟨LinearMap.fst ℝ _ _, fun ψ => hE ψ ψ.2⟩ P Q ?_
    have havg' : ∀ R : Ensemble (PureState H),
        R.avg (fun ψ => ((born E ψ, 1) : ℝ × ℝ)) = (R.avg (fun ψ => born E ψ), 1) := by
      intro R
      apply Prod.ext
      · simp only [Ensemble.avg, Finsupp.linearCombination_apply, Finsupp.sum,
          Prod.fst_sum, Prod.smul_fst]
      · refine Eq.trans ?_ R.total
        simp only [Ensemble.avg, Finsupp.linearCombination_apply, Finsupp.sum,
          Prod.snd_sum, Prod.smul_snd]
    rw [havg', havg', hB]

end SignalBoundary
