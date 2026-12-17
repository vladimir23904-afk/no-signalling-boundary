import SignalBoundary.Steering

/-! # The exact boundary between no-communication and signalling (nonlinear devices) -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The normalised state `v / ‖v‖`. -/
noncomputable def normalized (v : H) : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v

lemma norm_normalized {v : H} (hv : v ≠ 0) : ‖normalized v‖ = 1 := by
  rw [normalized, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

lemma norm_sq_smul_proj (v : H) : ‖v‖ ^ 2 • proj (normalized v) = proj v := by
  by_cases hv : v = 0
  · subst hv; simp [proj]
  · rw [normalized, proj_smul, smul_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), one_smul]

/-- A two-message protocol: Alice (space `H`) and Bob (`ℂⁿ`) share the entangled unit vector `Ψ`;
Bob encodes the message in the choice between the measurement bases `b₀` and `b₁`. -/
structure Protocol (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n)
  norm_one : ‖Ψ‖ = 1
  b₀ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))
  b₁ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))

/-- Probability that Alice's device `f` says "yes" when Bob measures in basis `b`:
outcome `k` occurs with probability `‖(1⊗⟨bₖ|)Ψ‖²` and leaves Alice the normalised state. -/
noncomputable def aliceProb {n : ℕ} (f : H → ℝ) (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n))
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) : ℝ :=
  ∑ k, ‖collapse (b k) Ψ‖ ^ 2 * f (normalized (collapse (b k) Ψ))

/-- The superluminal signal: the shift of Alice's probability caused by Bob's choice. -/
noncomputable def Protocol.signal (π : Protocol H) (f : H → ℝ) : ℝ :=
  aliceProb f π.Ψ π.b₀ - aliceProb f π.Ψ π.b₁

/-- Exchange the roles of the two messages. -/
def Protocol.swap (π : Protocol H) : Protocol H := { π with b₀ := π.b₁, b₁ := π.b₀ }

lemma Protocol.signal_swap (π : Protocol H) (f : H → ℝ) : π.swap.signal f = - π.signal f := by
  simp [Protocol.signal, Protocol.swap]

/-- A family of unnormalised vectors of total weight one is an ensemble. -/
lemma exists_ensemble {n : ℕ} (a : Fin n → H) (ha : ∑ k, ‖a k‖ ^ 2 = 1) :
    ∃ P : Ensemble (PureState H), P.density = ∑ k, proj (a k) ∧
      ∀ f : H → ℝ, P.avg (fun ψ => f ψ) = ∑ k, ‖a k‖ ^ 2 * f (normalized (a k)) := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k, a k ≠ 0 := by
    by_contra hc; push Not at hc
    simp [hc] at ha
  let g : Fin n → PureState H := fun k =>
    if h : a k = 0 then ⟨normalized (a k₀), norm_normalized hk₀⟩
    else ⟨normalized (a k), norm_normalized h⟩
  refine ⟨⟨∑ k, Finsupp.single (g k) (‖a k‖ ^ 2), fun x => ?_, ?_⟩, ?_, fun f => ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Finsupp.single_apply]; split_ifs <;> positivity
  · rw [map_sum]
    refine Eq.trans ?_ ha
    exact Finset.sum_congr rfl fun k _ => by simp [Finsupp.linearCombination_single]
  · change Finsupp.linearCombination ℝ _ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.linearCombination_single, ← norm_sq_smul_proj (a k)]
    by_cases h : a k = 0
    · simp [h]
    · simp [g, h]
  · change Finsupp.linearCombination ℝ _ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.linearCombination_single, smul_eq_mul]
    by_cases h : a k = 0
    · simp [h]
    · simp [g, h]

/-- Amplitude vectors `√p ψ` of an ensemble. -/
lemma sum_support_amplitude {W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : Ensemble (PureState H)) (G : H → W) (T : H → W)
    (h : ∀ (p : ℝ) (ψ : H), 0 < p → ‖ψ‖ = 1 → G (((Real.sqrt p : ℝ) : ℂ) • ψ) = p • T ψ) :
    ∑ ψ : P.w.support, G (((Real.sqrt (P.w ψ) : ℝ) : ℂ) • ((ψ : PureState H) : H))
      = P.avg fun ψ => T ψ := by
  rw [Finset.sum_coe_sort P.w.support
    (fun ψ : PureState H => G (((Real.sqrt (P.w ψ) : ℝ) : ℂ) • (ψ : H)))]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  exact h _ _ (lt_of_le_of_ne (P.nonneg ψ) (Ne.symm (Finsupp.mem_support_iff.1 hψ))) ψ.2

lemma normalized_amplitude {p : ℝ} {ψ : H} (hp : 0 < p) (hψ : ‖ψ‖ = 1) :
    ‖((Real.sqrt p : ℝ) : ℂ) • ψ‖ ^ 2 = p ∧ normalized (((Real.sqrt p : ℝ) : ℂ) • ψ) = ψ := by
  have h1 : ‖((Real.sqrt p : ℝ) : ℂ) • ψ‖ = Real.sqrt p := by
    rw [norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg p)]
  refine ⟨by rw [h1, Real.sq_sqrt hp.le], ?_⟩
  rw [normalized, h1, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', Complex.ofReal_one, one_smul]

/-- Amplitudes of `P`, padded by zeros on the support of `Q`. -/
noncomputable def ampL (P Q : Ensemble (PureState H)) : P.w.support ⊕ Q.w.support → H :=
  Sum.elim (fun ψ => ((Real.sqrt (P.w ψ) : ℝ) : ℂ) • ((ψ : PureState H) : H)) (fun _ => 0)

/-- Amplitudes of `Q`, padded by zeros on the support of `P`. -/
noncomputable def ampR (P Q : Ensemble (PureState H)) : P.w.support ⊕ Q.w.support → H :=
  Sum.elim (fun _ => 0) (fun ψ => ((Real.sqrt (Q.w ψ) : ℝ) : ℂ) • ((ψ : PureState H) : H))

lemma sum_amp {W : Type*} [AddCommGroup W] [Module ℝ W] (P Q : Ensemble (PureState H)) {n : ℕ}
    (e : P.w.support ⊕ Q.w.support ≃ Fin n) (G T : H → W) (hG0 : G 0 = 0)
    (hG : ∀ (p : ℝ) (ψ : H), 0 < p → ‖ψ‖ = 1 → G (((Real.sqrt p : ℝ) : ℂ) • ψ) = p • T ψ) :
    ∑ i, G (ampL P Q (e.symm i)) = P.avg (fun ψ => T ψ) ∧
      ∑ i, G (ampR P Q (e.symm i)) = Q.avg (fun ψ => T ψ) := by
  constructor
  · rw [Equiv.sum_comp e.symm fun x => G (ampL P Q x), Fintype.sum_sum_type]
    simp only [ampL, Sum.elim_inl, Sum.elim_inr, hG0, Finset.sum_const_zero, add_zero]
    exact sum_support_amplitude P G T hG
  · rw [Equiv.sum_comp e.symm fun x => G (ampR P Q x), Fintype.sum_sum_type]
    simp only [ampR, Sum.elim_inl, Sum.elim_inr, hG0, Finset.sum_const_zero, zero_add]
    exact sum_support_amplitude Q G T hG

/-- Every pair of ensembles with equal density matrix is realised by a single entangled state
and two choices of Bob's measurement. -/
theorem exists_protocol (P Q : Ensemble (PureState H)) (h : P.density = Q.density) :
    ∃ π : Protocol H, ∀ f : H → ℝ,
      π.signal f = P.avg (fun ψ => f ψ) - Q.avg (fun ψ => f ψ) := by
  classical
  let e := Fintype.equivFin (P.w.support ⊕ Q.w.support)
  have hp := sum_amp P Q e proj proj (by simp [proj]) (fun p ψ hp hψ => by
    rw [proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le])
  obtain ⟨Ψ, b, b', hb, hb'⟩ := steering (fun i => ampL P Q (e.symm i))
    (fun i => ampR P Q (e.symm i)) (hp.1.trans (h.trans hp.2.symm))
  have hone : ‖Ψ‖ = 1 := by
    have h1 := sum_norm_collapse b Ψ
    simp only [hb] at h1
    have h2 := (sum_amp P Q e (fun x => ‖x‖ ^ 2) (fun _ => (1 : ℝ)) (by simp) (fun p ψ hp hψ => by
      simp only [(normalized_amplitude hp hψ).1, smul_eq_mul, mul_one])).1
    have h3 : ‖Ψ‖ ^ 2 = 1 := h1.symm.trans (h2.trans P.total)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  refine ⟨⟨_, Ψ, hone, b, b'⟩, fun f => ?_⟩
  have hf := sum_amp P Q e (fun x => ‖x‖ ^ 2 * f (normalized x)) f (by simp) (fun p ψ hp hψ => by
    simp only [(normalized_amplitude hp hψ).1, (normalized_amplitude hp hψ).2, smul_eq_mul])
  simp only [Protocol.signal, aliceProb, hb, hb']
  rw [← hf.1, ← hf.2]

/-- **Exact boundary theorem.**  Let `f` be the response of an arbitrary (nonlinear) device on pure
states of any Hilbert space.  No protocol with shared entanglement shifts Alice's probability by
more than `2δ` **iff** the device is `δ`-close, on all pure states, to the Born rule
`ψ ↦ ⟨ψ|E|ψ⟩` of a bounded self-adjoint operator. -/
theorem exact_boundary [CompleteSpace H] (f : H → ℝ) {C : ℝ}
    (hf : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ C) (δ : ℝ) :
    (∀ π : Protocol H, π.signal f ≤ 2 * δ) ↔
      ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born E ψ| ≤ δ := by
  rw [← ensemble_duality f hf δ]
  constructor
  · intro h P Q hPQ
    obtain ⟨π, hπ⟩ := exists_protocol P Q hPQ
    rw [← hπ f]; exact h π
  · intro h π
    obtain ⟨P, hP, hPf⟩ := exists_ensemble (fun k => collapse (π.b₀ k) π.Ψ)
      (by rw [sum_norm_collapse, π.norm_one, one_pow])
    obtain ⟨Q, hQ, hQf⟩ := exists_ensemble (fun k => collapse (π.b₁ k) π.Ψ)
      (by rw [sum_norm_collapse, π.norm_one, one_pow])
    have := h P Q (by rw [hP, hQ]; exact density_indep _ _ _)
    rw [hPf, hQf] at this
    exact this

/-- **No-signalling iff Born rule.**  A probability-valued device never signals iff it is the Born
rule of a genuine effect `0 ≤ F ≤ 1`.  Contrapositive: any nonlinearity whatsoever signals. -/
theorem no_signalling_iff_born [CompleteSpace H] (f : H → ℝ)
    (hf : ∀ ψ : H, ‖ψ‖ = 1 → f ψ ∈ Set.Icc 0 1) :
    (∀ π : Protocol H, π.signal f = 0) ↔
      ∃ F : H →L[ℂ] H, 0 ≤ F ∧ F ≤ 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → f ψ = born F ψ := by
  have hf' : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ 1 := fun ψ hψ => by
    rw [abs_of_nonneg (hf ψ hψ).1]; exact (hf ψ hψ).2
  constructor
  · intro h
    obtain ⟨E, hE, hE'⟩ := (exact_boundary f hf' 0).1 fun π => by rw [h π, mul_zero]
    obtain ⟨F, h0, h1, hF⟩ := exists_effect hf le_rfl hE (fun ψ hψ => by simpa using hE' ψ hψ)
    exact ⟨F, h0, h1, fun ψ hψ => by
      have := hF ψ hψ
      rw [zero_div] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))⟩
  · rintro ⟨F, h0, -, hF⟩ π
    have hs : IsSelfAdjoint F :=
      ((ContinuousLinearMap.nonneg_iff_isPositive F).1 h0).isSelfAdjoint
    have key := (exact_boundary f hf' 0).2 ⟨F, hs, fun ψ hψ => by rw [hF ψ hψ]; simp⟩
    have a := key π
    have b := key π.swap
    rw [Protocol.signal_swap] at b
    linarith

/-- **Robust form.**  If no protocol signals with bias above `ε`, the device is within
`ε/(1+ε)` of a genuine quantum effect (and by `effect_constant_sharp` this is optimal). -/
theorem near_effect_of_weak_signal [CompleteSpace H] (f : H → ℝ)
    (hf : ∀ ψ : H, ‖ψ‖ = 1 → f ψ ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ π : Protocol H, π.signal f ≤ ε) :
    ∃ F : H →L[ℂ] H, 0 ≤ F ∧ F ≤ 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born F ψ| ≤ ε / (1 + ε) := by
  have hf' : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ 1 := fun ψ hψ => by
    rw [abs_of_nonneg (hf ψ hψ).1]; exact (hf ψ hψ).2
  obtain ⟨E, hE, hE'⟩ := (exact_boundary f hf' (ε / 2)).1 fun π => by linarith [h π]
  exact exists_effect hf hε hE hE'

/-- **Guaranteed signal.**  If every observable misses the device by more than `δ` on some pure
state, then some protocol signals with bias more than `2δ`. -/
theorem signal_of_nonlinear [CompleteSpace H] (f : H → ℝ) {C : ℝ}
    (hf : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ C) {δ : ℝ}
    (h : ∀ E : H →L[ℂ] H, IsSelfAdjoint E → ∃ ψ : H, ‖ψ‖ = 1 ∧ δ < |f ψ - born E ψ|) :
    ∃ π : Protocol H, 2 * δ < π.signal f := by
  by_contra hc; push Not at hc
  obtain ⟨E, hE, hE'⟩ := (exact_boundary f hf δ).1 hc
  obtain ⟨ψ, hψ, hlt⟩ := h E hE
  exact absurd (hE' ψ hψ) (not_le.2 hlt)

end SignalBoundary
