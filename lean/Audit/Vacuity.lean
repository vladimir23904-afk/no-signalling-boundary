import SignalBoundary
open SignalBoundary InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

namespace Audit

abbrev Q := EuclideanSpace ℂ (Fin 2)
noncomputable abbrev e0 : Q := EuclideanSpace.single 0 1
noncomputable abbrev e1 : Q := EuclideanSpace.single 1 1
lemma n0 : ‖e0‖ = 1 := by simp
lemma n1 : ‖e1‖ = 1 := by simp
lemma n01 : inner ℂ e0 e1 = (0 : ℂ) := by simp [EuclideanSpace.inner_single_left]

/-! V1 (T1,T2): a concrete nonlinear device meets every hypothesis, and the sup of its signal is ε. -/
theorem clip_signal_le {ε : ℝ} (h : 0 ≤ ε) (h1 : ε < 1) (π : Protocol Q) :
    π.signal (clipDevice ε e0 e1) ≤ ε := by
  obtain ⟨hI, hE, -⟩ := effect_constant_sharp (e₀ := e0) (e₁ := e1) n0 n1 n01 h h1
  have := (exact_boundary (clipDevice ε e0 e1) (C := 1) (fun ψ _ => by
    have := hI ψ; rw [abs_of_nonneg this.1]; exact this.2) (ε / 2)).2 hE π
  linarith

theorem clip_signal_sup {ε ε' : ℝ} (h' : 0 ≤ ε') (hlt : ε' < ε) (h1 : ε < 1) :
    ∃ π : Protocol Q, ε' < π.signal (clipDevice ε e0 e1) := by
  by_contra hc; push Not at hc
  obtain ⟨hI, -, hS⟩ := effect_constant_sharp (e₀ := e0) (e₁ := e1) n0 n1 n01 (h'.trans hlt.le) h1
  obtain ⟨F, a, b, hF⟩ := near_effect_of_weak_signal _ (fun ψ _ => hI ψ) h' hc
  obtain ⟨ψ, hψ, hb⟩ := hS F a b
  have := hb.trans (hF ψ hψ)
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
  nlinarith

/-- an actual protocol with a strictly positive signal exists -/
example : ∃ π : Protocol Q, (1 / 4 : ℝ) < π.signal (clipDevice (1 / 2) e0 e1) :=
  clip_signal_sup (by norm_num) (by norm_num) (by norm_num)

/-! V2 (T5): all hypotheses hold together for the toy model at the quantum value. -/
example : ∃ h : Bool × Bool → ℝ, Measurable h ∧ (∀ l, 0 ≤ h l ∧ h l ≤ 2) ∧
    ∫ l, h l ∂(toyMeasure (Real.sqrt 2 - 1)) = 1 ∧
    (∫ l, |h l - 1| ∂(toyMeasure (Real.sqrt 2 - 1))) / 2 = (Real.sqrt 2 - 1) / 8 ∧
    ∃ i, toy.signal (toyMeasure (Real.sqrt 2 - 1)) h i = 2 * ((Real.sqrt 2 - 1) / 8) := by
  have a : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have b : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨p, q, r⟩ := toy_model (w := Real.sqrt 2 - 1) (by linarith) (by linarith)
  exact quantum_nonequilibrium_signals toy _ q (by rw [r]; ring) (by linarith) le_rfl

/-! V3: `HVModel.signal` really is a shift of P(outcome = +1). -/
open Classical in
example {Λ : Type*} [MeasurableSpace Λ] (M : HVModel Λ) (a : Bool) (l : Λ) :
    M.flip (.inl a) l / 2 = (if M.A a false l = 1 then 1 else 0) - (if M.A a true l = 1 then 1 else 0) := by
  rcases M.A_val a false l with h | h <;> rcases M.A_val a true l with h' | h' <;>
    simp only [HVModel.flip, h, h'] <;> norm_num

/-! V4 (T6): both sides can be true (local model) and both can be false (toy). -/
def loc : HVModel Unit := ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ => measurable_const,
  fun _ _ => measurable_const, fun _ _ _ => Or.inl rfl, fun _ _ _ => Or.inl rfl⟩
example : ∀ i, ∀ᵐ l ∂(Measure.dirac ()), loc.flip i l = 0 := by
  intro i; refine Filter.Eventually.of_forall fun l => ?_
  rcases i with a | b <;> simp [HVModel.flip, loc]
example : ¬ ∀ i, ∀ᵐ l ∂(toyMeasure 1), toy.flip i l = 0 := by
  intro h
  have h2 := integral_congr_ae (h (.inr true))
  have h3 : ∫ l, |toy.flip (.inr true) l| ∂(toyMeasure 1) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [h (.inr true)] with l hl; simp [hl]
  rw [toy_integral (by norm_num) le_rfl] at h3
  simp [HVModel.flip, toy] at h3; norm_num at h3

/-- T6 (⇐) holds for every density, not only `h ≤ 2`, so the bound 2 hides nothing. -/
example {Λ : Type*} [MeasurableSpace Λ] (M : HVModel Λ) (μ : Measure Λ)
    (H : ∀ i, ∀ᵐ l ∂μ, M.flip i l = 0) (h : Λ → ℝ) (i) : M.signal μ h i = 0 := by
  unfold HVModel.signal
  rw [integral_eq_zero_of_ae, zero_div]
  filter_upwards [H i] with l hl; simp [hl]

/-- CAVEAT: T5/T6 see only densities w.r.t. μ.  `toy` with w = 0 is immune in the sense of T6, yet
the singular nonequilibrium ρ = δ_(true,true) signals with strength 1. -/
example : (∀ i, ∀ᵐ l ∂(toyMeasure 0), toy.flip i l = 0) ∧
    toy.signal (Measure.dirac (true, true)) (fun _ => 1) (.inr true) = 1 := by
  constructor
  · intro i
    simp only [toyMeasure, ae_add_measure_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp
    · simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; rcases i with a | b <;> simp [HVModel.flip, toy]
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq]; rcases i with a | b <;> simp [HVModel.flip, toy]
  · simp [HVModel.signal, HVModel.flip, toy]

/-! V5 (T3): a map that is not linear on vectors (constant φ) satisfies the theorem. -/
theorem const_never_signals (M : Q →L[ℂ] Q) (π : Protocol Q) :
    π.signal (fun ψ => born M ((fun _ : Q => e0) ψ)) = 0 := by
  have := Protocol.signal_affine (born M e0) 0 (fun _ => 0) π
  simpa using this
theorem const_not_linear : ¬ ∃ L : Q →ₗ[ℂ] Q, ∀ ψ : Q, ‖ψ‖ = 1 →
    ∃ c : ℂ, ‖c‖ = 1 ∧ (fun _ : Q => e0) ψ = c • L ψ := by
  rintro ⟨L, hL⟩
  have ne : e0 ≠ 0 := by rw [← norm_ne_zero_iff, n0]; norm_num
  obtain ⟨a, ha, h0⟩ := hL e0 n0
  obtain ⟨b, hb, h1⟩ := hL e1 n1
  have hv : a • e0 - b • e1 ≠ 0 := by
    intro h
    have := congrArg (fun v : Q => v 0) h
    simp at this
    rw [this] at ha; simp at ha
  obtain ⟨c, -, hc⟩ := hL _ (norm_normalized hv)
  simp only at h0 h1 hc
  apply ne
  rw [hc, normalized, map_smul, map_sub, map_smul, map_smul, ← h0, ← h1, sub_self, smul_zero, smul_zero]

/-! V6: degenerate spaces and δ < 0. -/
example : IsEmpty (Protocol (EuclideanSpace ℂ (Fin 0))) := ⟨fun π => by
  have h := π.norm_one
  have : π.Ψ = 0 := by
    induction π.Ψ with
    | zero => rfl
    | tmul h k => rw [Subsingleton.elim h 0, zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [this, norm_zero] at h; exact zero_ne_one h⟩
/-- for δ < 0 and H ≠ 0 both sides of T1 are false -/
example [CompleteSpace Q] (f : Q → ℝ) {δ : ℝ} (hδ : δ < 0) :
    ¬ ∃ E : Q →L[ℂ] Q, IsSelfAdjoint E ∧ ∀ ψ : Q, ‖ψ‖ = 1 → |f ψ - born E ψ| ≤ δ := by
  rintro ⟨E, -, h⟩; exact absurd ((abs_nonneg _).trans (h e0 n0)) (not_le.2 hδ)

/-! V7: states are unit VECTORS, not rays.  On H = ℂ (a single physical state) a phase-reading
`device` signals, i.e. `Protocol.signal` counts the unobservable phase of Bob's basis vectors. -/
noncomputable def phaseDev (ψ : ℂ) : ℝ := if 0 < ψ.re then 1 else 0
example : ∃ π : Protocol ℂ, π.signal phaseDev ≠ 0 := by
  by_contra hc; push Not at hc
  obtain ⟨F, -, -, h⟩ := (no_signalling_iff_born phaseDev (fun ψ _ => by
    unfold phaseDev; split_ifs <;> norm_num)).1 hc
  have a := h 1 (by simp)
  have b := h (-1) (by simp)
  have c := born_scale F (-1) (1 : ℂ)
  simp [phaseDev] at a b c
  norm_num at b
  linarith

/-- ... but the devices carrying T2 (sharpness) and T4 are phase invariant, hence physical. -/
example (ε : ℝ) (ψ : Q) (c : ℂ) (hc : ‖c‖ = 1) :
    clipDevice ε e0 e1 (c • ψ) = clipDevice ε e0 e1 ψ := by
  simp only [clipDevice, sz, inner_smul_right, norm_mul, hc, one_mul]
example {G : Type*} [Fintype G] [DecidableEq G] (S : HadamardPair G) (x : G × Bool) (ψ : Sys G)
    (c : ℂ) (hc : ‖c‖ = 1) : S.device x (c • ψ) = S.device x ψ := by
  have h : conj c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  simp only [HadamardPair.device, HadamardPair.g, PiLp.smul_apply, smul_eq_mul, norm_mul, hc,
    one_mul, map_mul]
  congr 3
  rw [mul_assoc, mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (conj (ψ none) * (((S.H k x.1 / Fintype.card G : ℝ) : ℂ) *
    (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ)))) * h

/-! V8 (T4): instantiation, and the HadamardPair structure is inhabited. -/
example : Nonempty (HadamardPair (Fin 3 → Fin 4)) := ⟨pair 3⟩
example := no_dimension_free_bound 1000
/-- the explicit constants quoted in RESULT.md: n = 4^r, signal ≤ 2/n, distance ≥ ln n/(16 n) -/
example (r : ℕ) : (∀ π : Protocol (Sys (Fin r → Fin 4)), π.tvSignal (pair r).device ≤ 2 / 4 ^ r) ∧
    ∀ L : (Fin r → Fin 4) × Bool → Sys (Fin r → Fin 4) →L[ℂ] Sys (Fin r → Fin 4),
      (∀ x, IsSelfAdjoint (L x)) → ∀ T < Real.log (4 ^ r) / (16 * 4 ^ r),
      ∃ ψ, ‖ψ‖ = 1 ∧ T < (∑ x, |(pair r).device x ψ - born (L x) ψ|) / 2 := by
  have hc : (Fintype.card (Fin r → Fin 4) : ℝ) = 4 ^ r := by simp
  refine ⟨fun π => ?_, fun L hL T hT => (pair r).device_far L hL (by rw [hc]; exact hT)⟩
  have := (pair r).device_signal_le π
  rwa [hc] at this

end Audit
#print axioms Audit.clip_signal_sup
#print axioms Audit.const_not_linear
