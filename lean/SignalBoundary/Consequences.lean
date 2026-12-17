import SignalBoundary.HidingLower
import SignalBoundary.Nonequilibrium

/-! # Consequences and the quantum input -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate TensorProduct MeasureTheory

section general

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Admissible error levels of linear approximations of the device `f`. -/
def linErrors [CompleteSpace H] (f : H → ℝ) : Set ℝ :=
  {δ | ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ ψ : H, ‖ψ‖ = 1 → |f ψ - born E ψ| ≤ δ}

/-- **Maximal signal = 2 × distance to the nearest linear device**, and the nearest one exists. -/
theorem max_signal_eq [CompleteSpace H] [Nontrivial H] (f : H → ℝ) {C : ℝ}
    (hf : ∀ ψ : H, ‖ψ‖ = 1 → |f ψ| ≤ C) :
    (⨆ π : Protocol H, π.signal f) = 2 * sInf (linErrors f) ∧
      sInf (linErrors f) ∈ linErrors f := by
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ : H, ‖ψ‖ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H); exact ⟨_, norm_normalized hv⟩
  have hne : Nonempty (Protocol H) := by
    let P : Ensemble (PureState H) := ⟨Finsupp.single ⟨ψ₀, hψ₀⟩ 1, fun x => by
      classical rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩
    obtain ⟨π, -⟩ := exists_protocol P P rfl; exact ⟨π⟩
  have h0 : (C : ℝ) ∈ linErrors f :=
    ⟨0, IsSelfAdjoint.zero _, fun ψ hψ => by simpa [born] using hf ψ hψ⟩
  have hbd : BddAbove (Set.range fun π : Protocol H => π.signal f) :=
    ⟨2 * C, by rintro _ ⟨π, rfl⟩; exact (exact_boundary f hf C).2 h0 π⟩
  have hlow : BddBelow (linErrors f) :=
    ⟨0, fun δ ⟨E, _, hE⟩ => (abs_nonneg _).trans (hE ψ₀ hψ₀)⟩
  set s := ⨆ π : Protocol H, π.signal f with hs
  have hmem : s / 2 ∈ linErrors f :=
    (exact_boundary f hf (s / 2)).1 fun π => by
      have := le_ciSup hbd π
      linarith
  have hmin : ∀ δ ∈ linErrors f, s / 2 ≤ δ := fun δ hδ => by
    have : s ≤ 2 * δ := ciSup_le fun π => (exact_boundary f hf δ).2 hδ π
    linarith
  have : sInf (linErrors f) = s / 2 :=
    le_antisymm (csInf_le hlow hmem) (le_csInf ⟨_, hmem⟩ hmin)
  rw [this]; exact ⟨by ring, hmem⟩

/-- For a *fixed* number of outcomes the estimate survives, with a constant proportional to the
number of outcomes and independent of the dimension.  The `L x` are self-adjoint, but the theorem does
not claim that they are positive or sum to `1`, i.e. that they form a POVM. -/
theorem multi_outcome_upper [CompleteSpace H] {X : Type*} [Fintype X] (p : X → H → ℝ) {C : ℝ}
    (hp : ∀ x, ∀ ψ : H, ‖ψ‖ = 1 → |p x ψ| ≤ C) {ε : ℝ}
    (h : ∀ π : Protocol H, π.tvSignal p ≤ ε) :
    ∃ L : X → H →L[ℂ] H, (∀ x, IsSelfAdjoint (L x)) ∧
      ∀ ψ : H, ‖ψ‖ = 1 → (∑ x, |p x ψ - born (L x) ψ|) / 2 ≤ Fintype.card X / 2 * ε := by
  have hx : ∀ x, ∃ E : H →L[ℂ] H, IsSelfAdjoint E ∧ ∀ ψ : H, ‖ψ‖ = 1 → |p x ψ - born E ψ| ≤ ε := by
    intro x
    refine (exact_boundary (p x) (hp x) ε).1 fun π => ?_
    have h1 := h π
    have h2 := Finset.single_le_sum (f := fun x => |π.signal (p x)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    unfold Protocol.tvSignal at h1
    linarith [le_abs_self (π.signal (p x))]
  choose L hL hL' using hx
  refine ⟨L, hL, fun ψ hψ => ?_⟩
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hL' x ψ hψ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

/-- The converse for any number of outcomes and any dimension: a device within total-variation distance
`δ` of some family of observables signals by at most `2δ`.  So distance / signal `≥ 1/2` always;
`no_dimension_free_bound` is about how much larger the ratio can get. -/
theorem multi_outcome_lower [CompleteSpace H] {X : Type*} [Fintype X] (p : X → H → ℝ) {C : ℝ}
    (hp : ∀ x, ∀ ψ : H, ‖ψ‖ = 1 → |p x ψ| ≤ C) {δ : ℝ} (L : X → H →L[ℂ] H)
    (hL : ∀ x, IsSelfAdjoint (L x))
    (h : ∀ ψ : H, ‖ψ‖ = 1 → (∑ x, |p x ψ - born (L x) ψ|) / 2 ≤ δ) (π : Protocol H) :
    π.tvSignal p ≤ 2 * δ := by
  classical
  let s : X → ℝ := fun x => if 0 ≤ π.signal (p x) then 1 else -1
  have hs : ∀ x, |s x| = 1 := fun x => by simp only [s]; split_ifs <;> simp
  have hsum : ∀ ψ : H, born (∑ x, s x • L x) ψ = ∑ x, s x * born (L x) ψ := fun ψ => by
    simp only [born, sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => born_smul (s x) (L x) ψ
  have bd : ∀ ψ : H, ‖ψ‖ = 1 → |∑ x, s x * p x ψ| ≤ Fintype.card X * C := fun ψ hψ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [abs_mul, hs, one_mul]; exact hp x ψ hψ
  have key := (exact_boundary (fun ψ => ∑ x, s x * p x ψ) bd (2 * δ)).2
    ⟨∑ x, s x • L x, by
      refine isSelfAdjoint_sum _ fun x _ => (IsSelfAdjoint.all _).smul (hL x), fun ψ hψ => by
      rw [hsum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have e : ∀ x, |s x * p x ψ - s x * born (L x) ψ| = |p x ψ - born (L x) ψ| := fun x => by
        rw [← mul_sub, abs_mul, hs, one_mul]
      simp only [e]
      linarith [h ψ hψ]⟩ π
  rw [Protocol.signal_sum] at key
  have e : ∀ x, s x * π.signal (p x) = |π.signal (p x)| := fun x => by
    simp only [s]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.1 h0)]; ring
  simp only [e] at key
  unfold Protocol.tvSignal
  linarith

/-- Two unit vectors with the same projector differ by a phase. -/
lemma exists_phase {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {e e' : K}
    (h : ‖e‖ = 1) (h' : ‖e'‖ = 1) (hp : proj e' = proj e) : ∃ c : ℂ, ‖c‖ = 1 ∧ e' = c • e := by
  have k : e' = (inner ℂ e e' : ℂ) • e := by
    have := congrArg (fun T : K →L[ℂ] K => T e') hp
    simpa [proj, rankOne_apply, inner_self_eq_norm_sq_to_K, h'] using this
  refine ⟨inner ℂ e e', ?_, k⟩
  have := congrArg norm k
  rwa [norm_smul, h, h', mul_one, eq_comm] at this

/-- **Vectors versus physical states.**  If the device does not see the phase of the state vector, then
Alice's statistics depend on Bob's *measurement* only, i.e. on the projectors `|b k⟩⟨b k|` and not on the
phases of the basis vectors.  Devices and protocols are written with unit vectors in this project;
for such devices every theorem is therefore a statement about physical states. -/
theorem aliceProb_physical {f : H → ℝ}
    (hf : ∀ (c : ℂ) (ψ : H), ‖c‖ = 1 → ‖ψ‖ = 1 → f (c • ψ) = f ψ) {n : ℕ}
    (Ψ : H ⊗[ℂ] EuclideanSpace ℂ (Fin n))
    {b b' : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))}
    (h : ∀ k, proj (b' k) = proj (b k)) : aliceProb f Ψ b' = aliceProb f Ψ b := by
  unfold aliceProb
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c, hc, e⟩ := exists_phase (b.norm_eq_one k) (b'.norm_eq_one k) (h k)
  have e1 : collapse (b' k) Ψ = conj c • collapse (b k) Ψ := by
    refine ext_inner_left ℂ fun x => ?_
    rw [inner_smul_right, inner_collapse, inner_collapse, e, inner_smul_left]
  have hc' : ‖conj c‖ = 1 := by rw [RCLike.norm_conj, hc]
  by_cases h0 : collapse (b k) Ψ = 0
  · rw [e1, h0, smul_zero]
  · have e2 : normalized (conj c • collapse (b k) Ψ) = conj c • normalized (collapse (b k) Ψ) := by
      rw [normalized, normalized, norm_smul, hc', one_mul, smul_comm]
    rw [e1, e2, hf _ _ hc' (norm_normalized h0), norm_smul, hc', one_mul]

/-- The extremal device of `effect_constant_sharp` does not see the phase either. -/
lemma clipDevice_phase (ε : ℝ) (e₀ e₁ ψ : H) {c : ℂ} (hc : ‖c‖ = 1) :
    clipDevice ε e₀ e₁ (c • ψ) = clipDevice ε e₀ e₁ ψ := by
  simp only [clipDevice, sz, inner_smul_right, norm_mul, hc, one_mul]

/-- **Nonlinear evolution.**  Let `φ` be any norm-preserving (possibly nonlinear) evolution of pure
states.  It never produces a signal, whatever effect `M` Alice measures afterwards, iff for each
effect `M` the evolved statistics are given by one effect `F`.  What is linear here is the statistics
as a function of the density matrix, not `φ` itself: a constant `φ` qualifies.  The complete list of
such `φ` is given by `silent_structure`. -/
theorem evolution_silent_iff_born [CompleteSpace H] (φ : H → H)
    (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1) :
    (∀ M : H →L[ℂ] H, 0 ≤ M → M ≤ 1 → ∀ π : Protocol H, π.signal (fun ψ => born M (φ ψ)) = 0) ↔
      ∀ M : H →L[ℂ] H, 0 ≤ M → M ≤ 1 →
        ∃ F : H →L[ℂ] H, 0 ≤ F ∧ F ≤ 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → born M (φ ψ) = born F ψ := by
  refine forall_congr' fun M => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  refine no_signalling_iff_born _ fun ψ hψ => ⟨born_nonneg h0 _, ?_⟩
  have := born_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).2
    ((ContinuousLinearMap.le_def _ _).1 h1)) (φ ψ)
  rw [born_sub, born_one, hφ ψ hψ] at this
  linarith

end general

/-! ### The quantum input: CHSH value `2√2` -/

open Matrix in
/-- Two-qubit maximally entangled state with the standard settings: the expectation of the CHSH
operator is `2√2 > 2`. -/
theorem quantum_chsh :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let c : ℝ := 1 / Real.sqrt 2
    let B₀ := c • (Z + X)
    let B₁ := c • (Z - X)
    let Φ : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then c else 0
    Φ ⬝ᵥ Φ = 1 ∧ Z * Z = 1 ∧ X * X = 1 ∧ B₀ * B₀ = 1 ∧ B₁ * B₁ = 1 ∧
    Φ ⬝ᵥ ((kroneckerMap (· * ·) Z B₀ + kroneckerMap (· * ·) Z B₁ + kroneckerMap (· * ·) X B₀
      - kroneckerMap (· * ·) X B₁) *ᵥ Φ) = 2 * Real.sqrt 2 := by
  intro Z X c B₀ B₁ Φ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hc : c * c = 1 / 2 := by simp only [c]; field_simp; rw [sq, h2]
  have hc3 : c = Real.sqrt 2 / 2 := by simp only [c]; field_simp; rw [sq, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Φ, dotProduct, Fintype.sum_prod_type]; linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₀, Z, X, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₁, Z, X, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · simp [Φ, B₀, B₁, Z, X, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      kroneckerMap_apply]
    have : c * (c * c) = c / 2 := by rw [hc]; ring
    nlinarith [hc3, this]

/-- **Valentini's claim, quantified for quantum statistics.**  Every deterministic hidden-variable
model which in equilibrium is non-signalling and reproduces the quantum value `2√2` signals with
the maximal possible strength `2τ` at some nonequilibrium density of total-variation distance `τ`,
for every `0 ≤ τ ≤ (√2 - 1)/8`. -/
theorem quantum_nonequilibrium_signals {Λ : Type*} [MeasurableSpace Λ] (M : HVModel Λ)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0)
    (hS : ∫ l, M.chsh l ∂μ = 2 * Real.sqrt 2) {τ : ℝ} (h0 : 0 ≤ τ)
    (hτ : τ ≤ (Real.sqrt 2 - 1) / 8) :
    ∃ h : Λ → ℝ, Measurable h ∧ (∀ l, 0 ≤ h l ∧ h l ≤ 2) ∧ ∫ l, h l ∂μ = 1 ∧
      (∫ l, |h l - 1| ∂μ) / 2 = τ ∧ ∃ i, M.signal μ h i = 2 * τ := by
  have h1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt] <;> norm_num
  exact M.nonequilibrium_signals μ heq (by rw [hS]; linarith) h0 (by rw [hS]; linarith)

/-! ### The hypotheses are satisfiable -/

/-- A toy model: with the flag `l.2 = true` a Popescu–Rohrlich-type box (Bob's outcome flips with
Alice's setting), with `l.2 = false` a local model; `l.1` is a shared fair coin. -/
def toy : HVModel (Bool × Bool) where
  A _ _ l := if l.1 then 1 else -1
  B a b l := (if l.1 then 1 else -1) * (if l.2 && a && b then -1 else 1)
  A_meas _ _ := measurable_of_finite _
  B_meas _ _ := measurable_of_finite _
  A_val _ _ l := by rcases l with ⟨_ | _, _ | _⟩ <;> simp
  B_val a b l := by rcases l with ⟨_ | _, _ | _⟩ <;> cases a <;> cases b <;> simp

/-- Equilibrium weights: fair coin `l.1`, flag `l.2` with probability `w`. -/
noncomputable def toyMeasure (w : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (w / 2) • Measure.dirac (true, true)
    + ENNReal.ofReal (w / 2) • Measure.dirac (false, true)
    + ENNReal.ofReal ((1 - w) / 2) • Measure.dirac (true, false)
    + ENNReal.ofReal ((1 - w) / 2) • Measure.dirac (false, false)

lemma toy_integral {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (f : Bool × Bool → ℝ) :
    ∫ l, f l ∂(toyMeasure w) = w / 2 * f (true, true) + w / 2 * f (false, true)
      + (1 - w) / 2 * f (true, false) + (1 - w) / 2 * f (false, false) := by
  have hi : ∀ (c : ℝ) (x : Bool × Bool),
      Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x =>
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  unfold toyMeasure
  rw [integral_add_measure (((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)) (hi _ _),
    integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- For each `0 ≤ w ≤ 1` there is a non-signalling equilibrium with CHSH value `2 + 2w`; the
quantum value `2√2` is `w = √2 - 1`.  So the theorems above are not vacuous. -/
theorem toy_model {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    IsProbabilityMeasure (toyMeasure w) ∧ (∀ i, ∫ l, toy.flip i l ∂(toyMeasure w) = 0) ∧
      ∫ l, toy.chsh l ∂(toyMeasure w) = 2 + 2 * w := by
  refine ⟨⟨?_⟩, fun i => ?_, ?_⟩
  · simp only [toyMeasure, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    rw [show w / 2 + w / 2 + (1 - w) / 2 + (1 - w) / 2 = 1 by ring, ENNReal.ofReal_one]
  · rw [toy_integral h0 h1]
    rcases i with a | b
    · simp [HVModel.flip, toy]
    · cases b
      · simp [HVModel.flip, toy]
      · simp [HVModel.flip, toy]; ring
  · rw [toy_integral h0 h1]
    simp [HVModel.chsh, toy]; ring

end SignalBoundary
