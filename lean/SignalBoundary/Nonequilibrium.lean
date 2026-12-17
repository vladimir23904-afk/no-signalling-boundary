import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

/-! # The exact boundary for quantum nonequilibrium (Valentini) -/

namespace SignalBoundary

open MeasureTheory

/-- A deterministic hidden-variable model of a two-setting, two-outcome Bell experiment.
`A a b l` (`B a b l`) is Alice's (Bob's) outcome when the settings are `a, b`.

*Measurement independence* is built in: the hidden variable `l`, its equilibrium measure `μ` and every
nonequilibrium density `h` used below do not depend on the settings `a, b`. -/
structure HVModel (Λ : Type*) [MeasurableSpace Λ] where
  A : Bool → Bool → Λ → ℝ
  B : Bool → Bool → Λ → ℝ
  A_meas : ∀ a b, Measurable (A a b)
  B_meas : ∀ a b, Measurable (B a b)
  A_val : ∀ a b l, A a b l = 1 ∨ A a b l = -1
  B_val : ∀ a b l, B a b l = 1 ∨ B a b l = -1

namespace HVModel

variable {Λ : Type*} [MeasurableSpace Λ] (M : HVModel Λ)

/-- The four flips: change of a local outcome when the *distant* setting is changed.
`inl a`: Alice's outcome at setting `a`; `inr b`: Bob's outcome at setting `b`. -/
def flip : Bool ⊕ Bool → Λ → ℝ
  | .inl a, l => M.A a false l - M.A a true l
  | .inr b, l => M.B false b l - M.B true b l

/-- Signal in the local probability of outcome `+1` for the hidden-variable density `h`. -/
noncomputable def signal (μ : Measure Λ) (h : Λ → ℝ) (i : Bool ⊕ Bool) : ℝ :=
  (∫ l, M.flip i l * h l ∂μ) / 2

/-- CHSH combination at a fixed hidden variable. -/
def chsh (l : Λ) : ℝ :=
  M.A false false l * M.B false false l + M.A false true l * M.B false true l
    + M.A true false l * M.B true false l - M.A true true l * M.B true true l

lemma flip_meas (i : Bool ⊕ Bool) : Measurable (M.flip i) := by
  rcases i with a | b
  · exact (M.A_meas a false).sub (M.A_meas a true)
  · exact (M.B_meas false b).sub (M.B_meas true b)

lemma flip_val (i : Bool ⊕ Bool) (l : Λ) : M.flip i l = 0 ∨ M.flip i l = 2 ∨ M.flip i l = -2 := by
  rcases i with a | b
  · rcases M.A_val a false l with h | h <;> rcases M.A_val a true l with h' | h' <;>
      simp only [flip, h, h'] <;> norm_num
  · rcases M.B_val false b l with h | h <;> rcases M.B_val true b l with h' | h' <;>
      simp only [flip, h, h'] <;> norm_num

lemma flip_abs_le (i : Bool ⊕ Bool) (l : Λ) : |M.flip i l| ≤ 2 := by
  rcases M.flip_val i l with h | h | h <;> rw [h] <;> norm_num

lemma flip_sq (i : Bool ⊕ Bool) (l : Λ) : M.flip i l * M.flip i l = 2 * |M.flip i l| := by
  rcases M.flip_val i l with h | h | h <;> rw [h] <;> norm_num

/-- Bell's inequality with the price of every flip. -/
lemma chsh_le (l : Λ) : M.chsh l ≤ 2 + (|M.flip (.inl false) l| + |M.flip (.inl true) l|
    + |M.flip (.inr false) l| + |M.flip (.inr true) l|) := by
  unfold chsh flip
  rcases M.A_val false false l with h1 | h1 <;> rcases M.A_val false true l with h2 | h2 <;>
  rcases M.A_val true false l with h3 | h3 <;> rcases M.A_val true true l with h4 | h4 <;>
  rcases M.B_val false false l with h5 | h5 <;> rcases M.B_val false true l with h6 | h6 <;>
  rcases M.B_val true false l with h7 | h7 <;> rcases M.B_val true true l with h8 | h8 <;>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num

variable (μ : Measure Λ) [IsProbabilityMeasure μ]

lemma flip_int (i : Bool ⊕ Bool) : Integrable (M.flip i) μ :=
  Integrable.of_bound (M.flip_meas i).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun l => by rw [Real.norm_eq_abs]; exact M.flip_abs_le i l)

lemma chsh_int : Integrable M.chsh μ := by
  have hm : Measurable M.chsh := by
    unfold chsh
    have := M.A_meas; have := M.B_meas
    fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun l => ?_)
  rw [Real.norm_eq_abs]
  unfold chsh
  rcases M.A_val false false l with h1 | h1 <;> rcases M.A_val false true l with h2 | h2 <;>
  rcases M.A_val true false l with h3 | h3 <;> rcases M.A_val true true l with h4 | h4 <;>
  rcases M.B_val false false l with h5 | h5 <;> rcases M.B_val false true l with h6 | h6 <;>
  rcases M.B_val true false l with h7 | h7 <;> rcases M.B_val true true l with h8 | h8 <;>
  simp only [h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num [abs_le]

/-- **Weight of the nonlocal dependence.**  `(∫ |flip i|) / 2` is the fraction of the ensemble whose outcome
changes with the distant setting.  The four fractions add up to at least `(S-2)/2`.  (The same number is
Pironio's lower bound, quant-ph/0304176, for the average communication.) -/
theorem sum_flip_ge : (∫ l, M.chsh l ∂μ - 2) / 2 ≤ ∑ i, (∫ l, |M.flip i l| ∂μ) / 2 := by
  have hi := fun i => (M.flip_int μ i).abs
  have i2 : Integrable (fun l => |M.flip (.inl false) l| + |M.flip (.inl true) l|) μ :=
    (hi _).add (hi _)
  have i3 : Integrable (fun l => |M.flip (.inl false) l| + |M.flip (.inl true) l|
      + |M.flip (.inr false) l|) μ := i2.add (hi _)
  have i4 : Integrable (fun l => |M.flip (.inl false) l| + |M.flip (.inl true) l|
      + |M.flip (.inr false) l| + |M.flip (.inr true) l|) μ := i3.add (hi _)
  have h1 := integral_mono (M.chsh_int μ) ((integrable_const (2 : ℝ)).add i4) M.chsh_le
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _) i4, integral_add i3 (hi _), integral_add i2 (hi _),
    integral_add (hi _) (hi _)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  simp only [Fintype.sum_sum_type, Fintype.sum_bool]
  linarith

/-- Some flip has `L¹` weight at least `(S-2)/4`. -/
lemma exists_flip : ∃ i, (∫ l, M.chsh l ∂μ - 2) / 4 ≤ ∫ l, |M.flip i l| ∂μ := by
  by_contra hc; push Not at hc
  have h := M.sum_flip_ge μ
  simp only [Fintype.sum_sum_type, Fintype.sum_bool] at h
  linarith [hc (.inl false), hc (.inl true), hc (.inr false), hc (.inr true)]

/-- **Nonequilibrium signals maximally.**  Let the equilibrium distribution `μ` be non-signalling
and violate the CHSH inequality, `S > 2`.  Then for every `0 ≤ τ ≤ (S-2)/16` there is a density
`h` at total-variation distance exactly `τ` from equilibrium, whose signal is exactly `2τ`. -/
theorem nonequilibrium_signals (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0)
    (hS : 2 < ∫ l, M.chsh l ∂μ) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ (∫ l, M.chsh l ∂μ - 2) / 16) :
    ∃ h : Λ → ℝ, Measurable h ∧ (∀ l, 0 ≤ h l ∧ h l ≤ 2) ∧ ∫ l, h l ∂μ = 1 ∧
      (∫ l, |h l - 1| ∂μ) / 2 = τ ∧ ∃ i, M.signal μ h i = 2 * τ := by
  obtain ⟨i, hi⟩ := M.exists_flip μ
  set m := ∫ l, |M.flip i l| ∂μ with hm
  have mpos : 0 < m := by linarith
  set c := 2 * τ / m with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 / 2 := by rw [hc, div_le_iff₀ mpos]; linarith
  have cm : c * m = 2 * τ := by rw [hc]; field_simp
  have fi := M.flip_int μ i
  refine ⟨fun l => 1 + c * M.flip i l, ?_, fun l => ?_, ?_, ?_, i, ?_⟩
  · exact measurable_const.add (measurable_const.mul (M.flip_meas i))
  · have := abs_le.1 (M.flip_abs_le i l)
    constructor <;> nlinarith [this.1, this.2]
  · rw [integral_add (integrable_const _) (fi.const_mul c), integral_const_mul, heq i]
    simp
  · have : ∀ l, |1 + c * M.flip i l - 1| = c * |M.flip i l| := fun l => by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg c0]
    simp only [this]
    rw [integral_const_mul, ← hm, cm]; ring
  · unfold signal
    have : ∀ l, M.flip i l * (1 + c * M.flip i l) = M.flip i l + (2 * c) * |M.flip i l| := by
      intro l; linear_combination c * M.flip_sq i l
    simp only [this]
    rw [integral_add fi (fi.abs.const_mul _), integral_const_mul, heq i, ← hm]
    linarith

/-- **Upper bound.**  No density at total-variation distance `τ` from a non-signalling equilibrium
signals by more than `2τ`; so `nonequilibrium_signals` is optimal. -/
theorem signal_le (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0) {h : Λ → ℝ} (hh : Integrable h μ)
    (i : Bool ⊕ Bool) : |M.signal μ h i| ≤ 2 * ((∫ l, |h l - 1| ∂μ) / 2) := by
  have fi := M.flip_int μ i
  have hd : Integrable (fun l => h l - 1) μ := hh.sub (integrable_const _)
  have hp : Integrable (fun l => M.flip i l * (h l - 1)) μ :=
    hd.bdd_mul (M.flip_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun l => by rw [Real.norm_eq_abs]; exact M.flip_abs_le i l)
  have e : ∫ l, M.flip i l * h l ∂μ = ∫ l, M.flip i l * (h l - 1) ∂μ := by
    have : ∀ l, M.flip i l * h l = M.flip i l * (h l - 1) + M.flip i l := fun l => by ring
    simp only [this]
    rw [integral_add hp fi, heq i, add_zero]
  unfold signal
  rw [e, abs_div, abs_two]
  have : |∫ l, M.flip i l * (h l - 1) ∂μ| ≤ ∫ l, 2 * |h l - 1| ∂μ := by
    refine (abs_integral_le_integral_abs).trans (integral_mono hp.abs (hd.abs.const_mul 2) ?_)
    intro l
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (M.flip_abs_le i l) (abs_nonneg _)
  rw [integral_const_mul] at this
  linarith

/-- **Exact boundary.**  A model is immune to signalling for *every* bounded density iff local
outcomes almost surely do not depend on the distant setting. -/
theorem immune_iff_local :
    (∀ h : Λ → ℝ, Measurable h → (∀ l, 0 ≤ h l ∧ h l ≤ 2) → ∫ l, h l ∂μ = 1 →
        ∀ i, M.signal μ h i = 0) ↔ ∀ i, ∀ᵐ l ∂μ, M.flip i l = 0 := by
  constructor
  · intro H i
    have fi := M.flip_int μ i
    have h1 := H (fun _ => 1) measurable_const (fun _ => by norm_num) (by simp) i
    have z : ∫ l, M.flip i l ∂μ = 0 := by
      unfold signal at h1; simp only [mul_one] at h1; linarith
    have h2 := H (fun l => 1 + 1 / 2 * M.flip i l)
      (measurable_const.add (measurable_const.mul (M.flip_meas i)))
      (fun l => by
        have := abs_le.1 (M.flip_abs_le i l)
        constructor <;> linarith [this.1, this.2])
      (by rw [integral_add (integrable_const _) (fi.const_mul _), integral_const_mul, z]; simp) i
    unfold signal at h2
    have e : ∀ l, M.flip i l * (1 + 1 / 2 * M.flip i l) = M.flip i l + |M.flip i l| := by
      intro l; linear_combination (1 / 2) * M.flip_sq i l
    simp only [e] at h2
    rw [integral_add fi fi.abs, z, zero_add] at h2
    have h3 : ∫ l, |M.flip i l| ∂μ = 0 := by linarith
    rw [integral_eq_zero_iff_of_nonneg (fun l => abs_nonneg _) fi.abs] at h3
    filter_upwards [h3] with l hl
    simpa using hl
  · intro H h _ _ _ i
    unfold signal
    rw [integral_eq_zero_of_ae, zero_div]
    filter_upwards [H i] with l hl
    simp [hl]

end HVModel

end SignalBoundary
