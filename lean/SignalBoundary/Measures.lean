import SignalBoundary.Nonequilibrium
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac

/-! # The complete boundary for quantum nonequilibrium

`Nonequilibrium.lean` treats densities and small distances.  Here: arbitrary probability measures,
the exact maximal signal at *every* distance, and optimality of the threshold `(S-2)/16`. -/

namespace SignalBoundary

open MeasureTheory

namespace HVModel

variable {Λ : Type*} [MeasurableSpace Λ] (M : HVModel Λ)

/-- Hidden states whose local outcome goes from `-1` to `+1` / from `+1` to `-1`. -/
def up (i : Bool ⊕ Bool) : Set Λ := {l | M.flip i l = 2}
/-- see `up` -/
def dn (i : Bool ⊕ Bool) : Set Λ := {l | M.flip i l = -2}

lemma up_meas (i : Bool ⊕ Bool) : MeasurableSet (M.up i) :=
  M.flip_meas i (measurableSet_singleton 2)
lemma dn_meas (i : Bool ⊕ Bool) : MeasurableSet (M.dn i) :=
  M.flip_meas i (measurableSet_singleton (-2))

/-- Any function of the flip is a combination of two indicators. -/
lemma comp_flip (φ : ℝ → ℝ) (i : Bool ⊕ Bool) (l : Λ) : φ (M.flip i l) =
    (φ 2 - φ 0) * (M.up i).indicator (fun _ => 1) l
      + (φ (-2) - φ 0) * (M.dn i).indicator (fun _ => 1) l + φ 0 := by
  classical
  simp only [Set.indicator_apply, up, dn, Set.mem_ofPred_eq]
  rcases M.flip_val i l with h | h | h <;> simp only [h] <;> norm_num

lemma integral_comp_flip (ρ : Measure Λ) [IsProbabilityMeasure ρ] (φ : ℝ → ℝ) (i : Bool ⊕ Bool) :
    ∫ l, φ (M.flip i l) ∂ρ = (φ 2 - φ 0) * ρ.real (M.up i) + (φ (-2) - φ 0) * ρ.real (M.dn i)
      + φ 0 := by
  have hu : Integrable ((M.up i).indicator (fun _ => (1 : ℝ))) ρ :=
    (integrable_const 1).indicator (M.up_meas i)
  have hd : Integrable ((M.dn i).indicator (fun _ => (1 : ℝ))) ρ :=
    (integrable_const 1).indicator (M.dn_meas i)
  have hs : Integrable (fun l => (φ 2 - φ 0) * (M.up i).indicator (fun _ => (1 : ℝ)) l
      + (φ (-2) - φ 0) * (M.dn i).indicator (fun _ => (1 : ℝ)) l) ρ :=
    (hu.const_mul _).add (hd.const_mul _)
  simp only [M.comp_flip φ i]
  rw [integral_add hs (integrable_const _),
    integral_add (hu.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_const _ (M.up_meas i), integral_indicator_const _ (M.dn_meas i)]
  simp

lemma integral_flip (ρ : Measure Λ) [IsProbabilityMeasure ρ] (i : Bool ⊕ Bool) :
    ∫ l, M.flip i l ∂ρ = 2 * ρ.real (M.up i) - 2 * ρ.real (M.dn i) := by
  have := M.integral_comp_flip ρ (fun x => x) i
  simp only [sub_zero, add_zero] at this
  rw [this]; ring

/-- **Upper bound for every nonequilibrium distribution**, singular ones included: a probability
measure `ρ` at total-variation distance at most `τ` from a non-signalling equilibrium shifts no
local probability by more than `2τ`. -/
theorem signal_le_measure (μ : Measure Λ) [IsProbabilityMeasure μ]
    (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0) (ρ : Measure Λ) [IsProbabilityMeasure ρ]
    {τ : ℝ} (hτ : ∀ s, MeasurableSet s → |ρ.real s - μ.real s| ≤ τ) (i : Bool ⊕ Bool) :
    |(∫ l, M.flip i l ∂ρ) / 2| ≤ 2 * τ := by
  have h := heq i
  rw [integral_flip] at h ⊢
  have a := abs_le.1 (hτ _ (M.up_meas i))
  have b := abs_le.1 (hτ _ (M.dn_meas i))
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **Immunity to every distribution.**  No probability measure at all signals iff local outcomes
do not depend on the distant setting at any hidden state. -/
theorem immune_all_iff :
    (∀ ρ : Measure Λ, IsProbabilityMeasure ρ → ∀ i, ∫ l, M.flip i l ∂ρ = 0) ↔
      ∀ i l, M.flip i l = 0 := by
  constructor
  · intro h i l
    have := h (Measure.dirac l) inferInstance i
    rwa [integral_dirac' _ _ (M.flip_meas i).stronglyMeasurable] at this
  · intro h ρ _ i; simp [h]

section curve
variable (μ : Measure Λ) [IsProbabilityMeasure μ]

/-- A neutral density change moves at most the total-variation distance into any set. -/
lemma setIntegral_le_tv {h : Λ → ℝ} (hi : Integrable h μ) (h1 : ∫ l, h l ∂μ = 1) {s : Set Λ}
    (hs : MeasurableSet s) : |∫ l in s, h l ∂μ - μ.real s| ≤ (∫ l, |h l - 1| ∂μ) / 2 := by
  have hk : Integrable (fun l => h l - 1) μ := hi.sub (integrable_const 1)
  have z : ∫ l, (h l - 1) ∂μ = 0 := by
    rw [integral_sub hi (integrable_const 1), h1]; simp
  have e : ∫ l in s, (h l - 1) ∂μ = ∫ l in s, h l ∂μ - μ.real s := by
    rw [integral_sub hi.integrableOn (integrable_const 1)]; simp
  have a := integral_add_compl hs hk
  have b := integral_add_compl hs hk.abs
  have c : |∫ l in s, (h l - 1) ∂μ| ≤ ∫ l in s, |h l - 1| ∂μ := abs_integral_le_integral_abs
  have d : |∫ l in sᶜ, (h l - 1) ∂μ| ≤ ∫ l in sᶜ, |h l - 1| ∂μ := abs_integral_le_integral_abs
  rw [z] at a
  have a' : ∫ l in sᶜ, (h l - 1) ∂μ = -∫ l in s, (h l - 1) ∂μ := by linarith
  rw [a', abs_neg] at d
  rw [← e]; linarith

omit [IsProbabilityMeasure μ] in
lemma signal_eq {h : Λ → ℝ} (hi : Integrable h μ) (i : Bool ⊕ Bool) :
    M.signal μ h i = ∫ l in M.up i, h l ∂μ - ∫ l in M.dn i, h l ∂μ := by
  have e : ∀ l, M.flip i l * h l
      = 2 * (M.up i).indicator h l - 2 * (M.dn i).indicator h l := by
    classical
    intro l
    simp only [Set.indicator_apply, up, dn, Set.mem_ofPred_eq]
    rcases M.flip_val i l with h | h | h <;> simp only [h] <;> norm_num
  unfold signal
  simp only [e]
  rw [integral_sub ((hi.indicator (M.up_meas i)).const_mul 2)
      ((hi.indicator (M.dn_meas i)).const_mul 2), integral_const_mul, integral_const_mul,
    integral_indicator (M.up_meas i), integral_indicator (M.dn_meas i)]
  ring

/-- Upper half of the exact curve. -/
lemma signal_le_curve (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0) {h : Λ → ℝ} (hi : Integrable h μ)
    (hn : ∀ l, 0 ≤ h l) (h1 : ∫ l, h l ∂μ = 1) (i : Bool ⊕ Bool) :
    |M.signal μ h i| ≤ min (2 * ((∫ l, |h l - 1| ∂μ) / 2))
      (min (μ.real (M.up i) + (∫ l, |h l - 1| ∂μ) / 2) 1) := by
  have q := heq i
  rw [integral_flip] at q
  have a := abs_le.1 (setIntegral_le_tv μ hi h1 (M.up_meas i))
  have b := abs_le.1 (setIntegral_le_tv μ hi h1 (M.dn_meas i))
  have nn : ∀ s : Set Λ, 0 ≤ ∫ l in s, h l ∂μ := fun s => integral_nonneg hn
  have le1 : ∀ s : Set Λ, ∫ l in s, h l ∂μ ≤ 1 := fun s => by
    rw [← h1]; exact setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
  rw [signal_eq M μ hi]
  refine le_min ?_ (le_min ?_ ?_) <;> rw [abs_le] <;> constructor <;>
    linarith [a.1, a.2, b.1, b.2, nn (M.up i), nn (M.dn i), le1 (M.up i), le1 (M.dn i)]

/-- **The exact curve.**  Let `p > 0` be the equilibrium weight of the hidden states whose local
outcome flips upwards.  The largest signal of a density within total-variation distance `τ` of
equilibrium is exactly `min (2τ) (p + τ) 1`, and it is attained. -/
theorem max_signal_curve (heq : ∀ i, ∫ l, M.flip i l ∂μ = 0) (i : Bool ⊕ Bool) {p τ : ℝ}
    (hp : μ.real {l | M.flip i l = 2} = p) (p0 : 0 < p) (h0 : 0 ≤ τ) :
    IsGreatest {s | ∃ h : Λ → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ l, 0 ≤ h l) ∧ ∫ l, h l ∂μ = 1 ∧
      (∫ l, |h l - 1| ∂μ) / 2 ≤ τ ∧ s = M.signal μ h i} (min (2 * τ) (min (p + τ) 1)) := by
  classical
  have hp' : μ.real (M.up i) = p := hp
  have q := heq i
  rw [integral_flip, hp'] at q
  have hd : μ.real (M.dn i) = p := by linarith
  have hp2 : p ≤ 1 / 2 := by
    have dis : Disjoint (M.up i) (M.dn i) := by
      rw [Set.disjoint_left]; intro l hl hl'
      simp only [up, dn, Set.mem_ofPred_eq] at hl hl'; rw [hl] at hl'; norm_num at hl'
    have := measureReal_union (μ := μ) dis (M.dn_meas i)
    have le : μ.real (M.up i ∪ M.dn i) ≤ 1 := measureReal_le_one
    rw [this, hp', hd] at le; linarith
  constructor
  · -- three-valued densities
    have build : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a * p + b * p + c * (1 - 2 * p) = 1 →
        (|a - 1| * p + |b - 1| * p + |c - 1| * (1 - 2 * p)) / 2 ≤ τ →
        ∃ h : Λ → ℝ, Measurable h ∧ Integrable h μ ∧ (∀ l, 0 ≤ h l) ∧ ∫ l, h l ∂μ = 1 ∧
          (∫ l, |h l - 1| ∂μ) / 2 ≤ τ ∧ a * p - b * p = M.signal μ h i := by
      intro a b c ha hb hc e1 e2
      let φ : ℝ → ℝ := fun x => if x = 2 then a else if x = -2 then b else c
      have φ2 : φ 2 = a := by simp [φ]
      have φm : φ (-2) = b := by simp only [φ]; norm_num
      have φ0 : φ 0 = c := by simp only [φ]; norm_num
      have φn : ∀ x, 0 ≤ φ x := fun x => by simp only [φ]; split_ifs <;> assumption
      have φmeas : Measurable φ :=
        Measurable.ite (measurableSet_singleton 2) measurable_const
          (Measurable.ite (measurableSet_singleton (-2)) measurable_const measurable_const)
      have hm : Measurable fun l => φ (M.flip i l) := φmeas.comp (M.flip_meas i)
      have hint : Integrable (fun l => φ (M.flip i l)) μ := by
        refine Integrable.of_bound hm.aestronglyMeasurable (a + b + c)
          (Filter.Eventually.of_forall fun l => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (φn _)]
        simp only [φ]; split_ifs <;> linarith
      refine ⟨fun l => φ (M.flip i l), hm, hint, fun l => φn _, ?_, ?_, ?_⟩
      · rw [M.integral_comp_flip μ φ i, hp', hd, φ2, φm, φ0]; linarith
      · rw [M.integral_comp_flip μ (fun x => |φ x - 1|) i, hp', hd]
        simp only [φ2, φm, φ0]; linarith
      · unfold signal
        rw [M.integral_comp_flip μ (fun x => x * φ x) i, hp', hd]
        simp only [φ2, φm, φ0]; ring
    rcases le_total τ p with c1 | c1
    · have r : τ / p * p = τ := by field_simp
      have r0 : 0 ≤ τ / p := by positivity
      have r1 : τ / p ≤ 1 := (div_le_one p0).2 c1
      obtain ⟨h, a1, a2, a3, a4, a5, a6⟩ := build (1 + τ / p) (1 - τ / p) 1 (by linarith)
        (by linarith) zero_le_one (by ring) (by
          rw [add_sub_cancel_left, abs_of_nonneg r0, show 1 - τ / p - 1 = -(τ / p) by ring, abs_neg,
            abs_of_nonneg r0, sub_self, abs_zero]; linarith)
      refine ⟨h, a1, a2, a3, a4, a5, ?_⟩
      rw [← a6, min_eq_left (le_min (by linarith) (by linarith))]; linarith
    · rcases le_total τ (1 - p) with c2 | c2
      · rcases eq_or_lt_of_le hp2 with c3 | c3
        · -- `p = 1/2 = τ`
          have ht : τ = 1 / 2 := by linarith
          obtain ⟨h, a1, a2, a3, a4, a5, a6⟩ := build 2 0 0 (by norm_num) le_rfl le_rfl
            (by rw [c3]; norm_num) (by rw [c3, ht]; norm_num)
          refine ⟨h, a1, a2, a3, a4, a5, ?_⟩
          rw [← a6, ht, c3]; norm_num
        · have k0 : 0 < 1 - 2 * p := by linarith
          have r : τ / p * p = τ := by field_simp
          have r0 : 0 ≤ τ / p := by positivity
          have s : (τ - p) / (1 - 2 * p) * (1 - 2 * p) = τ - p :=
            div_mul_cancel₀ _ k0.ne'
          have s0 : 0 ≤ (τ - p) / (1 - 2 * p) := div_nonneg (by linarith) k0.le
          have s1 : (τ - p) / (1 - 2 * p) ≤ 1 := (div_le_one k0).2 (by linarith)
          obtain ⟨h, a1, a2, a3, a4, a5, a6⟩ := build (1 + τ / p) 0 (1 - (τ - p) / (1 - 2 * p))
            (by linarith) le_rfl (by linarith) (by linarith) (by
              rw [add_sub_cancel_left, abs_of_nonneg r0,
                show 1 - (τ - p) / (1 - 2 * p) - 1 = -((τ - p) / (1 - 2 * p)) by ring, abs_neg,
                abs_of_nonneg s0]
              norm_num; linarith)
          refine ⟨h, a1, a2, a3, a4, a5, ?_⟩
          rw [← a6, min_eq_left (by linarith : p + τ ≤ 1), min_eq_right (by linarith)]; linarith
      · have r : 1 / p * p = 1 := by field_simp
        have r1 : 1 ≤ 1 / p := by rw [le_div_iff₀ p0]; linarith
        obtain ⟨h, a1, a2, a3, a4, a5, a6⟩ := build (1 / p) 0 0 (by positivity) le_rfl le_rfl
          (by linarith) (by
            rw [abs_of_nonneg (by linarith)]; simp only [zero_sub, abs_neg, abs_one]; linarith)
        refine ⟨h, a1, a2, a3, a4, a5, ?_⟩
        rw [← a6, min_eq_right (by linarith : 1 ≤ p + τ), min_eq_right (by linarith)]; linarith
  · rintro s ⟨h, -, hi, hn, h1, ht, rfl⟩
    have := (le_abs_self _).trans (M.signal_le_curve μ heq hi hn h1 i)
    rw [hp'] at this
    refine this.trans (min_le_min (by linarith) (min_le_min (by linarith) le_rfl))

end curve

end HVModel

/-! ### The threshold `(S-2)/16` is optimal -/

/-- Sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- Hidden state `(c, d, s, f)`.  If the flag `f` is up, a Popescu–Rohrlich box in which exactly one
outcome flips: Bob's (`c = true`) or Alice's (`c = false`) at the local setting `d`; `s` is a fair
coin.  If `f` is down, a local model. -/
def spread : HVModel (Bool × Bool × Bool × Bool) where
  A a b l := sg l.2.2.1 * (if l.2.2.2 then
    (if l.1 then sg (a && !l.2.1) else sg (b && !l.2.1) * sg (a && b)) else 1)
  B a b l := sg l.2.2.1 * (if l.2.2.2 then
    (if l.1 then sg (a && !l.2.1) * sg (a && b) else sg (b && !l.2.1)) else 1)
  A_meas _ _ := measurable_of_finite _
  B_meas _ _ := measurable_of_finite _
  A_val a b l := by
    rcases l with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> cases a <;> cases b <;> simp [sg]
  B_val a b l := by
    rcases l with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> cases a <;> cases b <;> simp [sg]

/-- Weights: flag up with probability `w`, everything else uniform. -/
noncomputable def spreadWeight (w : ℝ) (l : Bool × Bool × Bool × Bool) : ℝ :=
  (if l.2.2.2 then w else 1 - w) / 8

/-- The corresponding equilibrium distribution. -/
noncomputable def spreadMeasure (w : ℝ) : Measure (Bool × Bool × Bool × Bool) :=
  ∑ l, ENNReal.ofReal (spreadWeight w l) • Measure.dirac l

lemma spreadWeight_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (l) : 0 ≤ spreadWeight w l := by
  unfold spreadWeight; split_ifs <;> linarith

lemma spread_integral {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (f : Bool × Bool × Bool × Bool → ℝ) :
    ∫ l, f l ∂(spreadMeasure w) = ∑ l, spreadWeight w l * f l := by
  unfold spreadMeasure
  rw [integral_finsetSum_measure fun l _ =>
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (spreadWeight_nonneg h0 h1 l),
    smul_eq_mul]

lemma spread_prob {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : IsProbabilityMeasure (spreadMeasure w) := by
  constructor
  simp only [spreadMeasure, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => spreadWeight_nonneg h0 h1 l, ← ENNReal.ofReal_one]
  congr 1
  simp [Fintype.sum_prod_type, spreadWeight]; ring

/-- **The threshold is optimal.**  For every `2 < S ≤ 4` there is a non-signalling equilibrium with
CHSH value `S` in which beyond total-variation distance `(S-2)/16` every density signals by strictly
less than `2τ`.  So the range in `HVModel.nonequilibrium_signals` cannot be enlarged. -/
theorem threshold_optimal {S : ℝ} (h2 : 2 < S) (h4 : S ≤ 4) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (M : HVModel Λ) (μ : Measure Λ),
      IsProbabilityMeasure μ ∧ (∀ i, ∫ l, M.flip i l ∂μ = 0) ∧ ∫ l, M.chsh l ∂μ = S ∧
      ∀ h : Λ → ℝ, Integrable h μ → (∀ l, 0 ≤ h l) → ∫ l, h l ∂μ = 1 →
        (S - 2) / 16 < (∫ l, |h l - 1| ∂μ) / 2 →
          ∀ i, |M.signal μ h i| < 2 * ((∫ l, |h l - 1| ∂μ) / 2) := by
  have w0 : 0 ≤ (S - 2) / 2 := by linarith
  have w1 : (S - 2) / 2 ≤ 1 := by linarith
  have pr := spread_prob w0 w1
  have heq : ∀ i, ∫ l, spread.flip i l ∂(spreadMeasure ((S - 2) / 2)) = 0 := by
    intro i
    rw [spread_integral w0 w1]
    rcases i with a | b
    · cases a <;> simp [Fintype.sum_prod_type, spreadWeight, HVModel.flip, spread, sg] <;> ring
    · cases b <;> simp [Fintype.sum_prod_type, spreadWeight, HVModel.flip, spread, sg] <;> ring
  have hup : ∀ i, (spreadMeasure ((S - 2) / 2)).real (spread.up i) = (S - 2) / 16 := by
    intro i
    have e := spread.integral_comp_flip (spreadMeasure ((S - 2) / 2))
      (fun x => if x = 2 then 1 else 0) i
    rw [spread_integral w0 w1] at e
    norm_num at e
    rw [← e]
    rcases i with a | b
    · cases a <;> simp [Fintype.sum_prod_type, spreadWeight, HVModel.flip, spread, sg] <;>
        norm_num <;> ring
    · cases b <;> simp [Fintype.sum_prod_type, spreadWeight, HVModel.flip, spread, sg] <;>
        norm_num <;> ring
  refine ⟨_, inferInstance, spread, spreadMeasure ((S - 2) / 2), pr, heq, ?_, ?_⟩
  · rw [spread_integral w0 w1]
    simp [Fintype.sum_prod_type, spreadWeight, HVModel.chsh, spread, sg]; ring
  · intro h hi hn h1 ht i
    have := (spread.signal_le_curve _ heq hi hn h1 i).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hup] at this
    linarith

end SignalBoundary
