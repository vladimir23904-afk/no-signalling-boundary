import SignalBoundary.Pointer
import SignalBoundary.Steering
import SignalBoundary.Measures
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # De Broglie–Bohm theory of the Bell experiment

Two entangled two-level systems; Bob's impulsive measurement is completed first, then Alice's.  The
hidden variables are the two initial pointer positions `(y_A, y_B)`; their quantum equilibrium
distribution is `|Ψ₀|² = g(y_A) g(y_B)`.

* `joint_wave`, `joint_schrodinger`: density and currents come from the two-pointer wave function.
* `Run`: solution of the joint guidance equation in both stages; `run_outcome`, `exists_run`.
* `pilot`: the resulting deterministic hidden-variable model; `born_table`: in equilibrium it
  reproduces the Born weights.
* `PilotWaveBell.lean`: `bohm_born` for every state and all settings; `bohmBell_chsh`: `S = 2√2`;
  `bohm_signal_curve`: the maximal signal at distance `τ` from `|Ψ₀|²` is `min (2τ) (√2/4 + τ) 1`.

Idealisations: impulsive coupling (the pointers' own kinetic energy is neglected during it), a fixed
time order of the two measurements, and no dependence of the initial distribution on the settings. -/

namespace SignalBoundary

open MeasureTheory Set InnerProductSpace ComplexConjugate TensorProduct

/-- Outcome `true ↦ +1`, `false ↦ -1`. -/
def pm (s : Bool) : ℝ := if s then 1 else -1

lemma pm_val (s : Bool) : pm s = 1 ∨ pm s = -1 := by cases s <;> simp [pm]

/-- Joint outcome weights `|ψ_{st}|²` for one pair of settings. -/
structure Table where
  P : Bool → Bool → ℝ
  nonneg : ∀ s t, 0 ≤ P s t
  total : P true true + P true false + P false true + P false false = 1

/-- **Where the joint equation comes from, II.**  Each component of the two-pointer wave function
solves the Schrödinger equation of the impulsive couplings: `∂Ψ/∂τ_B = -t ∂Ψ/∂y_B` while Bob measures
and `∂Ψ/∂τ_A = -s ∂Ψ/∂y_A` while Alice measures (the second and fourth lines are `∂Ψ/∂y`). -/
theorem joint_schrodinger {φ φ' : ℝ → ℂ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (c : ℂ) (s t : Bool)
    (τA τB yA yB : ℝ) :
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun τA τB yA yB => c * φ (yA - pm s * τA) * φ (yB - pm t * τB)
    let ΨA := c * φ (yB - pm t * τB) * φ' (yA - pm s * τA)
    let ΨB := c * φ (yA - pm s * τA) * φ' (yB - pm t * τB)
    HasDerivAt (fun τ => Ψ τA τ yA yB) (-(pm t : ℂ) * ΨB) τB ∧
      HasDerivAt (fun y => Ψ τA τB yA y) ΨB yB ∧
      HasDerivAt (fun τ => Ψ τ τB yA yB) (-(pm s : ℂ) * ΨA) τA ∧
      HasDerivAt (fun y => Ψ τA τB y yB) ΨA yA := by
  intro Ψ ΨA ΨB
  have hB := impulsive_schrodinger hφ (c * φ (yA - pm s * τA)) (pm t) τB yB
  have hA := impulsive_schrodinger hφ (c * φ (yB - pm t * τB)) (pm s) τA yA
  have e : ∀ τ y, Ψ τ τB y yB = c * φ (yB - pm t * τB) * φ (y - pm s * τ) := fun τ y => by
    simp only [Ψ]; ring
  refine ⟨hB.1, hB.2, ?_, ?_⟩
  · simp only [e]; exact hA.1
  · simp only [e]; exact hA.2

namespace Table
variable (W : Table)
/-- Bob's marginal. -/
def q (t : Bool) : ℝ := W.P true t + W.P false t
lemma q_nonneg (t : Bool) : 0 ≤ W.q t := add_nonneg (W.nonneg _ _) (W.nonneg _ _)
lemma q_total : W.q true + W.q false = 1 := by unfold q; linarith [W.total]
end Table

namespace Packet
variable (K : Packet)

/-! ### Joint guidance equation -/

/-- Joint pointer density when Bob's packets are displaced by `τB` and Alice's by `τA`. -/
noncomputable def dens2 (W : Table) (τA τB yA yB : ℝ) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, W.P s t * K.g (yA - pm s * τA) * K.g (yB - pm t * τB)
/-- Current of Bob's pointer during his measurement. -/
noncomputable def curB (W : Table) (τA τB yA yB : ℝ) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, pm t * (W.P s t * K.g (yA - pm s * τA) * K.g (yB - pm t * τB))
/-- Current of Alice's pointer during her measurement. -/
noncomputable def curA (W : Table) (τA τB yA yB : ℝ) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, pm s * (W.P s t * K.g (yA - pm s * τA) * K.g (yB - pm t * τB))

/-- **Where the joint equation comes from, I.**  For the two-pointer wave function with components
`Ψ s t = c s t · φ(y_A - s τ_A) · φ(y_B - t τ_B)` the density `∑ |Ψ s t|²` and the currents of the two
pointers (velocity `t` for Bob's, `s` for Alice's) are `dens2`, `curB`, `curA`. -/
theorem joint_wave (W : Table) {φ : ℝ → ℂ} (hg : ∀ x, ‖φ x‖ ^ 2 = K.g x) {c : Bool → Bool → ℂ}
    (hc : ∀ s t, ‖c s t‖ ^ 2 = W.P s t) (τA τB yA yB : ℝ) :
    let Ψ : Bool → Bool → ℂ := fun s t => c s t * φ (yA - pm s * τA) * φ (yB - pm t * τB)
    ∑ s, ∑ t, ‖Ψ s t‖ ^ 2 = K.dens2 W τA τB yA yB ∧
      ∑ s, ∑ t, pm t * ‖Ψ s t‖ ^ 2 = K.curB W τA τB yA yB ∧
      ∑ s, ∑ t, pm s * ‖Ψ s t‖ ^ 2 = K.curA W τA τB yA yB := by
  simp only [dens2, curB, curA, norm_mul, mul_pow, hg, hc, and_self]

/-- A run of the experiment.  Stage 1 (duration `T`): Bob's pointer is guided by the joint wave
function while Alice's rests at `yA 0`.  Stage 2 (duration `T`): Alice's pointer is guided by the
joint wave function while Bob's rests at `yB T`. -/
structure Run (W : Table) (T : ℝ) (yA yB : ℝ → ℝ) : Prop where
  bob : ∀ τ, 0 ≤ τ → τ ≤ T → 0 < K.dens2 W 0 τ (yA 0) (yB τ) ∧
    HasDerivAt yB (K.curB W 0 τ (yA 0) (yB τ) / K.dens2 W 0 τ (yA 0) (yB τ)) τ
  alice : ∀ τ, 0 ≤ τ → τ ≤ T → 0 < K.dens2 W τ T (yA τ) (yB T) ∧
    HasDerivAt yA (K.curA W τ T (yA τ) (yB T) / K.dens2 W τ T (yA τ) (yB T)) τ

lemma stage1_dens (W : Table) (τ a y : ℝ) :
    K.dens2 W 0 τ a y = K.g a * K.dens (W.q true) (W.q false) τ y := by
  simp only [dens2, dens, Table.q, Fintype.sum_bool, pm, if_true, Bool.false_eq_true, if_false,
    mul_zero, sub_zero, one_mul, neg_one_mul, sub_neg_eq_add]
  ring
lemma stage1_cur (W : Table) (τ a y : ℝ) :
    K.curB W 0 τ a y = K.g a * K.cur (W.q true) (W.q false) τ y := by
  simp only [curB, cur, Table.q, Fintype.sum_bool, pm, if_true, Bool.false_eq_true, if_false,
    mul_zero, sub_zero, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

/-- With Bob's pointer inside packet `t`, the other packet vanishes there. -/
lemma other_zero {T y : ℝ} (hT : K.R ≤ T) {t : Bool} (h : |y - pm t * T| < K.R) :
    K.g (y - pm (!t) * T) = 0 := by
  have R0 := K.R_pos
  have h' := abs_lt.1 h
  refine K.zero _ ?_
  cases t
  · simp only [pm, Bool.false_eq_true, if_false, Bool.not_false, if_true] at h' ⊢
    rw [le_abs]; right; linarith [h'.1, h'.2]
  · simp only [pm, Bool.false_eq_true, if_false, Bool.not_true, if_true] at h' ⊢
    rw [le_abs]; left; linarith [h'.1, h'.2]

/-- **Effective collapse.**  After Bob's measurement, Alice's pointer is guided by the conditional
weights `P(s|t)` of the packet `t` that Bob's pointer occupies. -/
lemma stage2_dens (W : Table) {T y : ℝ} (hT : K.R ≤ T) {t : Bool} (h : |y - pm t * T| < K.R)
    (hq : 0 < W.q t) (τ x : ℝ) : K.dens2 W τ T x y
      = W.q t * K.g (y - pm t * T) * K.dens (W.P true t / W.q t) (W.P false t / W.q t) τ x := by
  have z := K.other_zero hT h
  have e1 : W.P true t / W.q t * W.q t = W.P true t := div_mul_cancel₀ _ hq.ne'
  have e2 : W.P false t / W.q t * W.q t = W.P false t := div_mul_cancel₀ _ hq.ne'
  cases t
  all_goals
    simp only [Bool.not_false, Bool.not_true, pm, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, sub_neg_eq_add, one_mul] at z e1 e2 ⊢
    simp only [dens2, dens, Fintype.sum_bool, pm, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, sub_neg_eq_add, one_mul, z, mul_zero, add_zero, zero_add]
    first
      | linear_combination (-(K.g (x - τ) * K.g (y + T))) * e1 - (K.g (x + τ) * K.g (y + T)) * e2
      | linear_combination (-(K.g (x - τ) * K.g (y - T))) * e1 - (K.g (x + τ) * K.g (y - T)) * e2
lemma stage2_cur (W : Table) {T y : ℝ} (hT : K.R ≤ T) {t : Bool} (h : |y - pm t * T| < K.R)
    (hq : 0 < W.q t) (τ x : ℝ) : K.curA W τ T x y
      = W.q t * K.g (y - pm t * T) * K.cur (W.P true t / W.q t) (W.P false t / W.q t) τ x := by
  have z := K.other_zero hT h
  have e1 : W.P true t / W.q t * W.q t = W.P true t := div_mul_cancel₀ _ hq.ne'
  have e2 : W.P false t / W.q t * W.q t = W.P false t := div_mul_cancel₀ _ hq.ne'
  cases t
  all_goals
    simp only [Bool.not_false, Bool.not_true, pm, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, sub_neg_eq_add, one_mul] at z e1 e2 ⊢
    simp only [curA, cur, Fintype.sum_bool, pm, if_true, Bool.false_eq_true, if_false,
      neg_one_mul, sub_neg_eq_add, one_mul, z, mul_zero, add_zero, zero_add]
    first
      | linear_combination (-(K.g (x - τ) * K.g (y + T))) * e1 + (K.g (x + τ) * K.g (y + T)) * e2
      | linear_combination (-(K.g (x - τ) * K.g (y - T))) * e1 + (K.g (x + τ) * K.g (y - T)) * e2

/-- Bob's outcome as a function of his initial pointer position. -/
noncomputable def outB (W : Table) (b : ℝ) : Bool := decide (W.q false < K.G b)
/-- Alice's outcome as a function of both initial pointer positions. -/
noncomputable def outA (W : Table) (a b : ℝ) : Bool :=
  decide (W.P false (K.outB W b) < K.G a * W.q (K.outB W b))

/-- A solved stage 1 is a one-pointer guided trajectory. -/
lemma Run.bobGuided {W : Table} {T : ℝ} {yA yB : ℝ → ℝ} (r : K.Run W T yA yB) :
    K.Guided (W.q true) (W.q false) T yB := by
  intro τ h0 h1
  obtain ⟨p, d⟩ := r.bob τ h0 h1
  rw [stage1_dens] at p d
  rw [stage1_cur] at d
  have ga : 0 < K.g (yA 0) := lt_of_le_of_ne (K.nonneg _) fun e => by
    rw [← e, zero_mul] at p; exact lt_irrefl _ p
  refine ⟨(pos_iff_pos_of_mul_pos p).1 ga, ?_⟩
  rwa [mul_div_mul_left _ _ ga.ne'] at d

/-- **Outcomes of a run.**  After the packets have separated, the signs of both pointers are the
deterministic functions `outB`, `outA` of the initial positions. -/
theorem run_outcome {W : Table} {T : ℝ} (hT : K.R ≤ T) {yA yB : ℝ → ℝ} (r : K.Run W T yA yB) :
    (if K.outB W (yB 0) then 0 < yB T else yB T < 0) ∧
      (if K.outA W (yA 0) (yB 0) then 0 < yA T else yA T < 0) := by
  have R0 := K.R_pos
  have T0 : 0 ≤ T := R0.le.trans hT
  have gB := Run.bobGuided K r
  have oB := K.outcome (W.q_nonneg _) (W.q_nonneg _) W.q_total hT gB
  -- the packet occupied by Bob's pointer
  have occ : |yB T - pm (K.outB W (yB 0)) * T| < K.R ∧ 0 < W.q (K.outB W (yB 0)) := by
    have d := (gB T T0 le_rfl).1
    have mul : ∀ {u v : ℝ}, 0 ≤ u → 0 < u * K.g v → |v| < K.R ∧ 0 < u := by
      intro u v hu h
      have u0 : 0 < u := lt_of_le_of_ne hu fun e => by rw [← e, zero_mul] at h; exact lt_irrefl _ h
      exact ⟨K.lt_of_pos ((pos_iff_pos_of_mul_pos h).1 u0), u0⟩
    have alt : 0 < W.q true * K.g (yB T - T) ∨ 0 < W.q false * K.g (yB T + T) := by
      unfold dens at d
      by_contra hc; push Not at hc; linarith [hc.1, hc.2]
    rcases oB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : K.outB W (yB 0) = true := decide_eq_true h2
      rw [this]
      rcases alt with h | h
      · simpa [pm] using mul (W.q_nonneg _) h
      · have := abs_lt.1 (mul (W.q_nonneg _) h).1; linarith [this.2]
    · have : K.outB W (yB 0) = false := decide_eq_false (not_lt.2 h2.le)
      rw [this]
      rcases alt with h | h
      · have := abs_lt.1 (mul (W.q_nonneg _) h).1; linarith [this.1]
      · simpa [pm] using mul (W.q_nonneg _) h
  set t := K.outB W (yB 0) with ht
  obtain ⟨o1, o2⟩ := occ
  have gA : K.Guided (W.P true t / W.q t) (W.P false t / W.q t) T yA := by
    intro τ h0 h1
    obtain ⟨p, d⟩ := r.alice τ h0 h1
    rw [K.stage2_dens W hT o1 o2] at p d
    rw [K.stage2_cur W hT o1 o2] at d
    have c0 : 0 < W.q t * K.g (yB T - pm t * T) := mul_pos o2 (K.pos _ o1)
    exact ⟨(pos_iff_pos_of_mul_pos p).1 c0, by rwa [mul_div_mul_left _ _ c0.ne'] at d⟩
  have oA := K.outcome (div_nonneg (W.nonneg _ _) o2.le) (div_nonneg (W.nonneg _ _) o2.le)
    (by rw [← add_div]; exact div_self o2.ne') hT gA
  constructor
  · rcases oB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : t = true := decide_eq_true h2
      rw [this]; simpa using h1
    · have : t = false := decide_eq_false (not_lt.2 h2.le)
      rw [this]; simpa using h1
  · rcases oA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_lt_iff₀ o2] at h2
      have : K.outA W (yA 0) (yB 0) = true := decide_eq_true h2
      rw [this]; simpa using h1
    · rw [lt_div_iff₀ o2] at h2
      have : K.outA W (yA 0) (yB 0) = false := decide_eq_false (not_lt.2 h2.le)
      rw [this]; simpa using h1

/-- **Runs exist** from all initial positions inside the packets except the branching points. -/
theorem exists_run (W : Table) {T : ℝ} (hT : K.R ≤ T) {a b : ℝ} (ha : |a| < K.R) (hb : |b| < K.R)
    (nb : K.G b ≠ W.q false) (na : K.G a * W.q (K.outB W b) ≠ W.P false (K.outB W b)) :
    ∃ yA yB : ℝ → ℝ, yA 0 = a ∧ yB 0 = b ∧ K.Run W T yA yB := by
  have R0 := K.R_pos
  have T0 : 0 ≤ T := R0.le.trans hT
  obtain ⟨yB, b0, gB⟩ := K.exists_guided (W.q_nonneg true) (W.q_nonneg false) W.q_total hb nb
  have gB := gB T
  have oB := K.outcome (W.q_nonneg _) (W.q_nonneg _) W.q_total hT gB
  rw [b0] at oB
  have occ : |yB T - pm (K.outB W b) * T| < K.R ∧ 0 < W.q (K.outB W b) := by
    have d := (gB T T0 le_rfl).1
    have mul : ∀ {u v : ℝ}, 0 ≤ u → 0 < u * K.g v → |v| < K.R ∧ 0 < u := by
      intro u v hu h
      have u0 : 0 < u := lt_of_le_of_ne hu fun e => by rw [← e, zero_mul] at h; exact lt_irrefl _ h
      exact ⟨K.lt_of_pos ((pos_iff_pos_of_mul_pos h).1 u0), u0⟩
    have alt : 0 < W.q true * K.g (yB T - T) ∨ 0 < W.q false * K.g (yB T + T) := by
      unfold dens at d
      by_contra hc; push Not at hc; linarith [hc.1, hc.2]
    rcases oB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : K.outB W b = true := decide_eq_true h2
      rw [this]
      rcases alt with h | h
      · simpa [pm] using mul (W.q_nonneg _) h
      · have := abs_lt.1 (mul (W.q_nonneg _) h).1; linarith [this.2]
    · have : K.outB W b = false := decide_eq_false (not_lt.2 h2.le)
      rw [this]
      rcases alt with h | h
      · have := abs_lt.1 (mul (W.q_nonneg _) h).1; linarith [this.1]
      · simpa [pm] using mul (W.q_nonneg _) h
  set t := K.outB W b with ht
  obtain ⟨o1, o2⟩ := occ
  obtain ⟨yA, a0, gA⟩ := K.exists_guided (cp := W.P true t / W.q t) (cm := W.P false t / W.q t)
    (div_nonneg (W.nonneg _ _) o2.le) (div_nonneg (W.nonneg _ _) o2.le)
    (by rw [← add_div]; exact div_self o2.ne') ha (by
      intro h; apply na; rw [h, div_mul_cancel₀ _ o2.ne'])
  refine ⟨yA, yB, a0, b0, ⟨fun τ h0 h1 => ?_, fun τ h0 h1 => ?_⟩⟩
  · obtain ⟨p, d⟩ := gB τ h0 h1
    have ga : 0 < K.g (yA 0) := by rw [a0]; exact K.pos _ ha
    rw [stage1_dens, stage1_cur, mul_div_mul_left _ _ ga.ne']
    exact ⟨mul_pos ga p, d⟩
  · obtain ⟨p, d⟩ := gA T τ h0 h1
    have c0 : 0 < W.q t * K.g (yB T - pm t * T) := mul_pos o2 (K.pos _ o1)
    rw [K.stage2_dens W hT o1 o2, K.stage2_cur W hT o1 o2, mul_div_mul_left _ _ c0.ne']
    exact ⟨mul_pos c0 p, d⟩

/-! ### Quantum equilibrium -/

/-- Equilibrium distribution `|φ|² dy` of one pointer. -/
noncomputable def eq1 : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (K.g x)

lemma g_int : Integrable K.g volume := by
  refine K.cont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K.R) (b := K.R)) ?_
  intro x hx
  by_contra h
  apply hx
  refine K.zero x ?_
  by_contra h'
  have := abs_lt.1 (not_le.1 h')
  exact h ⟨this.1.le, this.2.le⟩

lemma eq1_real {s : Set ℝ} (hs : MeasurableSet s) : K.eq1.real s = ∫ x in s, K.g x := by
  rw [Measure.real, eq1, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal K.g_int.integrableOn
      (Filter.Eventually.of_forall K.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg K.nonneg)]

lemma eq1_Iic (z : ℝ) : K.eq1.real (Iic z) = K.G z := by
  rw [K.eq1_real measurableSet_Iic]
  have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := K.g) (a := -K.R) (b := z)
    K.g_int.integrableOn K.g_int.integrableOn
  have z0 : ∫ x in Iic (-K.R), K.g x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => K.zero x ?_
    have : x ≤ -K.R := hx
    rw [abs_of_nonpos (by linarith [K.R_pos])]; linarith
  rw [z0, sub_zero] at h
  exact h

instance eq1_prob : IsProbabilityMeasure K.eq1 := by
  constructor
  rw [eq1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal K.g_int (Filter.Eventually.of_forall K.nonneg)]
  have h : ∫ x, K.g x = ∫ x in (-K.R)..K.R, K.g x := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
    intro x hx
    have : |x| < K.R := by
      by_contra h'; exact hx (K.zero x (not_lt.1 h'))
    exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩
  rw [h, K.total, ENNReal.ofReal_one]

lemma level_meas (c : ℝ) : MeasurableSet {y | c < K.G y} :=
  measurableSet_lt measurable_const K.G_cont.measurable

/-- The quantile `G(y)` is uniformly distributed in equilibrium. -/
lemma eq1_level {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : K.eq1.real {y | c < K.G y} = 1 - c := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · have : {y | 1 < K.G y} = ∅ := by
      ext y; simp [K.G_le_one y]
    rw [this]; simp
  obtain ⟨z, hz, e⟩ := K.exists_quantile h0 h1
  have zR : z < K.R := lt_of_le_of_ne hz.2 fun h => by rw [h, K.G_R] at e; linarith
  have : {y | c < K.G y} = (Iic z)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le, ← e]
    constructor
    · intro h; by_contra h'; exact absurd (K.G_mono (not_lt.1 h')) (not_le.2 h)
    · intro h; exact K.G_strict h hz.1 zR
  rw [this, probReal_compl_eq_one_sub measurableSet_Iic, K.eq1_Iic, e]

/-- Quantum equilibrium `|Ψ₀|²` of the two pointers. -/
noncomputable def eq2 : Measure (ℝ × ℝ) := K.eq1.prod K.eq1

instance eq2_prob : IsProbabilityMeasure K.eq2 := by unfold eq2; infer_instance

lemma outB_meas (W : Table) : Measurable (K.outB W) :=
  measurable_to_bool (by
    have : K.outB W ⁻¹' {true} = {y | W.q false < K.G y} := by ext; simp [outB]
    rw [this]; exact K.level_meas _)

lemma condA_meas (W : Table) (t : Bool) : MeasurableSet {y | W.P false t < K.G y * W.q t} :=
  measurableSet_lt measurable_const (K.G_cont.measurable.mul_const _)

lemma outA_meas (W : Table) : Measurable fun l : ℝ × ℝ => K.outA W l.1 l.2 :=
  measurable_to_bool (by
    have : (fun l : ℝ × ℝ => K.outA W l.1 l.2) ⁻¹' {true}
        = ⋃ t, {y | W.P false t < K.G y * W.q t} ×ˢ (K.outB W ⁻¹' {t}) := by
      ext l; simp [outA]
    rw [this]
    exact MeasurableSet.iUnion fun t =>
      (K.condA_meas W t).prod (K.outB_meas W (measurableSet_singleton t)))

lemma outB_prob (W : Table) (t : Bool) : K.eq1.real (K.outB W ⁻¹' {t}) = W.q t := by
  have e : K.eq1.real (K.outB W ⁻¹' {true}) = W.q true := by
    have : K.outB W ⁻¹' {true} = {y | W.q false < K.G y} := by ext; simp [outB]
    rw [this, K.eq1_level (W.q_nonneg _) (by linarith [W.q_total, W.q_nonneg true])]
    linarith [W.q_total]
  cases t
  · have : K.outB W ⁻¹' {false} = (K.outB W ⁻¹' {true})ᶜ := by ext; simp
    rw [this, probReal_compl_eq_one_sub (K.outB_meas W (measurableSet_singleton _)), e]
    linarith [W.q_total]
  · exact e

lemma condA_prob (W : Table) {t : Bool} (hq : 0 < W.q t) :
    K.eq1.real {y | W.P false t < K.G y * W.q t} = W.P true t / W.q t := by
  have : {y | W.P false t < K.G y * W.q t} = {y | W.P false t / W.q t < K.G y} := by
    ext y; simp only [mem_ofPred_eq]; rw [div_lt_iff₀ hq]
  rw [this, K.eq1_level (div_nonneg (W.nonneg _ _) hq.le)
    ((div_le_one hq).2 (by unfold Table.q; linarith [W.nonneg true t]))]
  rw [eq_div_iff hq.ne', sub_mul, div_mul_cancel₀ _ hq.ne']; unfold Table.q; ring

/-- **Born statistics.**  In quantum equilibrium the pointers show the outcomes `(s, t)` with
probability `P s t`. -/
theorem born_table (W : Table) (s t : Bool) :
    K.eq2.real {l | K.outA W l.1 l.2 = s ∧ K.outB W l.2 = t} = W.P s t := by
  have rect : {l : ℝ × ℝ | K.outA W l.1 l.2 = s ∧ K.outB W l.2 = t}
      = {y | decide (W.P false t < K.G y * W.q t) = s} ×ˢ (K.outB W ⁻¹' {t}) := by
    ext l
    simp only [mem_ofPred_eq, mem_prod, mem_preimage, mem_singleton_iff, outA]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [h2]; exact ⟨h1, rfl⟩
  rw [rect, eq2, measureReal_prod_prod, K.outB_prob]
  rcases eq_or_lt_of_le (W.q_nonneg t) with hq | hq
  · rw [← hq, mul_zero]
    have a := W.nonneg true t; have b := W.nonneg false t
    unfold Table.q at hq
    cases s <;> linarith
  · have e := K.condA_prob W hq
    cases s
    · have : {y | decide (W.P false t < K.G y * W.q t) = false}
          = {y | W.P false t < K.G y * W.q t}ᶜ := by ext; simp
      rw [this, probReal_compl_eq_one_sub (K.condA_meas W t), e, sub_mul, one_mul,
        div_mul_cancel₀ _ hq.ne']
      unfold Table.q; ring
    · have : {y | decide (W.P false t < K.G y * W.q t) = true}
          = {y | W.P false t < K.G y * W.q t} := by ext; simp
      rw [this, e, div_mul_cancel₀ _ hq.ne']

/-- Equilibrium average of any function of the two outcomes. -/
lemma integral_outcomes (W : Table) (F : Bool → Bool → ℝ) :
    ∫ l, F (K.outA W l.1 l.2) (K.outB W l.2) ∂K.eq2 = ∑ s, ∑ t, F s t * W.P s t := by
  have hm : Measurable fun l : ℝ × ℝ => (K.outA W l.1 l.2, K.outB W l.2) :=
    (K.outA_meas W).prodMk ((K.outB_meas W).comp measurable_snd)
  have h := integral_map (μ := K.eq2) hm.aemeasurable (f := fun x : Bool × Bool => F x.1 x.2)
    (measurable_of_finite _).aestronglyMeasurable
  have : IsProbabilityMeasure (K.eq2.map fun l : ℝ × ℝ => (K.outA W l.1 l.2, K.outB W l.2)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [← h, integral_fintype (Integrable.of_finite), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton _), ← K.born_table W s t, smul_eq_mul,
    mul_comm]
  congr 2
  ext l; simp [Prod.ext_iff]

/-! ### The hidden-variable model -/

/-- The de Broglie–Bohm model: `W a b` are the Born weights at the settings `a, b`. -/
noncomputable def pilot (W : Bool → Bool → Table) : HVModel (ℝ × ℝ) where
  A a b l := pm (K.outA (W a b) l.1 l.2)
  B a b l := pm (K.outB (W a b) l.2)
  A_meas a b := (measurable_of_finite pm).comp (K.outA_meas (W a b))
  B_meas a b := (measurable_of_finite pm).comp ((K.outB_meas (W a b)).comp measurable_snd)
  A_val _ _ _ := pm_val _
  B_val _ _ _ := pm_val _

lemma pilot_corr (W : Bool → Bool → Table) (a b : Bool) :
    ∫ l, (K.pilot W).A a b l * (K.pilot W).B a b l ∂K.eq2 =
      (W a b).P true true + (W a b).P false false - (W a b).P true false - (W a b).P false true := by
  have := K.integral_outcomes (W a b) (fun s t => pm s * pm t)
  simp only [pilot]
  rw [this]; simp [pm]; ring

lemma pilot_meanA (W : Bool → Bool → Table) (a b : Bool) :
    ∫ l, (K.pilot W).A a b l ∂K.eq2 = (W a b).P true true + (W a b).P true false
      - (W a b).P false true - (W a b).P false false := by
  have := K.integral_outcomes (W a b) (fun s _ => pm s)
  simp only [pilot]
  rw [this]; simp [pm]; ring

end Packet

end SignalBoundary
