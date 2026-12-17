import SignalBoundary.PilotWave
import SignalBoundary.WeakNonlinearity

/-! # Signalling in de Broglie–Bohm theory out of quantum equilibrium

Weights are now computed from an entangled state.  In quantum equilibrium `ρ = |Ψ₀|²` the model is
non-signalling and gives `S = 2√2`; for `ρ ≠ |Ψ₀|²` the exact maximal signal is found. -/

namespace SignalBoundary

open MeasureTheory Set InnerProductSpace ComplexConjugate TensorProduct

section state
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Born weights `|⟨a_s ⊗ b_t | Ψ⟩|²` of a unit vector. -/
noncomputable def bornTable (Ψ : H ⊗[ℂ] K) (hΨ : ‖Ψ‖ = 1) (a : OrthonormalBasis Bool ℂ H)
    (b : OrthonormalBasis Bool ℂ K) : Table where
  P s t := ‖(inner ℂ (a s) (collapse (b t) Ψ) : ℂ)‖ ^ 2
  nonneg _ _ := by positivity
  total := by
    have h := sum_norm_collapse b Ψ
    simp only [← a.sum_sq_norm_inner_right, Fintype.sum_bool, hΨ, one_pow] at h
    linarith

lemma bornTable_q (Ψ : H ⊗[ℂ] K) (hΨ : ‖Ψ‖ = 1) (a : OrthonormalBasis Bool ℂ H)
    (b : OrthonormalBasis Bool ℂ K) (t : Bool) :
    (bornTable Ψ hΨ a b).q t = ‖collapse (b t) Ψ‖ ^ 2 := by
  rw [← a.sum_sq_norm_inner_right, Fintype.sum_bool]; rfl

lemma bornTable_marginA (Ψ : H ⊗[ℂ] K) (hΨ : ‖Ψ‖ = 1) (a : OrthonormalBasis Bool ℂ H)
    (b : OrthonormalBasis Bool ℂ K) (s : Bool) :
    (bornTable Ψ hΨ a b).P s true + (bornTable Ψ hΨ a b).P s false = ‖slice (a s) Ψ‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right, Fintype.sum_bool]
  simp only [bornTable, inner_collapse]

variable (C : Packet) (Ψ : H ⊗[ℂ] K) (hΨ : ‖Ψ‖ = 1)
  (a : Bool → OrthonormalBasis Bool ℂ H) (b : Bool → OrthonormalBasis Bool ℂ K)

/-- The de Broglie–Bohm model of a Bell experiment on the state `Ψ`. -/
noncomputable def bohm : HVModel (ℝ × ℝ) := C.pilot fun x y => bornTable Ψ hΨ (a x) (b y)

/-- **Equilibrium reproduces quantum mechanics** for every state and all settings. -/
theorem bohm_born (x y s t : Bool) :
    C.eq2.real {l | (bohm C Ψ hΨ a b).A x y l = pm s ∧ (bohm C Ψ hΨ a b).B x y l = pm t}
      = ‖(inner ℂ (a x s) (collapse (b y t) Ψ) : ℂ)‖ ^ 2 := by
  have inj : ∀ u v : Bool, pm u = pm v ↔ u = v := by
    intro u v; cases u <;> cases v <;> simp [pm] <;> norm_num
  have := C.born_table (bornTable Ψ hΨ (a x) (b y)) s t
  simp only [bohm, Packet.pilot, inj]
  exact this

/-- Bob measures first, so his outcome never depends on Alice's setting. -/
theorem bohm_bob_local (y : Bool) (l : ℝ × ℝ) : (bohm C Ψ hΨ a b).flip (.inr y) l = 0 := by
  simp only [HVModel.flip, bohm, Packet.pilot, Packet.outB, bornTable_q, sub_self]

/-- **No signalling in quantum equilibrium.** -/
theorem bohm_equilibrium_silent (i : Bool ⊕ Bool) :
    ∫ l, (bohm C Ψ hΨ a b).flip i l ∂C.eq2 = 0 := by
  rcases i with x | y
  · have hA : ∀ y, Integrable ((bohm C Ψ hΨ a b).A x y) C.eq2 := fun y =>
      Integrable.of_bound ((bohm C Ψ hΨ a b).A_meas x y).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun l => by
          rcases (bohm C Ψ hΨ a b).A_val x y l with h | h <;> rw [h] <;> simp)
    simp only [HVModel.flip]
    rw [integral_sub (hA false) (hA true)]
    have e : ∀ y, ∫ l, (bohm C Ψ hΨ a b).A x y l ∂C.eq2
        = ‖slice (K := K) (a x true) Ψ‖ ^ 2 - ‖slice (K := K) (a x false) Ψ‖ ^ 2 := by
      intro y
      rw [bohm, C.pilot_meanA, ← bornTable_marginA Ψ hΨ (a x) (b y) true,
        ← bornTable_marginA Ψ hΨ (a x) (b y) false]; ring
    rw [e, e, sub_self]
  · simp [bohm_bob_local]

end state

namespace Packet
variable (C : Packet)

lemma eq1_support : ∀ᵐ y ∂C.eq1, |y| < C.R := by
  have m : MeasurableSet {y : ℝ | ¬ |y| < C.R} :=
    (measurableSet_lt (f := fun y : ℝ => |y|) (by fun_prop) measurable_const).compl
  have : C.eq1 {y | ¬ |y| < C.R} = 0 := by
    rw [eq1, withDensity_apply _ m]
    refine setLIntegral_eq_zero m ?_
    intro y hy
    simp only [mem_ofPred_eq, not_lt] at hy
    simp [C.zero y hy]
  exact this

lemma eq1_level_null (c : ℝ) : ∀ᵐ y ∂C.eq1, C.G y ≠ c := by
  have ac : C.eq1 ≪ volume := withDensity_absolutelyContinuous _ _
  have sub : ({y | C.G y = c} ∩ Ioo (-C.R) C.R).Subsingleton := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    simp only [mem_ofPred_eq] at hx hy
    rcases lt_trichotomy x y with h | h | h
    · have := C.G_strict h hx'.1.le hx'.2; rw [hx, hy] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := C.G_strict h hy'.1.le hy'.2; rw [hx, hy] at this; exact absurd this (lt_irrefl _)
  have n : ∀ᵐ y ∂C.eq1, y ∉ ({y | C.G y = c} ∩ Ioo (-C.R) C.R) :=
    ac.ae_le (measure_eq_zero_iff_ae_notMem.1 (sub.measure_zero volume))
  filter_upwards [n, C.eq1_support] with y h1 h2 h3
  exact h1 ⟨h3, abs_lt.1 h2⟩

/-- **Almost every initial condition has a run, and its outcomes are those of the model.** -/
theorem ae_run (W : Table) {T : ℝ} (hT : C.R ≤ T) : ∀ᵐ l ∂C.eq2, ∃ yA yB : ℝ → ℝ,
    yA 0 = l.1 ∧ yB 0 = l.2 ∧ C.Run W T yA yB ∧
      (if C.outB W l.2 then 0 < yB T else yB T < 0) ∧
      (if C.outA W l.1 l.2 then 0 < yA T else yA T < 0) := by
  have fA : ∀ᵐ y ∂C.eq1, |y| < C.R ∧ C.G y ≠ W.P false true / W.q true ∧
      C.G y ≠ W.P false false / W.q false := by
    filter_upwards [C.eq1_support, C.eq1_level_null (W.P false true / W.q true),
      C.eq1_level_null (W.P false false / W.q false)] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  have fB : ∀ᵐ y ∂C.eq1, |y| < C.R ∧ C.G y ≠ W.q false := by
    filter_upwards [C.eq1_support, C.eq1_level_null (W.q false)] with y h1 h2 using ⟨h1, h2⟩
  have gA : ∀ᵐ l ∂C.eq2, |l.1| < C.R ∧ C.G l.1 ≠ W.P false true / W.q true ∧
      C.G l.1 ≠ W.P false false / W.q false := Measure.quasiMeasurePreserving_fst.ae fA
  have gB : ∀ᵐ l ∂C.eq2, |l.2| < C.R ∧ C.G l.2 ≠ W.q false :=
    Measure.quasiMeasurePreserving_snd.ae fB
  filter_upwards [gA, gB] with l h1 h2
  have q0 : 0 < W.q (C.outB W l.2) := by
    by_cases h : W.q false < C.G l.2
    · have : C.outB W l.2 = true := decide_eq_true h
      rw [this]; linarith [W.q_total, C.G_le_one l.2]
    · have : C.outB W l.2 = false := decide_eq_false h
      rw [this]
      exact lt_of_le_of_lt (C.G_nonneg l.2) (lt_of_le_of_ne (not_lt.1 h) h2.2)
  have na : C.G l.1 * W.q (C.outB W l.2) ≠ W.P false (C.outB W l.2) := by
    intro h
    rw [← eq_div_iff q0.ne'] at h
    cases ht : C.outB W l.2 <;> rw [ht] at h
    · exact h1.2.2 h
    · exact h1.2.1 h
  obtain ⟨yA, yB, a0, b0, r⟩ := C.exists_run W hT h1.1 h2.1 h2.2 na
  have o := C.run_outcome hT r
  rw [a0, b0] at o
  exact ⟨yA, yB, a0, b0, r, o⟩

end Packet

/-! ### Maximally entangled qubits with the optimal settings -/

/-- Measurement basis at angle `θ`: `true ↦ (cos θ, sin θ)`, `false ↦ (-sin θ, cos θ)`. -/
noncomputable def rotVec (θ : ℝ) (s : Bool) : Qubit :=
  if s then qvec (Real.cos θ : ℝ) (Real.sin θ : ℝ) else qvec ((-Real.sin θ : ℝ) : ℂ) (Real.cos θ : ℝ)

lemma inner_qvec (x y u v : ℝ) : (inner ℂ (qvec x y) (qvec u v) : ℂ) = ((x * u + y * v : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [qvec]; ring

lemma rotVec_orthonormal (θ : ℝ) : Orthonormal ℂ (rotVec θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [orthonormal_iff_ite]
  intro s t
  cases s <;> cases t <;> simp only [rotVec, if_true, Bool.false_eq_true, if_false, inner_qvec,
    reduceCtorEq] <;> norm_cast <;> nlinarith

/-- The same as an orthonormal basis. -/
noncomputable def rot (θ : ℝ) : OrthonormalBasis Bool ℂ Qubit :=
  OrthonormalBasis.mk (rotVec_orthonormal θ) (by
    rw [(rotVec_orthonormal θ).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])

lemma rot_apply (θ : ℝ) (s : Bool) : rot θ s = rotVec θ s := by simp [rot]

/-- `Φ⁺ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def phiPlus : Qubit ⊗[ℂ] Qubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qvec 1 0 ⊗ₜ[ℂ] qvec 1 0 + qvec 0 1 ⊗ₜ[ℂ] qvec 0 1)

lemma amp_phiPlus (x y u v : ℝ) :
    (inner ℂ (qvec x y) (collapse (qvec u v) phiPlus) : ℂ)
      = ((1 / Real.sqrt 2 * (x * u + y * v) : ℝ) : ℂ) := by
  have e1 := inner_qvec u v 1 0
  have e2 := inner_qvec u v 0 1
  have e3 := inner_qvec x y 1 0
  have e4 := inner_qvec x y 0 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at e1 e2 e3 e4
  rw [phiPlus, map_smul, map_add, collapse_tmul, collapse_tmul, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right, e1, e2, e3, e4]
  push_cast; ring

lemma phiPlus_norm : ‖phiPlus‖ = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e := sum_norm_collapse (rot 0) phiPlus
  simp only [← (rot 0).sum_sq_norm_inner_right, Fintype.sum_bool, rot_apply, rotVec, if_true,
    Bool.false_eq_true, if_false, amp_phiPlus, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.cos_zero, Real.sin_zero] at e
  have r : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq, h2]
  have : ‖phiPlus‖ ^ 2 = 1 := by rw [← e]; nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- Alice's settings `σ_z, σ_x`; Bob's `(σ_z ± σ_x)/√2`. -/
noncomputable def angA (x : Bool) : ℝ := if x then Real.pi / 4 else 0
/-- see `angA` -/
noncomputable def angB (y : Bool) : ℝ := if y then -(Real.pi / 8) else Real.pi / 8

/-- Weights at the optimal settings. -/
noncomputable def bellTable (x y : Bool) : Table :=
  bornTable phiPlus phiPlus_norm (rot (angA x)) (rot (angB y))

lemma bellTable_same (x y s : Bool) :
    (bellTable x y).P s s = Real.cos (angA x - angB y) ^ 2 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq, h2]
  cases s <;> simp only [bellTable, bornTable, rot_apply, rotVec, if_true, Bool.false_eq_true,
    if_false, amp_phiPlus, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, r,
    Real.cos_sub] <;> ring
lemma bellTable_diff (x y s : Bool) :
    (bellTable x y).P s (!s) = Real.sin (angA x - angB y) ^ 2 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq, h2]
  cases s <;> simp only [bellTable, bornTable, rot_apply, rotVec, if_true, Bool.false_eq_true,
    if_false, Bool.not_false, Bool.not_true, amp_phiPlus, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, r, Real.sin_sub] <;> ring

lemma bellTable_q (x y t : Bool) : (bellTable x y).q t = 1 / 2 := by
  have h := Real.sin_sq_add_cos_sq (angA x - angB y)
  unfold Table.q
  cases t
  · rw [bellTable_same x y false, show (bellTable x y).P true false = _ from bellTable_diff x y true]
    linarith
  · rw [bellTable_same x y true, show (bellTable x y).P false true = _ from bellTable_diff x y false]
    linarith

section bell
variable (C : Packet)

/-- De Broglie–Bohm model of the optimal Bell experiment on `Φ⁺`. -/
noncomputable def bohmBell : HVModel (ℝ × ℝ) :=
  bohm C phiPlus phiPlus_norm (fun x => rot (angA x)) (fun y => rot (angB y))

/-- **The quantum value `2√2`** is attained in quantum equilibrium. -/
theorem bohmBell_chsh : ∫ l, (bohmBell C).chsh l ∂C.eq2 = 2 * Real.sqrt 2 := by
  have hi : ∀ x y, Integrable (fun l => (bohmBell C).A x y l * (bohmBell C).B x y l) C.eq2 :=
    fun x y => Integrable.of_bound
      (((bohmBell C).A_meas x y).mul ((bohmBell C).B_meas x y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun l => by
        rcases (bohmBell C).A_val x y l with h | h <;> rcases (bohmBell C).B_val x y l with h' | h' <;>
          rw [h, h'] <;> simp)
  have corr : ∀ x y, ∫ l, (bohmBell C).A x y l * (bohmBell C).B x y l ∂C.eq2
      = Real.cos (2 * (angA x - angB y)) := by
    intro x y
    have h := C.pilot_corr bellTable x y
    have d1 : (bellTable x y).P true false = _ := bellTable_diff x y true
    have d2 : (bellTable x y).P false true = _ := bellTable_diff x y false
    rw [bellTable_same, bellTable_same, d1, d2] at h
    refine h.trans ?_
    rw [Real.cos_two_mul']; ring
  have split : ∫ l, (bohmBell C).chsh l ∂C.eq2
      = ∫ l, (bohmBell C).A false false l * (bohmBell C).B false false l ∂C.eq2
        + ∫ l, (bohmBell C).A false true l * (bohmBell C).B false true l ∂C.eq2
        + ∫ l, (bohmBell C).A true false l * (bohmBell C).B true false l ∂C.eq2
        - ∫ l, (bohmBell C).A true true l * (bohmBell C).B true true l ∂C.eq2 := by
    rw [← integral_add' (hi false false) (hi false true),
      ← integral_add' ((hi false false).add (hi false true)) (hi true false),
      ← integral_sub' (((hi false false).add (hi false true)).add (hi true false)) (hi true true)]
    rfl
  rw [split, corr, corr, corr, corr]
  simp only [angA, angB, if_true, Bool.false_eq_true, if_false]
  rw [show 2 * (0 - Real.pi / 8) = -(Real.pi / 4) by ring,
    show 2 * (0 - -(Real.pi / 8)) = Real.pi / 4 by ring,
    show 2 * (Real.pi / 4 - Real.pi / 8) = Real.pi / 4 by ring,
    show 2 * (Real.pi / 4 - -(Real.pi / 8)) = Real.pi - Real.pi / 4 by ring,
    Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-- Equilibrium weight of the initial positions whose outcome on Alice's side flips upwards when Bob
changes his setting (Alice measures `σ_x`). -/
theorem bohmBell_up : C.eq2.real {l | (bohmBell C).flip (.inl true) l = 2} = Real.sqrt 2 / 4 := by
  set s2 := Real.sin (Real.pi / 8) ^ 2 with hs2
  set c2 := Real.cos (Real.pi / 8) ^ 2 with hc2
  have sum1 : s2 + c2 = 1 := Real.sin_sq_add_cos_sq _
  have dif : c2 - s2 = Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul']
  have r0 : 0 < Real.sqrt 2 := by positivity
  have s0 : 0 ≤ s2 := sq_nonneg _
  have a1 : angA true - angB false = Real.pi / 8 := by simp [angA, angB]; ring
  have a2 : angA true - angB true = Real.pi / 2 - Real.pi / 8 := by simp [angA, angB]; ring
  have Pff : (bellTable true false).P false false = c2 / 2 := by rw [bellTable_same, a1]
  have Pft : (bellTable true false).P false true = s2 / 2 := by
    rw [show (bellTable true false).P false true = _ from bellTable_diff true false false, a1]
  have Qff : (bellTable true true).P false false = s2 / 2 := by
    rw [bellTable_same, a2, Real.cos_pi_div_two_sub]
  have Qft : (bellTable true true).P false true = c2 / 2 := by
    rw [show (bellTable true true).P false true = _ from bellTable_diff true true false, a2,
      Real.sin_pi_div_two_sub]
  have rect : {l | (bohmBell C).flip (.inl true) l = 2}
      = ({y | s2 < C.G y} \ {y | c2 < C.G y}) ×ˢ {y | 1 / 2 < C.G y} := by
    ext l
    have key : ∀ u v : Bool, pm u - pm v = 2 ↔ u = true ∧ v = false := by
      intro u v; cases u <;> cases v <;> simp [pm] <;> norm_num
    have e : (bohmBell C).flip (.inl true) l = pm (C.outA (bellTable true false) l.1 l.2)
        - pm (C.outA (bellTable true true) l.1 l.2) := rfl
    have o : ∀ y, C.outB (bellTable true y) l.2 = decide (1 / 2 < C.G l.2) := fun y => by
      simp only [Packet.outB, bellTable_q]
    simp only [mem_ofPred_eq, mem_prod, mem_sdiff, e, key]
    simp only [Packet.outA, o, bellTable_q]
    by_cases hb : 1 / 2 < C.G l.2
    · simp only [hb, decide_true, Pft, Qft, decide_eq_true_eq, decide_eq_false_iff_not, and_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, fun h => h2 (by linarith)⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, fun h => h2 (by linarith)⟩
    · simp only [hb, decide_false, Pff, Qff, decide_eq_true_eq, decide_eq_false_iff_not, and_false,
        iff_false, not_and, not_not]
      intro h1; linarith
  have sub : {y | c2 < C.G y} ⊆ {y | s2 < C.G y} := fun y (h : c2 < C.G y) => by
    change s2 < C.G y; linarith
  rw [rect, Packet.eq2, measureReal_prod_prod, measureReal_sdiff sub (C.level_meas _),
    C.eq1_level s0 (by linarith), C.eq1_level (by linarith) (by linarith),
    C.eq1_level (by norm_num) (by norm_num)]
  linarith

/-- **The exact boundary for `ρ ≠ |Ψ|²` in de Broglie–Bohm theory.**  In the optimal Bell experiment
on `Φ⁺`, for every pointer packet, the largest shift of Alice's outcome probability that Bob can
cause by his choice of setting, over all initial pointer densities `ρ = h |Ψ₀|²` within
total-variation distance `τ` of quantum equilibrium, is exactly `min (2τ) (√2/4 + τ) 1`.
It vanishes iff `τ = 0`. -/
theorem bohm_signal_curve {τ : ℝ} (h0 : 0 ≤ τ) :
    IsGreatest {s | ∃ h : ℝ × ℝ → ℝ, Measurable h ∧ Integrable h C.eq2 ∧ (∀ l, 0 ≤ h l) ∧
      ∫ l, h l ∂C.eq2 = 1 ∧ (∫ l, |h l - 1| ∂C.eq2) / 2 ≤ τ ∧
        s = (bohmBell C).signal C.eq2 h (.inl true)}
      (min (2 * τ) (min (Real.sqrt 2 / 4 + τ) 1)) :=
  (bohmBell C).max_signal_curve C.eq2
    (bohm_equilibrium_silent C phiPlus phiPlus_norm _ _) (.inl true) (bohmBell_up C)
    (by positivity) h0

/-- **The only channel.**  Out of the four possible signals only the one from Bob to Alice, measuring
`σ_x`, can be nonzero: for `σ_z` (setting `false`) both settings of Bob give the same weights, and Bob, who
measures first, never depends on Alice's setting.  This holds for every measure and density. -/
theorem bohmBell_other_silent (μ : Measure (ℝ × ℝ)) (h : ℝ × ℝ → ℝ) {i : Bool ⊕ Bool}
    (hi : i ≠ .inl true) : (bohmBell C).signal μ h i = 0 := by
  have hP : ∀ s t, (bellTable false false).P s t = (bellTable false true).P s t := by
    have e : angA false - angB false = -(angA false - angB true) := by simp [angA, angB]
    have same : ∀ s, (bellTable false false).P s s = (bellTable false true).P s s := fun s => by
      rw [bellTable_same, bellTable_same, e, Real.cos_neg]
    have diff : ∀ s, (bellTable false false).P s (!s) = (bellTable false true).P s (!s) := fun s => by
      rw [bellTable_diff, bellTable_diff, e, Real.sin_neg, neg_sq]
    intro s t
    cases s <;> cases t
    · exact same false
    · exact diff false
    · exact diff true
    · exact same true
  have z : ∀ l, (bohmBell C).flip i l = 0 := by
    intro l
    rcases i with (_ | _) | b
    · change pm (C.outA (bellTable false false) l.1 l.2) - pm (C.outA (bellTable false true) l.1 l.2) = 0
      simp only [Packet.outA, Packet.outB, bellTable_q, hP, sub_self]
    · exact absurd rfl hi
    · change pm (C.outB (bellTable false b) l.2) - pm (C.outB (bellTable true b) l.2) = 0
      simp only [Packet.outB, bellTable_q, sub_self]
  simp only [HVModel.signal, z, zero_mul, integral_zero, zero_div]

/-- Initial pointer positions from which some guided run, with Alice measuring `σ_x` and Bob using
setting `y`, ends with Alice's pointer on the `+` side. -/
def plusSet (T : ℝ) (y : Bool) : Set (ℝ × ℝ) :=
  {l | ∃ yA yB : ℝ → ℝ, yA 0 = l.1 ∧ yB 0 = l.2 ∧ C.Run (bellTable true y) T yA yB ∧ 0 < yA T}

/-- The signal of the model is the change in the probability that Alice's pointer, moving along the
de Broglie–Bohm trajectories, ends up on the `+` side. -/
theorem bohm_trajectory_signal {T : ℝ} (hT : C.R ≤ T) {h : ℝ × ℝ → ℝ} (hi : Integrable h C.eq2) :
    (∫ l in plusSet C T false, h l ∂C.eq2) - ∫ l in plusSet C T true, h l ∂C.eq2
      = (bohmBell C).signal C.eq2 h (.inl true) := by
  have hset : ∀ y, plusSet C T y =ᵐ[C.eq2] {l | C.outA (bellTable true y) l.1 l.2 = true} := by
    intro y
    filter_upwards [C.ae_run (bellTable true y) hT] with l hl
    obtain ⟨yA, yB, a0, b0, r, -, o⟩ := hl
    refine propext ⟨?_, fun h' => ?_⟩
    · rintro ⟨zA, zB, c0, d0, r', hz⟩
      have o' := (C.run_outcome hT r').2
      rw [c0, d0] at o'
      change C.outA (bellTable true y) l.1 l.2 = true
      by_contra hc
      rw [if_neg hc] at o'
      exact absurd hz (not_lt.2 o'.le)
    · have h'' : C.outA (bellTable true y) l.1 l.2 = true := h'
      rw [if_pos h''] at o
      exact ⟨yA, yB, a0, b0, r, o⟩
  have hm : ∀ y, MeasurableSet {l : ℝ × ℝ | C.outA (bellTable true y) l.1 l.2 = true} := fun y =>
    C.outA_meas (bellTable true y) (measurableSet_singleton true)
  rw [setIntegral_congr_set (hset false), setIntegral_congr_set (hset true),
    ← integral_indicator (hm false), ← integral_indicator (hm true),
    ← integral_sub (hi.indicator (hm false)) (hi.indicator (hm true)), HVModel.signal,
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  have e : (bohmBell C).flip (.inl true) l = pm (C.outA (bellTable true false) l.1 l.2)
      - pm (C.outA (bellTable true true) l.1 l.2) := rfl
  simp only [e, Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2 <;> simp [pm, h1, h2] <;> ring

end bell

end SignalBoundary
