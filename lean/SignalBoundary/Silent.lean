import SignalBoundary.Consequences
import SignalBoundary.Collapse

/-! # The structure of evolutions that never signal

Let `φ` be an arbitrary (possibly nonlinear) map of unit vectors to unit vectors.  It never signals,
whatever is measured afterwards, iff up to a state-dependent phase it is constant, a linear isometry,
or an antilinear isometry (`silent_structure`).  So the only non-constant silent evolutions are the
ones allowed by Wigner's theorem.  No dimension or continuity assumption is made. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "⟪" x ", " y "⟫" => (inner ℂ x y : ℂ)

/-! ### Algebraic lemmas -/

lemma sq_add_sq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a, sq_nonneg b]),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a, sq_nonneg b])⟩

lemma silent_alg {X Y Z : ℂ} {ρ κ : ℝ}
    (h : ∀ a : ℂ, Complex.normSq (Z + conj a * X + a * Y) = ρ * (κ + Complex.normSq a)) :
    ρ ≠ 0 → κ = 0 := by
  intro hρ
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h Complex.I
  have h4 := h (-Complex.I)
  have h5 := h (1 + Complex.I)
  have h6 := h (-(1 + Complex.I))
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] at h0 h1 h2 h3 h4 h5 h6
  obtain ⟨x, x'⟩ := X; obtain ⟨y, y'⟩ := Y; obtain ⟨z, z'⟩ := Z
  simp only at h0 h1 h2 h3 h4 h5 h6
  -- quadratic part
  have q1 : (x + y) ^ 2 + (x' + y') ^ 2 = ρ := by linear_combination (h1 + h2) / 2 - h0
  have q2 : (y - x) ^ 2 + (y' - x') ^ 2 = ρ := by linear_combination (h3 + h4) / 2 - h0
  have q3 : x * y + x' * y' = 0 := by linear_combination (q1 - q2) / 4
  have q4 : x ^ 2 + x' ^ 2 + y ^ 2 + y' ^ 2 = ρ := by linear_combination (q1 + q2) / 2
  have q5 : x * y' - x' * y = 0 := by
    linear_combination (-(h5 + h6) / 8 + h0 / 4) + q4 / 2
  -- linear part
  have l1 : z * (x + y) + z' * (x' + y') = 0 := by linear_combination (h1 - h2) / 4
  have l2 : z * (x' - y') + z' * (y - x) = 0 := by linear_combination (h3 - h4) / 4
  have p : (x ^ 2 + x' ^ 2) * (y ^ 2 + y' ^ 2) = 0 := by
    linear_combination (x * y + x' * y') * q3 + (x * y' - x' * y) * q5
  have r : (z ^ 2 + z' ^ 2) * ρ = 0 := by
    rw [← q4]
    rcases mul_eq_zero.1 p with hx | hy
    · obtain ⟨x0, x1⟩ := sq_add_sq_zero hx
      subst x0 x1
      linear_combination (z * y + z' * y') * l1 + (-z * y' + z' * y) * l2
    · obtain ⟨y0, y1⟩ := sq_add_sq_zero hy
      subst y0 y1
      linear_combination (z * x + z' * x') * l1 + (z * x' - z' * x) * l2
  have : z ^ 2 + z' ^ 2 = 0 := (mul_eq_zero.1 r).resolve_right hρ
  have : ρ * κ = 0 := by linear_combination this - h0
  exact (mul_eq_zero.1 this).resolve_left hρ

/-- A nonnegative form that vanishes at `e` is unchanged by adding multiples of `e`. -/
lemma form_null {R : H →L[ℂ] H} {g : H → ℝ} (hg : ∀ v, 0 ≤ g v) (hR : ∀ v, ⟪v, R v⟫ = (g v : ℂ))
    {e : H} (he : g e = 0) (w : H) : g (w + e) = g w := by
  have expand : ∀ t : ℝ, g (w + (t : ℂ) • e) = g w + t * (g (w + e) - g w) := by
    intro t
    have h1 := hR (w + (t : ℂ) • e)
    have h2 := hR (w + e)
    have h3 := hR w
    have h4 := hR e
    rw [he, Complex.ofReal_zero] at h4
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at h1 h2
    apply Complex.ofReal_injective
    push_cast
    linear_combination -h1 + (t : ℂ) * h2 + (1 - (t : ℂ)) * h3 + ((t : ℂ) ^ 2 - t) * h4
  set d := g (w + e) - g w with hd
  by_contra hne
  have d0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hne
  have h := expand (-(g w + 1) / d)
  rw [div_mul_cancel₀ _ d0] at h
  have := hg (w + ((-(g w + 1) / d : ℝ) : ℂ) • e)
  linarith

lemma orth_smul {e x : H} (hx : ⟪e, x⟫ = 0) (c : ℂ) : ⟪e, c • x⟫ = 0 := by
  rw [inner_smul_right, hx, mul_zero]

/-! ### Homogeneous maps with quadratic statistics -/

/-- `Φ` preserves norms and every matrix element of `|Φ v⟩⟨Φ v|` is a quadratic form of `v`. -/
structure Quadratic (Φ : H → H) (F : H → H → H →L[ℂ] H) : Prop where
  norm : ∀ v, ‖Φ v‖ = ‖v‖
  form : ∀ x y v, ⟪x, Φ v⟫ * ⟪Φ v, y⟫ = ⟪v, F x y v⟫

namespace Quadratic
variable {Φ : H → H} {F : H → H → H →L[ℂ] H} (Q : Quadratic Φ F)
include Q

lemma diag (x v : H) : ⟪v, F x x v⟫ = ((‖⟪x, Φ v⟫‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Q.form, ← inner_conj_symm (Φ v) x, Complex.mul_conj']; push_cast; rfl

lemma add_null {x e : H} (h : ⟪x, Φ e⟫ = 0) (w : H) :
    ‖⟪x, Φ (w + e)⟫‖ ^ 2 = ‖⟪x, Φ w⟫‖ ^ 2 :=
  form_null (R := F x x) (g := fun v => ‖⟪x, Φ v⟫‖ ^ 2) (fun _ => by positivity) (Q.diag x)
    (by simp [h]) w

lemma scale (x v : H) (c : ℂ) : ‖⟪x, Φ (c • v)⟫‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪x, Φ v⟫‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← Q.diag]
  push_cast
  have := Q.diag x v
  push_cast at this
  rw [← this, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']

lemma le (e v : H) (he : ‖e‖ = 1) : ‖⟪Φ e, Φ v⟫‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have := norm_inner_le_norm (𝕜 := ℂ) (Φ e) (Φ v)
  rw [Q.norm, Q.norm, he, one_mul] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma self (e : H) (he : ‖e‖ = 1) : ‖⟪Φ e, Φ e⟫‖ ^ 2 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, Q.norm, he]; simp

/-- The defect `‖v‖² - |⟨Φ e, Φ v⟩|²` does not see the component of `v` along `e`. -/
lemma defect {e : H} (he : ‖e‖ = 1) (w : H) (a : ℂ) :
    ‖w + a • e‖ ^ 2 - ‖⟪Φ e, Φ (w + a • e)⟫‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪Φ e, Φ w⟫‖ ^ 2 := by
  refine form_null (R := 1 - F (Φ e) (Φ e)) (g := fun v => ‖v‖ ^ 2 - ‖⟪Φ e, Φ v⟫‖ ^ 2)
    (fun v => sub_nonneg.2 (Q.le e v he)) (fun v => ?_) ?_ w
  · rw [sub_apply, one_apply_eq_self, inner_sub_right, Q.diag, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  · simp only [Q.scale, Q.self e he, norm_smul, he]; ring

/-- Orthogonal states stay orthogonal or become equal up to phase. -/
lemma pair {e u : H} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (heu : ⟪e, u⟫ = 0) :
    ‖⟪Φ e, Φ u⟫‖ ^ 2 = 0 ∨ ‖⟪Φ e, Φ u⟫‖ ^ 2 = 1 := by
  set p := Φ e with hp
  set q := Φ u with hq
  set κ := ‖⟪p, q⟫‖ ^ 2 with hκ
  have pp : ⟪p, p⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hp, Q.norm, he]; simp
  have qq : ⟪q, q⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hq, Q.norm, hu]; simp
  set r := q - ⟪p, q⟫ • p with hr
  have rp : ⟪r, p⟫ = 0 := by
    rw [hr, inner_sub_left, inner_smul_left, pp, mul_one, inner_conj_symm, sub_self]
  have rq : ⟪r, q⟫ = ((1 - κ : ℝ) : ℂ) := by
    rw [hr, inner_sub_left, inner_smul_left, qq, Complex.conj_mul', hκ]; push_cast; rfl
  have ue : ⟪u, e⟫ = 0 := by rw [← inner_conj_symm, heu, map_zero]
  have key : ∀ a : ℂ, Complex.normSq (⟪u, F r p u⟫ + conj a * ⟪e, F r p u⟫ + a * ⟪u, F r p e⟫)
      = (1 - κ) ^ 2 * (κ + Complex.normSq a) := by
    intro a
    have f := Q.form r p (u + a • e)
    have f0 := Q.form r p e
    rw [← hp, rp, zero_mul] at f0
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, ← f0, mul_zero, add_zero] at f
    have n1 : ‖⟪r, Φ (u + a • e)⟫‖ ^ 2 = (1 - κ) ^ 2 := by
      have z : ⟪r, Φ (a • e)⟫ = 0 := by
        have := Q.scale r e a
        rw [← hp, rp, norm_zero, zero_pow two_ne_zero, mul_zero] at this
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      rw [Q.add_null z u, ← hq, rq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have n2 : ‖⟪p, Φ (u + a • e)⟫‖ ^ 2 = κ + Complex.normSq a := by
      have d := Q.defect he u a
      have pyth : ‖u + a • e‖ ^ 2 = 1 + Complex.normSq a := by
        have : ‖u + a • e‖ ^ 2 = ‖u‖ ^ 2 + ‖a • e‖ ^ 2 := by
          have := norm_add_sq (𝕜 := ℂ) u (a • e)
          rw [this, inner_smul_right, ue]; simp
        rw [this, hu, norm_smul, he, Complex.normSq_eq_norm_sq]; ring
      rw [pyth, ← hp, ← hq, hu, ← hκ] at d
      linarith
    have : Complex.normSq (⟪r, Φ (u + a • e)⟫ * ⟪Φ (u + a • e), p⟫)
        = (1 - κ) ^ 2 * (κ + Complex.normSq a) := by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        norm_inner_symm (Φ (u + a • e)) p, n1, n2]
    rw [← this, f]
  by_cases h : (1 - κ) ^ 2 = 0
  · right; have := pow_eq_zero_iff two_ne_zero |>.1 h; linarith
  · left; exact silent_alg key h

/-- Homogeneous form of `pair`. -/
lemma pair' {e w : H} (he : ‖e‖ = 1) (hw : ⟪e, w⟫ = 0) :
    ‖⟪Φ e, Φ w⟫‖ ^ 2 = 0 ∨ ‖⟪Φ e, Φ w⟫‖ ^ 2 = ‖w‖ ^ 2 := by
  by_cases h0 : w = 0
  · left
    have := Q.le e w he
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    rw [h0]; exact le_antisymm this (by positivity)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have e1 : w = ((‖w‖ : ℝ) : ℂ) • normalized w := by
    rw [normalized, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one,
      one_smul]
  have o : ⟪e, normalized w⟫ = 0 := by rw [normalized, inner_smul_right, hw, mul_zero]
  have s := Q.scale (Φ e) (normalized w) ((‖w‖ : ℝ) : ℂ)
  rw [← e1, Complex.norm_real, norm_norm] at s
  rcases Q.pair he (norm_normalized h0) o with h | h
  · left; rw [s, h, mul_zero]
  · right; rw [s, h, mul_one]

/-- For each state `e`: either `Φ` sends everything to `Φ e`, or the transition probabilities to `e`
are preserved. -/
lemma dichotomy {e : H} (he : ‖e‖ = 1) :
    (∀ v, ‖⟪Φ e, Φ v⟫‖ ^ 2 = ‖v‖ ^ 2) ∨ (∀ v, ‖⟪Φ e, Φ v⟫‖ ^ 2 = ‖⟪e, v⟫‖ ^ 2) := by
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have split : ∀ v, ⟪e, v - ⟪e, v⟫ • e⟫ = 0 := fun v => by
    rw [inner_sub_right, inner_smul_right, ee, mul_one, sub_self]
  have pyth : ∀ v, ‖v‖ ^ 2 = ‖v - ⟪e, v⟫ • e‖ ^ 2 + ‖⟪e, v⟫‖ ^ 2 := fun v => by
    have := norm_add_sq (𝕜 := ℂ) (v - ⟪e, v⟫ • e) (⟪e, v⟫ • e)
    rw [sub_add_cancel, inner_smul_right, ← inner_conj_symm (v - ⟪e, v⟫ • e) e, split,
      norm_smul, he] at this
    rw [this]; simp
  have red : ∀ v, ‖⟪Φ e, Φ v⟫‖ ^ 2
      = ‖⟪e, v⟫‖ ^ 2 + ‖⟪Φ e, Φ (v - ⟪e, v⟫ • e)⟫‖ ^ 2 := fun v => by
    have := Q.defect he (v - ⟪e, v⟫ • e) ⟪e, v⟫
    rw [sub_add_cancel] at this
    linarith [pyth v]
  by_cases h : ∃ w, ⟪e, w⟫ = 0 ∧ ‖⟪Φ e, Φ w⟫‖ ^ 2 ≠ 0
  · left
    obtain ⟨w, hw, hw0⟩ := h
    have hwn := (Q.pair' he hw).resolve_left hw0
    have all : ∀ u, ⟪e, u⟫ = 0 → ‖⟪Φ e, Φ u⟫‖ ^ 2 = ‖u‖ ^ 2 := by
      intro u hu
      rcases Q.pair' he hu with h0 | h0
      · have z : ⟪Φ e, Φ u⟫ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
        have z' : ⟪Φ e, Φ (-u)⟫ = 0 := by
          have := Q.scale (Φ e) u (-1)
          rw [neg_one_smul, h0, mul_zero] at this
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        have a1 := Q.add_null z w
        have a2 := Q.add_null z' w
        have b1 := (Q.pair' he (w := w + u) (by rw [inner_add_right, hw, hu, add_zero])).resolve_left
          (by rw [a1]; exact hw0)
        have b2 := (Q.pair' he (w := w + -u)
          (by rw [inner_add_right, inner_neg_right, hw, hu, neg_zero, add_zero])).resolve_left
          (by rw [a2]; exact hw0)
        have par := parallelogram_law_with_norm ℂ w u
        rw [← sub_eq_add_neg] at b2 a2
        have : ‖u‖ ^ 2 = 0 := by nlinarith
        rw [h0, this]
      · exact h0
    intro v
    rw [red, all _ (split v), pyth v]; ring
  · right
    push Not at h
    intro v
    rw [red, h _ (split v), add_zero]

/-! ### Construction of the isometry -/

/-- `q v = |Φ v⟩⟨Φ v| f₀`, a quadratic vector-valued function of `v`. -/
noncomputable def q (Φ : H → H) (e v : H) : H := ⟪Φ v, Φ e⟫ • Φ v
/-- Linear part of `x ↦ q (e + x)`. -/
noncomputable def lin (Φ : H → H) (e x : H) : H :=
  (1 / 4 : ℂ) • (q Φ e (e + x) - q Φ e (e - x)
    - Complex.I • (q Φ e (e + Complex.I • x) - q Φ e (e - Complex.I • x)))
/-- Antilinear part of `x ↦ q (e + x)`. -/
noncomputable def anti (Φ : H → H) (e x : H) : H :=
  (1 / 4 : ℂ) • (q Φ e (e + x) - q Φ e (e - x)
    + Complex.I • (q Φ e (e + Complex.I • x) - q Φ e (e - Complex.I • x)))

lemma inner_q (e y v : H) : ⟪y, q Φ e v⟫ = ⟪v, F y (Φ e) v⟫ := by
  rw [← Q.form, q, inner_smul_right, mul_comm]

lemma inner_lin (e y x : H) : ⟪y, lin Φ e x⟫ = ⟪e, F y (Φ e) x⟫ := by
  simp only [lin, inner_smul_right, inner_sub_right, Q.inner_q, map_add, map_sub, map_smul,
    inner_add_left, inner_add_right, inner_sub_left, inner_smul_left, Complex.conj_I]
  linear_combination (-1 / 2 * ⟪e, F y (Φ e) x⟫ + 1 / 2 * ⟪x, F y (Φ e) e⟫) * Complex.I_mul_I

lemma inner_anti (e y x : H) : ⟪y, anti Φ e x⟫ = ⟪x, F y (Φ e) e⟫ := by
  simp only [anti, inner_smul_right, inner_sub_right, inner_add_right, Q.inner_q, map_add, map_sub,
    map_smul, inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I]
  linear_combination (1 / 2 * ⟪e, F y (Φ e) x⟫ - 1 / 2 * ⟪x, F y (Φ e) e⟫) * Complex.I_mul_I

lemma lin_add (e x y : H) : lin Φ e (x + y) = lin Φ e x + lin Φ e y :=
  ext_inner_left ℂ fun z => by simp only [inner_add_right, Q.inner_lin, map_add]
lemma lin_smul (e : H) (c : ℂ) (x : H) : lin Φ e (c • x) = c • lin Φ e x :=
  ext_inner_left ℂ fun z => by simp only [inner_smul_right, Q.inner_lin, map_smul]
lemma anti_add (e x y : H) : anti Φ e (x + y) = anti Φ e x + anti Φ e y :=
  ext_inner_left ℂ fun z => by simp only [inner_add_right, Q.inner_anti, inner_add_left]
lemma anti_smul (e : H) (c : ℂ) (x : H) : anti Φ e (c • x) = conj c • anti Φ e x :=
  ext_inner_left ℂ fun z => by simp only [inner_smul_right, Q.inner_anti, inner_smul_left]

section ref
variable {e : H} (he : ‖e‖ = 1) (hP : ∀ v, ‖⟪Φ e, Φ v⟫‖ ^ 2 = ‖⟪e, v⟫‖ ^ 2)
include he

lemma q_self : q Φ e e = Φ e := by
  rw [q, inner_self_eq_norm_sq_to_K, Q.norm, he]; simp

lemma lin_self : lin Φ e e = Φ e :=
  ext_inner_left ℂ fun z => by rw [Q.inner_lin, ← Q.inner_q, Q.q_self he]
lemma anti_self : anti Φ e e = Φ e :=
  ext_inner_left ℂ fun z => by rw [Q.inner_anti, ← Q.inner_q, Q.q_self he]

include hP

omit Q he in
lemma q_orth {x : H} (hx : ⟪e, x⟫ = 0) : q Φ e x = 0 := by
  have h := hP x
  rw [hx, norm_zero, zero_pow two_ne_zero] at h
  have : ⟪Φ e, Φ x⟫ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [q, ← inner_conj_symm, this, map_zero, zero_smul]

lemma q_expand (t : ℂ) {x : H} (hx : ⟪e, x⟫ = 0) :
    q Φ e (t • e + x) = (conj t * t) • Φ e + conj t • lin Φ e x + t • anti Φ e x :=
  ext_inner_left ℂ fun z => by
    have h1 := Q.inner_q e z e
    rw [Q.q_self he] at h1
    have h2 := Q.inner_q e z x
    rw [q_orth hP hx, inner_zero_right] at h2
    simp only [Q.inner_q, inner_add_right, inner_smul_right, Q.inner_lin, Q.inner_anti, h1,
      map_add, map_smul, inner_add_left, inner_smul_left, ← h2]
    ring

lemma q_one {x : H} (hx : ⟪e, x⟫ = 0) : q Φ e (e + x) = Φ e + lin Φ e x + anti Φ e x := by
  have := Q.q_expand he hP 1 hx
  simpa using this

omit he in
lemma q_norm (v : H) : ‖q Φ e v‖ ^ 2 = ‖⟪e, v⟫‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [q, norm_smul, mul_pow, norm_inner_symm, hP, Q.norm]

lemma ref_orth {x : H} (hx : ⟪e, x⟫ = 0) :
    ⟪Φ e, lin Φ e x⟫ = 0 ∧ ⟪Φ e, anti Φ e x⟫ = 0 := by
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have ff : ⟪Φ e, Φ e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, Q.norm, he]; simp
  have key : ∀ y, ⟪e, y⟫ = 0 → ⟪Φ e, lin Φ e y⟫ + ⟪Φ e, anti Φ e y⟫ = 0 := by
    intro y hy
    have h1 : ⟪Φ e, q Φ e (e + y)⟫ = 1 := by
      rw [q, inner_smul_right, ← inner_conj_symm (Φ (e + y)), Complex.conj_mul']
      have := hP (e + y)
      rw [inner_add_right, hy, ee, add_zero, norm_one] at this
      norm_cast
      simpa using this
    rw [Q.q_one he hP hy, inner_add_right, inner_add_right, ff] at h1
    linear_combination h1
  have k1 := key x hx
  have k2 := key _ (orth_smul hx Complex.I)
  rw [Q.lin_smul, Q.anti_smul, inner_smul_right, inner_smul_right, Complex.conj_I] at k2
  have I0 := Complex.I_ne_zero
  have k3 : ⟪Φ e, lin Φ e x⟫ - ⟪Φ e, anti Φ e x⟫ = 0 :=
    mul_left_cancel₀ I0 (by rw [mul_zero]; linear_combination k2)
  constructor
  · linear_combination (k1 + k3) / 2
  · linear_combination (k1 - k3) / 2

lemma sum_norm {x : H} (hx : ⟪e, x⟫ = 0) : ‖lin Φ e x + anti Φ e x‖ ^ 2 = ‖x‖ ^ 2 := by
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have h := Q.q_norm hP (e + x)
  obtain ⟨o1, o2⟩ := Q.ref_orth he hP hx
  rw [Q.q_one he hP hx, inner_add_right, hx, ee, add_zero, norm_one, one_pow, one_mul, add_assoc,
    norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ) e x, inner_add_right, o1, o2, hx, Q.norm, he] at h
  simpa using h

lemma lin_anti_orth {x : H} (hx : ⟪e, x⟫ = 0) :
    ⟪lin Φ e x, anti Φ e x⟫ = 0 := by
  set a := lin Φ e x with ha
  set b := anti Φ e x with hb
  have key : ∀ c : ℂ, ‖c • a + conj c • b‖ ^ 2 = ‖c‖ ^ 2 * ‖x‖ ^ 2 := by
    intro c
    have := Q.sum_norm he hP (orth_smul hx c)
    rwa [Q.lin_smul, Q.anti_smul, norm_smul, mul_pow] at this
  have ex : ∀ c : ℂ, ‖c‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (conj c * conj c * ⟪a, b⟫).re
      = ‖c‖ ^ 2 * ‖x‖ ^ 2 := by
    intro c
    rw [← key c, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, norm_smul, norm_smul,
      RCLike.norm_conj, ← mul_assoc]
    simp only [RCLike.re_to_complex]; ring
  have e1 := ex 1
  have e2 := ex Complex.I
  have e3 := ex (1 + Complex.I)
  have n3 : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  rw [n3] at e3
  simp only [map_one, map_add, Complex.conj_I, norm_one, Complex.norm_I, one_pow, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at e1 e2 e3
  apply Complex.ext
  · rw [Complex.zero_re]; linarith
  · rw [Complex.zero_im]; linarith

/-- For each `x ⊥ e` one of the two parts vanishes. -/
lemma lin_or_anti {x : H} (hx : ⟪e, x⟫ = 0) : lin Φ e x = 0 ∨ anti Φ e x = 0 := by
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  set a := lin Φ e x with ha
  set b := anti Φ e x with hb
  have ab := Q.lin_anti_orth he hP hx
  obtain ⟨o1, o2⟩ := Q.ref_orth he hP hx
  rw [← ha] at o1
  rw [← hb] at o2
  rw [← ha, ← hb] at ab
  have ba : ⟪b, a⟫ = 0 := by rw [← inner_conj_symm, ab, map_zero]
  have o1' : ⟪a, Φ e⟫ = 0 := by rw [← inner_conj_symm, o1, map_zero]
  have key : ∀ c : ℂ, ‖c‖ = 1 → c * c * (⟪a, a⟫ * ⟪b, b⟫)
      = ⟪e + c • x, F a b (e + c • x)⟫ := by
    intro c hc
    have hy := orth_smul hx c
    have h1 : q Φ e (e + c • x) = Φ e + c • a + conj c • b := by
      rw [Q.q_one he hP hy, Q.lin_smul, Q.anti_smul]
    have hs : conj ⟪Φ (e + c • x), Φ e⟫ * ⟪Φ (e + c • x), Φ e⟫ = 1 := by
      rw [Complex.conj_mul', norm_inner_symm]
      have := hP (e + c • x)
      rw [inner_add_right, hy, ee, add_zero, norm_one] at this
      norm_cast; simpa using this
    have h2 : ⟪a, q Φ e (e + c • x)⟫ * ⟪q Φ e (e + c • x), b⟫
        = ⟪a, Φ (e + c • x)⟫ * ⟪Φ (e + c • x), b⟫ := by
      rw [q, inner_smul_right, inner_smul_left]
      linear_combination (⟪a, Φ (e + c • x)⟫ * ⟪Φ (e + c • x), b⟫) * hs
    rw [← Q.form, ← h2, h1]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, o1', o2, ab,
      Complex.conj_conj]
    ring
  have k1 := key 1 (by simp)
  have k2 := key (-1) (by simp)
  have k3 := key Complex.I (by simp)
  have k4 := key (-Complex.I) (by simp)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_neg, map_one, Complex.conj_I] at k1 k2 k3 k4
  have I2 := Complex.I_mul_I
  have z : ⟪a, a⟫ * ⟪b, b⟫ = 0 := by
    linear_combination (k1 + k2 - k3 - k4) / 4
      + ((⟪a, a⟫ * ⟪b, b⟫) / 2 + ⟪x, F a b x⟫ / 2) * I2
  rcases mul_eq_zero.1 z with h | h
  · left; exact inner_self_eq_zero.1 h
  · right; exact inner_self_eq_zero.1 h

/-- The same part vanishes for all `x ⊥ e`. -/
lemma lin_or_anti_all : (∀ x, ⟪e, x⟫ = 0 → anti Φ e x = 0) ∨ (∀ x, ⟪e, x⟫ = 0 → lin Φ e x = 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
  have h1 := (Q.lin_or_anti he hP hx).resolve_right hx'
  have h2 := (Q.lin_or_anti he hP hy).resolve_left hy'
  rcases Q.lin_or_anti he hP (x := x + y) (by rw [inner_add_right, hx, hy, add_zero]) with h | h
  · rw [Q.lin_add, h1, zero_add] at h; exact hy' h
  · rw [Q.anti_add, h2, add_zero] at h; exact hx' h

/-- If `q` is everywhere proportional to an additive norm-preserving map `U`, then so is `Φ`. -/
lemma eq_up_to_phase (U : H → H) (hU : ∀ v, ‖U v‖ = ‖v‖) (ha : ∀ x y, U (x + y) = U x + U y)
    (hq : ∀ v, ∃ s : ℂ, q Φ e v = s • U v) (v : H) : ∃ c : ℂ, ‖c‖ = 1 ∧ Φ v = c • U v := by
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  have phase : ∀ {v : H} {r : ℂ}, v ≠ 0 → Φ v = r • U v → ‖r‖ = 1 := by
    intro v r hv h
    have := congrArg (fun z : H => ‖z‖) h
    simp only [norm_smul, Q.norm, hU] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (by rw [one_mul]; exact this.symm)
  have gen : ∀ w, ⟪e, w⟫ ≠ 0 → ∀ y, ‖⟪y, Φ w⟫‖ ^ 2 = ‖⟪y, U w⟫‖ ^ 2 := by
    intro w hw y
    have w0 : w ≠ 0 := fun h => hw (by rw [h, inner_zero_right])
    obtain ⟨s, hs⟩ := hq w
    have c0 : ⟪Φ w, Φ e⟫ ≠ 0 := by
      intro h
      have := hP w
      rw [norm_inner_symm, h, norm_zero, zero_pow two_ne_zero] at this
      exact hw (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this.symm))
    have : Φ w = (⟪Φ w, Φ e⟫⁻¹ * s) • U w := by
      rw [mul_smul, ← hs, q, smul_smul, inv_mul_cancel₀ c0, one_smul]
    have n := phase w0 this
    rw [this, inner_smul_right, norm_mul, n, one_mul]
  have all : ∀ y, ‖⟪y, Φ v⟫‖ ^ 2 = ‖⟪y, U v⟫‖ ^ 2 := by
    intro y
    by_cases hv : ⟪e, v⟫ = 0
    · have hsub : U (e - v) = U e - U v := by
        rw [eq_sub_iff_add_eq, ← ha, sub_add_cancel]
      have g1 := gen (e + v) (by rw [inner_add_right, hv, ee]; simp) y
      have g2 := gen (e - v) (by rw [inner_sub_right, hv, ee]; simp) y
      have g3 := gen e (by rw [ee]; simp) y
      have par : ‖⟪y, Φ (e + v)⟫‖ ^ 2 + ‖⟪y, Φ (e - v)⟫‖ ^ 2
          = 2 * ‖⟪y, Φ e⟫‖ ^ 2 + 2 * ‖⟪y, Φ v⟫‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_add, Complex.ofReal_add, ← Q.diag, ← Q.diag]
        have d1 := Q.diag y e
        have d2 := Q.diag y v
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        push_cast at d1 d2 ⊢
        linear_combination 2 * d1 + 2 * d2
      have par' := parallelogram_law_with_norm ℂ ⟪y, U e⟫ ⟪y, U v⟫
      rw [g1, g2, g3, ha, hsub, inner_add_right, inner_sub_right] at par
      nlinarith
    · exact gen v hv y
  by_cases v0 : v = 0
  · refine ⟨1, norm_one, ?_⟩
    have a : Φ v = 0 := norm_eq_zero.1 (by rw [Q.norm, v0, norm_zero])
    have b : U v = 0 := norm_eq_zero.1 (by rw [hU, v0, norm_zero])
    rw [a, b, smul_zero]
  · have u0 : U v ≠ 0 := norm_ne_zero_iff.1 (by rw [hU]; exact norm_ne_zero_iff.2 v0)
    have p0 : Φ v ≠ 0 := norm_ne_zero_iff.1 (by rw [Q.norm]; exact norm_ne_zero_iff.2 v0)
    have h := all (U v)
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ‖⟪U v, Φ v⟫‖ = ‖U v‖ * ‖Φ v‖ := by
      have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
      rw [this, Q.norm, hU]; simp [sq]
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff u0 p0).1 h'
    exact ⟨r, phase v0 hr, hr⟩

end ref

/-- **Structure of norm-preserving maps with quadratic statistics.** -/
theorem structure_thm : (∃ f, ∀ v, ∃ c : ℂ, Φ v = c • f) ∨
    (∃ U : H →ₗᵢ[ℂ] H, ∀ v, ∃ c : ℂ, ‖c‖ = 1 ∧ Φ v = c • U v) ∨
    (∃ U : H →ₛₗᵢ[starRingEnd ℂ] H, ∀ v, ∃ c : ℂ, ‖c‖ = 1 ∧ Φ v = c • U v) := by
  rcases subsingleton_or_nontrivial H with hs | hs
  · exact Or.inl ⟨0, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  obtain ⟨e, he⟩ : ∃ e : H, ‖e‖ = 1 := ⟨normalized w, norm_normalized hw⟩
  have ee : ⟪e, e⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  rcases Q.dichotomy he with hc | hP
  · left
    refine ⟨Φ e, fun v => ?_⟩
    by_cases v0 : v = 0
    · exact ⟨0, by rw [zero_smul]; exact norm_eq_zero.1 (by rw [Q.norm, v0, norm_zero])⟩
    have e0 : Φ e ≠ 0 := norm_ne_zero_iff.1 (by rw [Q.norm, he]; exact one_ne_zero)
    have p0 : Φ v ≠ 0 := norm_ne_zero_iff.1 (by rw [Q.norm]; exact norm_ne_zero_iff.2 v0)
    have h' : ‖⟪Φ e, Φ v⟫‖ = ‖Φ e‖ * ‖Φ v‖ := by
      rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hc v), Q.norm, Q.norm, he, one_mul]
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff e0 p0).1 h'
    exact ⟨r, hr⟩
  right
  have dec : ∀ v, v = ⟪e, v⟫ • e + (v - ⟪e, v⟫ • e) := fun v => by abel
  have orth : ∀ v, ⟪e, v - ⟪e, v⟫ • e⟫ = 0 := fun v => by
    rw [inner_sub_right, inner_smul_right, ee, mul_one, sub_self]
  have norm_dec : ∀ {f : H} (t : ℂ) {y : H}, ‖f‖ = 1 → ⟪f, y⟫ = 0 →
      ‖t • f + y‖ ^ 2 = ‖t‖ ^ 2 + ‖y‖ ^ 2 := by
    intro f t y hf hy
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hy, norm_smul, hf]; simp
  have fn : ‖Φ e‖ = 1 := by rw [Q.norm, he]
  rcases Q.lin_or_anti_all he hP with h | h
  · left
    have dl : ∀ v, lin Φ e v = ⟪e, v⟫ • Φ e + lin Φ e (v - ⟪e, v⟫ • e) := fun v => by
      conv_lhs => rw [dec v, Q.lin_add, Q.lin_smul, Q.lin_self he]
    have hn : ∀ v, ‖lin Φ e v‖ = ‖v‖ := fun v => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have s := Q.sum_norm he hP (orth v)
      rw [h _ (orth v), add_zero] at s
      rw [dl v, norm_dec _ fn (Q.ref_orth he hP (orth v)).1, s, ← norm_dec _ he (orth v), ← dec v]
    let U : H →ₗᵢ[ℂ] H :=
      { toFun := lin Φ e
        map_add' := Q.lin_add e
        map_smul' := fun c x => Q.lin_smul e c x
        norm_map' := hn }
    refine ⟨U, Q.eq_up_to_phase he hP (lin Φ e) hn (Q.lin_add e) fun v => ⟨conj ⟪e, v⟫, ?_⟩⟩
    have := Q.q_expand he hP ⟪e, v⟫ (orth v)
    rw [← dec v, h _ (orth v), smul_zero, add_zero] at this
    rw [this, dl v, smul_add, smul_smul]
  · right
    have dl : ∀ v, anti Φ e v = conj ⟪e, v⟫ • Φ e + anti Φ e (v - ⟪e, v⟫ • e) := fun v => by
      conv_lhs => rw [dec v, Q.anti_add, Q.anti_smul, Q.anti_self he]
    have hn : ∀ v, ‖anti Φ e v‖ = ‖v‖ := fun v => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have s := Q.sum_norm he hP (orth v)
      rw [h _ (orth v), zero_add] at s
      rw [dl v, norm_dec _ fn (Q.ref_orth he hP (orth v)).2, s, RCLike.norm_conj,
        ← norm_dec _ he (orth v), ← dec v]
    let U : H →ₛₗᵢ[starRingEnd ℂ] H :=
      { toFun := anti Φ e
        map_add' := Q.anti_add e
        map_smul' := fun c x => Q.anti_smul e c x
        norm_map' := hn }
    refine ⟨U, Q.eq_up_to_phase he hP (anti Φ e) hn (Q.anti_add e) fun v => ⟨⟪e, v⟫, ?_⟩⟩
    have := Q.q_expand he hP ⟪e, v⟫ (orth v)
    rw [← dec v, h _ (orth v), smul_zero, add_zero] at this
    rw [this, dl v, smul_add, smul_smul, mul_comm]

end Quadratic

/-! ### From devices to the structure theorem -/

/-- Homogeneous extension of a map of unit vectors. -/
noncomputable def homog (φ : H → H) (v : H) : H := ((‖v‖ : ℝ) : ℂ) • φ (normalized v)

lemma homog_unit (φ : H → H) {ψ : H} (h : ‖ψ‖ = 1) : homog φ ψ = φ ψ := by
  simp [homog, normalized, h]

lemma proj_isSelfAdjoint [CompleteSpace H] (e : H) : IsSelfAdjoint (proj e) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [proj, inner_smul_left, inner_smul_right, mul_comm]

lemma proj_effect [CompleteSpace H] {e : H} (he : ‖e‖ = 1) : 0 ≤ proj e ∧ proj e ≤ 1 := by
  refine ⟨nonneg_of_born (proj_isSelfAdjoint e) fun ψ _ => by rw [born_proj]; positivity, ?_⟩
  rw [ContinuousLinearMap.le_def, ← ContinuousLinearMap.nonneg_iff_isPositive]
  refine nonneg_of_born ((IsSelfAdjoint.one _).sub (proj_isSelfAdjoint e)) fun ψ hψ => ?_
  rw [born_sub, born_one, born_proj, hψ]
  have := norm_inner_le_norm (𝕜 := ℂ) e ψ
  rw [he, hψ, one_mul] at this
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  linarith

lemma inner_eq_born [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) (v : H) :
    ⟪v, A v⟫ = (born A v : ℂ) := by
  have h : IsSelfAdjoint A := ((ContinuousLinearMap.nonneg_iff_isPositive A).1 hA).isSelfAdjoint
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 h
  have hs' : ⟪A v, v⟫ = ⟪v, A v⟫ := hs v v
  have : conj ⟪v, A v⟫ = ⟪v, A v⟫ := by rw [inner_conj_symm, hs']
  exact (Complex.conj_eq_iff_re.1 this).symm

/-- If all later statistics of `φ` are Born statistics, the homogeneous extension is quadratic. -/
lemma exists_quadratic [CompleteSpace H] (φ : H → H) (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1)
    (hS : ∀ M : H →L[ℂ] H, 0 ≤ M → M ≤ 1 →
      ∃ F : H →L[ℂ] H, 0 ≤ F ∧ F ≤ 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → born M (φ ψ) = born F ψ) :
    ∃ F, Quadratic (homog φ) F := by
  have hn : ∀ v, ‖homog φ v‖ = ‖v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [homog, hv]
    · rw [homog, norm_smul, hφ _ (norm_normalized hv), Complex.norm_real, norm_norm, mul_one]
  have back : ∀ v : H, ((‖v‖ : ℝ) : ℂ) • normalized v = v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · rw [normalized, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
        Complex.ofReal_one, one_smul]
  have diag : ∀ z, ∃ R : H →L[ℂ] H, ∀ v, ⟪z, homog φ v⟫ * ⟪homog φ v, z⟫ = ⟪v, R v⟫ := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, fun v => by simp [hz]⟩
    obtain ⟨a0, a1⟩ := proj_effect (norm_normalized hz)
    obtain ⟨F, F0, -, hF⟩ := hS _ a0 a1
    have main : ∀ v, ‖⟪normalized z, homog φ v⟫‖ ^ 2 = born F v := by
      intro v
      by_cases hv : v = 0
      · simp [hv, homog, born]
      · rw [← born_proj, homog, born_scale, hF _ (norm_normalized hv), ← born_scale, back]
    refine ⟨((‖z‖ ^ 2 : ℝ) : ℂ) • F, fun v => ?_⟩
    rw [smul_apply, inner_smul_right, inner_eq_born F0, ← main, ← inner_conj_symm (homog φ v) z,
      Complex.mul_conj', ← Complex.ofReal_mul, ← mul_pow]
    nth_rewrite 1 [← back z]
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_norm]
    push_cast; rfl
  choose R hR using diag
  refine ⟨fun x y => (1 / 4 : ℂ) • (R (x + y) - R (x - y)
    - Complex.I • (R (x + Complex.I • y) - R (x - Complex.I • y))), hn, fun x y v => ?_⟩
  simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right, ← hR, inner_add_left,
    inner_add_right, inner_sub_left, inner_smul_left, Complex.conj_I]
  linear_combination (1 / 2 * (⟪x, homog φ v⟫ * ⟪homog φ v, y⟫)
    - 1 / 2 * (⟪y, homog φ v⟫ * ⟪homog φ v, x⟫)) * Complex.I_mul_I

/-- A device with Born statistics of any operator is silent. -/
lemma signal_zero_of_born (f : H → ℝ) (F : H →L[ℂ] H)
    (h : ∀ ψ : H, ‖ψ‖ = 1 → f ψ = born F ψ) (π : Protocol H) : π.signal f = 0 := by
  obtain ⟨P, hP, hPf⟩ := exists_ensemble (fun k => collapse (π.b₀ k) π.Ψ)
    (by rw [sum_norm_collapse, π.norm_one, one_pow])
  obtain ⟨Q, hQ, hQf⟩ := exists_ensemble (fun k => collapse (π.b₁ k) π.Ψ)
    (by rw [sum_norm_collapse, π.norm_one, one_pow])
  have e := avg_born_eq F P Q (by rw [hP, hQ]; exact density_indep _ _ _)
  have c : ∀ R : Ensemble (PureState H), R.avg (fun ψ => f ψ) = R.avg (fun ψ => born F ψ) :=
    fun R => congrArg R.avg (funext fun ψ => h ψ ψ.2)
  rw [← c, ← c, hPf, hQf] at e
  exact sub_eq_zero.2 e

/-- Pull-back of an operator along an antilinear isometry. -/
lemma exists_anti_pullback [CompleteSpace H] (U : H →ₛₗᵢ[starRingEnd ℂ] H) (M : H →L[ℂ] H) :
    ∃ F : H →L[ℂ] H, ∀ v, born F v = born M (U v) := by
  let B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := fun v =>
        { toFun := fun w => ⟪M (U w), U v⟫
          map_add' := fun a b => by simp [inner_add_left]
          map_smul' := fun c a => by
            rw [map_smulₛₗ, map_smul, inner_smul_left, Complex.conj_conj]; rfl }
      map_add' := fun a b => by ext w; simp [inner_add_right]
      map_smul' := fun c a => by
        ext w
        change ⟪M (U w), U (c • a)⟫ = conj c • ⟪M (U w), U a⟫
        rw [map_smulₛₗ, inner_smul_right]; rfl }
  let B' : H →L⋆[ℂ] H →L[ℂ] ℂ := B.mkContinuous₂ ‖M‖ fun v w => by
    change ‖⟪M (U w), U v⟫‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖M (U w)‖ ≤ ‖M‖ * ‖w‖ := by
      have := M.le_opNorm (U w)
      rwa [U.norm_map] at this
    rw [U.norm_map]
    nlinarith [norm_nonneg v]
  refine ⟨continuousLinearMapOfBilin B', fun v => ?_⟩
  unfold born
  rw [← inner_conj_symm v, Complex.conj_re, continuousLinearMapOfBilin_apply]
  change (⟪M (U v), U v⟫).re = _
  rw [← inner_conj_symm, Complex.conj_re]

/-- **Structure of evolutions that never signal.**  Let `φ` map unit vectors of a complex Hilbert
space to unit vectors; nothing else (linearity, continuity, dimension) is assumed.  No protocol
signals, whatever effect is measured after `φ`, **iff** up to a state-dependent phase `φ` is
constant, or a linear isometry, or an antilinear isometry. -/
theorem silent_structure [CompleteSpace H] (φ : H → H) (hφ : ∀ ψ : H, ‖ψ‖ = 1 → ‖φ ψ‖ = 1) :
    (∀ M : H →L[ℂ] H, 0 ≤ M → M ≤ 1 → ∀ π : Protocol H, π.signal (fun ψ => born M (φ ψ)) = 0) ↔
      (∃ f, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • f) ∨
      (∃ U : H →ₗᵢ[ℂ] H, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • U ψ) ∨
      (∃ U : H →ₛₗᵢ[starRingEnd ℂ] H, ∀ ψ : H, ‖ψ‖ = 1 → ∃ c : ℂ, ‖c‖ = 1 ∧ φ ψ = c • U ψ) := by
  constructor
  · intro h
    obtain ⟨F, Q⟩ := exists_quadratic φ hφ ((evolution_silent_iff_born φ hφ).1 h)
    rcases Q.structure_thm with ⟨f, hf⟩ | ⟨U, hU⟩ | ⟨U, hU⟩
    · left
      refine ⟨normalized f, fun ψ hψ => ?_⟩
      obtain ⟨c, hc⟩ := hf ψ
      rw [homog_unit φ hψ] at hc
      have n := congrArg (fun z : H => ‖z‖) hc
      simp only [hφ ψ hψ, norm_smul] at n
      have f0 : ‖f‖ ≠ 0 := fun h => by rw [h, mul_zero] at n; exact one_ne_zero n
      refine ⟨c * ((‖f‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, norm_norm]; exact n.symm
      · rw [hc, normalized, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ f0,
          Complex.ofReal_one, mul_one]
    · exact Or.inr (Or.inl ⟨U, fun ψ hψ => by rw [← homog_unit φ hψ]; exact hU ψ⟩)
    · exact Or.inr (Or.inr ⟨U, fun ψ hψ => by rw [← homog_unit φ hψ]; exact hU ψ⟩)
  · rintro (⟨f, hf⟩ | ⟨U, hU⟩ | ⟨U, hU⟩) M - - π
    · refine signal_zero_of_born _ ((born M f : ℝ) • (1 : H →L[ℂ] H)) (fun ψ hψ => ?_) π
      obtain ⟨c, hc, e⟩ := hf ψ hψ
      simp only [e, born_scale, hc, born_smul, born_one, hψ]; ring
    · refine signal_zero_of_born _ ((ContinuousLinearMap.adjoint U.toContinuousLinearMap).comp
        (M.comp U.toContinuousLinearMap)) (fun ψ hψ => ?_) π
      obtain ⟨c, hc, e⟩ := hU ψ hψ
      simp only [e, born_scale, hc, one_pow, one_mul]
      simp only [born, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    · obtain ⟨F, hF⟩ := exists_anti_pullback U M
      refine signal_zero_of_born _ F (fun ψ hψ => ?_) π
      obtain ⟨c, hc, e⟩ := hU ψ hψ
      simp only [e, born_scale, hc, one_pow, one_mul, hF]

end SignalBoundary
