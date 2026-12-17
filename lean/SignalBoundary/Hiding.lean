import SignalBoundary.Boundary

/-! # Multi-outcome devices: nonlinearity can hide from every signalling test

For two-outcome devices the signal is exactly twice the nonlinearity (`exact_boundary`).  Here we
show that for devices with many outcomes no dimension-free estimate of this kind exists: the
logarithmic nonlinearity `φ ↦ φ log|φ|` read out in an unbiased basis has nonlinearity larger than
its signal by a factor growing like the logarithm of the dimension. -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate

/-- Two real Hadamard bases that are unbiased to each other (real MUB triple with the standard
basis): `H`, `H·diag d`. -/
structure HadamardPair (G : Type*) [Fintype G] [DecidableEq G] where
  H : G → G → ℝ
  d : G → ℝ
  q : ℝ
  q_pos : 0 < q
  q_sq : q ^ 2 = Fintype.card G
  H_val : ∀ k t, H k t = 1 ∨ H k t = -1
  d_val : ∀ t, d t = 1 ∨ d t = -1
  row : ∀ k j, ∑ t, H k t * H j t = if k = j then (Fintype.card G : ℝ) else 0
  col : ∀ t u, ∑ k, H k t * H k u = if t = u then (Fintype.card G : ℝ) else 0
  flat : ∀ v k, |∑ t, H k t * (d t * H v t)| = q

/-! ### Elementary inequalities -/

lemma mul_log_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * b * (Real.log b - Real.log a)| ≤ a ^ 2 + b ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp; positivity
  rcases hb.eq_or_lt with rfl | hb
  · simp; positivity
  have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb.ne' ha.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div ha.ne' hb.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have hab : 0 < a * b := by positivity
  have e1 : a * b * (b / a - 1) = b ^ 2 - a * b := by field_simp
  have e2 : a * b * (a / b - 1) = a ^ 2 - a * b := by field_simp
  have k1 := mul_le_mul_of_nonneg_left h1 hab.le
  have k2 := mul_le_mul_of_nonneg_left h2 hab.le
  rw [e1] at k1; rw [e2] at k2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

lemma abs_mul_log_le_one {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) : a * |Real.log a| ≤ 1 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h2 := Real.one_sub_inv_le_log_of_pos ha
  rw [abs_of_nonpos (Real.log_nonpos ha.le h1)]
  have : a * (1 - a⁻¹) = a - 1 := by field_simp
  nlinarith

section device

variable {G : Type*} [Fintype G] [DecidableEq G] (S : HadamardPair G)

/-- The system: one reference mode `none` and `n = |G|` modes `some k`. -/
abbrev Sys (G : Type*) := EuclideanSpace ℂ (Option G)

/-- Number of modes. -/
local notation "N" => (Fintype.card G : ℝ)

omit [DecidableEq G] in
lemma norm_sq_sys (ψ : Sys G) : ‖ψ‖ ^ 2 = ‖ψ none‖ ^ 2 + ∑ k, ‖ψ (some k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]

namespace HadamardPair

include S in
lemma N_pos : 0 < N := by rw [← S.q_sq]; exact pow_pos S.q_pos 2

/-- Hadamard transform of a sign pattern. -/
noncomputable def hat (s : G → ℝ) (k : G) : ℝ := (∑ t, S.H k t * s t) / N

/-- The nonlinear response: log-nonlinearity on the modes, read out in the Hadamard basis,
interfering with the reference mode. -/
noncomputable def g (t : G) (ψ : Sys G) : ℝ :=
  (conj (ψ none) * ∑ k, ((S.H k t / N : ℝ) : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))).re

lemma sum_g (s : G → ℝ) (ψ : Sys G) : ∑ t, s t * S.g t ψ =
    (conj (ψ none) * ∑ k, (S.hat s k : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))).re := by
  have : ∀ t, s t * S.g t ψ = (conj (ψ none) * ∑ k, ((S.H k t * s t / N : ℝ) : ℂ) *
      (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))).re := by
    intro t
    rw [g, ← Complex.re_ofReal_mul, mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  simp only [this]
  rw [← Complex.re_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, hat, Finset.sum_div]
  push_cast; rfl

/-- Parseval for sign patterns. -/
lemma parseval {s : G → ℝ} (hs : ∀ t, s t = 1 ∨ s t = -1) : ∑ k, S.hat s k ^ 2 = 1 := by
  have hN := S.N_pos
  have e : ∀ k, S.hat s k ^ 2 = (∑ t, ∑ u, s t * s u * (S.H k t * S.H k u)) / N ^ 2 := by
    intro k
    rw [hat, div_pow, sq (∑ t, _), Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
  simp only [e]
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity), Finset.sum_comm]
  have : ∀ t, ∑ k, ∑ u, s t * s u * (S.H k t * S.H k u) = N := by
    intro t
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, S.col, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rcases hs t with h | h <;> rw [h] <;> ring
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma abs_g_le (t : G) {ψ : Sys G} (hψ : ‖ψ‖ = 1) : |S.g t ψ| ≤ 1 := by
  have hN := S.N_pos
  have hn := norm_sq_sys ψ
  rw [hψ, one_pow] at hn
  have h0 : ‖ψ none‖ ≤ 1 := by
    have : 0 ≤ ∑ k, ‖ψ (some k)‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (ψ none)]
  have hk : ∀ k, ‖ψ (some k)‖ ≤ 1 := by
    intro k
    have := Finset.single_le_sum (f := fun k => ‖ψ (some k)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ k)
    simp only at this
    nlinarith [norm_nonneg (ψ (some k)), sq_nonneg ‖ψ none‖]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  have h1 : ‖∑ k, ((S.H k t / N : ℝ) : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.univ, ‖((S.H k t / N : ℝ) : ℂ) *
        (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))‖ ≤ 1 / N := by
      intro k _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_of_pos hN]
      have a1 : |S.H k t| = 1 := by rcases S.H_val k t with h | h <;> rw [h] <;> simp
      rw [a1]
      exact mul_le_of_le_one_right (by positivity) (abs_mul_log_le_one (norm_nonneg _) (hk k))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN.ne']
  exact mul_le_one₀ h0 (norm_nonneg _) h1

/-- The observable that shadows the nonlinear device for the sign pattern `s`. -/
noncomputable def shadowVec (s : G → ℝ) : Sys G :=
  WithLp.toLp 2 fun o => Option.elim o 0 fun k => ((S.hat s k * Real.log |S.hat s k| : ℝ) : ℂ)

noncomputable def shadow (s : G → ℝ) : Sys G →L[ℂ] Sys G :=
  (1 / 2 : ℝ) • (rankOne ℂ (EuclideanSpace.single none 1) (S.shadowVec s)
    + rankOne ℂ (S.shadowVec s) (EuclideanSpace.single none 1))

lemma shadow_sa (s : G → ℝ) : IsSelfAdjoint (S.shadow s) := by
  refine (IsSelfAdjoint.all _).smul ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, add_apply, rankOne_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma born_shadow (s : G → ℝ) (ψ : Sys G) : born (S.shadow s) ψ =
    (conj (ψ none) * ∑ k, (S.hat s k : ℂ) * (ψ (some k) * (Real.log |S.hat s k| : ℂ))).re := by
  have h1 : inner ℂ (S.shadowVec s) ψ
      = ∑ k, (S.hat s k : ℂ) * (ψ (some k) * (Real.log |S.hat s k| : ℂ)) := by
    rw [PiLp.inner_apply, Fintype.sum_option]
    simp only [shadowVec, Option.elim, RCLike.inner_apply, map_zero, mul_zero, zero_add,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have h2 : inner ℂ ψ (EuclideanSpace.single none (1 : ℂ)) = conj (ψ none) := by
    rw [EuclideanSpace.inner_single_right, one_mul]
  rw [shadow, born_smul, born_add]
  have a : born (rankOne ℂ (EuclideanSpace.single none (1 : ℂ)) (S.shadowVec s)) ψ
      = (conj (ψ none) * inner ℂ (S.shadowVec s) ψ).re := by
    rw [born, rankOne_apply, inner_smul_right, h2, mul_comm]
  have b : born (rankOne ℂ (S.shadowVec s) (EuclideanSpace.single none (1 : ℂ))) ψ
      = (conj (ψ none) * inner ℂ (S.shadowVec s) ψ).re := by
    rw [born, rankOne_apply, inner_smul_right, ← inner_conj_symm ψ, ← inner_conj_symm _ ψ, h2,
      ← Complex.conj_re]
    simp
  rw [a, b, h1]; ring

/-- For each sign pattern the device is uniformly close to an observable. -/
lemma near_shadow {s : G → ℝ} (hs : ∀ t, s t = 1 ∨ s t = -1) {ψ : Sys G} (hψ : ‖ψ‖ = 1) :
    |∑ t, s t * S.g t ψ - born (S.shadow s) ψ| ≤ 2 := by
  have hn := norm_sq_sys ψ
  rw [hψ, one_pow] at hn
  have h0 : ‖ψ none‖ ≤ 1 := by
    have : 0 ≤ ∑ k, ‖ψ (some k)‖ ^ 2 := by positivity
    nlinarith [norm_nonneg (ψ none)]
  rw [S.sum_g, born_shadow, ← Complex.sub_re, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  have h1 : ‖∑ k, ((S.hat s k : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))
      - (S.hat s k : ℂ) * (ψ (some k) * (Real.log |S.hat s k| : ℂ)))‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.univ, ‖(S.hat s k : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))
        - (S.hat s k : ℂ) * (ψ (some k) * (Real.log |S.hat s k| : ℂ))‖
        ≤ S.hat s k ^ 2 + ‖ψ (some k)‖ ^ 2 := by
      intro k _
      have e : (S.hat s k : ℂ) * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))
          - (S.hat s k : ℂ) * (ψ (some k) * (Real.log |S.hat s k| : ℂ))
          = (S.hat s k : ℂ) * ψ (some k) *
            ((Real.log ‖ψ (some k)‖ - Real.log |S.hat s k| : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have := mul_log_bound (abs_nonneg (S.hat s k)) (norm_nonneg (ψ (some k)))
      rwa [abs_mul, abs_mul, abs_abs, abs_norm, sq_abs] at this
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, S.parseval hs]
    nlinarith [sq_nonneg ‖ψ none‖]
  calc ‖ψ none‖ * _ ≤ 1 * 2 := mul_le_mul h0 h1 (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

/-! ### The probability device -/

/-- Outcome `(t, true)` / `(t, false)` has probability `(1 ± g_t)/(2n)`. -/
noncomputable def device (x : G × Bool) (ψ : Sys G) : ℝ :=
  1 / (2 * N) + (if x.2 then 1 else -1) / (2 * N) * S.g x.1 ψ

lemma device_nonneg (x : G × Bool) {ψ : Sys G} (hψ : ‖ψ‖ = 1) : 0 ≤ S.device x ψ := by
  have hN := S.N_pos
  have h := abs_le.1 (S.abs_g_le x.1 hψ)
  have : S.device x ψ = (1 + (if x.2 then 1 else -1) * S.g x.1 ψ) / (2 * N) := by
    unfold device; ring
  rw [this]
  apply div_nonneg _ (by positivity)
  split_ifs <;> linarith [h.1, h.2]

lemma device_sum (ψ : Sys G) : ∑ x, S.device x ψ = 1 := by
  have hN := S.N_pos
  rw [Fintype.sum_prod_type]
  have : ∀ t, ∑ σ : Bool, S.device (t, σ) ψ = 1 / N := by
    intro t
    simp only [device, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    field_simp; ring
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end HadamardPair

end device

/-! ### Signals of affine combinations -/

section signal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma aliceProb_affine (a b : ℝ) (f : H → ℝ) (π : Protocol H)
    (c : OrthonormalBasis (Fin π.n) ℂ (EuclideanSpace ℂ (Fin π.n))) :
    aliceProb (fun ψ => a + b * f ψ) π.Ψ c = a + b * aliceProb f π.Ψ c := by
  unfold aliceProb
  have h := sum_norm_collapse c π.Ψ
  rw [π.norm_one, one_pow] at h
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma Protocol.signal_affine (a b : ℝ) (f : H → ℝ) (π : Protocol H) :
    π.signal (fun ψ => a + b * f ψ) = b * π.signal f := by
  unfold Protocol.signal
  rw [aliceProb_affine, aliceProb_affine]; ring

lemma Protocol.signal_sum {ι : Type*} [Fintype ι] (s : ι → ℝ) (f : ι → H → ℝ) (π : Protocol H) :
    π.signal (fun ψ => ∑ t, s t * f t ψ) = ∑ t, s t * π.signal (f t) := by
  unfold Protocol.signal aliceProb
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;>
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring

/-- Total-variation signal of a multi-outcome device: the best bias with which Alice can guess
Bob's choice from one run. -/
noncomputable def Protocol.tvSignal {X : Type*} [Fintype X] (π : Protocol H) (p : X → H → ℝ) : ℝ :=
  (∑ x, |π.signal (p x)|) / 2

end signal

namespace HadamardPair

variable {G : Type*} [Fintype G] [DecidableEq G] (S : HadamardPair G)

/-- **Upper bound on the signal.** -/
theorem device_signal_le (π : Protocol (Sys G)) :
    π.tvSignal S.device ≤ 2 / Fintype.card G := by
  have hN := S.N_pos
  let s : G → ℝ := fun t => if 0 ≤ π.signal (S.g t) then 1 else -1
  have hs : ∀ t, s t = 1 ∨ s t = -1 := fun t => by simp only [s]; split_ifs <;> simp
  have h1 : ∑ t, |π.signal (S.g t)| = π.signal (fun ψ => ∑ t, s t * S.g t ψ) := by
    rw [Protocol.signal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have h2 : π.signal (fun ψ => ∑ t, s t * S.g t ψ) ≤ 2 * 2 := by
    refine (exact_boundary (fun ψ => ∑ t, s t * S.g t ψ) (C := ∑ _t : G, 1) (fun ψ hψ => ?_) 2).2
      ⟨S.shadow s, S.shadow_sa s, fun ψ hψ => S.near_shadow hs hψ⟩ π
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    have : |s t| = 1 := by rcases hs t with h | h <;> rw [h] <;> simp
    rw [this, one_mul]; exact S.abs_g_le t hψ
  have h3 : ∀ x : G × Bool, |π.signal (S.device x)| = |π.signal (S.g x.1)| / (2 * Fintype.card G) := by
    intro x
    have : S.device x = fun ψ => 1 / (2 * (Fintype.card G : ℝ))
        + (if x.2 then 1 else -1) / (2 * (Fintype.card G : ℝ)) * S.g x.1 ψ := rfl
    rw [this, Protocol.signal_affine, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * _)]
    split_ifs <;> simp <;> ring
  unfold Protocol.tvSignal
  simp only [h3]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_div, h1]
  rw [div_le_div_iff₀ two_pos hN]
  have : (2 : ℕ) * (π.signal (fun ψ => ∑ t, s t * S.g t ψ) / (2 * (Fintype.card G : ℝ)))
      * (Fintype.card G : ℝ) = π.signal (fun ψ => ∑ t, s t * S.g t ψ) := by
    push_cast; field_simp
  rw [this]; linarith

end HadamardPair

end SignalBoundary
