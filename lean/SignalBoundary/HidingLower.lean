import SignalBoundary.Hiding

/-! # Lower bound: every linear device is far from the logarithmic device -/

namespace SignalBoundary

open InnerProductSpace ComplexConjugate

namespace HadamardPair

variable {G : Type*} [Fintype G] [DecidableEq G] (S : HadamardPair G)

/-- Test state `(e_none ± β)/√2` with real unit amplitudes `β` on the modes. -/
noncomputable def tst (σ : ℝ) (β : G → ℝ) : Sys G :=
  WithLp.toLp 2 fun o => Option.elim o ((1 / Real.sqrt 2 : ℝ) : ℂ) fun k =>
    ((σ * β k / Real.sqrt 2 : ℝ) : ℂ)

omit [DecidableEq G] in
lemma norm_tst {σ : ℝ} (hσ : σ ^ 2 = 1) {β : G → ℝ} (hβ : ∑ k, β k ^ 2 = 1) :
    ‖tst σ β‖ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : ‖tst σ β‖ ^ 2 = 1 := by
    rw [norm_sq_sys]
    simp only [tst, Option.elim, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      h2, hσ, one_mul, one_pow]
    rw [← Finset.sum_div, hβ]; norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma sum_g_tst (s β : G → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∑ t, s t * S.g t (tst σ β)
      = σ / 2 * ∑ k, S.hat s k * (β k * Real.log (|β k| / Real.sqrt 2)) := by
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  rw [S.sum_g]
  have e : ∀ k, (S.hat s k : ℂ) * ((tst σ β) (some k) * (Real.log ‖(tst σ β) (some k)‖ : ℂ))
      = ((σ / Real.sqrt 2 * (S.hat s k * (β k * Real.log (|β k| / Real.sqrt 2))) : ℝ) : ℂ) := by
    intro k
    have : ‖(tst σ β) (some k)‖ = |β k| / Real.sqrt 2 := by
      simp only [tst, Option.elim, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, ha,
        one_mul, abs_of_pos (Real.sqrt_pos.2 (two_pos : (0:ℝ) < 2))]
    rw [this]
    simp only [tst, Option.elim]
    push_cast; ring
  simp only [e]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum]
  simp only [tst, Option.elim, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp
  rw [sq, h2]; ring

/-- The off-diagonal matrix element `Re⟨e_none, M e_k⟩`. -/
noncomputable def off (M : Sys G →L[ℂ] Sys G) (k : G) : ℝ :=
  (inner ℂ (EuclideanSpace.single none (1 : ℂ)) (M (EuclideanSpace.single (some k) (1 : ℂ)))).re

lemma tst_eq (σ : ℝ) (β : G → ℝ) : tst σ β =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (EuclideanSpace.single none (1 : ℂ)
      + ((σ : ℝ) : ℂ) • ∑ k, ((β k : ℝ) : ℂ) • EuclideanSpace.single (some k) (1 : ℂ)) := by
  ext o
  rcases o with _ | j
  · simp [tst, Finset.sum_apply]
  · simp only [tst, Option.elim, PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, PiLp.single_apply, reduceCtorEq, if_false, zero_add,
      Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast; ring

/-- Interference extracts the off-diagonal elements. -/
lemma born_diff {M : Sys G →L[ℂ] Sys G} (hM : IsSelfAdjoint M) (β : G → ℝ) :
    born M (tst 1 β) - born M (tst (-1) β) = 2 * ∑ k, β k * off M k := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).1 hM
  set a : Sys G := EuclideanSpace.single none (1 : ℂ) with ha
  set b : Sys G := ∑ k, ((β k : ℝ) : ℂ) • EuclideanSpace.single (some k) (1 : ℂ) with hb
  have hab : (inner ℂ a (M b)).re = ∑ k, β k * off M k := by
    rw [hb, map_sum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, Complex.re_ofReal_mul, off]
  have hba : (inner ℂ b (M a)).re = (inner ℂ a (M b)).re := by
    have : inner ℂ (M b) a = inner ℂ b (M a) := hsym b a
    rw [← this, ← inner_conj_symm, Complex.conj_re]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, h2, one_pow]
  rw [tst_eq, tst_eq, born_scale, born_scale, hn, ← hab]
  have e1 : a + ((1 : ℝ) : ℂ) • b = a + b := by simp
  have e2 : a + (((-1 : ℝ)) : ℂ) • b = a - b := by simp [sub_eq_add_neg]
  rw [e1, e2]
  simp only [born, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, Complex.add_re, Complex.sub_re]
  rw [hba]; ring

/-- sign pattern `H·diag d`, row `v` -/
def mix (v : G) (t : G) : ℝ := S.d t * S.H v t

lemma mix_val (v t : G) : S.mix v t = 1 ∨ S.mix v t = -1 := by
  unfold mix
  rcases S.d_val t with h | h <;> rcases S.H_val v t with h' | h' <;> rw [h, h'] <;> norm_num

lemma hat_row (k j : G) : S.hat (S.H k) j = if j = k then 1 else 0 := by
  have hN := S.N_pos
  rw [hat, S.row]; split_ifs
  · exact div_self hN.ne'
  · exact zero_div _

lemma hat_mix_abs (v k : G) : |S.hat (S.mix v) k| = 1 / S.q := by
  have hN := S.N_pos
  have hq := S.q_pos
  have := S.flat v k
  rw [hat, abs_div, abs_of_pos hN]
  unfold mix
  rw [this, ← S.q_sq]; field_simp

lemma hat_mix_sq (v k : G) : S.hat (S.mix v) k ^ 2 = 1 / Fintype.card G := by
  rw [← sq_abs, hat_mix_abs, ← S.q_sq, div_pow, one_pow]

/-- **Lower bound.**  If real-linear combinations of observables `M t` follow the response `g t`
to within `D` for every sign pattern, then `D ≥ (log n)/8`. -/
theorem lower_bound (M : G → Sys G →L[ℂ] Sys G) (hM : ∀ t, IsSelfAdjoint (M t)) {D : ℝ}
    (hD : ∀ s : G → ℝ, (∀ t, s t = 1 ∨ s t = -1) → ∀ ψ : Sys G, ‖ψ‖ = 1 →
      |∑ t, s t * (S.g t ψ - born (M t) ψ)| ≤ D) :
    Real.log (Fintype.card G) / 8 ≤ D := by
  have hN := S.N_pos
  have hq := S.q_pos
  -- interference difference for a sign pattern `s` and unit amplitudes `β`
  have key : ∀ s : G → ℝ, (∀ t, s t = 1 ∨ s t = -1) → ∀ β : G → ℝ, ∑ k, β k ^ 2 = 1 →
      |∑ k, S.hat s k * (β k * Real.log (|β k| / Real.sqrt 2))
        - 2 * ∑ t, ∑ k, s t * (β k * off (M t) k)| ≤ 2 * D := by
    intro s hs β hβ
    have h1 := abs_le.1 (hD s hs _ (norm_tst (σ := 1) (by norm_num) hβ))
    have h2 := abs_le.1 (hD s hs _ (norm_tst (σ := -1) (by norm_num) hβ))
    simp only [mul_sub, Finset.sum_sub_distrib] at h1 h2
    rw [S.sum_g_tst s β (Or.inl rfl)] at h1
    rw [S.sum_g_tst s β (Or.inr rfl)] at h2
    have h3 : ∑ t, s t * born (M t) (tst 1 β) - ∑ t, s t * born (M t) (tst (-1) β)
        = 2 * ∑ t, ∑ k, s t * (β k * off (M t) k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_sub, born_diff (hM t), ← Finset.mul_sum]; ring
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- test 1: rows of `H`, probed at a single mode
  have t1 : ∀ k, -(Real.log 2 / 2) - 2 * D ≤ 2 * ∑ t, S.H k t * off (M t) k := by
    intro k
    have h := key (S.H k) (S.H_val k) (fun j => if j = k then 1 else 0) (by simp)
    have e1 : ∑ j, S.hat (S.H k) j * ((if j = k then (1:ℝ) else 0) *
        Real.log (|if j = k then (1:ℝ) else 0| / Real.sqrt 2)) = -(Real.log 2 / 2) := by
      rw [Finset.sum_eq_single k]
      · simp [S.hat_row, Real.log_sqrt]
      · intro j _ hj; simp [hj]
      · simp
    have e2 : ∑ t, ∑ j, S.H k t * ((if j = k then (1:ℝ) else 0) * off (M t) j)
        = ∑ t, S.H k t * off (M t) k := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [e1, e2] at h
    linarith [(abs_le.1 h).2]
  -- test 2: rows of `H·diag d`, probed at their own (flat) spectrum
  have t2 : ∀ v, 2 * ∑ t, ∑ k, S.mix v t * (S.hat (S.mix v) k * off (M t) k)
      ≤ -(Real.log 2 / 2) - Real.log (Fintype.card G) / 2 + 2 * D := by
    intro v
    have h := key (S.mix v) (S.mix_val v) (S.hat (S.mix v)) (S.parseval (S.mix_val v))
    have e1 : ∑ k, S.hat (S.mix v) k * (S.hat (S.mix v) k *
        Real.log (|S.hat (S.mix v) k| / Real.sqrt 2))
        = -(Real.log 2 / 2) - Real.log (Fintype.card G) / 2 := by
      have : ∀ k, S.hat (S.mix v) k * (S.hat (S.mix v) k *
          Real.log (|S.hat (S.mix v) k| / Real.sqrt 2))
          = 1 / Fintype.card G * (-(Real.log 2 / 2) - Real.log (Fintype.card G) / 2) := by
        intro k
        rw [← mul_assoc, ← sq, S.hat_mix_sq, S.hat_mix_abs,
          Real.log_div (by positivity) (by positivity), Real.log_div one_ne_zero hq.ne',
          Real.log_one, Real.log_sqrt (by norm_num), ← S.q_sq, Real.log_pow]
        push_cast; ring
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [e1] at h
    linarith [(abs_le.1 h).1]
  -- both families have the same average
  have avg : ∑ v, ∑ t, ∑ k, S.mix v t * (S.hat (S.mix v) k * off (M t) k)
      = ∑ k, ∑ t, S.H k t * off (M t) k := by
    have inner_sum : ∀ t k, ∑ v, S.mix v t * S.hat (S.mix v) k = S.H k t := by
      intro t k
      have e : ∀ v, S.mix v t * S.hat (S.mix v) k
          = (∑ u, S.H k u * (S.d t * S.d u) * (S.H v t * S.H v u)) / Fintype.card G := by
        intro v
        rw [hat, mul_div_assoc', Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun u _ => by unfold mix; ring
      simp only [e]
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [← Finset.mul_sum, S.col, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      have : S.d t * S.d t = 1 := by rcases S.d_val t with h | h <;> rw [h] <;> norm_num
      rw [this]; field_simp
    calc ∑ v, ∑ t, ∑ k, S.mix v t * (S.hat (S.mix v) k * off (M t) k)
        = ∑ t, ∑ k, (∑ v, S.mix v t * S.hat (S.mix v) k) * off (M t) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ k, ∑ t, S.H k t * off (M t) k := by
          simp only [inner_sum]; rw [Finset.sum_comm]
  have s1 : (Fintype.card G : ℝ) * (-(Real.log 2 / 2) - 2 * D)
      ≤ 2 * ∑ k, ∑ t, S.H k t * off (M t) k := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => t1 k
  have s2 : 2 * ∑ v, ∑ t, ∑ k, S.mix v t * (S.hat (S.mix v) k * off (M t) k)
      ≤ (Fintype.card G : ℝ) * (-(Real.log 2 / 2) - Real.log (Fintype.card G) / 2 + 2 * D) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => t2 v
  rw [avg] at s2
  have := le_of_mul_le_mul_left (s1.trans s2) hN
  linarith

/-- **Every linear device is far.**  For any family of observables `L x` (in particular any POVM)
some pure state shows total-variation discrepancy at least `log n / (16 n)`. -/
theorem device_far (L : G × Bool → Sys G →L[ℂ] Sys G) (hL : ∀ x, IsSelfAdjoint (L x))
    {T : ℝ} (hT : T < Real.log (Fintype.card G) / (16 * Fintype.card G)) :
    ∃ ψ : Sys G, ‖ψ‖ = 1 ∧ T < (∑ x, |S.device x ψ - born (L x) ψ|) / 2 := by
  have hN := S.N_pos
  by_contra hc; push Not at hc
  let M : G → Sys G →L[ℂ] Sys G := fun t =>
    (Fintype.card G : ℝ) • (L (t, true) - L (t, false))
  have hM : ∀ t, IsSelfAdjoint (M t) := fun t =>
    (IsSelfAdjoint.all _).smul ((hL _).sub (hL _))
  have := S.lower_bound M hM (D := 2 * Fintype.card G * T) (by
    intro s hs ψ hψ
    have h := hc ψ hψ
    rw [div_le_iff₀ two_pos, Fintype.sum_prod_type] at h
    have e : ∀ t, |s t * (S.g t ψ - born (M t) ψ)| ≤ Fintype.card G *
        ∑ σ : Bool, |S.device (t, σ) ψ - born (L (t, σ)) ψ| := by
      intro t
      have a : |s t| = 1 := by rcases hs t with h | h <;> rw [h] <;> simp
      have b : S.g t ψ - born (M t) ψ = Fintype.card G *
          ((S.device (t, true) ψ - born (L (t, true)) ψ)
            - (S.device (t, false) ψ - born (L (t, false)) ψ)) := by
        simp only [M, born_smul, born_sub, device, if_true, Bool.false_eq_true, if_false]
        field_simp; ring
      rw [abs_mul, a, one_mul, b, abs_mul, abs_of_pos hN, Fintype.sum_bool]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hN.le
    calc |∑ t, s t * (S.g t ψ - born (M t) ψ)|
        ≤ ∑ t, |s t * (S.g t ψ - born (M t) ψ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, Fintype.card G * ∑ σ : Bool, |S.device (t, σ) ψ - born (L (t, σ)) ψ| :=
          Finset.sum_le_sum fun t _ => e t
      _ ≤ 2 * Fintype.card G * T := by rw [← Finset.mul_sum]; nlinarith)
  rw [lt_div_iff₀ (by positivity)] at hT
  linarith

end HadamardPair

/-! ### Existence of the Hadamard pair in dimension `4^r` -/

/-- Sylvester matrix of order 4. -/
def h4 : Fin 4 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]
/-- The bent sign pattern. -/
def d4 : Fin 4 → ℝ := ![1, 1, 1, -1]

lemma prod_sign {r : ℕ} (f : Fin r → ℝ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∏ i, f i = 1 ∨ ∏ i, f i = -1 := by
  have h : (∏ i, f i) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by rcases hf i with h | h <;> rw [h] <;> norm_num
  exact mul_self_eq_one_iff.1 (by rw [← sq]; exact h)

lemma sum_pi_prod {r : ℕ} (f : Fin r → Fin 4 → ℝ) :
    ∑ x : Fin r → Fin 4, ∏ i, f i (x i) = ∏ i, ∑ a, f i a := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Tensor powers give real mutually unbiased Hadamard pairs in every dimension `4^r`. -/
noncomputable def pair (r : ℕ) : HadamardPair (Fin r → Fin 4) where
  H x y := ∏ i, h4 (x i) (y i)
  d x := ∏ i, d4 (x i)
  q := 2 ^ r
  q_pos := by positivity
  q_sq := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
    norm_num
  H_val x y := prod_sign _ fun i => by
    generalize x i = a; generalize y i = b
    fin_cases a <;> fin_cases b <;> simp [h4]
  d_val x := prod_sign _ fun i => by
    generalize x i = a
    fin_cases a <;> simp [d4]
  row x y := by
    simp only [← Finset.prod_mul_distrib]
    rw [sum_pi_prod (fun i a => h4 (x i) a * h4 (y i) a)]
    have : ∀ a b : Fin 4, ∑ c, h4 a c * h4 b c = if a = b then 4 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [h4, Fin.sum_univ_four] <;> norm_num
    simp only [this]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  col x y := by
    simp only [← Finset.prod_mul_distrib]
    rw [sum_pi_prod (fun i a => h4 a (x i) * h4 a (y i))]
    have : ∀ a b : Fin 4, ∑ c, h4 c a * h4 c b = if a = b then 4 else 0 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [h4, Fin.sum_univ_four] <;> norm_num
    simp only [this]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  flat v k := by
    simp only [← Finset.prod_mul_distrib]
    rw [sum_pi_prod (fun i a => h4 (k i) a * (d4 a * h4 (v i) a)), Finset.abs_prod]
    have : ∀ a b : Fin 4, |∑ c, h4 a c * (d4 c * h4 b c)| = 2 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [h4, d4, Fin.sum_univ_four] <;> norm_num
    simp [this]

/-- The device reads the physical state only: it does not see the phase of the vector. -/
lemma HadamardPair.device_phase {G : Type*} [Fintype G] [DecidableEq G] (S : HadamardPair G)
    (x : G × Bool) {c : ℂ} (hc : ‖c‖ = 1) (ψ : Sys G) : S.device x (c • ψ) = S.device x ψ := by
  have h : conj c * c = 1 := by rw [Complex.conj_mul', hc]; simp
  have e : ∀ k, (starRingEnd ℂ) (c * ψ none) * (((S.H k x.1 / Fintype.card G : ℝ) : ℂ)
        * (c * ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ)))
      = conj (ψ none) * (((S.H k x.1 / Fintype.card G : ℝ) : ℂ)
        * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ))) := fun k => by
    rw [map_mul]; linear_combination (conj (ψ none) * (((S.H k x.1 / Fintype.card G : ℝ) : ℂ)
      * (ψ (some k) * (Real.log ‖ψ (some k)‖ : ℂ)))) * h
  simp only [HadamardPair.device, HadamardPair.g, PiLp.smul_apply, smul_eq_mul, norm_mul, hc,
    one_mul, Finset.mul_sum, e]

/-- **No dimension-free robust Gisin theorem for multi-outcome devices.**  For every constant `C`
there are a finite-dimensional system, a finite-outcome device `p` giving honest probability
distributions on pure states (and blind to the phase of the state vector), and `ε > 0` such that no entanglement protocol signals with
total-variation bias above `ε`, yet every family of observables (in particular every POVM)
misses `p` by more than `C·ε` in total variation on some pure state. -/
theorem no_dimension_free_bound (C : ℝ) :
    ∃ (G : Type) (_ : Fintype G) (p : G × Bool → Sys G → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ ψ : Sys G, ‖ψ‖ = 1 → (∀ x, 0 ≤ p x ψ) ∧ ∑ x, p x ψ = 1) ∧
      (∀ (c : ℂ) (ψ : Sys G) x, ‖c‖ = 1 → p x (c • ψ) = p x ψ) ∧
      (∀ π : Protocol (Sys G), π.tvSignal p ≤ ε) ∧
      ∀ L : G × Bool → Sys G →L[ℂ] Sys G, (∀ x, IsSelfAdjoint (L x)) →
        ∃ ψ : Sys G, ‖ψ‖ = 1 ∧ C * ε < (∑ x, |p x ψ - born (L x) ψ|) / 2 := by
  obtain ⟨r, hr⟩ := exists_nat_gt (32 * C / Real.log 4)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h4] at hr
  let S := pair r
  have hN := S.N_pos
  refine ⟨Fin r → Fin 4, inferInstance, S.device, 2 / Fintype.card (Fin r → Fin 4), by positivity,
    fun ψ hψ => ⟨fun x => S.device_nonneg x hψ, S.device_sum ψ⟩,
    fun _ ψ x hc => S.device_phase x hc ψ, S.device_signal_le,
    fun L hL => S.device_far L hL ?_⟩
  have hc : Real.log (Fintype.card (Fin r → Fin 4) : ℝ) = r * Real.log 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rw [Real.log_pow]
  rw [hc, lt_div_iff₀ (by positivity)]
  have : C * (2 / (Fintype.card (Fin r → Fin 4) : ℝ)) * (16 * (Fintype.card (Fin r → Fin 4) : ℝ))
      = 32 * C := by field_simp; ring
  rw [this]; exact hr

end SignalBoundary
