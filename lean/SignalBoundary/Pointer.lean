import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # De Broglie–Bohm pointer: an exactly solvable measurement

Impulsive von Neumann measurement of a two-valued observable.  The interaction `σ ⊗ p` moves the
pointer packet of the outcome `±1` with velocity `±1`, so at time `t` the pointer density is
`ρ = c₊ g(y - t) + c₋ g(y + t)` and the current is `j = c₊ g(y - t) - c₋ g(y + t)`.  The de Broglie
guidance equation is `y' = j / ρ`.  We prove that trajectories exist, that they carry the cumulative
distribution along, and that the outcome is therefore a deterministic function of the initial
pointer position. -/

namespace SignalBoundary

open MeasureTheory Filter Topology Set

/-- Pointer packet: the density `g = |φ|²` of the initial pointer wave function, continuous,
positive exactly on `(-R, R)`. -/
structure Packet where
  g : ℝ → ℝ
  R : ℝ
  R_pos : 0 < R
  cont : Continuous g
  pos : ∀ x, |x| < R → 0 < g x
  zero : ∀ x, R ≤ |x| → g x = 0
  total : ∫ x in (-R)..R, g x = 1

namespace Packet

variable (K : Packet)

lemma nonneg (x : ℝ) : 0 ≤ K.g x := by
  rcases lt_or_ge |x| K.R with h | h
  · exact (K.pos x h).le
  · exact (K.zero x h).ge

lemma lt_of_pos {x : ℝ} (h : 0 < K.g x) : |x| < K.R := by
  by_contra hc; rw [K.zero x (not_lt.1 hc)] at h; exact lt_irrefl _ h

/-- Cumulative distribution of the packet. -/
noncomputable def G (x : ℝ) : ℝ := ∫ u in (-K.R)..x, K.g u

lemma G_deriv (x : ℝ) : HasDerivAt K.G (K.g x) x :=
  (K.cont.integral_hasStrictDerivAt (-K.R) x).hasDerivAt

lemma G_cont : Continuous K.G :=
  continuous_iff_continuousAt.2 fun x => (K.G_deriv x).continuousAt

lemma G_sub (x y : ℝ) : K.G y - K.G x = ∫ u in x..y, K.g u := by
  unfold G
  rw [intervalIntegral.integral_interval_sub_left] <;> exact K.cont.intervalIntegrable _ _

lemma G_mono : Monotone K.G := fun x y h => by
  have := intervalIntegral.integral_nonneg (μ := volume) h fun u _ => K.nonneg u
  rw [← K.G_sub] at this; linarith

lemma G_left {x : ℝ} (h : x ≤ -K.R) : K.G x = 0 := by
  unfold G
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro u hu
  rw [uIcc_of_ge h] at hu
  have := K.R_pos
  exact K.zero u (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])

lemma G_R : K.G K.R = 1 := K.total

lemma G_right {x : ℝ} (h : K.R ≤ x) : K.G x = 1 := by
  have e := K.G_sub K.R x
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero,
    K.G_R] at e
  · linarith
  · intro u hu
    rw [uIcc_of_le h] at hu
    exact K.zero u (hu.1.trans (le_abs_self u))

lemma G_nonneg (x : ℝ) : 0 ≤ K.G x := by
  rw [← K.G_left (min_le_right x (-K.R))]; exact K.G_mono (min_le_left _ _)

lemma G_le_one (x : ℝ) : K.G x ≤ 1 := by
  rw [← K.G_right (le_max_right x K.R)]; exact K.G_mono (le_max_left _ _)

lemma G_strict {x y : ℝ} (h : x < y) (hx : -K.R ≤ x) (hx' : x < K.R) : K.G x < K.G y := by
  have : 0 < ∫ u in x..y, K.g u := by
    refine intervalIntegral.integral_pos h K.cont.continuousOn (fun u _ => K.nonneg u) ?_
    refine ⟨(x + min y K.R) / 2, ⟨?_, ?_⟩, K.pos _ ?_⟩
    · have := lt_min h hx'; linarith
    · have := min_le_left y K.R; linarith
    · have a := lt_min h hx'; have b := min_le_right y K.R
      rw [abs_lt]; constructor <;> linarith
  rw [← K.G_sub] at this; linarith

lemma G_pos {x : ℝ} (h : -K.R < x) : 0 < K.G x := by
  have := K.G_strict h le_rfl (by linarith [K.R_pos])
  rwa [K.G_left le_rfl] at this

lemma G_lt_one {x : ℝ} (h : x < K.R) : K.G x < 1 := by
  rcases lt_or_ge x (-K.R) with h' | h'
  · rw [K.G_left h'.le]; exact one_pos
  · rw [← K.G_R]; exact K.G_strict h h' h

/-- Every level `0 ≤ c ≤ 1` is reached inside the support. -/
lemma exists_quantile {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ∃ z ∈ Icc (-K.R) K.R, K.G z = c := by
  have := intermediate_value_Icc (by linarith [K.R_pos] : -K.R ≤ K.R) K.G_cont.continuousOn
  rw [K.G_left le_rfl, K.G_R] at this
  exact this ⟨h0, h1⟩

/-! ### The guidance equation for one pointer -/

/-- Pointer density `|Ψ|²` at time `t` for outcome weights `c₊, c₋`. -/
noncomputable def dens (cp cm t y : ℝ) : ℝ := cp * K.g (y - t) + cm * K.g (y + t)
/-- Pointer current. -/
noncomputable def cur (cp cm t y : ℝ) : ℝ := cp * K.g (y - t) - cm * K.g (y + t)
/-- Cumulative distribution of the pointer at time `t`. -/
noncomputable def cdf (cp cm t y : ℝ) : ℝ := cp * K.G (y - t) + cm * K.G (y + t)

/-- `y` solves the de Broglie guidance equation `y' = j/ρ` on `[0, T]`, staying where `ρ > 0`. -/
def Guided (cp cm T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ T → 0 < K.dens cp cm t (y t) ∧
    HasDerivAt y (K.cur cp cm t (y t) / K.dens cp cm t (y t)) t

/-- Continuity equation in integrated form: `∂ₜ F = -j`, `∂_y F = ρ`. -/
lemma cdf_hasDerivAt_time (cp cm t y : ℝ) :
    HasDerivAt (fun t => K.cdf cp cm t y) (-K.cur cp cm t y) t := by
  have a := ((K.G_deriv (y - t)).comp t ((hasDerivAt_id t).const_sub y)).const_mul cp
  have b := ((K.G_deriv (y + t)).comp t ((hasDerivAt_id t).const_add y)).const_mul cm
  refine (a.add b).congr_deriv ?_
  unfold cur; ring
lemma cdf_hasDerivAt_space (cp cm t y : ℝ) :
    HasDerivAt (fun y => K.cdf cp cm t y) (K.dens cp cm t y) y := by
  have a := ((K.G_deriv (y - t)).comp y ((hasDerivAt_id y).sub_const t)).const_mul cp
  have b := ((K.G_deriv (y + t)).comp y ((hasDerivAt_id y).add_const t)).const_mul cm
  refine (a.add b).congr_deriv ?_
  unfold dens; ring

/-- **Equivariance.**  A guided trajectory keeps its value of the cumulative distribution. -/
theorem cdf_conserved {cp cm T : ℝ} {y : ℝ → ℝ} (hy : K.Guided cp cm T y) {t : ℝ} (h0 : 0 ≤ t)
    (hT : t ≤ T) : K.cdf cp cm t (y t) = (cp + cm) * K.G (y 0) := by
  have key : ∀ s, 0 ≤ s → s ≤ T → HasDerivAt (fun s => K.cdf cp cm s (y s)) 0 s := by
    intro s hs hs'
    obtain ⟨hp, hd⟩ := hy s hs hs'
    have a := (HasDerivAt.comp (h₂ := K.G) (h := fun s => y s - s) s (K.G_deriv _)
      (hd.sub (hasDerivAt_id s))).const_mul cp
    have b := (HasDerivAt.comp (h₂ := K.G) (h := fun s => y s + s) s (K.G_deriv _)
      (hd.add (hasDerivAt_id s))).const_mul cm
    refine (a.add b).congr_deriv ?_
    have : K.dens cp cm s (y s) * (K.cur cp cm s (y s) / K.dens cp cm s (y s))
        = K.cur cp cm s (y s) := mul_div_cancel₀ _ hp.ne'
    simp only [dens, cur] at this ⊢
    linear_combination this
  have c := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun s => K.cdf cp cm s (y s))
    (fun s hs => (key s hs.1 (hs.2.trans hT)).continuousAt.continuousWithinAt)
    (fun s hs => (key s hs.1 (hs.2.le.trans hT)).hasDerivWithinAt) t ⟨h0, le_rfl⟩
  change K.cdf cp cm t (y t) = K.cdf cp cm 0 (y 0) at c
  rw [c]; unfold cdf; rw [sub_zero, add_zero]; ring

/-- **The outcome is fixed by the initial position.**  Once the packets have separated (`T ≥ R`),
the pointer shows `+` iff its initial quantile exceeds `c₋`, and `-` iff it is below `c₋`. -/
theorem outcome {cp cm T : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) (hs : cp + cm = 1) (hT : K.R ≤ T)
    {y : ℝ → ℝ} (hy : K.Guided cp cm T y) :
    (0 < y T ∧ cm < K.G (y 0)) ∨ (y T < 0 ∧ K.G (y 0) < cm) := by
  have R0 := K.R_pos
  have T0 : 0 ≤ T := R0.le.trans hT
  have c := K.cdf_conserved hy T0 le_rfl
  rw [hs, one_mul] at c
  have d := (hy T T0 le_rfl).1
  unfold dens at d
  have a1 : 0 < cp * K.g (y T - T) ∨ 0 < cm * K.g (y T + T) := by
    by_contra hc; push Not at hc; linarith [hc.1, hc.2]
  rcases a1 with h | h
  · left
    have cp0 : 0 < cp := lt_of_le_of_ne hp fun e => by rw [← e, zero_mul] at h; exact lt_irrefl _ h
    have g0 := abs_lt.1 (K.lt_of_pos ((pos_iff_pos_of_mul_pos h).1 cp0))
    refine ⟨by linarith [g0.1], ?_⟩
    rw [← c, cdf, K.G_right (by linarith [g0.1] : K.R ≤ y T + T)]
    nlinarith [K.G_pos g0.1]
  · right
    have cm0 : 0 < cm := lt_of_le_of_ne hm fun e => by rw [← e, zero_mul] at h; exact lt_irrefl _ h
    have g0 := abs_lt.1 (K.lt_of_pos ((pos_iff_pos_of_mul_pos h).1 cm0))
    refine ⟨by linarith [g0.2], ?_⟩
    rw [← c, cdf, K.G_left (by linarith [g0.2] : y T - T ≤ -K.R)]
    nlinarith [K.G_lt_one g0.2]

/-! ### Existence of trajectories -/

lemma dens_cont (cp cm t : ℝ) : Continuous (K.dens cp cm t) := by
  have := K.cont
  unfold dens; fun_prop

lemma dens_nonneg {cp cm : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) (t y : ℝ) : 0 ≤ K.dens cp cm t y :=
  add_nonneg (mul_nonneg hp (K.nonneg _)) (mul_nonneg hm (K.nonneg _))

lemma cdf_mono {cp cm : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) (t : ℝ) : Monotone (K.cdf cp cm t) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (K.G_mono (by linarith)) hp)
    (mul_le_mul_of_nonneg_left (K.G_mono (by linarith)) hm)

lemma cdf_lt {cp cm : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) {t x y : ℝ} (h : x < y)
    (hd : 0 < K.dens cp cm t x ∨ 0 < K.dens cp cm t y) : K.cdf cp cm t x < K.cdf cp cm t y := by
  have : 0 < ∫ u in x..y, K.dens cp cm t u := by
    refine intervalIntegral.integral_pos h (K.dens_cont cp cm t).continuousOn
      (fun u _ => K.dens_nonneg hp hm t u) ?_
    rcases hd with hd | hd
    · exact ⟨x, left_mem_Icc.2 h.le, hd⟩
    · exact ⟨y, right_mem_Icc.2 h.le, hd⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => K.cdf_hasDerivAt_space cp cm t u)
    ((K.dens_cont cp cm t).intervalIntegrable _ _)] at this
  linarith

/-- A position whose quantile is neither `0`, `1` nor the branching value `c₋` has `ρ > 0`. -/
lemma dens_pos {cp cm : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) (hs : cp + cm = 1) {u : ℝ} (u0 : u ≠ 0)
    (u1 : u ≠ 1) (um : u ≠ cm) {t y : ℝ} (ht : -K.R < t) (h : K.cdf cp cm t y = u) :
    0 < K.dens cp cm t y := by
  by_contra hc
  have z := le_antisymm (not_lt.1 hc) (K.dens_nonneg hp hm t y)
  have z1 : cp * K.g (y - t) = 0 := by
    have := mul_nonneg hp (K.nonneg (y - t)); have := mul_nonneg hm (K.nonneg (y + t))
    unfold dens at z; linarith
  have z2 : cm * K.g (y + t) = 0 := by
    have := mul_nonneg hp (K.nonneg (y - t)); have := mul_nonneg hm (K.nonneg (y + t))
    unfold dens at z; linarith
  have alt : ∀ x, K.g x = 0 → (x ≤ -K.R ∧ K.G x = 0) ∨ (K.R ≤ x ∧ K.G x = 1) := by
    intro x hx
    have : K.R ≤ |x| := by
      by_contra hh; exact (K.pos x (not_le.1 hh)).ne' hx
    rcases le_abs.1 this with h | h
    · exact Or.inr ⟨h, K.G_right h⟩
    · have : x ≤ -K.R := by linarith
      exact Or.inl ⟨this, K.G_left this⟩
  unfold cdf at h
  rcases mul_eq_zero.1 z1 with c1 | c1
  · have c2 : cm = 1 := by linarith
    rw [c2, one_mul] at z2
    rw [c1, c2] at h
    rcases alt _ z2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
    · exact u0 (by linarith)
    · exact u1 (by linarith)
  · rcases mul_eq_zero.1 z2 with c2 | c2
    · have c3 : cp = 1 := by linarith
      rw [c2, c3] at h
      rcases alt _ c1 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
      · exact u0 (by linarith)
      · exact u1 (by linarith)
    · rcases alt _ c1 with ⟨a, e⟩ | ⟨a, e⟩ <;> rcases alt _ c2 with ⟨b, e'⟩ | ⟨b, e'⟩ <;>
        rw [e, e'] at h
      · exact u0 (by linarith)
      · exact um (by linarith)
      · linarith
      · exact u1 (by linarith)

/-- **Trajectories exist.**  From every initial position inside the packet, except the single
branching point `G(y₀) = c₋`, there starts a solution of the guidance equation for all times. -/
theorem exists_guided {cp cm : ℝ} (hp : 0 ≤ cp) (hm : 0 ≤ cm) (hs : cp + cm = 1) {y₀ : ℝ}
    (h0 : |y₀| < K.R) (hb : K.G y₀ ≠ cm) : ∃ y : ℝ → ℝ, y 0 = y₀ ∧ ∀ T, K.Guided cp cm T y := by
  classical
  have R0 := K.R_pos
  set u := K.G y₀ with hu
  have u0 : u ≠ 0 := (K.G_pos (abs_lt.1 h0).1).ne'
  have u1 : u ≠ 1 := (K.G_lt_one (abs_lt.1 h0).2).ne
  have ex : ∀ t, ∃ y, K.cdf cp cm t y = u := by
    intro t
    have hle : -(|t| + K.R) ≤ |t| + K.R := by linarith [abs_nonneg t]
    have c : ContinuousOn (K.cdf cp cm t) (Icc (-(|t| + K.R)) (|t| + K.R)) := fun y _ =>
      (K.cdf_hasDerivAt_space cp cm t y).continuousAt.continuousWithinAt
    have iv := intermediate_value_Icc hle c
    have l : K.cdf cp cm t (-(|t| + K.R)) = 0 := by
      unfold cdf
      rw [K.G_left (by linarith [neg_abs_le t]), K.G_left (by linarith [le_abs_self t])]; ring
    have r : K.cdf cp cm t (|t| + K.R) = 1 := by
      unfold cdf
      rw [K.G_right (by linarith [le_abs_self t]), K.G_right (by linarith [neg_abs_le t])]; linarith
    rw [l, r] at iv
    obtain ⟨y, -, hy⟩ := iv ⟨K.G_nonneg _, K.G_le_one _⟩
    exact ⟨y, hy⟩
  choose y hy using ex
  have pos : ∀ t, -K.R < t → 0 < K.dens cp cm t (y t) := fun t ht =>
    K.dens_pos hp hm hs u0 u1 hb ht (hy t)
  have uniq : ∀ t, -K.R < t → ∀ z, K.cdf cp cm t z = u → z = y t := by
    intro t ht z hz
    rcases lt_trichotomy z (y t) with h | h | h
    · have := K.cdf_lt hp hm h (Or.inr (pos t ht)); rw [hz, hy] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := K.cdf_lt hp hm h (Or.inl (pos t ht)); rw [hz, hy] at this; exact absurd this (lt_irrefl _)
  refine ⟨y, (uniq 0 (by linarith) y₀ (by unfold cdf; rw [sub_zero, add_zero, ← add_mul, hs, one_mul])).symm,
    fun T t ht _ => ?_⟩
  have ht' : -K.R < t := by linarith
  have hd := pos t ht'
  refine ⟨hd, ?_⟩
  -- continuity of `y` at `t`
  have hc : ContinuousAt y t := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have l1 := K.cdf_lt hp hm (by linarith : y t - ε < y t) (Or.inr hd)
    have l2 := K.cdf_lt hp hm (by linarith : y t < y t + ε) (Or.inl hd)
    rw [hy] at l1 l2
    have e1 := (K.cdf_hasDerivAt_time cp cm t (y t - ε)).continuousAt.eventually_lt
      continuousAt_const l1
    have e2 := continuousAt_const.eventually_lt
      (K.cdf_hasDerivAt_time cp cm t (y t + ε)).continuousAt l2
    filter_upwards [e1, e2] with s h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra hh
      have := K.cdf_mono hp hm s (by linarith : y s ≤ y t - ε)
      rw [hy] at this; linarith
    · by_contra hh
      have := K.cdf_mono hp hm s (by linarith : y t + ε ≤ y s)
      rw [hy] at this; linarith
  -- Carathéodory slopes of `G`
  have slope : ∀ w₀ w, K.G w - K.G w₀ = (w - w₀) * dslope K.G w₀ w := fun w₀ w => by
    have := sub_smul_dslope K.G w₀ w; rw [smul_eq_mul] at this; exact this.symm
  have dcont : ∀ w₀, ContinuousAt (dslope K.G w₀) w₀ := fun w₀ =>
    continuousAt_dslope_same.2 (K.G_deriv w₀).differentiableAt
  have dval : ∀ w₀, dslope K.G w₀ w₀ = K.g w₀ := fun w₀ => by
    rw [dslope_same]; exact (K.G_deriv w₀).deriv
  let D1 : ℝ → ℝ := fun s => cp * dslope K.G (y t - t) (y s - s)
  let D2 : ℝ → ℝ := fun s => cm * dslope K.G (y t + t) (y s + s)
  have c1 : ContinuousAt D1 t := by
    have : ContinuousAt (fun s => y s - s) t := hc.sub continuousAt_id
    exact continuousAt_const.mul
      (ContinuousAt.comp (f := fun s => y s - s) (g := dslope K.G (y t - t)) (dcont _) this)
  have c2 : ContinuousAt D2 t := by
    have : ContinuousAt (fun s => y s + s) t := hc.add continuousAt_id
    exact continuousAt_const.mul
      (ContinuousAt.comp (f := fun s => y s + s) (g := dslope K.G (y t + t)) (dcont _) this)
  have v1 : D1 t = cp * K.g (y t - t) := by simp only [D1, dval]
  have v2 : D2 t = cm * K.g (y t + t) := by simp only [D2, dval]
  have sum0 : D1 t + D2 t = K.dens cp cm t (y t) := by rw [v1, v2]; rfl
  have q : Tendsto (fun s => (D1 s - D2 s) / (D1 s + D2 s)) (𝓝[≠] t)
      (𝓝 (K.cur cp cm t (y t) / K.dens cp cm t (y t))) := by
    have := ((c1.sub c2).div (c1.add c2) (by rw [Pi.add_apply, sum0]; exact hd.ne')).tendsto
    simp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, sum0] at this
    rw [v1, v2] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine q.congr' ?_
  have ev : ∀ᶠ s in 𝓝 t, 0 < D1 s + D2 s :=
    continuousAt_const.eventually_lt (c1.add c2) (by change 0 < D1 t + D2 t; rw [sum0]; exact hd)
  filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with s h1 h2
  have h3 : s - t ≠ 0 := sub_ne_zero.2 h2
  have e : D1 s * ((y s - s) - (y t - t)) + D2 s * ((y s + s) - (y t + t)) = 0 := by
    have a := hy s; have b := hy t
    unfold cdf at a b
    have i1 := slope (y t - t) (y s - s)
    have i2 := slope (y t + t) (y s + s)
    simp only [D1, D2]
    linear_combination a - b - cp * i1 - cm * i2
  rw [slope_def_field, div_eq_div_iff h1.ne' h3]
  linear_combination -e

end Packet

/-- Where the guidance equation comes from.  For the impulsive coupling `σ ⊗ p` the components
`Ψ± (t, y) = a± φ(y ∓ t)` of the wave function solve the Schrödinger equation
`∂ₜ Ψ± = ∓ ∂_y Ψ±` with `Ψ± (0, y) = a± φ(y)`. -/
theorem impulsive_schrodinger {φ φ' : ℝ → ℂ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (a : ℂ) (s t y : ℝ) :
    HasDerivAt (fun t : ℝ => a * φ (y - s * t)) (-(s : ℂ) * (a * φ' (y - s * t))) t ∧
      HasDerivAt (fun y : ℝ => a * φ (y - s * t)) (a * φ' (y - s * t)) y := by
  constructor
  · have h : HasDerivAt (fun t : ℝ => y - s * t) (-s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_sub y
    have := (HasDerivAt.scomp t (hφ (y - s * t)) h).const_mul a
    refine this.congr_deriv ?_
    rw [Complex.real_smul]; push_cast; ring
  · have h : HasDerivAt (fun y : ℝ => y - s * t) 1 y := (hasDerivAt_id y).sub_const _
    have := (HasDerivAt.scomp y (hφ (y - s * t)) h).const_mul a
    refine this.congr_deriv ?_
    rw [one_smul]

/-- Its density `|Ψ₊|² + |Ψ₋|²` and current `|Ψ₊|² - |Ψ₋|²` are the `dens` and `cur` used above. -/
theorem impulsive_dens (K : Packet) {φ : ℝ → ℂ} (hg : ∀ x, ‖φ x‖ ^ 2 = K.g x) (ap am : ℂ) (t y : ℝ) :
    ‖ap * φ (y - t)‖ ^ 2 + ‖am * φ (y + t)‖ ^ 2 = K.dens (‖ap‖ ^ 2) (‖am‖ ^ 2) t y ∧
      ‖ap * φ (y - t)‖ ^ 2 - ‖am * φ (y + t)‖ ^ 2 = K.cur (‖ap‖ ^ 2) (‖am‖ ^ 2) t y := by
  simp only [norm_mul, mul_pow, hg, Packet.dens, Packet.cur, and_self]

/-- Packets exist: the Epanechnikov density `(3/4)(1 - x²)` on `(-1, 1)`. -/
noncomputable def epanechnikov : Packet where
  g x := 3 / 4 * max (1 - x ^ 2) 0
  R := 1
  R_pos := one_pos
  cont := by fun_prop
  pos x h := by
    have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    exact mul_pos (by norm_num) (lt_max_of_lt_left (by linarith))
  zero x h := by
    have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [max_eq_right (by linarith), mul_zero]
  total := by
    have : ∀ x ∈ uIcc (-1 : ℝ) 1, 3 / 4 * max (1 - x ^ 2) 0 = 3 / 4 * (1 - x ^ 2) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      rw [max_eq_left (by nlinarith [hx.1, hx.2])]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
    simp; norm_num

end SignalBoundary
