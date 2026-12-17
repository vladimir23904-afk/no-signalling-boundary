import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Abstract core: signalling bias = 2 × distance to the nearest linear response. -/

namespace SignalBoundary

/-- A finite ensemble: finitely supported probability weights on `X`. -/
structure Ensemble (X : Type*) where
  w : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : Finsupp.linearCombination ℝ (fun _ : X => (1 : ℝ)) w = 1

/-- Ensemble average of a vector-valued quantity. -/
noncomputable def Ensemble.avg {X W : Type*} [AddCommGroup W] [Module ℝ W]
    (P : Ensemble X) (T : X → W) : W := Finsupp.linearCombination ℝ T P.w

variable {X W : Type*} [AddCommGroup W] [Module ℝ W]

/-- ℓ¹ norm of a charge. -/
noncomputable def l1 (μ : X →₀ ℝ) : ℝ := μ.sum fun _ a => |a|

lemma l1_smul (c : ℝ) (hc : 0 < c) (μ : X →₀ ℝ) : l1 (c • μ) = c * l1 μ := by
  unfold l1
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  simp [abs_mul, abs_of_pos hc]

lemma l1_add (μ ν : X →₀ ℝ) : l1 (μ + ν) ≤ l1 μ + l1 ν := by
  classical
  unfold l1
  rw [Finsupp.sum_of_support_subset (s := μ.support ∪ ν.support) _ Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset μ (s := μ.support ∪ ν.support) Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset ν (s := μ.support ∪ ν.support) Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le _ _

lemma l1_single (x : X) (a : ℝ) : l1 (Finsupp.single x a) = |a| := by
  unfold l1; rw [Finsupp.sum_single_index]; simp

/-- positive part of a charge -/
noncomputable def pos (μ : X →₀ ℝ) : X →₀ ℝ := μ.mapRange (fun a => max a 0) (by simp)

lemma pos_sub (μ : X →₀ ℝ) : pos μ - pos (-μ) = μ := by
  ext x; simp only [pos, Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.neg_apply]
  rcases le_total (μ x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma pos_nonneg (μ : X →₀ ℝ) (x : X) : 0 ≤ pos μ x := by simp [pos]

/-- total mass -/
noncomputable def mass (μ : X →₀ ℝ) : ℝ := Finsupp.linearCombination ℝ (fun _ : X => (1 : ℝ)) μ

lemma l1_eq (μ : X →₀ ℝ) : l1 μ = mass (pos μ) + mass (pos (-μ)) := by
  classical
  unfold l1 mass
  rw [← map_add, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset (pos μ + pos (-μ)) (s := μ.support) _ _ (by simp)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [pos, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.neg_apply, smul_eq_mul,
      mul_one]
    rcases le_total (μ x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h0; apply hx; simp [pos, h0]

lemma mass_nonneg (μ : X →₀ ℝ) (h : ∀ x, 0 ≤ μ x) : 0 ≤ mass μ := by
  unfold mass; rw [Finsupp.linearCombination_apply]
  exact Finset.sum_nonneg fun x _ => by simpa using h x

lemma eq_zero_of_mass (μ : X →₀ ℝ) (h : ∀ x, 0 ≤ μ x) (h0 : mass μ = 0) : μ = 0 := by
  unfold mass at h0; rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by simpa using h x)] at h0
  ext x
  by_cases hx : x ∈ μ.support
  · simpa using h0 x hx
  · simpa using hx

/-- normalise a nonzero nonnegative charge to an ensemble -/
noncomputable def normalise (μ : X →₀ ℝ) (h : ∀ x, 0 ≤ μ x) (hm : 0 < mass μ) : Ensemble X where
  w := (mass μ)⁻¹ • μ
  nonneg x := mul_nonneg (inv_nonneg.2 hm.le) (h x)
  total := by
    rw [map_smul]; change (mass μ)⁻¹ * mass μ = 1
    exact inv_mul_cancel₀ hm.ne'

/-- **Exact duality.**  `T x` is the "density matrix" of the pure state `x`, `τ` the trace.
All pairs of indistinguishable ensembles are told apart by `f` with bias at most `2δ`
iff `f` is uniformly `δ`-close to a functional that is linear in the density matrix. -/
theorem duality (T : X → W) (τ : W →ₗ[ℝ] ℝ) (hτ : ∀ x, τ (T x) = 1) (f : X → ℝ) (δ : ℝ) :
    (∀ P Q : Ensemble X, P.avg T = Q.avg T → P.avg f - Q.avg f ≤ 2 * δ) ↔
      ∃ ℓ : W →ₗ[ℝ] ℝ, ∀ x, |f x - ℓ (T x)| ≤ δ := by
  classical
  constructor
  · intro H
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => (hX.false x).elim⟩
    have hδ : 0 ≤ δ := by
      let P : Ensemble X := ⟨Finsupp.single x₀ 1, fun x => by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩
      have := H P P rfl
      linarith
    let T' := Finsupp.linearCombination ℝ T
    let F := Finsupp.linearCombination ℝ f
    have hmass : ∀ μ : X →₀ ℝ, τ (T' μ) = mass μ := by
      intro μ
      simp only [T', mass, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hτ]
    -- the key bound on neutral charges
    have key : ∀ μ : X →₀ ℝ, T' μ = 0 → F μ ≤ δ * l1 μ := by
      intro μ hμ
      have h1 : T' (pos μ) = T' (pos (-μ)) := by
        rw [← sub_eq_zero, ← map_sub, pos_sub, hμ]
      have h2 : mass (pos μ) = mass (pos (-μ)) := by rw [← hmass, ← hmass, h1]
      rcases (mass_nonneg _ (pos_nonneg μ)).eq_or_lt with h0 | h0
      · have a := eq_zero_of_mass _ (pos_nonneg μ) h0.symm
        have b := eq_zero_of_mass _ (pos_nonneg (-μ)) (h2 ▸ h0.symm)
        have : μ = 0 := by rw [← pos_sub μ, a, b, sub_zero]
        subst this; simp [l1]
      · have h0' : 0 < mass (pos (-μ)) := h2 ▸ h0
        have := H (normalise _ (pos_nonneg μ) h0) (normalise _ (pos_nonneg (-μ)) h0')
          (by simp only [Ensemble.avg, normalise, map_smul]; rw [← h2]; exact congrArg _ h1)
        simp only [Ensemble.avg, normalise, map_smul, smul_eq_mul, ← h2] at this
        rw [← mul_sub, ← map_sub, pos_sub, inv_mul_le_iff₀ h0] at this
        rw [l1_eq, ← h2]; change F μ ≤ _ at this; linarith
    obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear
      (⟨LinearMap.ker T', F.domRestrict (LinearMap.ker T')⟩ : (X →₀ ℝ) →ₗ.[ℝ] ℝ)
      (fun μ => δ * l1 μ)
      (fun c hc μ => by simp only [l1_smul c hc]; ring)
      (fun μ ν => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (l1_add μ ν) hδ)
      (fun μ => key μ μ.2)
    have hker : F - g ∈ (LinearMap.ker T').dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro μ hμ
      have := hg1 ⟨μ, hμ⟩
      rw [LinearMap.sub_apply, sub_eq_zero]; exact this.symm
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
    obtain ⟨ℓ, hℓ⟩ := hker
    refine ⟨ℓ, fun x => ?_⟩
    have e1 : ℓ (T x) = f x - g (Finsupp.single x 1) := by
      have := LinearMap.congr_fun hℓ (Finsupp.single x 1)
      simpa [T', F, LinearMap.dualMap_apply] using this
    have b1 := hg2 (Finsupp.single x 1)
    have b2 := hg2 (Finsupp.single x (-1))
    rw [l1_single] at b1 b2
    have e2 : g (Finsupp.single x (-1)) = - g (Finsupp.single x 1) := by
      rw [← map_neg, ← Finsupp.single_neg]
    rw [e2] at b2
    rw [e1, abs_le]; norm_num at b1 b2; constructor <;> linarith
  · rintro ⟨ℓ, hℓ⟩ P Q hPQ
    have aux : ∀ R : Ensemble X, |R.avg f - ℓ (R.avg T)| ≤ δ := by
      intro R
      have h1 : R.avg f - ℓ (R.avg T) = R.w.sum fun x p => p * (f x - ℓ (T x)) := by
        simp only [Ensemble.avg, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have h2 : (1 : ℝ) = R.w.sum fun _ p => p := by
        rw [← R.total]; simp [Finsupp.linearCombination_apply]
      rw [h1]
      calc |R.w.sum fun x p => p * (f x - ℓ (T x))|
          ≤ ∑ x ∈ R.w.support, |R.w x * (f x - ℓ (T x))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ R.w.support, R.w x * δ := Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (R.nonneg x)]
            exact mul_le_mul_of_nonneg_left (hℓ x) (R.nonneg x)
        _ = δ := by rw [← Finset.sum_mul]; change (R.w.sum fun _ p => p) * δ = δ; rw [← h2, one_mul]
    have p := (abs_le.1 (aux P)).2
    have q := (abs_le.1 (aux Q)).1
    rw [hPQ] at p; linarith

end SignalBoundary
