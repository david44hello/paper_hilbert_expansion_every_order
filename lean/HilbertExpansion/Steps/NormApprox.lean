-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.NormRes

import Mathlib.Tactic

@[expose] public section

/-!
# The normalized function is an approximate solution
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma na_weaken {K K' x y : ℝ} (h : x ≤ K * y) (hK : K ≤ K') (hy : 0 ≤ y) : x ≤ K' * y :=
  h.trans (mul_le_mul_of_nonneg_right hK hy)

private lemma na_box {K K' x : ℝ} (h : K⁻¹ ≤ x ∧ x ≤ K) (hK0 : 0 < K) (hK : K ≤ K') : K'⁻¹ ≤ x ∧ x ≤ K' :=
  ⟨(inv_anti₀ hK0 hK).trans h.1, h.2.trans hK⟩

private lemma na_gas_nonneg (F : Approx) {t y : ℝ} (hτ : 0 < F.τ t y) (c : Vec3) : 0 ≤ F.gas t y c := by
  have h : 0 ≤ F.maxw t y c := by
    unfold Approx.maxw Approx.ρ maxwellian
    have h1 : 0 < (F.τ t y)⁻¹ := inv_pos.2 hτ
    by_cases hθ : 0 ≤ F.θ t y
    · positivity
    · have h2 : (0 : ℝ) ≤ (2 * Real.pi * F.θ t y) ^ (-(3 : ℝ) / 2) ∨ (2 * Real.pi * F.θ t y) ^ (-(3 : ℝ) / 2) < 0 := le_or_gt _ _
      have h3 : (2 * Real.pi * F.θ t y) ^ (-(3 : ℝ) / 2) = 0 := by
        have h4 : 2 * Real.pi * F.θ t y < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hθ)
        rw [Real.rpow_def_of_neg h4]
        have h5 : Real.cos (-(3 : ℝ) / 2 * Real.pi) = 0 := by
          rw [Real.cos_eq_zero_iff]; exact ⟨-2, by push_cast; ring⟩
        rw [h5, mul_zero]
      rw [h3]; simp
  exact mul_nonneg h (Real.exp_pos _).le

/-- The normalized function is an approximate solution with the error `r = ε^N`. -/
theorem norm_approx (K C₀ : ℝ) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T) : ∃ K' ≥ K, ∀ k : Consts, k.Same K C₀ q →
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), ε ≤ ε₀ → IsRaw k N T ε U F →
      IsApprox ⟨K', 1, C₀, q, N, k.b, k.δ⟩ T ε U F.norm (fun _ => ε ^ N) ∧ ∀ t ∈ Icc 0 (T / ε), ∀ y c, |F.norm.ψ₀ t y c - F.ψ₀ t y c| ≤ K' * ε ^ N := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_point K C₀ q hN
  obtain ⟨C₂, hC₂, h2⟩ := norm_res K C₀ hq hN
  obtain ⟨K', hK'⟩ : ∃ K', K' = max (max K C₁) (max C₂ T⁻¹) := ⟨_, rfl⟩
  have k1 : K ≤ K' := by rw [hK']; exact (le_max_left _ _).trans (le_max_left _ _)
  have k2 : C₁ ≤ K' := by rw [hK']; exact (le_max_right _ _).trans (le_max_left _ _)
  have k3 : C₂ ≤ K' := by rw [hK']; exact (le_max_left _ _).trans (le_max_right _ _)
  have k4 : T⁻¹ ≤ K' := by rw [hK']; exact (le_max_right _ _).trans (le_max_right _ _)
  have hK'1 : 1 ≤ K' := le_trans hC₁ k2
  have hK'0 : 0 ≤ K' := by linarith only [hK'1]
  refine ⟨K', k1, ?_⟩
  intro k hk
  obtain ⟨e₁, he₁, h1⟩ := h1 k hk
  obtain ⟨e₂, he₂, h2⟩ := h2 k hk
  refine ⟨min e₁ e₂, ⟨lt_min he₁.1 he₂.1, (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε U F hε hF
  have hP := hF.toIsPre
  have h1 := h1 T ε U F (hε.trans (min_le_left _ _)) hF
  have h2 := h2 T ε U F (hε.trans (min_le_right _ _)) hF
  obtain ⟨ek, eC, eq⟩ := hk
  have hf := hP.toIsFields
  rw [ek, eC] at hf
  have hK1 : 1 ≤ K := by rw [← ek]; exact hP.good.one_le_K
  have hK0 : 0 < K := by linarith only [hK1]
  have he0 : 0 < ε := hP.ε_pos
  have hN0 : (0 : ℝ) ≤ ε ^ N := pow_nonneg he0.le N
  have hτ : ∀ t ∈ Icc 0 (T / ε), ∀ y, 0 < F.τ t y := fun t ht y => (inv_pos.2 hK0).trans_le (hf.box_τ t ht y).1
  have hang : ∀ c : Vec3, (0 : ℝ) ≤ ang c ^ q := fun c => pow_nonneg (by have := one_le_ang c; linarith only [this]) q
  refine ⟨?_, fun t ht y c => na_weaken ((h1 t ht y).2.2.1 c) k2 hN0⟩
  have hgas : ∀ t ∈ Icc 0 (T / ε), ∀ y, F.norm.gas t y = fun c => F.gas t y c + F.fix t y c :=
    fun t ht y => funext fun c => (h1 t ht y).1.self_of_nhds c
  refine
    { good := ⟨hK'1, one_pos, by rw [← eC]; exact hP.good.C₀_pos, hP.good.b_pos, hP.good.δ_pos, hP.good.δ_le⟩
      T_pos := hT, ε_pos := he0, ε_le := hP.ε_le, radius := hP.radius
      smooth_τ := hf.smooth_τ, smooth_u := hf.smooth_u, smooth_θ := hf.smooth_θ
      smooth_ψ := fun t ht y c => ((h1 t ht y).2.1 c).1
      mass := hf.mass
      box_τ := fun t ht y => na_box (hf.box_τ t ht y) hK0 k1
      box_u := fun t ht y => (hf.box_u t ht y).trans k1
      box_θ := fun t ht y => na_box (hf.box_θ t ht y) hK0 k1
      near := fun t ht x => ⟨na_weaken (hf.near t ht x).1 k1 he0.le, na_weaken (hf.near t ht x).2.1 k1 he0.le,
        na_weaken (hf.near t ht x).2.2 k1 he0.le⟩
      first_τ := fun t ht y => ⟨na_weaken (hf.first_τ t ht y).1 k1 he0.le, na_weaken (hf.first_τ t ht y).2 k1 he0.le⟩
      first_u := fun t ht y => ⟨na_weaken (hf.first_u t ht y).1 k1 he0.le, na_weaken (hf.first_u t ht y).2 k1 he0.le⟩
      first_θ := fun t ht y => ⟨na_weaken (hf.first_θ t ht y).1 k1 he0.le, na_weaken (hf.first_θ t ht y).2 k1 he0.le⟩
      second := fun t ht y => ⟨na_weaken (hf.second t ht y).1 k1 (sq_nonneg _), na_weaken (hf.second t ht y).2.1 k1 (sq_nonneg _),
        na_weaken (hf.second t ht y).2.2 k1 (sq_nonneg _)⟩
      left := hf.left
      right := hf.right
      ψ_le := ?_, ψ_y := ?_, ψ_t := ?_, ψ_far := ?_, dens_eq := ?_, mom_eq := ?_, error := ?_
      r_int := intervalIntegrable_const, r_lower := fun t _ => le_rfl, r_upper := ?_ }
  · intro t ht y c
    have h3 := ((h1 t ht y).2.1 c).2.1
    rw [eq] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 he0.le) (hang c))
  · intro t ht y c
    have h3 := ((h1 t ht y).2.1 c).2.2.2
    rw [eq] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 (sq_nonneg _)) (hang c))
  · intro t ht y c
    have h3 := ((h1 t ht y).2.1 c).2.2.1
    rw [eq] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hang c))
    have h4 : ε ^ 2 ≤ ε * (ε + Real.exp (-(1 * t))) := by
      have h5 := mul_nonneg he0.le (Real.exp_pos (-(1 * t))).le
      calc ε ^ 2 = ε * ε + 0 := by ring
        _ ≤ ε * ε + ε * Real.exp (-(1 * t)) := by linarith only [h5]
        _ = _ := by ring
    calc C₁ * ε ^ 2 ≤ K' * (ε * (ε + Real.exp (-(1 * t)))) := mul_le_mul k2 h4 (sq_nonneg _) hK'0
      _ = _ := by ring
  · intro t ht y hy c
    exact (h1 t ht y).2.2.2 (by rw [eC]; exact hy) c
  · intro t ht y
    have h3 := (fix_moments hP ht y).1
    rw [hgas t ht y]
    exact h3
  · intro t ht y i
    have h3 := (fix_moments hP ht y).2 i
    rw [hgas t ht y]
    exact h3
  · intro t ht y c
    have h3 := h2 t ht y c
    rw [eq] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k3 ?_) (hang c)) ?_)
    · split_ifs
      · linarith only [hN0, he0]
      · linarith only [hN0]
    · exact na_gas_nonneg F.norm (hτ t ht y) c
  · intro t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h3 : 1 ≤ K' * (T / ε) := by
      have h4 : T ≤ T / ε := by rw [le_div_iff₀ he0]; exact mul_le_of_le_one_right hT.le hP.ε_le
      calc (1 : ℝ) = T⁻¹ * T := (inv_mul_cancel₀ hT.ne').symm
        _ ≤ K' * (T / ε) := mul_le_mul k4 h4 hT.le hK'0
    calc ε ^ N = 1 * ε ^ N := (one_mul _).symm
      _ ≤ K' * (T / ε) * ε ^ N := mul_le_mul_of_nonneg_right h3 hN0
      _ = _ := by ring

end HilbertExpansion
