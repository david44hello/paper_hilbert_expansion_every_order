-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomentsAux

import Mathlib.Tactic

@[expose] public section

/-!
# The logarithmic mean

`L(y, z) = ∫₀¹ y^{1-t} z^t dt`. From this formula: `L` is monotone and homogeneous, Lipschitz continuous near pairs with a bounded quotient (3.8),
and the remainder of the second order in the proof of Lemma 3.3 is bounded.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma lm_int_exp {d : ℝ} : IntervalIntegrable (fun t : ℝ => Real.exp (t * d)) volume 0 1 := by
  apply Continuous.intervalIntegrable; fun_prop

/-- `d ∫₀¹ e^{t d} dt = e^d - 1`. -/
private lemma lm_exp_one (d : ℝ) : d * (∫ t in (0 : ℝ)..1, Real.exp (t * d)) = Real.exp d - 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t * d)) (d * Real.exp (t * d)) t := fun t => by
    have := ((hasDerivAt_id' t).mul_const d).exp
    refine this.congr_deriv ?_; ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t) (lm_int_exp.const_mul d)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [h1]; simp

/-- The formula for the logarithmic mean of positive numbers. -/
theorem logMean_integral {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    logMean y z = ∫ t in (0 : ℝ)..1, y * Real.exp (t * (Real.log z - Real.log y)) := by
  rw [intervalIntegral.integral_const_mul]
  unfold logMean
  by_cases h : y = z
  · rw [ite_eq_left h, h]; simp
  · have h1 : Real.log z - Real.log y ≠ 0 := fun h2 =>
      h (Real.log_injOn_pos (mem_Ioi.mpr hy) (mem_Ioi.mpr hz) (by linarith))
    rw [ite_eq_right h, ite_eq_right (by rw [not_or, not_le, not_le]; exact ⟨hy, hz⟩), div_eq_iff h1]
    have h2 := lm_exp_one (Real.log z - Real.log y)
    have h3 : Real.exp (Real.log z - Real.log y) = z / y := by rw [Real.exp_sub, Real.exp_log hz, Real.exp_log hy]
    rw [h3] at h2
    calc z - y = y * (z / y - 1) := by field_simp
      _ = _ := by rw [← h2]; ring

theorem logMean_pos {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : 0 < logMean y z := by
  rw [logMean_integral hy hz]
  refine intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun t => by positivity) one_pos
  apply Continuous.intervalIntegrable; fun_prop

theorem logMean_nonneg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ logMean y z := by
  rcases eq_or_lt_of_le hy with h | h
  · unfold logMean
    split_ifs with h1 h2
    · exact hy
    · exact le_rfl
    · exact absurd (Or.inl h.symm.le) h2
  rcases eq_or_lt_of_le hz with h' | h'
  · unfold logMean
    split_ifs with h1 h2
    · exact hy
    · exact le_rfl
    · exact absurd (Or.inr h'.symm.le) h2
  · exact (logMean_pos h h').le

theorem logMean_zero_left {z : ℝ} : logMean 0 z = 0 := by
  unfold logMean
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (Or.inl le_rfl) h2

theorem logMean_zero_right {y : ℝ} : logMean y 0 = 0 := by
  unfold logMean
  split_ifs with h1 h2
  · exact h1
  · rfl
  · exact absurd (Or.inr le_rfl) h2

/-- The logarithmic mean is monotone in both arguments. -/
theorem logMean_mono {y z y' z' : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : y ≤ y') (h2 : z ≤ z') : logMean y z ≤ logMean y' z' := by
  rcases eq_or_lt_of_le hy with h | hy0
  · rw [← h, logMean_zero_left]; exact logMean_nonneg (hy.trans h1) (hz.trans h2)
  rcases eq_or_lt_of_le hz with h | hz0
  · rw [← h, logMean_zero_right]; exact logMean_nonneg (hy.trans h1) (hz.trans h2)
  have hy0' := hy0.trans_le h1
  have hz0' := hz0.trans_le h2
  rw [logMean_integral hy0 hz0, logMean_integral hy0' hz0']
  refine intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun t ht => ?_
  have h3 := Real.log_le_log hy0 h1
  have h4 := Real.log_le_log hz0 h2
  have e : ∀ {a b : ℝ}, 0 < a → a * Real.exp (t * (Real.log b - Real.log a)) = Real.exp ((1 - t) * Real.log a + t * Real.log b) := by
    intro a b ha
    nth_rewrite 1 [← Real.exp_log ha]
    rw [← Real.exp_add]; congr 1; ring
  rw [e hy0, e hy0']
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left h3 (by linarith [ht.2])) (mul_le_mul_of_nonneg_left h4 ht.1))

theorem logMean_smul {c y z : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hz : 0 ≤ z) : logMean (c * y) (c * z) = c * logMean y z := by
  rcases eq_or_lt_of_le hy with h | hy0
  · rw [← h, mul_zero, logMean_zero_left, logMean_zero_left, mul_zero]
  rcases eq_or_lt_of_le hz with h | hz0
  · rw [← h, mul_zero, logMean_zero_right, logMean_zero_right, mul_zero]
  rw [logMean_integral (mul_pos hc hy0) (mul_pos hc hz0), logMean_integral hy0 hz0, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Real.log_mul hc.ne' hz0.ne', Real.log_mul hc.ne' hy0.ne', mul_assoc]
  congr 3; ring

theorem logMean_self {y : ℝ} : logMean y y = y := by unfold logMean; rw [ite_eq_left rfl]

theorem logMean_le_max {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : logMean y z ≤ max y z :=
  (logMean_mono hy hz (le_max_left _ _) (le_max_right _ _)).trans (le_of_eq logMean_self)

/-- `Λ λ = z - y` with `λ = log z - log y`. -/
theorem logMean_mul_log {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : logMean y z * (Real.log z - Real.log y) = z - y := by
  rw [logMean_integral hy hz, intervalIntegral.integral_const_mul]
  have h2 := lm_exp_one (Real.log z - Real.log y)
  have h3 : Real.exp (Real.log z - Real.log y) = z / y := by rw [Real.exp_sub, Real.exp_log hz, Real.exp_log hy]
  rw [h3] at h2
  calc _ = y * ((Real.log z - Real.log y) * ∫ t in (0 : ℝ)..1, Real.exp (t * (Real.log z - Real.log y))) := by ring
    _ = y * (z / y - 1) := by rw [h2]
    _ = _ := by field_simp

/-- `(X' - X - Λ d)²/Λ = Λ (λ - d)²` for positive numbers. -/
theorem sqTerm_pos {y z d : ℝ} (hy : 0 < y) (hz : 0 < z) :
    sqTerm y z d = ENNReal.ofReal (logMean y z * (Real.log z - Real.log y - d) ^ 2) := by
  have hL := logMean_pos hy hz
  unfold sqTerm
  rw [ite_eq_right (fun h => hy.ne' h.1), ite_eq_right (by rw [not_or, not_le, not_le]; exact ⟨hy, hz⟩)]
  congr 1
  rw [← logMean_mul_log hy hz]
  field_simp

/-- The entropy density of `e^d y` relative to `z` is at most a multiple of the square in the modified production. -/
theorem rel_le_sqTerm {y z d : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : |d| ≤ 1 / 2) :
    relDensityENN (Real.exp d * y) z ≤ 2 * sqTerm y z d := by
  rcases eq_or_lt_of_le hy with h | hy0
  · rw [← h, mul_zero]
    unfold relDensityENN sqTerm
    rw [ite_eq_left le_rfl]
    by_cases hz0 : z = 0
    · rw [hz0]; simp
    · rw [ite_eq_right (fun h => hz0 h.2), ite_eq_left (Or.inl le_rfl)]; simp
  have hE := Real.exp_pos d
  have ha0 : 0 < Real.exp d * y := mul_pos hE hy0
  rcases eq_or_lt_of_le hz with h | hz0
  · rw [← h]
    unfold sqTerm
    rw [ite_eq_right (fun h => hy0.ne' h.1), ite_eq_left (Or.inr le_rfl)]; simp
  rw [sqTerm_pos hy0 hz0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  unfold relDensityENN
  rw [ite_eq_right (not_le.mpr ha0), ite_eq_right (not_le.mpr hz0)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.log z - Real.log y - d := ⟨_, rfl⟩
  have hla : Real.log (Real.exp d * y) = d + Real.log y := by rw [Real.log_mul hE.ne' hy0.ne', Real.log_exp]
  have h1 : relDensity (Real.exp d * y) z = z - Real.exp d * y - Real.exp d * y * μ := by
    unfold relDensity
    rw [Real.log_div ha0.ne' hz0.ne', hla, hμ]; ring
  -- `h ≤ μ² L(e^d y, z)`
  have h2 := logMean_mul_log ha0 hz0
  rw [hla] at h2
  have h3 : Real.log z - (d + Real.log y) = μ := by rw [hμ]; ring
  rw [h3] at h2
  have h4 : z = Real.exp d * y * Real.exp μ := by
    have : Real.exp d * y = Real.exp (d + Real.log y) := by rw [Real.exp_add, Real.exp_log hy0]
    rw [this, ← Real.exp_add, hμ]
    nth_rewrite 1 [← Real.exp_log hz0]; congr 1; ring
  have h5 : z * (1 - μ) ≤ Real.exp d * y := by
    have h6 : Real.exp μ * (1 - μ) ≤ 1 := by
      have h7 : 1 - μ ≤ Real.exp (-μ) := by linarith [Real.add_one_le_exp (-μ)]
      calc Real.exp μ * (1 - μ) ≤ Real.exp μ * Real.exp (-μ) := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc z * (1 - μ) = Real.exp d * y * (Real.exp μ * (1 - μ)) := by nth_rewrite 1 [h4]; ring
      _ ≤ Real.exp d * y * 1 := mul_le_mul_of_nonneg_left h6 ha0.le
      _ = _ := mul_one _
  have h6 : relDensity (Real.exp d * y) z ≤ logMean (Real.exp d * y) z * μ ^ 2 := by
    rw [h1]
    have : logMean (Real.exp d * y) z * μ ^ 2 = (z - Real.exp d * y) * μ := by rw [← h2]; ring
    rw [this]; linarith
  -- `L(e^d y, z) ≤ 2 L(y, z)`
  have h7 : Real.exp |d| ≤ 2 := by
    have h8 := Real.exp_le_exp.mpr hd
    have h9 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h10 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos |d|]
  have h8 : logMean (Real.exp d * y) z ≤ 2 * logMean y z := by
    have h9 : logMean (Real.exp d * y) z ≤ logMean (Real.exp |d| * y) (Real.exp |d| * z) :=
      logMean_mono ha0.le hz (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self d)) hy)
        (le_mul_of_one_le_left hz (Real.one_le_exp (abs_nonneg d)))
    rw [logMean_smul (Real.exp_pos _) hy hz] at h9
    exact h9.trans (mul_le_mul_of_nonneg_right h7 (logMean_nonneg hy hz))
  rw [← hμ]
  calc _ ≤ logMean (Real.exp d * y) z * μ ^ 2 := h6
    _ ≤ 2 * logMean y z * μ ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
    _ = _ := by ring

/-! ### Taylor's formula at a pair with a bounded quotient -/

/-- `L₁ = ∫₀¹ (1 - t) e^{t d} dt` and `L₂ = e^{-d} ∫₀¹ t e^{t d} dt`, the partial derivatives of `L` at `(x₀, e^d x₀)`. -/
noncomputable def lmOne (d : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (t * d)

/-- The second partial derivative. -/
noncomputable def lmTwo (d : ℝ) : ℝ := Real.exp (-d) * ∫ t in (0 : ℝ)..1, t * Real.exp (t * d)

private lemma lm_int_t (d : ℝ) : IntervalIntegrable (fun t : ℝ => t * Real.exp (t * d)) volume 0 1 := by
  apply Continuous.intervalIntegrable; fun_prop

private lemma lm_int_s (d : ℝ) : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.exp (t * d)) volume 0 1 := by
  apply Continuous.intervalIntegrable; fun_prop

/-- `d² ∫₀¹ t e^{t d} dt = (d - 1) e^d + 1`. -/
private lemma lm_exp_two (d : ℝ) : d ^ 2 * (∫ t in (0 : ℝ)..1, t * Real.exp (t * d)) = (d - 1) * Real.exp d + 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t * d - 1) * Real.exp (t * d)) (d ^ 2 * (t * Real.exp (t * d))) t := fun t => by
    have h1 := ((hasDerivAt_id' t).mul_const d)
    refine ((h1.sub_const 1).mul h1.exp).congr_deriv ?_; ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t) ((lm_int_t d).const_mul _)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [h1]; simp

theorem lmOne_eq (d : ℝ) : d ^ 2 * lmOne d = Real.exp d - 1 - d := by
  have h1 : lmOne d = (∫ t in (0 : ℝ)..1, Real.exp (t * d)) - ∫ t in (0 : ℝ)..1, t * Real.exp (t * d) := by
    unfold lmOne
    rw [← intervalIntegral.integral_sub lm_int_exp (lm_int_t d)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h1, mul_sub, lm_exp_two, sq, mul_assoc, lm_exp_one]; ring

theorem lmTwo_eq (d : ℝ) : d ^ 2 * lmTwo d = Real.exp (-d) - 1 + d := by
  unfold lmTwo
  have h1 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = Real.exp (-d) * (d ^ 2 * ∫ t in (0 : ℝ)..1, t * Real.exp (t * d)) := by ring
    _ = (d - 1) * (Real.exp (-d) * Real.exp d) + Real.exp (-d) := by rw [lm_exp_two]; ring
    _ = _ := by rw [h1]; ring

private lemma lm_half {d : ℝ} (hd : |d| ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Real.exp (t * d) ≤ 2 := by
  have h1 : t * d ≤ 1 / 2 := by
    calc t * d ≤ t * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) ht.1
      _ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hd (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h9 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h10 := Real.exp_one_lt_d9
  have h8 := Real.exp_le_exp.mpr h1
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (t * d)]

theorem lmOne_bounds {d : ℝ} (hd : |d| ≤ 1 / 2) : 0 ≤ lmOne d ∧ lmOne d ≤ 2 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le
  · calc lmOne d ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one (lm_int_s d) intervalIntegrable_const fun t ht => ?_
          calc (1 - t) * Real.exp (t * d) ≤ 1 * 2 := mul_le_mul (by linarith [ht.1]) (lm_half hd ht) (Real.exp_pos _).le zero_le_one
            _ = 2 := one_mul _
      _ = 2 := by simp

theorem lmTwo_bounds {d : ℝ} (hd : |d| ≤ 1 / 2) : 0 ≤ lmTwo d ∧ lmTwo d ≤ 4 := by
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..1, t * Real.exp (t * d) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg ht.1 (Real.exp_pos _).le
  have h2 : (∫ t in (0 : ℝ)..1, t * Real.exp (t * d)) ≤ 2 := by
    calc _ ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one (lm_int_t d) intervalIntegrable_const fun t ht => ?_
          calc t * Real.exp (t * d) ≤ 1 * 2 := mul_le_mul ht.2 (lm_half hd ht) (Real.exp_pos _).le zero_le_one
            _ = 2 := one_mul _
      _ = 2 := by simp
  have h3 : Real.exp (-d) ≤ 2 := by
    have := lm_half (d := -d) (by rw [abs_neg]; exact hd) (t := 1) ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at this
  unfold lmTwo
  constructor
  · positivity
  · calc _ ≤ 2 * 2 := mul_le_mul h3 h2 h1 (by norm_num)
      _ = 4 := by norm_num

private lemma lm_log_abs {a : ℝ} (ha : |a - 1| ≤ 1 / 2) : |Real.log a| ≤ 2 * |a - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  have ha0 : 0 < a := by linarith
  have h3 := Real.log_le_sub_one_of_pos ha0
  have h4 := Real.one_sub_inv_le_log_of_pos ha0
  have h5 : -(2 * |a - 1|) ≤ 1 - a⁻¹ := by
    have h6 : 1 - a⁻¹ = (a - 1) / a := by field_simp
    rw [h6, le_div_iff₀ ha0]
    rcases abs_cases (a - 1) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7] <;> nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (a - 1), abs_nonneg (a - 1)]

private lemma lm_log_rem {a : ℝ} (ha : |a - 1| ≤ 1 / 2) : |a - 1 - Real.log a| ≤ 2 * (a - 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  have ha0 : 0 < a := by linarith
  have h3 := Real.log_le_sub_one_of_pos ha0
  have h4 := Real.one_sub_inv_le_log_of_pos ha0
  rw [abs_of_nonneg (by linarith)]
  have h5 : a - 1 - (1 - a⁻¹) = (a - 1) ^ 2 / a := by field_simp
  have h6 : (a - 1) ^ 2 / a ≤ 2 * (a - 1) ^ 2 := by
    rw [div_le_iff₀ ha0]; nlinarith [sq_nonneg (a - 1)]
  linarith

/-- Taylor's formula of the second order where both quotients are near one. -/
private lemma lm_taylor {d a b : ℝ} (hd : |d| ≤ 1 / 2) (ha : |a - 1| ≤ 1 / 2) (hb : |b - 1| ≤ 1 / 2) :
    |logMean a (Real.exp d * b) - logMean 1 (Real.exp d) - lmOne d * (a - 1) - lmTwo d * (Real.exp d * (b - 1))| ≤
      60 * ((a - 1) ^ 2 + (b - 1) ^ 2) := by
  have ha0 : 0 < a := by linarith [(abs_le.mp ha).1]
  have hb0 : 0 < b := by linarith [(abs_le.mp hb).1]
  have hE := Real.exp_pos d
  have hla := lm_log_abs ha
  have hlb := lm_log_abs hb
  have hra := lm_log_rem ha
  have hrb := lm_log_rem hb
  obtain ⟨p, hp⟩ : ∃ p, p = Real.log a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.log b := ⟨_, rfl⟩
  have e1 : logMean a (Real.exp d * b) = ∫ t in (0 : ℝ)..1, Real.exp (t * d) * Real.exp ((1 - t) * p + t * q) := by
    rw [logMean_integral ha0 (mul_pos hE hb0)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.log_mul hE.ne' hb0.ne', Real.log_exp, ← hp, ← hq]
    have h1 : a = Real.exp p := by rw [hp, Real.exp_log ha0]
    nth_rewrite 1 [h1]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : logMean 1 (Real.exp d) = ∫ t in (0 : ℝ)..1, Real.exp (t * d) := by
    rw [logMean_integral one_pos hE]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.log_exp, Real.log_one, sub_zero, one_mul]
  have e3 : lmTwo d * (Real.exp d * (b - 1)) = ∫ t in (0 : ℝ)..1, t * Real.exp (t * d) * (b - 1) := by
    rw [intervalIntegral.integral_mul_const]
    unfold lmTwo
    have h1 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = (Real.exp (-d) * Real.exp d) * (∫ t in (0 : ℝ)..1, t * Real.exp (t * d)) * (b - 1) := by ring
      _ = _ := by rw [h1, one_mul]
  have e4 : lmOne d * (a - 1) = ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (t * d) * (a - 1) := by
    rw [intervalIntegral.integral_mul_const]; rfl
  have i1 : IntervalIntegrable (fun t : ℝ => Real.exp (t * d) * Real.exp ((1 - t) * p + t * q)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun t : ℝ => t * Real.exp (t * d) * (b - 1)) volume 0 1 := (lm_int_t d).mul_const _
  have i4 : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.exp (t * d) * (a - 1)) volume 0 1 := (lm_int_s d).mul_const _
  rw [e1, e2, e3, e4, ← intervalIntegral.integral_sub i1 lm_int_exp, ← intervalIntegral.integral_sub (i1.sub lm_int_exp) i4,
    ← intervalIntegral.integral_sub ((i1.sub lm_int_exp).sub i4) i3]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |Real.exp (t * d) * Real.exp ((1 - t) * p + t * q) - Real.exp (t * d) - (1 - t) * Real.exp (t * d) * (a - 1) -
      t * Real.exp (t * d) * (b - 1)| ≤ 60 * ((a - 1) ^ 2 + (b - 1) ^ 2) := by
    intro t ht
    have ht0 := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    obtain ⟨s, hs⟩ : ∃ s, s = (1 - t) * p + t * q := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = |a - 1| := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = |b - 1| := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by rw [hA]; exact abs_nonneg _
    have hB0 : 0 ≤ B := by rw [hB]; exact abs_nonneg _
    rw [← hp, ← hA] at hla
    rw [← hq, ← hB] at hlb
    rw [← hp] at hra
    rw [← hq] at hrb
    rw [← hA] at ha
    rw [← hB] at hb
    have hA2 : (a - 1) ^ 2 = A ^ 2 := by rw [hA, sq_abs]
    have hB2 : (b - 1) ^ 2 = B ^ 2 := by rw [hB, sq_abs]
    rw [hA2] at hra ⊢
    rw [hB2] at hrb ⊢
    have hs1 : |s| ≤ (1 - t) * (2 * A) + t * (2 * B) := by
      rw [hs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg ht1]; exact mul_le_mul_of_nonneg_left hla ht1
      · rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left hlb ht0
    have hs2 : |s| ≤ 1 := by nlinarith
    have hs3 : s ^ 2 ≤ 8 * (A ^ 2 + B ^ 2) := by
      have h1 : |s| ≤ 2 * (A + B) := by nlinarith [mul_nonneg ht0 hA0, mul_nonneg ht1 hB0]
      have h2 : |s| ^ 2 ≤ (2 * (A + B)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      nlinarith [sq_nonneg (A - B)]
    have h4 := exp_rem_abs hs2
    have h5 : |Real.exp s - 1 - (1 - t) * (a - 1) - t * (b - 1)| ≤ 26 * (A ^ 2 + B ^ 2) := by
      have h6 : Real.exp s - 1 - (1 - t) * (a - 1) - t * (b - 1) =
          (Real.exp s - 1 - s) - (1 - t) * (a - 1 - p) - t * (b - 1 - q) := by rw [hs]; ring
      rw [h6]
      have c1 : |(1 - t) * (a - 1 - p)| ≤ 2 * A ^ 2 := by
        rw [abs_mul, abs_of_nonneg ht1]
        calc _ ≤ 1 * (2 * A ^ 2) := mul_le_mul (by linarith) hra (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have c2 : |t * (b - 1 - q)| ≤ 2 * B ^ 2 := by
        rw [abs_mul, abs_of_nonneg ht0]
        calc _ ≤ 1 * (2 * B ^ 2) := mul_le_mul ht.2 hrb (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have d1 := abs_le.mp h4
      have d2 := abs_le.mp c1
      have d3 := abs_le.mp c2
      rw [abs_le]
      constructor <;> nlinarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]
    have h7 : Real.exp (t * d) * Real.exp ((1 - t) * p + t * q) - Real.exp (t * d) - (1 - t) * Real.exp (t * d) * (a - 1) -
        t * Real.exp (t * d) * (b - 1) = Real.exp (t * d) * (Real.exp s - 1 - (1 - t) * (a - 1) - t * (b - 1)) := by rw [hs]; ring
    rw [h7, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 2 * (26 * (A ^ 2 + B ^ 2)) := mul_le_mul (lm_half hd ht) h5 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [sq_nonneg A, sq_nonneg B]
  have h8 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 60 * ((a - 1) ^ 2 + (b - 1) ^ 2))
    (f := fun t => Real.exp (t * d) * Real.exp ((1 - t) * p + t * q) - Real.exp (t * d) - (1 - t) * Real.exp (t * d) * (a - 1) -
      t * Real.exp (t * d) * (b - 1)) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]; exact hpt t (Ioc_subset_Icc_self ht))
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h8
  exact h8

/-- `𝗆(a, b) = min {(a - b)²/b, |a - b|}`. -/
noncomputable def mDist (a b : ℝ) : ℝ := min ((a - b) ^ 2 / b) |a - b|

theorem mDist_nonneg {a b : ℝ} (hb : 0 ≤ b) : 0 ≤ mDist a b := le_min (by positivity) (abs_nonneg _)

theorem mDist_far {a b : ℝ} (hb : 0 < b) (h : 1 / 2 * b ≤ |a - b|) : |a - b| ≤ 2 * mDist a b := by
  unfold mDist
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ?_ (by linarith [abs_nonneg (a - b)])
  rw [← sq_abs, mul_div_assoc', le_div_iff₀ hb]
  nlinarith [abs_nonneg (a - b)]

theorem mDist_near {a b : ℝ} (hb : 0 < b) (h : |a - b| ≤ b) : (a - b) ^ 2 / b ≤ mDist a b := by
  unfold mDist
  refine le_min le_rfl ?_
  rw [div_le_iff₀ hb, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The remainder of the second order at `(x₀, e^d x₀)` for all nonnegative numbers. -/
theorem logMean_remainder {d x x' x₀ : ℝ} (hd : |d| ≤ 1 / 2) (hx : 0 ≤ x) (hx' : 0 ≤ x') (h0 : 0 < x₀) :
    |logMean x x' - logMean x₀ (Real.exp d * x₀) - lmOne d * (x - x₀) - lmTwo d * (x' - Real.exp d * x₀)| ≤
      240 * (mDist x x₀ + mDist x' (Real.exp d * x₀)) := by
  have hE := Real.exp_pos d
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp d * x₀ := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hE2 : Real.exp d ≤ 2 := by have := lm_half hd (t := 1) ⟨zero_le_one, le_rfl⟩; rwa [one_mul] at this
  have hE3 : 1 / 2 ≤ Real.exp d := by
    have h1 : Real.exp (-d) ≤ 2 := by
      have := lm_half (d := -d) (by rw [abs_neg]; exact hd) (t := 1) ⟨zero_le_one, le_rfl⟩; rwa [one_mul] at this
    have h2 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  obtain ⟨o1, o2⟩ := lmOne_bounds hd
  obtain ⟨w1, w2⟩ := lmTwo_bounds hd
  have hmx := mDist_nonneg (a := x) h0.le
  have hmz := mDist_nonneg (a := x') hz0.le
  rw [← hz]
  by_cases hc : |x - x₀| ≤ 1 / 2 * x₀ ∧ |x' - z| ≤ 1 / 2 * z
  · obtain ⟨c1, c2⟩ := hc
    have ha : |x / x₀ - 1| ≤ 1 / 2 := by
      have : x / x₀ - 1 = (x - x₀) / x₀ := by field_simp
      rw [this, abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact c1
    have hb : |x' / z - 1| ≤ 1 / 2 := by
      have : x' / z - 1 = (x' - z) / z := by field_simp
      rw [this, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]; exact c2
    have h1 := lm_taylor hd ha hb
    have e1 : logMean x x' = x₀ * logMean (x / x₀) (Real.exp d * (x' / z)) := by
      rw [← logMean_smul h0 (by positivity) (by positivity)]
      congr 1
      · field_simp
      · rw [hz]; field_simp
    have e2 : logMean x₀ z = x₀ * logMean 1 (Real.exp d) := by
      rw [← logMean_smul h0 zero_le_one hE.le, mul_one, hz, mul_comm]
    have e3 : logMean x x' - logMean x₀ z - lmOne d * (x - x₀) - lmTwo d * (x' - z) =
        x₀ * (logMean (x / x₀) (Real.exp d * (x' / z)) - logMean 1 (Real.exp d) - lmOne d * (x / x₀ - 1) - lmTwo d * (Real.exp d * (x' / z - 1))) := by
      rw [e1, e2]
      have h2 : x₀ * (lmOne d * (x / x₀ - 1)) = lmOne d * (x - x₀) := by field_simp
      have h3 : x₀ * (lmTwo d * (Real.exp d * (x' / z - 1))) = lmTwo d * (x' - z) := by
        have : Real.exp d * x₀ * (x' / z - 1) = x' - z := by rw [← hz]; field_simp
        rw [← this]; ring
      linarith [h2, h3]
    rw [e3, abs_mul, abs_of_pos h0]
    have h4 : x₀ * (x / x₀ - 1) ^ 2 ≤ mDist x x₀ := by
      refine le_trans (le_of_eq ?_) (mDist_near h0 (by linarith)); field_simp
    have h5 : x₀ * (x' / z - 1) ^ 2 ≤ 2 * mDist x' z := by
      have h6 : z * (x' / z - 1) ^ 2 ≤ mDist x' z := by
        refine le_trans (le_of_eq ?_) (mDist_near hz0 (by linarith)); field_simp
      have h7 : x₀ ≤ 2 * z := by rw [hz]; nlinarith
      nlinarith [sq_nonneg (x' / z - 1)]
    calc x₀ * _ ≤ x₀ * (60 * ((x / x₀ - 1) ^ 2 + (x' / z - 1) ^ 2)) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = 60 * (x₀ * (x / x₀ - 1) ^ 2 + x₀ * (x' / z - 1) ^ 2) := by ring
      _ ≤ 60 * (mDist x x₀ + 2 * mDist x' z) := by linarith
      _ ≤ _ := by linarith
  · -- one of the differences is large
    have hL0 : logMean x₀ z ≤ x₀ + z := (logMean_le_max h0.le hz0.le).trans (max_le_add_of_nonneg h0.le hz0.le)
    have hL0' := logMean_nonneg h0.le hz0.le
    have hL : logMean x x' ≤ x + x' := (logMean_le_max hx hx').trans (max_le_add_of_nonneg hx hx')
    have hL' := logMean_nonneg hx hx'
    have hx2 : x ≤ x₀ + |x - x₀| := by linarith [le_abs_self (x - x₀)]
    have hz2 : x' ≤ z + |x' - z| := by linarith [le_abs_self (x' - z)]
    have hzx : z ≤ 2 * x₀ := by rw [hz]; nlinarith
    have hxz : x₀ ≤ 2 * z := by rw [hz]; nlinarith
    have b1 : |lmOne d * (x - x₀)| ≤ 2 * |x - x₀| := by rw [abs_mul, abs_of_nonneg o1]; exact mul_le_mul_of_nonneg_right o2 (abs_nonneg _)
    have b2 : |lmTwo d * (x' - z)| ≤ 4 * |x' - z| := by rw [abs_mul, abs_of_nonneg w1]; exact mul_le_mul_of_nonneg_right w2 (abs_nonneg _)
    have b3 : |logMean x x' - logMean x₀ z - lmOne d * (x - x₀) - lmTwo d * (x' - z)| ≤ x₀ + z + 3 * |x - x₀| + 5 * |x' - z| := by
      have d2 := abs_le.mp b1
      have d3 := abs_le.mp b2
      have n1 := abs_nonneg (x - x₀)
      have n2 := abs_nonneg (x' - z)
      rw [abs_le]
      constructor <;> linarith [d2.1, d2.2, d3.1, d3.2]
    refine b3.trans ?_
    rw [not_and_or, not_le, not_le] at hc
    -- each difference is large, or small in comparison with `x₀`
    have g1 : |x - x₀| ≤ 2 * mDist x x₀ ∨ |x - x₀| ≤ 1 / 2 * x₀ := by
      rcases le_total (1 / 2 * x₀) |x - x₀| with h | h
      · exact Or.inl (mDist_far h0 h)
      · exact Or.inr h
    have g2 : |x' - z| ≤ 2 * mDist x' z ∨ |x' - z| ≤ 1 / 2 * z := by
      rcases le_total (1 / 2 * z) |x' - z| with h | h
      · exact Or.inl (mDist_far hz0 h)
      · exact Or.inr h
    rcases hc with h | h
    · have h1 := mDist_far h0 h.le
      rcases g2 with h2 | h2 <;> linarith
    · have h1 := mDist_far hz0 h.le
      rcases g1 with h2 | h2 <;> linarith

/-- The logarithmic mean is Lipschitz continuous near pairs with a bounded quotient, see (3.8). -/
theorem logMean_lipschitz :
    ∃ C ≥ (1 : ℝ), ∀ x x' x₀ d : ℝ, 0 ≤ x → 0 ≤ x' → 0 < x₀ → |d| ≤ 1 / 2 →
      |logMean x x' - logMean x₀ (Real.exp d * x₀)| ≤ C * (|x - x₀| + |x' - Real.exp d * x₀|) := by
  refine ⟨244, by norm_num, fun x x' x₀ d hx hx' h0 hd => ?_⟩
  have h1 := logMean_remainder hd hx hx' h0
  obtain ⟨o1, o2⟩ := lmOne_bounds hd
  obtain ⟨w1, w2⟩ := lmTwo_bounds hd
  have b1 : |lmOne d * (x - x₀)| ≤ 2 * |x - x₀| := by rw [abs_mul, abs_of_nonneg o1]; exact mul_le_mul_of_nonneg_right o2 (abs_nonneg _)
  have b2 : |lmTwo d * (x' - Real.exp d * x₀)| ≤ 4 * |x' - Real.exp d * x₀| := by
    rw [abs_mul, abs_of_nonneg w1]; exact mul_le_mul_of_nonneg_right w2 (abs_nonneg _)
  have m1 : mDist x x₀ ≤ |x - x₀| := min_le_right _ _
  have m2 : mDist x' (Real.exp d * x₀) ≤ |x' - Real.exp d * x₀| := min_le_right _ _
  have d1 := abs_le.mp h1
  have d2 := abs_le.mp b1
  have d3 := abs_le.mp b2
  have n1 := abs_nonneg (x - x₀)
  have n2 := abs_nonneg (x' - Real.exp d * x₀)
  rw [abs_le]
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]

end HilbertExpansion
