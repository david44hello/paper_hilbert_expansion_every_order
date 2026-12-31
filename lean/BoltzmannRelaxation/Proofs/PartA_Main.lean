-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Proofs.PartA_Flux_Loss

@[expose] public section

/-!
# Tools along free paths

Product rule for absolutely continuous functions and inequalities of the type of Duhamel.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal Topology

/-! ### 1. Product a.e. helper, AC product rule, Duhamel inequality, and positive-part mild equation -/

/-- Product rule for absolutely continuous functions on `[a, t]` (proved via Fubini on `[a, t]²`):
if `y(s) = y(a) + ∫_a^s y'` and `w(s) = w(a) + ∫_a^s w'` with `y', w'` interval-integrable on `[a, t]`,
then `y(t) w(t) - y(a) w(a) = ∫_a^t (y'(s) w(s) + y(s) w'(s)) ds`. -/
theorem ac_prod_sub_eq_integral
    {a t : ℝ} (hat : a ≤ t)
    {y y' w w' : ℝ → ℝ}
    (hy' : IntervalIntegrable y' volume a t)
    (hw' : IntervalIntegrable w' volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ τ in a..s, y' τ)
    (hw : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, w' τ) :
    y t * w t - y a * w a = ∫ s in a..t, (y' s * w s + y s * w' s) := by
  let μ : Measure ℝ := volume.restrict (Ioc a t)
  have hy'_int : Integrable y' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hy'
  have hw'_int : Integrable w' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hw'
  -- Joint integrability of `(s, τ) ↦ y' s * w' τ` on `Ioc a t × Ioc a t`
  have hprod_int : Integrable (fun p : ℝ × ℝ => y' p.1 * w' p.2) (μ.prod μ) :=
    hy'_int.mul_prod hw'_int
  let T1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hT1_meas : MeasurableSet T1 := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hT2_meas : MeasurableSet T2 := isOpen_lt continuous_fst continuous_snd |>.measurableSet
  have hdisj : Disjoint T1 T2 :=
    Set.disjoint_left.mpr fun p hp1 hp2 => not_lt_of_ge (show p.2 ≤ p.1 from hp1) (show p.1 < p.2 from hp2)
  have hunion : T1 ∪ T2 = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, T1, T2, Set.mem_ofPred_eq]
    exact le_or_gt p.2 p.1
  have hT1_int : Integrable (T1.indicator (fun p : ℝ × ℝ => y' p.1 * w' p.2)) (μ.prod μ) :=
    hprod_int.indicator hT1_meas
  have hT2_int : Integrable (T2.indicator (fun p : ℝ × ℝ => y' p.1 * w' p.2)) (μ.prod μ) :=
    hprod_int.indicator hT2_meas
  -- Sum of integrals over `T1` and `T2` equals `(∫ y') * (∫ w')`
  have hsum_T :
      (∫ p : ℝ × ℝ, T1.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, T2.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      (∫ s in a..t, y' s) * (∫ τ in a..t, w' τ) := by
    rw [← integral_add hT1_int hT2_int]
    have hadd : (fun p : ℝ × ℝ =>
        T1.indicator (fun p => y' p.1 * w' p.2) p + T2.indicator (fun p => y' p.1 * w' p.2) p) =
        (fun p => y' p.1 * w' p.2) := by
      ext p
      have h1 := congrFun (Set.indicator_union_of_disjoint hdisj (fun p : ℝ × ℝ => y' p.1 * w' p.2)) p
      rw [hunion, Set.indicator_univ] at h1
      exact h1.symm
    rw [hadd, integral_prod_mul, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  -- Evaluate `∫_{T1}` by integrating `τ` first
  have hT1_eval :
      (∫ p : ℝ × ℝ, T1.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      ∫ s in Ioc a t, y' s * (∫ τ in a..s, w' τ) := by
    rw [integral_prod _ hT1_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hs.1), ← integral_const_mul]
    have hind : (fun τ : ℝ => T1.indicator (fun p => y' p.1 * w' p.2) (s, τ)) =
        (Iic s).indicator (fun τ => y' s * w' τ) := by
      ext τ; by_cases h : τ ≤ s <;> simp [T1, h]
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic s ∩ Ioc a t = Ioc a s := by
      ext τ; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2 hs.2⟩⟩
    rw [hinter]
  -- Evaluate `∫_{T2}` by integrating `s` first (swap)
  have hT2_eval :
      (∫ p : ℝ × ℝ, T2.indicator (fun p => y' p.1 * w' p.2) p ∂(μ.prod μ)) =
      ∫ τ in Ioc a t, (∫ s in a..τ, y' s) * w' τ := by
    rw [integral_prod_symm _ hT2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [intervalIntegral.integral_of_le (le_of_lt hτ.1), ← integral_mul_const]
    have hind : (fun s : ℝ => T2.indicator (fun p => y' p.1 * w' p.2) (s, τ)) =
        (Iio τ).indicator (fun s => y' s * w' τ) := by
      ext s; by_cases h : s < τ <;> simp [T2, h]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Iio τ ∩ Ioc a t = Ioo a τ := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans (le_of_lt h2) hτ.2⟩⟩
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  -- Put everything together
  have h1_int : Integrable (fun s => y' s * w a) μ := hy'_int.mul_const (w a)
  have h2_int : Integrable (fun s => y' s * ∫ τ in a..s, w' τ) μ := by
    have hw'_on : IntegrableOn w' (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hcont : ContinuousOn (fun s => ∫ τ in a..s, w' τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hw'_on
      rwa [uIcc_of_le hat] at this
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hy'_int.norm.const_mul (max M 0)).mono'
      (hy'_int.aestronglyMeasurable.mul
        ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hms : ‖∫ τ in a..s, w' τ‖ ≤ max M 0 :=
      le_trans (hM s (Ioc_subset_Icc_self hs)) (le_max_left _ _)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hms (norm_nonneg _)
  have h3_int : Integrable (fun s => y a * w' s) μ := hw'_int.const_mul (y a)
  have h4_int : Integrable (fun s => (∫ τ in a..s, y' τ) * w' s) μ := by
    have hy'_on : IntegrableOn y' (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hcont : ContinuousOn (fun s => ∫ τ in a..s, y' τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hy'_on
      rwa [uIcc_of_le hat] at this
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hw'_int.norm.const_mul (max M 0)).mono'
      (((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hw'_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hms : ‖∫ τ in a..s, y' τ‖ ≤ max M 0 :=
      le_trans (hM s (Ioc_subset_Icc_self hs)) (le_max_left _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hms (norm_nonneg _)
  have hrhs : (∫ s in a..t, (y' s * w s + y s * w' s)) =
      (∫ s in Ioc a t, y' s * w a) + (∫ s in Ioc a t, y' s * ∫ τ in a..s, w' τ) +
      (∫ s in Ioc a t, y a * w' s) + (∫ s in Ioc a t, (∫ τ in a..s, y' τ) * w' s) := by
    rw [intervalIntegral.integral_of_le hat]
    have hcongr : EqOn (fun s => y' s * w s + y s * w' s)
        (fun s => (y' s * w a + y' s * ∫ τ in a..s, w' τ) +
          (y a * w' s + (∫ τ in a..s, y' τ) * w' s)) (Ioc a t) := by
      intro s hs
      have hsI : s ∈ Icc a t := Ioc_subset_Icc_self hs
      dsimp only
      rw [hy s hsI, hw s hsI]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have h12 : Integrable (fun s => y' s * w a + y' s * ∫ τ in a..s, w' τ) μ := h1_int.add h2_int
    have h34 : Integrable (fun s => y a * w' s + (∫ τ in a..s, y' τ) * w' s) μ := h3_int.add h4_int
    change (∫ s, ((y' s * w a + y' s * ∫ τ in a..s, w' τ) +
      (y a * w' s + (∫ τ in a..s, y' τ) * w' s)) ∂μ) = _
    rw [integral_add h12 h34, integral_add h1_int h2_int, integral_add h3_int h4_int]
    dsimp only [μ]
    ring
  rw [hrhs, ← hT1_eval, ← hT2_eval]
  have h1_val : (∫ s in Ioc a t, y' s * w a) = (∫ s in a..t, y' s) * w a := by
    rw [integral_mul_const, intervalIntegral.integral_of_le hat]
  have h3_val : (∫ s in Ioc a t, y a * w' s) = y a * (∫ s in a..t, w' s) := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hat]
  rw [h1_val, h3_val, hy t ⟨hat, le_rfl⟩, hw t ⟨hat, le_rfl⟩]
  linarith [hsum_T]

/-- **Duhamel / integrating-factor inequality along characteristics:**
If `y(s) = y(a) + ∫_a^s (P(τ) - N(τ) y(τ)) dτ` on `[a, t]` with `N ≥ 0`, `h ≥ 0`, `A ≥ 0`,
and `P(τ) ≤ A N(τ) + h(τ)` for a.e. `τ ∈ [a, t]`, then
`y(t) ≤ y(a) exp(-∫_a^t N) + A (1 - exp(-∫_a^t N)) + ∫_a^t h`. -/
theorem duhamel_ineq_ac
    {a t A : ℝ} (hat : a ≤ t) (_hA : 0 ≤ A)
    {y P N h : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc a t, 0 ≤ N τ)
    (hh_nn : ∀ τ ∈ Icc a t, 0 ≤ h τ)
    (hN_int : IntervalIntegrable N volume a t)
    (hP_int : IntervalIntegrable P volume a t)
    (hNy_int : IntervalIntegrable (fun τ => N τ * y τ) volume a t)
    (hh_int : IntervalIntegrable h volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ τ in a..s, (P τ - N τ * y τ))
    (hbound : ∀ᵐ τ ∂volume.restrict (Icc a t), P τ ≤ A * N τ + h τ) :
    y t ≤ y a * Real.exp (-(∫ τ in a..t, N τ)) +
      A * (1 - Real.exp (-(∫ τ in a..t, N τ))) +
      ∫ τ in a..t, h τ := by
  let E : ℝ → ℝ := fun s => ∫ τ in a..s, N τ
  let w : ℝ → ℝ := fun s => Real.exp (E s)
  have hE_nn : ∀ s ∈ Icc a t, 0 ≤ E s := by
    intro s hs
    dsimp [E]
    exact intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_le : ∀ s ∈ Icc a t, E s ≤ E t := by
    intro s hs
    dsimp [E]
    have h1 : IntervalIntegrable N volume a s :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable N volume s t :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hrem : 0 ≤ ∫ τ in s..t, N τ :=
      intervalIntegral.integral_nonneg hs.2 fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hE_cont : ContinuousOn E (Icc a t) := by
    have hN_on : IntegrableOn N (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have := intervalIntegral.continuousOn_primitive_interval hN_on
    rwa [uIcc_of_le hat] at this
  have hw_cont : ContinuousOn w (Icc a t) := Real.continuous_exp.comp_continuousOn hE_cont
  -- `w(s) = 1 + ∫_a^s (N τ * w τ)` via `ac_comp_sub_eq_integral`
  have hw_eq : ∀ s ∈ Icc a t, w s = w a + ∫ τ in a..s, N τ * w τ := by
    intro s hs
    have hE_s_int : IntervalIntegrable N volume a s :=
      hN_int.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hcomp := ac_comp_sub_eq_integral (a := a) (t := s) (c := 1) (B := E t + 1)
      hs.1 zero_lt_one (by linarith [hE_nn t ⟨hat, le_rfl⟩])
      (g := fun u => E u + 1) (q := N)
      (Ψ := fun z => Real.exp (z - 1)) (Ψ' := fun z => Real.exp (z - 1))
      hE_s_int
      (fun u _ => by dsimp [E]; simp [add_comm])
      (fun u hu => ⟨by linarith [hE_nn u ⟨hu.1, le_trans hu.2 hs.2⟩],
                    by linarith [hE_le u ⟨hu.1, le_trans hu.2 hs.2⟩]⟩)
      (fun z _ => by simpa using ((hasDerivAt_id z).sub_const 1).exp)
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
    have hwa : w a = 1 := by simp [w, E]
    have hrew : (fun τ => Real.exp (E τ + 1 - 1) * N τ) = (fun τ => N τ * w τ) := by
      ext τ; simp [w, mul_comm]
    rw [hrew] at hcomp
    simp only [add_sub_cancel_right] at hcomp
    change w s - Real.exp (E a) = ∫ τ in a..s, N τ * w τ at hcomp
    linarith
  have hw'_int : IntervalIntegrable (fun τ => N τ * w τ) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hN_on : IntegrableOn N (Icc a t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hN_int
    refine (hN_on.norm.const_mul (Real.exp (E t))).mono'
      (hN_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hprod := ac_prod_sub_eq_integral hat (hP_int.sub hNy_int) hw'_int hy hw_eq
  have hcancel : (fun s => (P s - N s * y s) * w s + y s * (N s * w s)) = (fun s => P s * w s) := by
    ext s; ring
  rw [hcancel] at hprod
  -- Bound `∫_a^t P s * w s ≤ A * (w t - 1) + w t * ∫_a^t h s`
  have hPw_int : IntervalIntegrable (fun s => P s * w s) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hP_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hP_int
    refine (hP_on.norm.const_mul (Real.exp (E t))).mono'
      (hP_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hhw_int : IntervalIntegrable (fun s => h s * w s) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hh_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hh_int
    refine (hh_on.norm.const_mul (Real.exp (E t))).mono'
      (hh_on.aestronglyMeasurable.mul (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le τ hτ)) (norm_nonneg _)
  have hmono : (∫ s in a..t, P s * w s) ≤ ∫ s in a..t, (A * (N s * w s) + h s * w s) := by
    rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hPw_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp ((hw'_int.const_mul A).add hhw_int)) ?_
    have hae := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hbound
    filter_upwards [hae] with τ hτ
    have hwpos : 0 ≤ w τ := (Real.exp_pos _).le
    nlinarith
  have hhw_le : (∫ s in a..t, h s * w s) ≤ w t * ∫ s in a..t, h s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hat hhw_int (hh_int.const_mul (w t)) fun τ hτ => ?_
    have := Real.exp_le_exp.mpr (hE_le τ hτ)
    have hh0 := hh_nn τ hτ
    nlinarith
  have hwt_eq : ∫ τ in a..t, N τ * w τ = w t - 1 := by
    have h1 := hw_eq t ⟨hat, le_rfl⟩
    have hwa : w a = 1 := by simp [w, E]
    linarith
  have hwa : w a = 1 := by simp [w, E]
  have hstep : y t * w t - y a ≤ A * (w t - 1) + w t * ∫ τ in a..t, h τ := by
    rw [intervalIntegral.integral_add (hw'_int.const_mul A) hhw_int,
      intervalIntegral.integral_const_mul, hwt_eq] at hmono
    rw [hwa, mul_one] at hprod
    linarith
  -- Multiply by `exp(-E t) > 0`
  have hexp_pos : 0 < Real.exp (-E t) := Real.exp_pos _
  have hmul : (y t * w t) * Real.exp (-E t) ≤
      (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t) :=
    mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
  have hcancel_exp : w t * Real.exp (-E t) = 1 := by
    dsimp [w]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlhs : (y t * w t) * Real.exp (-E t) = y t := by
    rw [mul_assoc, hcancel_exp, mul_one]
  have hrhs : (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t) =
      y a * Real.exp (-E t) + A * (1 - Real.exp (-E t)) + ∫ τ in a..t, h τ := by
    calc (y a + A * (w t - 1) + w t * ∫ τ in a..t, h τ) * Real.exp (-E t)
        = y a * Real.exp (-E t) + A * (w t * Real.exp (-E t) - Real.exp (-E t)) +
          (w t * Real.exp (-E t)) * ∫ τ in a..t, h τ := by ring
      _ = y a * Real.exp (-E t) + A * (1 - Real.exp (-E t)) + ∫ τ in a..t, h τ := by
          rw [hcancel_exp, one_mul]
  linarith

/-- Symmetric indicator for the chain rule on `z ↦ max (z - c) 0`:
equals `1` for `z > c`, `1/2` for `z = c`, and `0` for `z < c`. -/
noncomputable def posPartDeriv (c z : ℝ) : ℝ :=
  if c < z then 1 else if z = c then (1 / 2 : ℝ) else 0

lemma abs_posPartDeriv_le_one (c z : ℝ) : |posPartDeriv c z| ≤ 1 := by
  unfold posPartDeriv
  split_ifs <;> norm_num

/-- Exact mild equation for the positive part `max (g s - c) 0` of an AC function
`g(s) = g(a) + ∫_a^s q(τ) dτ` (proved via the smooth approximation `((z - c) + √((z - c)² + ε²))/2`
and Dominated Convergence, requiring no Stampacchia level-set lemma). -/
theorem ac_pos_part_sub_eq_integral
    {a t : ℝ} (hat : a ≤ t) (c : ℝ)
    {g q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a t)
    (hg : ∀ s ∈ Icc a t, g s = g a + ∫ τ in a..s, q τ) :
    IntervalIntegrable (fun τ => posPartDeriv c (g τ) * q τ) volume a t ∧
    max (g t - c) 0 - max (g a - c) 0 = ∫ τ in a..t, posPartDeriv c (g τ) * q τ := by
  have hg_cont : ContinuousOn g (Icc a t) := by
    have hq_on : IntegrableOn q (uIcc a t) volume := by
      rwa [uIcc_of_le hat, ← intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    have hprim : ContinuousOn (fun s => ∫ τ in a..s, q τ) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval hq_on
      rwa [uIcc_of_le hat] at this
    exact (continuousOn_const.add hprim).congr fun s hs => hg s hs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_bd : ∀ s ∈ Icc a t, 1 ≤ g s + (|M| + 1) ∧ g s + (|M| + 1) ≤ 2 * |M| + 1 := by
    intro s hs
    have h1 : |g s| ≤ M := by simpa [Real.norm_eq_abs] using hM s hs
    have h2 : M ≤ |M| := le_abs_self M
    have h3 : -|M| ≤ g s ∧ g s ≤ |M| := abs_le.mp (le_trans h1 h2)
    constructor <;> linarith
  -- Smooth approximation `φ_n(z) = ((z - c) + √((z - c)² + ε_n²)) / 2`, `ε_n = 1/(n+1)`
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  let φ : ℕ → ℝ → ℝ := fun n z => ((z - c) + Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2
  let φ' : ℕ → ℝ → ℝ := fun n z => (1 + (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2
  have hφ_deriv : ∀ n z, HasDerivAt (φ n) (φ' n z) z := by
    intro n z
    have hpos : 0 < (z - c) ^ 2 + (ε n) ^ 2 := by have := hε_pos n; positivity
    have hsub : HasDerivAt (fun u : ℝ => u - c) 1 z := (hasDerivAt_id z).sub_const c
    have hsq : HasDerivAt (fun u : ℝ => (u - c) ^ 2 + (ε n) ^ 2) (2 * (z - c)) z := by
      have h1 := hsub.pow 2
      convert h1.add_const ((ε n) ^ 2) using 1; ring
    have hrt : HasDerivAt (fun u : ℝ => Real.sqrt ((u - c) ^ 2 + (ε n) ^ 2))
        ((z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) z := by
      have hpow_d := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hpos))
      have heq_f : (fun u : ℝ => Real.sqrt ((u - c) ^ 2 + (ε n) ^ 2)) =
          fun u => ((u - c) ^ 2 + (ε n) ^ 2) ^ (1 / 2 : ℝ) := by
        ext u; exact Real.sqrt_eq_rpow _
      rw [heq_f]
      convert hpow_d using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
      have hrt_ne : Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    exact (hsub.add hrt).div_const 2
  have hφ'_cont : ∀ n, Continuous (φ' n) := by
    intro n
    have hpos : ∀ z : ℝ, Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) ≠ 0 := fun z =>
      ne_of_gt (Real.sqrt_pos.mpr (by have := hε_pos n; positivity))
    exact (continuous_const.add ((continuous_id.sub continuous_const).div
      (Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).pow 2).add continuous_const))
      hpos)).div_const 2
  -- Apply `ac_comp_sub_eq_integral` to `g + (|M| + 1)`
  have hstep : ∀ n : ℕ,
      φ n (g t) - φ n (g a) = ∫ τ in a..t, φ' n (g τ) * q τ := by
    intro n
    let sh : ℝ := |M| + 1
    have hcomp := ac_comp_sub_eq_integral (a := a) (t := t) (c := 1) (B := 2 * |M| + 1)
      hat zero_lt_one (by linarith [abs_nonneg M])
      (g := fun s => g s + sh) (q := q)
      (Ψ := (φ n) ∘ fun z => z - sh) (Ψ' := fun z => φ' n (z - sh))
      hq
      (fun s hs => by rw [hg s hs]; ring)
      hg_bd
      (fun z _ => by
        have hcomp_d := (hφ_deriv n (z - sh)).comp z ((hasDerivAt_id' z).sub_const sh)
        rwa [mul_one] at hcomp_d)
      ((hφ'_cont n).comp (continuous_id.sub continuous_const)).continuousOn
    simpa [sh, Function.comp] using hcomp
  -- Pointwise convergence `φ n z → max (z - c) 0`
  have hφ_lim : ∀ z : ℝ, Tendsto (fun n => φ n z) atTop (nhds (max (z - c) 0)) := by
    intro z
    have hε0 : Tendsto ε atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun n => (z - c) ^ 2 + (ε n) ^ 2) atTop (nhds ((z - c) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε0.pow 2)
    have hrt : Tendsto (fun n => Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds |z - c|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.continuous_sqrt.tendsto _).comp hsq
    have hcomb : Tendsto (fun n => ((z - c) + Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) / 2)
        atTop (nhds (((z - c) + |z - c|) / 2)) :=
      (tendsto_const_nhds.add hrt).div_const 2
    have hmax : ((z - c) + |z - c|) / 2 = max (z - c) 0 := by
      rcases le_total (z - c) 0 with hle | hge
      · rw [abs_of_nonpos hle, max_eq_right hle]; ring
      · rw [abs_of_nonneg hge, max_eq_left hge]; ring
    rwa [hmax] at hcomb
  -- Pointwise convergence `φ' n z → posPartDeriv c z`
  have hφ'_lim : ∀ z : ℝ, Tendsto (fun n => φ' n z) atTop (nhds (posPartDeriv c z)) := by
    intro z
    have hε0 : Tendsto ε atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsq : Tendsto (fun n => (z - c) ^ 2 + (ε n) ^ 2) atTop (nhds ((z - c) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε0.pow 2)
    have hrt : Tendsto (fun n => Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds |z - c|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.continuous_sqrt.tendsto _).comp hsq
    unfold posPartDeriv
    split_ifs with hgt heq
    · have hpos : 0 < z - c := sub_pos.mpr hgt
      have habs : |z - c| = z - c := abs_of_pos hpos
      rw [habs] at hrt
      have hdiv : Tendsto (fun n => (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := z - c)).div hrt (ne_of_gt hpos)
        rw [div_self (ne_of_gt hpos)] at h
        exact h
      have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).div_const 2
      simpa [φ'] using hcomb
    · subst heq
      have hconst : (fun n => φ' n z) = fun _ => (1 / 2 : ℝ) := by
        ext n; simp [φ']
      rw [hconst]; exact tendsto_const_nhds
    · have hlt : z < c := lt_of_le_of_ne (le_of_not_gt hgt) heq
      have hneg : z - c < 0 := sub_neg.mpr hlt
      have habs : |z - c| = -(z - c) := abs_of_neg hneg
      rw [habs] at hrt
      have hdiv : Tendsto (fun n => (z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)) atTop (nhds (-1)) := by
        have hne : -(z - c) ≠ 0 := by linarith
        have hrat : (z - c) / -(z - c) = -1 := by field_simp
        have h := (tendsto_const_nhds (x := z - c)).div hrt hne
        rw [hrat] at h
        exact h
      have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).div_const 2
      simpa [φ'] using hcomb
  -- Uniform bound `|φ' n z| ≤ 1`
  have hφ'_bd : ∀ n z, |φ' n z| ≤ 1 := by
    intro n z
    have hpos : 0 < Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) :=
      Real.sqrt_pos.mpr (by have := hε_pos n; positivity)
    have hle : |z - c| ≤ Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
    have hdiv : |(z - c) / Real.sqrt ((z - c) ^ 2 + (ε n) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact hle
    have ⟨h1, h2⟩ := abs_le.mp hdiv
    dsimp [φ']
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Dominated convergence on `Ioc a t`
  let μ : Measure ℝ := volume.restrict (Ioc a t)
  have hq_int : Integrable q μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq
  have hmeas_n : ∀ n, AEStronglyMeasurable (fun τ => φ' n (g τ) * q τ) μ := fun n =>
    (((hφ'_cont n).comp_continuousOn hg_cont).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.mul hq_int.aestronglyMeasurable
  have hmeas_lim : AEStronglyMeasurable (fun τ => posPartDeriv c (g τ) * q τ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n
      (Eventually.of_forall fun τ => (hφ'_lim (g τ)).mul_const (q τ))
  have hint_lim : Integrable (fun τ => posPartDeriv c (g τ) * q τ) μ := by
    refine hq_int.norm.mono' hmeas_lim (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |posPartDeriv c (g τ)| * ‖q τ‖ ≤ 1 * ‖q τ‖ :=
          mul_le_mul_of_nonneg_right (abs_posPartDeriv_le_one c (g τ)) (norm_nonneg _)
      _ = ‖q τ‖ := one_mul _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr hint_lim, ?_⟩
  have hdom : Tendsto (fun n => ∫ τ in Ioc a t, φ' n (g τ) * q τ) atTop
      (nhds (∫ τ in Ioc a t, posPartDeriv c (g τ) * q τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun τ => ‖q τ‖) hmeas_n hq_int.norm ?_
      (Eventually.of_forall fun τ => (hφ'_lim (g τ)).mul_const (q τ))
    intro n
    refine Eventually.of_forall fun τ => ?_
    rw [norm_mul, Real.norm_eq_abs]
    calc |φ' n (g τ)| * ‖q τ‖ ≤ 1 * ‖q τ‖ :=
          mul_le_mul_of_nonneg_right (hφ'_bd n (g τ)) (norm_nonneg _)
      _ = ‖q τ‖ := one_mul _
  have hlim_lhs : Tendsto (fun n => φ n (g t) - φ n (g a)) atTop
      (nhds (max (g t - c) 0 - max (g a - c) 0)) :=
    (hφ_lim (g t)).sub (hφ_lim (g a))
  have hstep' : ∀ n, φ n (g t) - φ n (g a) = ∫ τ in Ioc a t, φ' n (g τ) * q τ := by
    intro n; rw [hstep n, intervalIntegral.integral_of_le hat]
  simp_rw [hstep'] at hlim_lhs
  rw [intervalIntegral.integral_of_le hat]
  exact tendsto_nhds_unique hlim_lhs hdom

/-! ### 2. `Q⁺` finiteness, symmetry, splitting, and Gaussian square-root bound -/

/-- If `g, h ≥ 0` are measurable and `‖⟨·⟩^p g‖_∞, ‖⟨·⟩^p h‖_∞ < ∞` with `p > 6`, then
`∫⁻ v, QplusENN g h v < ⊤`, and in particular `QplusENN g h v < ⊤` for a.e. `v ∈ ℝ³`. -/
lemma lintegral_QplusENN_lt_top_of_weightedSup
    {p : ℝ} (hp : 6 < p) {g h : Vec3 → ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ v, 0 ≤ g v) (hh_nn : ∀ v, 0 ≤ h v)
    (hg_bd : weightedSupENNVel p g < ⊤) (hh_bd : weightedSupENNVel p h < ⊤) :
    (∫⁻ v : Vec3, QplusENN g h v) < ⊤ := by
  set Mg : ℝ := weightedNormVel p g
  set Mh : ℝ := weightedNormVel p h
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMh_nn : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hg_ae : ∀ᵐ u : Vec3 ∂volume, ang u ^ p * g u ≤ Mg := by
    filter_upwards [ae_le_essSup (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |g u|)) (μ := volume)]
      with u hu
    rw [abs_of_nonneg (hg_nn u)] at hu
    have h1 : ENNReal.ofReal (ang u ^ p * g u) ≤ ENNReal.ofReal Mg := by
      change ENNReal.ofReal (ang u ^ p * g u) ≤ ENNReal.ofReal (weightedSupENNVel p g).toReal
      rwa [ENNReal.ofReal_toReal hg_bd.ne]
    exact (ENNReal.ofReal_le_ofReal_iff hMg_nn).mp h1
  have hh_ae : ∀ᵐ u : Vec3 ∂volume, ang u ^ p * h u ≤ Mh := by
    filter_upwards [ae_le_essSup (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|)) (μ := volume)]
      with u hu
    rw [abs_of_nonneg (hh_nn u)] at hu
    have h1 : ENNReal.ofReal (ang u ^ p * h u) ≤ ENNReal.ofReal Mh := by
      change ENNReal.ofReal (ang u ^ p * h u) ≤ ENNReal.ofReal (weightedSupENNVel p h).toReal
      rwa [ENNReal.ofReal_toReal hh_bd.ne]
    exact (ENNReal.ofReal_le_ofReal_iff hMh_nn).mp h1
  have hrew : (∫⁻ v : Vec3, QplusENN g h v) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb := by
    unfold QplusENN
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hrew]
  have hexch := collision_exchange_lintegral
    (fun _ _ v' w' => ENNReal.ofReal (g v' * h w'))
    (ENNReal.measurable_ofReal.comp ((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
      (hh_meas.comp (measurable_snd.comp measurable_snd))))
  rw [hexch]
  have hinner : ∀ v w : Vec3,
      (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * h w) ∂sphereProb) =
      ENNReal.ofReal (‖v - w‖ * (g v * h w)) := by
    intro v w
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (norm_nonneg _)]
  simp_rw [hinner]
  have hbound : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * h w))) ≤
      ENNReal.ofReal (2 * Mg * Mh) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
        (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
    have hsplit : ENNReal.ofReal (2 * Mg * Mh) *
          (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
          (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) =
        ∫⁻ v : Vec3, ∫⁻ w : Vec3,
          ENNReal.ofReal (2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1))) := by
      have hm1 : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-(p - 1)))) := by
        unfold ang angR; fun_prop
      calc ENNReal.ofReal (2 * Mg * Mh) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1))))
          = (∫⁻ v : Vec3, ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
              rw [lintegral_const_mul _ hm1]
        _ = ∫⁻ v : Vec3, (ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) *
              (∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(p - 1)))) := by
              have hm2 : Measurable (fun v : Vec3 => ENNReal.ofReal (2 * Mg * Mh) * ENNReal.ofReal (ang v ^ (-(p - 1)))) :=
                measurable_const.mul hm1
              exact (lintegral_mul_const _ hm2).symm
        _ = ∫⁻ v : Vec3, ∫⁻ w : Vec3,
              ENNReal.ofReal (2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1))) := by
              refine lintegral_congr fun v => ?_
              rw [← lintegral_const_mul _ hm1]
              refine lintegral_congr fun w => ?_
              have h1 : 0 ≤ 2 * Mg * Mh := by positivity
              have h2 : 0 ≤ ang v ^ (-(p - 1)) := by have := ang_pos v; positivity
              rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
    rw [hsplit]
    refine lintegral_mono_ae ?_
    filter_upwards [hg_ae] with v hv
    refine lintegral_mono_ae ?_
    filter_upwards [hh_ae] with w hw
    refine ENNReal.ofReal_le_ofReal ?_
    have hvw := norm_sub_le_two_ang_mul v w
    have hgv : g v ≤ Mg * ang v ^ (-p) := by
      have hpos : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hv
    have hhw : h w ≤ Mh * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hw
    have hang_v : ang v * ang v ^ (-p) = ang v ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos v).le (by linarith : (1 : ℝ) + -p ≠ 0)]
      ring_nf
    have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]
      ring_nf
    have hprod_le : g v * h w ≤ (Mg * ang v ^ (-p)) * (Mh * ang w ^ (-p)) :=
      mul_le_mul hgv hhw (hh_nn w) (mul_nonneg hMg_nn (Real.rpow_nonneg (ang_pos v).le _))
    calc ‖v - w‖ * (g v * h w)
        ≤ (2 * ang v * ang w) * ((Mg * ang v ^ (-p)) * (Mh * ang w ^ (-p))) :=
          mul_le_mul hvw hprod_le (mul_nonneg (hg_nn v) (hh_nn w))
            (by have := ang_pos v; have := ang_pos w; positivity)
      _ = 2 * Mg * Mh * (ang v * ang v ^ (-p)) * (ang w * ang w ^ (-p)) := by ring
      _ = 2 * Mg * Mh * ang v ^ (-(p - 1)) * ang w ^ (-(p - 1)) := by rw [hang_v, hang_w]
  refine lt_of_le_of_lt hbound ?_
  have hfin : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) hfin

/-- `Qplus g h v = (QplusENN g h v).toReal` whenever `g, h ≥ 0` are measurable and
`QplusENN g h v < ⊤`. -/
lemma Qplus_eq_toReal_QplusENN
    {g h : Vec3 → ℝ} (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ v, 0 ≤ g v) (hh_nn : ∀ v, 0 ≤ h v) {v : Vec3}
    (hfin : QplusENN g h v < ⊤) :
    Qplus g h v = (QplusENN g h v).toReal := by
  let F : Vec3 × Sphere2 → ℝ := fun p => ‖v - p.1‖ * (g (vPost v p.1 p.2.1) * h (wPost v p.1 p.2.1))
  have hF_meas : Measurable F := by
    dsimp only [F]; unfold vPost wPost
    exact (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul
      ((hg_meas.comp (by fun_prop)).mul (hh_meas.comp (by fun_prop)))
  have hF_nn : ∀ p : Vec3 × Sphere2, 0 ≤ F p := fun p =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg_nn _) (hh_nn _))
  have hF_int : Integrable F ((volume : Measure Vec3).prod sphereProb) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∀ p : Vec3 × Sphere2, ‖F p‖ₑ = ENNReal.ofReal (F p) := fun p => by
      rw [Real.eNorm_eq_ofReal (hF_nn p)]
    simp_rw [hnorm]
    rw [MeasureTheory.lintegral_prod (fun p : Vec3 × Sphere2 => ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
    exact hfin
  have hprod_eq : Qplus g h v = ∫ p : Vec3 × Sphere2, F p ∂((volume : Measure Vec3).prod sphereProb) :=
    (integral_prod F hF_int).symm
  rw [hprod_eq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn)
    hF_meas.aestronglyMeasurable]
  congr 1
  rw [MeasureTheory.lintegral_prod (fun p : Vec3 × Sphere2 => ENNReal.ofReal (F p))
    (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable]
  rfl

/-- Symmetry `QplusENN h g v = QplusENN g h v` via `σ ↦ -σ` on `𝕊²`. -/
lemma QplusENN_symm (g h : Vec3 → ℝ) (v : Vec3) :
    QplusENN h g v = QplusENN g h v := by
  unfold QplusENN
  refine lintegral_congr fun w => ?_
  let negR : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have hmp_area := sphereArea_isometry_invariant negR
  let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
  have hfNeg_meas : Measurable fNeg :=
    (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hfNeg_emb : MeasurableEmbedding fNeg :=
    (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
  have hmp_prob : MeasurePreserving fNeg sphereProb sphereProb := by
    refine ⟨hfNeg_meas, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1
      exact hmp_area.map_eq
    · exact hfNeg_meas.aemeasurable
  rw [← hmp_prob.lintegral_comp_emb hfNeg_emb]
  refine lintegral_congr fun σ => ?_
  have hv' : vPost v w (fNeg σ).1 = wPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  have hw' : wPost v w (fNeg σ).1 = vPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  rw [hv', hw', mul_comm (h (wPost v w σ.1))]

/-- Pointwise splitting `Qplus f f v ≤ Qplus G G v + 2 * (QplusENN F G v).toReal + Qplus F F v`
for a.e. `v` whenever `0 ≤ f ≤ G + F` and `f, G, F` have finite `‖·‖_p`. -/
lemma Qplus_le_split_ae
    {p : ℝ} (hp : 6 < p) {f G F : Vec3 → ℝ}
    (hf_meas : Measurable f) (hG_meas : Measurable G) (hF_meas : Measurable F)
    (hf_nn : ∀ v, 0 ≤ f v) (hG_nn : ∀ v, 0 ≤ G v) (hF_nn : ∀ v, 0 ≤ F v)
    (hle : ∀ v, f v ≤ G v + F v)
    (hf_bd : weightedSupENNVel p f < ⊤) (hG_bd : weightedSupENNVel p G < ⊤)
    (hF_bd : weightedSupENNVel p F < ⊤) :
    ∀ᵐ v : Vec3 ∂volume,
      Qplus f f v ≤ Qplus G G v + 2 * (QplusENN F G v).toReal + Qplus F F v := by
  have hm_Q : ∀ (a b : Vec3 → ℝ), Measurable a → Measurable b → Measurable (QplusENN a b) := by
    intro a b ha hb
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
    have hm2 : Measurable (fun vw : Vec3 × Vec3 =>
        ∫⁻ σ : Sphere2, ENNReal.ofReal (‖vw.1 - vw.2‖ * (a (vPost vw.1 vw.2 σ.1) * b (wPost vw.1 vw.2 σ.1))) ∂sphereProb) :=
      hm1.lintegral_prod_right'
    exact hm2.lintegral_prod_right'
  have hff_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN f f v < ⊤ :=
    ae_lt_top (hm_Q f f hf_meas hf_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hf_meas hf_meas hf_nn hf_nn hf_bd hf_bd).ne
  have hGG_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN G G v < ⊤ :=
    ae_lt_top (hm_Q G G hG_meas hG_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hG_meas hG_meas hG_nn hG_nn hG_bd hG_bd).ne
  have hFG_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN F G v < ⊤ :=
    ae_lt_top (hm_Q F G hF_meas hG_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hF_meas hG_meas hF_nn hG_nn hF_bd hG_bd).ne
  have hFF_ae : ∀ᵐ v : Vec3 ∂volume, QplusENN F F v < ⊤ :=
    ae_lt_top (hm_Q F F hF_meas hF_meas) (lintegral_QplusENN_lt_top_of_weightedSup hp hF_meas hF_meas hF_nn hF_nn hF_bd hF_bd).ne
  filter_upwards [hff_ae, hGG_ae, hFG_ae, hFF_ae] with v hff hGG hFG hFF
  rw [Qplus_eq_toReal_QplusENN hf_meas hf_meas hf_nn hf_nn hff,
      Qplus_eq_toReal_QplusENN hG_meas hG_meas hG_nn hG_nn hGG,
      Qplus_eq_toReal_QplusENN hF_meas hF_meas hF_nn hF_nn hFF]
  have hGF : QplusENN G F v = QplusENN F G v := QplusENN_symm F G v
  have hENN4 : QplusENN f f v ≤ QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := by
    let term : (Vec3 → ℝ) → (Vec3 → ℝ) → Vec3 → Sphere2 → ℝ≥0∞ := fun a b w σ =>
      ENNReal.ofReal (‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1)))
    have hmσ : ∀ (a b : Vec3 → ℝ) (w : Vec3), Measurable a → Measurable b →
        Measurable (fun σ : Sphere2 => term a b w σ) := by
      intro a b w ha hb
      dsimp only [term]; unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
    have hmw : ∀ (a b : Vec3 → ℝ), Measurable a → Measurable b →
        Measurable (fun w : Vec3 => ∫⁻ σ : Sphere2, term a b w σ ∂sphereProb) := by
      intro a b ha hb
      have hjoint : Measurable (fun p : Vec3 × Sphere2 => term a b p.1 p.2) := by
        dsimp only [term]; unfold vPost wPost
        exact ENNReal.measurable_ofReal.comp
          ((by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul
            ((ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))))
      exact hjoint.lintegral_prod_right'
    have hpt_w : ∀ w : Vec3,
        (∫⁻ σ : Sphere2, term f f w σ ∂sphereProb) ≤
        (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
        (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb) := by
      intro w
      have hs1 := hmσ G G w hG_meas hG_meas
      have hs2 := hmσ F G w hF_meas hG_meas
      have hs3 := hmσ G F w hG_meas hF_meas
      have hs12 : Measurable (fun σ : Sphere2 => term G G w σ + term F G w σ) := hs1.add hs2
      have hs123 : Measurable (fun σ : Sphere2 => term G G w σ + term F G w σ + term G F w σ) := hs12.add hs3
      rw [← lintegral_add_left hs1, ← lintegral_add_left hs12, ← lintegral_add_left hs123]
      refine lintegral_mono fun σ => ?_
      dsimp only [term]
      have hprod : f (vPost v w σ.1) * f (wPost v w σ.1) ≤
          G (vPost v w σ.1) * G (wPost v w σ.1) +
          F (vPost v w σ.1) * G (wPost v w σ.1) +
          G (vPost v w σ.1) * F (wPost v w σ.1) +
          F (vPost v w σ.1) * F (wPost v w σ.1) := by
        have h1 := hle (vPost v w σ.1)
        have h2 := hle (wPost v w σ.1)
        have hn1 := hf_nn (vPost v w σ.1)
        have hn2 := hf_nn (wPost v w σ.1)
        nlinarith [hG_nn (vPost v w σ.1), hG_nn (wPost v w σ.1),
                   hF_nn (vPost v w σ.1), hF_nn (wPost v w σ.1)]
      have hmul := mul_le_mul_of_nonneg_left hprod (norm_nonneg (v - w))
      calc ENNReal.ofReal (‖v - w‖ * (f (vPost v w σ.1) * f (wPost v w σ.1)))
          ≤ ENNReal.ofReal (‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) +
              ‖v - w‖ * (F (vPost v w σ.1) * G (wPost v w σ.1)) +
              ‖v - w‖ * (G (vPost v w σ.1) * F (wPost v w σ.1)) +
              ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1))) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by
            have h1nn : 0 ≤ ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hG_nn _) (hG_nn _))
            have h2nn : 0 ≤ ‖v - w‖ * (F (vPost v w σ.1) * G (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hF_nn _) (hG_nn _))
            have h3nn : 0 ≤ ‖v - w‖ * (G (vPost v w σ.1) * F (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hG_nn _) (hF_nn _))
            have h4nn : 0 ≤ ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1)) :=
              mul_nonneg (norm_nonneg _) (mul_nonneg (hF_nn _) (hF_nn _))
            rw [ENNReal.ofReal_add (by linarith) h4nn,
                ENNReal.ofReal_add (by linarith) h3nn,
                ENNReal.ofReal_add h1nn h2nn]
    have hsum_w :
        (∫⁻ w : Vec3, (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb)) =
        QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := by
      have hm1 := hmw G G hG_meas hG_meas
      have hm2 := hmw F G hF_meas hG_meas
      have hm3 := hmw G F hG_meas hF_meas
      have hm12 : Measurable (fun w : Vec3 =>
          (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) + (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb)) :=
        hm1.add hm2
      have hm123 : Measurable (fun w : Vec3 =>
          (∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) + (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
          (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb)) :=
        hm12.add hm3
      rw [lintegral_add_left hm123, lintegral_add_left hm12, lintegral_add_left hm1]
      rfl
    calc QplusENN f f v = ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, term f f w σ ∂sphereProb := rfl
      _ ≤ ∫⁻ w : Vec3, ((∫⁻ σ : Sphere2, term G G w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term F G w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term G F w σ ∂sphereProb) +
            (∫⁻ σ : Sphere2, term F F w σ ∂sphereProb)) := lintegral_mono hpt_w
      _ = QplusENN G G v + QplusENN F G v + QplusENN G F v + QplusENN F F v := hsum_w
  have hENN : QplusENN f f v ≤ QplusENN G G v + QplusENN F G v + QplusENN F G v + QplusENN F F v := by
    rwa [hGF] at hENN4
  have htop : QplusENN G G v + QplusENN F G v + QplusENN F G v + QplusENN F F v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩, hFG.ne⟩, hFF.ne⟩
  have htoR := ENNReal.toReal_mono htop hENN
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩, hFG.ne⟩) hFF.ne,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hGG.ne, hFG.ne⟩) hFG.ne,
      ENNReal.toReal_add hGG.ne hFG.ne] at htoR
  linarith

/-- Square-root Maxwellian `G(v) = exp(λ) √(M(v))` for `M = maxwellian m0 0 temp`. -/
noncomputable def sqrtMaxw (m0 temp lam : ℝ) (v : Vec3) : ℝ :=
  Real.exp lam * Real.sqrt (maxwellian m0 0 temp v)

lemma sqrtMaxw_eq_const_exp {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp) (v : Vec3) :
    sqrtMaxw m0 temp lam v =
      (Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))) *
        Real.exp (-‖v‖ ^ 2 / (4 * temp)) := by
  unfold sqrtMaxw maxwellian
  simp only [sub_zero]
  rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
  ring_nf

lemma sqrtMaxw_mul_post {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp)
    (v w : Vec3) (σ : Sphere2) :
    sqrtMaxw m0 temp lam (vPost v w σ.1) * sqrtMaxw m0 temp lam (wPost v w σ.1) =
      sqrtMaxw m0 temp lam v * sqrtMaxw m0 temp lam w := by
  unfold sqrtMaxw
  have h1 : Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
      Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1)) =
      Real.sqrt (maxwellian m0 0 temp v) * Real.sqrt (maxwellian m0 0 temp w) := by
    rw [← Real.sqrt_mul (maxwellian_pos hm0 htemp 0 _).le,
        ← Real.sqrt_mul (maxwellian_pos hm0 htemp 0 _).le,
        maxwellian_mul_post]
  calc Real.exp lam * Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
        (Real.exp lam * Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1)))
      = Real.exp lam ^ 2 * (Real.sqrt (maxwellian m0 0 temp (vPost v w σ.1)) *
          Real.sqrt (maxwellian m0 0 temp (wPost v w σ.1))) := by ring
    _ = Real.exp lam ^ 2 * (Real.sqrt (maxwellian m0 0 temp v) *
          Real.sqrt (maxwellian m0 0 temp w)) := by rw [h1]
    _ = Real.exp lam * Real.sqrt (maxwellian m0 0 temp v) *
        (Real.exp lam * Real.sqrt (maxwellian m0 0 temp w)) := by ring

/-- `Qplus G G v = G v * nu G v` for `G = sqrtMaxw m0 temp lam`, and `G` has finite `‖·‖_p`. -/
lemma sqrtMaxw_Qplus_and_bound {p m0 temp lam : ℝ} (hp : 6 < p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    (∀ v : Vec3, Qplus (sqrtMaxw m0 temp lam) (sqrtMaxw m0 temp lam) v =
      sqrtMaxw m0 temp lam v * nu (sqrtMaxw m0 temp lam) v) ∧
    weightedSupENNVel p (sqrtMaxw m0 temp lam) < ⊤ ∧
    Integrable (fun w : Vec3 => ang w * sqrtMaxw m0 temp lam w) volume := by
  let G := sqrtMaxw m0 temp lam
  have hQ : ∀ v : Vec3, Qplus G G v = G v * nu G v := by
    intro v
    unfold Qplus nu
    have hinner : ∀ w : Vec3,
        ∫ σ : Sphere2, ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) ∂sphereProb =
        G v * (‖v - w‖ * G w) := by
      intro w
      have hconst : ∀ σ : Sphere2,
          ‖v - w‖ * (G (vPost v w σ.1) * G (wPost v w σ.1)) = G v * (‖v - w‖ * G w) := fun σ => by
        rw [sqrtMaxw_mul_post hm0 htemp]; ring
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    rw [integral_const_mul]
  -- Write `G = c * maxwellian 1 0 (2 * temp)` to reuse `maxwellian_weighted_bound`
  set c : ℝ := Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
      (2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hG_eq : ∀ v : Vec3, G v = c * maxwellian 1 0 (2 * temp) v := by
    intro v
    rw [show G v = sqrtMaxw m0 temp lam v from rfl, sqrtMaxw_eq_const_exp hm0 htemp v]
    unfold maxwellian
    simp only [sub_zero, one_mul]
    have hpow_cancel : (2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2) *
        (2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have h2 : 2 * (2 * temp) = 4 * temp := by ring
    rw [h2]
    calc Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
            Real.exp (-‖v‖ ^ 2 / (4 * temp))
        = Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
            ((2 * Real.pi * (2 * temp)) ^ ((3 : ℝ) / 2) *
              (2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2)) *
            Real.exp (-‖v‖ ^ 2 / (4 * temp)) := by rw [hpow_cancel, mul_one]
      _ = c * ((2 * Real.pi * (2 * temp)) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * temp))) := by
          dsimp [c]; ring
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p 1 (2 * temp) 0 (by linarith) zero_lt_one (by linarith)
  have hG_bd : weightedSupENNVel p G < ⊤ := by
    have hle : weightedSupENNVel p G ≤ ENNReal.ofReal (c * KM) := by
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [hG_eq v, abs_of_nonneg (mul_nonneg hc_pos.le (maxwellian_pos zero_lt_one (by linarith) 0 v).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hKM v
      nlinarith
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hG_int : Integrable (fun w : Vec3 => ang w * G w) volume := by
    have hdom : Integrable (fun w : Vec3 => (c * KM) * ang w ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul (c * KM)
    have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
    refine hdom.mono' ((by unfold ang angR; fun_prop : Measurable ang).mul hG_meas).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have hG_nn : 0 ≤ G w := by rw [hG_eq w]; exact mul_nonneg hc_pos.le (maxwellian_pos zero_lt_one (by linarith) 0 w).le
    rw [Real.norm_of_nonneg (mul_nonneg (ang_pos w).le hG_nn)]
    have h1 := hKM w
    have hGw : ang w ^ p * G w ≤ c * KM := by rw [hG_eq w]; nlinarith
    have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
    have hGw' : G w ≤ (c * KM) * ang w ^ (-p) := by
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hGw
    have hang_w : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
    calc ang w * G w ≤ ang w * ((c * KM) * ang w ^ (-p)) :=
          mul_le_mul_of_nonneg_left hGw' (ang_pos w).le
      _ = (c * KM) * (ang w * ang w ^ (-p)) := by ring
      _ = (c * KM) * ang w ^ (-(p - 1)) := by rw [hang_w]
  exact ⟨hQ, hG_bd, hG_int⟩

/-! ### 3. Carleman `Q⁺(F, G)` bound and 2D slab `|w₀ - v₀| < θ` estimate -/

/-- By Carleman (`hZ5`), `plane_radial_integral`, and `lintegral_div_norm_eq_sphere_radial`:
for any nonnegative measurable `g : ℝ³ → ℝ`, `G = sqrtMaxw m0 temp lam`, and every `v ∈ ℝ³`,
`QplusENN g G v ≤ ENNReal.ofReal (C_G) * ∫⁻ w, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖`
where `C_G = 4 * temp * exp(λ) * √(m0 * (2π * temp)^(-3/2))`. -/
lemma carleman_FG_bound
    (hZ5 : ZhuCarlemanZ5) {m0 temp lam : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp)
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ w, 0 ≤ g w) (v : Vec3) :
    let CG : ℝ := 4 * temp * Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
    QplusENN g (sqrtMaxw m0 temp lam) v ≤
      ENNReal.ofReal CG * ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖ := by
  intro CG
  let G := sqrtMaxw m0 temp lam
  set c0 : ℝ := Real.exp lam * Real.sqrt (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hG_meas : Measurable G := by unfold G sqrtMaxw maxwellian; fun_prop
  have hG_nn : ∀ w, 0 ≤ G w := fun w => by unfold G sqrtMaxw; positivity
  rw [hZ5 g G hg_meas hG_meas hg_nn hG_nn v]
  -- Evaluate the 1D exponential integral `∫₀^∞ exp(-u / (4 * temp)) du = 4 * temp`
  have hexp_int : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u / (4 * temp)))) =
      ENNReal.ofReal (4 * temp) := by
    let F : ℝ → ℝ := fun u => -(4 * temp) * Real.exp (-u / (4 * temp))
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-u / (4 * temp))) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => -s / (4 * temp)) (-(4 * temp)⁻¹) u := by
        have h := (hasDerivAt_neg u).div_const (4 * temp)
        convert h using 1
        ring
      convert h1.exp.const_mul (-(4 * temp)) using 1
      have hne : (4 * temp : ℝ) ≠ 0 := by positivity
      field_simp
    have htend : Tendsto F atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => u / (4 * temp)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      have h2 : Tendsto (fun u : ℝ => Real.exp (-(u / (4 * temp)))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have hF : F = fun u => -(4 * temp) * Real.exp (-(u / (4 * temp))) := by
        ext u; simp [F, neg_div]
      rw [hF]; simpa using h2.const_mul (-(4 * temp))
    have hint : IntegrableOn (fun u : ℝ => Real.exp (-u / (4 * temp))) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
        (fun u hu => hderiv u (le_of_lt hu)) (fun u _ => (Real.exp_pos _).le) htend
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto
      (hderiv 0 le_rfl).continuousAt.continuousWithinAt
      (fun u hu => hderiv u (le_of_lt hu)) hint htend
    have hF0 : F 0 = -(4 * temp) := by simp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u => (Real.exp_pos _).le)]
    congr 1; linarith
  -- Bound the inner plane integral for each `ω : Sphere2`
  have hplane : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ s in Ioi (0 : ℝ),
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) ≤
      ENNReal.ofReal (Real.pi * CG) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)) := by
    intro ω
    have hfactor : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        (∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) =
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
      intro θ _
      have hinner : ∀ s ∈ Ioi (0 : ℝ),
          (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ)))) =
          (ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) *
            (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
        intro s hs
        have hs0 : 0 ≤ s := le_of_lt hs
        have hm_r : Measurable (fun r : ℝ =>
            ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) :=
          ENNReal.measurable_ofReal.mul (ENNReal.measurable_ofReal.comp (hG_meas.comp (by fun_prop)))
        rw [← lintegral_const_mul _ hm_r]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 ≤ r := le_of_lt hr
        rw [ENNReal.ofReal_mul (mul_nonneg hs0 (hg_nn _)),
            ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul hr0]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      have hm_s : Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) :=
        ENNReal.measurable_ofReal.mul
          (ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_const.add (measurable_id.smul_const ω.1))))
      exact lintegral_mul_const _ hm_s
    rw [setLIntegral_congr_fun measurableSet_Ioc hfactor]
    have hm_θ : Measurable (fun θ : ℝ =>
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (G (v + r • orthoDir ω θ))) := by
      have hm_od : Measurable (fun θ : ℝ => orthoDir ω θ) := by unfold orthoDir; fun_prop
      have hjoint : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal p.2 * ENNReal.ofReal (G (v + p.2 • orthoDir ω p.1))) :=
        (ENNReal.measurable_ofReal.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp (hG_meas.comp
            (measurable_const.add (measurable_snd.smul (hm_od.comp measurable_fst)))))
      exact hjoint.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    rw [lintegral_const_mul _ hm_θ, mul_comm]
    gcongr
    -- Apply `plane_radial_integral` to `F(u) = ENNReal.ofReal (c0 * exp(-u / (4 * temp)))`
    have hG_rad : ∀ θ r : ℝ,
        ENNReal.ofReal (G (v + r • orthoDir ω θ)) =
          ENNReal.ofReal (c0 * Real.exp (-‖v + r • orthoDir ω θ‖ ^ 2 / (4 * temp))) := by
      intro θ r
      rw [show G (v + r • orthoDir ω θ) = sqrtMaxw m0 temp lam (v + r • orthoDir ω θ) from rfl,
          sqrtMaxw_eq_const_exp hm0 htemp]
    simp_rw [hG_rad]
    rw [plane_radial_integral ω v (fun u => ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp))))
      (ENNReal.measurable_ofReal.comp (by fun_prop))]
    have hsub : Ioi ((inner ℝ v ω.1) ^ 2) ⊆ Ioi (0 : ℝ) :=
      fun u hu => lt_of_le_of_lt (sq_nonneg _) hu
    calc ENNReal.ofReal Real.pi *
            ∫⁻ u in Ioi ((inner ℝ v ω.1) ^ 2), ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp)))
        ≤ ENNReal.ofReal Real.pi *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (c0 * Real.exp (-u / (4 * temp))) := by
          gcongr
      _ = ENNReal.ofReal Real.pi *
            (ENNReal.ofReal c0 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u / (4 * temp)))) := by
          congr 1
          simp_rw [ENNReal.ofReal_mul hc0_pos.le]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
      _ = ENNReal.ofReal (Real.pi * CG) := by
          rw [hexp_int, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hc0_pos.le)]
          congr 1; dsimp [CG, c0]; ring
  calc ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ s in Ioi (0 : ℝ),
                ∫⁻ r in Ioi (0 : ℝ),
                  ENNReal.ofReal (s * g (v + s • ω.1) * (r * G (v + r • orthoDir ω θ))))
            ∂sphereArea
      ≤ ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (ENNReal.ofReal (Real.pi * CG) *
              ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)))
            ∂sphereArea := by
        gcongr
        exact hplane _
    _ = ENNReal.ofReal CG *
          ∫⁻ ω : Sphere2,
            (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)))
            ∂sphereArea := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [Real.pi_ne_zero]
    _ = ENNReal.ofReal CG * ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖ := by
        rw [lintegral_div_norm_eq_sphere_radial v (fun w => ENNReal.ofReal (g w))
          (ENNReal.measurable_ofReal.comp hg_meas)]

/-- Slab bound for the singular kernel `‖v - w‖⁻¹`: for `p > 6`, `θ > 0`, and any `v ∈ ℝ³`,
`∫⁻_{w : |w 0 - v 0| < θ} ang w ^ (-p) / ‖v - w‖ dw ≤ 6 * π * θ`. -/
lemma inv_norm_slab_bound {p θ : ℝ} (hp : 6 < p) (hθ : 0 < θ) (v : Vec3) :
    (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
      ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖) ≤
      ENNReal.ofReal (6 * Real.pi * θ) := by
  -- Factor `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` via `(w 0, (w 1, w 2))`
  let eFin : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
  have heFin_mp : MeasurePreserving eFin volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
      volume_preserving_finTwoArrow ℝ
    have h3 : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod h2
    have h1' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
        volume (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using h1
    simpa only [eFin, MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using h3.comp h1'
  let e3 : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans eFin
  have he3_mp : MeasurePreserving e3 volume volume :=
    heFin_mp.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have he3_apply : ∀ w : Vec3, e3 w = (w 0, (w 1, w 2)) := fun _ => rfl
  -- Pointwise domination using `w' = (w 1, w 2)` and `v' = (v 1, v 2)`
  let h2 : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) /
      ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2))
  have hh2_meas : Measurable h2 :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).div (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hS_meas : MeasurableSet {w : Vec3 | |w 0 - v 0| < θ} :=
    isOpen_lt (by fun_prop : Continuous fun w : Vec3 => |w 0 - v 0|) continuous_const |>.measurableSet
  have hdom : (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
        ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖) ≤
      ∫⁻ w : Vec3,
        (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0) := by
    rw [← lintegral_indicator hS_meas]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ {w : Vec3 | |w 0 - v 0| < θ}
    · have hw_lt : |w 0 - v 0| < θ := hw
      have hw' : w 0 ∈ Ioo (v 0 - θ) (v 0 + θ) := by
        have := abs_lt.mp hw_lt; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      have h1 : ang w ^ (-p) ≤ (1 + w 1 ^ 2 + w 2 ^ 2) ^ (-2 : ℝ) := by
        have hbase : 1 + w 1 ^ 2 + w 2 ^ 2 ≤ ang w ^ 2 := by
          rw [ang_sq, norm_sq_vec3]; linarith [sq_nonneg (w 0)]
        have hpos1 : 0 < 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity
        have hge1 : 1 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 := by linarith [sq_nonneg (w 1), sq_nonneg (w 2)]
        calc ang w ^ (-p) ≤ ang w ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
          _ = (ang w ^ 2) ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast (ang w) 2, ← Real.rpow_mul (ang_pos w).le]; norm_num
          _ ≤ (1 + w 1 ^ 2 + w 2 ^ 2) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos hpos1 hbase (by norm_num)
      have h2_norm : Real.sqrt ((w 1 - v 1) ^ 2 + (w 2 - v 2) ^ 2) ≤ ‖v - w‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (v - w)), norm_sq_vec3]
        apply Real.sqrt_le_sqrt
        have h0 : (v - w) 0 = v 0 - w 0 := rfl
        have h1' : (v - w) 1 = v 1 - w 1 := rfl
        have h2' : (v - w) 2 = v 2 - w 2 := rfl
        rw [h0, h1', h2']; nlinarith [sq_nonneg (v 0 - w 0)]
      dsimp [h2]
      exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2_norm)
    · have hw' : w 0 ∉ Ioo (v 0 - θ) (v 0 + θ) := fun hmem =>
        hw (show |w 0 - v 0| < θ from abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  -- Change coordinates via `e3` and factor `w 0` from `(w 1, w 2)`
  have hfactor : (∫⁻ w : Vec3,
        (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0)) =
      ENNReal.ofReal (2 * θ) * ∫⁻ q : ℝ × ℝ, h2 q := by
    have hcomp : (∫⁻ w : Vec3,
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 (w 1, w 2)) (w 0)) =
        ∫⁻ p : ℝ × (ℝ × ℝ), (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1 := by
      rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]
      rfl
    rw [hcomp, Measure.volume_eq_prod, lintegral_prod]
    · have hinner : ∀ x : ℝ,
          (∫⁻ q : ℝ × ℝ, (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 q) x) =
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => ∫⁻ q : ℝ × ℝ, h2 q) x := by
        intro x; by_cases hx : x ∈ Ioo (v 0 - θ) (v 0 + θ) <;> simp [hx]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      rw [show (v 0 + θ) - (v 0 - θ) = 2 * θ by ring, mul_comm]
    · have hm : Measurable (fun p : ℝ × (ℝ × ℝ) =>
          (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1) := by
        have : (fun p : ℝ × (ℝ × ℝ) => (Ioo (v 0 - θ) (v 0 + θ)).indicator (fun _ => h2 p.2) p.1) =
            ((Ioo (v 0 - θ) (v 0 + θ) ×ˢ (Set.univ : Set (ℝ × ℝ)))).indicator (fun p => h2 p.2) := by
          ext p; by_cases h : p.1 ∈ Ioo (v 0 - θ) (v 0 + θ) <;> simp [h]
        rw [this]
        exact (hh2_meas.comp measurable_snd).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
      exact hm.aemeasurable
  -- Bound `∫⁻ q : ℝ × ℝ, h2 q ≤ ENNReal.ofReal (3 * Real.pi)` by splitting `{‖q - v'‖ ≤ 1}` and `{> 1}`
  have h2D : (∫⁻ q : ℝ × ℝ, h2 q) ≤ ENNReal.ofReal (3 * Real.pi) := by
    let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2) ≤ 1}
    have hB_meas : MeasurableSet B :=
      isClosed_le (by fun_prop) continuous_const |>.measurableSet
    rw [← lintegral_add_compl h2 hB_meas]
    -- Part 1: on `B`, `(1 + q1^2 + q2^2)^(-2) ≤ 1`, translate by `(v 1, v 2)` and use `polarCoord`
    have hB1 : (∫⁻ q in B, h2 q) ≤ ENNReal.ofReal (2 * Real.pi) := by
      have h1 : (∫⁻ q in B, h2 q) ≤
          ∫⁻ q : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) (q.1 - v 1, q.2 - v 2) := by
        rw [← lintegral_indicator hB_meas]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ B
        · have hq' : (q.1 - v 1, q.2 - v 2) ∈ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := hq
          simp only [Set.indicator_of_mem hq, Set.indicator_of_mem hq', h2]
          have hle1 : (1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ) ≤ 1 := by
            have hge1 : 1 ≤ 1 + q.1 ^ 2 + q.2 ^ 2 := by linarith [sq_nonneg q.1, sq_nonneg q.2]
            exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
          rw [div_eq_mul_inv]
          calc ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) *
                (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹
              ≤ ENNReal.ofReal 1 * (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹ := by
                gcongr
            _ = (ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2)))⁻¹ := by simp
        · simp [Set.indicator_of_notMem hq]
      refine le_trans h1 ?_
      have htr : (∫⁻ q : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) (q.1 - v 1, q.2 - v 2)) =
          ∫⁻ z : ℝ × ℝ, ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹) z := by
        let G0 : ℝ × ℝ → ℝ≥0∞ := ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
          (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
        have heq : (fun q : ℝ × ℝ => G0 (q.1 - v 1, q.2 - v 2)) = fun q => G0 (q + (-(v 1), -(v 2))) := by
          ext q; simp only [sub_eq_add_neg]; rfl
        change (∫⁻ q : ℝ × ℝ, G0 (q.1 - v 1, q.2 - v 2)) = ∫⁻ z : ℝ × ℝ, G0 z
        rw [heq]
        exact MeasureTheory.lintegral_add_right_eq_self G0 (-(v 1), -(v 2))
      rw [htr, ← lintegral_comp_polarCoord_symm,
          show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
          Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · have hinner : ∀ r : ℝ,
            (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r •
                ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                  (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                  (polarCoord.symm (r, θ))) ≤
            (Ioc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * Real.pi)) r := by
          intro r
          by_cases hr : r ∈ Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hr]
            have hrpos : 0 < r := hr.1
            have hsimp : ∀ θ : ℝ,
                ENNReal.ofReal r •
                  ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                    (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                    (polarCoord.symm (r, θ)) = 1 := by
              intro θ
              have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
                simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
              have hrt : Real.sqrt ((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) = r := by
                rw [hsq, Real.sqrt_sq hrpos.le]
              have hmem : polarCoord.symm (r, θ) ∈ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := by
                change Real.sqrt _ ≤ 1; rw [hrt]; exact hr.2
              simp only [Set.indicator_of_mem hmem, hrt, smul_eq_mul]
              exact ENNReal.mul_inv_cancel (by simp [hrpos]) ENNReal.ofReal_ne_top
            simp_rw [hsimp]
            rw [setLIntegral_const, one_mul, Real.volume_Ioo,
                show Real.pi - -Real.pi = 2 * Real.pi by ring]
          · rw [Set.indicator_of_notMem hr]
            have hzero : ∀ θ : ℝ,
                ENNReal.ofReal r •
                  ({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
                    (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)
                    (polarCoord.symm (r, θ)) = 0 := by
              intro θ
              by_cases hr0 : r ≤ 0
              · simp [ENNReal.ofReal_of_nonpos hr0]
              · have hr1 : 1 < r := by
                  have hgt : 0 < r := lt_of_not_ge hr0
                  by_contra hle; exact hr ⟨hgt, le_of_not_gt hle⟩
                have hsq : (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = r ^ 2 := by
                  simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
                have hrt : Real.sqrt ((polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2) = r := by
                  rw [hsq, Real.sqrt_sq (by linarith)]
                have hnot : polarCoord.symm (r, θ) ∉ {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} := by
                  change ¬ Real.sqrt _ ≤ 1; rw [hrt]; linarith
                rw [Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
            simp_rw [hzero]; simp
        refine le_trans (lintegral_mono hinner) ?_
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Ioc_inter_Ioi, max_self, setLIntegral_const, Real.volume_Ioc]
        norm_num
      · have hB0_meas : MeasurableSet {z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1} :=
          isClosed_le (by fun_prop) continuous_const |>.measurableSet
        have hm_ind : Measurable (({z : ℝ × ℝ | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ≤ 1}).indicator
            (fun z => (ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)))⁻¹)) :=
          (ENNReal.measurable_ofReal.comp (by fun_prop)).inv.indicator hB0_meas
        exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (hm_ind.comp continuous_polarCoord_symm.measurable)).aemeasurable
    -- Part 2: on `Bᶜ`, `‖q - v'‖⁻¹ ≤ 1`, and `∫_{ℝ²} (1 + ‖q‖²)^{-2} dq = π`
    have hB2 : (∫⁻ q in Bᶜ, h2 q) ≤ ENNReal.ofReal Real.pi := by
      have hle : (∫⁻ q in Bᶜ, h2 q) ≤
          ∫⁻ q : ℝ × ℝ, ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) := by
        rw [← lintegral_indicator hB_meas.compl]
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ Bᶜ
        · rw [Set.indicator_of_mem hq]
          have hgt : 1 < Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2) := lt_of_not_ge hq
          dsimp [h2]
          calc ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) /
                ENNReal.ofReal (Real.sqrt ((q.1 - v 1) ^ 2 + (q.2 - v 2) ^ 2))
              ≤ ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) / ENNReal.ofReal 1 :=
                ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hgt.le) _
            _ = ENNReal.ofReal ((1 + q.1 ^ 2 + q.2 ^ 2) ^ (-2 : ℝ)) := by simp
        · simp [Set.indicator_of_notMem hq]
      refine le_trans hle ?_
      rw [← lintegral_comp_polarCoord_symm,
          show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
          Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · have hinner : ∀ r : ℝ,
            (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • ENNReal.ofReal ((1 + (polarCoord.symm (r, θ)).1 ^ 2 +
                (polarCoord.symm (r, θ)).2 ^ 2) ^ (-2 : ℝ))) =
            ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ)) := by
          intro r
          have hrad : ∀ θ : ℝ,
              1 + (polarCoord.symm (r, θ)).1 ^ 2 + (polarCoord.symm (r, θ)).2 ^ 2 = 1 + r ^ 2 := by
            intro θ; simp only [polarCoord_symm_apply]; have := Real.cos_sq_add_sin_sq θ; nlinarith
          simp_rw [hrad, smul_eq_mul, setLIntegral_const, Real.volume_Ioo,
            show Real.pi - -Real.pi = 2 * Real.pi by ring]
          by_cases hr : 0 ≤ r
          · rw [← ENNReal.ofReal_mul hr, mul_comm]
          · have h1 : ENNReal.ofReal r = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hr)
            have h2 : ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ)) = 0 :=
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (by positivity))
            rw [h1, h2]; simp
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        -- `∫₀^∞ r (1 + r²)^(-2) dr = 1/2`
        have hr_int : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-2 : ℝ))) =
            ENNReal.ofReal (1 / 2) := by
          let F : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (1 + r ^ 2)⁻¹
          have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * (1 + r ^ 2) ^ (-2 : ℝ)) r := by
            intro r _
            have hpos : 0 < 1 + r ^ 2 := by positivity
            have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
              have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
              exact hp.const_add 1
            have h2 := (h1.inv (ne_of_gt hpos)).const_mul (-(1 / 2 : ℝ))
            convert h2 using 1
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
            field_simp
          have htend : Tendsto F atTop (nhds 0) := by
            have h1 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
              tendsto_const_nhds.add_atTop (tendsto_pow_atTop two_ne_zero)
            simpa [F] using (tendsto_inv_atTop_zero.comp h1).const_mul (-(1 / 2 : ℝ))
          have hint : IntegrableOn (fun r : ℝ => r * (1 + r ^ 2) ^ (-2 : ℝ)) (Ioi 0) volume :=
            integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
              (fun r hr => hderiv r (le_of_lt hr))
              (fun r hr => by have : 0 < r := hr; positivity) htend
          have hval := integral_Ioi_of_hasDerivAt_of_tendsto
            (hderiv 0 le_rfl).continuousAt.continuousWithinAt
            (fun r hr => hderiv r (le_of_lt hr)) hint htend
          have hF0 : F 0 = -(1 / 2 : ℝ) := by simp [F]
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                have : 0 < r := hr; positivity)]
          congr 1; rw [hval, hF0]; ring
        rw [hr_int, ← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp (by fun_prop))).aemeasurable
    calc (∫⁻ q in B, h2 q) + (∫⁻ q in Bᶜ, h2 q)
        ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal Real.pi := add_le_add hB1 hB2
      _ = ENNReal.ofReal (3 * Real.pi) := by
          rw [← ENNReal.ofReal_add (by positivity) Real.pi_pos.le]; congr 1; ring
  calc (∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
          ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖)
      ≤ ENNReal.ofReal (2 * θ) * ∫⁻ q : ℝ × ℝ, h2 q := by rw [← hfactor]; exact hdom
    _ ≤ ENNReal.ofReal (2 * θ) * ENNReal.ofReal (3 * Real.pi) := by gcongr
    _ = ENNReal.ofReal (6 * Real.pi * θ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! ### 4. Relative-entropy tail bounds (`eq:Fsmall`) for `F = (f - G)_+` -/

/-! ### 5. Measurability, Tonelli slice helpers, and energy conservation -/

lemma measurable_curry_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {g : α → β → γ} (hg : Measurable (Function.uncurry g)) (a : α) : Measurable (g a) :=
  hg.comp (measurable_const.prodMk measurable_id)

lemma measurable_ang : Measurable ang := by
  unfold ang angR; fun_prop

/-- Measurability of `nu` evaluated along a measurable planar function `g : ℝ → 𝕋 × ℝ³ → ℝ`. -/
lemma measurable_nu_planar {g : ℝ → Torus1 × Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Torus1 × Vec3 => nu (fun w => g q.1 (q.2.1, w)) q.2.2) := by
  unfold nu
  have hm : Measurable (fun p : (ℝ × Torus1 × Vec3) × Vec3 =>
      ‖p.1.2.2 - p.2‖ * g p.1.1 (p.1.2.1, p.2)) :=
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd).norm.mul
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `Qplus` evaluated along two measurable planar functions. -/
lemma measurable_Qplus_planar {g h : ℝ → Torus1 × Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Torus1 × Vec3 =>
      Qplus (fun w => g q.1 (q.2.1, w)) (fun w => h q.1 (q.2.1, w)) q.2.2) := by
  unfold Qplus
  let v_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.1.2.2
  let w_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.1.2
  let s_of : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 → Vec3 := fun p => p.2.1
  have hv : Measurable v_of := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hw : Measurable w_of := measurable_snd.comp measurable_fst
  have hs : Measurable s_of := continuous_subtypeVal.measurable.comp measurable_snd
  have hvpost : Measurable (fun p => vPost (v_of p) (w_of p) (s_of p)) := by
    unfold vPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hs)
  have hwpost : Measurable (fun p => wPost (v_of p) (w_of p) (s_of p)) := by
    unfold wPost
    exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hs)
  have ht : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => p.1.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hm1 : Measurable (fun p : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
      ‖v_of p - w_of p‖ * (g p.1.1.1 (p.1.1.2.1, vPost (v_of p) (w_of p) (s_of p)) *
         h p.1.1.1 (p.1.1.2.1, wPost (v_of p) (w_of p) (s_of p)))) :=
    (hv.sub hw).norm.mul ((hg.comp (ht.prodMk (hx.prodMk hvpost))).mul
      (hh.comp (ht.prodMk (hx.prodMk hwpost))))
  exact hm1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable

/-! ### 6. Space-time `Q` integrability and modular flux bounds -/

/-! ### 7. Lemmas for large and for bounded velocities -/

/-! ### 8. Time-shift invariance -/

end BoltzmannRelaxation
