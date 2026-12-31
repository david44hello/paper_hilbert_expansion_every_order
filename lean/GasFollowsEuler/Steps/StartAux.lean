-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# The two mass coordinates at the time `t₀`

The part of the proof of Lemma 4.2 that uses only functions of `x`: the density `ρ` of the datum, the density `ρR` of the
centered wave, and the entropy `E(x)` of the datum relative to the wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The distance of states -/

namespace StartDat

lemma stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

lemma stateDist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist; rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

lemma stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

end StartDat

/-- The data on the line. -/
structure StartDat (C r₀ h t₀ x₀ : ℝ) (ρ ρR : ℝ → ℝ) (E : ℝ → ℝ≥0∞) (y : ℝ → ℝ) : Prop where
  C1 : 1 ≤ C
  r0 : 0 < r₀
  r1 : r₀ ≤ 1
  h0 : 0 ≤ h
  ht : h + 1 ≤ t₀
  ρm : Measurable ρ
  ρ0 : ∀ x, 0 ≤ ρ x
  cR : Continuous ρR
  Rge : ∀ x, r₀ ≤ ρR x
  Em : Measurable E
  Eint : (∫⁻ x, E x) ≤ ENNReal.ofReal h
  young : ∀ x, ∀ s ∈ Icc (0 : ℝ) C⁻¹, ENNReal.ofReal (s * |ρ x - ρR x|) ≤ E x + ENNReal.ofReal (C * s ^ 2)
  y0 : y x₀ = 0
  ysp : ∀ x x', y x' - y x = ∫ r in x..x', ρ r

namespace StartDat

variable {C r₀ h t₀ x₀ : ℝ} {ρ ρR : ℝ → ℝ} {E : ℝ → ℝ≥0∞} {y : ℝ → ℝ}

lemma lint_le (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|)) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
  have hC := H.C1
  have h0 := H.h0
  calc (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|))
      ≤ ∫⁻ x in uIoc a b, (E x + ENNReal.ofReal (C * s ^ 2)) := lintegral_mono fun x => H.young x s hs
    _ = (∫⁻ x in uIoc a b, E x) + ENNReal.ofReal (C * s ^ 2) * volume (uIoc a b) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal |b - a| := by
        refine add_le_add ((setLIntegral_le_lintegral _ _).trans H.Eint) ?_
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h0 (by positivity)]

lemma intervalIntegrable_sub (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x - ρR x) volume a b := by
  have hC : 0 < C := by linarith [H.C1]
  have hs : C⁻¹ ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, le_rfl⟩
  have hm : Measurable (fun x => ρ x - ρR x) := H.ρm.sub H.cR.measurable
  rw [intervalIntegrable_iff]
  have h1 : IntegrableOn (fun x => C⁻¹ * (ρ x - ρR x)) (uIoc a b) volume := by
    refine ⟨(hm.const_mul _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := h + C * C⁻¹ ^ 2 * |b - a|))
    refine le_trans (le_of_eq ?_) (H.lint_le a b hs)
    refine lintegral_congr fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C⁻¹)]
  have h2 := h1.const_mul C
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp

lemma intervalIntegrable_ρ (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) : IntervalIntegrable ρ volume a b := by
  have := (H.intervalIntegrable_sub a b).add (H.cR.intervalIntegrable a b)
  refine this.congr (fun x _ => ?_)
  simp

lemma abs_int_le (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    s * |∫ x in a..b, (ρ x - ρR x)| ≤ h + C * s ^ 2 * |b - a| := by
  have hC : 0 < C := by linarith [H.C1]
  have h0 := H.h0
  have hs0 := hs.1
  have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun x => ρ x - ρR x) (a := a) (b := b) (μ := volume)
  have h2 := intervalIntegrable_iff.mp (H.intervalIntegrable_sub a b)
  simp only [Real.norm_eq_abs] at h1
  have h3 : s * (∫ x in uIoc a b, |ρ x - ρR x|) = ∫ x in uIoc a b, s * |ρ x - ρR x| := by
    rw [integral_const_mul]
  have h4 : ENNReal.ofReal (∫ x in uIoc a b, s * |ρ x - ρR x|) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (h2.abs.const_mul s) (Eventually.of_forall fun x => by positivity)]
    exact H.lint_le a b hs
  calc s * |∫ x in a..b, (ρ x - ρR x)| ≤ s * (∫ x in uIoc a b, |ρ x - ρR x|) := by gcongr
    _ = ∫ x in uIoc a b, s * |ρ x - ρR x| := h3
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

lemma y_mono (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) : Monotone y := by
  intro a b hab
  have h1 := H.ysp a b
  have h2 : 0 ≤ ∫ r in a..b, ρ r := intervalIntegral.integral_nonneg hab fun x _ => H.ρ0 x
  linarith

lemma y_eq (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (x : ℝ) :
    y x = (∫ r in x₀..x, ρR r) + ∫ r in x₀..x, (ρ r - ρR r) := by
  have h1 := H.ysp x₀ x
  rw [H.y0, sub_zero] at h1
  rw [h1, intervalIntegral.integral_sub (H.intervalIntegrable_ρ _ _) (H.cR.intervalIntegrable _ _)]
  ring

/-- `|z - z'|² ≤ C (h + 1) t₀` for `|x - x₀| ≤ A t₀`. -/
lemma near (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {A : ℝ} (hA : 0 ≤ A) {x : ℝ} (hx : |x - x₀| ≤ A * t₀) :
    (∫ r in x₀..x, (ρ r - ρR r)) ^ 2 ≤ (C + A) ^ 2 * (h + 1) * t₀ := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht := H.ht
  have ht0 : 0 < t₀ := by linarith
  set I := ∫ r in x₀..x, (ρ r - ρR r) with hI
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = (h + 1) / t₀ :=
    ⟨Real.sqrt ((h + 1) / t₀), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hq' : q ^ 2 * t₀ = h + 1 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 := by
    have : q ^ 2 ≤ 1 := by rw [hq, div_le_one ht0]; exact ht
    nlinarith
  have hs : C⁻¹ * q ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, mul_le_of_le_one_right (by positivity) hq1⟩
  have h1 := H.abs_int_le x₀ x hs
  rw [← hI] at h1
  have h2 : q * |I| ≤ (C + A) * (q ^ 2 * t₀) := by
    have h3 : C * (C⁻¹ * q * |I|) ≤ C * (h + C * (C⁻¹ * q) ^ 2 * (A * t₀)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC.le
      gcongr
    have e1 : C * (C⁻¹ * q * |I|) = q * |I| := by field_simp
    have e2 : C * (h + C * (C⁻¹ * q) ^ 2 * (A * t₀)) = C * h + A * (q ^ 2 * t₀) := by field_simp
    rw [e1, e2] at h3
    rw [hq'] at h3 ⊢
    nlinarith
  have h4 : |I| ≤ (C + A) * q * t₀ := by
    have : q * |I| ≤ q * ((C + A) * q * t₀) := by linarith [h2, (by ring : (C + A) * (q ^ 2 * t₀) = q * ((C + A) * q * t₀))]
    exact le_of_mul_le_mul_left this hq0
  calc I ^ 2 = |I| ^ 2 := (sq_abs I).symm
    _ ≤ ((C + A) * q * t₀) ^ 2 := by gcongr
    _ = (C + A) ^ 2 * (q ^ 2 * t₀) * t₀ := by ring
    _ = _ := by rw [hq']

lemma abs_fixed (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (x : ℝ) :
    |∫ r in x₀..x, (ρ r - ρR r)| ≤ 2 * C / r₀ * t₀ + r₀ / 2 * |x - x₀| := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht := H.ht
  have hr := H.r0
  have hr1 := H.r1
  have hs : r₀ / (2 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h1 := H.abs_int_le x₀ x hs
  set I := ∫ r in x₀..x, (ρ r - ρR r)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C / r₀)
  have e1 : 2 * C / r₀ * (r₀ / (2 * C) * |I|) = |I| := by field_simp
  have e2 : 2 * C / r₀ * (h + C * (r₀ / (2 * C)) ^ 2 * |x - x₀|) = 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
    field_simp
  rw [e1, e2] at h2
  have h3 : 2 * C / r₀ * h ≤ 2 * C / r₀ * t₀ := by gcongr; linarith
  linarith

lemma R_ge (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {a b : ℝ} (hab : a ≤ b) : r₀ * (b - a) ≤ ∫ r in a..b, ρR r := by
  have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := r₀) (μ := volume))
    (H.cR.intervalIntegrable a b) (fun x _ => H.Rge x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

end StartDat

end GasFollowsEuler
