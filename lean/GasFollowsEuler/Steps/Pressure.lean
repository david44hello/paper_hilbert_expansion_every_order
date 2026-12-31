-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma pressureFn_pos {τ s : ℝ} (hτ : 0 < τ) :
    0 < pressureFn τ s := by
  exact mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)

private lemma log_pressureFn {τ s : ℝ} (hτ : 0 < τ) :
    Real.log (pressureFn τ s) = -(5 / 3) * Real.log τ + 2 * s / 3 := by
  rw [pressureFn, Real.log_mul (Real.rpow_pos_of_pos hτ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hτ, Real.log_exp]

/-- The function `p(τ, s)` is convex: `p(τ, s | τ̄, s̄) ≥ 0`. -/
theorem relPressure_nonneg {τ s τb sb : ℝ} (hτ : 0 < τ) (hτb : 0 < τb) : 0 ≤ relPressure τ s τb sb := by
  have ha : 0 < pressureFn τ s := pressureFn_pos hτ
  have hb : 0 < pressureFn τb sb := pressureFn_pos hτb
  have hp := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', log_pressureFn hτ, log_pressureFn hτb] at hp
  have ht := Real.log_le_sub_one_of_pos (div_pos hτ hτb)
  rw [Real.log_div hτ.ne' hτb.ne'] at ht
  have h :
      0 ≤ pressureFn τ s / pressureFn τb sb - 1 +
        5 / 3 * (τ / τb - 1) - 2 / 3 * (s - sb) := by
    linarith only [hp, ht]
  calc
    0 ≤ (pressureFn τ s / pressureFn τb sb - 1 +
        5 / 3 * (τ / τb - 1) - 2 / 3 * (s - sb)) * pressureFn τb sb :=
      mul_nonneg h hb.le
    _ = relPressure τ s τb sb := by
      rw [sub_mul, add_mul, sub_mul, div_mul_cancel₀ _ hb.ne']
      rw [show τ / τb - 1 = (τ - τb) / τb by
        rw [sub_div, div_self hτb.ne']]
      unfold relPressure
      simp only [div_eq_mul_inv]
      ring

private lemma velAdm_bound_ae {p W : ℝ} {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ p * |g v| ≤ max W 0 := by
  have hess : ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    refine ae_le_essSup ?_
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hess] with v hv
  have h : ENNReal.ofReal (ang v ^ p * |g v|) ≤ ENNReal.ofReal W :=
    hv.trans hg.bound
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right W 0)).mp
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left W 0)))

private lemma integrable_centered_sq {p W : ℝ} (hp : 6 < p)
    {g : Vec3 → ℝ} (hg : VelAdm p W g) (u : Vec3) :
    Integrable (fun v : Vec3 => ‖v - u‖ ^ 2 * g v) volume := by
  let C : ℝ := (1 + ‖u‖) ^ 2 * max W 0
  have hi := (integrable_ang_rpow_neg (α := p - 2) (by linarith)).const_mul C
  refine hi.mono' ?_ ?_
  · have hc : Continuous (fun v : Vec3 => ‖v - u‖ ^ 2) := by
      fun_prop
    exact (hc.measurable.mul hg.meas).aestronglyMeasurable
  · filter_upwards [velAdm_bound_ae hg] with v hv
    change ‖(‖v - u‖ ^ 2 * g v)‖ ≤ C * ang v ^ (-(p - 2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have ha := ang_pos v
    have hb : ‖v - u‖ ≤ (1 + ‖u‖) * ang v := by
      calc
        ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
        _ ≤ ang v + ‖u‖ * ang v :=
          add_le_add (norm_le_ang v)
            (le_mul_of_one_le_right (norm_nonneg u) (one_le_ang v))
        _ = (1 + ‖u‖) * ang v := by ring
    have hpow : ang v ^ 2 = ang v ^ p * ang v ^ (-(p - 2)) := by
      rw [← Real.rpow_add ha, show p + -(p - 2) = (2 : ℝ) by ring,
        Real.rpow_two]
    calc
      ‖v - u‖ ^ 2 * |g v| ≤ ((1 + ‖u‖) * ang v) ^ 2 * |g v| :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hb 2) (abs_nonneg _)
      _ = (1 + ‖u‖) ^ 2 * (ang v ^ p * |g v|) * ang v ^ (-(p - 2)) := by
        rw [mul_pow, hpow]
        ring
      _ ≤ C * ang v ^ (-(p - 2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv (sq_nonneg (1 + ‖u‖)))
          (Real.rpow_pos_of_pos ha _).le

private lemma tempV_pos_of_dens_pos {p W : ℝ} (hp : 6 < p)
    {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : 0 < dens g) :
    0 < tempV g := by
  have hi := integrable_centered_sq hp hg (meanV g)
  have hn : 0 ≤ᵐ[volume] (fun v : Vec3 => ‖v - meanV g‖ ^ 2 * g v) :=
    Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  unfold tempV
  refine mul_pos (inv_pos.mpr (mul_pos (by norm_num) hd)) ?_
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  have hne : ∀ᵐ v : Vec3 ∂volume, v ≠ meanV g := by
    have hnull : (volume : Measure Vec3) {meanV g} = 0 := by simp
    apply ae_iff.mpr
    refine measure_mono_null ?_ hnull
    intro v hv
    exact not_not.mp hv
  have hgzero : g =ᵐ[volume] (fun _ : Vec3 => (0 : ℝ)) := by
    filter_upwards [hzero, hne] with v hv hvm
    change ‖v - meanV g‖ ^ 2 * g v = 0 at hv
    have hnorm : 0 < ‖v - meanV g‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hvm)
    exact (mul_eq_zero.mp hv).resolve_left (pow_pos hnorm 2).ne'
  apply hd.ne'
  simpa [dens] using integral_congr_ae hgzero

private lemma integral_relDensity_locMax_nonneg {p W : ℝ} (hp : 6 < p)
    {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : 0 < dens g) :
    0 ≤ ∫ v, relDensity (g v) (locMax g v) := by
  have ht := tempV_pos_of_dens_pos hp hg hd
  apply integral_nonneg
  intro v
  exact relEntropy_integrand_nonneg (hg.nonneg v)
    (maxwellian_pos hd ht (meanV g) v)

/-- The macroscopic part of the identity has a sign for all states of the gas, not only near the reference. -/
theorem macroP_nonneg {p W τb sb : ℝ} (hp : 6 < p) (hτb : 0 < τb) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    0 ≤ macroP τb sb g := by
  have hb : 0 < pressureFn τb sb := pressureFn_pos hτb
  by_cases hz : dens g = 0
  · rw [macroP, if_pos hz]
    exact mul_nonneg (by norm_num) (div_nonneg hb.le hτb.le)
  · rw [macroP, if_neg hz]
    have hd₀ : 0 ≤ dens g := integral_nonneg hg.nonneg
    have hd : 0 < dens g := lt_of_le_of_ne hd₀ (Ne.symm hz)
    exact add_nonneg
      (mul_nonneg hd.le (relPressure_nonneg (inv_pos.mpr hd) hτb))
      (mul_nonneg (mul_nonneg (by norm_num) hb.le)
        (integral_relDensity_locMax_nonneg hp hg hd))

end GasFollowsEuler
