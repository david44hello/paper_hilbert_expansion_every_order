-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.ErrDenseAux

import GasFollowsEuler.Steps.ErrThinAux

import GasFollowsEuler.Steps.ChangeRef

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the pressure

Moments and entropy of a function with a finite norm, the largest entropy for a given bulk, and the bound of `ρ θ` by the entropy
relative to a Maxwellian if the gas is hot.
-/

namespace GasFollowsEuler.PressAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Moments -/

lemma vf_poly {f : Vec3 → ℝ} (hf : VelFin f) {φ : Vec3 → ℝ} (hφ : Measurable φ) {c : ℝ}
    (h : ∀ v, |φ v| ≤ c * ang v ^ 2) : Integrable fun v => φ v * f v := by
  refine (hf.integrable_ang_cube.const_mul c).mono' (hφ.mul hf.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h1 := one_le_ang v
  have hc : 0 ≤ c * ang v ^ 2 := (abs_nonneg _).trans (h v)
  have h0 := hf.nonneg v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  calc |φ v| * f v ≤ c * ang v ^ 2 * f v := mul_le_mul_of_nonneg_right (h v) h0
    _ ≤ c * ang v ^ 2 * f v * ang v := le_mul_of_one_le_right (mul_nonneg hc h0) h1
    _ = c * (ang v ^ 3 * f v) := by ring

/-! ### The entropy relative to a Maxwellian -/

lemma log_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) :
    Real.log (maxwellian ρ u θ v) = Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ)
      - (2 * θ)⁻¹ * ‖v - u‖ ^ 2 := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

/-! ### The radius of the bulk and the entropy -/

/-! ### Hot gas -/

/-! ### The numbers in Lemma 10.1 (i) -/

end GasFollowsEuler.PressAux
