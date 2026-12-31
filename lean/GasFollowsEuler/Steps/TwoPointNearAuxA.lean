-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorr
public import GasFollowsEuler.Steps.TwoRef
public import GasFollowsEuler.Steps.TwoNear
public import GasFollowsEuler.Steps.Pressure
import GasFollowsEuler.Steps.TwoPressAux
import GasFollowsEuler.Steps.TwoPressAuxB
public import GasFollowsEuler.Steps.TwoFluxBound
import GasFollowsEuler.Steps.TwoMacro

import GasFollowsEuler.Steps.Square
import GasFollowsEuler.Steps.ErrSmallAux

public import GasFollowsEuler.Steps.TwoPressAuxB

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.ErrDenseAux

public import GasFollowsEuler.Steps.ErrLinearAux

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

import all GasFollowsEuler.Steps.ChangeRef

import GasFollowsEuler.Steps.CorrLinearAux

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the pointwise bound near the wave

Integrals of `|g - M̄|` with weights that are cut off at the radius `R`, integrals over balls in the units of the bulk, and the tails of
Maxwellians.
-/

namespace GasFollowsEuler.NearAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma ang_ge_one (v : Vec3) : 1 ≤ ang v := one_le_ang v

/-! ### Integrals in the units of a ball -/

lemma affine_int (U : Vec3) {r : ℝ} (hr : 0 < r) (F : Vec3 → ℝ) : ∫ v, F v = r ^ 3 * ∫ z, F (U + r • z) := by
  have h1 := Measure.integral_comp_smul (volume : Measure Vec3) (fun y => F (U + y)) r
  have h2 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [h2, integral_add_left_eq_self F U, abs_of_pos (by positivity), smul_eq_mul] at h1
  rw [h1]
  field_simp

/-- The integral over the ball with the center `U` and the radius `R r`, or over its complement. -/
lemma affine_set (U : Vec3) {r : ℝ} (hr : 0 < r) (R : ℝ) (F : Vec3 → ℝ) :
    (∫ v in Metric.closedBall U (R * r), F v) = r ^ 3 * ∫ z in Metric.closedBall (0 : Vec3) R, F (U + r • z) := by
  have hmem : ∀ z : Vec3, U + r • z ∈ Metric.closedBall U (R * r) ↔ z ∈ Metric.closedBall (0 : Vec3) R := fun z => by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_comm]
    exact mul_le_mul_iff_left₀ hr
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
    affine_int U hr]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Metric.closedBall (0 : Vec3) R
  · simp only [indicator_of_mem hz, indicator_of_mem ((hmem z).2 hz)]
  · simp only [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((hmem z).1 h)]

lemma maxwellian_scaled {ρ α θ r : ℝ} (hr : 0 < r) (hθ : 0 < θ) (Uc U z : Vec3) :
    r ^ 3 * maxwellian (ρ * α) (Uc + r • U) (r ^ 2 * θ) (Uc + r • z) = ρ * maxwellian α U θ z := by
  have h1 : Uc + r • z - (Uc + r • U) = r • (z - U) := by rw [smul_sub]; abel
  have h2 : (2 * Real.pi * (r ^ 2 * θ)) ^ (-(3 : ℝ) / 2) = (r ^ 3)⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
    rw [show 2 * Real.pi * (r ^ 2 * θ) = r ^ 2 * (2 * Real.pi * θ) by ring, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le]
    norm_num
  unfold maxwellian
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h3 : -(r * ‖z - U‖) ^ 2 / (2 * (r ^ 2 * θ)) = -‖z - U‖ ^ 2 / (2 * θ) := by field_simp
  rw [h3]
  field_simp

lemma ang_affine {K : ℝ} (hK : 1 ≤ K) {U : Vec3} {r : ℝ} (hU : ‖U‖ ≤ K) (hr0 : 0 ≤ r) (hr : r ≤ K) (z : Vec3) :
    ang (U + r • z) ≤ 3 * K * ang z := by
  have h1 : ‖U + r • z‖ ≤ K + K * ‖z‖ := by
    refine (norm_add_le _ _).trans (add_le_add hU ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg z)
  have h2 : ang (U + r • z) ≤ 1 + ‖U + r • z‖ := by
    have := ang_sq (U + r • z)
    nlinarith [norm_nonneg (U + r • z), ang_ge_one (U + r • z)]
  have h3 := norm_le_ang z
  have h4 := ang_ge_one z
  have h5 : K * ‖z‖ ≤ K * ang z := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h6 : K ≤ K * ang z := le_mul_of_one_le_right (by linarith) h4
  nlinarith

end GasFollowsEuler.NearAux
