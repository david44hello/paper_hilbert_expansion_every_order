-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the stability of the linearized equation -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Scalar inequality along a path -/

/-! ### Velocity estimates -/

lemma linS_measurable_ang : Measurable ang := core_ang_meas

lemma linS_dist_le (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
  have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw.le
  nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]

/-- `ang · g` is integrable for `g` with the weight `p > 6`. -/
lemma linS_int_ang {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) : Integrable (fun w => ang w * g w) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 1 by linarith)).const_mul A
  refine h1.mono' (ha.mul hg).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  have hw' := ang_pos w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw'.le (hn w))]
  calc ang w * g w ≤ ang w * (A * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw hw'.le
    _ = A * ang w ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hw', Real.rpow_one]; ring

lemma linS_int_nu {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) := by
  refine ((linS_int_ang hp hg hn hb).const_mul (2 * ang v)).mono'
    (by fun_prop : Measurable fun w => ‖v - w‖ * g w).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
  calc _ ≤ (2 * ang v * ang w) * g w := mul_le_mul_of_nonneg_right (linS_dist_le v w) (hn w)
    _ = _ := by ring

end GasFollowsEuler
