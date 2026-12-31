-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.TwoTail

public import GasFollowsEuler.Steps.TwoPressAux

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# The entropy and the pressure of a normal function near a Maxwellian

The comparison in the proof of Lemma 10.1 (ii), in the units of the bulk.
-/

namespace GasFollowsEuler.PressAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Tails -/

/-- A function that decays like `⟨v⟩^{-(N+4)}` outside of the ball with the radius `R`. -/
lemma tail_int : ∃ J ≥ (1 : ℝ), ∀ N : ℕ, ∀ F : Vec3 → ℝ, Measurable F → ∀ K ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ),
    (∀ v ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, |F v| ≤ K * (ang v ^ (N + 4))⁻¹) →
      IntegrableOn F (Metric.closedBall (0 : Vec3) R)ᶜ ∧
        |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, F v| ≤ K * J * (R ^ N)⁻¹ := by
  have hi : Integrable fun v : Vec3 => ang v ^ (-(4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  have hI0 : 0 ≤ ∫ v : Vec3, ang v ^ (-(4 : ℝ)) := integral_nonneg fun v => ang_rpow_nonneg v _
  refine ⟨1 + ∫ v : Vec3, ang v ^ (-(4 : ℝ)), by linarith, fun N F hF K hK R hR h => ?_⟩
  have hR0 : 0 < R := by linarith
  have hTm : MeasurableSet (Metric.closedBall (0 : Vec3) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hb : ∀ v ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, |F v| ≤ K * (R ^ N)⁻¹ * ang v ^ (-(4 : ℝ)) := by
    intro v hv
    refine (h v hv).trans ?_
    have h1 : R ≤ ang v := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
      exact hv.le.trans (norm_le_ang v)
    have ha := ang_pos v
    have h2 : ang v ^ (-(4 : ℝ)) = (ang v ^ 4)⁻¹ := by
      rw [Real.rpow_neg ha.le]; norm_cast
    rw [h2, pow_add, mul_inv, mul_assoc]
    gcongr
  have hi' := (hi.const_mul (K * (R ^ N)⁻¹)).integrableOn (s := (Metric.closedBall (0 : Vec3) R)ᶜ)
  refine ⟨hi'.mono' hF.aestronglyMeasurable ((ae_restrict_iff' hTm).mpr (ae_of_all _ hb)), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi' ((ae_restrict_iff' hTm).mpr (ae_of_all _ hb))).trans ?_
  refine (setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun v => ?_)).trans ?_
  · exact mul_nonneg (by positivity) (ang_rpow_nonneg v _)
  · rw [integral_const_mul]
    have h0 : 0 ≤ K * (R ^ N)⁻¹ := by positivity
    nlinarith

/-- The part of `e^{-|v|}` outside of a ball. -/
lemma exp_tail (N : ℕ) : ∃ K ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ),
    IntegrableOn (fun v : Vec3 => Real.exp (-‖v‖)) (Metric.closedBall (0 : Vec3) R)ᶜ ∧
      (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, Real.exp (-‖v‖)) ≤ K * (R ^ N)⁻¹ := by
  obtain ⟨J, hJ, HJ⟩ := tail_int
  set c : ℝ := 2 ^ (N + 4) * ((N + 4).factorial : ℝ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + c * J, by nlinarith, fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := HJ N (fun v : Vec3 => Real.exp (-‖v‖)) (by fun_prop) c hc0.le R hR (fun v hv => by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have hv1 : 1 ≤ ‖v‖ := hR.trans hv.le
    have h3 : ang v ≤ 2 * ‖v‖ := by
      have h4 := ang_sq v
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h4]; nlinarith
    have h5 := Real.pow_div_factorial_le_exp ‖v‖ (norm_nonneg v) (N + 4)
    have h6 : (0 : ℝ) < ((N + 4).factorial : ℝ) := by positivity
    rw [div_le_iff₀ h6] at h5
    have ha := ang_pos v
    rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc ang v ^ (N + 4) ≤ (2 * ‖v‖) ^ (N + 4) := by gcongr
      _ = 2 ^ (N + 4) * ‖v‖ ^ (N + 4) := by rw [mul_pow]
      _ ≤ 2 ^ (N + 4) * (Real.exp ‖v‖ * ((N + 4).factorial : ℝ)) := by gcongr
      _ = _ := by rw [hc]; ring)
  refine ⟨h1, (le_abs_self _).trans (h2.trans ?_)⟩
  have : 0 ≤ (R ^ N)⁻¹ := by positivity
  linarith

/-! ### The moments on the ball -/

lemma coord_int {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v : Vec3 => v 0 * g v :=
  vf_poly hg (by fun_prop) (c := 1) fun v => by
    rw [one_mul]
    exact (abs_apply_le_ang v 0).trans (le_self_pow₀ (one_le_ang v) (by norm_num))

/-! ### The comparison -/

end GasFollowsEuler.PressAux
