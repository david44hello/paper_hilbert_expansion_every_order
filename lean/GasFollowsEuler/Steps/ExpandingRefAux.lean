-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows
public import GasFollowsEuler.Steps.DiagonalAux
public import GasFollowsEuler.Steps.DiagonalAuxC
public import GasFollowsEuler.Steps.DiagonalPastAux
public import GasFollowsEuler.Steps.BurgersXAux
public import GasFollowsEuler.Steps.CenteredWave
public import GasFollowsEuler.Steps.ExpandingFlowAuxH

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Helpers for the expanding flow as a reference: scaling, an extension to all times, integrals of powers
-/

namespace GasFollowsEuler.XRef

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-! ### Scaling -/

theorem deriv_scale_time {t₀ : ℝ} (f : ℝ → ℝ) (t : ℝ) : deriv (fun t => f (t / t₀ - 1)) t = deriv f (t / t₀ - 1) / t₀ := by
  have h1 := deriv_comp_mul_left t₀⁻¹ (fun x => f (x - 1)) t
  rw [deriv_comp_sub_const, smul_eq_mul] at h1
  have e : (fun t => f (t / t₀ - 1)) = fun t => f (t₀⁻¹ * t - 1) := by funext t; rw [div_eq_inv_mul]
  rw [e, h1, div_eq_inv_mul, div_eq_inv_mul]

theorem deriv_scale_space {t₀ : ℝ} (f : ℝ → ℝ) (y : ℝ) : deriv (fun y => f (y / t₀)) y = deriv f (y / t₀) / t₀ := by
  have h1 := deriv_comp_mul_left t₀⁻¹ f y
  rw [smul_eq_mul] at h1
  have e : (fun y => f (y / t₀)) = fun y => f (t₀⁻¹ * y) := by funext y; rw [div_eq_inv_mul]
  rw [e, h1, div_eq_inv_mul, div_eq_inv_mul]

theorem second_scale {t₀ : ℝ} (k : ℝ → ℝ → ℝ) (t y : ℝ) :
    Ref.second (fun t y => k (t / t₀ - 1) (y / t₀)) t y = Ref.second k (t / t₀ - 1) (y / t₀) / t₀ ^ 2 := by
  have e1 : (fun s => deriv (fun s' => k (s' / t₀ - 1) (y / t₀)) s) =
      fun s => (fun x => deriv (fun s' => k s' (y / t₀)) x / t₀) (s / t₀ - 1) :=
    funext fun s => deriv_scale_time (fun s' => k s' (y / t₀)) s
  have e2 : (fun s => deriv (fun y' => k (s / t₀ - 1) (y' / t₀)) y) =
      fun s => (fun x => deriv (k x) (y / t₀) / t₀) (s / t₀ - 1) :=
    funext fun s => deriv_scale_space (k (s / t₀ - 1)) y
  have e3 : (deriv fun y' => k (t / t₀ - 1) (y' / t₀)) = fun y' => (fun x => deriv (k (t / t₀ - 1)) x / t₀) (y' / t₀) :=
    funext fun y' => deriv_scale_space (k (t / t₀ - 1)) y'
  unfold Ref.second
  rw [e1, e2, e3, deriv_scale_time (fun x => deriv (fun s' => k s' (y / t₀)) x / t₀),
    deriv_scale_time (fun x => deriv (k x) (y / t₀) / t₀), deriv_scale_space (fun x => deriv (k (t / t₀ - 1)) x / t₀),
    deriv_div_const, deriv_div_const, deriv_div_const]
  simp only [abs_div, div_div]
  rw [← sq, abs_of_nonneg (sq_nonneg t₀)]
  ring

/-! ### Functions that agree near a point -/

/-! ### Continuity of the second derivatives -/

/-! ### An extension of the flow to all times -/

/-! ### Integrals of powers -/

end GasFollowsEuler.XRef
