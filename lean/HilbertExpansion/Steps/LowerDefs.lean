-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoFlowMain

public import GasFollowsEuler.Steps.TwoFluxBound

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.TwoMixedTest

public import HilbertExpansion.Steps.ProdCorr

public import HilbertExpansion.Steps.IdentityAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The lower bound for `k = 0`: test functions and the integrals in the estimate
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The derivative `(∂_t + v₁ ∂_x) ζ(t, x)` times `ψ(v)`. -/
noncomputable def freeTest (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  (deriv (fun r => ζ (r, z.1)) t + z.2 0 * deriv (fun x => ζ (t, x)) z.1) * ψ z.2

/-- A smooth function with compact support in `(0, T) × ℝ`. -/
structure IsTimeTest (T : ℝ) (ζ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ζ
  compact : HasCompactSupport ζ
  inside : tsupport ζ ⊆ Ioo 0 T ×ˢ univ

/-- The distance `∫∫ ⟨v⟩ |g - M| dv dx` over `|x| ≤ r` between a gas and the Maxwellians with the states `S x`. -/
noncomputable def lowerMass (r : ℝ) (S : ℝ → State) (g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (-r) r, ∫⁻ v, ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)

/-- The integral over `|x| ≤ r` of the tested collision term. -/
noncomputable def lowerColl (r : ℝ) (ψ : Vec3 → ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (-r) r, ENNReal.ofReal |∫ v, Q (fun w => g (x, w)) v * ψ v|

/-- The entropy of the gas at the point `x` relative to the Maxwellian with the state `S x`. -/
noncomputable def lowerEnt (S : ℝ → State) (g : Phase → ℝ) (x : ℝ) : ℝ :=
  velEnt (fun v => g (x, v)) (S x).gas

/-- `ρ² r_b` at the point `x`, where `r_b` is the radius of the bulk. -/
noncomputable def lowerWeight (g : Phase → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dens (fun v => g (x, v)) ^ 2 * bulkRadius (fun v => g (x, v)))

/-- The integral of `ρ² r_b` over the points where the relative entropy is at least one. -/
noncomputable def lowerFar (S : ℝ → State) (g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℝ | 1 ≤ lowerEnt S g x}, lowerWeight g x

/-- The integral of the entropy production over all `x`. -/
noncomputable def lowerProd (g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, entProd (fun v => g (x, v))

end HilbertExpansion
