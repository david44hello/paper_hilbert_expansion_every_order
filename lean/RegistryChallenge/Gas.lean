-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports
public import RegistryChallenge.Collisions

@[expose] public section
set_option autoImplicit false

/-! The norm, the relative entropy, solutions, and states of the gas. -/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-- The unit vector in the direction of the `x`-axis. -/
noncomputable def e1 : Vec3 := stdBasis 0

/-- The density `ρ = ∫ g dv`. -/
noncomputable def dens (g : Vec3 → ℝ) : ℝ := ∫ v, g v

/-- The density `h[a|b] = a log (a / b) - a + b` of the relative entropy. -/
noncomputable def relDensity (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- `Δφ = φ(v') + φ(w') - φ(v) - φ(w)`. -/
noncomputable def collDiff (φ : Vec3 → ℝ) (v w σ : Vec3) : ℝ :=
  φ (vPost v w σ) + φ (wPost v w σ) - φ v - φ w

/-- The phase space `ℝ × ℝ³` of a gas whose state depends on one space variable. -/
abbrev Phase := ℝ × Vec3

/-- The essential supremum of `⟨v⟩^p |g(x, v)|` over all `(x, v)`, written `sup_x ‖g(x, ·)‖_p` in the papers. -/
noncomputable def phaseNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume

/-- The relative entropy `H(f | g) = ∫∫ (f log (f / g) - f + g) dv dx`. For `f ≥ 0` and `g > 0` its integrand is not negative. -/
noncomputable def relEnt (f g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f z) (g z))

/-- `f` is a solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` for the times in `I`, with the datum `f₀` at the time `t₀`:
it is measurable, not negative for the times in `I`, bounded in `‖·‖_p` on `[t₀, T]` for each `T` in `I`, and along almost every free path
`(t, x + (t - t₀) v₁, v)` it is the integral of its derivative `ε⁻¹ Q(f, f)`. -/
structure IsSolution (ε p t₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ f t z
  bounded : ∀ T ∈ I, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume] f₀
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ I,
    IntervalIntegrable (fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t ∧
    f t (z.1 + (t - t₀) * z.2 0, z.2) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2

/-- A state of the gas: density, velocity in the direction of the `x`-axis, and temperature. -/
@[ext] structure State where
  ρ : ℝ
  u : ℝ
  θ : ℝ

namespace State

/-- The Maxwellian of a state. -/
noncomputable def gas (S : State) : Vec3 → ℝ := maxwellian S.ρ (S.u • e1) S.θ

end State

/-- Specific volume, velocity and temperature of a flow as functions of the time and the mass coordinate. -/
structure Ref where
  τ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  θ : ℝ → ℝ → ℝ

namespace Ref

/-- The sum of the absolute values of the second derivatives of `k` in `(t, y)`. -/
noncomputable def second (k : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  |deriv (fun s => deriv (fun s' => k s' y) s) t| + |deriv (fun s => deriv (k s) y) t| + |deriv (deriv (k t)) y|

end Ref

end GasFollowsEuler
