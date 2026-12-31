-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Flows
public import RegistryChallenge.Units

@[expose] public section
set_option autoImplicit false

/-! Approximate solutions and their mass coordinate. -/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The data of an approximate solution: the specific volume `τ̄`, the velocity `ū` and the temperature `θ̄` as functions of `(t, y)`, the
function `ψ⁰(t, y, c)`, and the radius `R_*` of the cut-off. -/
structure Approx where
  τ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  θ : ℝ → ℝ → ℝ
  ψ₀ : ℝ → ℝ → Vec3 → ℝ
  Rs : ℝ

namespace Approx

/-- The density `ρ̄ = 1/τ̄`. -/
noncomputable def ρ (F : Approx) (t y : ℝ) : ℝ := (F.τ t y)⁻¹

/-- `ψ = ϑ₀(|c|/R_*) ψ⁰` with a smooth function `ϑ₀` that is one on `[0, 1]` and zero on `[2, ∞)`. -/
noncomputable def ψ (F : Approx) (t y : ℝ) (c : Vec3) : ℝ := Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c

/-- The Maxwellian `M = ρ̄ (2π θ̄)^{-3/2} e^{-|c|²/(2θ̄)}`. -/
noncomputable def maxw (F : Approx) (t y : ℝ) : Vec3 → ℝ := maxwellian (F.ρ t y) 0 (F.θ t y)

/-- `F = M e^ψ`. -/
noncomputable def gas (F : Approx) (t y : ℝ) (c : Vec3) : ℝ := F.maxw t y c * Real.exp (F.ψ t y c)

/-- `𝖺 = ∂_t ū`. -/
noncomputable def acc (F : Approx) (t y : ℝ) : ℝ := deriv (fun s => F.u s y) t

/-- `𝖻 = ρ̄ ∂_y ū`. This is the derivative of the velocity with respect to `x`. -/
noncomputable def ux (F : Approx) (t y : ℝ) : ℝ := F.ρ t y * deriv (F.u t) y

/-- The error in the equation:
`𝖱₀ = ∂_t F + ρ̄ c₁ ∂_y F - (∂_t ū + ρ̄ c₁ ∂_y ū) ∂_{c₁} F - Q(F, F)`. -/
noncomputable def residual (F : Approx) (t y : ℝ) (c : Vec3) : ℝ :=
  deriv (fun s => F.gas s y c) t + F.ρ t y * c 0 * deriv (fun z => F.gas t z c) y
    - (F.acc t y + c 0 * F.ux t y) * fderiv ℝ (F.gas t y) c e1 - Q (F.gas t y) c

/-- The state of the approximate solution at `(t, y)`. -/
noncomputable def state (F : Approx) (t y : ℝ) : State := ⟨F.ρ t y, F.u t y, F.θ t y⟩

/-- `F^A(t, x, v) = F(t, y^A(t, x), v - u^A(t, x) e₁)` with the mass coordinate `Y = y^A`. -/
noncomputable def field (F : Approx) (Y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  F.gas t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)

/-- `F^A` in the original units, where the mean free path is `ε`. -/
noncomputable def fieldEps (F : Approx) (Y : ℝ → ℝ → ℝ) (ε t : ℝ) (z : Phase) : ℝ := F.field Y (t / ε) (z.1 / ε, z.2)

end Approx

/-- The mass coordinate of a flow with the density `ρ` and the velocity `u`:
`y(t, x) = -∫₀ᵗ (ρ u)(s, 0) ds + ∫₀ˣ ρ(t, z) dz`. -/
noncomputable def flowMass (U : ℝ → ℝ → State) (t x : ℝ) : ℝ :=
  -(∫ s in (0 : ℝ)..t, (U s 0).ρ * (U s 0).u) + ∫ z in (0 : ℝ)..x, (U t z).ρ

/-- The constants in the definition of an approximate solution: `K` stands for the constants `C`, `c` is the rate in the initial layer, the
fields are constant for `y ≤ -C₀/ε` and for `y ≥ C₀/ε`, `q` is the power of the velocity, `ε^{K₀}` is the smallest error, and the cut-off is at the
velocity `R_* = δ ε^{-b}`. -/
structure Consts where
  K : ℝ
  c : ℝ
  C₀ : ℝ
  q : ℕ
  K₀ : ℕ
  b : ℝ
  δ : ℝ

/-- `R = ε^{-b}`. -/
noncomputable def Consts.R (k : Consts) (ε : ℝ) : ℝ := ε ^ (-k.b)

/-- The constants are admissible. -/
structure Consts.Good (k : Consts) : Prop where
  one_le_K : 1 ≤ k.K
  c_pos : 0 < k.c
  C₀_pos : 0 < k.C₀
  b_pos : 0 < k.b
  δ_pos : 0 < k.δ
  δ_le : k.δ ≤ 1

/-- **An approximate solution** `F = M e^ψ` with the error `r(t)`, near the flow `U` of Euler on `[0, T]`, in the units of the mean free path:
the conditions (A1) to (A4). The functions are smooth in a neighbourhood of each point of the closed strip `[0, T/ε] × ℝ`. -/
structure IsApprox (k : Consts) (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) : Prop where
  good : k.Good
  T_pos : 0 < T
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  radius : F.Rs = k.δ * k.R ε
  smooth_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.τ) (t, y)
  smooth_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.u) (t, y)
  smooth_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, y)
  smooth_ψ : ∀ t ∈ Icc 0 (T / ε), ∀ y c, ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => F.ψ₀ q.1.1 q.1.2 q.2) ((t, y), c)
  -- (A1)
  mass : ∀ t ∈ Icc 0 (T / ε), ∀ y, deriv (fun s => F.τ s y) t = deriv (F.u t) y
  box_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.K⁻¹ ≤ F.τ t y ∧ F.τ t y ≤ k.K
  box_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |F.u t y| ≤ k.K
  box_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ k.K
  near : ∀ t ∈ Icc 0 (T / ε), ∀ x, |F.ρ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).ρ| ≤ k.K * ε ∧
    |F.u t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).u| ≤ k.K * ε ∧
    |F.θ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).θ| ≤ k.K * ε
  first_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.τ s y) t| ≤ k.K * ε ∧ |deriv (F.τ t) y| ≤ k.K * ε
  first_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.u s y) t| ≤ k.K * ε ∧ |deriv (F.u t) y| ≤ k.K * ε
  first_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.θ s y) t| ≤ k.K * ε ∧ |deriv (F.θ t) y| ≤ k.K * ε
  second : ∀ t ∈ Icc 0 (T / ε), ∀ y, Ref.second F.τ t y ≤ k.K * ε ^ 2 ∧ Ref.second F.u t y ≤ k.K * ε ^ 2 ∧
    Ref.second F.θ t y ≤ k.K * ε ^ 2
  left : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≤ -(k.C₀ / ε), scaleFlow ε U t x = S) ∧ ∀ y ≤ -(k.C₀ / ε), F.state t y = S
  right : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≥ k.C₀ / ε, scaleFlow ε U t x = S) ∧ ∀ y ≥ k.C₀ / ε, F.state t y = S
  -- (A2)
  ψ_le : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |F.ψ₀ t y c| + ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ k.K * ε * ang c ^ k.q
  ψ_y : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |deriv (fun z => F.ψ₀ t z c) y| ≤ k.K * ε ^ 2 * ang c ^ k.q
  ψ_t : ∀ t ∈ Icc 0 (T / ε), ∀ y c,
    |deriv (fun s => F.ψ₀ s y c) t| ≤ k.K * ε * (ε + Real.exp (-(k.c * t))) * ang c ^ k.q
  ψ_far : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.C₀ / ε ≤ |y| → ∀ c, F.ψ₀ t y c = 0
  -- (A3)
  dens_eq : ∀ t ∈ Icc 0 (T / ε), ∀ y, ∫ c, F.gas t y c = F.ρ t y
  mom_eq : ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ i : Fin 3, ∫ c, c i * F.gas t y c = 0
  -- (A4)
  error : ∀ t ∈ Icc 0 (T / ε), ∀ y c,
    |F.residual t y c| ≤ k.K * (r t + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ k.q * F.gas t y c
  r_int : IntervalIntegrable r volume 0 (T / ε)
  r_lower : ∀ t ∈ Icc 0 (T / ε), ε ^ k.K₀ ≤ r t
  r_upper : ∀ t ∈ Icc 0 (T / ε), r t ≤ k.K * ∫ s in (0 : ℝ)..(T / ε), r s

/-- `Y = y^A` is the mass coordinate of the approximate solution on `[0, T]`: `y^A(0, 0) = 0`, `∂_x y^A = ρ^A` and `∂_t y^A = -ρ^A u^A`, where
`ρ^A(t, x) = ρ̄(t, y^A(t, x))` and `u^A` is defined in the same way. -/
structure IsMassMap (F : Approx) (T : ℝ) (Y : ℝ → ℝ → ℝ) : Prop where
  zero : Y 0 0 = 0
  space : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (Y t) (F.ρ t (Y t x)) x
  time : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => Y s x) (-(F.ρ t (Y t x) * F.u t (Y t x))) (Icc 0 T) t

end HilbertExpansion
