-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Flows
public import RegistryChallenge.Units
public import RegistryChallenge.Approximate
public import RegistryChallenge.Weights

@[expose] public section
set_option autoImplicit false

/-! Hilbert's expansion as a formal series, and the truncated series. -/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The coefficient of `ε^j` in the Taylor series of `f` at zero. -/
noncomputable def coef (j : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv j f 0 / (j.factorial : ℝ)

/-- The coefficients of a formal series: the fields `U_j = (τ_j, u_j, θ_j)`, `j ≥ 0`, and the functions `ψ_j`, `j ≥ 1`. (`ψ_0` is not used.) -/
structure Series where
  τ : ℕ → ℝ → ℝ → ℝ
  u : ℕ → ℝ → ℝ → ℝ
  θ : ℕ → ℝ → ℝ → ℝ
  ψ : ℕ → ℝ → ℝ → Vec3 → ℝ

namespace Series

/-- `τ_0 + ε τ_1 + … + ε^k τ_k`. -/
noncomputable def τs (X : Series) (k : ℕ) (e t y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), e ^ j * X.τ j t y

/-- `u_0 + ε u_1 + … + ε^k u_k`. -/
noncomputable def us (X : Series) (k : ℕ) (e t y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), e ^ j * X.u j t y

/-- `θ_0 + ε θ_1 + … + ε^k θ_k`. -/
noncomputable def θs (X : Series) (k : ℕ) (e t y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), e ^ j * X.θ j t y

/-- `ε ψ_1 + … + ε^n ψ_n`. -/
noncomputable def ψs (X : Series) (n : ℕ) (e t y : ℝ) (c : Vec3) : ℝ := ∑ j ∈ Finset.range n, e ^ (j + 1) * X.ψ (j + 1) t y c

/-- **The truncated series** in the units of the mean free path: the local Maxwellian with the fields up to the order `k`, multiplied by the exponential of the
functions `ψ_j` up to the order `n`, with the cut-off at the velocity `Rs`. The function `F_k` of the paper is `X.approx k k ε (δ ε^{-b})`. -/
noncomputable def approx (X : Series) (k n : ℕ) (ε Rs : ℝ) : Approx where
  τ := fun t y => X.τs k ε (ε * t) (ε * y)
  u := fun t y => X.us k ε (ε * t) (ε * y)
  θ := fun t y => X.θs k ε (ε * t) (ε * y)
  ψ₀ := fun t y c => X.ψs n ε (ε * t) (ε * y) c
  Rs := Rs

/-- `∂_t f + ρ c₁ ∂_y f`. -/
noncomputable def drift (f : ℝ → ℝ → ℝ) (ρ t y : ℝ) (c : Vec3) : ℝ := deriv (fun s => f s y) t + ρ * c 0 * deriv (f t) y

/-- `(∂_t + ρ c₁ ∂_y - (∂_t u + ρ c₁ ∂_y u) ∂_{c₁}) log F` for `F = M e^ψ` without the cut-off, where `log M = -log τ - (3/2) log (2πθ) - |c|²/(2θ)`, with the fields up to the
order `k` and `ψ_j` up to the order `k + 1`. This is the left side of (2.1), divided by `ε`. -/
noncomputable def transport (X : Series) (k : ℕ) (e t y : ℝ) (c : Vec3) : ℝ :=
  -(drift (X.τs k e) (X.τs k e t y)⁻¹ t y c / X.τs k e t y)
    + (‖c‖ ^ 2 / (2 * X.θs k e t y) - 3 / 2) * (drift (X.θs k e) (X.τs k e t y)⁻¹ t y c / X.θs k e t y)
    + drift (fun s z => X.ψs (k + 1) e s z c) (X.τs k e t y)⁻¹ t y c
    + drift (X.us k e) (X.τs k e t y)⁻¹ t y c * (c 0 / X.θs k e t y - fderiv ℝ (X.ψs (k + 1) e t y) c e1)

/-- `F(w) (e^{Δψ} - 1)`, the integrand on the right side of (2.1) without the factor `|c - w|`. -/
noncomputable def coll (X : Series) (k : ℕ) (e t y : ℝ) (c w : Vec3) (σ : Sphere2) : ℝ :=
  maxwellian (X.τs k e t y)⁻¹ 0 (X.θs k e t y) w * Real.exp (X.ψs (k + 1) e t y w) * (Real.exp (collDiff (X.ψs (k + 1) e t y) c w σ.1) - 1)

/-- `F - M = M (e^ψ - 1)`. -/
noncomputable def pert (X : Series) (k : ℕ) (e t y : ℝ) (c : Vec3) : ℝ :=
  maxwellian (X.τs k e t y)⁻¹ 0 (X.θs k e t y) c * (Real.exp (X.ψs (k + 1) e t y c) - 1)

end Series

/-- **Hilbert's expansion** at the smooth flow `U` of Euler, up to the order `k` for the fields and `k + 1` for `ψ`. The functions are smooth, with derivatives that grow at most
like a power of `⟨c⟩`, near each point of the closed strip `[0, T] × ℝ`. The terms with `j ≥ 1` are zero for large `|y|`. The equation (2.1) holds at the orders `1, …, k + 1`, and
at these orders `F` has exactly the fields of the series. (The field `U_{k+1}` does not occur at these orders.) -/
structure IsExpansion (T : ℝ) (U : ℝ → ℝ → State) (X : Series) (k : ℕ) : Prop where
  smooth_τ : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry (X.τ j)) (t, y)
  smooth_u : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry (X.u j)) (t, y)
  smooth_θ : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry (X.θ j)) (t, y)
  /-- `U_0` is the flow of Euler in its mass coordinate. -/
  flow : ∀ t ∈ Icc 0 T, ∀ x, (⟨(X.τ 0 t (flowMass U t x))⁻¹, X.u 0 t (flowMass U t x), X.θ 0 t (flowMass U t x)⟩ : State) = U t x
  /-- The equation of the mass is linear and holds at each order. -/
  mass : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => X.τ j s y) t = deriv (X.u j t) y
  far : ∃ L : ℝ, (∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → X.τ j t y = 0 ∧ X.u j t y = 0 ∧ X.θ j t y = 0) ∧
    ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → ∀ c, X.ψ j t y c = 0
  growth : ∃ (A : ℝ) (q : ℕ), ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc 0 T, ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
    ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ j z.1.1 z.1.2 z.2) (p, c) ∧
      |X.ψ j p.1 p.2 c| + ‖fderiv ℝ (X.ψ j p.1 p.2) c‖ + |deriv (fun s => X.ψ j s p.2 c) p.1| + |deriv (fun z => X.ψ j p.1 z c) p.2| ≤ A * ang c ^ q
  /-- The conditions on the fields: `∫ F (1, c, |c|²) dc = (ρ, 0, 3 ρ θ)` at the orders `1, …, k + 1`. -/
  fields : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc 0 T, ∀ y,
    (∀ i, ∫ c, wt i c * coef j (fun e => X.pert k e t y c) = 0) ∧ ∫ c, ‖c‖ ^ 2 * coef j (fun e => X.pert k e t y c) = 0
  /-- The equation (2.1) at the order `j + 1`. -/
  eq : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y c, coef j (fun e => X.transport k e t y c) =
    ∫ w : Vec3, ∫ σ : Sphere2, ‖c - w‖ * coef (j + 1) (fun e => X.coll k e t y c w σ) ∂sphereProb

end HilbertExpansion
