-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

import Mathlib.Tactic

@[expose] public section

/-!
# Truncated series and their normalization

A truncated series `F = M e^ψ` satisfies (A1) and (A2), but the conditions (A3) on the density and the mean velocity only up to a small error.
Here is the way from such a function to an approximate solution. In place of `α + β c₁` in the exponent we add to `F` itself the function
`(a + b · c) η(c)` with a fixed function `η` that is zero for `|c| ≥ 1`. So the equations for `a` and `b` are linear.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The conditions -/

/-- The condition (A1) for the fields of `F`, with the constant `K` and the length `C₀`. -/
structure IsFields (K C₀ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) : Prop where
  smooth_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.τ) (t, y)
  smooth_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.u) (t, y)
  smooth_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, y)
  mass : ∀ t ∈ Icc 0 (T / ε), ∀ y, deriv (fun s => F.τ s y) t = deriv (F.u t) y
  box_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, K⁻¹ ≤ F.τ t y ∧ F.τ t y ≤ K
  box_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |F.u t y| ≤ K
  box_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ K
  near : ∀ t ∈ Icc 0 (T / ε), ∀ x, |F.ρ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).ρ| ≤ K * ε ∧
    |F.u t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).u| ≤ K * ε ∧
    |F.θ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).θ| ≤ K * ε
  first_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.τ s y) t| ≤ K * ε ∧ |deriv (F.τ t) y| ≤ K * ε
  first_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.u s y) t| ≤ K * ε ∧ |deriv (F.u t) y| ≤ K * ε
  first_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.θ s y) t| ≤ K * ε ∧ |deriv (F.θ t) y| ≤ K * ε
  second : ∀ t ∈ Icc 0 (T / ε), ∀ y, Ref.second F.τ t y ≤ K * ε ^ 2 ∧ Ref.second F.u t y ≤ K * ε ^ 2 ∧ Ref.second F.θ t y ≤ K * ε ^ 2
  left : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≤ -(C₀ / ε), scaleFlow ε U t x = S) ∧ ∀ y ≤ -(C₀ / ε), F.state t y = S
  right : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≥ C₀ / ε, scaleFlow ε U t x = S) ∧ ∀ y ≥ C₀ / ε, F.state t y = S

/-- The bounds for `ψ⁰` near the point `(t, y)`, for all `c`: `|ψ⁰| + |∇ψ⁰| ≤ K ε ⟨c⟩^q` and `|∂_t ψ⁰|, |∂_y ψ⁰| ≤ K ε² ⟨c⟩^q`. -/
def ExpBound (K ε : ℝ) (q : ℕ) (F : Approx) (p : ℝ × ℝ) : Prop :=
  ∀ c : Vec3, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) (p, c) ∧
    |F.ψ₀ p.1 p.2 c| + ‖fderiv ℝ (F.ψ₀ p.1 p.2) c‖ ≤ K * ε * ang c ^ q ∧
    |deriv (fun s => F.ψ₀ s p.2 c) p.1| ≤ K * ε ^ 2 * ang c ^ q ∧ |deriv (fun z => F.ψ₀ p.1 z c) p.2| ≤ K * ε ^ 2 * ang c ^ q

/-- (A1) and (A2) without an initial layer. The bounds for `ψ⁰` hold in a neighbourhood of each point of the closed strip. -/
structure IsPre (k : Consts) (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) : Prop extends IsFields k.K k.C₀ T ε U F where
  good : k.Good
  hbq : k.b * k.q ≤ 1 / 2
  T_pos : 0 < T
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  radius : F.Rs = k.δ * k.R ε
  ψ_near : ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound k.K ε k.q F p
  ψ_far : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.C₀ / ε ≤ |y| → ∀ c, F.ψ₀ t y c = 0

/-- The constants `K`, `C₀` and `q` in `k`. In the estimates below the constants depend only on these three numbers, and only the bound `ε₀` for `ε` depends on
the cut-off, that is, on `b` and `δ`. So `b` and `δ` can be chosen after all constants. -/
def Consts.Same (k : Consts) (K C₀ : ℝ) (q : ℕ) : Prop := k.K = K ∧ k.C₀ = C₀ ∧ k.q = q

/-- The weights `1`, `c₁`, `c₂`, `c₃` in (A3). -/
noncomputable def wt : Option (Fin 3) → Vec3 → ℝ
  | none, _ => 1
  | some i, c => c i

/-- The defect in (A3): `∫ F (1, c) dc - (ρ̄, 0)`. -/
noncomputable def Approx.defect (F : Approx) (j : Option (Fin 3)) (t y : ℝ) : ℝ :=
  (∫ c, wt j c * F.gas t y c) - (if j = none then F.ρ t y else 0)

/-- A truncated series with an error of the order `ε^N` in the units of the mean free path: (A3) and (A4) hold up to `ε^N`. -/
structure IsRaw (k : Consts) (N : ℕ) (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) : Prop extends IsPre k T ε U F where
  defect_le : ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ j, |F.defect j t y| ≤ k.K * ε ^ N ∧ |deriv (fun s => F.defect j s y) t| ≤ k.K * ε ^ N ∧
    |deriv (F.defect j t) y| ≤ k.K * ε ^ N
  res : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |F.residual t y c| ≤ k.K * (ε ^ N + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ k.q * F.gas t y c

/-! ### The normalization -/

/-- A smooth function that depends only on `|c|`, is one for `|c| ≤ 1/2` and zero for `|c|² ≥ 1/2`. -/
noncomputable def bump (c : Vec3) : ℝ := Real.smoothTransition (2 - 4 * ‖c‖ ^ 2)

/-- `∫ η dc` for `j = none` and `∫ c_i² η dc` for `j = i`. -/
noncomputable def bumpMom (j : Option (Fin 3)) : ℝ := ∫ c, wt j c ^ 2 * bump c

/-- The function `(a + b · c) η(c)` that corrects the density and the mean velocity of `F`. -/
noncomputable def Approx.fix (F : Approx) (t y : ℝ) (c : Vec3) : ℝ := -(∑ j, F.defect j t y / bumpMom j * wt j c) * bump c

/-- The normalized function: `F + (a + b · c) η(c)`, written as `M e^ψ`. -/
noncomputable def Approx.norm (F : Approx) : Approx where
  τ := F.τ
  u := F.u
  θ := F.θ
  ψ₀ := fun t y c => F.ψ₀ t y c + Real.log (1 + F.fix t y c / F.gas t y c)
  Rs := F.Rs

/-! ### The first term of the series -/

/-- The first correction in the units of the flow, `ψ₁ = -(θ^{-1/2} ∂_yu χ₁(θ^{-1/2} c) + θ^{-1} ∂_yθ χ₄(θ^{-1/2} c))`, as a function of the slopes
`a = ∂_yu`, `b = ∂_yθ` and of `θ`. -/
noncomputable def firstExp (χ₁ χ₄ : Vec3 → ℝ) (a b θ : ℝ) (c : Vec3) : ℝ :=
  -((Real.sqrt θ)⁻¹ * a * χ₁ ((Real.sqrt θ)⁻¹ • c) + θ⁻¹ * b * χ₄ ((Real.sqrt θ)⁻¹ • c))

/-- The series up to the first order for the flow `G` in its mass coordinate: the fields are the ones of the flow, and `ψ⁰ = ε ψ₁`. -/
noncomputable def firstApprox (G : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ε Rs : ℝ) : Approx where
  τ := fun t y => G.τ (ε * t) (ε * y)
  u := fun t y => G.u (ε * t) (ε * y)
  θ := fun t y => G.θ (ε * t) (ε * y)
  ψ₀ := fun t y c => ε * firstExp χ₁ χ₄ (G.a (ε * t) (ε * y)) (G.b (ε * t) (ε * y)) (G.θ (ε * t) (ε * y)) c
  Rs := Rs

end HilbertExpansion
