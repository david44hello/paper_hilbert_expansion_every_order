-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

@[expose] public section

/-!
# Smooth flows, expanding flows and data far from local equilibrium

The notions in Section 1.1 of the paper: solutions of the equations of Euler for a gas with the adiabatic exponent `5/3`,
flows that expand, and data that are smooth in `x` but may be far from every Maxwellian at each point.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **A smooth flow** on `[0, T]`: a twice continuously differentiable solution of the equations of Euler with the adiabatic
exponent `5/3`, in conservation form, with positive density and temperature, that is constant for `x ≤ -L₀` and for
`x ≥ L₀`. The two constant states may be different. -/
structure IsSmoothFlow (T L₀ : ℝ) (U : ℝ → ℝ → State) : Prop where
  T_pos : 0 < T
  smooth_ρ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Icc 0 T ×ˢ univ)
  smooth_u : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 q.2).u) (Icc 0 T ×ˢ univ)
  smooth_θ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Icc 0 T ×ˢ univ)
  pos : ∀ t ∈ Icc 0 T, ∀ x, 0 < (U t x).ρ ∧ 0 < (U t x).θ
  left : ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x ≤ -L₀, U t x = S
  right : ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x ≥ L₀, U t x = S
  mass : ∀ t ∈ Icc 0 T, ∀ x, derivWithin (fun s => (U s x).ρ) (Icc 0 T) t +
    deriv (fun x' => (U t x').ρ * (U t x').u) x = 0
  momentum : ∀ t ∈ Icc 0 T, ∀ x, derivWithin (fun s => (U s x).ρ * (U s x).u) (Icc 0 T) t +
    deriv (fun x' => (U t x').ρ * (U t x').u ^ 2 + (U t x').ρ * (U t x').θ) x = 0
  energy : ∀ t ∈ Icc 0 T, ∀ x,
    derivWithin (fun s => (U s x).ρ * ((U s x).u ^ 2 / 2 + 3 / 2 * (U s x).θ)) (Icc 0 T) t +
      deriv (fun x' => (U t x').ρ * (U t x').u * ((U t x').u ^ 2 / 2 + 5 / 2 * (U t x').θ)) x = 0

/-- `M^E(t, x, v)`, the Maxwellian of the flow. -/
noncomputable def flowGas (U : ℝ → ℝ → State) (t : ℝ) (z : Phase) : ℝ := (U t z.1).gas z.2

/-- `φ(τ, ·)` is the solution of the homogeneous equation `∂_τ φ = Q(φ, φ)` with `φ(0) = g₀`: a solution that does not depend on
`x`. -/
def IsHomSolution (p : ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop :=
  IsSolution 1 p 0 (Ici 0) (fun τ z => φ τ z.2) (fun z => g₀ z.2)

/-- The state of the gas with the distribution `g` of the velocities. -/
noncomputable def gasState (g : Vec3 → ℝ) : State := ⟨dens g, velU g, tempV g⟩

end GasFollowsEuler
