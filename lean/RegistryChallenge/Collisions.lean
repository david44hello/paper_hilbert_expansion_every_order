-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports

@[expose] public section
set_option autoImplicit false

/-! Hard-sphere collisions, the weight, and Maxwellians. -/

namespace BoltzmannRelaxation

open MeasureTheory

open scoped ENNReal RealInnerProductSpace

/-- Three-dimensional velocity space `ℝ³` with the Euclidean norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Unit sphere `𝕊² ⊂ ℝ³`. -/
noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1

/-- Standard surface area measure on `𝕊²` (total mass `4π`, via `Measure.toSphere`). -/
noncomputable def sphereArea : Measure Sphere2 :=
  (volume : Measure Vec3).toSphere

/-- Uniform probability measure `dσ` on `𝕊²` (total mass `1`). -/
noncomputable def sphereProb : Measure Sphere2 :=
  (sphereArea Set.univ)⁻¹ • sphereArea

/-- Scalar Japanese bracket `⟨r⟩ = (1 + r²)^{1/2}`. -/
noncomputable def angR (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

/-- Velocity Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def ang (v : Vec3) : ℝ :=
  angR ‖v‖

/-- Post-collisional velocity `v' = (v + w)/2 + (|v - w|/2) σ`. -/
noncomputable def vPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ

/-- Post-collisional partner velocity `w' = (v + w)/2 - (|v - w|/2) σ`. -/
noncomputable def wPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ

/-- Hard-sphere gain operator `Q⁺(g, h)(v) = ∫_{ℝ³ × 𝕊²} |v - w| g(v') h(w') dw dσ`. -/
noncomputable def Qplus (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2,
    ‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb

/-- Collision frequency `ν_g(v) = ∫_{ℝ³} |v - w| g(w) dw`. -/
noncomputable def nu (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ‖v - w‖ * g w

/-- Hard-sphere collision operator `Q(g, g) = Q⁺(g, g) - g ν_g`. -/
noncomputable def Q (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus g g v - g v * nu g v

/-- Standard basis vector `e_i ∈ ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Global Maxwellian with mass `m₀ > 0`, mean velocity `u ∈ ℝ³`, and temperature `temp > 0`. -/
noncomputable def maxwellian (m0 : ℝ) (u : Vec3) (temp : ℝ) (v : Vec3) : ℝ :=
  m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))

end BoltzmannRelaxation
