-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAux

import Mathlib.Tactic

@[expose] public section

/-! # Homogeneous solutions as functions of the velocity, translations and dilations -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Solutions that do not depend on `x` -/

/-- A solution of `∂_t φ = Q(φ, φ)` for functions of the velocity. -/
structure HomSol (p t₀ : ℝ) (I : Set ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  nonneg : ∀ t ∈ I, ∀ v, 0 ≤ φ t v
  bounded : ∀ T ∈ I, ∃ W : ℝ, 0 ≤ W ∧ ∀ t ∈ Icc t₀ T, ∀ᵐ v : Vec3, ang v ^ p * |φ t v| ≤ W
  init : ∀ᵐ v : Vec3, φ t₀ v = g₀ v
  mild : ∀ᵐ v : Vec3, ∀ t ∈ I, IntervalIntegrable (fun s => Q (φ s) v) volume t₀ t ∧
    φ t v = φ t₀ v + ∫ s in t₀..t, Q (φ s) v

/-! ### Translations and dilations of the velocity -/

/-- `g ↦ g(U + s c)`. -/
def tr (U : Vec3) (s : ℝ) (g : Vec3 → ℝ) (c : Vec3) : ℝ := g (U + s • c)

lemma tr_ae {U : Vec3} {s : ℝ} (hs : 0 < s) {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) :
    ∀ᵐ c : Vec3, P (U + s • c) := by
  have h1 : Measure.QuasiMeasurePreserving (fun c : Vec3 => s • c) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have := Measure.map_addHaar_smul (volume : Measure Vec3) hs.ne'
    change Measure.map (fun c : Vec3 => s • c) volume ≪ volume
    rw [this]
    exact Measure.smul_absolutelyContinuous
  have h2 : ∀ᵐ x : Vec3, P (U + x) := (measurePreserving_add_left volume U).quasiMeasurePreserving.ae h
  exact Measure.QuasiMeasurePreserving.ae (f := fun c : Vec3 => s • c) h1 h2

/-! ### The weights are comparable -/

/-! ### Moments -/

end GasFollowsEuler.HomAux
