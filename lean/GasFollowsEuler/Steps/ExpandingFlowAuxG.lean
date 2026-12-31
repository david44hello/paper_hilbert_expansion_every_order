-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxF

public import GasFollowsEuler.Steps.CenteredWave

@[expose] public section

/-!
# The flow turns into rarefaction waves: the comparison in the mass coordinate
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- The state with the speed of sound `c` on the isentrope with the constant `K₀`. -/
noncomputable def stC (K₀ c u : ℝ) : State := ⟨K₀ * c ^ 3, u, 3 / 5 * c ^ 2⟩

/-- The states at the two ends. -/
structure Ends (K₀ L : ℝ) (r s : ℝ → ℝ → ℝ) (A B : State) : Prop where
  cA : 0 < A.sound
  cB : 0 < B.sound
  hA : A = stC K₀ A.sound A.u
  hB : B = stC K₀ B.sound B.u
  rA : r 0 (-L) = A.u + 3 * A.sound
  sA : s 0 (-L) = A.u - 3 * A.sound
  rB : r 0 L = B.u + 3 * B.sound
  sB : s 0 L = B.u - 3 * B.sound

theorem stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  have h1 := abs_sub_le S.ρ S'.ρ S''.ρ
  have h2 := abs_sub_le S.u S'.u S''.u
  have h3 := abs_sub_le S.θ S'.θ S''.θ
  linarith

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ} {A B : State}

theorem expRef_state (t y : ℝ) :
    (expRef K₀ r s).state t y = stC K₀ ((r t y - s t y) / 6) ((r t y + s t y) / 2) := by
  simp only [Ref.state, expRef, stC, inv_inv]

end

end GasFollowsEuler.XFlow
