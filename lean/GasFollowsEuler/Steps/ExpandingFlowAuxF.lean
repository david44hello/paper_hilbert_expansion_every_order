-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxE

@[expose] public section

/-!
# The flow in the mass coordinate: the equations and the second derivatives
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ}

theorem ExpSol.neg_lt (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) : t > -δ :=
  (neg_lt_zero.2 h.δ_pos).trans_le ht

/-- The flow in the mass coordinate as a function of `r` and `s`. -/
noncomputable def expRef (K₀ : ℝ) (r s : ℝ → ℝ → ℝ) : Ref where
  τ := fun t y => (K₀ * ((r t y - s t y) / 6) ^ 3)⁻¹
  u := fun t y => (r t y + s t y) / 2
  θ := fun t y => 3 / 5 * ((r t y - s t y) / 6) ^ 2

theorem ExpSol.smooth_c (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ fun t y => (r t y - s t y) / 6 :=
  (ContDiffOn.sub h.sol.smooth_r h.sol.smooth_s).div_const 6

theorem ExpSol.smooth_τ (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).τ := by
  refine h.smooth_c.comp (Φ := fun c => (K₀ * c ^ 3)⁻¹) (S := Ioi 0) isOpen_Ioi ?_ fun t ht y =>
    h.a_pos.trans (h.rangeT t ht y).1
  exact ContDiffOn.inv (by fun_prop) fun c hc => mul_ne_zero h.K_pos.ne' (pow_ne_zero 3 (ne_of_gt hc))

theorem ExpSol.smooth_u (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).u :=
  (ContDiffOn.add h.sol.smooth_r h.sol.smooth_s).div_const 2

theorem ExpSol.smooth_θ (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).θ :=
  h.smooth_c.comp (Φ := fun c => 3 / 5 * c ^ 2) (S := univ) isOpen_univ (by fun_prop) fun _ _ _ => mem_univ _

end

end GasFollowsEuler.XFlow
