-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ChangeRef

import GasFollowsEuler.Steps.StartAux

import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open StartDat (stateDist_nonneg stateDist_comm stateDist_triangle)

/-! ### Maxwellians -/

private lemma gas_meas {S : ℝ → State} (h1 : Measurable fun x => (S x).ρ) (h2 : Measurable fun x => (S x).u)
    (h3 : Measurable fun x => (S x).θ) : Measurable (fun z : Phase => (S z.1).gas z.2) := by
  unfold State.gas maxwellian
  have h1' : Measurable (fun z : Phase => (S z.1).ρ) := h1.comp measurable_fst
  have h2' : Measurable (fun z : Phase => (S z.1).u) := h2.comp measurable_fst
  have h3' : Measurable (fun z : Phase => (S z.1).θ) := h3.comp measurable_fst
  have h4 : Measurable (fun z : Phase => ‖z.2 - (S z.1).u • e1‖) :=
    (measurable_snd.sub (h2'.smul_const e1)).norm
  fun_prop

/-! ### The centered wave as a function of the mass coordinate -/

private lemma continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) :
    Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x x' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact h x x'

/-! ### The proof -/

end GasFollowsEuler
