-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAux

public import GasFollowsEuler.Steps.Hellinger

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: functions of the velocity, and two facts on sequences
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Elementary inequalities -/

/-! ### Bounds for functions with a bound for the norm -/

lemma velAdm_of_ae {p W : ℝ} {g : Vec3 → ℝ} (hm : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (h : ∀ᵐ v, ang v ^ p * g v ≤ W) : VelAdm p W g := by
  refine ⟨hm, h0, essSup_le_of_ae_le _ ?_⟩
  filter_upwards [h] with v hv
  rw [abs_of_nonneg (h0 v)]
  exact ENNReal.ofReal_le_ofReal hv

/-! ### The distance to the local Maxwellian -/

/-! ### Two facts on sequences and sets -/

/-- A function with a finite integral over the line is small at some generic point far away. -/
lemma pick {E : ℝ → ℝ≥0∞} (hE : Measurable E) (hfin : (∫⁻ x, E x) ≠ ⊤) {T : ℝ} (hT : T ≠ 0) (x : ℝ) {P : ℝ → Prop}
    (hP : ∀ᵐ α, P α) {ε : ℝ≥0∞} (hε : 0 < ε) (k : ℝ) : ∃ α, k < α ∧ P α ∧ E (x + T * α) < ε := by
  by_contra hcon
  push Not at hcon
  have hint : (∫⁻ α, E (x + T * α)) ≠ ⊤ := by
    have h1 := (Real.map_volume_mul_left hT)
    have h2 : (∫⁻ α, E (x + T * α)) = ENNReal.ofReal |T⁻¹| * ∫⁻ y, E y := by
      calc (∫⁻ α, E (x + T * α)) = ∫⁻ y, E (x + y) ∂(Measure.map (fun α => T * α) volume) :=
            (lintegral_map (hE.comp (measurable_const_add x)) (measurable_const_mul T)).symm
        _ = ENNReal.ofReal |T⁻¹| * ∫⁻ y, E (x + y) := by
            rw [h1, lintegral_smul_measure]; rfl
        _ = _ := by rw [lintegral_add_left_eq_self]
    rw [h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hm : Measurable fun α => E (x + T * α) := hE.comp (by fun_prop)
  have hmk := mul_meas_ge_le_lintegral hm ε (μ := volume)
  have htop : volume {α : ℝ | ε ≤ E (x + T * α)} = ⊤ := by
    rw [← top_le_iff, ← Real.volume_Ioi (a := k)]
    refine measure_mono_ae ?_
    filter_upwards [hP] with α hα hk
    exact hcon α hk hα
  rw [htop, ENNReal.mul_top hε.ne'] at hmk
  exact hint (top_le_iff.mp hmk)

end GasFollowsEuler.MeansAux
