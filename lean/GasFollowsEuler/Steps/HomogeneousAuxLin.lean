-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAux

public import BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core



import Mathlib.Tactic

@[expose] public section

/-! # The linear homogeneous equation: the flow with a Gaussian weight and the uniform bound -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma hom_std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma hom_std_cont : Continuous stdGas := by unfold stdGas maxwellian; fun_prop

lemma hom_std_bound (p : ℝ) (hp : 0 ≤ p) : ∃ W > (0 : ℝ), ∀ v : Vec3, stdGas v ≤ W * ang v ^ (-p) := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  exact ⟨K, hK, fun v => hom_unweight.mp (h v)⟩

/-! ### The uniform bound -/

/-- Solutions of the linear equation in the space with the weight `p`. -/
structure LinCl (p : ℝ) (h : ℝ → Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  bdd : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |h t v| ≤ B
  sol : ∀ T ≥ 0, HomLin 0 T (fun _ => stdGas) h

lemma LinCl.shift {p c : ℝ} {h : ℝ → Vec3 → ℝ} (hh : LinCl p h) (hc : 0 ≤ c) : LinCl p fun t => h (t + c) := by
  refine ⟨hh.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)), fun T => ?_, fun T hT => ?_⟩
  · obtain ⟨B, hB⟩ := hh.bdd (T + c)
    exact ⟨B, fun t ht => hB (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · have h1 := (hh.sol (T + c) (by linarith)).sub (s₀ := 0 + c) (e' := T + c) (by linarith) (by linarith) le_rfl
    exact h1.shift hT

lemma LinCl.sub {p : ℝ} (H : CitedInputs) (hp : 6 < p) {h b : ℝ → Vec3 → ℝ} (hh : LinCl p h) (hb : LinCl p b) :
    LinCl p fun t v => 1 * h t v + (-1) * b t v := by
  refine ⟨?_, fun T => ?_, fun T hT => ?_⟩
  · have h1 : Measurable fun q : ℝ × Vec3 => h q.1 q.2 := hh.meas
    have h2 : Measurable fun q : ℝ × Vec3 => b q.1 q.2 := hb.meas
    exact (h1.const_mul 1).add (h2.const_mul (-1))
  · obtain ⟨B1, hB1⟩ := hh.bdd T
    obtain ⟨B2, hB2⟩ := hb.bdd T
    refine ⟨B1 + B2, fun t ht => ?_⟩
    filter_upwards [hB1 t ht, hB2 t ht] with v h1 h2
    have h3 : |1 * h t v + (-1) * b t v| ≤ |h t v| + |b t v| := by
      calc _ ≤ |1 * h t v| + |(-1) * b t v| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul]; simp
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (ang_pos v).le p)
    linarith
  · obtain ⟨B1, hB1⟩ := hh.bdd T
    obtain ⟨B2, hB2⟩ := hb.bdd T
    obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
    let A := max W (max B1 B2)
    have hA : 0 ≤ A := hW.le.trans (le_max_left _ _)
    have hQ : ∀ s ∈ Icc 0 T, ∀ v, Qbilin stdGas (fun w => 1 * h s w + (-1) * b s w) v =
        1 * Qbilin stdGas (h s) v + (-1) * Qbilin stdGas (b s) v := by
      intro s hs v
      have hup : ∀ {B : ℝ} {f : Vec3 → ℝ}, B ≤ A → (∀ᵐ w : Vec3, ang w ^ p * |f w| ≤ B) →
          ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p) := by
        intro B f hB hf
        filter_upwards [hf] with w hw
        exact hom_unweight.mp (hw.trans hB)
      refine hom_Qbilin_lin H hp hA hom_std_cont.measurable
        (hh.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w)))
        (hb.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))) ?_
        (hup ((le_max_left _ _).trans (le_max_right _ _)) (hB1 s hs))
        (hup ((le_max_right _ _).trans (le_max_right _ _)) (hB2 s hs)) 1 (-1) v
      refine Eventually.of_forall fun w => ?_
      rw [abs_of_pos (hom_std_pos w)]
      exact (hWb w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ang_pos w).le _))
    filter_upwards [hh.sol T hT, hb.sol T hT] with v h1 h2
    have hcg : ∀ s ∈ Icc 0 T, 2 * Qbilin stdGas (fun w => 1 * h s w + (-1) * b s w) v =
        2 * Qbilin stdGas (h s) v - 2 * Qbilin stdGas (b s) v := by
      intro s hs; rw [hQ s hs v]; ring
    constructor
    · refine (h1.1.sub h2.1).congr fun s hs => ?_
      rw [uIoc_of_le hT] at hs
      exact (hcg s ⟨hs.1.le, hs.2⟩).symm
    · intro s hs
      have hsub : uIcc 0 s ⊆ uIcc 0 T := by
        rw [uIcc_of_le hT, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
      have h3 : (∫ r in (0 : ℝ)..s, 2 * Qbilin stdGas (fun w => 1 * h r w + (-1) * b r w) v) =
          (∫ r in (0 : ℝ)..s, 2 * Qbilin stdGas (h r) v) - ∫ r in (0 : ℝ)..s, 2 * Qbilin stdGas (b r) v := by
        rw [← intervalIntegral.integral_sub (h1.1.mono_set hsub) (h2.1.mono_set hsub)]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hs.1] at hr
        exact hcg r ⟨hr.1, hr.2.trans hs.2⟩
      rw [h3, h1.2 s hs, h2.2 s hs]; ring

end GasFollowsEuler.HomAux
