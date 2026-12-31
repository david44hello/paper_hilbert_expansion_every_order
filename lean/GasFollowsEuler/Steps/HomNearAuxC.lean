-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAuxB

public import BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core




import Mathlib.Tactic

@[expose] public section

/-! # The linear homogeneous equation with a small source: a solution with zero moments becomes small -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments -/

lemma int_sq {p B : ℝ} (hp : 5 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ B) :
    Integrable (fun v => ang v ^ 2 * |g v|) ∧ ∫ v, ang v ^ 2 * |g v| ≤ B * ∫ v : Vec3, ang v ^ (-(p - 2)) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 2 by linarith)).const_mul B
  have h2 : ∀ᵐ w : Vec3, ang w ^ 2 * |g w| ≤ B * ang w ^ (-(p - 2)) := by
    filter_upwards [hb] with w hw
    have hw' := ang_pos w
    calc ang w ^ 2 * |g w| ≤ ang w ^ 2 * (B * ang w ^ (-p)) :=
          mul_le_mul_of_nonneg_left (hom_unweight.mp hw) (sq_nonneg _)
      _ = B * ang w ^ (-(p - 2)) := by
        rw [show -(p - 2) = 2 + -p by ring, Real.rpow_add hw', Real.rpow_two]; ring
  have h3 : Integrable fun w => ang w ^ 2 * |g w| := by
    refine h1.mono' ((ha.pow_const 2).mul hg.norm).aestronglyMeasurable ?_
    filter_upwards [h2] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact hw
  exact ⟨h3, by rw [← integral_const_mul]; exact integral_mono_ae h3 h1 h2⟩

lemma int_moments {p B : ℝ} (hp : 5 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ B) :
    Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v) := by
  have h := (int_sq hp hg hb).1
  have h1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (one_le_ang v)
  refine ⟨h.mono' hg.aestronglyMeasurable (Eventually.of_forall fun v => ?_),
    h.mono' (hg.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_),
    h.mono' ((measurable_norm.pow_const 2).mul hg).aestronglyMeasurable (Eventually.of_forall fun v => ?_)⟩
  · rw [Real.norm_eq_abs]; exact le_mul_of_one_le_left (abs_nonneg _) (h1 v)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [ang_sq]; nlinarith [sq_nonneg (‖v‖ - 1)]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [ang_sq]; linarith

lemma coord_int {g : Vec3 → ℝ} (hi : Integrable fun v => g v • v) (j : Fin 3) :
    Integrable (fun v => g v * v j) ∧ ∫ v, g v * v j = (∫ v, g v • v) j := by
  let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have h := L.integral_comp_comm hi
  have h2 := L.integrable_comp hi
  constructor
  · simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using h2
  · simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using h

/-! ### The datum -/

/-! ### Solutions with a source -/

/-- Solutions of the linear equation with a source `q`, `|q| ≤ ε ⟨v⟩^(1-p)`, on `[0, T]` with zero moments. -/
structure SrcCl (p T ε : ℝ) (h q : ℝ → Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  meas_q : Measurable (Function.uncurry q)
  bdd : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |h t v| ≤ B
  zm : ∀ t ∈ Icc 0 T, ZM (h t)
  src : ∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |q t v| ≤ ε * ang v
  sol : HomLinS 0 T h q

lemma SrcCl.shift {p T ε c : ℝ} {h q : ℝ → Vec3 → ℝ} (hh : SrcCl p (T + c) ε h q) (hc : 0 ≤ c) (hT : 0 ≤ T) :
    SrcCl p T ε (fun t => h (t + c)) (fun t => q (t + c)) := by
  have hmem : ∀ t ∈ Icc 0 T, t + c ∈ Icc 0 (T + c) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨B, hB⟩ := hh.bdd
  refine ⟨hh.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)),
    hh.meas_q.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)),
    ⟨B, fun t ht => hB _ (hmem t ht)⟩, fun t ht => hh.zm _ (hmem t ht), fun t ht => hh.src _ (hmem t ht), ?_⟩
  have h1 := hh.sol.sub (s₀ := 0 + c) (e' := T + c) (by linarith) (by linarith) le_rfl
  exact h1.shift

end GasFollowsEuler.HomNear
