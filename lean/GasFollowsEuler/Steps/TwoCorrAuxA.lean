-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.CorrLinear

public import GasFollowsEuler.Steps.CorrCancel

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the correction of an admissible reference

The lemmas of Part I on the cut-off, now for every radius `ρ ≥ δ` with a fixed number `δ > 0`, and the bounds of the reference at a point.
-/

namespace GasFollowsEuler.CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

/-- The correction for the reference `F` at `(t, y)` with any radius `ρ`. -/
noncomputable def cor (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ρ t y : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) (F.u t y) v

lemma cutN_le_const₂ {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ) (w : Vec3) : cutN m ρ w ≤ (1 + 2 * ρ) ^ m := by
  unfold cutN
  split_ifs with h
  · have h1 := ang_le_one_add w
    exact Real.rpow_le_rpow (ang_pos w).le (by linarith) hm
  · positivity

/-- All functions in the derivative of the cut-off function are bounded by `⟨w⟩^m` on its support. -/
lemma cut_bounds₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) :
    ∃ K ≥ (1 : ℝ), ∀ ρ ≥ δ, ∀ w, |χ w| ≤ K * ang w ^ m ∧ |cutAt ρ χ w| ≤ K * cutN m ρ w ∧
      |cutDir ρ χ w w| ≤ K * cutN m ρ w ∧ |cutDir ρ χ w e1| ≤ K * cutN m ρ w ∧
      |cutG ρ χ w| ≤ (if ρ ≤ ‖w‖ then K * cutN m ρ w else 0) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨E, hE1, hE⟩ := cutEta_deriv_bound
  have hC0 : 0 ≤ C := by
    have h1 := (hC 0).1
    have h2 := (abs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos (ang_pos _) _)
  have hEC : 0 ≤ E * C := by positivity
  set N := 8 + 8 / δ with hNdef
  have hN0 : 0 < N := by positivity
  have hN8 : 8 ≤ N := by have : 0 < 8 / δ := by positivity
                         linarith
  have hNd : 8 / δ ≤ N := by linarith
  have hENC : 0 ≤ E * N * C := by positivity
  refine ⟨E * N * C + C + 1, by linarith, fun ρ hρ w => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hp : 0 ≤ ang w ^ m := Real.rpow_nonneg (ang_pos w).le _
  have hcN := cutN_nonneg m ρ w
  obtain ⟨hc1, hc2, hc3⟩ := hC w
  have hq1 : ‖w‖ ≤ 2 * ρ → |2 * ‖w‖ ^ 2 / ρ ^ 2| ≤ N := by
    intro hw
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : ‖w‖ ^ 2 ≤ (2 * ρ) ^ 2 := by gcongr
    have h2 : 8 * ρ ^ 2 ≤ N * ρ ^ 2 := by gcongr
    linarith
  have hq2 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w w / ρ ^ 2| ≤ N := by
    intro hw
    rw [real_inner_self_eq_norm_sq]
    exact hq1 hw
  have hq3 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w e1 / ρ ^ 2| ≤ N := by
    intro hw
    have h1 : |inner ℝ w e1| ≤ ‖w‖ := by
      simpa [e1_norm] using abs_real_inner_le_norm w e1
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ρ ^ 2), div_le_iff₀ (by positivity)]
    simp only [abs_two]
    have h2 : 8 * ρ ≤ N * ρ ^ 2 := by
      have h3 : 8 ≤ 8 / δ * ρ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        linarith
      calc 8 * ρ ≤ 8 / δ * ρ * ρ := by gcongr
        _ = 8 / δ * ρ ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hfe : |fderiv ℝ χ w e1| ≤ C * ang w ^ m := by
    have h1 := (fderiv ℝ χ w).le_opNorm e1
    rw [e1_norm, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hc2
  have hdrop : (if ρ ≤ ‖w‖ then E * N * C * cutN m ρ w else 0) ≤ E * N * C * cutN m ρ w := by
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hc1.trans ?_
    gcongr
    linarith
  · rw [cutAt_eq hρ0]
    refine (cutEta_mul_le hρ0 hc1).trans ?_
    gcongr
    linarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq2).trans hdrop
    have h2 := cutEta_mul_le hρ0 hc3
    nlinarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq3).trans hdrop
    have h2 := cutEta_mul_le hρ0 hfe
    nlinarith
  · unfold cutG
    refine (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq1).trans ?_
    split_ifs
    · gcongr
      linarith
    · exact le_rfl

/-- The correction as a function of the scaled velocity. -/
lemma corr_scaled₂ (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ρ t y : ℝ) (v : Vec3) :
    cor F χ₁ χ₄ ρ t y v = (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w +
      -F.b t y * cutAt ρ χ₄ w) (scaledV (F.θ t y) (F.u t y) v) := by
  unfold cor corrector scaledV
  ring

lemma cutAt_bdd₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) {ρ : ℝ} (hρ : δ ≤ ρ) :
    ∃ K, ∀ w, |cutAt ρ χ w| ≤ K := by
  obtain ⟨K, hK, hb⟩ := cut_bounds₂ hδ h
  exact ⟨K * (1 + 2 * ρ) ^ m, fun w => (hb ρ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_const₂ hm (hδ.trans_le hρ) w) (by linarith))⟩

/-- `𝓛_{M̄} φ` in terms of the two solutions with the cut-off. -/
lemma linL_corr₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁) (h₄ : IsLinSolution m ζ₄ χ₄)
    (F : Ref) {ρ t y : ℝ} (hρ : δ ≤ ρ) (hθ : 0 < F.θ t y) (v : Vec3) :
    linL (F.gas t y) (cor F χ₁ χ₄ ρ t y) v = (F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) (scaledV (F.θ t y) (F.u t y) v) +
        -F.b t y * linL stdGas (cutAt ρ χ₄) (scaledV (F.θ t y) (F.u t y) v)) := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨K₁, _, hb₁⟩ := cut_bounds₂ hδ h₁
  obtain ⟨K₄, _, hb₄⟩ := cut_bounds₂ hδ h₄
  have b1 : ∀ w, |cutAt ρ χ₁ w| ≤ K₁ * ang w ^ m := fun w => (hb₁ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have b4 : ∀ w, |cutAt ρ χ₄ w| ≤ K₄ * ang w ^ m := fun w => (hb₄ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have e : cor F χ₁ χ₄ ρ t y = fun v => _ := funext fun v => corr_scaled₂ F χ₁ χ₄ ρ t y v
  rw [e, gas_eq, linL_scaled hθ _ _ (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w +
      -F.b t y * cutAt ρ χ₄ w), linL_comb hm (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable
    (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable b1 b4]

lemma corr_measurable_bdd₂ {δ : ℝ} (hδ : 0 < δ) {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {ρ t y : ℝ} (hρ : δ ≤ ρ) :
    Measurable (cor F χ₁ χ₄ ρ t y) ∧ ∃ K, ∀ v, |cor F χ₁ χ₄ ρ t y v| ≤ K := by
  have hρ0 : 0 < ρ := by linarith
  have e : cor F χ₁ χ₄ ρ t y = fun v => _ := funext fun v => corr_scaled₂ F χ₁ χ₄ ρ t y v
  have hs : Measurable (scaledV (F.θ t y) (F.u t y)) := by unfold scaledV; fun_prop
  obtain ⟨K₁, hK₁⟩ := cutAt_bdd₂ hδ hm h₁ hρ
  obtain ⟨K₄, hK₄⟩ := cutAt_bdd₂ hδ hm h₄ hρ
  constructor
  · rw [e]
    exact (((cutAt_contDiff hρ0 h₁.smooth).continuous.measurable.const_mul _).add
      ((cutAt_contDiff hρ0 h₄.smooth).continuous.measurable.const_mul _)).comp hs
  · refine ⟨|-(Real.sqrt (F.θ t y) * F.a t y)| * K₁ + |-F.b t y| * K₄, fun v => ?_⟩
    rw [corr_scaled₂]
    exact aadd (amul le_rfl (hK₁ _)) (amul le_rfl (hK₄ _))

end GasFollowsEuler.CorrTwo
