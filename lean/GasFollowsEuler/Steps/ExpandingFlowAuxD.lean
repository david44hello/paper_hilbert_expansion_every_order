-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxC

public import GasFollowsEuler.Flows
public import GasFollowsEuler.Steps.BurgersXAux

@[expose] public section

/-!
# The decay of the slopes and of the second derivatives of an expanding solution
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- An expanding solution: both functions `r`, `s` do not decrease in `y`, and the speed is `K₀ c⁴` on the range of `c`. -/
structure ExpSol (F : ℝ → ℝ) (c₀ V K₀ a b L δ : ℝ) (r s : ℝ → ℝ → ℝ) : Prop where
  speed : Speed F c₀ V
  sol : GSol F δ r s
  δ_pos : 0 < δ
  a_pos : 0 < a
  K_pos : 0 < K₀
  L_nonneg : 0 ≤ L
  law : ∀ c ∈ Ioo a b, F c = K₀ * c ^ 4
  range : ∀ y y', (r 0 y - s 0 y') / 6 ∈ Ioo a b
  flat : ∀ y, L ≤ |y| → deriv (r 0) y = 0 ∧ deriv (s 0) y = 0
  mono : ∀ y, 0 ≤ deriv (r 0) y ∧ 0 ≤ deriv (s 0) y
  rangeT : ∀ t > -δ, ∀ y, (r t y - s t y) / 6 ∈ Ioo a b

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ}

theorem GSol.mirror (h : GSol F δ r s) : GSol F δ (fun t y => -s t (-y)) (fun t y => -r t (-y)) := by
  refine ⟨?_, ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry s (q.1, -q.2)) (Ioi (-δ) ×ˢ univ) :=
      ContDiffOn.comp h.smooth_s (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact h1.neg
  · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry r (q.1, -q.2)) (Ioi (-δ) ×ˢ univ) :=
      ContDiffOn.comp h.smooth_r (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
    exact h1.neg
  · rw [deriv_neg_reflect]
    refine ((h.eq_s t ht (-y)).fun_neg).congr_deriv ?_
    ring_nf
  · rw [deriv_neg_reflect]
    refine ((h.eq_r t ht (-y)).fun_neg).congr_deriv ?_
    ring_nf

theorem ExpSol.mirror (h : ExpSol F c₀ V K₀ a b L δ r s) :
    ExpSol F c₀ V K₀ a b L δ (fun t y => -s t (-y)) (fun t y => -r t (-y)) := by
  refine ⟨h.speed, h.sol.mirror, h.δ_pos, h.a_pos, h.K_pos, h.L_nonneg, h.law, fun y y' => ?_, fun y hy => ?_, fun y => ?_,
    fun t ht y => ?_⟩
  · have := h.range (-y') (-y)
    rwa [show (-s 0 (-y) - -r 0 (-y')) / 6 = (r 0 (-y') - s 0 (-y)) / 6 by ring]
  · rw [deriv_neg_reflect, deriv_neg_reflect]
    exact (h.flat (-y) (by rwa [abs_neg])).symm
  · rw [deriv_neg_reflect, deriv_neg_reflect]
    exact (h.mono (-y)).symm
  · have := h.rangeT t ht (-y)
    rwa [show (-s t (-y) - -r t (-y)) / 6 = (r t (-y) - s t (-y)) / 6 by ring]

theorem ExpSol.rsol (h : ExpSol F c₀ V K₀ a b L δ r s) (T : ℝ) : RSol F T r s := h.sol.rsol h.δ_pos T

theorem mem_slab {t : ℝ} (ht : 0 ≤ t) : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩

theorem ExpSol.foot_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ∃ x, y - V * t ≤ x ∧ x ≤ y - c₀ * t ∧ r t y = r 0 x ∧ ∃ e > (0 : ℝ), deriv (r t) y = e * deriv (r 0) x :=
  (h.rsol (t + 1)).foot_r h.speed (mem_slab ht) y

theorem ExpSol.foot_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ∃ x, y + c₀ * t ≤ x ∧ x ≤ y + V * t ∧ s t y = s 0 x ∧ ∃ e > (0 : ℝ), deriv (s t) y = e * deriv (s 0) x :=
  (h.rsol (t + 1)).foot_s h.speed (mem_slab ht) y

theorem ExpSol.smooth_slice (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ (⊤ : ℕ∞) (r t) :=
  (h.rsol (t + 1)).smooth_r.slice (mem_slab ht)

theorem ExpSol.hasDeriv_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (r t) (deriv (r t) y) y := (((h.smooth_slice ht).differentiable (by simp)) y).hasDerivAt

/-- `r` is constant on the left side of the wave. -/
theorem ExpSol.left_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ c₀ * t - L) :
    r t y = r 0 (-L) := by
  obtain ⟨x, -, h2, h3, -⟩ := h.foot_r ht y
  rw [h3]
  exact flat_left (fun y => (h.hasDeriv_r le_rfl y).differentiableAt)
    (fun x hx => (h.flat x (by rw [le_abs]; right; linarith)).1) x (by linarith)

/-- `r` is constant on the right side of the wave. -/
theorem ExpSol.right_r (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L + V * t ≤ y) :
    r t y = r 0 L := by
  obtain ⟨x, h1, -, h3, -⟩ := h.foot_r ht y
  rw [h3]
  exact flat_right (fun y => (h.hasDeriv_r le_rfl y).differentiableAt)
    (fun x hx => (h.flat x (by rw [le_abs]; left; exact hx)).1) x (by linarith)

theorem ExpSol.right_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : L - c₀ * t ≤ y) :
    s t y = s 0 L := by
  have := h.mirror.left_r ht (y := -y) (by linarith)
  simp only [neg_neg] at this
  exact neg_injective this

theorem ExpSol.left_s (h : ExpSol F c₀ V K₀ a b L δ r s) {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ -(L + V * t)) :
    s t y = s 0 (-L) := by
  have := h.mirror.right_r ht (y := -y) (by linarith)
  simp only [neg_neg] at this
  exact neg_injective this

end

end GasFollowsEuler.XFlow
