-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxB

@[expose] public section

/-!
# Diagonal systems with a bounded speed: monotone solutions for all times, also for a short time before zero
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- Data of the system: smooth, with slopes that are zero outside of a bounded interval. -/
structure RData (r₀ s₀ : ℝ → ℝ) (L : ℝ) : Prop where
  smooth_r : ContDiff ℝ (⊤ : ℕ∞) r₀
  smooth_s : ContDiff ℝ (⊤ : ℕ∞) s₀
  flat : ∀ y, L ≤ |y| → deriv r₀ y = 0 ∧ deriv s₀ y = 0

/-- A solution on `(-δ, ∞) × ℝ`. -/
structure GSol (F : ℝ → ℝ) (δ : ℝ) (r s : ℝ → ℝ → ℝ) : Prop where
  smooth_r : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry r) (Ioi (-δ) ×ˢ univ)
  smooth_s : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry s) (Ioi (-δ) ×ˢ univ)
  eq_r : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => r t' y) (-(F ((r t y - s t y) / 6) * deriv (r t) y)) t
  eq_s : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => s t' y) (F ((r t y - s t y) / 6) * deriv (s t) y) t

theorem GSol.rsol {F : ℝ → ℝ} {δ : ℝ} {r s : ℝ → ℝ → ℝ} (h : GSol F δ r s) (hδ : 0 < δ) (T : ℝ) : RSol F T r s := by
  have hsub : Ico 0 T ×ˢ (univ : Set ℝ) ⊆ Ioi (-δ) ×ˢ univ :=
    prod_mono (fun t ht => (neg_lt_zero.2 hδ).trans_le ht.1) Subset.rfl
  exact ⟨h.smooth_r.mono hsub, h.smooth_s.mono hsub,
    fun t ht y => (h.eq_r t ((neg_lt_zero.2 hδ).trans_le ht.1) y).hasDerivWithinAt,
    fun t ht y => (h.eq_s t ((neg_lt_zero.2 hδ).trans_le ht.1) y).hasDerivWithinAt⟩

section

variable {F : ℝ → ℝ} {c₀ V : ℝ} {r₀ s₀ : ℝ → ℝ} {L : ℝ}

theorem RData.bounded (hd : RData r₀ s₀ L) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y, |r₀ y| ≤ A ∧ |s₀ y| ≤ A ∧ |deriv r₀ y| ≤ A ∧
    |deriv s₀ y| ≤ A := by
  obtain ⟨A, hA0, hA⟩ := flat_bounded hd.smooth_r fun y hy => (hd.flat y hy).1
  obtain ⟨B, hB0, hB⟩ := flat_bounded hd.smooth_s fun y hy => (hd.flat y hy).2
  exact ⟨A + B, by positivity, fun y => ⟨(hA y).1.trans (by linarith), (hB y).1.trans (by linarith),
    (hA y).2.trans (by linarith), (hB y).2.trans (by linarith)⟩⟩

end

end GasFollowsEuler.XFlow
