-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Raw

public import GasFollowsEuler.Steps.TwoDispAux

public import GasFollowsEuler.Steps.TwoMixedIdentity

import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.Analysis.Calculus.Deriv.Inverse

import Mathlib.Analysis.Calculus.FDeriv.Measurable

import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic

@[expose] public section

/-!
# The displacement (Lemma 5.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Tools for the mass coordinate -/

/-- The mean value theorem for two points in any order. -/
private lemma mm_mvt {f f' : ℝ → ℝ} (h : ∀ y, HasDerivAt f (f' y) y) (a b : ℝ) :
    ∃ ξ, |ξ - a| ≤ |b - a| ∧ f b - f a = f' ξ * (b - a) := by
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.2 hc.1), abs_of_pos (sub_pos.2 hab)]
      linarith [hc.2]
    · have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      rw [he]
      field_simp
  · exact ⟨a, by simp, by rw [hab]; simp⟩
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun z _ => (h z).continuousAt.continuousWithinAt) (fun z _ => h z)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg (sub_neg.2 hc.2), abs_of_neg (sub_neg.2 hab)]
      linarith [hc.1]
    · have hne : a - b ≠ 0 := sub_ne_zero.2 hab.ne'
      have h1 : f' c * (a - b) = f a - f b := by
        rw [he]
        field_simp
      linarith

private lemma mm_lower {m p d e : ℝ} (hm : 0 < m) (hp : m ≤ p) (h : e = p * d) : |d| ≤ m⁻¹ * |e| := by
  have h1 : m * |d| ≤ p * |d| := mul_le_mul_of_nonneg_right hp (abs_nonneg d)
  have h2 : |e| = p * |d| := by rw [h, abs_mul, abs_of_pos (hm.trans_le hp)]
  have h3 : |d| = m⁻¹ * (m * |d|) := (inv_mul_cancel_left₀ hm.ne' _).symm
  rw [h3, h2]
  exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 hm).le

/-- The inverse function of a function with a derivative that is at least `m > 0`. -/
private lemma mm_inverse {m : ℝ} (hm : 0 < m) {f f' : ℝ → ℝ} (h : ∀ y, HasDerivAt f (f' y) y) (hb : ∀ y, m ≤ f' y) :
    ∃ g : ℝ → ℝ, (∀ x, f (g x) = x) ∧ (∀ y, g (f y) = y) ∧ ∀ x, HasDerivAt g (f' (g x))⁻¹ x := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun y => (h y).continuousAt
  have hsurj : ∀ p, ∃ y, f y = p := by
    intro p
    obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ m * A = |p - f 0| := by
      have hm' := hm.ne'
      exact ⟨|p - f 0| / m, div_nonneg (abs_nonneg _) hm.le, by field_simp⟩
    have hlow : f (-A) ≤ p := by
      obtain ⟨ξ, -, e⟩ := mm_mvt h 0 (-A)
      have h1 : m * A ≤ f' ξ * A := mul_le_mul_of_nonneg_right (hb ξ) hA0
      have h2 : f' ξ * (-A - 0) = -(f' ξ * A) := by ring
      rw [h2] at e
      linarith [neg_abs_le (p - f 0)]
    have hupp : p ≤ f A := by
      obtain ⟨ξ, -, e⟩ := mm_mvt h 0 A
      have h1 : m * A ≤ f' ξ * A := mul_le_mul_of_nonneg_right (hb ξ) hA0
      have h2 : f' ξ * (A - 0) = f' ξ * A := by ring
      rw [h2] at e
      linarith [le_abs_self (p - f 0)]
    exact mem_range_of_exists_le_of_exists_ge hcont ⟨-A, hlow⟩ ⟨A, hupp⟩
  choose g hg using hsurj
  have hdist : ∀ a b, |b - a| ≤ m⁻¹ * |f b - f a| := by
    intro a b
    obtain ⟨ξ, -, e⟩ := mm_mvt h a b
    exact mm_lower hm (hb ξ) e
  have hleft : ∀ y, g (f y) = y := by
    intro y
    have h1 := hdist y (g (f y))
    rw [hg (f y), sub_self, abs_zero, mul_zero] at h1
    have h2 : g (f y) - y = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    linarith
  refine ⟨g, hg, hleft, fun x => ?_⟩
  have hgc : ContinuousAt g x := by
    have h4 : Tendsto (fun z : ℝ => m⁻¹ * |z - x|) (𝓝 x) (𝓝 (m⁻¹ * |x - x|)) :=
      (by fun_prop : Continuous fun z : ℝ => m⁻¹ * |z - x|).tendsto x
    rw [sub_self, abs_zero, mul_zero] at h4
    have h5 : Tendsto g (𝓝 x) (𝓝 (g x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) h4
      have h6 := hdist (g x) (g z)
      rw [hg z, hg x] at h6
      show ‖g z - g x‖ ≤ m⁻¹ * |z - x|
      rw [Real.norm_eq_abs]
      exact h6
    exact h5
  exact HasDerivAt.of_local_left_inverse hgc (h (g x)) (hm.trans_le (hb _)).ne' (Filter.Eventually.of_forall hg)

/-- The derivative in the time of an integral of `τ`, if `∂_t τ = ∂_y u`. -/
private lemma mm_time {T E t : ℝ} {τ u : ℝ → ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hc : ∀ s ∈ Icc 0 T, Continuous (τ s))
    (hd : ∀ s ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (fun r => τ r y) s)
    (hu : ∀ y, DifferentiableAt ℝ (u t) y)
    (hmass : ∀ y, deriv (fun r => τ r y) t = deriv (u t) y)
    (hE : ∀ s ∈ Icc 0 T, ∀ y, |deriv (fun r => τ r y) s| ≤ E) (y : ℝ) :
    HasDerivWithinAt (fun s => ∫ z in (0 : ℝ)..y, τ s z) (u t y - u t 0) (Icc 0 T) t := by
  have hlip : ∀ s ∈ Icc 0 T, ∀ z, |τ s z - τ t z| ≤ E * |s - t| := by
    intro s hs z
    have hb : ∀ r ∈ Icc 0 T, ‖deriv (fun r' => τ r' z) r‖ ≤ E := by
      intro r hr
      rw [Real.norm_eq_abs]
      exact hE r hr z
    have h1 : ‖τ s z - τ t z‖ ≤ E * ‖s - t‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => τ r z)
        (f' := fun r => deriv (fun r' => τ r' z) r) (C := E)
        (fun r hr => (hd r hr z).hasDerivAt.hasDerivWithinAt) hb (convex_Icc 0 T) ht hs
    simpa only [Real.norm_eq_abs] using h1
  have hint : IntervalIntegrable (deriv (u t)) volume 0 y := by
    have h0 : IntervalIntegrable (fun _ : ℝ => E) volume 0 y := _root_.intervalIntegrable_const
    refine h0.mono_fun (measurable_deriv (u t)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h1 := hE t ht z
    rw [hmass z] at h1
    show ‖deriv (u t) z‖ ≤ ‖E‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact h1.trans (le_abs_self E)
  have hftc : ∫ z in (0 : ℝ)..y, deriv (u t) z = u t y - u t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => (hu z).hasDerivAt) hint
  have hl : Tendsto (fun s => ∫ z in (0 : ℝ)..y, (τ s z - τ t z) / (s - t)) (𝓝[Icc 0 T \ {t}] t)
      (𝓝 (∫ z in (0 : ℝ)..y, deriv (u t) z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => E) ?_ ?_
      _root_.intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (((hc s hs.1).sub (hc t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Filter.Eventually.of_forall fun z _ => ?_
      have hst : s ≠ t := fun h => hs.2 (mem_singleton_iff.2 h)
      show ‖(τ s z - τ t z) / (s - t)‖ ≤ E
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst))]
      exact hlip s hs.1 z
    · refine Filter.Eventually.of_forall fun z _ => ?_
      have h0 : HasDerivWithinAt (fun r => τ r z) (deriv (u t) z) (Icc 0 T) t := by
        rw [← hmass z]
        exact (hd t ht z).hasDerivAt.hasDerivWithinAt
      exact (hasDerivWithinAt_iff_tendsto_slope.1 h0).congr fun s => slope_def_field (fun r => τ r z) t s
  rw [hasDerivWithinAt_iff_tendsto_slope, ← hftc]
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e1 : ∫ z in (0 : ℝ)..y, (τ s z - τ t z) / (s - t) =
      ((∫ z in (0 : ℝ)..y, τ s z) - ∫ z in (0 : ℝ)..y, τ t z) / (s - t) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((hc s hs.1).intervalIntegrable _ _)
      ((hc t ht).intervalIntegrable _ _)]
  exact e1.trans (slope_def_field (fun s => ∫ z in (0 : ℝ)..y, τ s z) t s).symm

/-- The derivative in the time of the inverse function. -/
private lemma mm_inv_time {T m t x a : ℝ} (hm : 0 < m) (ht : t ∈ Icc 0 T) {X τ : ℝ → ℝ → ℝ} {Y : ℝ → ℝ}
    (hXy : ∀ s ∈ Icc 0 T, ∀ y, HasDerivAt (X s) (τ s y) y) (hτ : ∀ s ∈ Icc 0 T, ∀ y, m ≤ τ s y)
    (hXt : HasDerivWithinAt (fun s => X s (Y t)) a (Icc 0 T) t)
    (hc : ContinuousAt (Function.uncurry τ) (t, Y t)) (hY : ∀ s ∈ Icc 0 T, X s (Y s) = x) :
    HasDerivWithinAt Y (-((τ t (Y t))⁻¹ * a)) (Icc 0 T) t := by
  have hex : ∀ s : ℝ, ∃ ξ : ℝ, s ∈ Icc 0 T →
      |ξ - Y t| ≤ |Y s - Y t| ∧ X s (Y s) - X s (Y t) = τ s ξ * (Y s - Y t) := by
    intro s
    by_cases hs : s ∈ Icc 0 T
    · obtain ⟨ξ, h1, h2⟩ := mm_mvt (hXy s hs) (Y t) (Y s)
      exact ⟨ξ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ξ hξ using hex
  have hid : ∀ s ∈ Icc 0 T, X t (Y t) - X s (Y t) = τ s (ξ s) * (Y s - Y t) := by
    intro s hs
    rw [← (hξ s hs).2, hY s hs, hY t ht]
  have hX0 : Tendsto (fun s => m⁻¹ * |X t (Y t) - X s (Y t)|) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have h1 : Tendsto (fun s => X s (Y t)) (𝓝[Icc 0 T] t) (𝓝 (X t (Y t))) := hXt.continuousWithinAt
    have h2 : Tendsto (fun s => m⁻¹ * |X t (Y t) - X s (Y t)|) (𝓝[Icc 0 T] t)
        (𝓝 (m⁻¹ * |X t (Y t) - X t (Y t)|)) := ((h1.const_sub (X t (Y t))).abs).const_mul m⁻¹
    rw [sub_self, abs_zero, mul_zero] at h2
    exact h2
  have hξ0 : Tendsto ξ (𝓝[Icc 0 T] t) (𝓝 (Y t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun s => norm_nonneg _) ?_ hX0
    filter_upwards [self_mem_nhdsWithin] with s hs
    show ‖ξ s - Y t‖ ≤ m⁻¹ * |X t (Y t) - X s (Y t)|
    rw [Real.norm_eq_abs]
    exact ((hξ s hs).1).trans (mm_lower hm (hτ s hs _) (hid s hs))
  have hτ0 : Tendsto (fun s => τ s (ξ s)) (𝓝[Icc 0 T] t) (𝓝 (τ t (Y t))) := by
    have h1 : Tendsto (fun s : ℝ => s) (𝓝[Icc 0 T] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => (s, ξ s)) (𝓝[Icc 0 T] t) (𝓝 (t, Y t)) := h1.prodMk_nhds hξ0
    have h3 : Tendsto (Function.uncurry τ) (𝓝 (t, Y t)) (𝓝 (τ t (Y t))) := hc
    exact h3.comp h2
  have hτ1 : Tendsto (fun s => τ s (ξ s)) (𝓝[Icc 0 T \ {t}] t) (𝓝 (τ t (Y t))) :=
    hτ0.mono_left (nhdsWithin_mono t fun s hs => hs.1)
  have hlim : Tendsto (fun s => -((τ s (ξ s))⁻¹ * slope (fun s => X s (Y t)) t s)) (𝓝[Icc 0 T \ {t}] t)
      (𝓝 (-((τ t (Y t))⁻¹ * a))) :=
    ((hτ1.inv₀ (hm.trans_le (hτ t ht _)).ne').mul (hasDerivWithinAt_iff_tendsto_slope.1 hXt)).neg
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < τ s (ξ s) := hm.trans_le (hτ s hs.1 _)
  have h1 := hid s hs.1
  have h2 : X s (Y t) - X t (Y t) = -(τ s (ξ s) * (Y s - Y t)) := by linarith
  have h3 : slope (fun s => X s (Y t)) t s = (X s (Y t) - X t (Y t)) / (s - t) :=
    slope_def_field (fun s => X s (Y t)) t s
  have h4 : slope Y t s = (Y s - Y t) / (s - t) := slope_def_field Y t s
  have h5 : (τ s (ξ s))⁻¹ * (τ s (ξ s) * (Y s - Y t)) = Y s - Y t := inv_mul_cancel_left₀ hp.ne' _
  have h6 : -((τ s (ξ s))⁻¹ * (-(τ s (ξ s) * (Y s - Y t)) / (s - t))) =
      ((τ s (ξ s))⁻¹ * (τ s (ξ s) * (Y s - Y t))) / (s - t) := by
    generalize τ s (ξ s) * (Y s - Y t) = q
    ring
  show -((τ s (ξ s))⁻¹ * slope (fun s => X s (Y t)) t s) = slope Y t s
  rw [h3, h4, h2, h6, h5]

/-- The mass coordinate for functions `τ` and `u` with `∂_t τ = ∂_y u`. -/
private lemma mm_main {T m E : ℝ} (hT : 0 ≤ T) (hm : 0 < m) {τ u : ℝ → ℝ → ℝ}
    (hτ : ∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (Function.uncurry τ) (t, y))
    (hu : ∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (Function.uncurry u) (t, y))
    (hmass : ∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => τ s y) t = deriv (u t) y)
    (hE : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => τ s y) t| ≤ E) (hbox : ∀ t ∈ Icc 0 T, ∀ y, m ≤ τ t y) :
    ∃ Y : ℝ → ℝ → ℝ, Y 0 0 = 0 ∧ (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (Y t) (τ t (Y t x))⁻¹ x) ∧
      ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => Y s x) (-((τ t (Y t x))⁻¹ * u t (Y t x))) (Icc 0 T) t := by
  have hc : ∀ s ∈ Icc 0 T, Continuous (τ s) := fun s hs =>
    continuous_iff_continuousAt.2 fun y => (mix_sections (hτ s hs y)).2.continuousAt
  obtain ⟨g, hgc, hg⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc 0 T, g t = u t 0 := by
    have hmem : ∀ s : ℝ, max 0 (min s T) ∈ Icc 0 T := fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
    refine ⟨fun s => u (max 0 (min s T)) 0, ?_, ?_⟩
    · refine continuous_iff_continuousAt.2 fun s => ?_
      have h1 : ContinuousAt (fun r : ℝ => u r 0) (max 0 (min s T)) :=
        (mix_sections (hu _ (hmem s) 0)).1.continuousAt
      have h2 : ContinuousAt (fun r : ℝ => max 0 (min r T)) s :=
        (by fun_prop : Continuous fun r : ℝ => max 0 (min r T)).continuousAt
      exact ContinuousAt.comp (f := fun r : ℝ => max 0 (min r T)) (g := fun r : ℝ => u r 0) h1 h2
    · intro t ht
      have h1 : max 0 (min t T) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
      show u (max 0 (min t T)) 0 = u t 0
      rw [h1]
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ → ℝ, ∀ t y, X t y = (∫ s in (0 : ℝ)..t, g s) + ∫ z in (0 : ℝ)..y, τ t z :=
    ⟨fun t y => (∫ s in (0 : ℝ)..t, g s) + ∫ z in (0 : ℝ)..y, τ t z, fun _ _ => rfl⟩
  have hprim : ∀ k : ℝ → ℝ, Continuous k → ∀ y, HasDerivAt (fun z => ∫ w in (0 : ℝ)..z, k w) (k y) y :=
    fun k hk y => intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 y)
      (hk.stronglyMeasurableAtFilter volume (𝓝 y)) hk.continuousAt
  have hXy : ∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (X t) (τ t y) y := by
    intro t ht y
    have e : X t = fun y => (∫ s in (0 : ℝ)..t, g s) + ∫ z in (0 : ℝ)..y, τ t z := funext (hX t)
    rw [e]
    exact (hprim (τ t) (hc t ht) y).const_add _
  have hXt : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => X s y) (u t y) (Icc 0 T) t := by
    intro t ht y
    have e : (fun s => X s y) = fun s => (∫ r in (0 : ℝ)..s, g r) + ∫ z in (0 : ℝ)..y, τ s z :=
      funext fun s => hX s y
    have h1 : HasDerivWithinAt (fun s => ∫ z in (0 : ℝ)..y, τ s z) (u t y - u t 0) (Icc 0 T) t :=
      mm_time ht hc (fun s hs z => (mix_sections (hτ s hs z)).1) (fun z => (mix_sections (hu t ht z)).2)
        (hmass t ht) hE y
    have h2 : g t + (u t y - u t 0) = u t y := by rw [hg t ht]; ring
    rw [e]
    exact ((hprim g hgc t).hasDerivWithinAt.add h1).congr_deriv h2
  have hinv : ∀ t : ℝ, ∃ Z : ℝ → ℝ, t ∈ Icc 0 T →
      (∀ x, X t (Z x) = x) ∧ (∀ y, Z (X t y) = y) ∧ ∀ x, HasDerivAt Z (τ t (Z x))⁻¹ x := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨Z, hZ⟩ := mm_inverse hm (hXy t ht) (hbox t ht)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose Y hY using hinv
  refine ⟨Y, ?_, fun t ht x => (hY t ht).2.2 x, fun t ht x => ?_⟩
  · have h0 : X 0 0 = 0 := by simp [hX]
    have h1 := (hY 0 ⟨le_rfl, hT⟩).2.1 0
    rw [h0] at h1
    exact h1
  · have h := mm_inv_time (Y := fun s => Y s x) (x := x) hm ht hXy hbox (hXt t ht (Y t x))
      (hτ t ht (Y t x)).continuousAt (fun s hs => (hY s hs).1 x)
    exact h

/-- The mass coordinate `y^A` of an approximate solution exists. -/
theorem exists_massMap {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r) :
    ∃ Y : ℝ → ℝ → ℝ, IsMassMap F (T / ε) Y := by
  obtain ⟨Y, h0, hx, ht⟩ := mm_main (T := T / ε) (m := k.K⁻¹) (E := k.K * ε) (τ := F.τ) (u := F.u)
    (div_nonneg hF.T_pos.le hF.ε_pos.le) (inv_pos.2 (zero_lt_one.trans_le hF.good.one_le_K))
    (fun t ht y => (hF.smooth_τ t ht y).differentiableAt (by first | exact two_ne_zero | norm_num | decide))
    (fun t ht y => (hF.smooth_u t ht y).differentiableAt (by first | exact two_ne_zero | norm_num | decide))
    hF.mass (fun t ht y => (hF.first_τ t ht y).1) (fun t ht y => (hF.box_τ t ht y).1)
  exact ⟨Y, h0, hx, ht⟩

/-- The mass coordinate exists for every function whose fields satisfy (A1). -/
theorem exists_massMap_fields {K C₀ T ε : ℝ} (hK : 1 ≤ K) (hT : 0 ≤ T) (hε : 0 < ε) {U : ℝ → ℝ → State} {F : Approx} (hF : IsFields K C₀ T ε U F) :
    ∃ Y : ℝ → ℝ → ℝ, IsMassMap F (T / ε) Y := by
  obtain ⟨Y, h0, hx, ht⟩ := mm_main (T := T / ε) (m := K⁻¹) (E := K * ε) (τ := F.τ) (u := F.u)
    (div_nonneg hT hε.le) (inv_pos.2 (zero_lt_one.trans_le hK))
    (fun t ht y => (hF.smooth_τ t ht y).differentiableAt (by first | exact two_ne_zero | norm_num | decide))
    (fun t ht y => (hF.smooth_u t ht y).differentiableAt (by first | exact two_ne_zero | norm_num | decide))
    hF.mass (fun t ht y => (hF.first_τ t ht y).1) (fun t ht y => (hF.box_τ t ht y).1)
  exact ⟨Y, h0, hx, ht⟩

end HilbertExpansion
