-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxD

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Smooth functions on `(-δ, ∞) × ℝ`: potentials, inverse functions, second derivatives of composite functions
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- Smooth functions on `(-δ, ∞) × ℝ`. -/
def SmO (δ : ℝ) (f : ℝ → ℝ → ℝ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioi (-δ) ×ˢ univ)

theorem isOpen_half (δ : ℝ) : IsOpen (Ioi (-δ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ

section

variable {δ : ℝ} {f : ℝ → ℝ → ℝ}

theorem SmO.at (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (t, y) :=
  ContDiffOn.contDiffAt hf ((isOpen_half δ).mem_nhds ⟨ht, mem_univ _⟩)

theorem SmO.hasFDeriv (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, y)) (t, y) :=
  ((hf.at ht y).differentiableAt (by simp)).hasFDerivAt

theorem SmO.hasDerivAt_y' (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, y) (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun y' : ℝ => ((t, y') : ℝ × ℝ)) y (hf.hasFDeriv ht y)
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))

theorem SmO.hasDerivAt_t' (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (fun t' => f t' y) (fderiv ℝ (Function.uncurry f) (t, y) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun t' : ℝ => ((t', y) : ℝ × ℝ)) t (hf.hasFDeriv ht y)
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem SmO.hasDerivAt_y (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) : HasDerivAt (f t) (deriv (f t) y) y :=
  (hf.hasDerivAt_y' ht y).differentiableAt.hasDerivAt

theorem SmO.hasDerivAt_t (hf : SmO δ f) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (fun t' => f t' y) (deriv (fun t' => f t' y) t) t :=
  (hf.hasDerivAt_t' ht y).differentiableAt.hasDerivAt

theorem SmO.dy (hf : SmO δ f) : SmO δ fun t y => deriv (f t) y := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (Function.uncurry f) q (0, 1)) (Ioi (-δ) ×ˢ univ) :=
    (ContDiffOn.fderiv_of_isOpen hf (isOpen_half δ) (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun q hq => (hf.hasDerivAt_y' hq.1 q.2).deriv

theorem SmO.dt (hf : SmO δ f) : SmO δ fun t y => deriv (fun t' => f t' y) t := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (Function.uncurry f) q (1, 0)) (Ioi (-δ) ×ˢ univ) :=
    (ContDiffOn.fderiv_of_isOpen hf (isOpen_half δ) (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun q hq => (hf.hasDerivAt_t' hq.1 q.2).deriv

/-- The chain rule along a curve. -/
theorem SmO.chain (hf : SmO δ f) {t v : ℝ} (ht : t > -δ) {η : ℝ → ℝ} (hη : HasDerivAt η v t) :
    HasDerivAt (fun t' => f t' (η t')) (deriv (fun t' => f t' (η t)) t + v * deriv (f t) (η t)) t := by
  have h1 := HasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (f := fun t' : ℝ => ((t', η t') : ℝ × ℝ)) t
    (hf.hasFDeriv ht (η t)) ((hasDerivAt_id t).prodMk hη)
  refine h1.congr_deriv ?_
  rw [(hf.hasDerivAt_y' ht (η t)).deriv, (hf.hasDerivAt_t' ht (η t)).deriv]
  have h5 : ((1 : ℝ), v) = (1, 0) + v • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h5, map_add, map_smul, smul_eq_mul]

theorem SmO.comp (hf : SmO δ f) {Φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ S)
    (hfS : ∀ t > -δ, ∀ y, f t y ∈ S) : SmO δ fun t y => Φ (f t y) :=
  ContDiffOn.comp (g := Φ) (f := Function.uncurry f) hΦ hf fun q hq => hfS q.1 hq.1 q.2

theorem bijective_of_deriv_ge {p p' : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hp : ∀ y, HasDerivAt p (p' y) y) (h : ∀ y, m ≤ p' y) :
    StrictMono p ∧ Function.Surjective p := by
  have hmono : StrictMono p := strictMono_of_deriv_pos fun y => by rw [(hp y).deriv]; exact hm.trans_le (h y)
  have hd : ∀ y, HasDerivAt (fun y => p y - m * y) (p' y - m) y := fun y => by
    have := (hp y).fun_sub ((hasDerivAt_id' y).const_mul m)
    rwa [mul_one] at this
  have hm' : Monotone fun y => p y - m * y :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by rw [(hd y).deriv]; linarith [h y]
  refine ⟨hmono, (continuous_iff_continuousAt.2 fun y => (hp y).continuousAt).surjective ?_ ?_⟩
  · have h1 : ∀ᶠ y in atTop, p 0 + m * y ≤ p y := by
      filter_upwards [eventually_ge_atTop 0] with y hy
      have := hm' hy
      simp only at this; linarith
    exact tendsto_atTop_mono' _ h1 (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm))
  · have h1 : ∀ᶠ y in atBot, p y ≤ p 0 + m * y := by
      filter_upwards [eventually_le_atBot 0] with y hy
      have := hm' hy
      simp only at this; linarith
    exact tendsto_atBot_mono' _ h1 (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm))

/-- The inverse functions in the second variable. -/
theorem exists_inverse {X g : ℝ → ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hX : SmO δ X)
    (hy : ∀ t > -δ, ∀ y, HasDerivAt (X t) (g t y) y) (hg : ∀ t > -δ, ∀ y, m ≤ g t y) :
    ∃ Y : ℝ → ℝ → ℝ, SmO δ Y ∧ (∀ t > -δ, ∀ x, X t (Y t x) = x) ∧ (∀ t > -δ, ∀ y, Y t (X t y) = y) ∧
      ∀ t > -δ, ∀ x, HasDerivAt (Y t) (g t (Y t x))⁻¹ x := by
  have hb := fun t (ht : t > -δ) => bijective_of_deriv_ge hm (hy t ht) (hg t ht)
  have hex : ∀ t x, ∃ y, t > -δ → X t y = x := fun t x => by
    by_cases ht : t > -δ
    · obtain ⟨y, h⟩ := (hb t ht).2 x; exact ⟨y, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Y hY using hex
  have hnear : ∀ t > -δ, ∀ᶠ t' in 𝓝 t, t' > -δ := fun t ht => isOpen_Ioi.mem_nhds ht
  have hYat : ∀ t > -δ, ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Y) (t, x) := by
    intro t ht x
    refine contDiffAt_family_inverse (by simp) (P := X) (hX.at ht _) (hy t ht (Y t x)) (hm.trans_le (hg t ht _)).ne' ?_ ?_
    · filter_upwards [hnear t ht] with t' ht' using (hb t' ht').1.injective
    · filter_upwards [hnear t ht] with t' ht' x' using hY t' x' ht'
  have hYs : SmO δ Y := fun q hq => (hYat q.1 hq.1 q.2).contDiffWithinAt
  refine ⟨Y, hYs, fun t ht x => hY t x ht, fun t ht y => (hb t ht).1.injective (hY t _ ht), fun t ht x => ?_⟩
  exact HasDerivAt.of_local_left_inverse (hYs.hasDerivAt_y ht x).continuousAt (hy t ht (Y t x))
    (hm.trans_le (hg t ht _)).ne' (Eventually.of_forall fun x' => hY t x' ht)

end

/-! ### Second derivatives -/

end GasFollowsEuler.XFlow
