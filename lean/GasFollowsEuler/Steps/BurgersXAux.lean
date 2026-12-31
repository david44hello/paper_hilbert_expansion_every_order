-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.Calculus.ImplicitContDiff

public import Mathlib.Analysis.Calculus.Taylor

public import Mathlib.Topology.Algebra.Polynomial

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Helpers for the expanding solution of Burgers' equation
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-- The inverse functions of a smooth family of functions of one variable depend smoothly on the parameter. -/
theorem contDiffAt_family_inverse {n : WithTop ℕ∞} (hn : n ≠ 0) {P Z : ℝ → ℝ → ℝ} {s y c : ℝ}
    (hP : ContDiffAt ℝ n (Function.uncurry P) (s, Z s y)) (hd : HasDerivAt (P s) c (Z s y)) (hc : c ≠ 0)
    (hinj : ∀ᶠ s' in 𝓝 s, Function.Injective (P s')) (hZ : ∀ᶠ s' in 𝓝 s, ∀ y', P s' (Z s' y') = y') :
    ContDiffAt ℝ n (Function.uncurry Z) (s, y) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun q => Function.uncurry P (q.1.1, q.2) - q.1.2
  let u : (ℝ × ℝ) × ℝ := ((s, y), Z s y)
  have hf : ContDiffAt ℝ n f u := by
    have h1 : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) u := by fun_prop
    exact (ContDiffAt.comp u (g := Function.uncurry P) hP h1).sub (by fun_prop)
  have hfu : f u = 0 := by
    simp only [f, u, Function.uncurry]
    rw [hZ.self_of_nhds y]; ring
  have hinv : (fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), ?_⟩
    have h1 : HasFDerivAt (fun z : ℝ => f ((s, y), z)) (fderiv ℝ f u ∘L .inr ℝ (ℝ × ℝ) ℝ) (Z s y) :=
      HasFDerivAt.comp (Z s y) (f := fun z : ℝ => (((s, y), z) : (ℝ × ℝ) × ℝ))
        (hf.differentiableAt hn).hasFDerivAt (hasFDerivAt_prodMk_right (s, y) (Z s y))
    have h2 : HasDerivAt (fun z : ℝ => f ((s, y), z)) c (Z s y) := by
      simpa [f, Function.uncurry] using hd.sub_const y
    have h3 := h1.hasDerivAt.unique h2
    ext
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, one_mul]
    exact h3.symm
  have h4 := hf.contDiffAt_implicitFunction hn hinv
  refine h4.congr_of_eventuallyEq ?_
  have h5 := hf.eventually_apply_implicitFunction hn hinv
  have h6 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, y), Function.Injective (P x.1) ∧ ∀ y', P x.1 (Z x.1 y') = y' :=
    (continuous_fst.tendsto (s, y)).eventually (hinj.and hZ)
  filter_upwards [h5, h6] with x hx hx'
  rw [hfu] at hx
  refine hx'.1 ?_
  simp only [Function.uncurry]
  rw [hx'.2]
  simp only [f, Function.uncurry] at hx
  exact (sub_eq_zero.1 hx).symm

end GasFollowsEuler
