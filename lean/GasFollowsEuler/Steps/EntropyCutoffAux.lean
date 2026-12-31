-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.MassCoord

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part A: transport along free paths

The product rule for integrals of derivatives, the free flight on the phase space, and the balance of `∫∫ χ G dv dx`
for a function `G` that is the integral of its derivative along almost every free path.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The product rule for two functions that are integrals of their derivatives. -/
theorem ec_prod_ac {a b : ℝ} {A B α β : ℝ → ℝ} (hab : a ≤ b)
    (hα : IntervalIntegrable α volume a b) (hβ : IntervalIntegrable β volume a b)
    (hA : ∀ r ∈ Icc a b, A r = A a + ∫ s in a..r, α s) (hB : ∀ r ∈ Icc a b, B r = B a + ∫ s in a..r, β s) :
    IntervalIntegrable (fun s => α s * B s + A s * β s) volume a b ∧
      A b * B b = A a * B a + ∫ s in a..b, (α s * B s + A s * β s) := by
  have key : ∀ (α A : ℝ → ℝ), IntervalIntegrable α volume a b → (∀ r ∈ Icc a b, A r = A a + ∫ s in a..r, α s) →
      AbsolutelyContinuousOnInterval (fun r => A a + ∫ s in a..r, α s) a b ∧
      ContinuousOn A (uIcc a b) ∧
      ∀ᵐ x, x ∈ uIcc a b → deriv (fun r => A a + ∫ s in a..r, α s) x = α x := by
    intro α A hα hA
    have h1 : AbsolutelyContinuousOnInterval (fun r => A a + ∫ s in a..r, α s) a b := by
      have h0 := hα.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => A a) a b :=
        ((LipschitzWith.const (A a)).lipschitzOnWith).absolutelyContinuousOnInterval
      exact hc.add h0
    refine ⟨h1, ?_, ?_⟩
    · refine h1.continuousOn.congr fun r hr => ?_
      rw [uIcc_of_le hab] at hr
      exact hA r hr
    · filter_upwards [hα.ae_hasDerivAt_integral] with x hx hxab
      exact ((hx hxab a left_mem_uIcc).const_add (A a)).deriv
  obtain ⟨hA1, hA2, hA3⟩ := key α A hα hA
  obtain ⟨hB1, hB2, hB3⟩ := key β B hβ hB
  have hint : IntervalIntegrable (fun s => α s * B s + A s * β s) volume a b :=
    (hα.mul_continuousOn hB2).add (hβ.continuousOn_mul hA2)
  refine ⟨hint, ?_⟩
  have h := hA1.integral_deriv_mul_eq_sub hB1
  have hbm : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rw [← hA b hbm, ← hB b hbm] at h
  simp only [intervalIntegral.integral_same, add_zero] at h
  have h2 : (∫ s in a..b, (α s * B s + A s * β s)) = A b * B b - A a * B a := by
    rw [← h]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hA3, hB3] with x h3 h4 hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    have hx'' : x ∈ Icc a b := by rwa [uIcc_of_le hab] at hx'
    rw [h3 hx', h4 hx', ← hA x hx'', ← hB x hx'']
  linarith

/-- The free flight on the phase space. -/
noncomputable def ecShift (r : ℝ) (z : Phase) : Phase := (z.1 + r * z.2 0, z.2)

theorem ecShift_mp (r : ℝ) : MeasurePreserving (ecShift r) (volume : Measure Phase) volume := by
  have h := (MeasurePreserving.id (volume : Measure Vec3)).skew_product (μc := (volume : Measure ℝ))
    (μd := (volume : Measure ℝ)) (g := fun v x => x + r * v 0) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun v => (measurePreserving_add_right volume (r * v 0)).map_eq)
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

theorem ecShift_mp_prod (μ : Measure ℝ) [SFinite μ] (t₀ : ℝ) :
    MeasurePreserving (fun q : ℝ × Phase => (q.1, ecShift (q.1 - t₀) q.2)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun r z => ecShift (r - t₀) z)
    (by unfold Function.uncurry ecShift; fun_prop) (ae_of_all _ fun r => (ecShift_mp (r - t₀)).map_eq)

theorem ec_mp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {φ : X → Y} (h : MeasurePreserving φ μ ν) {F : Y → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (φ x) ∂μ = ∫ y, F y ∂ν := by
  have h1 := integral_map (μ := μ) h.measurable.aemeasurable (f := F) (by rwa [h.map_eq])
  rw [h.map_eq] at h1
  exact h1.symm

/-- The balance of `∫∫ χ G dv dx` when `G` is along almost every free path the integral of `Γ`. -/
theorem ec_transport {t₀ T s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {G Γ : ℝ → Phase → ℝ}
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc t₀ T,
      IntervalIntegrable (fun q => Γ q (ecShift (q - t₀) z)) volume t₀ r ∧
        G r (ecShift (r - t₀) z) = G t₀ z + ∫ q in t₀..r, Γ q (ecShift (q - t₀) z))
    (h2 : Integrable (fun q : ℝ × Phase => χ q.2.1 * Γ q.1 q.2 + q.2.2 0 * deriv χ q.2.1 * G q.1 q.2)
      ((volume.restrict (Ioc s t)).prod volume))
    (hGs : Integrable (fun z : Phase => χ z.1 * G s z)) (hGt : Integrable (fun z : Phase => χ z.1 * G t z)) :
    (∫ z : Phase, χ z.1 * G t z) - (∫ z : Phase, χ z.1 * G s z) =
      ∫ q, (χ q.2.1 * Γ q.1 q.2 + q.2.2 0 * deriv χ q.2.1 * G q.1 q.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  have hsT : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hpt : ∀ᵐ z : Phase ∂volume,
      χ (ecShift (t - t₀) z).1 * G t (ecShift (t - t₀) z) - χ (ecShift (s - t₀) z).1 * G s (ecShift (s - t₀) z) =
        ∫ r in Ioc s t, (χ (ecShift (r - t₀) z).1 * Γ r (ecShift (r - t₀) z) +
          (ecShift (r - t₀) z).2 0 * deriv χ (ecShift (r - t₀) z).1 * G r (ecShift (r - t₀) z)) := by
    filter_upwards [hmild] with z hz
    have hchar : ∀ r, HasDerivAt (fun r => χ (z.1 + (r - t₀) * z.2 0)) (z.2 0 * deriv χ (z.1 + (r - t₀) * z.2 0)) r := by
      intro r
      have h1 : HasDerivAt (fun r => z.1 + (r - t₀) * z.2 0) (z.2 0) r := by
        simpa using (((hasDerivAt_id r).sub_const t₀).mul_const (z.2 0)).const_add z.1
      have h3 := ((hχ.differentiable one_ne_zero) (z.1 + (r - t₀) * z.2 0)).hasDerivAt.comp r h1
      rw [mul_comm]; exact h3
    have hcont : Continuous fun r => z.2 0 * deriv χ (z.1 + (r - t₀) * z.2 0) := by fun_prop
    have hΓ : IntervalIntegrable (fun q => Γ q (ecShift (q - t₀) z)) volume s t :=
      (hz t htT).1.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le htT.1]; exact Icc_subset_Icc hs le_rfl)
    have h := ec_prod_ac (A := fun r => χ (z.1 + (r - t₀) * z.2 0)) (B := fun r => G r (ecShift (r - t₀) z)) hst
      (hcont.intervalIntegrable s t) hΓ
      (fun r hr => by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hchar x) (hcont.intervalIntegrable s r)]
        ring)
      (fun r hr => by
        have hrT : r ∈ Icc t₀ T := ⟨hs.trans hr.1, hr.2.trans ht⟩
        rw [(hz r hrT).2, (hz s hsT).2, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals (hz s hsT).1 (hΓ.mono_set (by
            rw [uIcc_of_le hst, uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2))])
    rw [← intervalIntegral.integral_of_le hst]
    have h4 : (∫ r in s..t, (χ (ecShift (r - t₀) z).1 * Γ r (ecShift (r - t₀) z) +
          (ecShift (r - t₀) z).2 0 * deriv χ (ecShift (r - t₀) z).1 * G r (ecShift (r - t₀) z))) =
        ∫ r in s..t, (z.2 0 * deriv χ (z.1 + (r - t₀) * z.2 0) * G r (ecShift (r - t₀) z) +
          χ (z.1 + (r - t₀) * z.2 0) * Γ r (ecShift (r - t₀) z)) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [ecShift]; ring
    rw [h4]
    have h5 := h.2
    simp only [ecShift] at h5 ⊢
    linarith
  have hmp := ecShift_mp_prod (volume.restrict (Ioc s t)) t₀
  have hGt' : Integrable (fun z : Phase => χ (ecShift (t - t₀) z).1 * G t (ecShift (t - t₀) z)) volume :=
    ((ecShift_mp (t - t₀)).integrable_comp hGt.aestronglyMeasurable).mpr hGt
  have hGs' : Integrable (fun z : Phase => χ (ecShift (s - t₀) z).1 * G s (ecShift (s - t₀) z)) volume :=
    ((ecShift_mp (s - t₀)).integrable_comp hGs.aestronglyMeasurable).mpr hGs
  rw [← ec_mp_integral (ecShift_mp (t - t₀)) hGt.aestronglyMeasurable,
    ← ec_mp_integral (ecShift_mp (s - t₀)) hGs.aestronglyMeasurable,
    ← integral_sub hGt' hGs', integral_congr_ae hpt, ← ec_mp_integral hmp h2.aestronglyMeasurable]
  exact (integral_prod_symm _ ((hmp.integrable_comp h2.aestronglyMeasurable).mpr h2)).symm

end GasFollowsEuler
