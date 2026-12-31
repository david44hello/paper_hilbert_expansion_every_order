-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import Mathlib.Analysis.Fourier.LpSpace

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# Spherical means gain one derivative in `L²`

Plancherel on `L¹ ∩ L²(ℝ³)`, the bound `1 / (2π |r| |ξ|)` for the multiplier of the spherical mean
of radius `r`, and the resulting difference estimate `sphMean_diff_sq_le_complex`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation FourierTransform

open scoped ENNReal Topology RealInnerProductSpace SchwartzMap

/-- Cauchy–Schwarz for lower integrals, squared form. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  have h2 := pow_le_pow_left h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The integral Fourier transform of `f ∈ L¹ ∩ L²` is the `L²` Fourier transform. -/
theorem fourier_toLp_ae_eq {f : Vec3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable fun φ hφ hφc => ?_
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hcs : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
  let ψ : 𝓢(Vec3, ℂ) := hcs.toSchwartzMap hsm
  have hψ : ∀ x, ψ x = (φ x : ℂ) := fun x => rfl
  have hl : ∫ x, φ x • ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Vec3)) : Vec3 → ℂ) x =
      ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure Vec3)) : 𝓢'(Vec3, ℂ)) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [hψ]
  rw [hl, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (e := Real.fourierChar) (L := innerₗ Vec3) (f := (ψ : Vec3 → ℂ)) (g := f)
    Real.continuous_fourierChar (by exact continuous_inner) ψ.integrable h1
  have h3 : ∫ x, (𝓕 ψ) x • (h2.toLp f : Vec3 → ℂ) x = ∫ x, (𝓕 ψ) x • f x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [h3]
  refine Eq.trans hswap ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hψ, flip_innerₗ, Complex.real_smul, smul_eq_mul]
  rfl

theorem lintegral_enorm_sq_eq {u : Vec3 → ℂ} (hu : AEStronglyMeasurable u volume) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = eLpNorm u 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := (volume : Measure Vec3))
    (p := 2) (by norm_num) hu
  norm_num at h
  exact h.symm

/-- **Plancherel on `L¹ ∩ L²`.** -/
theorem lintegral_enorm_sq_fourier {f : Vec3 → ℂ} (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  rw [lintegral_enorm_sq_eq hcont.aestronglyMeasurable,
    lintegral_enorm_sq_eq h2.aestronglyMeasurable, ← eLpNorm_congr_ae (fourier_toLp_ae_eq h1 h2), ← eLpNorm_congr_ae h2.coeFn_toLp]
  have h := Lp.norm_fourier_eq (h2.toLp f)
  rw [Lp.norm_def, Lp.norm_def,
    ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)] at h
  rw [h]

/-- Archimedes: the first coordinate along `ξ` is uniformly distributed on the sphere. -/
theorem map_inner_sphereProb {ξ : Vec3} (hξ : ξ ≠ 0) :
    Measure.map (fun ω : Sphere2 => ⟪ξ, ω.1⟫) sphereProb =
      ENNReal.ofReal (1 / (2 * ‖ξ‖)) • volume.restrict (Ioo (-‖ξ‖) ‖ξ‖) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hm : Measurable (fun ω : Sphere2 => ⟪ξ, ω.1⟫) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hm, sphereProb, lintegral_smul_measure, sphere_dot_uniform ξ hξ F hF,
    lintegral_smul_measure, sphereArea_univ_eq, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

/-- The multiplier of the spherical mean of radius `r`. -/
theorem norm_sphere_multiplier_le {ξ : Vec3} (hξ : ξ ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ‖∫ ω : Sphere2, (Real.fourierChar (r * ⟪ξ, ω.1⟫) : ℂ) ∂sphereProb‖ ≤
      1 / (2 * Real.pi * |r| * ‖ξ‖) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hrpos : 0 < |r| := abs_pos.mpr hr
  have hm : Measurable (fun ω : Sphere2 => ⟪ξ, ω.1⟫) := by fun_prop
  have hmap : ∫ ω : Sphere2, (Real.fourierChar (r * ⟪ξ, ω.1⟫) : ℂ) ∂sphereProb =
      ∫ β, (Real.fourierChar (r * β) : ℂ)
        ∂(Measure.map (fun ω : Sphere2 => ⟪ξ, ω.1⟫) sphereProb) := by
    rw [integral_map hm.aemeasurable]
    exact (by fun_prop : Continuous fun β : ℝ => (Real.fourierChar (r * β) : ℂ)).aestronglyMeasurable
  have hcne : (2 * Real.pi * r * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hr]
  have hint : ∫ β in Ioo (-‖ξ‖) ‖ξ‖, (Real.fourierChar (r * β) : ℂ) =
      (Complex.exp ((2 * Real.pi * r * Complex.I) * (‖ξ‖ : ℂ)) -
        Complex.exp ((2 * Real.pi * r * Complex.I) * ((-‖ξ‖ : ℝ) : ℂ))) /
          (2 * Real.pi * r * Complex.I) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), ← integral_exp_mul_complex hcne]
    refine intervalIntegral.integral_congr fun β _ => ?_
    simp only [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  have hexp : ∀ t : ℝ, ‖Complex.exp ((2 * Real.pi * r * Complex.I) * (t : ℂ))‖ = 1 := by
    intro t
    rw [show (2 * Real.pi * r * Complex.I) * (t : ℂ) = ((2 * Real.pi * r * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hbound : ‖∫ β in Ioo (-‖ξ‖) ‖ξ‖, (Real.fourierChar (r * β) : ℂ)‖ ≤
      2 / (2 * Real.pi * |r|) := by
    rw [hint, norm_div]
    have hden : ‖(2 * Real.pi * r * Complex.I : ℂ)‖ = 2 * Real.pi * |r| := by
      simp [abs_of_pos Real.pi_pos]
    rw [hden]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [hexp, hexp]
    norm_num
  rw [hmap, map_inner_sphereProb hξ, integral_smul_measure, norm_smul,
    ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (by positivity)]
  calc 1 / (2 * ‖ξ‖) * ‖∫ β in Ioo (-‖ξ‖) ‖ξ‖, (Real.fourierChar (r * β) : ℂ)‖
      ≤ 1 / (2 * ‖ξ‖) * (2 / (2 * Real.pi * |r|)) := by gcongr
    _ = 1 / (2 * Real.pi * |r| * ‖ξ‖) := by field_simp

/-- Translations along the sphere, integrated: `L¹` form. -/
theorem lintegral_sphere_translate (F : Vec3 → ℝ≥0∞) (hF : Measurable F) (r : ℝ) :
    ∫⁻ v : Vec3, ∫⁻ ω : Sphere2, F (v + r • ω.1) ∂sphereProb = ∫⁻ v, F v := by
  rw [lintegral_lintegral_swap (by fun_prop)]
  have htr : ∀ ω : Sphere2, ∫⁻ v : Vec3, F (v + r • ω.1) = ∫⁻ v, F v := fun ω =>
    lintegral_add_right_eq_self F (r • ω.1)
  rw [lintegral_congr htr]
  simp

theorem integrable_sphere_translate {φ : Vec3 → ℂ} (hφ : Measurable φ) (h1 : Integrable φ) (r : ℝ) :
    Integrable (fun p : Vec3 × Sphere2 => φ (p.1 + r • p.2.1))
      ((volume : Measure Vec3).prod sphereProb) := by
  refine ⟨(hφ.comp (by fun_prop)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ (by fun_prop), lintegral_sphere_translate (fun x => ‖φ x‖ₑ) (by fun_prop) r]
  exact h1.hasFiniteIntegral

theorem lintegral_sphMean_sq_le {φ : Vec3 → ℂ} (hφ : Measurable φ) (r : ℝ) :
    ∫⁻ v : Vec3, ‖∫ ω : Sphere2, φ (v + r • ω.1) ∂sphereProb‖ₑ ^ 2 ≤ ∫⁻ v, ‖φ v‖ₑ ^ 2 := by
  rw [← lintegral_sphere_translate (fun x => ‖φ x‖ₑ ^ 2) (by fun_prop) r]
  refine lintegral_mono fun v => ?_
  have hcs := lintegral_mul_sq_le (μ := sphereProb) (a := fun _ : Sphere2 => 1)
    (b := fun ω : Sphere2 => ‖φ (v + r • ω.1)‖ₑ) (by fun_prop) (by fun_prop)
  simp only [one_mul, one_pow, lintegral_const, measure_univ, mul_one] at hcs
  exact (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans hcs

/-- The Fourier transform of a spherical mean. -/
theorem fourier_sphMean {φ : Vec3 → ℂ} (hφ : Measurable φ) (h1 : Integrable φ) (r : ℝ) (ξ : Vec3) :
    𝓕 (fun v : Vec3 => ∫ ω : Sphere2, φ (v + r • ω.1) ∂sphereProb) ξ =
      (∫ ω : Sphere2, (Real.fourierChar (r * ⟪ξ, ω.1⟫) : ℂ) ∂sphereProb) * 𝓕 φ ξ := by
  have hprod := integrable_sphere_translate hφ h1 r
  have htr : ∀ ω : Sphere2, ∫ v : Vec3, Real.fourierChar (-⟪v, ξ⟫) • φ (v + r • ω.1) =
      (Real.fourierChar (r * ⟪ξ, ω.1⟫) : ℂ) * 𝓕 φ ξ := by
    intro ω
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure Vec3) (innerₗ Vec3) φ (r • ω.1)) ξ
    simp only [VectorFourier.fourierIntegral, Function.comp_def, innerₗ_apply_apply] at h
    rw [h, Real.fourier_eq, Circle.smul_def, smul_eq_mul, inner_smul_left, real_inner_comm]
    simp
  have hin : ∀ v : Vec3, Real.fourierChar (-⟪v, ξ⟫) • ∫ ω : Sphere2, φ (v + r • ω.1) ∂sphereProb =
      ∫ ω : Sphere2, Real.fourierChar (-⟪v, ξ⟫) • φ (v + r • ω.1) ∂sphereProb := fun v => by
    simp only [Circle.smul_def]
    exact (integral_smul _ _).symm
  rw [Real.fourier_eq, integral_congr_ae (Eventually.of_forall hin), integral_integral_swap,
    integral_congr_ae (Eventually.of_forall htr)]
  · exact integral_mul_const _ _
  · refine hprod.mono ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      simp only [Function.uncurry_def, Circle.smul_def, smul_eq_mul]
      have hc : Continuous fun p : Vec3 × Sphere2 => (Real.fourierChar (-⟪p.1, ξ⟫) : ℂ) :=
        continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
      exact hc.measurable.mul (hφ.comp (by fun_prop))
    · simp [Function.uncurry_def, Circle.smul_def]

/-- **Spherical means gain one derivative.** -/
theorem sphMean_diff_sq_le_complex {f : Vec3 → ℂ} (hf : Measurable f) (h1 : Integrable f)
    (h2 : MemLp f 2 volume) {r : ℝ} (hr : r ≠ 0) (h : Vec3) :
    ∫⁻ v : Vec3, ‖∫ ω : Sphere2, (f (v + r • ω.1 + h) - f (v + r • ω.1)) ∂sphereProb‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖h‖ / |r|) ^ 2 * ∫⁻ v, ‖f v‖ₑ ^ 2 := by
  set φ : Vec3 → ℂ := fun v => f (v + h) - f v
  have hφm : Measurable φ := by fun_prop
  have hφ1 : Integrable φ := (h1.comp_add_right h).sub h1
  have hφ2 : MemLp φ 2 volume :=
    (h2.comp_measurePreserving (measurePreserving_add_right volume h)).sub h2
  set D : Vec3 → ℂ := fun v => ∫ ω : Sphere2, φ (v + r • ω.1) ∂sphereProb
  have hD1 : Integrable D := (integrable_sphere_translate hφm hφ1 r).integral_prod_left
  have hD2 : MemLp D 2 volume := by
    have hle := lintegral_sphMean_sq_le hφm r
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    change ∫⁻ v, ‖D v‖ₑ ^ 2 ≤ _ at hle
    rw [lintegral_enorm_sq_eq hD1.1, lintegral_enorm_sq_eq hφ2.aestronglyMeasurable] at hle
    exact ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp hle).trans_lt hφ2.eLpNorm_lt_top
  have hFφ : ∀ ξ, 𝓕 φ ξ = ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1) * 𝓕 f ξ := by
    intro ξ
    have htr := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure Vec3) (innerₗ Vec3) f h) ξ
    have hi1 := (Real.fourierIntegral_convergent_iff (μ := (volume : Measure Vec3)) (f := f) ξ).2 h1
    have hi2 := (Real.fourierIntegral_convergent_iff (μ := (volume : Measure Vec3))
      (f := fun v => f (v + h)) ξ).2 (h1.comp_add_right h)
    simp only [VectorFourier.fourierIntegral, Function.comp_def, innerₗ_apply_apply] at htr
    rw [Real.fourier_eq, sub_mul, one_mul, Real.fourier_eq, ← smul_eq_mul, ← Circle.smul_def, ← htr,
      ← integral_sub hi2 hi1]
    simp only [φ, smul_sub]
  have hpt : ∀ ξ, ‖𝓕 D ξ‖ ≤ ‖h‖ / |r| * ‖𝓕 f ξ‖ := by
    intro ξ
    have hrpos : 0 < |r| := abs_pos.mpr hr
    rw [fourier_sphMean hφm hφ1 r ξ, hFφ ξ, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, sub_self, norm_zero,
        mul_zero]
      positivity
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hE : ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ≤ 2 * Real.pi * (‖h‖ * ‖ξ‖) := by
      rw [Real.fourierChar_apply, mul_comm _ Complex.I]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact abs_real_inner_le_norm h ξ
    calc _ ≤ 1 / (2 * Real.pi * |r| * ‖ξ‖) * (2 * Real.pi * (‖h‖ * ‖ξ‖)) := by
          gcongr
          exact norm_sphere_multiplier_le hξ hr
      _ = ‖h‖ / |r| := by field_simp
  change ∫⁻ v : Vec3, ‖D v‖ₑ ^ 2 ≤ _
  rw [← lintegral_enorm_sq_fourier hD1 hD2, ← lintegral_enorm_sq_fourier h1 h2,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left ?_ 2
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hpt ξ)

end GasFollowsEuler
