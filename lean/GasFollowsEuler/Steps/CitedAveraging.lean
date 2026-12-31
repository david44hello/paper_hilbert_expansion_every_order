-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.MeanInequalities

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Tactic

@[expose] public section

/-!
# Velocity averaging for the free transport on the line

An elementary proof in `L²`, without the Fourier transform. Let `h_n(x, v)` be bounded and converge to zero weakly-`*`, and
let `D_n(t, x) = ∫ h_n(x - t w₁, w) φ(w) dw`.

1. For each `(y, v)` the integral of `D_n` along the line `t ↦ (t, y + t v₁)` is the integral of `h_n` against one fixed
   integrable function, since the map `(t, w) ↦ (y + t (v₁ - w₁), w)` is absolutely continuous. So it tends to zero.
2. `∫∫ D_n² dx dt` is the integral of `h_n(y, v) φ(v)` times that integral along the line, and tends to zero by dominated
   convergence.
3. The weak limit `G` of solutions of the free transport is a solution of the free transport.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The free flight -/

/-- The free flight on the phase space. -/
private noncomputable def avFly (r : ℝ) (z : Phase) : Phase := (z.1 + r * z.2 0, z.2)

private lemma avFly_mp (r : ℝ) : MeasurePreserving (avFly r) (volume : Measure Phase) volume := by
  have h := (MeasurePreserving.id (volume : Measure Vec3)).skew_product (μc := (volume : Measure ℝ))
    (μd := (volume : Measure ℝ)) (g := fun v x => x + r * v 0) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun v => (measurePreserving_add_right volume (r * v 0)).map_eq)
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

private lemma avFly_mp_prod (μ : Measure ℝ) [SFinite μ] (c : ℝ) :
    MeasurePreserving (fun q : ℝ × Phase => (q.1, avFly (c * q.1) q.2)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun r z => avFly (c * r) z)
    (by unfold Function.uncurry avFly; fun_prop) (ae_of_all _ fun r => (avFly_mp (c * r)).map_eq)

private lemma avMp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {θ : X → Y} (h : MeasurePreserving θ μ ν) {F : Y → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ x, F (θ x) ∂μ = ∫ y, F y ∂ν := by
  have h1 := integral_map (μ := μ) h.measurable.aemeasurable (f := F) (by rwa [h.map_eq])
  rw [h.map_eq] at h1
  exact h1.symm

/-! ### Integrals along a line -/

private lemma av_ae_ne (a : ℝ) : ∀ᵐ w : Vec3, w 0 ≠ a := by
  have h1 : ∀ᵐ x : ℝ, x ≠ a := by
    rw [ae_iff]; simp
  have h2 : QuasiMeasurePreserving (fun w : Vec3 => w 0) volume volume :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving
  exact h2.ae h1

private lemma av_affine_qmp (y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ => y + t * c) volume volume := by
  have h1 : QuasiMeasurePreserving (fun t : ℝ => t * c) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_right hc]
    exact Measure.smul_absolutelyContinuous
  exact (measurePreserving_add_left volume y).quasiMeasurePreserving.comp h1

private lemma av_line_meas (y a : ℝ) :
    Measurable (fun p : ℝ × Vec3 => ((y + p.1 * (a - p.2 0), p.2) : ℝ × Vec3)) := by fun_prop

private lemma av_line_qmp (y a : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × Vec3 => ((y + p.1 * (a - p.2 0), p.2) : ℝ × Vec3))
      ((volume : Measure ℝ).prod (volume : Measure Vec3)) ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
  refine ⟨(av_line_meas y a).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (av_line_meas y a) hs]
  have h1 : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure Vec3)), z ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ w : Vec3, ∀ᵐ x : ℝ, (x, w) ∉ s :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)
  have h3 : ∀ᵐ w : Vec3, ∀ᵐ t : ℝ, ((y + t * (a - w 0), w) : ℝ × Vec3) ∉ s := by
    filter_upwards [h2, av_ae_ne a] with w hw hwa
    exact (av_affine_qmp y (sub_ne_zero.2 (Ne.symm hwa))).ae hw
  have hm : MeasurableSet {p : Vec3 × ℝ | ((y + p.2 * (a - p.1 0), p.1) : ℝ × Vec3) ∉ s} :=
    ((av_line_meas y a).comp measurable_swap) hs.compl
  have h4 : ∀ᵐ p ∂((volume : Measure Vec3).prod (volume : Measure ℝ)),
      ((y + p.2 * (a - p.1 0), p.1) : ℝ × Vec3) ∉ s := (Measure.ae_prod_iff_ae_ae hm).2 h3
  have h5 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure Vec3))).quasiMeasurePreserving.ae h4
  exact measure_eq_zero_iff_ae_notMem.2 h5

/-- Step 1: the integrals along a line tend to zero. -/
private lemma av_line_tendsto {h : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (h n))
    (hw : ∀ η : Phase → ℝ, Integrable η → Tendsto (fun n => ∫ z, h n z * η z) atTop (𝓝 0))
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (y a : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) :
    Tendsto (fun n => ∫ p : ℝ × Vec3, h n (y + p.1 * (a - p.2 0), p.2) * φ p.2 ∂(μ.prod volume)) atTop (𝓝 0) := by
  set Θ : ℝ × Vec3 → Phase := fun p => (y + p.1 * (a - p.2 0), p.2) with hΘ
  have hΘm : Measurable Θ := av_line_meas y a
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  set K : Set Vec3 := tsupport φ with hK
  have : IsFiniteMeasure ((volume : Measure Vec3).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hφc.isCompact.measure_lt_top⟩
  set ν : Measure (ℝ × Vec3) := μ.prod ((volume : Measure Vec3).restrict K) with hν
  set m : Measure Phase := Measure.map Θ ν with hmdef
  have : IsFiniteMeasure m := by rw [hmdef]; infer_instance
  have hac : m ≪ volume := by
    have h1 : ν ≪ (volume : Measure ℝ).prod (volume : Measure Vec3) :=
      hμ.prod Measure.absolutelyContinuous_restrict
    exact (h1.map hΘm).trans (av_line_qmp y a).absolutelyContinuous
  have hρ : Integrable (fun z : Phase => (m.rnDeriv volume z).toReal) := Measure.integrable_toReal_rnDeriv
  have hη : Integrable (fun z : Phase => φ z.2 * (m.rnDeriv volume z).toReal) :=
    hρ.bdd_mul (c := C) (hφ.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => hC _)
  refine (hw _ hη).congr fun n => ?_
  calc ∫ z, h n z * (φ z.2 * (m.rnDeriv volume z).toReal)
      = ∫ z, (m.rnDeriv volume z).toReal * (h n z * φ z.2) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        ring
    _ = ∫ z, h n z * φ z.2 ∂m := integral_toReal_rnDeriv_mul hac
    _ = ∫ p, h n (Θ p) * φ (Θ p).2 ∂ν :=
        integral_map hΘm.aemeasurable
          ((hm n).mul (hφ.measurable.comp measurable_snd)).aestronglyMeasurable
    _ = ∫ p, h n (Θ p) * φ p.2 ∂(μ.prod volume) := by
        have h2 : ν = (μ.prod volume).restrict (univ ×ˢ K) := by
          rw [hν, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [h2]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
        have h3 : p.2 ∉ K := fun h => hp ⟨mem_univ _, h⟩
        simp [hΘ, image_eq_zero_of_notMem_tsupport h3]

/-! ### The averages -/

/-- `∫ h(x - t w₁, w) φ(w) dw`. -/
private noncomputable def avAvg (h : Phase → ℝ) (φ : Vec3 → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ w : Vec3, h (q.2 - q.1 * w 0, w) * φ w

private lemma avAvg_meas {h : Phase → ℝ} (hm : Measurable h) {φ : Vec3 → ℝ} (hφ : Continuous φ) :
    Measurable (avAvg h φ) := by
  have h1 : Measurable fun p : (ℝ × ℝ) × Vec3 => h (p.1.2 - p.1.1 * p.2 0, p.2) * φ p.2 :=
    (hm.comp (by fun_prop)).mul (hφ.measurable.comp measurable_snd)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable

private lemma avAvg_bound {h : Phase → ℝ} {W : ℝ} (hb : ∀ z, |h z| ≤ W) {φ : Vec3 → ℝ} (hφ : Integrable φ)
    (q : ℝ × ℝ) : |avAvg h φ q| ≤ W * ∫ w, |φ w| := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun w : Vec3 => h (q.2 - q.1 * w 0, w) * φ w) (hφ.abs.const_mul W)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

/-- The integrand of `∫∫ D² dx dt` as a function of `(t, x, v)`. -/
private noncomputable def avInt (J : Set ℝ) (h : Phase → ℝ) (φ : Vec3 → ℝ) (q : ℝ × Phase) : ℝ :=
  J.indicator (fun _ => (1 : ℝ)) q.2.1 * avAvg h φ (q.1, q.2.1) * (h (q.2.1 - q.1 * q.2.2 0, q.2.2) * φ q.2.2)

/-- The integral of the average along the line through `z`. -/
private noncomputable def avLine (μ : Measure ℝ) (J : Set ℝ) (h : Phase → ℝ) (φ : Vec3 → ℝ) (z : Phase) : ℝ :=
  ∫ t, J.indicator (fun _ => (1 : ℝ)) (z.1 + t * z.2 0) * avAvg h φ (t, z.1 + t * z.2 0) ∂μ

private lemma avInt_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J ≠ ⊤) {h : Phase → ℝ} (hm : Measurable h) {W : ℝ} (hW : 0 ≤ W) (hb : ∀ z, |h z| ≤ W)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (avInt J h φ) (μ.prod volume) := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set K : Set Vec3 := tsupport φ with hK
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  set A : ℝ := W * ∫ w, |φ w| with hA
  have hA0 : 0 ≤ A := mul_nonneg hW (integral_nonneg fun w => abs_nonneg _)
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hsm : MeasurableSet ((univ : Set ℝ) ×ˢ (J ×ˢ K)) := MeasurableSet.univ.prod (hJ.prod hKm)
  have hsf : (μ.prod (volume : Measure Phase)) ((univ : Set ℝ) ×ˢ (J ×ˢ K)) ≠ ⊤ := by
    rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top hJf hφc.isCompact.measure_lt_top.ne)
  have hg : Integrable (((univ : Set ℝ) ×ˢ (J ×ˢ K)).indicator fun _ : ℝ × Phase => A * (W * C)) (μ.prod volume) :=
    (integrable_indicator_iff hsm).2 (integrableOn_const hsf)
  have hmeas : Measurable (avInt J h φ) := by
    unfold avInt
    refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact (measurable_const.indicator hJ).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.1)
    · exact (avAvg_meas hm hφ).comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))
    · exact hm.comp (by fun_prop)
    · exact hφ.measurable.comp (by fun_prop)
  refine hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ (univ : Set ℝ) ×ˢ (J ×ˢ K)
  · rw [indicator_of_mem hq, avInt, indicator_of_mem hq.2.1, one_mul, norm_mul, norm_mul]
    exact mul_le_mul (avAvg_bound hb hφi _) (mul_le_mul (hb _) (hC _) (norm_nonneg _) hW)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA0
  · rw [indicator_of_notMem hq, avInt]
    by_cases hx : q.2.1 ∈ J
    · have hv : q.2.2 ∉ K := fun hv => hq ⟨mem_univ _, hx, hv⟩
      rw [image_eq_zero_of_notMem_tsupport hv]; simp
    · rw [indicator_of_notMem hx]; simp

/-- Step 2a: `∫∫ D² dx dt` as an integral over `(t, x, v)`. -/
private lemma av_sq_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J ≠ ⊤) {h : Phase → ℝ} (hm : Measurable h) {W : ℝ} (hW : 0 ≤ W) (hb : ∀ z, |h z| ≤ W)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ q, avAvg h φ q ^ 2 ∂(μ.prod (volume.restrict J)) = ∫ q, avInt J h φ q ∂(μ.prod volume) := by
  have hi := avInt_integrable μ hJ hJf hm hW hb hφ hφc
  have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Vec3 ≃ᵐ ℝ × ℝ × Vec3)
      ((μ.prod (volume : Measure ℝ)).prod (volume : Measure Vec3)) (μ.prod (volume : Measure Phase)) := by
    rw [Measure.volume_eq_prod ℝ Vec3]
    exact measurePreserving_prodAssoc _ _ _
  have h1 : Integrable (fun p : (ℝ × ℝ) × Vec3 => avInt J h φ (p.1.1, (p.1.2, p.2)))
      ((μ.prod (volume : Measure ℝ)).prod (volume : Measure Vec3)) := hmp.integrable_comp_of_integrable hi
  have h2 : ∫ p : (ℝ × ℝ) × Vec3, avInt J h φ (p.1.1, (p.1.2, p.2))
      ∂((μ.prod (volume : Measure ℝ)).prod (volume : Measure Vec3)) = ∫ q, avInt J h φ q ∂(μ.prod volume) :=
    avMp_integral hmp hi.aestronglyMeasurable
  rw [← h2, integral_prod _ h1]
  have h3 : μ.prod ((volume : Measure ℝ).restrict J) = (μ.prod volume).restrict (univ ×ˢ J) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h3, ← integral_indicator (MeasurableSet.univ.prod hJ)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [avInt]
  rw [integral_const_mul]
  by_cases hp : p.2 ∈ J
  · rw [indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ J from ⟨mem_univ _, hp⟩), indicator_of_mem hp, one_mul, sq]
    rfl
  · rw [indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ J from fun h => hp h.2), indicator_of_notMem hp, zero_mul, zero_mul]

/-- Step 2b: `∫∫ D² dx dt` as an integral over the initial positions and velocities. -/
private lemma av_int_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J ≠ ⊤) {h : Phase → ℝ} (hm : Measurable h) {W : ℝ} (hW : 0 ≤ W) (hb : ∀ z, |h z| ≤ W)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z : Phase => avLine μ J h φ z * (h z * φ z.2)) ∧
      ∫ q, avInt J h φ q ∂(μ.prod volume) = ∫ z : Phase, avLine μ J h φ z * (h z * φ z.2) := by
  have hi := avInt_integrable μ hJ hJf hm hW hb hφ hφc
  have hmp := avFly_mp_prod μ 1
  have h1 : Integrable (fun q : ℝ × Phase => avInt J h φ (q.1, avFly (1 * q.1) q.2)) (μ.prod volume) :=
    hmp.integrable_comp_of_integrable hi
  have h2 : ∫ q : ℝ × Phase, avInt J h φ (q.1, avFly (1 * q.1) q.2) ∂(μ.prod volume) =
      ∫ q, avInt J h φ q ∂(μ.prod volume) := avMp_integral hmp hi.aestronglyMeasurable
  have h3 : ∀ z : Phase, ∫ t, avInt J h φ (t, avFly (1 * t) z) ∂μ = avLine μ J h φ z * (h z * φ z.2) := by
    intro z
    rw [avLine, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [avInt, avFly]
  constructor
  · exact h1.integral_prod_right.congr (ae_of_all _ h3)
  · rw [← h2, integral_prod_symm _ h1]
    exact integral_congr_ae (ae_of_all _ h3)

/-- The integral along a line in the form of step 1. -/
private lemma avLine_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    {h : Phase → ℝ} (hm : Measurable h) {W : ℝ} (hb : ∀ z, |h z| ≤ W)
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (z : Phase) :
    avLine μ J h φ z = ∫ p : ℝ × Vec3, h (z.1 + p.1 * (z.2 0 - p.2 0), p.2) * φ p.2
      ∂((μ.restrict {t | z.1 + t * z.2 0 ∈ J}).prod volume) := by
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hS : MeasurableSet {t : ℝ | z.1 + t * z.2 0 ∈ J} :=
    (by fun_prop : Measurable fun t : ℝ => z.1 + t * z.2 0) hJ
  have hi : Integrable (fun p : ℝ × Vec3 => h (z.1 + p.1 * (z.2 0 - p.2 0), p.2) * φ p.2)
      ((μ.restrict {t | z.1 + t * z.2 0 ∈ J}).prod volume) := by
    refine (hφi.comp_snd _).bdd_mul (c := W) (hm.comp (av_line_meas z.1 (z.2 0))).aestronglyMeasurable
      (ae_of_all _ fun p => hb _)
  rw [integral_prod _ hi, avLine, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [avAvg]
  by_cases ht : z.1 + t * z.2 0 ∈ J
  · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ {t : ℝ | z.1 + t * z.2 0 ∈ J} from ht), one_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [show z.1 + t * z.2 0 - t * w 0 = z.1 + t * (z.2 0 - w 0) by ring]
  · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ {t : ℝ | z.1 + t * z.2 0 ∈ J} from ht), zero_mul]

/-- Step 2: the averages tend to zero in `L²`. -/
private lemma av_sq_tendsto {h : ℕ → Phase → ℝ} (hm : ∀ n, Measurable (h n)) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ n z, |h n z| ≤ W)
    (hw : ∀ η : Phase → ℝ, Integrable η → Tendsto (fun n => ∫ z, h n z * η z) atTop (𝓝 0))
    {φ : Vec3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (L : ℝ) :
    Tendsto (fun n => ∫ q, avAvg (h n) φ q ^ 2
      ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioo (-L) L)))) atTop (𝓝 0) := by
  set μ : Measure ℝ := volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hJ : MeasurableSet (Ioo (-L) L) := measurableSet_Ioo
  have hJf : volume (Ioo (-L) L) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set K : Set Vec3 := tsupport φ with hK
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  obtain ⟨V, hV⟩ := hφc.isCompact.isBounded.exists_norm_le
  set A : ℝ := W * ∫ w, |φ w| with hA
  have hA0 : 0 ≤ A := mul_nonneg hW (integral_nonneg fun w => abs_nonneg _)
  set E : Set Phase := Icc (-(|L| + V)) (|L| + V) ×ˢ K with hE
  have hEm : MeasurableSet E := measurableSet_Icc.prod hKm
  have hEf : (volume : Measure Phase) E ≠ ⊤ := by
    rw [hE, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne hφc.isCompact.measure_lt_top.ne
  have hlb : ∀ n z, |avLine μ (Ioo (-L) L) (h n) φ z| ≤ A * μ.real univ := by
    intro n z
    refine norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => (Ioo (-L) L).indicator (fun _ => (1 : ℝ))
      (z.1 + t * z.2 0) * avAvg (h n) φ (t, z.1 + t * z.2 0)) (ae_of_all _ fun t => ?_)
    by_cases ht : z.1 + t * z.2 0 ∈ Ioo (-L) L
    · rw [indicator_of_mem ht, one_mul]; exact avAvg_bound (hb n) hφi _
    · rw [indicator_of_notMem ht, zero_mul, norm_zero]; exact hA0
  have key : Tendsto (fun n => ∫ z : Phase, avLine μ (Ioo (-L) L) (h n) φ z * (h n z * φ z.2)) atTop
      (𝓝 (∫ _z : Phase, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (E.indicator fun _ => A * μ.real univ * (W * C))
      (fun n => (av_int_eq μ hJ hJf (hm n) hW (hb n) hφ hφc).1.aestronglyMeasurable)
      ((integrable_indicator_iff hEm).2 (integrableOn_const hEf)) (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · by_cases hz : z ∈ E
      · rw [indicator_of_mem hz, norm_mul, norm_mul]
        exact mul_le_mul (hlb n z) (mul_le_mul (hb n _) (hC _) (norm_nonneg _) hW)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hA0 measureReal_nonneg)
      · rw [indicator_of_notMem hz]
        refine le_of_eq (norm_eq_zero.2 ?_)
        by_cases hv : z.2 ∈ K
        · have hx : z.1 ∉ Icc (-(|L| + V)) (|L| + V) := fun hx => hz ⟨hx, hv⟩
          have h0 : avLine μ (Ioo (-L) L) (h n) φ z = 0 := by
            unfold avLine
            refine integral_eq_zero_of_ae ?_
            rw [hμ]
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hzt : z.1 + t * z.2 0 ∉ Ioo (-L) L := by
              intro hzt
              apply hx
              have h1 : |z.2 0| ≤ V := (PiLp.norm_apply_le z.2 0).trans (hV _ hv)
              have hV0 : 0 ≤ V := (abs_nonneg _).trans h1
              have h2 : |t * z.2 0| ≤ V := by
                rw [abs_mul, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < t)]
                calc t * |z.2 0| ≤ 1 * V := mul_le_mul (by linarith [ht.2]) h1 (abs_nonneg _) zero_le_one
                  _ = V := one_mul V
              have h3 := abs_le.1 h2
              have h4 := le_abs_self L
              exact ⟨by linarith [hzt.1, h3.2], by linarith [hzt.2, h3.1]⟩
            rw [indicator_of_notMem hzt, zero_mul]; rfl
          rw [h0, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hv, mul_zero, mul_zero]
    · have hl : Tendsto (fun n => avLine μ (Ioo (-L) L) (h n) φ z) atTop (𝓝 0) := by
        refine (av_line_tendsto hm hw hφ hφc z.1 (z.2 0) (μ.restrict {t | z.1 + t * z.2 0 ∈ Ioo (-L) L})
          ?_).congr fun n => (avLine_eq μ hJ (hm n) (hb n) hφ hφc z).symm
        exact Measure.absolutelyContinuous_restrict.trans Measure.absolutelyContinuous_restrict
      refine squeeze_zero_norm (a := fun n => |avLine μ (Ioo (-L) L) (h n) φ z| * (W * C)) (fun n => ?_) ?_
      · rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hb n _) (hC _) (norm_nonneg _) hW) (norm_nonneg _)
      · simpa using hl.abs.mul_const (W * C)
  rw [integral_zero] at key
  refine key.congr fun n => ?_
  rw [av_sq_eq μ hJ hJf (hm n) hW (hb n) hφ hφc, (av_int_eq μ hJ hJf (hm n) hW (hb n) hφ hφc).2]

/-- From `L²` to `L¹` on a set of finite measure. -/
private lemma av_lintegral_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : ℕ → X → ℝ} (hD : ∀ n, Measurable (D n)) {A : ℝ} (hA : ∀ n q, |D n q| ≤ A)
    (h : Tendsto (fun n => ∫ q, D n q ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q, ENNReal.ofReal |D n q| ∂μ) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫⁻ q, ENNReal.ofReal |D n q| ∂μ ≤
      ENNReal.ofReal (∫ q, D n q ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ univ) ^ (1 / 2 : ℝ) := by
    intro n
    have hint : Integrable (fun q => D n q ^ 2) μ := by
      refine Integrable.of_bound ((hD n).pow_const 2).aestronglyMeasurable (A ^ 2) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA n q) 2
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun q => ENNReal.ofReal |D n q|) (g := fun _ => 1)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hD n))).aemeasurable aemeasurable_const
    have h3 : ∫⁻ q, ENNReal.ofReal |D n q| ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ q, D n q ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun q => sq_nonneg _)]
      refine lintegral_congr fun q => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    rw [h3] at h2
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h1
  have h4 : Tendsto (fun n => ENNReal.ofReal (∫ q, D n q ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  have h5 : Tendsto (fun n => ENNReal.ofReal (∫ q, D n q ^ 2 ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h6 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h6
    exact h6.comp h4
  have h7 := ENNReal.Tendsto.mul_const (b := (μ univ) ^ (1 / 2 : ℝ)) h5
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
  simpa using h7

/-! ### The weak limit -/

/-- The time interval `(0, 1)`. -/
private noncomputable abbrev avUnit : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance avUnit_prob : IsProbabilityMeasure avUnit :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private lemma av_vol_eq : (volume : Measure (ℝ × Phase)).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) =
    avUnit.prod (volume : Measure Phase) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- Fubini's theorem for a product with a function that does not depend on the time. -/
private lemma av_fub {k : Phase → ℝ} (hk : Measurable k) {W : ℝ} (hb : ∀ z, |k z| ≤ W) {ψ : ℝ × Phase → ℝ}
    (hψ : Integrable ψ (avUnit.prod volume)) :
    ∫ q, k q.2 * ψ q ∂(avUnit.prod volume) = ∫ z, k z * ∫ t, ψ (t, z) ∂avUnit := by
  have hi : Integrable (fun q : ℝ × Phase => k q.2 * ψ q) (avUnit.prod volume) :=
    hψ.bdd_mul (c := W) (hk.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun q => hb _)
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [integral_const_mul]

/-- Step 3: if the functions `f_n(z)`, which do not depend on the time, converge weakly to `U(t, z)`, then `U` does not depend
on the time, and `f_n` converges weakly to its mean value in the time. -/
private lemma av_limit {f : ℕ → Phase → ℝ} (hf : ∀ n, Measurable (f n)) {W : ℝ} (hfb : ∀ n z, |f n z| ≤ W)
    {U : ℝ × Phase → ℝ} (hU : Measurable U) (hUb : ∀ q, |U q| ≤ W)
    (hw : ∀ ψ : ℝ × Phase → ℝ, Integrable ψ (avUnit.prod volume) →
      Tendsto (fun n => ∫ q, f n q.2 * ψ q ∂(avUnit.prod volume)) atTop (𝓝 (∫ q, U q * ψ q ∂(avUnit.prod volume)))) :
    ∃ F : Phase → ℝ, Measurable F ∧ (∀ z, |F z| ≤ W) ∧ (∀ᵐ q ∂(avUnit.prod volume), U q = F q.2) ∧
      ∀ η : Phase → ℝ, Integrable η → Tendsto (fun n => ∫ z, (f n z - F z) * η z) atTop (𝓝 0) := by
  set F : Phase → ℝ := fun z => ∫ t, U (t, z) ∂avUnit with hF
  have hFm : Measurable F :=
    (hU.stronglyMeasurable.integral_prod_left' (μ := avUnit)).measurable
  have hFb : ∀ z, |F z| ≤ W := by
    intro z
    have h := norm_integral_le_of_norm_le_const (μ := avUnit) (f := fun t => U (t, z)) (C := W)
      (ae_of_all _ fun t => hUb _)
    simpa using h
  -- the limit against functions that do not depend on the time
  have hsnd : ∀ η : Phase → ℝ, Integrable η →
      Tendsto (fun n => ∫ z, f n z * η z) atTop (𝓝 (∫ z, F z * η z)) := by
    intro η hη
    have hηi : Integrable (fun q : ℝ × Phase => η q.2) (avUnit.prod volume) := hη.comp_snd _
    have h1 := hw _ hηi
    have h2 : ∀ n, ∫ q : ℝ × Phase, f n q.2 * η q.2 ∂(avUnit.prod volume) = ∫ z, f n z * η z := by
      intro n
      rw [integral_fun_snd (μ := avUnit) (ν := (volume : Measure Phase)) (fun z => f n z * η z)]
      simp
    have h3 : ∫ q : ℝ × Phase, U q * η q.2 ∂(avUnit.prod volume) = ∫ z, F z * η z := by
      have hi : Integrable (fun q : ℝ × Phase => U q * η q.2) (avUnit.prod volume) :=
        hηi.bdd_mul (c := W) hU.aestronglyMeasurable (ae_of_all _ fun q => hUb _)
      rw [integral_prod_symm _ hi]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [integral_mul_const]
    rw [h3] at h1
    exact h1.congr h2
  refine ⟨F, hFm, hFb, ?_, ?_⟩
  · have hpair : ∀ ψ : ℝ × Phase → ℝ, Integrable ψ (avUnit.prod volume) →
        ∫ q, U q * ψ q ∂(avUnit.prod volume) = ∫ q, F q.2 * ψ q ∂(avUnit.prod volume) := by
      intro ψ hψ
      have h1 := hw ψ hψ
      have h2 := hsnd _ hψ.integral_prod_right
      rw [av_fub hFm hFb hψ]
      refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
      exact (av_fub (hf n) (hfb n) hψ).symm
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (f := U) (g := fun q => F q.2) ?_ ?_ ?_
    · intro s hs hsf
      exact Measure.integrableOn_of_bounded hsf.ne hU.aestronglyMeasurable (M := W) (ae_of_all _ fun q => hUb _)
    · intro s hs hsf
      exact Measure.integrableOn_of_bounded hsf.ne (hFm.comp measurable_snd).aestronglyMeasurable (M := W)
        (ae_of_all _ fun q => hFb _)
    · intro s hs hsf
      have h1 := hpair (s.indicator fun _ => 1) ((integrable_indicator_iff hs).2 (integrableOn_const hsf.ne))
      rw [← integral_indicator hs, ← integral_indicator hs]
      convert h1 using 2 <;>
      · ext q
        by_cases hq : q ∈ s <;> simp [hq]
  · intro η hη
    have h1 := (hsnd η hη).sub_const (∫ z, F z * η z)
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    rw [← integral_sub (hη.bdd_mul (c := W) (hf n).aestronglyMeasurable (ae_of_all _ fun z => hfb n z))
      (hη.bdd_mul (c := W) hFm.aestronglyMeasurable (ae_of_all _ fun z => hFb z))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring

/-- **Velocity averaging** (Golse, Lions, Perthame and Sentis) for the free transport on the line. -/
theorem velocity_averaging : GLPSLine := by
  intro W hW gn G hgm hGm hgb hGb hfree hweak φ L hφ hφc
  set M : Measure (ℝ × Phase) := avUnit.prod volume with hM
  have hgabs : ∀ n t z, |gn n t z| ≤ W := fun n t z => abs_le.2 ⟨by linarith [(hgb n t z).1], (hgb n t z).2⟩
  have hGabs : ∀ t z, |G t z| ≤ W := fun t z => abs_le.2 ⟨by linarith [(hGb t z).1], (hGb t z).2⟩
  -- the solutions in the coordinates that move with the free flight
  have hfm : ∀ n, Measurable (gn n 0) := fun n => (hgm n).comp (measurable_const.prodMk measurable_id)
  have hpath : ∀ n, ∀ᵐ q ∂M, gn n q.1 (avFly (1 * q.1) q.2) = gn n 0 q.2 := by
    intro n
    have h1 : ∀ᵐ q ∂M, ∀ t ∈ Icc (0 : ℝ) 1, gn n t (q.2.1 + t * q.2.2 0, q.2.2) = gn n 0 q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hfree n)
    have h2 : ∀ᵐ q ∂M, q.1 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [one_mul]
    exact hq1 q.1 (Ioo_subset_Icc_self hq2)
  have hmp : MeasurePreserving (fun q : ℝ × Phase => (q.1, avFly (1 * q.1) q.2)) M M := avFly_mp_prod avUnit 1
  have hmn : MeasurePreserving (fun q : ℝ × Phase => (q.1, avFly (-1 * q.1) q.2)) M M := avFly_mp_prod avUnit (-1)
  have hUm : Measurable fun q : ℝ × Phase => G q.1 (avFly (1 * q.1) q.2) := hGm.comp hmp.measurable
  have hwU : ∀ ψ : ℝ × Phase → ℝ, Integrable ψ M →
      Tendsto (fun n => ∫ q, gn n 0 q.2 * ψ q ∂M) atTop (𝓝 (∫ q, G q.1 (avFly (1 * q.1) q.2) * ψ q ∂M)) := by
    intro ψ hψ
    have hψ' : Integrable (fun q : ℝ × Phase => ψ (q.1, avFly (-1 * q.1) q.2)) M :=
      hmn.integrable_comp_of_integrable hψ
    have h1 := hweak (fun q => ψ (q.1, avFly (-1 * q.1) q.2)) (by rw [IntegrableOn, av_vol_eq]; exact hψ')
    rw [av_vol_eq] at h1
    have hback : ∀ q : ℝ × Phase, avFly (-1 * q.1) (avFly (1 * q.1) q.2) = q.2 := fun q => by
      ext <;> simp [avFly]
    have h2 : ∀ g : ℝ → Phase → ℝ, Measurable (Function.uncurry g) →
        ∫ q, g q.1 q.2 * ψ (q.1, avFly (-1 * q.1) q.2) ∂M = ∫ q, g q.1 (avFly (1 * q.1) q.2) * ψ q ∂M := by
      intro g hg
      rw [← avMp_integral hmp (F := fun q => g q.1 q.2 * ψ (q.1, avFly (-1 * q.1) q.2))
        (hg.aestronglyMeasurable.mul hψ'.aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hback]
    rw [h2 G hGm] at h1
    refine h1.congr fun n => ?_
    rw [h2 (gn n) (hgm n)]
    refine integral_congr_ae ?_
    filter_upwards [hpath n] with q hq
    rw [hq]
  obtain ⟨F, hFm, hFb, hUF, hlim⟩ := av_limit hfm (fun n z => hgabs n 0 z) hUm (fun q => hGabs _ _) hwU
  -- the difference is the free flight of `f_n - F`
  have hdiff : ∀ n, ∀ᵐ q ∂M, gn n q.1 q.2 - G q.1 q.2 =
      gn n 0 (avFly (-1 * q.1) q.2) - F (avFly (-1 * q.1) q.2) := by
    intro n
    have h1 : ∀ᵐ q ∂M, gn n q.1 (avFly (1 * q.1) q.2) - G q.1 (avFly (1 * q.1) q.2) = gn n 0 q.2 - F q.2 := by
      filter_upwards [hpath n, hUF] with q hq1 hq2
      rw [hq1, hq2]
    have h2 := hmn.quasiMeasurePreserving.ae h1
    filter_upwards [h2] with q hq
    have hback : avFly (1 * q.1) (avFly (-1 * q.1) q.2) = q.2 := by
      ext <;> simp [avFly]
    simpa only [hback] using hq
  have havg : ∀ n, ∀ᵐ p ∂(avUnit.prod (volume : Measure ℝ)),
      ∫ v : Vec3, (gn n p.1 (p.2, v) - G p.1 (p.2, v)) * φ v = avAvg (fun z => gn n 0 z - F z) φ p := by
    intro n
    have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Vec3 ≃ᵐ ℝ × ℝ × Vec3)
        ((avUnit.prod (volume : Measure ℝ)).prod (volume : Measure Vec3)) M := by
      rw [hM, Measure.volume_eq_prod ℝ Vec3]
      exact measurePreserving_prodAssoc _ _ _
    have h1 := Measure.ae_ae_of_ae_prod (hassoc.quasiMeasurePreserving.ae (hdiff n))
    filter_upwards [h1] with p hp
    unfold avAvg
    refine integral_congr_ae ?_
    filter_upwards [hp] with v hv
    have hv' : gn n p.1 (p.2, v) - G p.1 (p.2, v) =
        gn n 0 (p.2 + -1 * p.1 * v 0, v) - F (p.2 + -1 * p.1 * v 0, v) := hv
    rw [hv', show p.2 + -1 * p.1 * v 0 = p.2 - p.1 * v 0 by ring]
  -- the averages of `f_n - F` tend to zero in `L²`, hence in `L¹`
  have hhm : ∀ n, Measurable fun z => gn n 0 z - F z := fun n => (hfm n).sub hFm
  have hhb : ∀ n z, |gn n 0 z - F z| ≤ 2 * W := fun n z =>
    (abs_sub _ _).trans (by linarith [hgabs n 0 z, hFb z])
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hsq := av_sq_tendsto hhm (by linarith : 0 ≤ 2 * W) hhb hlim hφ hφc L
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-L) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hL1 := av_lintegral_tendsto _ (fun n => avAvg_meas (hhm n) hφ) (fun n q => avAvg_bound (hhb n) hφi q) hsq
  refine hL1.congr fun n => ?_
  have hQ : (volume : Measure (ℝ × ℝ)).restrict (Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (-L) L) =
      (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioo (-L) L)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hQ]
  refine lintegral_congr_ae ?_
  have hac : (volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume.restrict (Ioo (-L) L)) ≪
      avUnit.prod (volume : Measure ℝ) :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) le_rfl)).prod
      Measure.absolutelyContinuous_restrict
  filter_upwards [hac.ae_le (havg n)] with p hp
  rw [hp]

end GasFollowsEuler
