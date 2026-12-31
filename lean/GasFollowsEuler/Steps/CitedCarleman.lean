-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import Mathlib.MeasureTheory.Group.FundamentalDomain

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The moving frame `(ω, orthoDir ω θ)` -/

/-- `ω × orthoDir ω θ` is the direction a quarter turn further. -/
private lemma cross3_orthoDir (ω : Sphere2) (θ : ℝ) :
    cross3 ω.1 (orthoDir ω θ) = orthoDir ω (θ + Real.pi / 2) := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  have hsq : ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := by
    rw [← norm_sq_vec3, hω, one_pow]
  have h10 : (orthoE1 ω.1) 0 * ω.1 0 + (orthoE1 ω.1) 1 * ω.1 1 + (orthoE1 ω.1) 2 * ω.1 2 = 0 := by
    rw [← inner_vec3]; exact orthoE1_inner_eq_zero hω
  unfold orthoDir orthoE2
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  set ee := orthoE1 ω.1
  ext i
  fin_cases i
  · simp [cross3]
    linear_combination (-Real.sin θ * ee 0) * hsq + (Real.sin θ * ω.1 0) * h10
  · simp [cross3]
    linear_combination (-Real.sin θ * ee 1) * hsq + (Real.sin θ * ω.1 1) * h10
  · simp [cross3]
    linear_combination (-Real.sin θ * ee 2) * hsq + (Real.sin θ * ω.1 2) * h10

private lemma cross3_anticomm (aa bb : Vec3) : cross3 aa bb = -cross3 bb aa := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma orthoDir_add (ω : Sphere2) (θ α : ℝ) :
    orthoDir ω (θ + α) =
      Real.cos α • orthoDir ω θ + Real.sin α • orthoDir ω (θ + Real.pi / 2) := by
  unfold orthoDir
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  module

private lemma orthoDir_periodic (ω : Sphere2) (θ : ℝ) :
    orthoDir ω (θ + 2 * Real.pi) = orthoDir ω θ := by
  unfold orthoDir
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Shift invariance of the integral of a `2π`-periodic function over one period. -/
private lemma lintegral_period_shift (ff : ℝ → ℝ≥0∞) (hff : ∀ θ, ff (θ + 2 * Real.pi) = ff θ)
    (α : ℝ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ff (θ + α)) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ff θ := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ff (θ + α)) =
      ∫⁻ θ in Ioc α (α + 2 * Real.pi), ff θ := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) α).setLIntegral_comp_emb
      (MeasurableEquiv.addRight α).measurableEmbedding ff (Ioc 0 (2 * Real.pi))
    rw [hmp, image_add_const_Ioc, zero_add, add_comm (2 * Real.pi) α]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun cc s _ => measure_preimage_add _ _ _⟩
  have hper : Function.Periodic ff (2 * Real.pi) := hff
  have h2 := IsAddFundamentalDomain.setLIntegral_eq (G := AddSubgroup.zmultiples (2 * Real.pi))
    (isAddFundamentalDomain_Ioc hT α) (isAddFundamentalDomain_Ioc hT 0) ff
    hper.map_vadd_zmultiples
  rw [h1, h2, zero_add]

private lemma orthoDir_sub_quarter (ω : Sphere2) (θ : ℝ) :
    cross3 (orthoDir ω θ) ω.1 = orthoDir ω (θ + -(Real.pi / 2)) := by
  rw [cross3_anticomm, cross3_orthoDir, orthoDir_add ω θ (-(Real.pi / 2)), Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  module

private lemma orthoDir_add_pi (ω : Sphere2) (θ : ℝ) :
    orthoDir ω (θ + Real.pi) = -orthoDir ω θ := by
  rw [orthoDir_add, Real.cos_pi, Real.sin_pi]
  module

/-- The frame integral written around the third axis. -/
private lemma frame_cycle (FF : Vec3 → Vec3 → ℝ≥0∞) (hFF : Measurable (Function.uncurry FF)) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), FF ω.1 (orthoDir ω θ)) ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        FF (orthoDir ω θ) (orthoDir ω (θ + Real.pi / 2))) ∂sphereArea := by
  have hcross : Measurable (Function.uncurry fun aa bb : Vec3 => FF aa (cross3 bb aa)) :=
    hFF.comp (measurable_fst.prodMk (measurable_cross3.comp (measurable_snd.prodMk measurable_fst)))
  have hswap := sphere_ortho_swap (fun aa bb => FF aa (cross3 bb aa)) hcross
  simp only [orthoDir_sub_quarter, cross3_orthoDir] at hswap
  rw [← hswap]
  refine lintegral_congr fun ω => ?_
  refine (lintegral_period_shift (fun θ => FF ω.1 (orthoDir ω θ)) (fun θ => ?_) _).symm
  rw [orthoDir_periodic]

/-- The frame integral does not change when the second vector changes its sign. -/
private lemma frame_neg (FF : Vec3 → Vec3 → ℝ≥0∞) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), FF ω.1 (-orthoDir ω θ)) ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), FF ω.1 (orthoDir ω θ)) ∂sphereArea := by
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_period_shift (fun θ => FF ω.1 (orthoDir ω θ))
    (fun θ => by rw [orthoDir_periodic]) Real.pi]
  simp only [orthoDir_add_pi]

/-- The frame measure is invariant under the rotation by `ψ` in the plane of the two vectors, here
combined with the reflection of the second vector. -/
private lemma frame_rotation (FF : Vec3 → Vec3 → ℝ≥0∞) (hFF : Measurable (Function.uncurry FF))
    (ψ : ℝ) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        FF (Real.cos ψ • ω.1 + Real.sin ψ • orthoDir ω θ)
          (Real.sin ψ • ω.1 - Real.cos ψ • orthoDir ω θ)) ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), FF ω.1 (orthoDir ω θ)) ∂sphereArea := by
  have hrot : Measurable (Function.uncurry fun aa bb : Vec3 =>
      FF (Real.cos ψ • aa + Real.sin ψ • -bb) (Real.sin ψ • aa - Real.cos ψ • -bb)) :=
    hFF.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  have hneg := frame_neg (fun aa bb : Vec3 =>
      FF (Real.cos ψ • aa + Real.sin ψ • -bb) (Real.sin ψ • aa - Real.cos ψ • -bb))
  simp only [neg_neg] at hneg
  rw [hneg, frame_cycle _ hrot, frame_cycle FF hFF]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_period_shift
    (fun θ => FF (orthoDir ω θ) (orthoDir ω (θ + Real.pi / 2)))
    (fun θ => by
      rw [orthoDir_periodic, show θ + 2 * Real.pi + Real.pi / 2 =
        θ + Real.pi / 2 + 2 * Real.pi by ring, orthoDir_periodic]) (-ψ)]
  refine lintegral_congr fun θ => ?_
  have h1 : Real.cos ψ • orthoDir ω θ + Real.sin ψ • -orthoDir ω (θ + Real.pi / 2) =
      orthoDir ω (θ + -ψ) := by
    rw [orthoDir_add ω θ (-ψ), Real.cos_neg, Real.sin_neg]
    module
  have h2 : Real.sin ψ • orthoDir ω θ - Real.cos ψ • -orthoDir ω (θ + Real.pi / 2) =
      orthoDir ω (θ + -ψ + Real.pi / 2) := by
    rw [show θ + -ψ + Real.pi / 2 = θ + (Real.pi / 2 - ψ) by ring,
      orthoDir_add ω θ (Real.pi / 2 - ψ), Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    module
  rw [h1, h2]

/-! ### Changes of variables -/

/-- Polar coordinates in the open quarter plane. -/
private lemma quarter_polar (ff : ℝ → ℝ → ℝ≥0∞) (hff : Measurable (Function.uncurry ff)) :
    (∫⁻ rho in Ioi (0 : ℝ), ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal rho * ff (rho * Real.cos ψ) (rho * Real.sin ψ)) =
      ∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ), ff ss rr := by
  have hquarter : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hstrip : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hpi := Real.pi_pos
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) ⊆ polarCoord.target := by
    rintro ⟨rho, ψ⟩ ⟨h1, h2⟩
    exact ⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩
  have hcomp : Measurable (fun pp : ℝ × ℝ =>
      ENNReal.ofReal pp.1 * ff (pp.1 * Real.cos pp.2) (pp.1 * Real.sin pp.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hff.comp (Measurable.prodMk (by fun_prop) (by fun_prop)))
  have hright : (∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ), ff ss rr) =
      ∫⁻ pp : ℝ × ℝ, (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry ff) pp := by
    rw [lintegral_indicator hquarter, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hff.aemeasurable]
    rfl
  have hleft : (∫⁻ rho in Ioi (0 : ℝ), ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal rho * ff (rho * Real.cos ψ) (rho * Real.sin ψ)) =
      ∫⁻ pp in polarCoord.target, (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)).indicator
        (fun pp : ℝ × ℝ =>
          ENNReal.ofReal pp.1 * ff (pp.1 * Real.cos pp.2) (pp.1 * Real.sin pp.2)) pp := by
    rw [lintegral_indicator hstrip, Measure.restrict_restrict hstrip,
      inter_eq_self_of_subset_left hsub, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hcomp.aemeasurable]
  rw [hright, hleft, ← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
  rintro ⟨rho, ψ⟩ ⟨hrho, hψ⟩
  have hrho' : 0 < rho := hrho
  have hψ' : -Real.pi < ψ ∧ ψ < Real.pi := hψ
  have hiff : (rho, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) ↔
      polarCoord.symm (rho, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    simp only [polarCoord_symm_apply, mem_prod, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨mul_pos hrho' (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩),
        mul_pos hrho' (Real.sin_pos_of_pos_of_lt_pi h1 hψ'.2)⟩
    · rintro ⟨h1, h2⟩
      have hcos : 0 < Real.cos ψ := (mul_pos_iff_of_pos_left hrho').mp h1
      have hsin : 0 < Real.sin ψ := (mul_pos_iff_of_pos_left hrho').mp h2
      refine ⟨hrho', ?_, ?_⟩
      · by_contra hle
        exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hψ'.1.le) (not_le.mpr hsin)
      · by_contra hle
        exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle) (by linarith))
          (not_le.mpr hcos)
  by_cases hmem : (rho, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)
  · simp only [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem)]
    simp [polarCoord_symm_apply, Function.uncurry]
  · simp only [indicator_of_notMem hmem, indicator_of_notMem (fun hh => hmem (hiff.mpr hh))]
    simp

/-- The substitution `u = cos (2ψ)`. -/
private lemma cos_two_substitution (ff : ℝ → ℝ≥0∞) :
    (∫⁻ uu in Ioo (-1 : ℝ) 1, ff uu) =
      ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) * ff (Real.cos (2 * ψ)) := by
  have hpi := Real.pi_pos
  have himg : (fun ψ : ℝ => Real.cos (2 * ψ)) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
    ext uu
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨ψ, ⟨h1, h2⟩, rfl⟩
      constructor
      · rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
      · rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arccos uu / 2, ⟨?_, ?_⟩, ?_⟩
      · have := Real.arccos_pos.mpr h2
        linarith
      · have := Real.arccos_lt_pi.mpr h1
        linarith
      · rw [mul_div_cancel₀ _ (two_ne_zero), Real.cos_arccos h1.le h2.le]
  have hderiv : ∀ ψ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivWithinAt (fun ψ : ℝ => Real.cos (2 * ψ))
      (-(4 * (Real.cos ψ * Real.sin ψ))) (Ioo (0 : ℝ) (Real.pi / 2)) ψ := by
    intro ψ _
    have h1 := ((hasDerivAt_id' ψ).const_mul (2 : ℝ)).cos
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [Real.sin_two_mul]
    ring
  have hinj : InjOn (fun ψ : ℝ => Real.cos (2 * ψ)) (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro ψ1 h1 ψ2 h2 heq
    have h3 := Real.injOn_cos (show 2 * ψ1 ∈ Icc 0 Real.pi from ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (show 2 * ψ2 ∈ Icc 0 Real.pi from ⟨by linarith [h2.1], by linarith [h2.2]⟩) heq
    linarith
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], hψ.2⟩
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2])
  simp only [abs_neg]
  rw [abs_of_pos (by positivity)]

/-- The sphere integral around the axis `nn`, with the half angle as coordinate. -/
private lemma sphere_half_angle (nn : Sphere2) (HH : Vec3 → ℝ≥0∞) (hHH : Measurable HH) :
    (∫⁻ σ : Sphere2, HH σ.1 ∂sphereArea) =
      ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) *
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          HH (Real.sin (2 * ψ) • orthoDir nn θ + Real.cos (2 * ψ) • nn.1) := by
  rw [sphereArea_around nn HH hHH, cos_two_substitution]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
  have hsin : 0 ≤ Real.sin (2 * ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have hroot : Real.sqrt (1 - Real.cos (2 * ψ) ^ 2) = Real.sin (2 * ψ) := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin]
  simp only [hroot]

/-! ### The collision integral in polar coordinates -/

private instance finite_sphereArea : IsFiniteMeasure sphereArea :=
  ⟨by rw [sphereArea_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- Tonelli for two pairs of variables. -/
private lemma lintegral_swap_two {AA BB CC DD : Type*} [MeasurableSpace AA] [MeasurableSpace BB]
    [MeasurableSpace CC] [MeasurableSpace DD] (ma : Measure AA) (mb : Measure BB) (mc : Measure CC)
    (md : Measure DD) [SFinite ma] [SFinite mb] [SFinite mc] [SFinite md]
    (XX : AA → BB → CC → DD → ℝ≥0∞)
    (hXX : Measurable fun pp : (AA × BB) × (CC × DD) => XX pp.1.1 pp.1.2 pp.2.1 pp.2.2) :
    (∫⁻ aa, ∫⁻ bb, ∫⁻ cc, ∫⁻ dd, XX aa bb cc dd ∂md ∂mc ∂mb ∂ma) =
      ∫⁻ cc, ∫⁻ dd, ∫⁻ aa, ∫⁻ bb, XX aa bb cc dd ∂mb ∂ma ∂md ∂mc := by
  have hswapped : Measurable fun pp : (CC × DD) × (AA × BB) => XX pp.2.1 pp.2.2 pp.1.1 pp.1.2 :=
    hXX.comp measurable_swap
  have h1 : ∀ aa bb, (∫⁻ cc, ∫⁻ dd, XX aa bb cc dd ∂md ∂mc) =
      ∫⁻ qq : CC × DD, XX aa bb qq.1 qq.2 ∂(mc.prod md) := fun aa bb =>
    (lintegral_prod (fun qq : CC × DD => XX aa bb qq.1 qq.2)
      (hXX.comp (measurable_prodMk_left (x := (aa, bb)))).aemeasurable).symm
  have h2 : ∀ cc dd, (∫⁻ aa, ∫⁻ bb, XX aa bb cc dd ∂mb ∂ma) =
      ∫⁻ pp : AA × BB, XX pp.1 pp.2 cc dd ∂(ma.prod mb) := fun cc dd =>
    (lintegral_prod (fun pp : AA × BB => XX pp.1 pp.2 cc dd)
      (hswapped.comp (measurable_prodMk_left (x := (cc, dd)))).aemeasurable).symm
  simp only [h1, h2]
  rw [← lintegral_prod (fun pp : AA × BB => ∫⁻ qq : CC × DD, XX pp.1 pp.2 qq.1 qq.2 ∂(mc.prod md))
      hXX.lintegral_prod_right'.aemeasurable,
    ← lintegral_prod (fun qq : CC × DD => ∫⁻ pp : AA × BB, XX pp.1 pp.2 qq.1 qq.2 ∂(ma.prod mb))
      hswapped.lintegral_prod_right'.aemeasurable,
    lintegral_lintegral_swap hXX.aemeasurable]

/-- Post-collisional velocities for `w = v + ρ n` and the half angle `ψ`. -/
private lemma post_half_angle (vv : Vec3) (nn : Sphere2) (θ ψ rho : ℝ) (hrho : 0 < rho) :
    vPost vv (vv + rho • nn.1) (Real.sin (2 * ψ) • orthoDir nn θ + Real.cos (2 * ψ) • nn.1) =
        vv + (rho * Real.cos ψ) • (Real.cos ψ • nn.1 + Real.sin ψ • orthoDir nn θ) ∧
      wPost vv (vv + rho • nn.1) (Real.sin (2 * ψ) • orthoDir nn θ + Real.cos (2 * ψ) • nn.1) =
        vv + (rho * Real.sin ψ) • (Real.sin ψ • nn.1 - Real.cos ψ • orthoDir nn θ) := by
  have hnn : ‖nn.1‖ = 1 := by simp [Sphere2]
  have hnorm : ‖vv - (vv + rho • nn.1)‖ = rho := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hnn, mul_one, Real.norm_of_nonneg hrho.le]
  have hsc := Real.sin_sq_add_cos_sq ψ
  constructor
  · unfold vPost
    rw [hnorm, Real.sin_two_mul, Real.cos_two_mul]
    module
  · unfold wPost
    rw [hnorm, Real.sin_two_mul, Real.cos_two_mul]
    have hs2 : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by linarith
    rw [hs2]
    module

/-- The collision kernel before the integration over `w` and `σ`. -/
private noncomputable def collKer (GG HH : Vec3 → ℝ≥0∞) (vv ww xx : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal ‖vv - ww‖ * (GG (vPost vv ww xx) * HH (wPost vv ww xx))

private lemma measurable_collKer (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) : Measurable (fun pp : Vec3 × Vec3 => collKer GG HH vv pp.1 pp.2) := by
  have hpost : Measurable (fun pp : Vec3 × Vec3 => vPost vv pp.1 pp.2) := by
    unfold vPost; fun_prop
  have hpost' : Measurable (fun pp : Vec3 × Vec3 => wPost vv pp.1 pp.2) := by
    unfold wPost; fun_prop
  have hnorm : Measurable (fun pp : Vec3 × Vec3 => ENNReal.ofReal ‖vv - pp.1‖) := by fun_prop
  exact hnorm.mul ((hGG.comp hpost).mul (hHH.comp hpost'))

/-- The collision kernel integrated over the sphere. -/
private noncomputable def collSphere (GG HH : Vec3 → ℝ≥0∞) (vv ww : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, collKer GG HH vv ww σ.1 ∂sphereArea

private lemma measurable_collSphere (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG)
    (hHH : Measurable HH) (vv : Vec3) : Measurable (collSphere GG HH vv) := by
  have hpair : Measurable (fun pp : Vec3 × Sphere2 => (pp.1, pp.2.1)) := by fun_prop
  have hjoint := (measurable_collKer GG HH hGG hHH vv).comp hpair
  exact hjoint.lintegral_prod_right'

private lemma collSphere_eq_div (GG HH : Vec3 → ℝ≥0∞) (vv ww : Vec3) :
    collSphere GG HH vv ww =
      (ENNReal.ofReal ‖vv - ww‖ * collSphere GG HH vv ww) / ENNReal.ofReal ‖vv - ww‖ := by
  by_cases hzero : ‖vv - ww‖ = 0
  · have hK0 : collSphere GG HH vv ww = 0 := by simp [collSphere, collKer, hzero]
    rw [hK0]; simp
  · have hpos : 0 < ‖vv - ww‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [mul_comm, ENNReal.mul_div_cancel_right (by simpa using hpos) ENNReal.ofReal_ne_top]

/-- The product of the two values after the rotation by the half angle. -/
private noncomputable def halfPair (GG HH : Vec3 → ℝ≥0∞) (vv : Vec3) (nn : Sphere2)
    (θ rho ψ : ℝ) : ℝ≥0∞ :=
  GG (vv + (rho * Real.cos ψ) • (Real.cos ψ • nn.1 + Real.sin ψ • orthoDir nn θ)) *
    HH (vv + (rho * Real.sin ψ) • (Real.sin ψ • nn.1 - Real.cos ψ • orthoDir nn θ))

private lemma norm_sub_add_smul (vv : Vec3) (nn : Sphere2) (rho : ℝ) (hrho : 0 < rho) :
    ‖vv - (vv + rho • nn.1)‖ = rho := by
  have hnn : ‖nn.1‖ = 1 := by simp [Sphere2]
  rw [sub_add_cancel_left, norm_neg, norm_smul, hnn, mul_one, Real.norm_of_nonneg hrho.le]

private lemma collKer_half_angle (GG HH : Vec3 → ℝ≥0∞) (vv : Vec3) (nn : Sphere2) (θ ψ rho : ℝ)
    (hrho : 0 < rho) :
    collKer GG HH vv (vv + rho • nn.1)
        (Real.sin (2 * ψ) • orthoDir nn θ + Real.cos (2 * ψ) • nn.1) =
      ENNReal.ofReal rho * halfPair GG HH vv nn θ rho ψ := by
  unfold collKer halfPair
  rw [(post_half_angle vv nn θ ψ rho hrho).1, (post_half_angle vv nn θ ψ rho hrho).2,
    norm_sub_add_smul vv nn rho hrho]

private lemma collSphere_half_angle (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG)
    (hHH : Measurable HH) (vv : Vec3) (nn : Sphere2) (rho : ℝ) (hrho : 0 < rho) :
    collSphere GG HH vv (vv + rho • nn.1) =
      ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) *
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal rho * halfPair GG HH vv nn θ rho ψ := by
  have hpair : Measurable (fun xx : Vec3 => (vv + rho • nn.1, xx)) := by fun_prop
  have hmeas : Measurable (collKer GG HH vv (vv + rho • nn.1)) := by
    have hcomp := (measurable_collKer GG HH hGG hHH vv).comp hpair
    exact hcomp
  unfold collSphere
  rw [sphere_half_angle nn _ hmeas]
  refine lintegral_congr fun ψ => ?_
  congr 1
  exact lintegral_congr fun θ => collKer_half_angle GG HH vv nn θ ψ rho hrho

/-- The collision integral over `w` in polar coordinates around `v`. -/
private lemma collision_polar (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) :
    (∫⁻ ww : Vec3, collSphere GG HH vv ww) =
      ∫⁻ nn : Sphere2, (∫⁻ rho in Ioi (0 : ℝ), ENNReal.ofReal rho * (ENNReal.ofReal rho *
        ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) *
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal rho * halfPair GG HH vv nn θ rho ψ)) ∂sphereArea := by
  have hnorm : Measurable (fun ww : Vec3 => ENNReal.ofReal ‖vv - ww‖) := by fun_prop
  rw [lintegral_congr (collSphere_eq_div GG HH vv), lintegral_div_norm_eq_sphere_radial vv
    (fun ww => ENNReal.ofReal ‖vv - ww‖ * collSphere GG HH vv ww)
    (hnorm.mul (measurable_collSphere GG HH hGG hHH vv))]
  refine lintegral_congr fun nn => setLIntegral_congr_fun measurableSet_Ioi fun rho hrho => ?_
  have hrho' : 0 < rho := hrho
  rw [norm_sub_add_smul vv nn rho hrho', collSphere_half_angle GG HH hGG hHH vv nn rho hrho']

/-- The integral over the frames, for fixed radii. -/
private noncomputable def frameInt (GG HH : Vec3 → ℝ≥0∞) (vv : Vec3) (ss rr : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
    GG (vv + ss • ω.1) * HH (vv + rr • orthoDir ω θ)) ∂sphereArea

private lemma measurable_frameInt (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) : Measurable (Function.uncurry (frameInt GG HH vv)) := by
  have hjoint : Measurable (fun pp : ((ℝ × ℝ) × Sphere2) × ℝ =>
      GG (vv + pp.1.1.1 • pp.1.2.1) * HH (vv + pp.1.1.2 • orthoDir pp.1.2 pp.2)) := by
    have hpair : Measurable (fun pp : ((ℝ × ℝ) × Sphere2) × ℝ => (pp.1.2, pp.2)) := by fun_prop
    have hdir := measurable_orthoDir.comp hpair
    have hrad1 : Measurable (fun pp : ((ℝ × ℝ) × Sphere2) × ℝ => pp.1.1.1) := by fun_prop
    have hrad2 : Measurable (fun pp : ((ℝ × ℝ) × Sphere2) × ℝ => pp.1.1.2) := by fun_prop
    have hnn : Measurable (fun pp : ((ℝ × ℝ) × Sphere2) × ℝ => pp.1.2.1) := by fun_prop
    have hfirst := (hrad1.smul hnn).const_add vv
    have hsecond := (hrad2.smul hdir).const_add vv
    exact (hGG.comp hfirst).mul (hHH.comp hsecond)
  exact (hjoint.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).lintegral_prod_right'

/-- The weight of the variables `ρ, ψ`. -/
private noncomputable def halfWeight (rho ψ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal rho * (ENNReal.ofReal rho *
    (ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) * ENNReal.ofReal rho))

private lemma halfWeight_ne_top (rho ψ : ℝ) : halfWeight rho ψ ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

private lemma measurable_halfWeight : Measurable (fun pp : ℝ × ℝ => halfWeight pp.1 pp.2) := by
  unfold halfWeight
  fun_prop

private lemma halfWeight_eq (rho ψ : ℝ) (hrho : 0 < rho) (hψ : ψ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    halfWeight rho ψ = ENNReal.ofReal rho *
      ENNReal.ofReal (4 * (rho * Real.cos ψ * (rho * Real.sin ψ))) := by
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], hψ.2⟩
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2])
  unfold halfWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hrho.le,
    ← ENNReal.ofReal_mul hrho.le, ← ENNReal.ofReal_mul hrho.le]
  congr 1
  ring

private lemma measurable_halfPair (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) =>
      halfPair GG HH vv pp.1.1 pp.1.2 pp.2.1 pp.2.2) := by
  have hdir : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => orthoDir pp.1.1 pp.1.2) :=
    measurable_orthoDir.comp measurable_fst
  have hnn : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => pp.1.1.1) :=
    measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
  have hcos : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => Real.cos pp.2.2) := by fun_prop
  have hsin : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => Real.sin pp.2.2) := by fun_prop
  have hrho : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => pp.2.1) := by fun_prop
  have hfirst := ((hrho.mul hcos).smul ((hcos.smul hnn).add (hsin.smul hdir))).const_add vv
  have hsecond := ((hrho.mul hsin).smul ((hsin.smul hnn).sub (hcos.smul hdir))).const_add vv
  exact (hGG.comp hfirst).mul (hHH.comp hsecond)

private lemma measurable_weightPair (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG)
    (hHH : Measurable HH) (vv : Vec3) : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) =>
      halfWeight pp.2.1 pp.2.2 * halfPair GG HH vv pp.1.1 pp.1.2 pp.2.1 pp.2.2) :=
  (measurable_halfWeight.comp measurable_snd).mul (measurable_halfPair GG HH hGG hHH vv)

/-- One constant in front. -/
private lemma weight_inside (GG HH : Vec3 → ℝ≥0∞) (vv : Vec3) (nn : Sphere2) :
    (∫⁻ rho in Ioi (0 : ℝ), ENNReal.ofReal rho * (ENNReal.ofReal rho *
        ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) *
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal rho * halfPair GG HH vv nn θ rho ψ)) =
      ∫⁻ rho in Ioi (0 : ℝ), ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2),
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), halfWeight rho ψ * halfPair GG HH vv nn θ rho ψ := by
  refine lintegral_congr fun rho => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ψ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (halfWeight_ne_top rho ψ)]
  simp only [halfWeight, mul_assoc]

/-- Tonelli: the last of three variables outside. -/
private lemma lintegral_last_out {AA BB CC : Type*} [MeasurableSpace AA] [MeasurableSpace BB]
    [MeasurableSpace CC] (ma : Measure AA) (mb : Measure BB) (mc : Measure CC)
    [SFinite ma] [SFinite mb] [SFinite mc] (XX : AA → BB → CC → ℝ≥0∞)
    (hXX : Measurable fun pp : CC × (AA × BB) => XX pp.2.1 pp.2.2 pp.1) :
    (∫⁻ aa, ∫⁻ bb, ∫⁻ cc, XX aa bb cc ∂mc ∂mb ∂ma) =
      ∫⁻ cc, ∫⁻ aa, ∫⁻ bb, XX aa bb cc ∂mb ∂ma ∂mc := by
  have h1 : Measurable (fun pp : (AA × CC) × BB => XX pp.1.1 pp.2 pp.1.2) :=
    hXX.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [← lintegral_lintegral_swap (f := fun aa cc => ∫⁻ bb, XX aa bb cc ∂mb)
    h1.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun aa => ?_
  have h2 : Measurable (fun pp : BB × CC => XX aa pp.1 pp.2) :=
    hXX.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  exact lintegral_lintegral_swap h2.aemeasurable

/-- The rotation by the half angle, applied to the pair. -/
private lemma halfPair_frame (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) (rho ψ : ℝ) :
    (∫⁻ nn : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        halfPair GG HH vv nn θ rho ψ) ∂sphereArea) =
      frameInt GG HH vv (rho * Real.cos ψ) (rho * Real.sin ψ) := by
  have hfirst : Measurable (fun pp : Vec3 × Vec3 => vv + (rho * Real.cos ψ) • pp.1) := by fun_prop
  have hsecond : Measurable (fun pp : Vec3 × Vec3 => vv + (rho * Real.sin ψ) • pp.2) := by fun_prop
  exact frame_rotation (fun aa bb => GG (vv + (rho * Real.cos ψ) • aa) *
    HH (vv + (rho * Real.sin ψ) • bb)) ((hGG.comp hfirst).mul (hHH.comp hsecond)) ψ

/-- The collision integral, with the frame integral inside. -/
private lemma collision_frameInt (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) :
    (∫⁻ ww : Vec3, collSphere GG HH vv ww) =
      ∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ),
        ENNReal.ofReal (4 * (ss * rr)) * frameInt GG HH vv ss rr := by
  have hmeas := measurable_weightPair GG HH hGG hHH vv
  have hinner : ∀ nn : Sphere2, (∫⁻ rho in Ioi (0 : ℝ), ENNReal.ofReal rho * (ENNReal.ofReal rho *
        ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (4 * (Real.cos ψ * Real.sin ψ)) *
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal rho * halfPair GG HH vv nn θ rho ψ)) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ ψ in Ioo (0 : ℝ) (Real.pi / 2),
          halfWeight rho ψ * halfPair GG HH vv nn θ rho ψ := fun nn =>
    (weight_inside GG HH vv nn).trans (lintegral_last_out _ _ _
      (fun rho ψ θ => halfWeight rho ψ * halfPair GG HH vv nn θ rho ψ)
      (hmeas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  rw [collision_polar GG HH hGG hHH vv, lintegral_congr hinner,
    lintegral_swap_two sphereArea (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioo (0 : ℝ) (Real.pi / 2)))
      (fun nn θ rho ψ => halfWeight rho ψ * halfPair GG HH vv nn θ rho ψ) hmeas]
  have hfour : Measurable (fun pp : ℝ × ℝ => ENNReal.ofReal (4 * (pp.1 * pp.2))) := by fun_prop
  rw [← quarter_polar (fun ss rr => ENNReal.ofReal (4 * (ss * rr)) * frameInt GG HH vv ss rr)
    (hfour.mul (measurable_frameInt GG HH hGG hHH vv))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun rho hrho => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
  simp only [lintegral_const_mul' _ _ (halfWeight_ne_top rho ψ)]
  rw [halfPair_frame GG HH hGG hHH vv rho ψ, halfWeight_eq rho ψ hrho hψ, mul_assoc]

/-- The right side of Carleman's formula, with the frame integral inside. -/
private lemma carleman_frameInt (GG HH : Vec3 → ℝ≥0∞) (hGG : Measurable GG) (hHH : Measurable HH)
    (vv : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ss in Ioi (0 : ℝ),
        ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal (ss * rr) *
          (GG (vv + ss • ω.1) * HH (vv + rr • orthoDir ω θ))) ∂sphereArea) =
      ∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ),
        ENNReal.ofReal (ss * rr) * frameInt GG HH vv ss rr := by
  have hmeas : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (pp.2.1 * pp.2.2) *
      (GG (vv + pp.2.1 • pp.1.1.1) * HH (vv + pp.2.2 • orthoDir pp.1.1 pp.1.2))) := by
    have hdir : Measurable (fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) => orthoDir pp.1.1 pp.1.2) :=
      measurable_orthoDir.comp measurable_fst
    exact (by fun_prop : Measurable fun pp : (Sphere2 × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (pp.2.1 * pp.2.2)).mul ((hGG.comp (by fun_prop)).mul (hHH.comp (by fun_prop)))
  rw [lintegral_swap_two sphereArea (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ)))
    (fun ω θ ss rr => ENNReal.ofReal (ss * rr) *
      (GG (vv + ss • ω.1) * HH (vv + rr • orthoDir ω θ))) hmeas]
  refine lintegral_congr fun ss => lintegral_congr fun rr => ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- **Carleman's representation** of the gain term, Zhu (4.1). -/
theorem carleman_representation : ZhuCarlemanZ5 := by
  intro gg hh hgg hhh hgg0 hhh0 vv
  set GG : Vec3 → ℝ≥0∞ := fun xx => ENNReal.ofReal (gg xx) with hGG
  set HH : Vec3 → ℝ≥0∞ := fun xx => ENNReal.ofReal (hh xx) with hHH
  have hGGm : Measurable GG := hgg.ennreal_ofReal
  have hHHm : Measurable HH := hhh.ennreal_ofReal
  have hpi := Real.pi_pos
  -- the left side
  have hleft : QplusENN gg hh vv = (sphereArea univ)⁻¹ *
      ∫⁻ ww : Vec3, collSphere GG HH vv ww := by
    have htop : (sphereArea univ)⁻¹ ≠ ⊤ := by
      rw [sphereArea_univ_eq]
      exact ENNReal.inv_ne_top.mpr (by simpa using hpi)
    unfold QplusENN sphereProb collSphere
    rw [← lintegral_const_mul' _ _ htop]
    refine lintegral_congr fun ww => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine lintegral_congr fun σ => ?_
    unfold collKer
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hgg0 _)]
  -- the right side
  have hright : (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ss in Ioi (0 : ℝ),
        ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal
          (ss * gg (vv + ss • ω.1) * (rr * hh (vv + rr • orthoDir ω θ)))) ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ss in Ioi (0 : ℝ),
        ∫⁻ rr in Ioi (0 : ℝ), ENNReal.ofReal (ss * rr) *
          (GG (vv + ss • ω.1) * HH (vv + rr • orthoDir ω θ))) ∂sphereArea := by
    refine lintegral_congr fun ω => lintegral_congr fun θ => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun ss hss => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun rr hrr => ?_
    have hss' : 0 < ss := hss
    have hrr' : 0 < rr := hrr
    simp only [hGG, hHH]
    rw [← ENNReal.ofReal_mul (hgg0 _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hfour : (∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ),
        ENNReal.ofReal (4 * (ss * rr)) * frameInt GG HH vv ss rr) =
      ENNReal.ofReal 4 * ∫⁻ ss in Ioi (0 : ℝ), ∫⁻ rr in Ioi (0 : ℝ),
        ENNReal.ofReal (ss * rr) * frameInt GG HH vv ss rr := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ss => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun rr => ?_
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  rw [hleft, hright, collision_frameInt GG HH hGGm hHHm vv, carleman_frameInt GG HH hGGm hHHm vv,
    hfour, ← mul_assoc]
  congr 1
  rw [sphereArea_univ_eq, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end GasFollowsEuler
