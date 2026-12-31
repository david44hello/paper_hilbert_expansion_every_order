-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistenceAux

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# The gain term is weaker than the loss term

For `p > 6` and `‖g‖_p ≤ A` we have `⟨v⟩^p Q⁺(g, g) ≤ (1 - η) A ν_g + C A²`. The first lemmas, on integrals along rays and
over planes, are those of `BoltzmannRelaxation.Proofs.PartB_Core`, where they are private.
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma core_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

lemma core_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  have h := ang_sq v
  have ha := ang_pos v
  nlinarith [norm_nonneg v]

lemma core_power_tail (a b : ℝ) (ha : a < -1) (hb : 0 ≤ b) :
    (∫⁻ x in Ioi b, ENNReal.ofReal ((1 + x) ^ a)) =
      ENNReal.ofReal (-((1 + b) ^ (a + 1)) / (a + 1)) := by
  have hc : 0 < 1 + b := by linarith
  have hi : IntegrableOn (fun x : ℝ => x ^ a) (Ioi (1 + b)) volume :=
    integrableOn_Ioi_rpow_of_lt ha hc
  have he : (∫⁻ x in Ioi (1 + b), ENNReal.ofReal (x ^ a)) =
      ENNReal.ofReal (-((1 + b) ^ (a + 1)) / (a + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [integral_Ioi_rpow_of_lt ha hc]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (hc.le.trans (le_of_lt hx)) _
  rw [← he, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  let F := (Ioi (1 + b)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ a))
  have htr : (∫⁻ x : ℝ, F (1 + x)) = ∫⁻ x : ℝ, F x :=
    lintegral_add_left_eq_self F 1
  rw [← htr]
  apply lintegral_congr
  intro x
  unfold F
  simp only [indicator, mem_Ioi, add_lt_add_iff_left]

lemma core_int_four : Integrable (fun w : Vec3 => ang w ^ (-4 : ℝ)) := by
  let H := fun w : Vec3 => ENNReal.ofReal (ang w ^ (-4 : ℝ))
  have hH : Measurable H := by
    unfold H
    exact (core_ang_meas.pow_const _).ennreal_ofReal
  have hrad := lintegral_div_norm_eq_sphere_radial 0
    (fun w => ENNReal.ofReal ‖w‖ * H w) (by fun_prop)
  have he : (∫⁻ w : Vec3, H w) =
      ∫⁻ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          (ENNReal.ofReal ‖0 + s • ω.1‖ * H (0 + s • ω.1))) ∂sphereArea := by
    rw [← hrad]
    apply lintegral_congr_ae
    have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with w hw
    have hw' : ENNReal.ofReal ‖w‖ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hw)).ne'
    rw [zero_sub, norm_neg, mul_comm, ENNReal.mul_div_cancel_right hw'
      ENNReal.ofReal_ne_top]
  have hray : ∀ ω : Sphere2,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
        (ENNReal.ofReal ‖0 + s • ω.1‖ * H (0 + s • ω.1))) ≤
          ENNReal.ofReal 4 := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by
      simpa [Metric.mem_sphere] using ω.2
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal 4 *
          ENNReal.ofReal ((1 + s) ^ (-2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 < s := hs
        have hx : ‖0 + s • ω.1‖ = s := by
          rw [zero_add, norm_smul, hω, Real.norm_eq_abs, abs_of_pos hs', mul_one]
        have hy : 0 < ang (0 + s • ω.1) := ang_pos _
        have hy2 := ang_sq (0 + s • ω.1)
        rw [hx] at hy2
        have he4 : ang (0 + s • ω.1) ^ (-4 : ℝ) =
            ((ang (0 + s • ω.1)) ^ 4)⁻¹ := by
          rw [Real.rpow_neg hy.le]
          norm_cast
        have he2 : (1 + s) ^ (-2 : ℝ) = ((1 + s) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (by positivity : 0 ≤ 1 + s)]
          norm_cast
        unfold H
        rw [hx, ← ENNReal.ofReal_mul hs'.le, ← ENNReal.ofReal_mul hs'.le,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), he4, he2]
        apply ENNReal.ofReal_le_ofReal
        have hsq : s * (1 + s) ≤ 2 * ang (0 + s • ω.1) ^ 2 := by
          nlinarith [sq_nonneg (s - 1)]
        have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ s * (1 + s)) hsq 2
        field_simp
        nlinarith
      _ = ENNReal.ofReal 4 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          core_power_tail (-2) 0 (by norm_num) le_rfl]
        norm_num
  have hfin : (∫⁻ w : Vec3, H w) < ⊤ := by
    rw [he]
    apply lt_of_le_of_lt (lintegral_mono hray)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)
  have hm : Measurable (fun w : Vec3 => ang w ^ (-4 : ℝ)) :=
    core_ang_meas.pow_const _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  convert hfin using 1
  apply lintegral_congr
  intro w
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (ang_pos w).le _)]

lemma core_nu_envelope {q A : ℝ} (hq : 5 ≤ q) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q)) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * g w) ∧
    nu g v ≤ 2 * ang v * A * (∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have hv := ang_pos v
  have hmaj : ∀ᵐ w : Vec3 ∂volume,
      ‖v - w‖ * g w ≤ 2 * ang v * A * ang w ^ (-4 : ℝ) := by
    filter_upwards [hb] with w hw
    have hw' := ang_pos w
    have hdist : ‖v - w‖ ≤ 2 * ang v * ang w := by
      have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
      have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw'.le
      nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]
    calc
      ‖v - w‖ * g w ≤ (2 * ang v * ang w) * (A * ang w ^ (-q)) :=
        mul_le_mul hdist hw (hn w) (by positivity)
      _ = 2 * ang v * A * ang w ^ (1 + -q) := by
        rw [Real.rpow_add hw', Real.rpow_one]
        ring
      _ ≤ 2 * ang v * A * ang w ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith))
          (by positivity)
  have hi := core_int_four.const_mul (2 * ang v * A)
  have hi' : Integrable (fun w : Vec3 => ‖v - w‖ * g w) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hmaj] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
    exact hw
  refine ⟨hi', ?_⟩
  unfold nu
  rw [← integral_const_mul]
  exact integral_mono_ae hi' hi hmaj

noncomputable def core_ray (v : Vec3) (g : Vec3 → ℝ) (e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • e))

lemma core_ray_meas (v : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (core_ray v g) := by
  unfold core_ray
  exact Measurable.lintegral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun p : Vec3 × ℝ =>
      ENNReal.ofReal p.2 * ENNReal.ofReal (g (v + p.2 • p.1)))
    (by fun_prop)

lemma core_ray_dist (v : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ ω : Sphere2, core_ray v (fun w => ‖v - w‖ * g w) ω.1 ∂sphereArea) =
      ∫⁻ w : Vec3, ENNReal.ofReal (g w) := by
  unfold core_ray
  rw [← lintegral_div_norm_eq_sphere_radial v
    (fun w => ENNReal.ofReal (‖v - w‖ * g w)) (by fun_prop)]
  apply lintegral_congr_ae
  have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ v := by simp [ae_iff]
  filter_upwards [hn] with w hw
  have hne : ENNReal.ofReal ‖v - w‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_sub_pos_iff.mpr (Ne.symm hw))).ne'
  rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm,
    ENNReal.mul_div_cancel_right hne ENNReal.ofReal_ne_top]

lemma core_ray_ae_mono (v : Vec3) {g G : Vec3 → ℝ}
    (hg : Measurable g) (hG : Measurable G)
    (h : ∀ᵐ w : Vec3 ∂volume, g w ≤ G w) :
    ∀ᵐ ω : Sphere2 ∂sphereArea, core_ray v g ω.1 ≤ core_ray v G ω.1 := by
  let d := fun w : Vec3 => max (g w - G w) 0
  have hd : Measurable d := by unfold d; fun_prop
  have hz : (∫⁻ ω : Sphere2, core_ray v d ω.1 ∂sphereArea) = 0 := by
    unfold core_ray
    rw [← lintegral_div_norm_eq_sphere_radial v
      (fun w => ENNReal.ofReal (d w)) hd.ennreal_ofReal]
    calc
      _ = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [h] with w hw
        simp [d, max_eq_right (sub_nonpos.mpr hw)]
      _ = 0 := by simp
  have hae : ∀ᵐ ω : Sphere2 ∂sphereArea, core_ray v d ω.1 = 0 := by
    exact (lintegral_eq_zero_iff
      ((core_ray_meas v hd).comp measurable_subtype_coe)).mp hz
  filter_upwards [hae] with ω hω
  unfold core_ray at hω ⊢
  have hh : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal s * ENNReal.ofReal (d (v + s • ω.1)) = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hω
  apply lintegral_mono_ae
  filter_upwards [hh, ae_restrict_mem measurableSet_Ioi] with s hs hs'
  have hsp : 0 < s := hs'
  have hdz : ENNReal.ofReal (d (v + s • ω.1)) = 0 :=
    (mul_eq_zero.mp hs).resolve_left (ENNReal.ofReal_pos.mpr hsp).ne'
  have hle := ENNReal.ofReal_eq_zero.mp hdz
  have hsub : g (v + s • ω.1) - G (v + s • ω.1) ≤ 0 :=
    (le_max_left _ _).trans hle
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_nonpos.mp hsub)) _

lemma core_z5_rays (hZ5 : ZhuCarlemanZ5)
    {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgn : ∀ w, 0 ≤ g w) (hhn : ∀ w, 0 ≤ h w) (v : Vec3) :
    QplusENN g h v =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          core_ray v g ω.1 * core_ray v h (orthoDir ω θ)) ∂sphereArea := by
  rw [hZ5 g h hg hh hgn hhn v]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  let e := orthoDir ω θ
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) * core_ray v h e := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 ≤ s := le_of_lt hs
      unfold core_ray
      rw [← lintegral_const_mul _ (by fun_prop :
        Measurable (fun r : ℝ => ENNReal.ofReal r *
          ENNReal.ofReal (h (v + r • e))))]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 ≤ r := le_of_lt hr
      rw [ENNReal.ofReal_mul (mul_nonneg hs' (hgn _)),
        ENNReal.ofReal_mul hs', ENNReal.ofReal_mul hr']
    _ = core_ray v g ω.1 * core_ray v h e := by
      unfold core_ray
      apply lintegral_mul_const
      fun_prop

lemma core_QplusENN_mono_second (hZ5 : ZhuCarlemanZ5)
    {M g G : Vec3 → ℝ} (hM : Measurable M) (hg : Measurable g) (hG : Measurable G)
    (hMn : ∀ w, 0 ≤ M w) (hgn : ∀ w, 0 ≤ g w) (hGn : ∀ w, 0 ≤ G w)
    (h : ∀ᵐ w : Vec3 ∂volume, g w ≤ G w) (v : Vec3) :
    QplusENN M g v ≤ QplusENN M G v := by
  rw [core_z5_rays hZ5 hM hg hMn hgn v, core_z5_rays hZ5 hM hG hMn hGn v]
  have hm := core_ray_meas v hM
  have hg' := core_ray_meas v hg
  have hG' := core_ray_meas v hG
  rw [sphere_ortho_swap (fun a b => core_ray v M a * core_ray v g b)
      (by unfold Function.uncurry; fun_prop),
    sphere_ortho_swap (fun a b => core_ray v M a * core_ray v G b)
      (by unfold Function.uncurry; fun_prop)]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [core_ray_ae_mono v hg hG h] with ω hω
  apply lintegral_mono
  intro θ
  exact mul_le_mul_right hω _

lemma core_ofReal_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf))
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

lemma core_Qplus_le_ENN {g h : Vec3 → ℝ}
    (hg : ∀ w, 0 ≤ g w) (hh : ∀ w, 0 ≤ h w) (v : Vec3) :
    ENNReal.ofReal (Qplus g h v) ≤ QplusENN g h v := by
  unfold Qplus QplusENN
  apply le_trans (core_ofReal_integral_le _ ?_)
  · apply lintegral_mono
    intro w
    apply core_ofReal_integral_le
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hh _))
  · intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hh _))

lemma core_ang_power (q : ℝ) (v : Vec3) :
    ang v ^ (-q) = (1 + ‖v‖ ^ 2) ^ (-q / 2) := by
  rw [← ang_sq, ← Real.rpow_natCast_mul (ang_pos v).le]
  congr 1
  push_cast
  ring

lemma core_plane_power (q A : ℝ) (hq : 2 < q) (hA : 0 ≤ A)
    (v : Vec3) (ω : Sphere2) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      core_ray v (fun w => A * ang w ^ (-q)) (orthoDir ω θ)) =
      ENNReal.ofReal
        (Real.pi * (A * (2 / (q - 2)) * angR (inner ℝ v ω.1) ^ (2 - q))) := by
  let F := fun x : ℝ => ENNReal.ofReal A * ENNReal.ofReal ((1 + x) ^ (-q / 2))
  have hF : Measurable F := by unfold F; fun_prop
  have he :
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        core_ray v (fun w => A * ang w ^ (-q)) (orthoDir ω θ)) =
      ENNReal.ofReal Real.pi *
        ∫⁻ x in Ioi ((inner ℝ v ω.1) ^ 2), F x := by
    rw [← plane_radial_integral ω v F hF]
    apply lintegral_congr
    intro θ
    unfold core_ray
    apply lintegral_congr
    intro r
    unfold F
    rw [ENNReal.ofReal_mul hA, core_ang_power]
  rw [he]
  unfold F
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    core_power_tail (-q / 2) _ (by linarith) (sq_nonneg _)]
  let β := inner ℝ v ω.1
  have hp : (1 + β ^ 2) ^ (-q / 2 + 1) = angR β ^ (2 - q) := by
    rw [← angR_sq, ← Real.rpow_natCast_mul (angR_pos β).le]
    congr 1
    push_cast
    ring
  change ENNReal.ofReal Real.pi *
      (ENNReal.ofReal A * ENNReal.ofReal (-((1 + β ^ 2) ^ (-q / 2 + 1)) /
        (-q / 2 + 1))) = _
  rw [hp, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  change _ = Real.pi * (A * (2 / (q - 2)) * angR β ^ (2 - q))
  have hq' : q - 2 ≠ 0 := by linarith
  have hq'' : -q / 2 + 1 ≠ 0 := by linarith
  have hscalar : -(angR β ^ (2 - q)) / (-q / 2 + 1) =
      2 / (q - 2) * angR β ^ (2 - q) := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_div_iff hq'' hq').2
    ring
  rw [hscalar]
  ring

lemma core_ray_geometry (v : Vec3) (ω : Sphere2) (s : ℝ) :
    ang v ≤ angR (inner ℝ v ω.1) + ang (v + s • ω.1) ∧
    ang v ≤ ‖v - (v + s • ω.1)‖ + 2 * ang (v + s • ω.1) := by
  have hω : ‖ω.1‖ = 1 := by simpa [Metric.mem_sphere] using ω.2
  have he : ‖v + s • ω.1‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (s * inner ℝ v ω.1) + s ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hω, mul_one,
      Real.norm_eq_abs, sq_abs]
  have h1 := ang_sq v
  have h2 := ang_sq (v + s • ω.1)
  have h3 := angR_sq (inner ℝ v ω.1)
  have h4 := ang_pos v
  have h5 := ang_pos (v + s • ω.1)
  have h6 := angR_pos (inner ℝ v ω.1)
  constructor
  · nlinarith [sq_nonneg (s + inner ℝ v ω.1), mul_pos h5 h6]
  · have ht : ‖v‖ ≤ ‖v - (v + s • ω.1)‖ + ‖v + s • ω.1‖ := by
      simpa using norm_add_le (v - (v + s • ω.1)) (v + s • ω.1)
    linarith [core_ang_le v, norm_le_ang (v + s • ω.1),
      one_le_ang (v + s • ω.1)]

lemma core_power_geometry {q B : ℝ} (hq : 6 < q) (hB : 1 < B)
    (v : Vec3) (ω : Sphere2) (s : ℝ) :
    ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q) ≤
      B ^ q * ‖v - (v + s • ω.1)‖ ^ 2 +
      (2 * B / (B - 1)) ^ q * ang (v + s • ω.1) ^ q := by
  let a := angR (inner ℝ v ω.1)
  let b := ang v
  let c := ang (v + s • ω.1)
  let d := ‖v - (v + s • ω.1)‖
  let D := 2 * B / (B - 1)
  have ha : 1 ≤ a := one_le_angR _
  have ha' : 0 < a := angR_pos _
  have hb : 0 < b := ang_pos _
  have hc : 0 < c := ang_pos _
  have hd : 0 ≤ d := norm_nonneg _
  have hB' : 0 < B := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨hgeom1, hgeom2⟩ := core_ray_geometry v ω s
  change b ≤ a + c at hgeom1
  change b ≤ d + 2 * c at hgeom2
  change b ^ q * a ^ (2 - q) ≤ B ^ q * d ^ 2 + D ^ q * c ^ q
  by_cases hsmall : b ≤ D * c
  · have hap : a ^ (2 - q) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ha
        (show 2 - q ≤ (0 : ℝ) by linarith)
    calc
      b ^ q * a ^ (2 - q) ≤ b ^ q :=
        mul_le_of_le_one_right (by positivity) hap
      _ ≤ (D * c) ^ q := Real.rpow_le_rpow hb.le hsmall hq0
      _ = D ^ q * c ^ q := Real.mul_rpow hD.le hc.le
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hbc : 2 * B * c < b * (B - 1) := by
      have hh : D * c < b := lt_of_not_ge hsmall
      unfold D at hh
      rw [div_mul_eq_mul_div] at hh
      exact (div_lt_iff₀ (by linarith : 0 < B - 1)).mp hh
    have hba : b ≤ B * a := by
      have h := mul_le_mul_of_nonneg_left hgeom1 hB'.le
      nlinarith [mul_pos hB' hc]
    have hbd : b ≤ B * d := by
      have h := mul_le_mul_of_nonneg_left hgeom2 hB'.le
      nlinarith
    have hpow : b ^ (q - 2) ≤ (B * a) ^ (q - 2) :=
      Real.rpow_le_rpow hb.le hba (by linarith)
    have hsq : b ^ 2 ≤ (B * d) ^ 2 := pow_le_pow_left₀ hb.le hbd 2
    have he : b ^ q = b ^ (q - 2) * b ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hb]
      congr 1
      push_cast
      ring
    have heB : B ^ (q - 2) * B ^ 2 = B ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hB']
      congr 1
      push_cast
      ring
    have hea : a ^ (q - 2) * a ^ (2 - q) = 1 := by
      rw [← Real.rpow_add ha', show q - 2 + (2 - q) = 0 by ring, Real.rpow_zero]
    calc
      b ^ q * a ^ (2 - q) = (b ^ (q - 2) * b ^ 2) * a ^ (2 - q) := by rw [he]
      _ ≤ ((B * a) ^ (q - 2) * (B * d) ^ 2) * a ^ (2 - q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpow hsq (sq_nonneg _) (by positivity))
          (by positivity)
      _ = (B ^ (q - 2) * B ^ 2) * d ^ 2 *
          (a ^ (q - 2) * a ^ (2 - q)) := by
        rw [Real.mul_rpow hB'.le ha'.le, mul_pow]
        ring
      _ = B ^ q * d ^ 2 := by rw [heB, hea, mul_one]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

lemma core_ray_potential_bound (H : Vec3 → ℝ)
    (hH : Measurable H) (hn : ∀ w, 0 ≤ H w) (hi : Integrable H)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w, H w ≤ C) (v : Vec3) :
    (∫⁻ ω : Sphere2, core_ray v H ω.1 ∂sphereArea) ≤
      ENNReal.ofReal (C * (4 * Real.pi) + ∫ w, H w) := by
  let G := fun w : Vec3 => ‖v - w‖ * H w
  have hG : Measurable G := by unfold G; fun_prop
  have hpoint : ∀ ω : Sphere2,
      core_ray v H ω.1 ≤ ENNReal.ofReal C + core_ray v G ω.1 := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simpa [Metric.mem_sphere] using ω.2
    let I := (Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => ENNReal.ofReal C)
    have hI : Measurable I := measurable_const.indicator measurableSet_Ioc
    have hIc : (∫⁻ s in Ioi (0 : ℝ), I s) = ENNReal.ofReal C := by
      unfold I
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    unfold core_ray
    rw [← hIc, ← lintegral_add_left hI]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hd : ‖v - (v + s • ω.1)‖ = s := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, hω,
        Real.norm_eq_abs, abs_of_pos hs', mul_one]
    by_cases hle : s ≤ 1
    · have hmem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs', hle⟩
      have hIe : I s = ENNReal.ofReal C := indicator_of_mem hmem _
      rw [hIe]
      apply le_add_right
      rw [← ENNReal.ofReal_mul hs'.le]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_left (hn _) hle).trans (hb _))
    · apply le_add_left
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      unfold G
      rw [hd]
      exact le_mul_of_one_le_left (hn _) (le_of_not_ge hle)
  calc
    _ ≤ ∫⁻ ω : Sphere2, ENNReal.ofReal C + core_ray v G ω.1 ∂sphereArea :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (C * (4 * Real.pi) + ∫ w, H w) := by
      rw [lintegral_add_left measurable_const, lintegral_const, sphereArea_univ_eq]
      unfold G
      rw [core_ray_dist v hH, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall hn), ← ENNReal.ofReal_mul hC,
        ENNReal.ofReal_add (by positivity) (integral_nonneg hn)]

lemma core_gain_coefficient (q : ℝ) (hq : 6 < q) :
    ∃ B η : ℝ, 1 < B ∧ 0 < η ∧ η < 1 / 4 ∧
      4 / (q - 2) * B ^ q ≤ 1 - 3 * η := by
  have hq' : 0 < q - 2 := by linarith
  have hlt : 4 / (q - 2) < 1 := by
    rw [div_lt_iff₀ hq']
    linarith
  let η := (1 - 4 / (q - 2)) / 4
  have hη : 0 < η := by unfold η; linarith
  have hη' : η < 1 / 4 := by
    have hp : 0 < 4 / (q - 2) := by positivity
    unfold η
    linarith
  have hc : ContinuousAt (fun x : ℝ => 4 / (q - 2) * x ^ q) 1 := by
    fun_prop
  have hval : 4 / (q - 2) * (1 : ℝ) ^ q < 1 - 3 * η := by
    rw [Real.one_rpow, mul_one]
    unfold η
    linarith
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      4 / (q - 2) * x ^ q < 1 - 3 * η :=
    (hc.eventually (gt_mem_nhds hval)).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨B, hB, hB'⟩ := (hright.and hev).exists
  exact ⟨B, η, hB, hη, hη', hB'.le⟩

lemma core_QplusENN_swap (hZ5 : ZhuCarlemanZ5)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w) (v : Vec3) :
    QplusENN f g v = QplusENN g f v := by
  rw [core_z5_rays hZ5 hf hg hfn hgn v, core_z5_rays hZ5 hg hf hgn hfn v]
  have h1 := core_ray_meas v hf
  have h2 := core_ray_meas v hg
  rw [sphere_ortho_swap (fun a b => core_ray v f a * core_ray v g b)
    (by unfold Function.uncurry; fun_prop)]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  exact mul_comm _ _

/-! ### The gain term -/

/-- Slow partners: the part of the gain where one of the two particles is much slower than `v`. -/
lemma gain_slow {q B A : ℝ} (hq : 6 < q) (hB : 1 < B) (hA : 0 ≤ A)
    {M g : Vec3 → ℝ} (hM : Measurable M) (hg : Measurable g)
    (hMn : ∀ w, 0 ≤ M w) (hgn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q)) (v : Vec3)
    (hslow : ∀ w, ang v ≤ 2 * B / (B - 1) * ang w → M w = 0) :
    ENNReal.ofReal (ang v ^ q) * QplusENN M g v ≤
      ENNReal.ofReal (A * (2 / (q - 2) * B ^ q)) * ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * M w) := by
  let G := fun w : Vec3 => A * ang w ^ (-q)
  have hc : 0 < 2 / (q - 2) := div_pos (by norm_num) (by linarith)
  have hB0 : 0 < B := by linarith
  have hE : 0 < ang v ^ q := Real.rpow_pos_of_pos (ang_pos v) q
  have ha := core_ang_meas
  have hG : Measurable G := by unfold G; fun_prop
  have hGn : ∀ w, 0 ≤ G w := fun w => mul_nonneg hA (Real.rpow_nonneg (ang_pos w).le _)
  have hmono := core_QplusENN_mono_second carleman_holds hM hg hG hMn hgn hGn hb v
  let L := fun w : Vec3 => ‖v - w‖ * (‖v - w‖ * M w)
  have hLm : Measurable (fun w : Vec3 => ‖v - w‖ * M w) := by fun_prop
  have hdist : (∫⁻ ω : Sphere2, core_ray v L ω.1 ∂sphereArea) = ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * M w) :=
    core_ray_dist v hLm
  -- the point estimate on each ray
  have hray : ∀ ω : Sphere2, ENNReal.ofReal (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)) * core_ray v M ω.1 ≤
      ENNReal.ofReal (B ^ q) * core_ray v L ω.1 := by
    intro ω
    unfold core_ray
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := le_of_lt hs
    by_cases hcase : ang v ≤ 2 * B / (B - 1) * ang (v + s • ω.1)
    · rw [hslow _ hcase]; simp
    · have hβ := angR_pos (inner ℝ v ω.1)
      have hMw := hMn (v + s • ω.1)
      have hgeom : ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q) ≤ B ^ q * ‖v - (v + s • ω.1)‖ ^ 2 := by
        let a := angR (inner ℝ v ω.1)
        let b := ang v
        let c := ang (v + s • ω.1)
        let d := ‖v - (v + s • ω.1)‖
        have ha' : 0 < a := angR_pos _
        have hb' : 0 < b := ang_pos _
        have hc' : 0 < c := ang_pos _
        have hd : 0 ≤ d := norm_nonneg _
        obtain ⟨hgeom1, hgeom2⟩ := core_ray_geometry v ω s
        change b ≤ a + c at hgeom1
        change b ≤ d + 2 * c at hgeom2
        change b ^ q * a ^ (2 - q) ≤ B ^ q * d ^ 2
        have hbc : 2 * B * c < b * (B - 1) := by
          have hh : 2 * B / (B - 1) * c < b := lt_of_not_ge hcase
          rw [div_mul_eq_mul_div] at hh
          exact (div_lt_iff₀ (by linarith : 0 < B - 1)).mp hh
        have hba : b ≤ B * a := by
          have h := mul_le_mul_of_nonneg_left hgeom1 hB0.le
          nlinarith [mul_pos hB0 hc']
        have hbd : b ≤ B * d := by
          have h := mul_le_mul_of_nonneg_left hgeom2 hB0.le
          nlinarith
        have hpow : b ^ (q - 2) ≤ (B * a) ^ (q - 2) := Real.rpow_le_rpow hb'.le hba (by linarith)
        have hsq : b ^ 2 ≤ (B * d) ^ 2 := pow_le_pow_left₀ hb'.le hbd 2
        have he : b ^ q = b ^ (q - 2) * b ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hb']; congr 1; push_cast; ring
        have heB : B ^ (q - 2) * B ^ 2 = B ^ q := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hB0]; congr 1; push_cast; ring
        have hea : a ^ (q - 2) * a ^ (2 - q) = 1 := by
          rw [← Real.rpow_add ha', show q - 2 + (2 - q) = 0 by ring, Real.rpow_zero]
        calc
          b ^ q * a ^ (2 - q) = (b ^ (q - 2) * b ^ 2) * a ^ (2 - q) := by rw [he]
          _ ≤ ((B * a) ^ (q - 2) * (B * d) ^ 2) * a ^ (2 - q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hpow hsq (sq_nonneg _) (by positivity)) (by positivity)
          _ = (B ^ (q - 2) * B ^ 2) * d ^ 2 * (a ^ (q - 2) * a ^ (2 - q)) := by
            rw [Real.mul_rpow hB0.le ha'.le, mul_pow]; ring
          _ = B ^ q * d ^ 2 := by rw [heB, hea, mul_one]
      rw [← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (B ^ q * ‖v - (v + s • ω.1)‖ ^ 2) * (s * M (v + s • ω.1)) :=
          mul_le_mul_of_nonneg_right hgeom (mul_nonneg hs' hMw)
        _ = _ := by unfold L; ring
  have hplane : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v M ω.1 * core_ray v G (orthoDir ω θ)) =
      core_ray v M ω.1 * ENNReal.ofReal
        (Real.pi * (A * (2 / (q - 2)) * angR (inner ℝ v ω.1) ^ (2 - q))) := by
    intro ω
    have hdir : Measurable (orthoDir ω) := by unfold orthoDir; fun_prop
    have hmeas : Measurable (fun θ : ℝ => core_ray v G (orthoDir ω θ)) := (core_ray_meas v hG).comp hdir
    rw [lintegral_const_mul _ hmeas]
    exact congrArg (fun x => core_ray v M ω.1 * x) (core_plane_power q A (by linarith) hA v ω)
  have he : ENNReal.ofReal (ang v ^ q) * QplusENN M G v =
      ENNReal.ofReal (A * (2 / (q - 2))) * ∫⁻ ω : Sphere2, ENNReal.ofReal
        (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)) * core_ray v M ω.1 ∂sphereArea := by
    rw [core_z5_rays carleman_holds hM hG hMn hGn v, ← mul_assoc, ← ENNReal.ofReal_mul hE.le,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro ω
    rw [hplane ω]
    have hβ := angR_pos (inner ℝ v ω.1)
    rw [mul_comm (core_ray v M ω.1)
        (ENNReal.ofReal (Real.pi * (A * (2 / (q - 2)) * angR (inner ℝ v ω.1) ^ (2 - q)))),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ang v ^ q * (1 / Real.pi))]
    have hreal : ang v ^ q * (1 / Real.pi) *
        (Real.pi * (A * (2 / (q - 2)) * angR (inner ℝ v ω.1) ^ (2 - q))) =
        A * (2 / (q - 2)) * (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)) := by
      have hpi := Real.pi_ne_zero
      calc _ = (Real.pi * (1 / Real.pi)) * (A * (2 / (q - 2)) *
            (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q))) := by ring
        _ = _ := by rw [mul_one_div_cancel hpi, one_mul]
    rw [hreal, ENNReal.ofReal_mul (mul_nonneg hA hc.le), mul_assoc]
  calc
    _ ≤ ENNReal.ofReal (ang v ^ q) * QplusENN M G v := mul_le_mul_right hmono _
    _ = _ := he
    _ ≤ ENNReal.ofReal (A * (2 / (q - 2))) * (ENNReal.ofReal (B ^ q) *
        ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * M w)) := by
      refine mul_le_mul_right ?_ _
      rw [← hdist, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hray
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hA hc.le)]
      congr 2; ring

/-- Fast pairs: the part of the gain where both particles have at least the speed `⟨v⟩ / D`. -/
lemma gain_fast {q : ℝ} (hq : 6 < q) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∀ (g : Vec3 → ℝ) (v : Vec3), Measurable g → (∀ w, 0 ≤ g w) →
      (∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q)) → (∀ w, D * ang w < ang v → g w = 0) →
      ENNReal.ofReal (ang v ^ q) * QplusENN g g v ≤ ENNReal.ofReal (C * A ^ 2) := by
  let I₄ : ℝ := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI₄ : 0 ≤ I₄ := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hq6 : 0 < q - 6 := by linarith
  have hpi := Real.pi_pos
  refine ⟨D ^ q * (2 / (q - 6)) * (4 * Real.pi + I₄), by positivity, ?_⟩
  intro A hA g v hg hgn hb hfast
  have hv := ang_pos v
  have hE : 0 < ang v ^ q := Real.rpow_pos_of_pos hv q
  have ha := core_ang_meas
  -- the two envelopes
  let a₁ := A * (D ^ (q - 4) * ang v ^ (4 - q))
  let a₂ := A * (D ^ (4 : ℝ) * ang v ^ (-4 : ℝ))
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  let G₁ := fun w : Vec3 => a₁ * ang w ^ (-4 : ℝ)
  let G₂ := fun w : Vec3 => a₂ * ang w ^ (-(q - 4))
  have hG₁ : Measurable G₁ := by unfold G₁; fun_prop
  have hG₂ : Measurable G₂ := by unfold G₂; fun_prop
  have hG₁n : ∀ w, 0 ≤ G₁ w := fun w => mul_nonneg ha₁ (Real.rpow_nonneg (ang_pos w).le _)
  have hG₂n : ∀ w, 0 ≤ G₂ w := fun w => mul_nonneg ha₂ (Real.rpow_nonneg (ang_pos w).le _)
  have hsplit : ∀ w, ∀ r : ℝ, 0 ≤ r → ang v ≤ D * ang w →
      ang w ^ (-r) ≤ D ^ r * ang v ^ (-r) := by
    intro w r hr hw
    have hw0 := ang_pos w
    have h1 : ang v ^ r ≤ D ^ r * ang w ^ r := by
      rw [← Real.mul_rpow hD.le hw0.le]; exact Real.rpow_le_rpow hv.le hw hr
    rw [Real.rpow_neg hw0.le, Real.rpow_neg hv.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hw0 r) (Real.rpow_pos_of_pos hv r)]
    linarith
  have hb₁ : ∀ᵐ w : Vec3 ∂volume, g w ≤ G₁ w := by
    filter_upwards [hb] with w hw
    by_cases hc : D * ang w < ang v
    · rw [hfast w hc]; exact hG₁n w
    · have h1 := hsplit w (q - 4) (by linarith) (not_lt.mp hc)
      have h2 : ang w ^ (-q) = ang w ^ (-(q - 4)) * ang w ^ (-4 : ℝ) := by
        rw [← Real.rpow_add (ang_pos w)]; congr 1; ring
      refine hw.trans ?_
      rw [h2]
      have h3 : -(q - 4) = 4 - q := by ring
      calc A * (ang w ^ (-(q - 4)) * ang w ^ (-4 : ℝ))
          ≤ A * ((D ^ (q - 4) * ang v ^ (-(q - 4))) * ang w ^ (-4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (ang_pos w).le _)) hA
        _ = G₁ w := by simp only [G₁, a₁]; rw [← h3]; ring
  have hb₂ : ∀ᵐ w : Vec3 ∂volume, g w ≤ G₂ w := by
    filter_upwards [hb] with w hw
    by_cases hc : D * ang w < ang v
    · rw [hfast w hc]; exact hG₂n w
    · have h1 := hsplit w 4 (by norm_num) (not_lt.mp hc)
      have h2 : ang w ^ (-q) = ang w ^ (-4 : ℝ) * ang w ^ (-(q - 4)) := by
        rw [← Real.rpow_add (ang_pos w)]; congr 1; ring
      refine hw.trans ?_
      rw [h2]
      calc A * (ang w ^ (-4 : ℝ) * ang w ^ (-(q - 4)))
          ≤ A * ((D ^ (4 : ℝ) * ang v ^ (-4 : ℝ)) * ang w ^ (-(q - 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (ang_pos w).le _)) hA
        _ = G₂ w := by simp only [G₂, a₂]; ring
  have hmono : QplusENN g g v ≤ QplusENN G₁ G₂ v := by
    apply (core_QplusENN_mono_second carleman_holds hg hg hG₂ hgn hgn hG₂n hb₂ v).trans
    rw [core_QplusENN_swap carleman_holds hg hG₂ hgn hG₂n v, core_QplusENN_swap carleman_holds hG₁ hG₂ hG₁n hG₂n v]
    exact core_QplusENN_mono_second carleman_holds hG₂ hg hG₁ hG₂n hgn hG₁n hb₁ v
  -- the potential of the first and the plane integral of the second
  have hG₁b : ∀ w, G₁ w ≤ a₁ := fun w => by
    apply mul_le_of_le_one_right ha₁
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (show (-4 : ℝ) ≤ 0 by norm_num)
  have hG₁i : Integrable G₁ := core_int_four.const_mul a₁
  have hpot : (∫⁻ ω : Sphere2, core_ray v G₁ ω.1 ∂sphereArea) ≤ ENNReal.ofReal (a₁ * (4 * Real.pi) + ∫ w, G₁ w) :=
    core_ray_potential_bound G₁ hG₁ hG₁n hG₁i ha₁ hG₁b v
  have hG₁I : (∫ w, G₁ w) = a₁ * I₄ := integral_const_mul _ _
  let K := Real.pi * (a₂ * (2 / (q - 6)))
  have hK : 0 ≤ K := by positivity
  have hpoint : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v G₁ ω.1 * core_ray v G₂ (orthoDir ω θ)) ≤
      core_ray v G₁ ω.1 * ENNReal.ofReal K := by
    intro ω
    have hdir : Measurable (orthoDir ω) := by unfold orthoDir; fun_prop
    have hmeas : Measurable (fun θ : ℝ => core_ray v G₂ (orthoDir ω θ)) := (core_ray_meas v hG₂).comp hdir
    rw [lintegral_const_mul _ hmeas]
    apply mul_le_mul_right
    refine (core_plane_power (q - 4) a₂ (by linarith) ha₂ v ω).trans_le ?_
    apply ENNReal.ofReal_le_ofReal
    have hpow : angR (inner ℝ v ω.1) ^ (2 - (q - 4)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (one_le_angR (inner ℝ v ω.1)) (show 2 - (q - 4) ≤ (0 : ℝ) by linarith)
    rw [show q - 4 - 2 = q - 6 by ring, ← mul_assoc]
    exact mul_le_of_le_one_right hK hpow
  have hm := (core_ray_meas v hG₁).comp (measurable_subtype_coe (p := fun x : Vec3 => x ∈ Metric.sphere (0 : Vec3) 1))
  have h1 : QplusENN G₁ G₂ v ≤ ENNReal.ofReal (1 / Real.pi) *
      (ENNReal.ofReal (a₁ * (4 * Real.pi) + a₁ * I₄) * ENNReal.ofReal K) := by
    rw [core_z5_rays carleman_holds hG₁ hG₂ hG₁n hG₂n v]
    refine mul_le_mul_right ((lintegral_mono hpoint).trans ?_) _
    have h2 : (∫⁻ ω : Sphere2, core_ray v G₁ ω.1 * ENNReal.ofReal K ∂sphereArea) =
        (∫⁻ ω : Sphere2, core_ray v G₁ ω.1 ∂sphereArea) * ENNReal.ofReal K :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    rw [h2, ← hG₁I]
    exact mul_le_mul_left hpot _
  calc
    _ ≤ ENNReal.ofReal (ang v ^ q) * (ENNReal.ofReal (1 / Real.pi) *
      (ENNReal.ofReal (a₁ * (4 * Real.pi) + a₁ * I₄) * ENNReal.ofReal K)) :=
      mul_le_mul_right (hmono.trans h1) _
    _ = ENNReal.ofReal (ang v ^ q * (1 / Real.pi * ((a₁ * (4 * Real.pi) + a₁ * I₄) * K))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a₁ * (4 * Real.pi) + a₁ * I₄),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi), ← ENNReal.ofReal_mul hE.le]
    _ = _ := by
      congr 1
      have e1 : ang v ^ q * (ang v ^ (4 - q) * ang v ^ (-4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hv, ← Real.rpow_add hv, show q + (4 - q + -4) = 0 by ring, Real.rpow_zero]
      have e2 : D ^ (q - 4) * D ^ (4 : ℝ) = D ^ q := by
        rw [← Real.rpow_add hD]; congr 1; ring
      have e3 : 1 / Real.pi * Real.pi = 1 := one_div_mul_cancel hpi.ne'
      simp only [K, a₁, a₂]
      calc _ = (ang v ^ q * (ang v ^ (4 - q) * ang v ^ (-4 : ℝ))) * (D ^ (q - 4) * D ^ (4 : ℝ)) *
            (1 / Real.pi * Real.pi) * (2 / (q - 6)) * (4 * Real.pi + I₄) * A ^ 2 := by ring
        _ = _ := by rw [e1, e2, e3]; ring

lemma double_add {F₁ F₂ : Vec3 → Sphere2 → ℝ≥0∞} (h₁ : Measurable fun k : Vec3 × Sphere2 => F₁ k.1 k.2)
    (h₂ : Measurable fun k : Vec3 × Sphere2 => F₂ k.1 k.2) (F₃ : Vec3 → Sphere2 → ℝ≥0∞) :
    (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (F₁ w σ + F₂ w σ + F₃ w σ) ∂sphereProb) =
      (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F₁ w σ ∂sphereProb) + (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F₂ w σ ∂sphereProb) +
        ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F₃ w σ ∂sphereProb := by
  have hs₁ : ∀ w, Measurable (F₁ w) := fun w => by
    have h := h₁.comp (measurable_const.prodMk measurable_id : Measurable fun σ : Sphere2 => (w, σ))
    exact h
  have hs₂ : ∀ w, Measurable (F₂ w) := fun w => by
    have h := h₂.comp (measurable_const.prodMk measurable_id : Measurable fun σ : Sphere2 => (w, σ))
    exact h
  have h1 : ∀ w, (∫⁻ σ : Sphere2, (F₁ w σ + F₂ w σ + F₃ w σ) ∂sphereProb) =
      (∫⁻ σ : Sphere2, F₁ w σ ∂sphereProb) + (∫⁻ σ : Sphere2, F₂ w σ ∂sphereProb) +
        ∫⁻ σ : Sphere2, F₃ w σ ∂sphereProb := by
    intro w
    rw [lintegral_add_left (by have h := (hs₁ w).add (hs₂ w); exact h), lintegral_add_left (hs₁ w)]
  have hi₁ : Measurable (fun w => ∫⁻ σ : Sphere2, F₁ w σ ∂sphereProb) := h₁.lintegral_prod_right'
  have hi₂ : Measurable (fun w => ∫⁻ σ : Sphere2, F₂ w σ ∂sphereProb) := h₂.lintegral_prod_right'
  rw [lintegral_congr h1, lintegral_add_left (by have h := hi₁.add hi₂; exact h), lintegral_add_left hi₁]

/-- **The gain term is weaker than the loss term.** -/
theorem gain_bound {p : ℝ} (hp : 6 < p) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ A : ℝ, 0 ≤ A → ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ v : Vec3,
      QplusENN g g v < ⊤ ∧ ang v ^ p * Qplus g g v ≤ (1 - η) * A * nu g v + C * A ^ 2 := by
  obtain ⟨B, η, hB, hη, hη', hcoef⟩ := core_gain_coefficient p hp
  have hB0 : 0 < B := by linarith
  let D := 2 * B / (B - 1)
  have hD : 0 < D := div_pos (by positivity) (by linarith)
  obtain ⟨C, hC, hfast⟩ := gain_fast hp hD
  refine ⟨η, ⟨hη, by linarith⟩, C + 1, by linarith, ?_⟩
  intro A hA g hg v
  have ha := core_ang_meas
  have hgm := hg.meas
  have hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [ae_le_essSup (μ := volume) (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g w|))] with w hw
    have h1 := (ENNReal.ofReal_le_ofReal_iff hA).mp (hw.trans hg.bound)
    rw [abs_of_nonneg (hg.nonneg w)] at h1
    rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p), mul_comm]
    exact h1
  have hSm : MeasurableSet {w : Vec3 | D * ang w < ang v} := measurableSet_lt (ha.const_mul D) measurable_const
  let g₁ : Vec3 → ℝ := {w : Vec3 | D * ang w < ang v}.indicator g
  let g₂ : Vec3 → ℝ := {w : Vec3 | D * ang w < ang v}ᶜ.indicator g
  have hg₁m : Measurable g₁ := hgm.indicator hSm
  have hg₂m : Measurable g₂ := hgm.indicator hSm.compl
  have hg₁n : ∀ w, 0 ≤ g₁ w := fun w => indicator_nonneg (fun _ _ => hg.nonneg _) w
  have hg₂n : ∀ w, 0 ≤ g₂ w := fun w => indicator_nonneg (fun _ _ => hg.nonneg _) w
  have hg₁g : ∀ w, g₁ w ≤ g w := fun w => indicator_le_self' (fun _ _ => hg.nonneg _) w
  have hg₂g : ∀ w, g₂ w ≤ g w := fun w => indicator_le_self' (fun _ _ => hg.nonneg _) w
  have hsum : ∀ w, g w = g₁ w + g₂ w := fun w => by
    simp only [g₁, g₂]
    exact (congrFun (indicator_self_add_compl {w : Vec3 | D * ang w < ang v} g) w).symm
  have hsplit : QplusENN g g v ≤ QplusENN g₁ g v + QplusENN g g₁ v + QplusENN g₂ g₂ v := by
    have hvm : Measurable (fun k : Vec3 × Sphere2 => vPost v k.1 k.2.1) := by unfold vPost; fun_prop
    have hwm : Measurable (fun k : Vec3 × Sphere2 => wPost v k.1 k.2.1) := by unfold wPost; fun_prop
    have hker : ∀ {a b : Vec3 → ℝ}, Measurable a → Measurable b → Measurable (fun k : Vec3 × Sphere2 =>
        ENNReal.ofReal (‖v - k.1‖ * (a (vPost v k.1 k.2.1) * b (wPost v k.1 k.2.1)))) := by
      intro a b ha hb
      have h1 := ha.comp hvm
      have h2 := hb.comp hwm
      have h3 : Measurable (fun k : Vec3 × Sphere2 => ‖v - k.1‖) := by fun_prop
      have h4 := (h3.mul (h1.mul h2)).ennreal_ofReal
      exact h4
    unfold QplusENN
    refine le_trans ?_ (double_add (hker hg₁m hgm) (hker hgm hg₁m)
      (fun w σ => ENNReal.ofReal (‖v - w‖ * (g₂ (vPost v w σ.1) * g₂ (wPost v w σ.1))))).le
    refine lintegral_mono fun w => lintegral_mono fun σ => ?_
    have hn := norm_nonneg (v - w)
    have p1 := hg₁n (vPost v w σ.1)
    have p2 := hg₁n (wPost v w σ.1)
    have p3 := hg₂n (vPost v w σ.1)
    have p4 := hg₂n (wPost v w σ.1)
    have p5 := hg.nonneg (vPost v w σ.1)
    have p6 := hg.nonneg (wPost v w σ.1)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hn
    rw [hsum (vPost v w σ.1), hsum (wPost v w σ.1)]
    nlinarith [mul_nonneg p1 p2]
  have hνi : Integrable (fun w => ‖v - w‖ * g w) := (core_nu_envelope (by linarith) hA hgm hg.nonneg hb v).1
  have hν : 0 ≤ nu g v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg.nonneg w)
  have hE : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  have hq2 : 0 < p - 2 := by linarith
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB0 p
  have hslow₁ : ENNReal.ofReal (ang v ^ p) * QplusENN g₁ g v ≤
      ENNReal.ofReal (A * (2 / (p - 2) * B ^ p) * nu g v) := by
    refine (gain_slow hp hB hA hg₁m hgm hg₁n hg.nonneg hb v fun w hw => ?_).trans ?_
    · exact indicator_of_notMem (not_lt.mpr hw) g
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * (2 / (p - 2) * B ^ p))]
      refine mul_le_mul_right ?_ _
      unfold nu
      rw [ofReal_integral_eq_lintegral_ofReal hνi
        (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hg.nonneg w))]
      exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg₁g w) (norm_nonneg _))
  have hfast₂ : ENNReal.ofReal (ang v ^ p) * QplusENN g₂ g₂ v ≤ ENNReal.ofReal (C * A ^ 2) := by
    refine hfast A hA g₂ v hg₂m hg₂n ?_ fun w hw => ?_
    · filter_upwards [hb] with w hw
      exact (hg₂g w).trans hw
    · exact indicator_of_notMem (fun h : w ∈ {w : Vec3 | D * ang w < ang v}ᶜ => h hw) g
  have hR : 0 ≤ (1 - η) * A * nu g v + (C + 1) * A ^ 2 := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  have htotal : ENNReal.ofReal (ang v ^ p) * QplusENN g g v ≤
      ENNReal.ofReal ((1 - η) * A * nu g v + (C + 1) * A ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (ang v ^ p) * (QplusENN g₁ g v + QplusENN g g₁ v + QplusENN g₂ g₂ v) :=
        mul_le_mul_right hsplit _
      _ ≤ ENNReal.ofReal (A * (2 / (p - 2) * B ^ p) * nu g v) +
          ENNReal.ofReal (A * (2 / (p - 2) * B ^ p) * nu g v) + ENNReal.ofReal (C * A ^ 2) := by
        rw [mul_add, mul_add, QplusENN_symm g₁ g v]
        gcongr
      _ = ENNReal.ofReal (A * (4 / (p - 2) * B ^ p) * nu g v + C * A ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA hν)
        nlinarith [mul_nonneg hA hν, sq_nonneg A]
  constructor
  · by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hE).ne'] at htotal
    exact absurd htotal (not_le.mpr ENNReal.ofReal_lt_top)
  · apply (ENNReal.ofReal_le_ofReal_iff hR).mp
    rw [ENNReal.ofReal_mul hE.le]
    exact (mul_le_mul_right (core_Qplus_le_ENN hg.nonneg hg.nonneg v) _).trans htotal

end GasFollowsEuler.LocalAux
