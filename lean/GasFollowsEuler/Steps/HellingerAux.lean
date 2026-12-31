-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_NearBase

public import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# Auxiliary lemmas for Lemma 3.4

The quadratic form of the linearized collision operator as an integral over all collisions, bounds for the collision
frequency of a Maxwellian, bounds for the density, the mean velocity and the temperature, and the change of the entropy
production under translations and dilations of the velocity.
-/

namespace GasFollowsEuler.HellingerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

/-! ### The quadratic form of the linearized operator -/

private def GradAdmissible (M g : Vec3 → ℝ) : Prop :=
  Measurable g ∧ Integrable (fun v => nu M v * g v ^ 2 / M v)

/-- `|v - w| M M_* (Δ(g / M))² / 4`. -/
noncomputable def gradDefect (M g : Vec3 → ℝ)
    (z : (Vec3 × Vec3) × Sphere2) : ℝ :=
  let v := z.1.1
  let w := z.1.2
  let r := fun x => g x / M x
  ‖v - w‖ * M v * M w *
    (r (vPost v w z.2.1) + r (wPost v w z.2.1) - (r v + r w)) ^ 2 / 4

set_option maxHeartbeats 1000000 in
private lemma grad_nu_lower
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMc : Continuous M)
    (hi : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * M w)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ nu M v := by
  let f : Vec3 → ℝ := fun w => max (‖w‖ - 1) 0 * M w
  let g : Vec3 → ℝ := fun w => max (1 - ‖w‖) 0 * M w
  have hfc : Continuous f := by
    unfold f
    fun_prop
  have hgc : Continuous g := by
    unfold g
    fun_prop
  have hf0 (w : Vec3) : 0 ≤ f w :=
    mul_nonneg (le_max_right _ _) (hM w).le
  have hg0 (w : Vec3) : 0 ≤ g w :=
    mul_nonneg (le_max_right _ _) (hM w).le
  have hf (v : Vec3) (hv : ‖v‖ ≤ 1) (w : Vec3) :
      f w ≤ ‖v - w‖ * M w := by
    apply mul_le_mul_of_nonneg_right _ (hM w).le
    apply max_le _ (norm_nonneg _)
    have ht : ‖w‖ ≤ ‖v - w‖ + ‖v‖ := by
      simpa only [sub_add_cancel, norm_sub_rev w v] using norm_add_le (w - v) v
    linarith
  have hg (v : Vec3) (hv : 1 ≤ ‖v‖) (w : Vec3) :
      g w ≤ ‖v - w‖ * M w := by
    apply mul_le_mul_of_nonneg_right _ (hM w).le
    apply max_le _ (norm_nonneg _)
    have ht : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - w) w
    linarith
  have hfi : Integrable f := by
    apply (hi 0).mono' hfc.measurable.aestronglyMeasurable
    filter_upwards with w
    change ‖f w‖ ≤ ‖(0 : Vec3) - w‖ * M w
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 w)]
    exact hf 0 (by simp) w
  have hgi : Integrable g := by
    apply (hi (stdBasis 0)).mono' hgc.measurable.aestronglyMeasurable
    filter_upwards with w
    change ‖g w‖ ≤ ‖stdBasis 0 - w‖ * M w
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 w)]
    exact hg (stdBasis 0) (stdBasis_norm 0).ge w
  have hfp : 0 < ∫ w, f w := by
    rw [integral_pos_iff_support_of_nonneg hf0 hfi]
    have ho : IsOpen (Function.support f) :=
      isOpen_ne_fun hfc continuous_const
    apply ho.measure_pos volume
    refine ⟨(2 : ℝ) • stdBasis 0, ?_⟩
    change f ((2 : ℝ) • stdBasis 0) ≠ 0
    apply ne_of_gt
    unfold f
    apply mul_pos _ (hM _)
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [norm_smul, stdBasis_norm, Real.norm_eq_abs]
    norm_num
  have hgp : 0 < ∫ w, g w := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgi]
    have ho : IsOpen (Function.support g) :=
      isOpen_ne_fun hgc continuous_const
    apply ho.measure_pos volume
    refine ⟨0, ?_⟩
    change g 0 ≠ 0
    apply ne_of_gt
    unfold g
    apply mul_pos _ (hM _)
    norm_num
  refine ⟨min (∫ w, f w) (∫ w, g w), lt_min hfp hgp, ?_⟩
  intro v
  rcases le_total ‖v‖ 1 with hv | hv
  · exact (min_le_left _ _).trans (integral_mono hfi (hi v) (hf v hv))
  · exact (min_le_right _ _).trans (integral_mono hgi (hi v) (hg v hv))

private abbrev GradZ := (Vec3 × Vec3) × Sphere2

private abbrev GradX := (Vec3 × Vec3) × (Vec3 × Vec3)

private noncomputable abbrev gradμ : Measure GradZ :=
  (volume.prod volume).prod sphereProb

private noncomputable def gradConfig (z : GradZ) : GradX :=
  (z.1, vPost z.1.1 z.1.2 z.2.1, wPost z.1.1 z.1.2 z.2.1)

private def gradSwap (x : GradX) : GradX :=
  ((x.1.2, x.1.1), x.2)

private noncomputable def gradWt (M : Vec3 → ℝ) (z : GradZ) : ℝ :=
  ‖z.1.1 - z.1.2‖ * (M z.1.1 * M z.1.2)

private noncomputable def gradObs (M : Vec3 → ℝ) (F : GradX → ℝ)
    (z : GradZ) : ℝ :=
  gradWt M z * F (gradConfig z)

private def GradPreserves (M : Vec3 → ℝ) (e : GradX → GradX) : Prop :=
  ∀ F : GradX → ℝ≥0∞, Measurable F →
    (∫⁻ z, ENNReal.ofReal (gradWt M z) * F (gradConfig z) ∂gradμ) =
      ∫⁻ z, ENNReal.ofReal (gradWt M z) * F (e (gradConfig z)) ∂gradμ

private lemma gradConfig_meas : Measurable gradConfig := by
  unfold gradConfig vPost wPost
  fun_prop

private lemma gradSwap_meas : Measurable gradSwap := by
  unfold gradSwap
  fun_prop

private lemma gradWt_meas (M : Vec3 → ℝ) (hM : Measurable M) :
    Measurable (gradWt M) := by
  unfold gradWt
  fun_prop

private lemma gradObs_meas (M : Vec3 → ℝ) (hM : Measurable M)
    (F : GradX → ℝ) (hF : Measurable F) :
    Measurable (gradObs M F) :=
  (gradWt_meas M hM).mul (hF.comp gradConfig_meas)

private lemma grad_triple_lintegral (f : GradZ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂gradμ) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, f ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 =>
      ∫⁻ σ : Sphere2, f (p, σ) ∂sphereProb) :=
    hf.lintegral_prod_right'
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

private lemma grad_triple_lintegral_rev (f : GradZ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂gradμ) =
      ∫⁻ w : Vec3, ∫⁻ v : Vec3, ∫⁻ σ : Sphere2, f ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 =>
      ∫⁻ σ : Sphere2, f (p, σ) ∂sphereProb) :=
    hf.lintegral_prod_right'
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod_symm _ hm.aemeasurable

set_option maxHeartbeats 1200000 in
private lemma grad_preserves_swap (M : Vec3 → ℝ) (hM : Measurable M) :
    GradPreserves M gradSwap := by
  intro F hF
  have h₁ : Measurable (fun z : GradZ => ENNReal.ofReal (gradWt M z) * F (gradConfig z)) :=
    (gradWt_meas M hM).ennreal_ofReal.mul (hF.comp gradConfig_meas)
  have h₂ : Measurable (fun z : GradZ =>
      ENNReal.ofReal (gradWt M z) * F (gradSwap (gradConfig z))) :=
    (gradWt_meas M hM).ennreal_ofReal.mul
      (hF.comp (gradSwap_meas.comp gradConfig_meas))
  rw [grad_triple_lintegral _ h₁, grad_triple_lintegral_rev _ h₂]
  apply lintegral_congr_ae
  filter_upwards with v
  apply lintegral_congr_ae
  filter_upwards with w
  apply lintegral_congr_ae
  filter_upwards with σ
  simp only [gradWt, gradConfig, gradSwap, vPost, wPost,
    norm_sub_rev w v, add_comm w v, mul_comm (M w) (M v)]

set_option maxHeartbeats 1800000 in
private lemma grad_preserves_exchange
    (m0 temp : ℝ) (u : Vec3) :
    GradPreserves (maxwellian m0 u temp) Prod.swap := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := by
    unfold M maxwellian
    fun_prop
  intro F hF
  let G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w a b =>
    ENNReal.ofReal (M v * M w) * F ((v, w), (a, b))
  have hG : Measurable (fun p : GradX =>
      G p.1.1 p.1.2 p.2.1 p.2.2) := by
    unfold G
    fun_prop
  have h₁ : Measurable (fun z : GradZ => ENNReal.ofReal (gradWt M z) * F (gradConfig z)) :=
    (gradWt_meas M hM).ennreal_ofReal.mul (hF.comp gradConfig_meas)
  have h₂ : Measurable (fun z : GradZ =>
      ENNReal.ofReal (gradWt M z) * F (Prod.swap (gradConfig z))) :=
    (gradWt_meas M hM).ennreal_ofReal.mul
      (hF.comp (measurable_swap.comp gradConfig_meas))
  rw [grad_triple_lintegral _ h₁, grad_triple_lintegral _ h₂]
  refine Eq.trans ?_ ((collision_exchange_lintegral G hG).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards with v
    apply lintegral_congr_ae
    filter_upwards with w
    apply lintegral_congr_ae
    filter_upwards with σ
    simp only [gradWt, gradConfig, G, ENNReal.ofReal_mul (norm_nonneg _),
      mul_assoc]
  · apply lintegral_congr_ae
    filter_upwards with v
    apply lintegral_congr_ae
    filter_upwards with w
    apply lintegral_congr_ae
    filter_upwards with σ
    have hp : M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w :=
      maxwellian_mul_post m0 temp u v w σ
    simp only [G, hp, gradWt, gradConfig, Prod.swap,
      ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

set_option maxHeartbeats 1800000 in
private lemma grad_obs_transform
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (e : GradX → GradX) (hem : Measurable e) (he : GradPreserves M e)
    (F : GradX → ℝ) (hF : Measurable F)
    (hi : Integrable (gradObs M F) gradμ) :
    Integrable (gradObs M (fun x => F (e x))) gradμ ∧
      (∫ z, gradObs M (fun x => F (e x)) z ∂gradμ) =
        ∫ z, gradObs M F z ∂gradμ := by
  have hw (z : GradZ) : 0 ≤ gradWt M z :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (hM _).le (hM _).le)
  have hpart (p : ℝ → ℝ) (hp : Measurable p)
      (hmul : ∀ a b : ℝ, 0 ≤ a → p (a * b) = a * p b) :
      (∫⁻ z, ENNReal.ofReal (p (gradObs M F z)) ∂gradμ) =
        ∫⁻ z, ENNReal.ofReal (p (gradObs M (fun x => F (e x)) z)) ∂gradμ := by
    have ht := he (fun x => ENNReal.ofReal (p (F x)))
      (hp.comp hF).ennreal_ofReal
    refine Eq.trans ?_ (ht.trans ?_)
    · apply lintegral_congr_ae
      filter_upwards with z
      unfold gradObs
      rw [hmul _ _ (hw z), ENNReal.ofReal_mul (hw z)]
    · apply lintegral_congr_ae
      filter_upwards with z
      unfold gradObs
      rw [hmul _ _ (hw z), ENNReal.ofReal_mul (hw z)]
  have hab := hpart (fun x => |x|) (by fun_prop)
    (by
      intro a b ha
      rw [abs_mul, abs_of_nonneg ha])
  have hj : Integrable (gradObs M (fun x => F (e x))) gradμ := by
    refine ⟨(gradObs_meas M hMm _ (hF.comp hem)).aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖gradObs M (fun x => F (e x)) z‖ₑ ∂gradμ) < ⊤
    have hfin : (∫⁻ z, ‖gradObs M F z‖ₑ ∂gradμ) < ⊤ :=
      hi.hasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs] at hfin ⊢
    exact hab ▸ hfin
  have hp := hpart (fun x => x) measurable_id (fun _ _ _ => rfl)
  have hn := hpart (fun x => -x) measurable_id.neg
    (fun a b _ => (mul_neg a b).symm)
  refine ⟨hj, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hp, hn]

private lemma grad_obs_double
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (e : GradX → GradX) (hem : Measurable e) (he : GradPreserves M e)
    (F : GradX → ℝ) (hF : Measurable F)
    (hi : Integrable (gradObs M F) gradμ) :
    Integrable (gradObs M (fun x => F x + F (e x))) gradμ ∧
      (∫ z, gradObs M (fun x => F x + F (e x)) z ∂gradμ) =
        2 * ∫ z, gradObs M F z ∂gradμ := by
  obtain ⟨hj, heq⟩ := grad_obs_transform M hM hMm e hem he F hF hi
  have hadd : gradObs M (fun x => F x + F (e x)) =
      fun z => gradObs M F z + gradObs M (fun x => F (e x)) z := by
    funext z
    exact mul_add _ _ _
  rw [hadd]
  exact ⟨hi.add hj, by rw [integral_add hi hj, heq, two_mul]⟩

private noncomputable def gradMarginal (f : GradZ → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2, f ((v, w), σ) ∂sphereProb

private lemma grad_marginal_integral (f : GradZ → ℝ)
    (hi : Integrable f gradμ) :
    Integrable (gradMarginal f) ∧
      (∫ v, gradMarginal f v) = ∫ z, f z ∂gradμ := by
  have hj : Integrable (fun p : Vec3 × Vec3 =>
      ∫ σ : Sphere2, f (p, σ) ∂sphereProb) (volume.prod volume) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  constructor
  · unfold gradMarginal
    first
    | exact hj.integral_prod_left
    | exact hj.integral_prod_right
  · unfold gradMarginal
    rw [integral_prod _ hi, integral_prod _ hj]

set_option maxHeartbeats 1600000 in
private lemma grad_square_integrable
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hg : GradAdmissible M g)
    (hν : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * M w)) :
    Integrable (gradObs M (fun x => (g x.1.1 / M x.1.1) ^ 2)) gradμ := by
  let a : Vec3 × Vec3 → ℝ := fun p =>
    ‖p.1 - p.2‖ * M p.2 * (g p.1 ^ 2 / M p.1)
  have hgm := hg.1
  have ham : Measurable a := by
    unfold a
    fun_prop
  have ha0 (v w : Vec3) : 0 ≤ a (v, w) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hM w).le)
      (div_nonneg (sq_nonneg _) (hM v).le)
  have ha : Integrable a (volume.prod volume) := by
    refine (integrable_prod_iff ham.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun v => (hν v).mul_const (g v ^ 2 / M v)
    · have he (v : Vec3) :
          (∫ w : Vec3, ‖a (v, w)‖) = nu M v * g v ^ 2 / M v := by
        have hn (w : Vec3) : ‖a (v, w)‖ = a (v, w) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (ha0 v w)]
        simp_rw [hn]
        dsimp only [a, nu]
        rw [integral_mul_const, mul_div_assoc]
      simp_rw [he]
      exact hg.2
  have hai : Integrable (fun z : GradZ => a z.1) gradμ := by
    refine (integrable_prod_iff
      (ham.comp measurable_fst).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun p =>
        (integrable_const (a p) : Integrable (fun _ : Sphere2 => a p) sphereProb)
    · simpa using ha.norm
  refine hai.congr ?_
  filter_upwards with z
  rcases z with ⟨⟨v, w⟩, σ⟩
  change ‖v - w‖ * M w * (g v ^ 2 / M v) =
    ‖v - w‖ * (M v * M w) * (g v / M v) ^ 2
  have hv := (hM v).ne'
  field_simp
  <;> ring

private lemma grad_cross_integrable
    (M : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (a b : GradX → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (gradObs M (fun x => a x ^ 2)) gradμ)
    (hj : Integrable (gradObs M (fun x => b x ^ 2)) gradμ) :
    Integrable (gradObs M (fun x => a x * b x)) gradμ := by
  apply (hi.add hj).mono'
    (gradObs_meas M hMm _ (ha.mul hb)).aestronglyMeasurable
  filter_upwards with z
  have hw : 0 ≤ gradWt M z :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (hM _).le (hM _).le)
  change ‖gradWt M z * (a (gradConfig z) * b (gradConfig z))‖ ≤
    gradWt M z * a (gradConfig z) ^ 2 + gradWt M z * b (gradConfig z) ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (a (gradConfig z) + b (gradConfig z)),
      sq_nonneg (a (gradConfig z) - b (gradConfig z)),
      sq_nonneg (a (gradConfig z)), sq_nonneg (b (gradConfig z))]

set_option maxHeartbeats 2400000 in
private lemma grad_symmetrize
    (M g : Vec3 → ℝ) (hM : ∀ v, 0 < M v) (hMm : Measurable M)
    (hgm : Measurable g)
    (hex : GradPreserves M Prod.swap)
    (hi : Integrable (gradObs M (fun x =>
      (g x.1.1 / M x.1.1) *
        (g x.1.1 / M x.1.1 + g x.1.2 / M x.1.2 -
          2 * (g x.2.2 / M x.2.2)))) gradμ) :
    Integrable (gradDefect M g) gradμ ∧
      (∫ z, gradDefect M g z ∂gradμ) =
        ∫ z, gradObs M (fun x =>
          (g x.1.1 / M x.1.1) *
            (g x.1.1 / M x.1.1 + g x.1.2 / M x.1.2 -
              2 * (g x.2.2 / M x.2.2))) z ∂gradμ := by
  let r := fun v => g v / M v
  let U : GradX → ℝ := fun x => r x.1.1 *
    (r x.1.1 + r x.1.2 - 2 * r x.2.2)
  let V : GradX → ℝ := fun x => U x + U (gradSwap x)
  let W : GradX → ℝ := fun x => V x.swap
  let X : GradX → ℝ := fun x => W x + W (gradSwap x)
  let Y : GradX → ℝ := fun x => X x + X x.swap
  have hr : Measurable r := hgm.div hMm
  have hU : Measurable U := by
    unfold U
    fun_prop
  have hV : Measurable V := hU.add (hU.comp gradSwap_meas)
  have hW : Measurable W := hV.comp measurable_swap
  have hX : Measurable X := hW.add (hW.comp gradSwap_meas)
  have hsw := grad_preserves_swap M hMm
  obtain ⟨hiV, heV⟩ := grad_obs_double M hM hMm gradSwap
    gradSwap_meas hsw U hU hi
  obtain ⟨hiW, heW⟩ := grad_obs_transform M hM hMm Prod.swap
    measurable_swap hex V hV hiV
  obtain ⟨hiX, heX⟩ := grad_obs_double M hM hMm gradSwap
    gradSwap_meas hsw W hW hiW
  obtain ⟨hiY, heY⟩ := grad_obs_double M hM hMm Prod.swap
    measurable_swap hex X hX hiX
  have hpoly (x : GradX) :
      Y x = 2 * (r x.2.1 + r x.2.2 - (r x.1.1 + r x.1.2)) ^ 2 := by
    simp only [Y, X, W, V, U, gradSwap, Prod.swap]
    ring
  have heq : gradDefect M g = fun z => (1 / 8 : ℝ) * gradObs M Y z := by
    funext z
    unfold gradObs
    rw [hpoly]
    simp only [gradDefect, gradWt, gradConfig, r]
    ring
  rw [heq]
  refine ⟨hiY.const_mul _, ?_⟩
  change (∫ z, (1 / 8 : ℝ) * gradObs M Y z ∂gradμ) =
    ∫ z, gradObs M U z ∂gradμ
  change (∫ z, gradObs M Y z ∂gradμ) =
    2 * ∫ z, gradObs M X z ∂gradμ at heY
  change (∫ z, gradObs M X z ∂gradμ) =
    2 * ∫ z, gradObs M W z ∂gradμ at heX
  change (∫ z, gradObs M W z ∂gradμ) =
    ∫ z, gradObs M V z ∂gradμ at heW
  change (∫ z, gradObs M V z ∂gradμ) =
    2 * ∫ z, gradObs M U z ∂gradμ at heV
  rw [integral_const_mul, heY, heX, heW, heV]
  ring

set_option maxHeartbeats 1600000 in
private lemma grad_collision_identity
    (m0 temp : ℝ) (u : Vec3) (hm0 : 0 < m0) (htemp : 0 < temp)
    (g : Vec3 → ℝ) (hg : GradAdmissible (maxwellian m0 u temp) g)
    (hν : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * maxwellian m0 u temp w)) :
    let M := maxwellian m0 u temp
    Integrable (gradDefect M g) ((volume.prod volume).prod sphereProb) ∧
      Integrable (fun v => linOpL M g v * g v / M v) ∧
      -(∫ v, linOpL M g v * g v / M v) =
        ∫ z, gradDefect M g z ∂((volume.prod volume).prod sphereProb) := by
  intro M
  have hM (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by
    unfold M maxwellian
    fun_prop
  let r := fun v => g v / M v
  let a : GradX → ℝ := fun x => r x.1.1
  let b : GradX → ℝ := fun x => r x.1.2
  let c : GradX → ℝ := fun x => r x.2.2
  let A := gradObs M (fun x => a x ^ 2)
  let B := gradObs M (fun x => a x * b x)
  let C := gradObs M (fun x => a x * c x)
  let U : GradX → ℝ := fun x => a x * (a x + b x - 2 * c x)
  have hr : Measurable r := hg.1.div hMm
  have ha : Measurable a := hr.comp measurable_fst.fst
  have hb : Measurable b := hr.comp measurable_fst.snd
  have hc : Measurable c := hr.comp measurable_snd.snd
  have hex : GradPreserves M Prod.swap :=
    grad_preserves_exchange m0 temp u
  have hsw := grad_preserves_swap M hMm
  have hAi : Integrable A gradμ :=
    grad_square_integrable M g hM hMm hg hν
  have hbi : Integrable (gradObs M (fun x => b x ^ 2)) gradμ :=
    (grad_obs_transform M hM hMm gradSwap gradSwap_meas hsw
      (fun x => a x ^ 2) (ha.pow_const 2) hAi).1
  have hci : Integrable (gradObs M (fun x => c x ^ 2)) gradμ :=
    (grad_obs_transform M hM hMm Prod.swap measurable_swap hex
      (fun x => b x ^ 2) (hb.pow_const 2) hbi).1
  have hBi : Integrable B gradμ :=
    grad_cross_integrable M hM hMm a b ha hb hAi hbi
  have hCi : Integrable C gradμ :=
    grad_cross_integrable M hM hMm a c ha hc hAi hci
  have hU : gradObs M U = fun z => A z + B z - 2 * C z := by
    funext z
    unfold A B C gradObs U
    ring
  have hUi : Integrable (gradObs M U) gradμ := by
    rw [hU]
    exact (hAi.add hBi).sub (hCi.const_mul 2)
  obtain ⟨hiD, heD⟩ := grad_symmetrize M g hM hMm hg.1 hex hUi
  change (∫ z, gradDefect M g z ∂gradμ) =
    ∫ z, gradObs M U z ∂gradμ at heD
  obtain ⟨hiA, heA⟩ := grad_marginal_integral A hAi
  obtain ⟨hiB, heB⟩ := grad_marginal_integral B hBi
  obtain ⟨hiC, heC⟩ := grad_marginal_integral C hCi
  have hA (v : Vec3) : gradMarginal A v = nu M v * g v ^ 2 / M v := by
    have he (w : Vec3) (σ : Sphere2) :
        A ((v, w), σ) = ‖v - w‖ * M w * (g v ^ 2 / M v) := by
      change ‖v - w‖ * (M v * M w) * (g v / M v) ^ 2 = _
      have hv := (hM v).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp [nu, integral_mul_const, mul_div_assoc]
  have hB (v : Vec3) : gradMarginal B v = nu g v * g v := by
    have he (w : Vec3) (σ : Sphere2) :
        B ((v, w), σ) = ‖v - w‖ * g w * g v := by
      change ‖v - w‖ * (M v * M w) * (g v / M v * (g w / M w)) = _
      have hv := (hM v).ne'
      have hw := (hM w).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp [nu, integral_mul_const]
  have hC (v : Vec3) : gradMarginal C v = Qplus M g v * (g v / M v) := by
    have he (w : Vec3) (σ : Sphere2) :
        C ((v, w), σ) =
          ‖v - w‖ * (M (vPost v w σ.1) * g (wPost v w σ.1)) *
            (g v / M v) := by
      change ‖v - w‖ * (M v * M w) *
        (g v / M v * (g (wPost v w σ.1) / M (wPost v w σ.1))) = _
      have hp : M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w :=
        maxwellian_mul_post m0 temp u v w σ
      rw [← hp]
      have hv := (hM v).ne'
      have hw := (hM (wPost v w σ.1)).ne'
      field_simp
      <;> ring
    unfold gradMarginal
    simp_rw [he]
    simp only [Qplus, integral_mul_const]
  have hL : (fun v => linOpL M g v * g v / M v) =
      fun v => -(gradMarginal A v + gradMarginal B v - 2 * gradMarginal C v) := by
    funext v
    rw [hA, hB, hC, linOpL, linOpK]
    have hv := (hM v).ne'
    field_simp
    <;> ring
  have hiAB : Integrable (fun v => gradMarginal A v + gradMarginal B v) :=
    hiA.add hiB
  have hi2C : Integrable (fun v => 2 * gradMarginal C v) := hiC.const_mul 2
  have hAB : Integrable (fun z => A z + B z) gradμ := hAi.add hBi
  have h2C : Integrable (fun z => 2 * C z) gradμ := hCi.const_mul 2
  refine ⟨hiD, ?_, ?_⟩
  · rw [hL]
    exact (hiAB.sub hi2C).neg
  · rw [hL, integral_neg, neg_neg, integral_sub hiAB hi2C,
      integral_add hiA hiB, integral_const_mul, heA, heB, heC,
      heD, hU, integral_sub hAB h2C, integral_add hAi hBi,
      integral_const_mul]

/-! ### The density, the mean velocity and the temperature are bounded -/

/-- `|h| ≤ K ⟨v⟩^{-p}` almost everywhere. -/
structure PBd (p K : ℝ) (h : Vec3 → ℝ) : Prop where
  meas : Measurable h
  bd : ∀ᵐ v : Vec3 ∂volume, |h v| ≤ K * ang v ^ (-p)

lemma measurable_ang : Measurable ang := by unfold ang angR; fun_prop

lemma ang_rpow_nonneg (v : Vec3) (k : ℝ) : 0 ≤ ang v ^ k := Real.rpow_nonneg (ang_pos v).le k

lemma PBd.of_adm {p W : ℝ} {g : Vec3 → ℝ} (hW : 0 ≤ W) (hg : VelAdm p W g) : PBd p W g := by
  refine ⟨hg.meas, ?_⟩
  have hess : ∀ᵐ v : Vec3 ∂volume, ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    exact ENNReal.ae_le_essSup _
  filter_upwards [hess] with v hv
  have h1 := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  have ha : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha]
  linarith

lemma PBd.weighted_le {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ k * |g v| ≤ K * ang v ^ (-(p - k)) := by
  filter_upwards [hg.bd] with v hv
  calc ang v ^ k * |g v| ≤ ang v ^ k * (K * ang v ^ (-p)) :=
        mul_le_mul_of_nonneg_left hv (ang_rpow_nonneg v k)
    _ = K * (ang v ^ k * ang v ^ (-p)) := by ring
    _ = K * ang v ^ (-(p - k)) := by
        rw [← Real.rpow_add (ang_pos v)]; congr 2; ring

lemma PBd.integrable {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) :
    Integrable (fun v => ang v ^ k * |g v|) volume := by
  refine ((integrable_ang_rpow_neg (α := p - k) (by linarith)).const_mul K).mono' ?_ ?_
  · exact ((measurable_ang.pow_const k).mul (continuous_abs.measurable.comp hg.meas)).aestronglyMeasurable
  · filter_upwards [hg.weighted_le (k := k)] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (ang_rpow_nonneg v k) (abs_nonneg _))]
    exact hv

lemma PBd.wInt_le {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) :
    wInt k g ≤ K * ∫ v : Vec3, ang v ^ (-(p - k)) := by
  unfold wInt
  rw [← integral_const_mul]
  exact integral_mono_ae (hg.integrable hk)
    ((integrable_ang_rpow_neg (α := p - k) (by linarith)).const_mul K) hg.weighted_le

/-- A function with a finite norm times a function that grows at most like `⟨v⟩^k`. -/
lemma PBd.integrable_mul {p K k Φ : ℝ} {g P : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) (hP : Measurable P)
    (hPb : ∀ v, |P v| ≤ Φ * ang v ^ k) : Integrable (fun v => g v * P v) volume := by
  refine ((hg.integrable hk).const_mul Φ).mono' (hg.meas.mul hP).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |g v| * |P v| ≤ |g v| * (Φ * ang v ^ k) := mul_le_mul_of_nonneg_left (hPb v) (abs_nonneg _)
    _ = _ := by ring

lemma PBd.abs_integral_mul_le {p K k Φ : ℝ} {g P : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3)
    (hPb : ∀ v, |P v| ≤ Φ * ang v ^ k) : |∫ v, g v * P v| ≤ Φ * wInt k g := by
  unfold wInt
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hg.integrable hk).const_mul Φ) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |g v| * |P v| ≤ |g v| * (Φ * ang v ^ k) := mul_le_mul_of_nonneg_left (hPb v) (abs_nonneg _)
    _ = _ := by ring

/-- The parameters of a Maxwellian lie in a compact set. -/
structure ParBox (P ρ : ℝ) (U : Vec3) (θ : ℝ) : Prop where
  ρ_ge : P⁻¹ ≤ ρ
  ρ_le : ρ ≤ P
  U_le : ‖U‖ ≤ P
  θ_ge : P⁻¹ ≤ θ
  θ_le : θ ≤ P

lemma norm_sub_le_ang {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) : ‖v - U‖ ≤ (1 + P) * ang v := by
  have h1 := norm_sub_le v U
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  have h4 : 0 ≤ P := (norm_nonneg U).trans hU
  nlinarith

lemma PBd.integrable_self {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) : Integrable g volume := by
  have h := hg.integrable_mul (k := 0) (Φ := 1) (P := fun _ => 1) (by linarith) measurable_const
    (fun v => by simp)
  simpa using h

lemma PBd.integrable_smul {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) :
    Integrable (fun v : Vec3 => g v • v) volume := by
  refine (hg.integrable (k := 1) (by linarith)).mono' (hg.meas.smul measurable_id).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)

lemma wInt_zero_eq {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) : wInt 0 g = dens g := by
  unfold wInt dens
  congr 1; ext v
  rw [Real.rpow_zero, one_mul, abs_of_nonneg (h0 v)]

lemma norm_integral_smul_le {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) :
    ‖∫ v : Vec3, g v • v‖ ≤ wInt 1 g := by
  unfold wInt
  refine norm_integral_le_of_norm_le (hg.integrable (k := 1) (by linarith)) ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)

lemma integral_smul_eq {g : Vec3 → ℝ} (hd : dens g ≠ 0) : ∫ v : Vec3, g v • v = dens g • meanV g := by
  unfold meanV
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul]

lemma integral_sub_sq_eq {g : Vec3 → ℝ} (hd : dens g ≠ 0) :
    ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 = 3 * dens g * tempV g := by
  unfold tempV
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hd), one_mul]
  congr 1; ext v; ring

lemma sub_sq_le_ang {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) :
    |‖v - U‖ ^ 2| ≤ (1 + P) ^ 2 * ang v ^ (2 : ℝ) := by
  rw [abs_of_nonneg (sq_nonneg _), Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_ang hU v) 2

/-- The temperature is bounded from below, since `g` is bounded. -/
lemma lower_sub_sq {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ c > (0 : ℝ), ∀ (g : Vec3 → ℝ) (U : Vec3), PBd p W g → (∀ v, 0 ≤ g v) → ρ₀ ≤ dens g →
      c ≤ ∫ v : Vec3, g v * ‖v - U‖ ^ 2 := by
  set b : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hW0 : 0 < W := by linarith
  set δ : ℝ := min 1 (ρ₀ / (2 * W * (b + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : W * (δ ^ 3 * b) ≤ ρ₀ / 2 := by
    have h1 : δ ^ 3 ≤ δ := by
      calc δ ^ 3 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        _ = δ := pow_one δ
    have h2 : δ * (2 * W * (b + 1)) ≤ ρ₀ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h3 : W * (δ ^ 3 * b) ≤ W * (δ * (b + 1)) := by gcongr; linarith
    linarith
  refine ⟨δ ^ 2 * (ρ₀ / 2), by positivity, ?_⟩
  intro g U hg h0 hd
  set S : Set Vec3 := Metric.ball U δ with hS
  have hSm : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSv : volume.real S = δ ^ 3 * b := by
    unfold Measure.real
    rw [hS, Measure.addHaar_ball _ _ hδ0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [hb]
  have hSfin : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have hind : Integrable (S.indicator fun _ => W) volume :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSfin)
  have hle : ∀ᵐ v : Vec3 ∂volume, δ ^ 2 * (g v - S.indicator (fun _ => W) v) ≤ g v * ‖v - U‖ ^ 2 := by
    filter_upwards [hg.bd] with v hv
    by_cases hvS : v ∈ S
    · rw [indicator_of_mem hvS]
      have h1 : ang v ^ (-p) ≤ 1 := by
        calc ang v ^ (-p) ≤ ang v ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
          _ = 1 := Real.rpow_zero _
      have h2 : g v ≤ W := by
        rw [abs_of_nonneg (h0 v)] at hv
        nlinarith
      have h3 : 0 ≤ g v * ‖v - U‖ ^ 2 := mul_nonneg (h0 v) (sq_nonneg _)
      nlinarith [sq_nonneg δ]
    · rw [indicator_of_notMem hvS, sub_zero, mul_comm]
      have h1 : δ ≤ ‖v - U‖ := by
        rw [hS, Metric.mem_ball, not_lt, dist_eq_norm] at hvS
        exact hvS
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le h1 2) (h0 v)
  have hgi := hg.integrable_self hp
  have hr : Integrable (fun v => g v * ‖v - U‖ ^ 2) volume :=
    hg.integrable_mul (k := 2) (by linarith) (by fun_prop) (sub_sq_le_ang le_rfl)
  calc δ ^ 2 * (ρ₀ / 2) ≤ δ ^ 2 * (dens g - W * (δ ^ 3 * b)) := by
        gcongr; linarith
    _ = ∫ v : Vec3, δ ^ 2 * (g v - S.indicator (fun _ => W) v) := by
        rw [integral_const_mul, integral_sub hgi hind, integral_indicator_const _ hSm, hSv]
        simp only [smul_eq_mul]
        unfold dens; ring
    _ ≤ _ := integral_mono_ae ((hgi.sub hind).const_mul _) hr hle

lemma parBox_of_adm {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ P ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g → ParBox P (dens g) (meanV g) (tempV g) := by
  obtain ⟨c, hc, hlow⟩ := lower_sub_sq hp hW hρ
  have hW0 : 0 ≤ W := by linarith
  set J : ℝ → ℝ := fun k => ∫ v : Vec3, ang v ^ (-(p - k)) with hJ
  have hJ0 : ∀ k, 0 ≤ J k := fun k => integral_nonneg fun v => ang_rpow_nonneg v _
  set R0 : ℝ := W * J 0 with hR0
  set R1 : ℝ := ρ₀⁻¹ * (W * J 1) with hR1
  set R2 : ℝ := (3 * ρ₀)⁻¹ * ((1 + R1) ^ 2 * (W * J 2)) with hR2
  set L : ℝ := (3 * (R0 + 1))⁻¹ * c with hL
  have h0 : 0 ≤ R0 := mul_nonneg hW0 (hJ0 0)
  have h1 : 0 ≤ R1 := mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg hW0 (hJ0 1))
  have h2 : 0 ≤ R2 := by have := hJ0 2; positivity
  have hL0 : 0 < L := by positivity
  have hρi : 0 < ρ₀⁻¹ := inv_pos.mpr hρ
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL0
  refine ⟨1 + R0 + R1 + R2 + ρ₀⁻¹ + L⁻¹, by linarith, ?_⟩
  intro g hg hd
  have hgb := PBd.of_adm hW0 hg
  have hd0 : 0 < dens g := hρ.trans_le hd
  have hdR : dens g ≤ R0 := by
    rw [← wInt_zero_eq hg.nonneg]
    exact hgb.wInt_le (by linarith)
  have hU : ‖meanV g‖ ≤ R1 := by
    unfold meanV
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le]
    have h3 := (norm_integral_smul_le hgb hp).trans (hgb.wInt_le (by linarith))
    calc _ ≤ ρ₀⁻¹ * (W * J 1) := by gcongr
      _ = _ := rfl
  have hint := integral_sub_sq_eq hd0.ne'
  have hT : tempV g = (3 * dens g)⁻¹ * ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 := by
    rw [hint]; field_simp
  have hup : ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 ≤ (1 + R1) ^ 2 * (W * J 2) := by
    refine (le_abs_self _).trans ((hgb.abs_integral_mul_le (k := 2) (by linarith) (sub_sq_le_ang hU)).trans ?_)
    gcongr
    exact hgb.wInt_le (by linarith)
  have hlo := hlow g (meanV g) hgb hg.nonneg hd
  have hTup : tempV g ≤ R2 := by
    rw [hT, hR2]
    have hnn : 0 ≤ ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 := hc.le.trans hlo
    gcongr
  have hTlo : L ≤ tempV g := by
    rw [hT, hL]
    gcongr
    linarith
  have hinv : ∀ {x y : ℝ}, 0 < x → x⁻¹ ≤ y → y⁻¹ ≤ x := by
    intro x y hx hxy
    have := inv_anti₀ (inv_pos.mpr hx) hxy
    rwa [inv_inv] at this
  exact ⟨(hinv hρ (by linarith)).trans hd, by linarith, by linarith, (hinv hL0 (by linarith)).trans hTlo, by linarith⟩

/-! ### The standard Maxwellian -/

lemma std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma std_cont : Continuous stdGas := by
  unfold stdGas maxwellian
  fun_prop

lemma std_bound (q : ℝ) (hq : 0 ≤ q) : ∃ K : ℝ, 0 < K ∧ PBd q K stdGas := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound q 1 1 0 hq one_pos one_pos
  refine ⟨K, hK, std_cont.measurable, Eventually.of_forall fun v => ?_⟩
  have ha : 0 < ang v ^ q := Real.rpow_pos_of_pos (ang_pos v) q
  rw [abs_of_pos (std_pos v), Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
  exact hb v

lemma std_nu_integrable (v : Vec3) : Integrable (fun w => ‖v - w‖ * stdGas w) := by
  obtain ⟨K, _, hb⟩ := std_bound 7 (by norm_num)
  have h := hb.integrable_mul (k := 1) (Φ := 2 * ang v) (P := fun w => ‖v - w‖) (by norm_num) (by fun_prop)
    (fun w => by
      rw [abs_of_nonneg (norm_nonneg _), Real.rpow_one]
      exact norm_sub_le_two_ang_mul v w)
  exact h.congr (Eventually.of_forall fun w => mul_comm _ _)

lemma std_nu_lower : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec3, c * ang v ≤ nu stdGas v := by
  obtain ⟨δ, hδ, hlow⟩ := grad_nu_lower stdGas std_pos std_cont std_nu_integrable
  obtain ⟨K, _, hb⟩ := std_bound 7 (by norm_num)
  have hM_int : Integrable stdGas := hb.integrable_self (by norm_num)
  have hM1_int : Integrable (fun w => ‖w‖ * stdGas w) := by
    simpa only [zero_sub, norm_neg] using std_nu_integrable 0
  have hmass : (∫ w, stdGas w) = 1 := integral_maxwellian one_pos 0
  set C1 : ℝ := ∫ w, ‖w‖ * stdGas w with hC1d
  have hC1 : 0 ≤ C1 := integral_nonneg fun w => mul_nonneg (norm_nonneg w) (std_pos w).le
  set R0 : ℝ := 2 * (C1 + 1) with hR0d
  have hR0 : 0 < R0 := by positivity
  refine ⟨min (1 / 4) (δ / (1 + R0)), lt_min (by positivity) (by positivity), fun v => ?_⟩
  have hang_le : ang v ≤ 1 + ‖v‖ := by
    nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  by_cases hv : ‖v‖ ≤ R0
  · calc
      min (1 / 4) (δ / (1 + R0)) * ang v ≤ (δ / (1 + R0)) * (1 + R0) :=
        mul_le_mul (min_le_right _ _) (by linarith) (ang_pos v).le (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
      _ ≤ nu stdGas v := hlow v
  · rw [not_le] at hv
    have hlin : ‖v‖ - C1 ≤ nu stdGas v := by
      have hpt (w : Vec3) : ‖v‖ * stdGas w - ‖w‖ * stdGas w ≤ ‖v - w‖ * stdGas w := by
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_norm_le v w) (std_pos w).le
      have hint := integral_mono ((hM_int.const_mul ‖v‖).sub hM1_int) (std_nu_integrable v) hpt
      change (∫ w : Vec3, ‖v‖ * stdGas w - ‖w‖ * stdGas w) ≤ nu stdGas v at hint
      rw [integral_sub (hM_int.const_mul ‖v‖) hM1_int, integral_const_mul, hmass] at hint
      linarith
    have h1 : min (1 / 4) (δ / (1 + R0)) * ang v ≤ 1 / 4 * ang v :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (ang_pos v).le
    linarith

lemma std_nu_upper : ∃ B : ℝ, 0 < B ∧ ∀ v : Vec3, nu stdGas v ≤ B * ang v := by
  obtain ⟨K, _, hb⟩ := std_bound 7 (by norm_num)
  have hi : Integrable (fun w => ang w * stdGas w) := by
    refine (hb.integrable (k := 1) (by norm_num)).congr (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [Real.rpow_one, abs_of_pos (std_pos w)]
  have h0 : 0 ≤ ∫ w, ang w * stdGas w :=
    integral_nonneg fun w => mul_nonneg (ang_pos w).le (std_pos w).le
  refine ⟨2 * (∫ w, ang w * stdGas w) + 1, by linarith, fun v => ?_⟩
  have h1 : nu stdGas v ≤ ∫ w, 2 * ang v * (ang w * stdGas w) := by
    refine integral_mono (std_nu_integrable v) (hi.const_mul _) fun w => ?_
    beta_reduce
    calc ‖v - w‖ * stdGas w ≤ (2 * ang v * ang w) * stdGas w :=
          mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (std_pos w).le
      _ = _ := by ring
  rw [integral_const_mul] at h1
  nlinarith [ang_pos v]

/-- The quadratic form of the linearized operator is an integral of squares. -/
theorem linOp_form {g : Vec3 → ℝ} (hg : Measurable g)
    (hi : Integrable (fun v => nu stdGas v * g v ^ 2 / stdGas v)) :
    -(∫ v, linOpL stdGas g v * g v / stdGas v) = ∫ z, gradDefect stdGas g z ∂collMeasure :=
  (grad_collision_identity 1 1 0 one_pos one_pos g ⟨hg, hi⟩ std_nu_integrable).2.2

/-! ### Translations and dilations of the velocity -/

lemma lintegral_affine {s : ℝ} (hs : 0 < s) (U : Vec3) {F : Vec3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v : Vec3, F (U + s • v) = ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ v, F v := by
  have h1 : Measurable (fun v : Vec3 => F (U + v)) := hF.comp (measurable_const_add U)
  have h2 := lintegral_map (μ := (volume : Measure Vec3)) h1 (measurable_const_smul s)
  rw [Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure, lintegral_add_left_eq_self F U] at h2
  rw [← h2, smul_eq_mul, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs 3))]

lemma integral_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ} (hs : 0 < s) (U : Vec3)
    (F : Vec3 → E) : ∫ v : Vec3, F (U + s • v) = (s ^ 3)⁻¹ • ∫ v, F v := by
  have h1 := Measure.integral_comp_smul (volume : Measure Vec3) (fun v => F (U + v)) s
  rw [integral_add_left_eq_self F U, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs 3))] at h1
  exact h1

lemma ae_affine {s : ℝ} (hs : 0 < s) (U : Vec3) {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3 ∂volume, P v) :
    ∀ᵐ v : Vec3 ∂volume, P (U + s • v) := by
  have hq : QuasiMeasurePreserving (fun v : Vec3 => s • v) volume volume := by
    refine ⟨(measurable_const_smul s).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hs.ne']
    exact Measure.smul_absolutelyContinuous
  exact hq.ae ((measurePreserving_add_left volume U).quasiMeasurePreserving.ae h)

lemma dissipTerm_smul {c : ℝ} (hc : 0 < c) (y z : ℝ) :
    dissipTerm (c * y) (c * z) = ENNReal.ofReal c * dissipTerm y z := by
  have h1 : (c * y = 0 ∧ c * z = 0) ↔ (y = 0 ∧ z = 0) := by simp [hc.ne']
  have h3 (x : ℝ) : c * x ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro h
      by_contra hx
      exact absurd h (not_le.mpr (mul_pos hc (not_le.mp hx)))
    · exact fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h
  unfold dissipTerm
  simp only [h1, h3]
  split_ifs with ha hb
  · simp
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  · rw [← ENNReal.ofReal_mul hc.le, mul_div_mul_left _ _ hc.ne']
    congr 1
    ring

lemma measurable_dissipTerm' : Measurable (fun x : ℝ × ℝ => dissipTerm x.1 x.2) := by
  unfold dissipTerm
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const ?_)
  · exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · fun_prop

/-- The integrand of the entropy production. -/
noncomputable def prodInt (g : Vec3 → ℝ) (z : (Vec3 × Vec3) × Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal ‖z.1.1 - z.1.2‖ *
    dissipTerm (g z.1.1 * g z.1.2) (g (vPost z.1.1 z.1.2 z.2.1) * g (wPost z.1.1 z.1.2 z.2.1))

lemma measurable_prodInt {g : Vec3 → ℝ} (hg : Measurable g) : Measurable (prodInt g) := by
  have h1 : Measurable (fun z : (Vec3 × Vec3) × Sphere2 => g z.1.1 * g z.1.2) := by fun_prop
  have h2 : Measurable (fun z : (Vec3 × Vec3) × Sphere2 =>
      g (vPost z.1.1 z.1.2 z.2.1) * g (wPost z.1.1 z.1.2 z.2.1)) := by
    unfold vPost wPost
    fun_prop
  have h3 : Measurable (fun z : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖z.1.1 - z.1.2‖) := by fun_prop
  exact h3.mul (measurable_dissipTerm'.comp (h1.prodMk h2))

lemma lintegral_coll {F : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂collMeasure = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ (hF.lintegral_prod_right').aemeasurable

lemma entProd_eq {g : Vec3 → ℝ} (hg : Measurable g) :
    entProd g = (1 / 4 : ℝ≥0∞) * ∫⁻ z, prodInt g z ∂collMeasure := by
  rw [lintegral_coll (measurable_prodInt hg)]
  rfl

lemma norm_affine_sub {s : ℝ} (hs : 0 < s) (U v w : Vec3) : ‖(U + s • v) - (U + s • w)‖ = s * ‖v - w‖ := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]

lemma vPost_affine {s : ℝ} (hs : 0 < s) (U v w σ : Vec3) :
    vPost (U + s • v) (U + s • w) σ = U + s • vPost v w σ := by
  unfold vPost
  rw [norm_affine_sub hs]
  module

lemma wPost_affine {s : ℝ} (hs : 0 < s) (U v w σ : Vec3) :
    wPost (U + s • v) (U + s • w) σ = U + s • wPost v w σ := by
  unfold wPost
  rw [norm_affine_sub hs]
  module

lemma prodInt_affine {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (U : Vec3) (g : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) :
    prodInt (fun x => c * g (U + s • x)) ((v, w), σ) =
      ENNReal.ofReal (c ^ 2 * s⁻¹) * prodInt g ((U + s • v, U + s • w), σ) := by
  unfold prodInt
  simp only [vPost_affine hs, wPost_affine hs, norm_affine_sub hs]
  rw [show c * g (U + s • v) * (c * g (U + s • w)) = c ^ 2 * (g (U + s • v) * g (U + s • w)) by ring,
    show c * g (U + s • vPost v w σ.1) * (c * g (U + s • wPost v w σ.1)) =
      c ^ 2 * (g (U + s • vPost v w σ.1) * g (U + s • wPost v w σ.1)) by ring,
    dissipTerm_smul (pow_pos hc 2)]
  have h1 : ENNReal.ofReal (c ^ 2 * s⁻¹) * ENNReal.ofReal (s * ‖v - w‖) =
      ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (c ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    field_simp
  rw [← mul_assoc, ← mul_assoc, h1]

/-- The entropy production after a dilation and a translation. -/
theorem entProd_affine {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (U : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) :
    entProd (fun v => c * g (U + s • v)) =
      ENNReal.ofReal (c ^ 2 * s⁻¹ * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹)) * entProd g := by
  have hT : Measurable (fun v : Vec3 => U + s • v) := by fun_prop
  have hf : Measurable (fun v => c * g (U + s • v)) := measurable_const.mul (hg.comp hT)
  have hP := measurable_prodInt hg
  have hF : Measurable (fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, prodInt g (q, σ) ∂sphereProb) :=
    hP.lintegral_prod_right'
  have hG : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, prodInt g ((v, w), σ) ∂sphereProb) :=
    hF.lintegral_prod_right'
  have hin (v w : Vec3) : (∫⁻ σ : Sphere2, prodInt (fun x => c * g (U + s • x)) ((v, w), σ) ∂sphereProb) =
      ENNReal.ofReal (c ^ 2 * s⁻¹) *
        ∫⁻ σ : Sphere2, prodInt g ((U + s • v, U + s • w), σ) ∂sphereProb := by
    simp only [prodInt_affine hs hc]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmid (v : Vec3) : (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, prodInt g ((U + s • v, U + s • w), σ) ∂sphereProb) =
      ENNReal.ofReal ((s ^ 3)⁻¹) *
        ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, prodInt g ((U + s • v, w), σ) ∂sphereProb :=
    lintegral_affine hs U (F := fun w => ∫⁻ σ : Sphere2, prodInt g ((U + s • v, w), σ) ∂sphereProb)
      (hF.comp measurable_prodMk_left)
  have hout := lintegral_affine hs U hG
  have h3 : 0 ≤ (s ^ 3)⁻¹ := by positivity
  rw [entProd_eq hf, entProd_eq hg, lintegral_coll (measurable_prodInt hf), lintegral_coll hP]
  simp only [hin]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmid]
  rw [hout, ENNReal.ofReal_mul (p := c ^ 2 * s⁻¹) (by positivity), ENNReal.ofReal_mul h3]
  ring

/-! ### Reduction to the density one, the mean velocity zero and the temperature one -/

lemma std_affine {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    stdGas v = Real.sqrt θ ^ 3 / ρ * maxwellian ρ U θ (U + Real.sqrt θ • v) := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  unfold stdGas maxwellian
  have e1' : ‖U + Real.sqrt θ • v - U‖ ^ 2 = θ * ‖v‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg hs.le, hsq]
  have e2 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) = (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) * (Real.sqrt θ ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by positivity) hθ.le, mul_one]
    congr 1
    have h3 : Real.sqrt θ ^ 3 = θ ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
      norm_num
    rw [h3, ← Real.rpow_neg hθ.le]
    congr 1
    ring
  have e3 : -(θ * ‖v‖ ^ 2) / (2 * θ) = -‖v - 0‖ ^ 2 / (2 * 1) := by
    rw [sub_zero]
    field_simp
  rw [e1', e2, e3]
  field_simp

/-- The function `θ^{3/2} ρ⁻¹ g(U + θ^{1/2} v)`. -/
noncomputable def normed (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Real.sqrt (tempV g) ^ 3 / dens g * g (meanV g + Real.sqrt (tempV g) • v)

section normed

variable {p W P : ℝ} {g : Vec3 → ℝ}

lemma normed_dens (hd : 0 < dens g) (ht : 0 < tempV g) : dens (normed g) = 1 := by
  have hs : 0 < Real.sqrt (tempV g) := Real.sqrt_pos.mpr ht
  unfold normed
  change ∫ v : Vec3, Real.sqrt (tempV g) ^ 3 / dens g * g (meanV g + Real.sqrt (tempV g) • v) = 1
  rw [integral_const_mul, integral_affine hs, smul_eq_mul]
  change Real.sqrt (tempV g) ^ 3 / dens g * ((Real.sqrt (tempV g) ^ 3)⁻¹ * dens g) = 1
  field_simp

lemma normed_momentum (hp : 6 < p) (hg : PBd p W g) (hd : 0 < dens g) (ht : 0 < tempV g) :
    ∫ v : Vec3, normed g v • v = 0 := by
  have hs : 0 < Real.sqrt (tempV g) := Real.sqrt_pos.mpr ht
  have e (v : Vec3) : normed g v • v = (Real.sqrt (tempV g) ^ 3 / dens g * (Real.sqrt (tempV g))⁻¹) •
      (fun x : Vec3 => g x • x - g x • meanV g) (meanV g + Real.sqrt (tempV g) • v) := by
    unfold normed
    beta_reduce
    rw [← smul_sub, add_sub_cancel_left, smul_smul, smul_smul]
    congr 1
    field_simp
  simp only [e]
  have h0 : ∫ x : Vec3, (g x • x - g x • meanV g) = 0 := by
    rw [integral_sub (hg.integrable_smul hp) ((hg.integrable_self hp).smul_const _), integral_smul_const,
      integral_smul_eq hd.ne']
    exact sub_self _
  rw [integral_smul, integral_affine hs (meanV g) (fun x : Vec3 => g x • x - g x • meanV g), h0, smul_zero,
    smul_zero]

private lemma energy_alg {s ρ θ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (h : s ^ 2 = θ) :
    s ^ 3 / ρ * (s ^ 2)⁻¹ * ((s ^ 3)⁻¹ * (3 * ρ * θ)) = 3 := by
  subst h
  field_simp

lemma normed_energy (hd : 0 < dens g) (ht : 0 < tempV g) :
    ∫ v : Vec3, ‖v‖ ^ 2 * normed g v = 3 := by
  have hs : 0 < Real.sqrt (tempV g) := Real.sqrt_pos.mpr ht
  have e (v : Vec3) : ‖v‖ ^ 2 * normed g v = (Real.sqrt (tempV g) ^ 3 / dens g * (Real.sqrt (tempV g) ^ 2)⁻¹) *
      (fun x : Vec3 => g x * ‖x - meanV g‖ ^ 2) (meanV g + Real.sqrt (tempV g) • v) := by
    unfold normed
    beta_reduce
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_of_nonneg hs.le]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_affine hs (meanV g) (fun x : Vec3 => g x * ‖x - meanV g‖ ^ 2),
    integral_sub_sq_eq hd.ne', smul_eq_mul]
  exact energy_alg hs hd (Real.sq_sqrt ht.le)

lemma normed_mean (hp : 6 < p) (hg : PBd p W g) (hd : 0 < dens g) (ht : 0 < tempV g) :
    meanV (normed g) = 0 := by
  unfold meanV
  rw [normed_momentum hp hg hd ht, smul_zero]

lemma normed_locMax (hp : 6 < p) (hg : PBd p W g) (hd : 0 < dens g) (ht : 0 < tempV g) :
    locMax (normed g) = stdGas := by
  have h : tempV (normed g) = 1 := by
    unfold tempV
    rw [normed_mean hp hg hd ht, normed_dens hd ht]
    simp only [sub_zero]
    rw [normed_energy hd ht]
    norm_num
  unfold locMax stdGas
  rw [normed_mean hp hg hd ht, normed_dens hd ht, h]

lemma box_sqrt {θ : ℝ} (hP : 1 ≤ P) (h1 : P⁻¹ ≤ θ) (h2 : θ ≤ P) :
    0 < Real.sqrt θ ∧ Real.sqrt θ ≤ P ∧ (Real.sqrt θ)⁻¹ ≤ P := by
  have hP0 : 0 < P := by linarith
  have hi : 0 < P⁻¹ := inv_pos.mpr hP0
  have hi1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  refine ⟨Real.sqrt_pos.mpr (hi.trans_le h1), ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨hP0.le, by nlinarith⟩
  · have h3 : P⁻¹ ≤ Real.sqrt θ := Real.le_sqrt_of_sq_le (by nlinarith)
    have h4 := inv_anti₀ hi h3
    rwa [inv_inv] at h4

lemma ang_le_one_add (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  nlinarith [ang_sq v, ang_pos v, norm_nonneg v]

lemma ang_affine_ge {s : ℝ} {U : Vec3} (hP : 1 ≤ P) (hs : 0 < s) (hs' : s⁻¹ ≤ P) (hU : ‖U‖ ≤ P) (v : Vec3) :
    ang v ≤ (1 + P + P ^ 2) * ang (U + s • v) := by
  set x := U + s • v with hx
  have h1 : ‖v‖ = s⁻¹ * ‖x - U‖ := by
    rw [hx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    field_simp
  have h2 : ‖x - U‖ ≤ ang x + P := (norm_sub_le x U).trans (add_le_add (norm_le_ang x) hU)
  have h3 : ‖v‖ ≤ P * (ang x + P) := by
    rw [h1]
    exact mul_le_mul hs' h2 (norm_nonneg _) (by linarith)
  have h4 := one_le_ang x
  have h5 := ang_le_one_add v
  nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.mpr h4)]

lemma ang_affine_le {s : ℝ} {U : Vec3} (hP : 1 ≤ P) (hs : 0 < s) (hs' : s ≤ P) (hU : ‖U‖ ≤ P) (v : Vec3) :
    ang (U + s • v) ≤ (1 + 2 * P) * ang v := by
  have h1 := ang_le_one_add (U + s • v)
  have h2 : ‖U + s • v‖ ≤ P + P * ang v := by
    refine (norm_add_le _ _).trans (add_le_add hU ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul hs' (norm_le_ang v) (norm_nonneg _) (by linarith)
  nlinarith [one_le_ang v]

lemma normed_adm (hp : 6 < p) (hW : 0 ≤ W) (hP : 1 ≤ P) (hg : VelAdm p W g)
    (hb : ParBox P (dens g) (meanV g) (tempV g)) :
    VelAdm p ((1 + P + P ^ 2) ^ p * (P ^ 4 * W)) (normed g) := by
  have hP0 : 0 < P := by linarith
  have hd : 0 < dens g := (inv_pos.mpr hP0).trans_le hb.ρ_ge
  obtain ⟨hs, hs1, hs2⟩ := box_sqrt hP hb.θ_ge hb.θ_le
  have hc : 0 < Real.sqrt (tempV g) ^ 3 / dens g := by positivity
  have hcP : Real.sqrt (tempV g) ^ 3 / dens g ≤ P ^ 4 := by
    have h1 : (dens g)⁻¹ ≤ P := by
      have h2 := inv_anti₀ (inv_pos.mpr hP0) hb.ρ_ge
      rwa [inv_inv] at h2
    calc Real.sqrt (tempV g) ^ 3 / dens g = Real.sqrt (tempV g) ^ 3 * (dens g)⁻¹ := div_eq_mul_inv _ _
      _ ≤ P ^ 3 * P := by gcongr
      _ = P ^ 4 := by ring
  refine ⟨?_, fun v => mul_nonneg hc.le (hg.nonneg _), ?_⟩
  · unfold normed
    exact measurable_const.mul (hg.meas.comp (by fun_prop))
  · unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_affine hs (meanV g) (PBd.of_adm hW hg).bd] with v hv
    apply ENNReal.ofReal_le_ofReal
    set x := meanV g + Real.sqrt (tempV g) • v with hx
    have hax : 0 < ang x ^ p := Real.rpow_pos_of_pos (ang_pos x) p
    have h1 : ang v ^ p ≤ (1 + P + P ^ 2) ^ p * ang x ^ p := by
      rw [← Real.mul_rpow (by positivity) (ang_pos x).le]
      exact Real.rpow_le_rpow (ang_pos v).le (ang_affine_ge hP hs hs2 hb.U_le v) (by linarith)
    have h2 : |normed g v| ≤ P ^ 4 * (W * ang x ^ (-p)) := by
      unfold normed
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul hcP hv (abs_nonneg _) (by positivity)
    calc ang v ^ p * |normed g v| ≤ (1 + P + P ^ 2) ^ p * ang x ^ p * (P ^ 4 * (W * ang x ^ (-p))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (1 + P + P ^ 2) ^ p * (P ^ 4 * W) * (ang x ^ p * ang x ^ (-p)) := by ring
      _ = (1 + P + P ^ 2) ^ p * (P ^ 4 * W) := by
          rw [← Real.rpow_add (ang_pos x), add_neg_cancel, Real.rpow_zero, mul_one]

lemma measurable_locMax (g : Vec3 → ℝ) : Measurable (locMax g) := by
  unfold locMax maxwellian
  fun_prop

lemma normed_dist (hp : 6 < p) (hW : 0 ≤ W) (hP : 1 ≤ P) (hg : VelAdm p W g)
    (hb : ParBox P (dens g) (meanV g) (tempV g)) :
    (∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)) ≤
      ENNReal.ofReal (P * (1 + 2 * P)) *
        ∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (normed g v) - Real.sqrt (stdGas v)) ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hd : 0 < dens g := (inv_pos.mpr hP0).trans_le hb.ρ_ge
  have ht : 0 < tempV g := (inv_pos.mpr hP0).trans_le hb.θ_ge
  obtain ⟨hs, hs1, _⟩ := box_sqrt hP hb.θ_ge hb.θ_le
  set s := Real.sqrt (tempV g) with hsd
  have hc : 0 < s ^ 3 / dens g := by positivity
  have hF : Measurable (fun v => ENNReal.ofReal (ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)) :=
    (measurable_ang.mul ((hg.meas.sqrt.sub (measurable_locMax g).sqrt).pow_const 2)).ennreal_ofReal
  have h1 := lintegral_affine hs (meanV g) hF
  have h3 : ENNReal.ofReal (s ^ 3) * ENNReal.ofReal ((s ^ 3)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have h4 (v : Vec3) : ENNReal.ofReal (ang (meanV g + s • v) *
        (Real.sqrt (g (meanV g + s • v)) - Real.sqrt (locMax g (meanV g + s • v))) ^ 2) ≤
      ENNReal.ofReal ((1 + 2 * P) * (s ^ 3 / dens g)⁻¹) *
        ENNReal.ofReal (ang v * (Real.sqrt (normed g v) - Real.sqrt (stdGas v)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.sqrt (normed g v) = Real.sqrt (s ^ 3 / dens g) * Real.sqrt (g (meanV g + s • v)) :=
      Real.sqrt_mul hc.le _
    have e2 : Real.sqrt (stdGas v) = Real.sqrt (s ^ 3 / dens g) * Real.sqrt (locMax g (meanV g + s • v)) := by
      rw [std_affine hd ht (meanV g) v]
      exact Real.sqrt_mul hc.le _
    rw [e1, e2, ← mul_sub, mul_pow, Real.sq_sqrt hc.le]
    calc _ ≤ ((1 + 2 * P) * ang v) *
          (Real.sqrt (g (meanV g + s • v)) - Real.sqrt (locMax g (meanV g + s • v))) ^ 2 :=
          mul_le_mul_of_nonneg_right (ang_affine_le hP hs hs1 hb.U_le v) (sq_nonneg _)
      _ = _ := by field_simp
  calc (∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)) =
        ENNReal.ofReal (s ^ 3) * ∫⁻ v : Vec3, ENNReal.ofReal (ang (meanV g + s • v) *
          (Real.sqrt (g (meanV g + s • v)) - Real.sqrt (locMax g (meanV g + s • v))) ^ 2) := by
        rw [h1, ← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (s ^ 3) * (ENNReal.ofReal ((1 + 2 * P) * (s ^ 3 / dens g)⁻¹) *
          ∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (normed g v) - Real.sqrt (stdGas v)) ^ 2)) := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono h4
    _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have e : s ^ 3 * ((1 + 2 * P) * (s ^ 3 / dens g)⁻¹) = dens g * (1 + 2 * P) := by field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hb.ρ_le (by positivity)

lemma normed_prod (hP : 1 ≤ P) (hg : Measurable g) (hb : ParBox P (dens g) (meanV g) (tempV g)) :
    entProd (normed g) ≤ ENNReal.ofReal (P ^ 3) * entProd g := by
  have hP0 : 0 < P := by linarith
  have hd : 0 < dens g := (inv_pos.mpr hP0).trans_le hb.ρ_ge
  obtain ⟨hs, _, hs2⟩ := box_sqrt hP hb.θ_ge hb.θ_le
  have h1 : (dens g)⁻¹ ≤ P := by
    have h2 := inv_anti₀ (inv_pos.mpr hP0) hb.ρ_ge
    rwa [inv_inv] at h2
  have h := entProd_affine hs (by positivity : 0 < Real.sqrt (tempV g) ^ 3 / dens g) (meanV g) hg
  change entProd (normed g) = _ at h
  rw [h]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  set s := Real.sqrt (tempV g) with hsd
  calc (s ^ 3 / dens g) ^ 2 * s⁻¹ * ((s ^ 3)⁻¹ * (s ^ 3)⁻¹) = s⁻¹ * (dens g)⁻¹ ^ 2 := by field_simp
    _ ≤ P * P ^ 2 := by gcongr
    _ = P ^ 3 := by ring

end normed

/-- Every admissible function is, after a translation and a dilation of `v`, a function with the density one, the mean
velocity zero and the temperature one. -/
theorem exists_normed {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ A ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g →
      ∃ f : Vec3 → ℝ, VelAdm p A f ∧ dens f = 1 ∧ locMax f = stdGas ∧
        (∫ v : Vec3, f v • v) = 0 ∧ (∫ v : Vec3, ‖v‖ ^ 2 * f v) = 3 ∧
        (∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)) ≤
          ENNReal.ofReal A * ∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (f v) - Real.sqrt (stdGas v)) ^ 2) ∧
        entProd f ≤ ENNReal.ofReal A * entProd g := by
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨P, hP, hbox⟩ := parBox_of_adm hp hW hρ
  have hP0 : 0 < P := by linarith
  set a₁ : ℝ := (1 + P + P ^ 2) ^ p * (P ^ 4 * W) with ha₁
  set a₂ : ℝ := P * (1 + 2 * P) with ha₂
  have h1 : 0 ≤ a₁ := by positivity
  have h2 : 0 ≤ a₂ := by positivity
  have h3 : 0 ≤ P ^ 3 := by positivity
  refine ⟨1 + a₁ + a₂ + P ^ 3, by linarith, fun g hg hd => ?_⟩
  have hb := hbox g hg hd
  have hd0 : 0 < dens g := hρ.trans_le hd
  have ht0 : 0 < tempV g := (inv_pos.mpr hP0).trans_le hb.θ_ge
  have hgb := PBd.of_adm hW0 hg
  have ha := normed_adm hp hW0 hP hg hb
  refine ⟨normed g, ⟨ha.meas, ha.nonneg, ha.bound.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩,
    normed_dens hd0 ht0, normed_locMax hp hgb hd0 ht0, normed_momentum hp hgb hd0 ht0, normed_energy hd0 ht0,
    (normed_dist hp hW0 hP hg hb).trans ?_, (normed_prod hP hg.meas hb).trans ?_⟩
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

end GasFollowsEuler.HellingerAux
