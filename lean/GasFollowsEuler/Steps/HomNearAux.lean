-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStability

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the stability near the Maxwellian: estimates for functions of the velocity

The estimates of the collision operator and the decay of the linear homogeneous equation with a source. -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Velocity estimates -/

lemma linS_measurable_ang : Measurable ang := core_ang_meas

lemma linS_dist_le (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
  have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw.le
  nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]

/-- `ang · g` is integrable for `g` with the weight `p > 6`. -/
lemma linS_int_ang {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) : Integrable (fun w => ang w * g w) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 1 by linarith)).const_mul A
  refine h1.mono' (ha.mul hg).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  have hw' := ang_pos w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw'.le (hn w))]
  calc ang w * g w ≤ ang w * (A * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw hw'.le
    _ = A * ang w ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hw', Real.rpow_one]; ring

lemma linS_int_nu {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) := by
  refine ((linS_int_ang hp hg hn hb).const_mul (2 * ang v)).mono'
    (by fun_prop : Measurable fun w => ‖v - w‖ * g w).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
  calc _ ≤ (2 * ang v * ang w) * g w := mul_le_mul_of_nonneg_right (linS_dist_le v w) (hn w)
    _ = _ := by ring

lemma hom_Qplus_symm (g h : Vec3 → ℝ) (v : Vec3) : Qplus h g v = Qplus g h v := near_Qplus_symm g h v

/-! ### Bilinearity -/

private lemma hom_ker_int (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (core_kernel f g v) (volume.prod sphereProb) := by
  have k1 := core_kernel_integrable H.carleman hp hA (f := fun w => |f w|) (g := fun w => |g w|)
    (by fun_prop) (by fun_prop) (fun w => abs_nonneg _) (fun w => abs_nonneg _) hfb hgb v
  refine k1.mono' (core_kernel_meas hf hg v).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [core_kernel, norm_mul, Real.norm_eq_abs, abs_norm]
  exact le_rfl

lemma hom_nu_int {p A : ℝ} (hp : 6 < p) {f : Vec3 → ℝ} (hf : Measurable f)
    (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p)) (v : Vec3) : Integrable fun w => ‖v - w‖ * f w := by
  refine (linS_int_nu hp (g := fun w => |f w|) (by fun_prop) (fun w => abs_nonneg _) hfb v).mono'
    (by fun_prop : Measurable fun w => ‖v - w‖ * f w).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_norm]
  exact le_rfl

lemma hom_nu_lin {p A : ℝ} (hp : 6 < p) {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p)) (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p))
    (a b : ℝ) (v : Vec3) : nu (fun w => a * f w + b * g w) v = a * nu f v + b * nu g v := by
  have h1 := hom_nu_int hp hf hfb v
  have h2 := hom_nu_int hp hg hgb v
  unfold nu
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  ring

lemma hom_Qplus_lin (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {G f g : Vec3 → ℝ}
    (hG : Measurable G) (hf : Measurable f) (hg : Measurable g)
    (hGb : ∀ᵐ w : Vec3, |G w| ≤ A * ang w ^ (-p)) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (a b : ℝ) (v : Vec3) :
    Qplus G (fun w => a * f w + b * g w) v = a * Qplus G f v + b * Qplus G g v := by
  have k1 := hom_ker_int H hp hA hG hf hGb hfb v
  have k2 := hom_ker_int H hp hA hG hg hGb hgb v
  have e : core_kernel G (fun w => a * f w + b * g w) v =
      fun z => a * core_kernel G f v z + b * core_kernel G g v z := by
    funext z; simp only [core_kernel]; ring
  have k3 : Integrable (core_kernel G (fun w => a * f w + b * g w) v) (volume.prod sphereProb) := by
    rw [e]; exact (k1.const_mul a).add (k2.const_mul b)
  rw [← core_kernel_integral k3, ← core_kernel_integral k1, ← core_kernel_integral k2, e,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (k1.const_mul a) (k2.const_mul b)]

lemma hom_Qbilin_lin (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {G f g : Vec3 → ℝ}
    (hG : Measurable G) (hf : Measurable f) (hg : Measurable g)
    (hGb : ∀ᵐ w : Vec3, |G w| ≤ A * ang w ^ (-p)) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (a b : ℝ) (v : Vec3) :
    Qbilin G (fun w => a * f w + b * g w) v = a * Qbilin G f v + b * Qbilin G g v := by
  unfold Qbilin
  rw [hom_Qplus_symm G, hom_Qplus_symm G f, hom_Qplus_symm G g,
    hom_Qplus_lin H hp hA hG hf hg hGb hfb hgb, hom_nu_lin hp hf hg hfb hgb]
  ring

/-! ### Measurability -/

lemma hom_velNorm_iff {p A : ℝ} (hA : 0 ≤ A) (f : Vec3 → ℝ) :
    weightedSupENNVel p f ≤ ENNReal.ofReal A ↔ ∀ᵐ v : Vec3, ang v ^ p * |f v| ≤ A := by
  unfold weightedSupENNVel
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |f v|))] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz

lemma hom_unweight {p A x : ℝ} {v : Vec3} : ang v ^ p * x ≤ A ↔ x ≤ A * ang v ^ (-p) := by
  have hv := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hv, mul_comm]

/-! ### The Maxwellian -/

lemma hom_std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma hom_std_cont : Continuous stdGas := by unfold stdGas maxwellian; fun_prop

lemma hom_std_bound (p : ℝ) (hp : 0 ≤ p) : ∃ W > (0 : ℝ), ∀ v : Vec3, stdGas v ≤ W * ang v ^ (-p) := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  exact ⟨K, hK, fun v => hom_unweight.mp (h v)⟩

/-! ### The linear equation with a source -/

/-- `d` solves `∂_t d = 2 Q(M, d) + q` for `a ≤ t ≤ e`. -/
def HomLinS (a e : ℝ) (d q : ℝ → Vec3 → ℝ) : Prop :=
  ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin stdGas (d s) v + q s v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, (2 * Qbilin stdGas (d r) v + q r v)

lemma HomLinS.sub {a e s₀ e' : ℝ} {d q : ℝ → Vec3 → ℝ} (h : HomLinS a e d q) (h0 : a ≤ s₀) (h1 : s₀ ≤ e')
    (h2 : e' ≤ e) : HomLinS s₀ e' d q := by
  filter_upwards [h] with v hv
  have hae : a ≤ e := h0.trans (h1.trans h2)
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ e →
      IntervalIntegrable (fun s => 2 * Qbilin stdGas (d s) v + q s v) volume x y := fun x y h3 h4 h5 =>
    hv.1.mono_set (by rw [uIcc_of_le hae, uIcc_of_le h4]; exact Icc_subset_Icc h3 h5)
  refine ⟨hi _ _ h0 h1 h2, fun s hs => ?_⟩
  rw [hv.2 s ⟨h0.trans hs.1, hs.2.trans h2⟩, hv.2 s₀ ⟨h0, h1.trans h2⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi a s₀ le_rfl h0 (h1.trans h2))
      (hi s₀ s h0 hs.1 (hs.2.trans h2))]

lemma HomLinS.shift {a e c : ℝ} {d q : ℝ → Vec3 → ℝ} (h : HomLinS (a + c) (e + c) d q) :
    HomLinS a e (fun s => d (s + c)) (fun s => q (s + c)) := by
  filter_upwards [h] with v hv
  constructor
  · have := hv.1.comp_add_right c
    simpa using this
  · intro s hs
    rw [hv.2 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1
    exact (intervalIntegral.integral_comp_add_right
      (fun r => 2 * Qbilin stdGas (d r) v + q r v) c).symm

end GasFollowsEuler.HomNear
