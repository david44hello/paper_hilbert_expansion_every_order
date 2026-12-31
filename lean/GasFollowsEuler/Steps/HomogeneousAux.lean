-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStability

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the homogeneous equation: estimates for functions of the velocity -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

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

/-! ### The linear equation for functions of the velocity -/

/-- `d` solves `∂_t d = 2 Q(G, d)` for `a ≤ t ≤ e`. -/
def HomLin (a e : ℝ) (G d : ℝ → Vec3 → ℝ) : Prop :=
  ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin (G s) (d s) v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, 2 * Qbilin (G r) (d r) v

lemma HomLin.sub {a e s₀ e' : ℝ} {G d : ℝ → Vec3 → ℝ} (h : HomLin a e G d) (h0 : a ≤ s₀) (h1 : s₀ ≤ e')
    (h2 : e' ≤ e) : HomLin s₀ e' G d := by
  filter_upwards [h] with v hv
  have hae : a ≤ e := h0.trans (h1.trans h2)
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ e →
      IntervalIntegrable (fun s => 2 * Qbilin (G s) (d s) v) volume x y := fun x y h3 h4 h5 =>
    hv.1.mono_set (by rw [uIcc_of_le hae, uIcc_of_le h4]; exact Icc_subset_Icc h3 h5)
  refine ⟨hi _ _ h0 h1 h2, fun s hs => ?_⟩
  rw [hv.2 s ⟨h0.trans hs.1, hs.2.trans h2⟩, hv.2 s₀ ⟨h0, h1.trans h2⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi a s₀ le_rfl h0 (h1.trans h2))
      (hi s₀ s h0 hs.1 (hs.2.trans h2))]

lemma HomLin.shift {a e c : ℝ} {G d : ℝ → Vec3 → ℝ} (h : HomLin (a + c) (e + c) G d) (hae : a ≤ e) :
    HomLin a e (fun s => G (s + c)) (fun s => d (s + c)) := by
  filter_upwards [h] with v hv
  constructor
  · have := hv.1.comp_add_right c
    simpa using this
  · intro s hs
    rw [hv.2 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1
    exact (intervalIntegral.integral_comp_add_right
      (fun r => 2 * Qbilin (G r) (d r) v) c).symm

end GasFollowsEuler.HomAux
