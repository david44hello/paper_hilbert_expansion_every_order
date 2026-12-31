-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoSpike

import Mathlib.Tactic

@[expose] public section

/-!
# The flux of the entropy (Corollary 7.3)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma flux_coord_le (v : Vec3) : |v 0| ≤ ‖v‖ := by
  have hs : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_vec3]
    linarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  exact le_of_sq_le_sq hs (norm_nonneg v)

private lemma flux_coord_meas : Measurable (fun v : Vec3 => v 0) := by
  have hc : Continuous (fun v : Vec3 => inner ℝ (stdBasis 0) v) :=
    continuous_const.inner continuous_id
  simpa only [inner_stdBasis_left] using hc.measurable

private lemma flux_coord_sub_le (v : Vec3) (u : ℝ) :
    ‖v 0 - u‖ ≤ (1 + |u|) * ang v ^ 2 := by
  apply (norm_sub_le _ _).trans
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ang_sq]
  nlinarith [flux_coord_le v, sq_nonneg (‖v‖ - 1),
    mul_nonneg (abs_nonneg u) (sq_nonneg ‖v‖)]

private lemma flux_integrable_linear {g : Vec3 → ℝ} (hg : VelFin g)
    (φ : Vec3 → ℝ) (hφ : Measurable φ) (c : ℝ)
    (h : ∀ w, |φ w| ≤ c + ‖w‖) :
    Integrable fun w => φ w * g w := by
  refine ((hg.integrable.const_mul c).add hg.integrable_ang_cube).mono'
    (hφ.mul hg.meas).aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  have hw : ‖w‖ ≤ ang w ^ 3 := by
    apply (norm_le_ang w).trans
    rw [show ang w ^ 3 = ang w ^ 2 * ang w by ring, ang_sq]
    nlinarith [mul_nonneg (sq_nonneg ‖w‖) (ang_pos w).le]
  change ‖φ w * g w‖ ≤ c * g w + ang w ^ 3 * g w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg w), ← add_mul]
  exact mul_le_mul_of_nonneg_right ((h w).trans (add_le_add le_rfl hw)) (hg.nonneg w)

private lemma flux_integrable_coord {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable fun w : Vec3 => w 0 * g w := by
  refine flux_integrable_linear hg (fun w => w 0) flux_coord_meas 0 ?_
  intro w
  simpa only [zero_add] using flux_coord_le w

/-- The function in the entropy flux is integrable, so that the integral `entFlux f` has its usual meaning. -/
theorem integrable_entFlux {f : Vec3 → ℝ} (hf : VelFin f) :
    Integrable fun v => (v 0 - velU f) * (f v * Real.log (f v)) := by
  refine (hf.integrable_mul_log.norm.const_mul (1 + |velU f|)).mono' ?_ ?_
  · exact ((flux_coord_meas.sub measurable_const).mul
      (hf.meas.mul hf.meas.log)).aestronglyMeasurable
  · refine ae_of_all _ fun v => ?_
    change ‖(v 0 - velU f) * (f v * Real.log (f v))‖ ≤
      (1 + |velU f|) * ‖ang v ^ 2 * (f v * Real.log (f v))‖
    rw [norm_mul, norm_mul (ang v ^ 2), Real.norm_eq_abs (ang v ^ 2),
      abs_of_nonneg (sq_nonneg (ang v)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (flux_coord_sub_le v (velU f)) (norm_nonneg _)

private lemma flux_affine {g : Vec3 → ℝ} (hg : VelFin g) (hm : dens g = 1)
    (a b : ℝ) :
    Integrable (fun w : Vec3 => (a + b * w 0) * g w) ∧
      (∫ w : Vec3, (a + b * w 0) * g w) = a + b * velU g := by
  have h₀ := hg.integrable.const_mul a
  have h₁ := (flux_integrable_coord hg).const_mul b
  simp only [add_mul, mul_assoc]
  refine ⟨h₀.add h₁, ?_⟩
  rw [integral_add h₀ h₁, integral_const_mul, integral_const_mul]
  change a * dens g + b * massFlux g = a + b * velU g
  rw [velU, hm, div_one, mul_one]

private lemma flux_centered {g : Vec3 → ℝ} (hg : VelFin g) (hm : dens g = 1) :
    Integrable (fun w : Vec3 => (w 0 - velU g) * g w) ∧
      (∫ w : Vec3, (w 0 - velU g) * g w) = 0 := by
  simpa [sub_eq_add_neg, add_comm] using flux_affine hg hm (-velU g) 1

private lemma flux_dens_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f)
    (U : Vec3) {r : ℝ} (hr : 0 < r) :
    dens (rescale U r f) = 1 := by
  have h := integral_rescale hρ U hr (fun _ => 1)
  simp only [one_mul] at h
  change dens f = dens f * dens (rescale U r f) at h
  apply mul_left_cancel₀ hρ.ne'
  rw [mul_one]
  exact h.symm

private lemma flux_velU_rescale {f : Vec3 → ℝ} (hf : VelFin f)
    (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    velU f = U 0 + r * velU (rescale U r f) := by
  have hg := velFin_rescale hf hρ U hr
  have hm := flux_dens_rescale hρ U hr
  have h := integral_rescale hρ U hr (fun v => v 0)
  change massFlux f = dens f *
    (∫ w : Vec3, (U 0 + r * w 0) * rescale U r f w) at h
  rw [(flux_affine hg hm (U 0) r).2] at h
  change massFlux f / dens f = _
  rw [div_eq_iff hρ.ne', h, mul_comm (dens f)]

private lemma flux_log_term (r t x : ℝ) {a y : ℝ} (ha : 0 < a)
    (hy : y = a * x) :
    r * t * Real.log x * y =
      r * (t * (y * Real.log y) - Real.log a * (t * y)) := by
  subst y
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_mul ha.ne' hx]
    ring

/-- The entropy flux in the units of a ball: the constant in the logarithm drops out. -/
theorem entFlux_rescale {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    entFlux f = dens f * r * entFlux (rescale U r f) := by
  let g := rescale U r f
  let A := (dens f)⁻¹ * r ^ 3
  have hA : 0 < A := mul_pos (inv_pos.mpr hρ) (pow_pos hr 3)
  have hg : VelFin g := velFin_rescale hf hρ U hr
  have hm : dens g = 1 := flux_dens_rescale hρ U hr
  have hu : velU f = U 0 + r * velU g := flux_velU_rescale hf hρ U hr
  have hc := flux_centered hg hm
  calc
    entFlux f = ∫ v : Vec3, (v 0 - velU f) * Real.log (f v) * f v := by
      unfold entFlux
      apply integral_congr_ae
      refine ae_of_all _ fun v => ?_
      ring
    _ = dens f * ∫ w : Vec3,
        (U 0 + r * w 0 - velU f) * Real.log (f (U + r • w)) * g w :=
      integral_rescale hρ U hr (fun v => (v 0 - velU f) * Real.log (f v))
    _ = dens f * ∫ w : Vec3,
        r * ((w 0 - velU g) * (g w * Real.log (g w)) -
          Real.log A * ((w 0 - velU g) * g w)) := by
      refine congrArg (fun z : ℝ => dens f * z) (integral_congr_ae ?_)
      refine ae_of_all _ fun w => ?_
      change (U 0 + r * w 0 - velU f) * Real.log (f (U + r • w)) * g w =
        r * ((w 0 - velU g) * (g w * Real.log (g w)) -
          Real.log A * ((w 0 - velU g) * g w))
      have hv : U 0 + r * w 0 - velU f = r * (w 0 - velU g) := by
        rw [hu]
        ring
      rw [hv]
      exact flux_log_term r (w 0 - velU g) (f (U + r • w)) (y := g w) hA rfl
    _ = dens f * r * entFlux (rescale U r f) := by
      rw [integral_const_mul,
        integral_sub (integrable_entFlux hg) (hc.1.const_mul (Real.log A)),
        integral_const_mul (Real.log A), hc.2, mul_zero, sub_zero]
      change dens f * (r * entFlux g) = dens f * r * entFlux g
      exact (mul_assoc _ _ _).symm

private lemma flux_integrable_nu {g : Vec3 → ℝ} (hg : VelFin g) (v : Vec3) :
    Integrable fun w : Vec3 => ‖v - w‖ * g w := by
  have hc : Continuous (fun w : Vec3 => ‖v - w‖) := by fun_prop
  refine flux_integrable_linear hg (fun w => ‖v - w‖) hc.measurable ‖v‖ ?_
  intro w
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_sub_le _ _

private lemma flux_coord_sub_velU_le_nu {g : Vec3 → ℝ} (hg : IsNormal g)
    (v : Vec3) : |v 0 - velU g| ≤ nu g v := by
  have h := flux_affine hg.fin hg.mass (v 0) (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  calc
    |v 0 - velU g| = ‖∫ w : Vec3, (v 0 - w 0) * g w‖ := by
      rw [h.2, Real.norm_eq_abs]
    _ ≤ ∫ w : Vec3, ‖(v 0 - w 0) * g w‖ :=
      norm_integral_le_integral_norm _
    _ ≤ nu g v := by
      unfold nu
      refine integral_mono h.1.norm (flux_integrable_nu hg.fin v) ?_
      intro w
      change ‖(v 0 - w 0) * g w‖ ≤ ‖v - w‖ * g w
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg w)]
      exact mul_le_mul_of_nonneg_right (flux_coord_le (v - w)) (hg.nonneg w)

private lemma flux_normal_integral_le {g : Vec3 → ℝ} (hg : IsNormal g) :
    ENNReal.ofReal |entFlux g| ≤
      ∫⁻ v, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|)) := by
  let F : Vec3 → ℝ := fun v => (v 0 - velU g) * (g v * Real.log (g v))
  have hi : Integrable F := integrable_entFlux hg.fin
  calc
    ENNReal.ofReal |entFlux g| ≤ ENNReal.ofReal (∫ v, ‖F v‖) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm F
    _ = ∫⁻ v, ENNReal.ofReal ‖F v‖ := by
      exact ofReal_integral_eq_lintegral_ofReal hi.norm
        (ae_of_all _ fun v => norm_nonneg (F v))
    _ ≤ ∫⁻ v, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|)) := by
      refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
      change ‖(v 0 - velU g) * (g v * Real.log (g v))‖ ≤
        nu g v * (g v * |Real.log (g v)|)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg.nonneg v)]
      exact mul_le_mul_of_nonneg_right (flux_coord_sub_velU_le_nu hg v)
        (mul_nonneg (hg.nonneg v) (abs_nonneg _))

/-- For normal `g`: `|∫ (v₁ - u) g log g dv| ≤ C (1 + 𝔇(g))`. -/
theorem entFlux_normal_le (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → ENNReal.ofReal |entFlux g| ≤ ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C, hC, hbound⟩ := dense_beams H
  refine ⟨C, hC, ?_⟩
  intro g hg
  exact (flux_normal_integral_le hg).trans (hbound g hg)

/-- **Corollary 7.3.** `ρ |∫ (v₁ - u) f log f dv| ≤ C (𝔇(f) + ρ² θ_b^{1/2})` with an absolute constant `C`, for every `f ≥ 0` with a
finite norm. Here `θ_b^{1/2} = r_b`. Without gas both sides are zero. -/
theorem flux_bound (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ f : Vec3 → ℝ, VelFin f →
      ENNReal.ofReal (dens f * |entFlux f|) ≤
        ENNReal.ofReal C * (entProd f + ENNReal.ofReal (dens f ^ 2 * bulkRadius f)) := by
  obtain ⟨C, hC, hbound⟩ := entFlux_normal_le H
  refine ⟨C, hC, ?_⟩
  intro f hf
  have hρ₀ : 0 ≤ dens f := integral_nonneg hf.nonneg
  rcases hρ₀.eq_or_lt with he | hρ
  · rw [← he, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  · have hr := bulkRadius_pos hf.nonneg hρ
    have hg := isNormal_bulkScale hf hρ
    have hs : dens f * |entFlux f| =
        (dens f ^ 2 * bulkRadius f) * |entFlux (bulkScale f)| := by
      rw [entFlux_rescale hf hρ (bulkCenter f) hr, abs_mul,
        abs_of_pos (mul_pos hρ hr)]
      unfold bulkScale
      ring
    rw [hs, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (dens f)) hr.le),
      entProd_bulkScale hf hρ]
    calc
      ENNReal.ofReal (dens f ^ 2 * bulkRadius f) * ENNReal.ofReal |entFlux (bulkScale f)| ≤
          ENNReal.ofReal (dens f ^ 2 * bulkRadius f) *
            (ENNReal.ofReal C * (1 + entProd (bulkScale f))) :=
        mul_le_mul_of_nonneg_left (hbound _ hg) bot_le
      _ = ENNReal.ofReal C *
          (ENNReal.ofReal (dens f ^ 2 * bulkRadius f) * entProd (bulkScale f) +
            ENNReal.ofReal (dens f ^ 2 * bulkRadius f)) := by
        ring

end GasFollowsEuler
