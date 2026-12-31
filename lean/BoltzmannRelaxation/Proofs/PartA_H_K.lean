-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import Mathlib.MeasureTheory.Function.ContinuousMapDense

public import Mathlib.MeasureTheory.Integral.MeanInequalities

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Conservation laws and the balance of the entropy

- `collision_exchange_lintegral`: the exchange of the velocities before and after a collision preserves `|v - w| dv dw dσ`.
- `lem_H` (Lemma 3.1 of the companion paper): conservation of mass, momentum and energy, and the inequality
  `H(f(t) | M) + ∫_a^t 𝔇(s) ds ≤ H(f(a) | M)` for solutions that are periodic in `x`, also with vacuum.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

/-! ### Helper lemmas: measure preservation, weights, and `C¹` chain rule for AC functions -/

lemma volume_torus1_univ : (volume : Measure Torus1) Set.univ = 1 := by
  simp

instance instIsProbabilityMeasureTorus1 : IsProbabilityMeasure (volume : Measure Torus1) :=
  ⟨volume_torus1_univ⟩

instance instIsFiniteMeasureSphereArea : IsFiniteMeasure sphereArea :=
  ⟨lt_of_eq_of_lt sphereArea_univ_eq ENNReal.ofReal_lt_top⟩

/-- Characteristic shift `shift1D s : (x, v) ↦ (x + s v₁, v)` preserves `volume` on `𝕋 × ℝ³`. -/
lemma shift1D_measurePreserving (s : ℝ) :
    MeasurePreserving (shift1D s) (volume : Measure (Torus1 × Vec3)) volume := by
  have hmeas : Measurable (shift1D s) := by
    unfold shift1D
    fun_prop
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmeas hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  have hpre : (fun x : Torus1 => (x, v)) ⁻¹' (shift1D s ⁻¹' A) =
      (fun x : Torus1 => x + ((s * v 0 : ℝ) : Torus1)) ⁻¹' ((fun x : Torus1 => (x, v)) ⁻¹' A) := by
    ext x; rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure Torus1) ((s * v 0 : ℝ) : Torus1)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

lemma shift1D_add (s t : ℝ) (xv : Torus1 × Vec3) :
    shift1D t (shift1D s xv) = shift1D (s + t) xv := by
  ext <;> simp [shift1D, add_assoc, add_mul]

lemma shift1D_zero (xv : Torus1 × Vec3) : shift1D 0 xv = xv := by
  ext <;> simp [shift1D]

/-- Characteristic shift `shift1D s` packaged as a `MeasurableEquiv`. -/
noncomputable def shift1DEquiv (s : ℝ) : (Torus1 × Vec3) ≃ᵐ (Torus1 × Vec3) where
  toFun := shift1D s
  invFun := shift1D (-s)
  left_inv := fun xv => by rw [shift1D_add, add_neg_cancel, shift1D_zero]
  right_inv := fun xv => by rw [shift1D_add, neg_add_cancel, shift1D_zero]
  measurable_toFun := (shift1D_measurePreserving s).measurable
  measurable_invFun := (shift1D_measurePreserving (-s)).measurable

lemma shift1DEquiv_mp (s : ℝ) :
    MeasurePreserving (shift1DEquiv s) (volume : Measure (Torus1 × Vec3)) volume :=
  shift1D_measurePreserving s

/-- `ang v ^ (-α)` is integrable on `ℝ³` whenever `α > 3`. -/
lemma lintegral_ang_rpow_neg_lt_top {α : ℝ} (hα : 3 < α) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α))) < ⊤ := by
  have hmeas : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-α) * ‖v‖)) := by
    unfold ang angR; fun_prop
  have hsplit : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α))) =
      ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-α) * ‖v‖) / ENNReal.ofReal ‖v‖ := by
    have hzero : (volume : Measure Vec3) {v : Vec3 | ¬v ≠ 0} = 0 := by
      simp
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hzero] with v hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hang_nn : 0 ≤ ang v ^ (-α) := Real.rpow_nonneg (le_of_lt (ang_pos v)) _
    rw [ENNReal.ofReal_mul hang_nn, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_ne_zero_iff.mpr hv0) ENNReal.ofReal_ne_top]
  rw [hsplit]
  have hrad := lintegral_div_norm_eq_sphere_radial (0 : Vec3)
    (fun v => ENNReal.ofReal (ang v ^ (-α) * ‖v‖)) hmeas
  simp only [zero_sub, norm_neg, zero_add] at hrad
  rw [hrad]
  have hinner : ∀ ω : Sphere2,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (ang (s • ω.1) ^ (-α) * ‖s • ω.1‖)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * angR s ^ (-α)) := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    have hnorm : ‖s • ω.1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs0), hω, mul_one]
    have hang : ang (s • ω.1) = angR s := by simp [ang, hnorm]
    rw [hnorm, hang, ← ENNReal.ofReal_mul (le_of_lt hs0)]
    congr 1; ring
  simp_rw [hinner]
  rw [lintegral_const, sphereArea_univ_eq]
  apply ENNReal.mul_lt_top _ ENNReal.ofReal_lt_top
  -- Split `Ioi 0` into `Ioc 0 1` and `Ioi 1`
  have hsplit_s : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * angR s ^ (-α))) ≤
      (∫⁻ s in Ioc (0 : ℝ) 1, 1) +
      ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ (2 - α)) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h2 : angR s ^ (-α) ≤ 1 := by
        calc angR s ^ (-α) ≤ angR s ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_angR s) (by linarith)
          _ = 1 := Real.rpow_zero _
      exact ENNReal.ofReal_le_one.mpr (by nlinarith [Real.rpow_nonneg (le_of_lt (angR_pos s)) (-α)])
    · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := lt_trans zero_lt_one hs
      have hs_ang : s ≤ angR s := by
        unfold angR
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq (le_of_lt hs0)).symm
          _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hpow : angR s ^ (-α) ≤ s ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hs0 hs_ang (by linarith)
      refine ENNReal.ofReal_le_ofReal ?_
      calc s ^ 2 * angR s ^ (-α) ≤ s ^ 2 * s ^ (-α) := by gcongr
        _ = s ^ ((2 : ℝ) + (-α)) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num
        _ = s ^ (2 - α) := by ring_nf
  refine lt_of_le_of_lt hsplit_s (ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩)
  have hint : IntegrableOn (fun s : ℝ => s ^ (2 - α)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ s ^ (2 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hs)) _
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral

lemma integrable_ang_rpow_neg {α : ℝ} (hα : 3 < α) :
    Integrable (fun v : Vec3 => ang v ^ (-α)) volume := by
  have hmeas : AEStronglyMeasurable (fun v : Vec3 => ang v ^ (-α)) volume :=
    (by unfold ang angR; fun_prop : Measurable fun v : Vec3 => ang v ^ (-α)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun v => Real.rpow_nonneg (le_of_lt (ang_pos v)) _)]
  exact lintegral_ang_rpow_neg_lt_top hα

lemma integrable_exp_neg_mul_sq_vec3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2)) volume := by
  have hdom : Integrable (fun v : Vec3 => (2 + 4 / a ^ 2) * ang v ^ (-4 : ℝ)) volume :=
    (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ang v ^ (4 : ℝ) = (1 + ‖v‖ ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, ang_sq]
  have h1 : (1 + ‖v‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖v‖ ^ 4 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 1)]
  have hexp : a ^ 2 * ‖v‖ ^ 4 / 2 ≤ Real.exp (a * ‖v‖ ^ 2) := by
    have h0 := Real.pow_div_factorial_le_exp (a * ‖v‖ ^ 2) (by positivity) 2
    have h0' : a ^ 2 * (‖v‖ ^ 2) ^ 2 / 2 ≤ Real.exp (a * ‖v‖ ^ 2) := by
      simpa [Nat.factorial, mul_pow] using h0
    linarith [show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 by ring]
  have hexp1 : 1 ≤ Real.exp (a * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
  have hmul : (1 + ‖v‖ ^ 2) ^ 2 ≤ (2 + 4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2) := by
    have ha2 : 0 < a ^ 2 := by positivity
    have h2 : 2 * ‖v‖ ^ 4 ≤ (4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
      linarith
    nlinarith
  have hneg : Real.exp (-a * ‖v‖ ^ 2) = (Real.exp (a * ‖v‖ ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hrpow : ang v ^ (-4 : ℝ) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (ang_pos v)), hsq]
  rw [hneg, hrpow]
  have hpos1 : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
  have hpos2 : 0 < Real.exp (a * ‖v‖ ^ 2) := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos2]
  have hdiv : 1 ≤ (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hpos1))
    rw [inv_mul_cancel₀ (ne_of_gt hpos1)] at this
    linarith [show ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * ((2 + 4 / a ^ 2) * Real.exp (a * ‖v‖ ^ 2)) =
      (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) by ring]
  linarith [show (2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * Real.exp (a * ‖v‖ ^ 2) =
    Real.exp (a * ‖v‖ ^ 2) * ((2 + 4 / a ^ 2) * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹) by ring]

/-! ### 1. Velocity-exchange symmetry (`collision_exchange_lintegral`) -/

/-- Center-of-mass + spherical-coordinate velocity-exchange symmetry for the hard-sphere collision
measure: `(v, w, σ) ↦ (v', w', σ')` preserves `|v - w| dv dw dσ`. -/
theorem collision_exchange_lintegral
    (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) := by
  -- Express any integral of this form in center-of-mass `(c, r, ω, σ)` coordinates:
  -- `v = c + (r/2) ω`, `w = c - (r/2) ω`, `v' = c + (r/2) σ`, `w' = c - (r/2) σ`.
  have hrewrite : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
      (sphereArea Set.univ)⁻¹ *
        ∫⁻ c : Vec3, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
          (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
            G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
              (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
            ∂sphereArea ∂sphereArea) := by
    intro G hG
    have hG_meas : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
        fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG.comp h2)
    -- Step 1: For fixed `v`, substitute `u = v - w` (`w = v - u`)
    have hstep1 : ∀ v : Vec3,
        (∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
        ∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb := by
      intro v
      rw [← lintegral_sub_left_eq_self (fun w : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ * G v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) v]
      congr 1; ext u; simp
    simp_rw [hstep1]
    -- Step 2: Swap `v` and `u`
    have hmeas_vu : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.2‖ *
          G p.1 (p.1 - p.2) (vPost p.1 (p.1 - p.2) σ.1) (wPost p.1 (p.1 - p.2) σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.2‖ *
            G p.1.1 (p.1.1 - p.1.2)
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1)
              (wPost p.1.1 (p.1.1 - p.1.2) p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.1, p.1.1 - p.1.2),
              (vPost p.1.1 (p.1.1 - p.1.2) p.2.1, wPost p.1.1 (p.1.1 - p.1.2) p.2.1))) := by
          unfold vPost wPost; fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_vu.aemeasurable]
    -- Step 3: For fixed `u`, substitute `v = c + (1/2) • u`
    have hstep3 : ∀ u : Vec3,
        (∫⁻ v : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb) =
        ∫⁻ c : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb := by
      intro u
      rw [← lintegral_add_right_eq_self (fun v : Vec3 => ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G v (v - u) (vPost v (v - u) σ.1) (wPost v (v - u) σ.1) ∂sphereProb)
          ((1 / 2 : ℝ) • u)]
      congr 1; ext c
      have h1 : c + (1 / 2 : ℝ) • u - u = c - (1 / 2 : ℝ) • u := by ext i; simp; ring
      have hsum : (1 / 2 : ℝ) • (c + (1 / 2 : ℝ) • u + (c - (1 / 2 : ℝ) • u)) = c := by
        ext i; simp; ring
      have hdiff : c + (1 / 2 : ℝ) • u - (c - (1 / 2 : ℝ) • u) = u := by ext i; simp; ring
      have h2 : vPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c + (‖u‖ / 2) • σ := by
        funext σ; unfold vPost; rw [hsum, hdiff]
      have h3 : wPost (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u) =
          fun σ => c - (‖u‖ / 2) • σ := by
        funext σ; unfold wPost; rw [hsum, hdiff]
      simp only [h1, h2, h3]
    simp_rw [hstep3]
    -- Step 4: Swap `u` and `c`, then convert `u` to spherical coordinates `(ω, r)`
    have hmeas_uc : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖p.1‖ *
          G (p.2 + (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)
            (p.2 + (‖p.1‖ / 2) • σ.1) (p.2 - (‖p.1‖ / 2) • σ.1) ∂sphereProb) := by
      have hm : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1‖ *
            G (p.1.2 + (1 / 2 : ℝ) • p.1.1) (p.1.2 - (1 / 2 : ℝ) • p.1.1)
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1) (p.1.2 - (‖p.1.1‖ / 2) • p.2.1)) := by
        have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1‖) := by fun_prop
        have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
            ((p.1.2 + (1 / 2 : ℝ) • p.1.1, p.1.2 - (1 / 2 : ℝ) • p.1.1),
              (p.1.2 + (‖p.1.1‖ / 2) • p.2.1, p.1.2 - (‖p.1.1‖ / 2) • p.2.1))) := by fun_prop
        exact h1.mul (hG.comp h2)
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_uc.aemeasurable]
    have hsph : ∀ c : Vec3,
        (∫⁻ u : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb) =
        (sphereArea Set.univ)⁻¹ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) *
            (∫⁻ ω : Sphere2, ∫⁻ σ : Sphere2,
              G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                (c + (r / 2) • σ.1) (c - (r / 2) • σ.1)
              ∂sphereArea ∂sphereArea) := by
      intro c
      have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
      let Φ : Vec3 → ℝ≥0∞ := fun u =>
        ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖u‖ *
            G (c + (1 / 2 : ℝ) • u) (c - (1 / 2 : ℝ) • u)
              (c + (‖u‖ / 2) • σ.1) (c - (‖u‖ / 2) • σ.1) ∂sphereProb
      have hcompl : (∫⁻ u : Vec3, Φ u) =
          ∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton 0).compl Φ]
        rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
        simp [hzero]
      rw [hcompl]
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
      have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
      rw [hdim] at hmp
      let e := homeomorphUnitSphereProd Vec3
      have heq :
          (∫⁻ u : ({(0 : Vec3)}ᶜ : Set Vec3), Φ u.1
            ∂((volume : Measure Vec3).comap Subtype.val)) =
          ∫⁻ p : Sphere2 × Ioi (0 : ℝ), Φ (p.2.1 • p.1.1)
            ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
        unfold sphereArea
        rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
        congr 1; ext u
        have hsmul : (e u).2.1 • (e u).1.1 = u.1 := congrArg Subtype.val (e.symm_apply_apply u)
        rw [hsmul]
      rw [heq]
      have hΦ_meas : Measurable Φ := by
        have hm : Measurable (fun p : Vec3 × Sphere2 =>
            ENNReal.ofReal ‖p.1‖ *
              G (c + (1 / 2 : ℝ) • p.1) (c - (1 / 2 : ℝ) • p.1)
                (c + (‖p.1‖ / 2) • p.2.1) (c - (‖p.1‖ / 2) • p.2.1)) := by
          have h1 : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖p.1‖) := by fun_prop
          have h2 : Measurable (fun p : Vec3 × Sphere2 =>
              ((c + (1 / 2 : ℝ) • p.1, c - (1 / 2 : ℝ) • p.1),
                (c + (‖p.1‖ / 2) • p.2.1, c - (‖p.1‖ / 2) • p.2.1))) := by fun_prop
          exact h1.mul (hG.comp h2)
        exact hm.lintegral_prod_right'
      have hcomp_meas : Measurable (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) :=
        hΦ_meas.comp (measurable_snd.subtypeVal.smul measurable_fst.subtypeVal)
      rw [lintegral_prod_symm (fun p : Sphere2 × Ioi (0 : ℝ) => Φ (p.2.1 • p.1.1)) hcomp_meas.aemeasurable]
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
      · simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ ω : Sphere2, Φ (r • ω.1) ∂sphereArea)]
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have hinner : ∀ ω : Sphere2,
            Φ (r • ω.1) = (sphereArea Set.univ)⁻¹ * (ENNReal.ofReal r *
              ∫⁻ σ : Sphere2,
                G (c + (r / 2) • ω.1) (c - (r / 2) • ω.1)
                  (c + (r / 2) • σ.1) (c - (r / 2) • σ.1) ∂sphereArea) := by
          intro ω
          have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
          have hnorm : ‖r • ω.1‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr0), hω, mul_one]
          have hsmul : (1 / 2 : ℝ) • (r • ω.1) = (r / 2) • ω.1 := by
            rw [smul_smul]; congr 1; ring
          dsimp only [Φ]
          unfold sphereProb
          rw [lintegral_smul_measure]
          simp only [hnorm, hsmul, smul_eq_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hr3 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r = ENNReal.ofReal (r ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)) (sphereArea Set.univ)⁻¹,
          mul_assoc (sphereArea Set.univ)⁻¹, ← mul_assoc (ENNReal.ofReal (r ^ 2)), hr3]
      · fun_prop
      · exact hcomp_meas.lintegral_prod_left'
    simp_rw [hsph]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr sphereArea_univ_ne_zero)]
  -- Apply `hrewrite` to both `F` and `F_swap`, then swap `ω` and `σ`!
  let Fswap : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun v w v' w' => F v' w' v w
  have hFswap : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Fswap p.1.1 p.1.2 p.2.1 p.2.2) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  rw [hrewrite F hF, hrewrite Fswap hFswap]
  congr 1; congr 1; ext c; congr 1; ext r; congr 1
  have hm : Measurable (fun p : Sphere2 × Sphere2 =>
      F (c + (r / 2) • p.1.1) (c - (r / 2) • p.1.1)
        (c + (r / 2) • p.2.1) (c - (r / 2) • p.2.1)) := by
    have h1 : Measurable (fun p : Sphere2 × Sphere2 =>
        ((c + (r / 2) • p.1.1, c - (r / 2) • p.1.1),
          (c + (r / 2) • p.2.1, c - (r / 2) • p.2.1))) := by fun_prop
    exact hF.comp h1
  exact lintegral_lintegral_swap hm.aemeasurable

/-- `v ↔ w` swap symmetry for the hard-sphere collision measure (sending `σ ↦ -σ`). -/
theorem collision_swap_vw_lintegral
    (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F w v (wPost v w σ.1) (vPost v w σ.1) ∂sphereProb) := by
  have hm : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖p.1 - p.2‖ *
        F p.1 p.2 (vPost p.1 p.2 σ.1) (wPost p.1 p.2 σ.1) ∂sphereProb) := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖p.1.1 - p.1.2‖) := by
      fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    exact (h1.mul (hF.comp h2)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1; ext v; congr 1; ext w
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
    refine ⟨hmp_area.measurable, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1; exact hmp_area.map_eq
    · exact hmp_area.measurable.aemeasurable
  have hfn : Measurable (fun σ : Sphere2 =>
      ENNReal.ofReal ‖w - v‖ * F w v (vPost w v σ.1) (wPost w v σ.1)) := by
    have h1 : Measurable (fun _ : Sphere2 => ENNReal.ofReal ‖w - v‖) := measurable_const
    have h2 : Measurable (fun σ : Sphere2 => ((w, v), (vPost w v σ.1, wPost w v σ.1))) := by
      unfold vPost wPost; fun_prop
    exact h1.mul (hF.comp h2)
  rw [← hmp_prob.lintegral_comp hfn]
  congr 1; ext σ
  have hnorm : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
  have hv : vPost w v (-σ.1) = wPost v w σ.1 := by
    unfold vPost wPost; rw [hnorm, add_comm w v, smul_neg, ← sub_eq_add_neg]
  have hw : wPost w v (-σ.1) = vPost v w σ.1 := by
    unfold vPost wPost; rw [hnorm, add_comm w v, smul_neg, sub_neg_eq_add]
  rw [hnorm, hv, hw]

/-! ### 2. `C¹` chain rule for absolutely continuous primitives `g(s) = g(a) + ∫_a^s q` -/

/-- If `g(s) = g(a) + ∫_a^s q` with `q` integrable on `[a, t]` and `g(s) ∈ [c, B]` on `[a, t]`,
and `Ψ` is `C¹` with derivative `Ψ'` continuous on `[c/2, B + c/2]`, then
`Ψ (g t) - Ψ (g a) = ∫_a^t Ψ' (g s) * q s ds`. -/
theorem ac_comp_sub_eq_integral
    {a t c B : ℝ} (hat : a ≤ t) (hc : 0 < c) (hcB : c ≤ B)
    {g q Ψ Ψ' : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a t)
    (hg : ∀ s ∈ Icc a t, g s = g a + ∫ τ in a..s, q τ)
    (hgb : ∀ s ∈ Icc a t, c ≤ g s ∧ g s ≤ B)
    (hΨ : ∀ y ∈ Icc (c / 2) (B + c / 2), HasDerivAt Ψ (Ψ' y) y)
    (hΨ'_cont : ContinuousOn Ψ' (Icc (c / 2) (B + c / 2))) :
    Ψ (g t) - Ψ (g a) = ∫ s in a..t, Ψ' (g s) * q s := by
  -- Extend `q` by `0` outside `Icc a t` to get a globally integrable function `q0`
  let q0 : ℝ → ℝ := Set.indicator (Icc a t) q
  have hq0_int : Integrable q0 volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hq
  -- For every `n`, pick a continuous compactly supported `qn` with `∫ |q0 - qn| ≤ δ / (n + 1)`
  let δ : ℝ := min (c / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have happrox : ∀ n : ℕ, ∃ qn : ℝ → ℝ, HasCompactSupport qn ∧ Continuous qn ∧
      (∫ τ : ℝ, ‖q0 τ - qn τ‖) ≤ δ / (n + 1 : ℝ) := by
    intro n
    have hε : 0 < δ / (n + 1 : ℝ) := by positivity
    obtain ⟨qn, hcs, hle, hcont, _⟩ := hq0_int.exists_hasCompactSupport_integral_sub_le hε
    exact ⟨qn, hcs, hcont, by simpa [Real.norm_eq_abs, norm_sub_rev] using hle⟩
  choose qn hqn_cs hqn_cont hqn_err using happrox
  let gn : ℕ → ℝ → ℝ := fun n s => g a + ∫ τ in a..s, qn n τ
  -- Uniform bound `|gn n s - g s| ≤ δ / (n + 1)` on `Icc a t`
  have hgn_dist : ∀ n : ℕ, ∀ s ∈ Icc a t, |gn n s - g s| ≤ δ / (n + 1 : ℝ) := by
    intro n s hs
    rw [hg s hs]
    dsimp [gn]
    have hsub : (g a + ∫ τ in a..s, qn n τ) - (g a + ∫ τ in a..s, q τ) =
        ∫ τ in a..s, (qn n τ - q τ) := by
      have hs_u : s ∈ uIcc a t := by rwa [uIcc_of_le hat]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hqn_cont n).intervalIntegrable _ _) (hq.mono_set (uIcc_subset_uIcc_left hs_u))]
    rw [hsub, intervalIntegral.integral_of_le hs.1]
    have hq_int_n : Integrable (qn n) volume := (hqn_cont n).integrable_of_hasCompactSupport (hqn_cs n)
    have hdiff_int : Integrable (fun τ => ‖q0 τ - qn n τ‖) volume := (hq0_int.sub hq_int_n).norm
    have heq_Ioc : ∀ τ ∈ Ioc a s, qn n τ - q τ = -(q0 τ - qn n τ) := by
      intro τ hτ
      have hmem : τ ∈ Icc a t := ⟨le_of_lt hτ.1, le_trans hτ.2 hs.2⟩
      simp [q0, hmem]
    calc |∫ τ in Ioc a s, (qn n τ - q τ)|
        = ‖∫ τ in Ioc a s, (qn n τ - q τ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in Ioc a s, ‖qn n τ - q τ‖ := norm_integral_le_integral_norm _
      _ = ∫ τ in Ioc a s, ‖q0 τ - qn n τ‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
          rw [heq_Ioc τ hτ, norm_neg]
      _ ≤ ∫ τ : ℝ, ‖q0 τ - qn n τ‖ :=
          setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ δ / (n + 1 : ℝ) := hqn_err n
  -- `gn n s ∈ Icc (c/2) (B + c/2)` for all `n` and `s ∈ Icc a t`
  have hgn_mem : ∀ n : ℕ, ∀ s ∈ Icc a t, gn n s ∈ Icc (c / 2) (B + c / 2) := by
    intro n s hs
    have hd := hgn_dist n s hs
    have hδ_le : δ / (n + 1 : ℝ) ≤ c / 2 := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
      calc δ / (n + 1 : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left (le_of_lt hδ) zero_lt_one h1
        _ = δ := div_one _
        _ ≤ c / 2 := min_le_left _ _
    have hdist : |gn n s - g s| ≤ c / 2 := le_trans hd hδ_le
    rw [abs_le] at hdist
    have hgs := hgb s hs
    exact ⟨by linarith, by linarith⟩
  -- FTC for `Ψ ∘ gn n` on `[a, t]`
  have hftc : ∀ n : ℕ, Ψ (gn n t) - Ψ (gn n a) = ∫ s in a..t, Ψ' (gn n s) * qn n s := by
    intro n
    have hgn_cont : Continuous (gn n) := by
      refine continuous_const.add ?_
      exact intervalIntegral.continuous_primitive (fun x y => (hqn_cont n).intervalIntegrable x y) a
    have hderiv : ∀ s ∈ uIcc a t, HasDerivAt (fun τ => Ψ (gn n τ)) (Ψ' (gn n s) * qn n s) s := by
      intro s hs
      rw [uIcc_of_le hat] at hs
      have h1 : HasDerivAt (gn n) (qn n s) s := by
        have hi := intervalIntegral.integral_hasDerivAt_right
          ((hqn_cont n).intervalIntegrable a s)
          ((hqn_cont n).stronglyMeasurableAtFilter volume (𝓝 s))
          (hqn_cont n).continuousAt
        simpa [gn] using hi.const_add (g a)
      exact (hΨ (gn n s) (hgn_mem n s hs)).comp s h1
    have hint : IntervalIntegrable (fun s => Ψ' (gn n s) * qn n s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hat]
      exact (hΨ'_cont.comp hgn_cont.continuousOn (fun s hs => hgn_mem n s hs)).mul
        (hqn_cont n).continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  -- Compactness of `K = Icc (c/2) (B + c/2)` gives bound `M'` and uniform continuity of `Ψ'`
  let K : Set ℝ := Icc (c / 2) (B + c / 2)
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨c, by linarith, by linarith⟩
  obtain ⟨M', hM'⟩ := hK_comp.exists_bound_of_continuousOn hΨ'_cont
  have hM'0 : 0 ≤ max M' 0 := le_max_right _ _
  have hΨ'_uc : UniformContinuousOn Ψ' K := hK_comp.uniformContinuousOn_of_continuous hΨ'_cont
  -- Limit of LHS: `Ψ (gn n t) - Ψ (gn n a) → Ψ (g t) - Ψ (g a)`
  have hlhs : Tendsto (fun n => Ψ (gn n t) - Ψ (gn n a)) atTop (nhds (Ψ (g t) - Ψ (g a))) := by
    have hgna : ∀ n, gn n a = g a := fun n => by simp [gn]
    simp_rw [hgna]
    have hgt : Tendsto (fun n => gn n t) atTop (nhds (g t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (δ / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 : δ / (n + 1 : ℝ) < ε := by
        have hpos : (0 : ℝ) < n + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hN' : δ / ε < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have := (div_lt_iff₀ hε).mp hN'
        linarith
      exact lt_of_le_of_lt (hgn_dist n t ⟨hat, le_rfl⟩) h1
    have hΨ_cont : ContinuousAt Ψ (g t) :=
      (hΨ (g t) ⟨by linarith [(hgb t ⟨hat, le_rfl⟩).1], by linarith [(hgb t ⟨hat, le_rfl⟩).2]⟩).continuousAt
    exact (hΨ_cont.tendsto.comp hgt).sub tendsto_const_nhds
  -- Limit of RHS: `∫ s in a..t, Ψ' (gn n s) * qn n s → ∫ s in a..t, Ψ' (g s) * q s`
  have hrhs : Tendsto (fun n => ∫ s in a..t, Ψ' (gn n s) * qn n s) atTop
      (nhds (∫ s in a..t, Ψ' (g s) * q s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hq_norm_int : IntegrableOn (fun s => ‖q s‖) (Ioc a t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq).norm
    let Qnorm : ℝ := ∫ s in Ioc a t, ‖q s‖
    have hQnorm0 : 0 ≤ Qnorm := setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)
    -- Uniform continuity of `Ψ'` on `K`
    have hε1 : 0 < ε / (2 * (Qnorm + 1)) := by positivity
    rw [Metric.uniformContinuousOn_iff] at hΨ'_uc
    obtain ⟨η, hη, hΨ'_η⟩ := hΨ'_uc (ε / (2 * (Qnorm + 1))) hε1
    obtain ⟨N1, hN1⟩ := exists_nat_gt (δ / η)
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((max M' 0 + 1) * δ / (ε / 2))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hdist_lt_η : δ / (n + 1 : ℝ) < η := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : δ / η < (n + 1 : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast Nat.le_succ_of_le hn1)
      linarith [(div_lt_iff₀ hη).mp h1]
    have herr_lt : (max M' 0) * (δ / (n + 1 : ℝ)) < ε / 2 := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h1 : (max M' 0 + 1) * δ / (ε / 2) < (n + 1 : ℝ) :=
        lt_of_lt_of_le hN2 (by exact_mod_cast Nat.le_succ_of_le hn2)
      have h2 := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h1
      have h3 : (max M' 0) * δ < (ε / 2) * (n + 1 : ℝ) := by nlinarith
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      linarith
    have hg_cont_Icc : ContinuousOn g (Icc a t) := by
      have hq_on : IntegrableOn q (uIcc a t) volume := by
        rw [uIcc_of_le hat]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hq
      have hc : ContinuousOn (fun s => g a + ∫ τ in a..s, q τ) (uIcc a t) :=
        continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hq_on)
      rw [uIcc_of_le hat] at hc
      exact hc.congr (fun s hs => hg s hs)
    have hgn_cont : Continuous (gn n) :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun x y => (hqn_cont n).intervalIntegrable x y) a)
    have hint1 : IntegrableOn (fun s => Ψ' (gn n s) * qn n s) (Ioc a t) volume :=
      ((hΨ'_cont.comp hgn_cont.continuousOn (fun s hs => hgn_mem n s hs)).mul
        (hqn_cont n).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s => Ψ' (g s) * q s) (Ioc a t) volume := by
      have hPsi_meas : AEStronglyMeasurable (fun s => Ψ' (g s)) (volume.restrict (Ioc a t)) :=
        ((hΨ'_cont.comp hg_cont_Icc (fun s hs => ⟨by linarith [(hgb s hs).1], by linarith [(hgb s hs).2]⟩)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hq_int_Ioc : IntegrableOn q (Ioc a t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hq
      refine (hq_int_Ioc.norm.const_mul (max M' 0)).mono' (hPsi_meas.mul hq_int_Ioc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc a t := Ioc_subset_Icc_self hs
      have hgs_mem : g s ∈ K := ⟨by linarith [(hgb s hs').1], by linarith [(hgb s hs').2]⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hM' (g s) hgs_mem) (le_max_left _ _)) (norm_nonneg _)
    rw [Real.dist_eq, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat,
      ← integral_sub hint1 hint2]
    have hq_int_n : Integrable (qn n) volume := (hqn_cont n).integrable_of_hasCompactSupport (hqn_cs n)
    have hdiff_int : Integrable (fun τ => ‖q0 τ - qn n τ‖) volume := (hq0_int.sub hq_int_n).norm
    have hdom_int : IntegrableOn (fun s => max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖)
        (Ioc a t) volume :=
      (hdiff_int.integrableOn.const_mul _).add (hq_norm_int.const_mul _)
    have hpt : ∀ s ∈ Ioc a t,
        ‖Ψ' (gn n s) * qn n s - Ψ' (g s) * q s‖ ≤
          max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖ := by
      intro s hs
      have hs' : s ∈ Icc a t := Ioc_subset_Icc_self hs
      have hgs_mem : g s ∈ K := ⟨by linarith [(hgb s hs').1], by linarith [(hgb s hs').2]⟩
      have hgns_mem : gn n s ∈ K := hgn_mem n s hs'
      have hdecomp : Ψ' (gn n s) * qn n s - Ψ' (g s) * q s =
          Ψ' (gn n s) * (qn n s - q s) + (Ψ' (gn n s) - Ψ' (g s)) * q s := by ring
      rw [hdecomp]
      have h1 : ‖Ψ' (gn n s)‖ ≤ max M' 0 := le_trans (hM' _ hgns_mem) (le_max_left _ _)
      have h2 : ‖qn n s - q s‖ = ‖q0 s - qn n s‖ := by
        simp only [q0, Set.indicator_of_mem hs', norm_sub_rev]
      have h3 : ‖Ψ' (gn n s) - Ψ' (g s)‖ ≤ ε / (2 * (Qnorm + 1)) := by
        rw [← dist_eq_norm]
        refine le_of_lt (hΨ'_η (gn n s) hgns_mem (g s) hgs_mem ?_)
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hgn_dist n s hs') hdist_lt_η
      calc ‖Ψ' (gn n s) * (qn n s - q s) + (Ψ' (gn n s) - Ψ' (g s)) * q s‖
          ≤ ‖Ψ' (gn n s) * (qn n s - q s)‖ + ‖(Ψ' (gn n s) - Ψ' (g s)) * q s‖ := norm_add_le _ _
        _ = ‖Ψ' (gn n s)‖ * ‖qn n s - q s‖ + ‖Ψ' (gn n s) - Ψ' (g s)‖ * ‖q s‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖ := by
            rw [h2]; gcongr
    calc |∫ s in Ioc a t, (Ψ' (gn n s) * qn n s - Ψ' (g s) * q s)|
        = ‖∫ s in Ioc a t, (Ψ' (gn n s) * qn n s - Ψ' (g s) * q s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Ioc a t, ‖Ψ' (gn n s) * qn n s - Ψ' (g s) * q s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc a t, (max M' 0 * ‖q0 s - qn n s‖ + (ε / (2 * (Qnorm + 1))) * ‖q s‖) :=
          setIntegral_mono_on (hint1.sub hint2).norm hdom_int measurableSet_Ioc hpt
      _ = max M' 0 * (∫ s in Ioc a t, ‖q0 s - qn n s‖) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          rw [integral_add (hdiff_int.integrableOn.const_mul _) (hq_norm_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ max M' 0 * (∫ s : ℝ, ‖q0 s - qn n s‖) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ => norm_nonneg _)) hM'0)
            le_rfl
      _ ≤ max M' 0 * (δ / (n + 1 : ℝ)) + (ε / (2 * (Qnorm + 1))) * Qnorm := by
          gcongr; exact hqn_err n
      _ < ε / 2 + ε / 2 := by
          have h2 : (ε / (2 * (Qnorm + 1))) * Qnorm < ε / 2 := by
            have hQ1 : 0 < Qnorm + 1 := by linarith
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith
          linarith
      _ = ε := by ring
  have heq : ∀ n, Ψ (gn n t) - Ψ (gn n a) = ∫ s in a..t, Ψ' (gn n s) * qn n s := hftc
  exact tendsto_nhds_unique (hlhs.congr heq) hrhs

/-! ### 3. Galilean shift -/

lemma ang_add_le_mul (v u : Vec3) :
    ang (v + u) ≤ Real.sqrt (2 + 2 * ‖u‖ ^ 2) * ang v := by
  have h1 : 1 + ‖v + u‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
    have htri : ‖v + u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have := norm_add_le v u
      nlinarith [norm_nonneg v, norm_nonneg u, norm_nonneg (v + u), sq_nonneg (‖v‖ - ‖u‖)]
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖u‖]
  unfold ang angR
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h1

lemma Q_comp_add_right (g : Vec3 → ℝ) (u v : Vec3) :
    Q (fun w => g (w + u)) v = Q g (v + u) := by
  unfold Q Qplus nu
  have h1 : ∀ w : Vec3, (∫ σ : Sphere2,
      ‖v - w‖ * (g (vPost v w σ.1 + u) * g (wPost v w σ.1 + u)) ∂sphereProb) =
      ∫ σ : Sphere2,
        ‖(v + u) - (w + u)‖ * (g (vPost (v + u) (w + u) σ.1) * g (wPost (v + u) (w + u) σ.1)) ∂sphereProb := by
    intro w
    congr 1; ext σ
    have hdiff : v + u - (w + u) = v - w := by abel
    have hv : vPost (v + u) (w + u) σ.1 = vPost v w σ.1 + u := by
      unfold vPost; rw [hdiff]; module
    have hw : wPost (v + u) (w + u) σ.1 = wPost v w σ.1 + u := by
      unfold wPost; rw [hdiff]; module
    rw [hdiff, hv, hw]
  simp_rw [h1]
  rw [integral_add_right_eq_self (fun w : Vec3 => ∫ σ : Sphere2,
    ‖(v + u) - w‖ * (g (vPost (v + u) w σ.1) * g (wPost (v + u) w σ.1)) ∂sphereProb) u]
  have h2 : (∫ w : Vec3, ‖v - w‖ * g (w + u)) = ∫ w : Vec3, ‖(v + u) - w‖ * g w := by
    have : ∀ w : Vec3, ‖v - w‖ * g (w + u) = ‖(v + u) - (w + u)‖ * g (w + u) := by
      intro w; rw [show v + u - (w + u) = v - w by abel]
    simp_rw [this]
    exact integral_add_right_eq_self (fun w : Vec3 => ‖(v + u) - w‖ * g w) u
  rw [h2]

/-! ### 4. Symmetrization of Bochner collision integrals & H-theorem (`lem:H`) -/

/-- Nonnegativity of the relative-entropy integrand `y log(y / m) - y + m ≥ 0` for `y ≥ 0, m > 0`. -/
lemma relEntropy_integrand_nonneg {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    0 ≤ y * Real.log (y / m) - y + m := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [le_of_lt hm]
  · have h := Real.log_le_sub_one_of_pos (div_pos hm hypos)
    have hlog : Real.log (m / y) = -Real.log (y / m) := by
      rw [Real.log_div (ne_of_gt hm) (ne_of_gt hypos),
        Real.log_div (ne_of_gt hypos) (ne_of_gt hm)]
      ring
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hypos)
    have hdiv : y * (m / y - 1) = m - y := by field_simp
    linarith

/-- Lower semicontinuity of `dissipTerm` on `[0, ∞)²` along strictly positive sequences. -/
lemma dissipTerm_lsc {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    {yn zn : ℕ → ℝ} (hyn : ∀ n, 0 < yn n) (hzn : ∀ n, 0 < zn n)
    (hy_lim : Tendsto yn atTop (nhds y)) (hz_lim : Tendsto zn atTop (nhds z)) :
    dissipTerm y z ≤ liminf (fun n => dissipTerm (yn n) (zn n)) atTop := by
  have hd_pos : ∀ n, dissipTerm (yn n) (zn n) =
      ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) := by
    intro n
    unfold dissipTerm
    rw [ite_eq_right (by intro h; linarith [hyn n, h.1]),
      ite_eq_right (by intro h; rcases h with h | h <;> linarith [hyn n, hzn n])]
  simp_rw [hd_pos]
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · simp [dissipTerm]
    · -- `y = 0, z > 0`: `dissipTerm 0 z = ⊤` and `(yn - zn) * log(yn / zn) → +∞`
      have htop : dissipTerm 0 z = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_left (Or.inl le_rfl)]
      rw [htop, top_le_iff]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hratio : Tendsto (fun n => yn n / zn n) atTop (nhdsWithin 0 (Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [Pi.div_def] using hy_lim.div hz_lim (ne_of_gt hzpos),
            Eventually.of_forall fun n => div_pos (hyn n) (hzn n)⟩
        have hlog : Tendsto (fun n => Real.log (yn n / zn n)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hratio
        have hdiff : ∀ᶠ n in atTop, zn n - yn n ≥ z / 2 := by
          have hsub : Tendsto (fun n => zn n - yn n) atTop (nhds z) := by
            simpa using hz_lim.sub hy_lim
          exact hsub.eventually (Ici_mem_nhds (by linarith))
        have hlog_big : ∀ᶠ n in atTop, Real.log (yn n / zn n) ≤ -(2 * ((M : ℝ) + 1) / z) :=
          hlog.eventually (eventually_le_atBot _)
        filter_upwards [hdiff, hlog_big] with n h1 h2
        have hprod : (M : ℝ) + 1 ≤ (yn n - zn n) * Real.log (yn n / zn n) := by
          have hneg_log : 2 * ((M : ℝ) + 1) / z ≤ -Real.log (yn n / zn n) := by linarith
          have hmul : (z / 2) * (2 * ((M : ℝ) + 1) / z) ≤ (zn n - yn n) * (-Real.log (yn n / zn n)) := by
            exact mul_le_mul h1 hneg_log (by positivity) (by linarith)
          have hsimp : (z / 2) * (2 * ((M : ℝ) + 1) / z) = (M : ℝ) + 1 := by field_simp
          nlinarith
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          _ < ENNReal.ofReal ((M : ℝ) + 1) :=
              ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
          _ ≤ ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) :=
              ENNReal.ofReal_le_ofReal hprod
      exact htend.liminf_eq
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · -- `y > 0, z = 0`: symmetric!
      have htop : dissipTerm y 0 = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]), ite_eq_left (Or.inr le_rfl)]
      rw [htop, top_le_iff]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hinv : Tendsto (fun n => zn n / yn n) atTop (nhdsWithin 0 (Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [Pi.div_def] using hz_lim.div hy_lim (ne_of_gt hypos),
            Eventually.of_forall fun n => div_pos (hzn n) (hyn n)⟩
        have hlog_neg : Tendsto (fun n => Real.log (zn n / yn n)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hinv
        have hdiff : ∀ᶠ n in atTop, yn n - zn n ≥ y / 2 := by
          have hsub : Tendsto (fun n => yn n - zn n) atTop (nhds y) := by
            simpa using hy_lim.sub hz_lim
          exact hsub.eventually (Ici_mem_nhds (by linarith))
        have hlog_big : ∀ᶠ n in atTop, Real.log (zn n / yn n) ≤ -(2 * ((M : ℝ) + 1) / y) :=
          hlog_neg.eventually (eventually_le_atBot _)
        filter_upwards [hdiff, hlog_big] with n h1 h2
        have hlog_eq : Real.log (yn n / zn n) = -Real.log (zn n / yn n) := by
          rw [Real.log_div (ne_of_gt (hyn n)) (ne_of_gt (hzn n)),
            Real.log_div (ne_of_gt (hzn n)) (ne_of_gt (hyn n))]
          ring
        have hprod : (M : ℝ) + 1 ≤ (yn n - zn n) * Real.log (yn n / zn n) := by
          rw [hlog_eq]
          have hneg_log : 2 * ((M : ℝ) + 1) / y ≤ -Real.log (zn n / yn n) := by linarith
          have hmul : (y / 2) * (2 * ((M : ℝ) + 1) / y) ≤ (yn n - zn n) * (-Real.log (zn n / yn n)) :=
            mul_le_mul h1 hneg_log (by positivity) (by linarith)
          have hsimp : (y / 2) * (2 * ((M : ℝ) + 1) / y) = (M : ℝ) + 1 := by field_simp
          linarith
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          _ < ENNReal.ofReal ((M : ℝ) + 1) :=
              ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
          _ ≤ ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) :=
              ENNReal.ofReal_le_ofReal hprod
      exact htend.liminf_eq
    · -- `y > 0, z > 0`: continuous limit
      have hd : dissipTerm y z = ENNReal.ofReal ((y - z) * Real.log (y / z)) := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]),
          ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
      rw [hd]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds (ENNReal.ofReal ((y - z) * Real.log (y / z)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (hy_lim.sub hz_lim).mul
          ((Real.continuousAt_log (ne_of_gt (div_pos hypos hzpos))).tendsto.comp
            (hy_lim.div hz_lim (ne_of_gt hzpos)))
      rw [htend.liminf_eq]

/-- Product measure `dv dw dσ` on `(ℝ³ × ℝ³) × 𝕊²`. -/
noncomputable abbrev collMeasure : Measure ((Vec3 × Vec3) × Sphere2) :=
  ((volume : Measure Vec3).prod volume).prod sphereProb

/-- Bochner-integral velocity-exchange symmetry on `collMeasure`. -/
lemma collision_exchange_integral
    (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (hH_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H p.1.1 p.1.2 p.2.1 p.2.2))
    (hH_int : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure) :
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 ∂collMeasure) := by
  -- Helper for nonnegative `G`: `∫ ‖v-w‖ G v w v' w' = ∫ ‖v-w‖ G v' w' v w`
  have hnonneg : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∀ v w v' w', 0 ≤ G v w v' w') →
      (∫ p : (Vec3 × Vec3) × Sphere2,
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
      (∫ p : (Vec3 × Vec3) × Sphere2,
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 ∂collMeasure) := by
    intro G hG_meas hG_nn
    have hm1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    have hm2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1), (p.1.1, p.1.2))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))
        hm1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))
        hm2.aestronglyMeasurable]
    congr 1
    unfold collMeasure
    have hm1' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
          G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1))) :=
      ENNReal.measurable_ofReal.comp hm1
    have hm2' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
          G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2)) :=
      ENNReal.measurable_ofReal.comp hm2
    rw [lintegral_prod _ hm1'.aemeasurable, lintegral_prod _ hm2'.aemeasurable,
      lintegral_prod _ hm1'.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ hm2'.lintegral_prod_right'.aemeasurable]
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal (G v w v' w'))
      (ENNReal.measurable_ofReal.comp hG_meas)
  -- Split `H = H_+ - H_-`
  let Hp : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => max (H v w v' w') 0
  let Hm : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => max (-H v w v' w') 0
  have hHp_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Hp p.1.1 p.1.2 p.2.1 p.2.2) :=
    hH_meas.max measurable_const
  have hHm_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => Hm p.1.1 p.1.2 p.2.1 p.2.2) :=
    hH_meas.neg.max measurable_const
  have hsplit : ∀ v w v' w', H v w v' w' = Hp v w v' w' - Hm v w v' w' := fun v w v' w' => by
    dsimp [Hp, Hm]; rcases le_total (H v w v' w') 0 with h | h <;> simp [h]
  have hHp_int1 : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * Hp p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    refine hH_int.norm.mono' (h1.mul (hHp_meas.comp h2)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
  have hHm_int1 : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * Hm p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
      unfold vPost wPost; fun_prop
    refine hH_int.norm.mono' (h1.mul (hHm_meas.comp h2)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)), norm_mul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (norm_nonneg _)
  -- Integrability of the swapped `Hp` and `Hm` follows from `collision_exchange_lintegral`!
  have hswap_int : ∀ (G : Vec3 → Vec3 → Vec3 → Vec3 → ℝ),
      Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => G p.1.1 p.1.2 p.2.1 p.2.2) →
      (∀ v w v' w', 0 ≤ G v w v' w') →
      Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure →
      Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) collMeasure := by
    intro G hG_meas hG_nn hG_int
    have hm1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((p.1.1, p.1.2), (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    have hm2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
        ‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) := by
      have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ((vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1), (p.1.1, p.1.2))) := by
        unfold vPost wPost; fun_prop
      exact h1.mul (hG_meas.comp h2)
    refine ⟨hm2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))]
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun p => mul_nonneg (norm_nonneg _) (hG_nn _ _ _ _))).mp hG_int.hasFiniteIntegral
    have heq : (∫⁻ p : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ * G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) ∂collMeasure) =
      (∫⁻ p : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖p.1.1 - p.1.2‖ * G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) ∂collMeasure) := by
      unfold collMeasure
      have hm1' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
            G p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1))) :=
        ENNReal.measurable_ofReal.comp hm1
      have hm2' : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖p.1.1 - p.1.2‖ *
            G (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2)) :=
        ENNReal.measurable_ofReal.comp hm2
      rw [lintegral_prod _ hm2'.aemeasurable, lintegral_prod _ hm1'.aemeasurable,
        lintegral_prod _ hm2'.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm1'.lintegral_prod_right'.aemeasurable]
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
      exact (collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal (G v w v' w'))
        (ENNReal.measurable_ofReal.comp hG_meas)).symm
    rwa [heq]
  have hHp_int2 := hswap_int Hp hHp_meas (fun _ _ _ _ => le_max_right _ _) hHp_int1
  have hHm_int2 := hswap_int Hm hHm_meas (fun _ _ _ _ => le_max_right _ _) hHm_int1
  have hrew1 : (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) =
      fun p => ‖p.1.1 - p.1.2‖ * Hp p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) -
        ‖p.1.1 - p.1.2‖ * Hm p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) := by
    ext p; rw [hsplit, mul_sub]
  have hrew2 : (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2) =
      fun p => ‖p.1.1 - p.1.2‖ * Hp (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 -
        ‖p.1.1 - p.1.2‖ * Hm (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) p.1.1 p.1.2 := by
    ext p; rw [hsplit, mul_sub]
  rw [hrew1, hrew2, integral_sub hHp_int1 hHm_int1, integral_sub hHp_int2 hHm_int2,
    hnonneg Hp hHp_meas (fun _ _ _ _ => le_max_right _ _),
    hnonneg Hm hHm_meas (fun _ _ _ _ => le_max_right _ _)]

/-- Bochner-integral `v ↔ w` swap symmetry on `collMeasure`. -/
lemma collision_swap_vw_integral
    (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (_hH_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H p.1.1 p.1.2 p.2.1 p.2.2))
    (_hH_int : Integrable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1)) collMeasure) :
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.1 p.1.2 (vPost p.1.1 p.1.2 p.2.1) (wPost p.1.1 p.1.2 p.2.1) ∂collMeasure) =
    (∫ p : (Vec3 × Vec3) × Sphere2,
      ‖p.1.1 - p.1.2‖ * H p.1.2 p.1.1 (wPost p.1.1 p.1.2 p.2.1) (vPost p.1.1 p.1.2 p.2.1) ∂collMeasure) := by
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
    refine ⟨hmp_area.measurable, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1; exact hmp_area.map_eq
    · exact hmp_area.measurable.aemeasurable
  let negSphere : Sphere2 ≃ᵐ Sphere2 :=
    { toFun := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
      invFun := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
      left_inv := fun σ => by ext i; simp
      right_inv := fun σ => by ext i; simp
      measurable_toFun := hmp_area.measurable
      measurable_invFun := hmp_area.measurable }
  let swapMap : ((Vec3 × Vec3) × Sphere2) ≃ᵐ ((Vec3 × Vec3) × Sphere2) :=
    MeasurableEquiv.prodComm.prodCongr negSphere
  have hmp : MeasurePreserving swapMap collMeasure collMeasure :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
  rw [← hmp.integral_comp']
  congr 1; ext p
  have hnorm : ‖p.1.2 - p.1.1‖ = ‖p.1.1 - p.1.2‖ := norm_sub_rev _ _
  have hv : vPost p.1.2 p.1.1 (-p.2.1) = wPost p.1.1 p.1.2 p.2.1 := by
    unfold vPost wPost; rw [hnorm, add_comm p.1.2 p.1.1, smul_neg, ← sub_eq_add_neg]
  have hw : wPost p.1.2 p.1.1 (-p.2.1) = vPost p.1.1 p.1.2 p.2.1 := by
    unfold vPost wPost; rw [hnorm, add_comm p.1.2 p.1.1, smul_neg, sub_neg_eq_add]
  change ‖p.1.2 - p.1.1‖ * H p.1.2 p.1.1 (vPost p.1.2 p.1.1 (-p.2.1)) (wPost p.1.2 p.1.1 (-p.2.1)) =
    ‖p.1.1 - p.1.2‖ * H p.1.2 p.1.1 (wPost p.1.1 p.1.2 p.2.1) (vPost p.1.1 p.1.2 p.2.1)
  rw [hnorm, hv, hw]

/-- Pointwise weighted bound for any global Maxwellian `maxwellian m0 u temp`. -/
lemma maxwellian_weighted_bound (p m0 temp : ℝ) (u : Vec3)
    (hp : 0 ≤ p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Vec3, ang v ^ p * maxwellian m0 u temp v ≤ K := by
  set n : ℕ := Nat.ceil (p / 2)
  have hpn : p ≤ 2 * (n : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  let Cu : ℝ := Real.sqrt (2 + 2 * ‖u‖ ^ 2) ^ p
  have hCu : 0 < Cu := by positivity
  let K : ℝ := Cu * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) *
    (2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp (1 / (2 * temp))
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun v => ?_⟩
  have hang_shift : ang v ^ p ≤ Cu * ang (v - u) ^ p := by
    have h := ang_add_le_mul (v - u) u
    simp only [sub_add_cancel] at h
    calc ang v ^ p ≤ (Real.sqrt (2 + 2 * ‖u‖ ^ 2) * ang (v - u)) ^ p :=
          Real.rpow_le_rpow (le_of_lt (ang_pos _)) h hp
      _ = Cu * ang (v - u) ^ p := Real.mul_rpow (by positivity) (le_of_lt (ang_pos _))
  have hang_pow : ang (v - u) ^ p ≤ (1 + ‖v - u‖ ^ 2) ^ n := by
    have hsq : ang (v - u) ^ (2 * (n : ℝ)) = (1 + ‖v - u‖ ^ 2) ^ n := by
      rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, ang_sq]
    calc ang (v - u) ^ p ≤ ang (v - u) ^ (2 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang _) hpn
      _ = (1 + ‖v - u‖ ^ 2) ^ n := hsq
  have hexp : (1 + ‖v - u‖ ^ 2) ^ n ≤
      (2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) := by
    have h0 := Real.pow_div_factorial_le_exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) (by positivity) n
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul : ((1 + ‖v - u‖ ^ 2) / (2 * temp)) ^ n ≤
        (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) :=
      (div_le_iff₀ hfac).mp h0 |>.trans_eq (mul_comm _ _)
    rw [div_pow] at hmul
    have h2 : (0 : ℝ) < (2 * temp) ^ n := by positivity
    have hmul2 := (div_le_iff₀ h2).mp hmul
    linarith [mul_comm ((Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp))) ((2 * temp) ^ n)]
  have hexp2 : Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) =
      Real.exp (1 / (2 * temp)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hMpos : 0 < maxwellian m0 u temp v := maxwellian_pos hm0 htemp u v
  unfold maxwellian
  have h1 : 0 ≤ m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by positivity
  have h2 : 0 ≤ Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) := by positivity
  calc ang v ^ p * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp)))
      ≤ (Cu * (1 + ‖v - u‖ ^ 2) ^ n) *
          (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by
        gcongr
        exact le_trans hang_shift (mul_le_mul_of_nonneg_left hang_pow (le_of_lt hCu))
    _ ≤ (Cu * ((2 * temp) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)))) *
          (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by
        gcongr
    _ = Cu * (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) * (2 * temp) ^ n * (Nat.factorial n : ℝ) *
          (Real.exp ((1 + ‖v - u‖ ^ 2) / (2 * temp)) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) := by ring
    _ = K := by rw [hexp2]

lemma ang_vPost_sq_le (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1) ^ 2 ≤ ang v ^ 2 * ang w ^ 2 := by
  rw [ang_sq, ang_sq, ang_sq]
  have h := norm_sq_vPost_add_wPost v w σ
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖wPost v w σ.1‖]

lemma norm_sub_le_two_ang_mul (v w : Vec3) :
    ‖v - w‖ ≤ 2 * ang v * ang w := by
  have h1 : ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
  have hv := norm_le_ang v
  have hw := norm_le_ang w
  have hv1 := one_le_ang v
  have hw1 := one_le_ang w
  nlinarith

/-- Uniform `collMeasure` integrability bound for bilinear hard-sphere collision integrands
`‖v - w‖ * |ψ v| * (g1 v' g2 w' + g1 v g2 w)` when `p > 6`, `‖g1‖_p ≤ M1`, `‖g2‖_p ≤ M2`,
and `|ψ v| ≤ Cψ * ang v ^ 2`. -/
lemma collision_quad_lintegral_le
    {p M1 M2 Cψ : ℝ} (hp : 6 < p) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hCψ : 0 ≤ Cψ)
    {g1 g2 ψ : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2) (hψ_meas : Measurable ψ)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 ≤ ENNReal.ofReal M1)
    (hg2_bd : weightedSupENNVel p g2 ≤ ENNReal.ofReal M2)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    (∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) ≤
      ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip ∧
    (∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) ≤
      ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
  intro Ip
  have hae1 : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * g1 v ≤ M1 := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g1 v|))] with v hv
    have hle := le_trans hv hg1_bd
    have hnn : 0 ≤ ang v ^ p * |g1 v| := mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos v)) _) (abs_nonneg _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM1).mp hle
    rwa [abs_of_nonneg (hg1_nn v)] at hreal
  have hae2 : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g2 w ≤ M2 := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g2 w|))] with w hw
    have hle := le_trans hw hg2_bd
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM2).mp hle
    rwa [abs_of_nonneg (hg2_nn w)] at hreal
  have hbound_dom : ∀ (Φ : Vec3 → Vec3 → Sphere2 → ℝ),
      Measurable (fun q : (Vec3 × Vec3) × Sphere2 => Φ q.1.1 q.1.2 q.2) →
      (∀ v w σ, 0 ≤ Φ v w σ ∧ Φ v w σ ≤ Cψ * ang v ^ 2 * ang w ^ 2) →
      (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) ≤
        ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
    intro Φ hΦ_meas hΦ_bd
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => g1 q.1.1 * g2 q.1.2) :=
        (hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg2_meas.comp (measurable_snd.comp measurable_fst))
      exact ENNReal.measurable_ofReal.comp ((h1.mul hΦ_meas).mul h2)
    have hpt_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)) ≤
          ENNReal.ofReal (2 * Cψ * M1 * M2) *
            (ENNReal.ofReal (ang q.1.1 ^ (-(p - 3))) * ENNReal.ofReal (ang q.1.2 ^ (-(p - 3)))) := by
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume),
          ang vw.1 ^ p * g1 vw.1 ≤ M1 ∧ ang vw.2 ^ p * g2 vw.2 ≤ M2 :=
        (Measure.quasiMeasurePreserving_fst.ae hae1).and (Measure.quasiMeasurePreserving_snd.ae hae2)
      have hcoll_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
          ang q.1.1 ^ p * g1 q.1.1 ≤ M1 ∧ ang q.1.2 ^ p * g2 q.1.2 ≤ M2 :=
        Measure.quasiMeasurePreserving_fst.ae hprod_ae
      filter_upwards [hcoll_ae] with q ⟨h1, h2⟩
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt (ang_pos _)) _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hnorm := norm_sub_le_two_ang_mul q.1.1 q.1.2
      have hΦ := (hΦ_bd q.1.1 q.1.2 q.2).2
      have hpow_v : ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 ≤ M1 * ang q.1.1 ^ (-(p - 3)) := by
        have heq : ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 = ang q.1.1 ^ (-(p - 3)) * (ang q.1.1 ^ p * g1 q.1.1) := by
          rw [← mul_assoc, ← Real.rpow_add (ang_pos _)]; congr 2; ring
        rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
      have hpow_w : ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 ≤ M2 * ang q.1.2 ^ (-(p - 3)) := by
        have heq : ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 = ang q.1.2 ^ (-(p - 3)) * (ang q.1.2 ^ p * g2 q.1.2) := by
          rw [← mul_assoc, ← Real.rpow_add (ang_pos _)]; congr 2; ring
        rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
      have h3v : ang q.1.1 * ang q.1.1 ^ 2 = ang q.1.1 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h3w : ang q.1.2 * ang q.1.2 ^ 2 = ang q.1.2 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hav : 0 ≤ ang q.1.1 := le_of_lt (ang_pos _)
      have haw : 0 ≤ ang q.1.2 := le_of_lt (ang_pos _)
      have hrpv : 0 ≤ ang q.1.1 ^ (-(p - 3)) := Real.rpow_nonneg hav _
      calc ‖q.1.1 - q.1.2‖ * Φ q.1.1 q.1.2 q.2 * (g1 q.1.1 * g2 q.1.2)
          ≤ (2 * ang q.1.1 * ang q.1.2) * (Cψ * ang q.1.1 ^ 2 * ang q.1.2 ^ 2) *
              (g1 q.1.1 * g2 q.1.2) := by
            have hΦnn := (hΦ_bd q.1.1 q.1.2 q.2).1
            have hgnn : 0 ≤ g1 q.1.1 * g2 q.1.2 := mul_nonneg (hg1_nn _) (hg2_nn _)
            gcongr
        _ = 2 * Cψ * ((ang q.1.1 * ang q.1.1 ^ 2) * g1 q.1.1) *
              ((ang q.1.2 * ang q.1.2 ^ 2) * g2 q.1.2) := by ring
        _ = 2 * Cψ * (ang q.1.1 ^ (3 : ℝ) * g1 q.1.1) * (ang q.1.2 ^ (3 : ℝ) * g2 q.1.2) := by
            rw [h3v, h3w]
        _ ≤ 2 * Cψ * (M1 * ang q.1.1 ^ (-(p - 3))) * (M2 * ang q.1.2 ^ (-(p - 3))) := by
            have hnn1 : 0 ≤ ang q.1.1 ^ (3 : ℝ) * g1 q.1.1 :=
              mul_nonneg (Real.rpow_nonneg hav _) (hg1_nn _)
            have hnn2 : 0 ≤ ang q.1.2 ^ (3 : ℝ) * g2 q.1.2 :=
              mul_nonneg (Real.rpow_nonneg haw _) (hg2_nn _)
            gcongr
        _ = 2 * Cψ * M1 * M2 * (ang q.1.1 ^ (-(p - 3)) * ang q.1.2 ^ (-(p - 3))) := by ring
    refine (lintegral_mono_ae hpt_ae).trans_eq ?_
    unfold collMeasure
    have hmeas_rhs : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (2 * Cψ * M1 * M2) *
          (ENNReal.ofReal (ang q.1.1 ^ (-(p - 3))) * ENNReal.ofReal (ang q.1.2 ^ (-(p - 3))))) := by
      unfold ang angR; fun_prop
    rw [lintegral_prod _ hmeas_rhs.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hmeas_vw : Measurable (fun vw : Vec3 × Vec3 =>
        ENNReal.ofReal (2 * Cψ * M1 * M2) *
          (ENNReal.ofReal (ang vw.1 ^ (-(p - 3))) * ENNReal.ofReal (ang vw.2 ^ (-(p - 3))))) := by
      unfold ang angR; fun_prop
    rw [lintegral_prod _ hmeas_vw.aemeasurable]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_mul_const' _ _ (lintegral_ang_rpow_neg_lt_top (by linarith)).ne, ← mul_assoc]
  constructor
  · exact hbound_dom (fun v _ _ => |ψ v|)
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))
      (fun v w _ => ⟨abs_nonneg _, by
        have h1 : 1 ≤ ang w ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖w‖]
        exact le_trans (hψ_bd v) (le_mul_of_one_le_right (mul_nonneg hCψ (sq_nonneg _)) h1)⟩)
  · -- Exchange `(v, w) ↔ (v', w')` via `collision_exchange_lintegral`, then apply `hbound_dom`!
    have hm_gain : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * |ψ q.1.1|) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)) :=
        (hg1_meas.comp (by unfold vPost; fun_prop)).mul (hg2_meas.comp (by unfold wPost; fun_prop))
      exact ENNReal.measurable_ofReal.comp (h1.mul h2)
    have hm_exch : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| * (g1 q.1.1 * g2 q.1.2))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)|) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop)))
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => g1 q.1.1 * g2 q.1.2) :=
        (hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg2_meas.comp (measurable_snd.comp measurable_fst))
      exact ENNReal.measurable_ofReal.comp (h1.mul h2)
    have hexch_eq :
        (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) =
        (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g1 q.1.1 * g2 q.1.2)) ∂collMeasure) := by
      unfold collMeasure
      rw [lintegral_prod _ hm_gain.aemeasurable, lintegral_prod _ hm_exch.aemeasurable,
        lintegral_prod _ hm_gain.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm_exch.lintegral_prod_right'.aemeasurable]
      simp_rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
      exact collision_exchange_lintegral
        (fun v _ v' w' => ENNReal.ofReal (|ψ v| * (g1 v' * g2 w')))
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
            ((hg1_meas.comp (measurable_fst.comp measurable_snd)).mul
              (hg2_meas.comp (measurable_snd.comp measurable_snd)))))
    rw [hexch_eq]
    exact hbound_dom (fun v w σ => |ψ (vPost v w σ.1)|)
      (continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop)))
      (fun v w σ => ⟨abs_nonneg _, by
        calc |ψ (vPost v w σ.1)| ≤ Cψ * ang (vPost v w σ.1) ^ 2 := hψ_bd _
          _ ≤ Cψ * (ang v ^ 2 * ang w ^ 2) := mul_le_mul_of_nonneg_left (ang_vPost_sq_le v w σ) hCψ
          _ = Cψ * ang v ^ 2 * ang w ^ 2 := by ring⟩)

/-- Four-way symmetrization identity for `∫ v, ψ v * Q g v` when `p > 6`, `‖g‖_p ≤ M`, and
`|ψ v| ≤ Cψ * ang v ^ 2`. -/
lemma integral_mul_Q_eq_quarter
    {p M Cψ : ℝ} (hp : 6 < p) (hM : 0 ≤ M) (hCψ : 0 ≤ Cψ)
    {g ψ : Vec3 → ℝ}
    (hg_meas : Measurable g) (hψ_meas : Measurable ψ)
    (hg_nn : ∀ v, 0 ≤ g v)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    Integrable (fun v : Vec3 => ψ v * Q g v) volume ∧
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2)) collMeasure ∧
    (∫ v : Vec3, ψ v * Q g v) =
      (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Sphere2,
        ‖q.1.1 - q.1.2‖ *
          (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2)
        ∂collMeasure := by
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  obtain ⟨hloss_lt, hgain_lt⟩ := collision_quad_lintegral_le hp hM hM hCψ
    hg_meas hg_meas hψ_meas hg_nn hg_nn hg_bd hg_bd hψ_bd
  have hfin_rhs : ENNReal.ofReal (2 * Cψ * M * M) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
  have hm_loss : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)) := by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
    exact (h1.mul (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
      ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hg_meas.comp (measurable_snd.comp measurable_fst)))
  have hm_gain : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
    exact (h1.mul (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
      ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop)))
  have hint_loss : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)) collMeasure := by
    refine ⟨hm_loss.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2)‖ =
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2)) := by
      intro q
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]
    simp_rw [heq]
    exact lt_of_le_of_lt hloss_lt hfin_rhs
  have hint_gain : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
    refine ⟨hm_gain.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))‖ =
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
      intro q
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]
    simp_rw [heq]
    exact lt_of_le_of_lt hgain_lt hfin_rhs
  -- Relate `∫ v, ψ v * Qplus g g v` and `∫ v, ψ v * (g v * nu g v)` to `collMeasure` integrals
  have hgain_fub : Integrable (fun v : Vec3 => ψ v * Qplus g g v) volume ∧
      (∫ v : Vec3, ψ v * Qplus g g v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure := by
    have h1 := hint_gain.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
        ‖v - w‖ * ψ v * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) =
        fun v => ψ v * Qplus g g v := by
      ext v
      unfold Qplus
      rw [← integral_const_mul]
      congr 1; ext w
      rw [← integral_const_mul]
      congr 1; ext σ; ring
    rw [hrew] at h2
    refine ⟨h2, ?_⟩
    rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_gain]
  have hloss_fub : Integrable (fun v : Vec3 => ψ v * (g v * nu g v)) volume ∧
      (∫ v : Vec3, ψ v * (g v * nu g v)) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2) ∂collMeasure := by
    have h1 := hint_loss.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
        ‖v - w‖ * ψ v * (g v * g w) ∂sphereProb) =
        fun v => ψ v * (g v * nu g v) := by
      ext v
      unfold nu
      simp only [integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; ext w; ring
    rw [hrew] at h2
    refine ⟨h2, ?_⟩
    rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_loss]
  have hQ_eq : (fun v : Vec3 => ψ v * Q g v) =
      fun v => ψ v * Qplus g g v - ψ v * (g v * nu g v) := by
    ext v; unfold Q; ring
  have hQ_int : Integrable (fun v : Vec3 => ψ v * Q g v) volume := by
    rw [hQ_eq]; exact hgain_fub.1.sub hloss_fub.1
  refine ⟨hQ_int, ?_⟩
  -- Let `I = ∫ ‖v - w‖ * ψ v * (g v' g w' - g v g w)` and symmetrize 4 ways
  let diff : (Vec3 × Vec3) × Sphere2 → ℝ := fun q =>
    g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2
  have hI_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q)) collMeasure := by
    have hrew : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q)) =
        fun q => ‖q.1.1 - q.1.2‖ * ψ q.1.1 *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) -
          ‖q.1.1 - q.1.2‖ * ψ q.1.1 * (g q.1.1 * g q.1.2) := by
      ext q; dsimp [diff]; ring
    rw [hrew]; exact hint_gain.sub hint_loss
  have hI_eq : (∫ v : Vec3, ψ v * Q g v) =
      ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure := by
    rw [hQ_eq, integral_sub hgain_fub.1 hloss_fub.1, hgain_fub.2, hloss_fub.2,
      ← integral_sub hint_gain hint_loss]
    congr 1; ext q; dsimp [diff]; ring
  let H1 : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => ψ v * (g v' * g w' - g v * g w)
  have hH1_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H1 p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hψ_meas.comp (measurable_fst.comp measurable_fst)).mul
      (((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hg_meas.comp (measurable_snd.comp measurable_snd))).sub
        ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg_meas.comp (measurable_snd.comp measurable_fst))))
  -- 4 equal integrals!
  have h_w : (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q) ∂collMeasure := by
    have h := collision_swap_vw_integral H1 hH1_meas hI_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H1, diff]; ring
  have h_vp : (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure := by
    have h := collision_exchange_integral H1 hH1_meas hI_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H1, diff]; ring
  -- Also need integrability of the 3 swapped versions to add them with `integral_add`!
  have hI_w_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) collMeasure := by
    have hrew : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) =
        fun q => ‖q.1.1 - q.1.2‖ * H1 q.1.2 q.1.1 (wPost q.1.1 q.1.2 q.2.1) (vPost q.1.1 q.1.2 q.2.1) := by
      ext q; dsimp [H1, diff]; ring
    rw [hrew]
    -- Use `hI_int` composed with `swapMap` (measure preserving!)
    have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
    have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
        sphereProb sphereProb := by
      refine ⟨hmp_area.measurable, ?_⟩
      unfold sphereProb; rw [Measure.map_smul]; · congr 1; exact hmp_area.map_eq
      · exact hmp_area.measurable.aemeasurable
    let negS : Sphere2 ≃ᵐ Sphere2 :=
      ⟨⟨fun σ => ⟨-σ.1, by simp [Sphere2]⟩, fun σ => ⟨-σ.1, by simp [Sphere2]⟩,
        fun σ => by ext i; simp, fun σ => by ext i; simp⟩, hmp_area.measurable, hmp_area.measurable⟩
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr negS) collMeasure collMeasure :=
      (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
    have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.prodComm.prodCongr negS).measurableEmbedding |>.mpr hI_int
    refine hcomp.congr (Eventually.of_forall fun q => ?_)
    have hnorm : ‖q.1.2 - q.1.1‖ = ‖q.1.1 - q.1.2‖ := norm_sub_rev _ _
    have hv : vPost q.1.2 q.1.1 (-q.2.1) = wPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, ← sub_eq_add_neg]
    have hw : wPost q.1.2 q.1.1 (-q.2.1) = vPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, sub_neg_eq_add]
    change ‖q.1.2 - q.1.1‖ * (ψ q.1.2 * (g (vPost q.1.2 q.1.1 (-q.2.1)) * g (wPost q.1.2 q.1.1 (-q.2.1)) - g q.1.2 * g q.1.1)) =
      ‖q.1.1 - q.1.2‖ * H1 q.1.2 q.1.1 (wPost q.1.1 q.1.2 q.2.1) (vPost q.1.1 q.1.2 q.2.1)
    rw [hnorm, hv, hw]
  have hI_vp_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure := by
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => -ψ (vPost q.1.1 q.1.2 q.2.1)) :=
        (hψ_meas.comp (by unfold vPost; fun_prop)).neg
      have h3 : Measurable diff :=
        ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop))).sub
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst)))
      exact h1.mul (h2.mul h3)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hpt : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal ‖‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q)‖ ≤
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2)) := by
      intro q
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      have ha : 0 ≤ g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) :=
        mul_nonneg (hg_nn _) (hg_nn _)
      have hb : 0 ≤ g q.1.1 * g q.1.2 := mul_nonneg (hg_nn _) (hg_nn _)
      dsimp [diff]; rw [abs_le]; constructor <;> linarith
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hexch_bound : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2)) ∂collMeasure) =
      (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ (vPost q.1.1 q.1.2 q.2.1)| *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => |ψ (vPost q.1.1 q.1.2 q.2.1)|) :=
          continuous_abs.measurable.comp (hψ_meas.comp (by unfold vPost; fun_prop))
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) + g q.1.1 * g q.1.2) :=
          ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop))).add
            ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
              (hg_meas.comp (measurable_snd.comp measurable_fst)))
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      have hm2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => |ψ q.1.1|) :=
          continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) :=
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst))).add
            ((hg_meas.comp (by unfold vPost; fun_prop)).mul (hg_meas.comp (by unfold wPost; fun_prop)))
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      unfold collMeasure
      rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable,
        lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm2.lintegral_prod_right'.aemeasurable]
      simp_rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _)]
      exact (collision_exchange_lintegral
        (fun v w v' w' => ENNReal.ofReal (|ψ v| * (g v * g w + g v' * g w')))
        (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst))).mul
            (((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
              (hg_meas.comp (measurable_snd.comp measurable_fst))).add
              ((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
                (hg_meas.comp (measurable_snd.comp measurable_snd))))))).symm
    rw [hexch_bound]
    have hsplit_sum : ∀ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g q.1.1 * g q.1.2 + g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) =
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2)) +
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) := by
      intro q
      rw [mul_add, ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg_nn _) (hg_nn _)))
        (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg_nn _) (hg_nn _)))]
    simp_rw [hsplit_sum]
    have hm_s1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g q.1.1 * g q.1.2))) :=
      ENNReal.measurable_ofReal.comp
        (((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
          ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hg_meas.comp (measurable_snd.comp measurable_fst))))
    rw [lintegral_add_left hm_s1]
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hloss_lt hfin_rhs, lt_of_le_of_lt hgain_lt hfin_rhs⟩
  -- 4th term `w'` via `v ↔ w` swap on `hI_vp_int`!
  let H2 : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => -ψ v' * (g v' * g w' - g v * g w)
  have hH2_meas : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H2 p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hψ_meas.comp (measurable_fst.comp measurable_snd)).neg.mul
      (((hg_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hg_meas.comp (measurable_snd.comp measurable_snd))).sub
        ((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hg_meas.comp (measurable_snd.comp measurable_fst))))
  have h_wp : (∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure := by
    have h := collision_swap_vw_integral H2 hH2_meas hI_vp_int
    refine h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
    dsimp [H2, diff]; ring
  have hI_wp_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure := by
    have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
    have hmp_prob : MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
        sphereProb sphereProb := by
      refine ⟨hmp_area.measurable, ?_⟩
      unfold sphereProb; rw [Measure.map_smul]; · congr 1; exact hmp_area.map_eq
      · exact hmp_area.measurable.aemeasurable
    let negS : Sphere2 ≃ᵐ Sphere2 :=
      ⟨⟨fun σ => ⟨-σ.1, by simp [Sphere2]⟩, fun σ => ⟨-σ.1, by simp [Sphere2]⟩,
        fun σ => by ext i; simp, fun σ => by ext i; simp⟩, hmp_area.measurable, hmp_area.measurable⟩
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr negS) collMeasure collMeasure :=
      (Measure.measurePreserving_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))).prod hmp_prob
    have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.prodComm.prodCongr negS).measurableEmbedding |>.mpr hI_vp_int
    refine hcomp.congr (Eventually.of_forall fun q => ?_)
    have hnorm : ‖q.1.2 - q.1.1‖ = ‖q.1.1 - q.1.2‖ := norm_sub_rev _ _
    have hv : vPost q.1.2 q.1.1 (-q.2.1) = wPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, ← sub_eq_add_neg]
    have hw : wPost q.1.2 q.1.1 (-q.2.1) = vPost q.1.1 q.1.2 q.2.1 := by
      unfold vPost wPost; rw [hnorm, add_comm q.1.2 q.1.1, smul_neg, sub_neg_eq_add]
    change ‖q.1.2 - q.1.1‖ * (-ψ (vPost q.1.2 q.1.1 (-q.2.1)) *
        (g (vPost q.1.2 q.1.1 (-q.2.1)) * g (wPost q.1.2 q.1.1 (-q.2.1)) - g q.1.2 * g q.1.1)) =
      ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)
    rw [hnorm, hv, hw]; dsimp [diff]; ring
  -- Combine all 4!
  have hsum4 : 4 * (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
      ∫ q, ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        diff q ∂collMeasure := by
    have h4 : 4 * (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) =
        ((∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) ∂collMeasure) +
         (∫ q, ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q) ∂collMeasure)) +
        ((∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure) +
         (∫ q, ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q) ∂collMeasure)) := by
      linarith [h_w, h_vp, h_wp]
    have h12 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ψ q.1.1 * diff q) + ‖q.1.1 - q.1.2‖ * (ψ q.1.2 * diff q)) collMeasure :=
      hI_int.add hI_w_int
    have h34 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (-ψ (vPost q.1.1 q.1.2 q.2.1) * diff q) +
        ‖q.1.1 - q.1.2‖ * (-ψ (wPost q.1.1 q.1.2 q.2.1) * diff q)) collMeasure :=
      hI_vp_int.add hI_wp_int
    rw [h4, ← integral_add hI_int hI_w_int, ← integral_add hI_vp_int hI_wp_int,
      ← integral_add h12 h34]
    congr 1; ext q; ring
  have hsym_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        diff q) collMeasure := by
    have h12 := hI_int.add hI_w_int
    have h34 := hI_vp_int.add hI_wp_int
    refine (h12.add h34).congr (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.add_apply]; ring
  exact ⟨hsym_int, by rw [hI_eq]; linarith [hsum4]⟩

/-- Slice bound: `‖g‖_p ≤ M` on `𝕋 × ℝ³` implies `‖g(x, ·)‖_p ≤ M` for a.e. `x ∈ 𝕋`. -/
lemma ae_slice_weightedSupENNVel_le {p M : ℝ} {g : Torus1 × Vec3 → ℝ}
    (hg : weightedSupENN1D p g ≤ ENNReal.ofReal M) :
    ∀ᵐ x : Torus1 ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ xv : Torus1 × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang xv.2 ^ p * |g xv|) ≤ ENNReal.ofReal M := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))] with xv hxv
    exact le_trans hxv hg
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

/-- Measurability of `(s, x, v) ↦ Q (f s (x, ·)) v` for any measurable `f`. -/
lemma measurable_Q_planar {f : ℝ → Torus1 × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Torus1 × Vec3 => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × Torus1 × Vec3 =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Torus1 × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × Torus1 × Vec3 =>
      nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Torus1 × Vec3) × Vec3 => (q.1.1, (q.1.2.1, q.2))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

/-- Measurability of `(x, v) ↦ Q (g (x, ·)) v` for any measurable `g : 𝕋 × ℝ³ → ℝ`. -/
lemma measurable_Q_planar_slice {g : Torus1 × Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun xv : Torus1 × Vec3 => Q (fun w => g (xv.1, w)) xv.2) := by
  have hm_Qplus : Measurable (fun xv : Torus1 × Vec3 =>
      Qplus (fun w => g (xv.1, w)) (fun w => g (xv.1, w)) xv.2) := by
    have h1 : Measurable (fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2 - q.1.2‖ *
          (g (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1) * g (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1))) :=
      (by fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖).mul
        ((hg.comp (by unfold vPost; fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1))).mul
         (hg.comp (by unfold wPost; fun_prop : Measurable fun q : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1))))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun xv : Torus1 × Vec3 => nu (fun w => g (xv.1, w)) xv.2) := by
    have h1 : Measurable (fun q : (Torus1 × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * g (q.1.1, q.2)) :=
      (by fun_prop : Measurable fun q : (Torus1 × Vec3) × Vec3 => ‖q.1.2 - q.2‖).mul
        (hg.comp (by fun_prop : Measurable fun q : (Torus1 × Vec3) × Vec3 => (q.1.1, q.2)))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hg.mul hm_nu)

/-- Bilinear `L¹` integrability of `ψ v * Qplus g1 g2 v` and `ψ v * (g1 v * nu g2 v)` from
`collision_quad_lintegral_le`. -/
lemma integrable_mul_Qplus_and_loss
    {p M1 M2 Cψ : ℝ} (hp : 6 < p) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hCψ : 0 ≤ Cψ)
    {g1 g2 ψ : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2) (hψ_meas : Measurable ψ)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 ≤ ENNReal.ofReal M1)
    (hg2_bd : weightedSupENNVel p g2 ≤ ENNReal.ofReal M2)
    (hψ_bd : ∀ v, |ψ v| ≤ Cψ * ang v ^ 2) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) collMeasure ∧
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) collMeasure ∧
    (∫⁻ v : Vec3, ENNReal.ofReal (|ψ v| * Qplus g1 g2 v)) ≤ ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip ∧
    (∫⁻ v : Vec3, ENNReal.ofReal (|ψ v| * (g1 v * nu g2 v))) ≤ ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip := by
  intro Ip
  have hIp : Ip < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  have hfin : ENNReal.ofReal (2 * Cψ * M1 * M2) * Ip * Ip < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
  obtain ⟨hloss, hgain⟩ := collision_quad_lintegral_le hp hM1 hM2 hCψ
    hg1_meas hg2_meas hψ_meas hg1_nn hg2_nn hg1_bd hg2_bd hψ_bd
  have hm_g : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
      ((hg1_meas.comp (by unfold vPost; fun_prop)).mul (hg2_meas.comp (by unfold wPost; fun_prop)))
  have hm_l : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (continuous_abs.measurable.comp (hψ_meas.comp (measurable_fst.comp measurable_fst)))).mul
      ((hg1_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hg2_meas.comp (measurable_snd.comp measurable_fst)))
  have hint_g : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
        (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
    refine ⟨hm_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact lt_of_le_of_lt hgain hfin
  have hint_l : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2)) collMeasure := by
    refine ⟨hm_l.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact lt_of_le_of_lt hloss hfin
  refine ⟨hint_g, hint_l, ?_, ?_⟩
  · have h1 := hint_g.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
        ‖v - w‖ * |ψ v| * (g1 (vPost v w σ.1) * g2 (wPost v w σ.1)) ∂sphereProb) =
        fun v => |ψ v| * Qplus g1 g2 v := by
      ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w; rw [← integral_const_mul]
      congr 1; ext σ; ring
    have hnn_Qplus : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus g1 g2 v := fun v =>
      mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hg1_nn _) (hg2_nn _)))
    have hInt_eq : (∫ v : Vec3, |ψ v| * Qplus g1 g2 v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * |ψ q.1.1| *
            (g1 (vPost q.1.1 q.1.2 q.2.1) * g2 (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure := by
      rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_g]
    rw [hrew] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hnn_Qplus), hInt_eq,
      ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun q =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact hgain
  · have h1 := hint_l.integral_prod_left
    have h2 := h1.integral_prod_left
    have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
        ‖v - w‖ * |ψ v| * (g1 v * g2 w) ∂sphereProb) =
        fun v => |ψ v| * (g1 v * nu g2 v) := by
      ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
    have hnn_loss : ∀ v : Vec3, 0 ≤ |ψ v| * (g1 v * nu g2 v) := fun v =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (hg1_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hg2_nn _)))
    have hInt_eq : (∫ v : Vec3, |ψ v| * (g1 v * nu g2 v)) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * |ψ q.1.1| * (g1 q.1.1 * g2 q.1.2) ∂collMeasure := by
      rw [← hrew, ← integral_prod _ h1, ← integral_prod _ hint_l]
    rw [hrew] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hnn_loss), hInt_eq,
      ofReal_integral_eq_lintegral_ofReal hint_l (Eventually.of_forall fun q =>
        mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (mul_nonneg (hg1_nn _) (hg2_nn _)))]
    exact hloss

/-- Bilinear expansion of `Q(g + ε M)` a.e. in `v` when `M` is a Maxwellian (`Q(M) = 0`). -/
lemma Q_add_eps_maxwellian_ae
    {p M1 m0 temp ε : ℝ} {u : Vec3} (hp : 6 < p) (hM1 : 0 ≤ M1)
    (hm0 : 0 < m0) (htemp : 0 < temp) (_hε : 0 < ε)
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M1) :
    let Meq := maxwellian m0 u temp
    ∀ᵐ v : Vec3 ∂volume,
      Q g v = Q (fun w => g w + ε * Meq w) v -
        ε * (Qplus g Meq v + Qplus Meq g v - g v * nu Meq v - Meq v * nu g v) := by
  intro Meq
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p m0 temp u (by linarith) hm0 htemp
  have hM_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hM_nn : ∀ v, 0 ≤ Meq v := fun v => le_of_lt (maxwellian_pos hm0 htemp u v)
  have hM_bd : weightedSupENNVel p Meq ≤ ENNReal.ofReal KM := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
    dsimp only; rw [abs_of_nonneg (hM_nn v)]; exact ENNReal.ofReal_le_ofReal (hKM v)
  have h1_bd : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := fun v => by
    rw [abs_one, one_mul, ang_sq]; linarith [sq_nonneg ‖v‖]
  have hgg := integrable_mul_Qplus_and_loss hp hM1 hM1 zero_le_one hg_meas hg_meas measurable_const
    hg_nn hg_nn hg_bd hg_bd h1_bd
  have hgM := integrable_mul_Qplus_and_loss hp hM1 (le_of_lt hKM_pos) zero_le_one hg_meas hM_meas measurable_const
    hg_nn hM_nn hg_bd hM_bd h1_bd
  have hMg := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) hM1 zero_le_one hM_meas hg_meas measurable_const
    hM_nn hg_nn hM_bd hg_bd h1_bd
  have hMM := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) (le_of_lt hKM_pos) zero_le_one hM_meas hM_meas measurable_const
    hM_nn hM_nn hM_bd hM_bd h1_bd
  -- Extract a.e.-`v` integrability of the `w`-integrals (and a.e.-`(v, w)` integrability of `σ`-integrals)
  have hslice_gain : ∀ {a b : Vec3 → ℝ},
      Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * |(1 : ℝ)| * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1))) collMeasure →
      ∀ᵐ v : Vec3 ∂volume,
        (∀ᵐ w : Vec3 ∂volume, Integrable (fun σ : Sphere2 =>
          ‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1))) sphereProb) ∧
        Integrable (fun w : Vec3 => ∫ σ : Sphere2,
          ‖v - w‖ * (a (vPost v w σ.1) * b (wPost v w σ.1)) ∂sphereProb) volume := by
    intro a b hab
    have hab' : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * b (wPost q.1.1 q.1.2 q.2.1))) collMeasure := by
      simpa [abs_one, mul_one] using hab
    have h1 := hab'.prod_right_ae
    have h2 := hab'.integral_prod_left.prod_right_ae
    filter_upwards [Measure.ae_ae_of_ae_prod h1, h2] with v hv1 hv2
    exact ⟨hv1, hv2⟩
  have hnu_int : ∀ {b : Vec3 → ℝ} {Mb : ℝ}, 0 ≤ Mb → Measurable b → (∀ v, 0 ≤ b v) →
      weightedSupENNVel p b ≤ ENNReal.ofReal Mb → ∀ v : Vec3,
      Integrable (fun w : Vec3 => ‖v - w‖ * b w) volume := by
    intro b Mb hMb hb_meas hb_nn hb_bd v
    have hae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * b w ≤ Mb := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |b w|))] with w hw
      have hreal := (ENNReal.ofReal_le_ofReal_iff hMb).mp (le_trans hw hb_bd)
      rwa [abs_of_nonneg (hb_nn w)] at hreal
    have hdom : Integrable (fun w : Vec3 => (2 * ang v * Mb) * ang w ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul _
    refine hdom.mono' ((by fun_prop : Measurable fun w : Vec3 => ‖v - w‖).mul hb_meas).aestronglyMeasurable ?_
    filter_upwards [hae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hb_nn _))]
    have hnorm := norm_sub_le_two_ang_mul v w
    have hpow : ang w * b w ≤ Mb * ang w ^ (-(p - 1)) := by
      have heq : ang w * b w = ang w ^ (-(p - 1)) * (ang w ^ p * b w) := by
        calc ang w * b w = ang w ^ (1 : ℝ) * b w := by rw [Real.rpow_one]
          _ = (ang w ^ (-(p - 1)) * ang w ^ p) * b w := by
              rw [← Real.rpow_add (ang_pos w)]; congr 2; ring
          _ = ang w ^ (-(p - 1)) * (ang w ^ p * b w) := by ring
      rw [heq, mul_comm]; exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (le_of_lt (ang_pos w)) _)
    calc ‖v - w‖ * b w ≤ (2 * ang v * ang w) * b w := mul_le_mul_of_nonneg_right hnorm (hb_nn _)
      _ = (2 * ang v) * (ang w * b w) := by ring
      _ ≤ (2 * ang v) * (Mb * ang w ^ (-(p - 1))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two (le_of_lt (ang_pos v)))
      _ = 2 * ang v * Mb * ang w ^ (-(p - 1)) := by ring
  filter_upwards [hslice_gain hgg.1, hslice_gain hgM.1, hslice_gain hMg.1, hslice_gain hMM.1]
    with v ⟨hgg1, hgg2⟩ ⟨hgM1, hgM2⟩ ⟨hMg1, hMg2⟩ ⟨hMM1, hMM2⟩
  have hnu_add : nu (fun w => g w + ε * Meq w) v = nu g v + ε * nu Meq v := by
    unfold nu
    have hg_nu := hnu_int hM1 hg_meas hg_nn hg_bd v
    have hM_nu := hnu_int (le_of_lt hKM_pos) hM_meas hM_nn hM_bd v
    have hrew : (fun w : Vec3 => ‖v - w‖ * (g w + ε * Meq w)) =
        fun w => ‖v - w‖ * g w + ε * (‖v - w‖ * Meq w) := by ext w; ring
    rw [hrew, integral_add hg_nu (hM_nu.const_mul ε), integral_const_mul]
  have hQp_add : Qplus (fun w => g w + ε * Meq w) (fun w => g w + ε * Meq w) v =
      Qplus g g v + ε * Qplus g Meq v + ε * Qplus Meq g v + ε ^ 2 * Qplus Meq Meq v := by
    unfold Qplus
    have hae_w : ∀ᵐ w : Vec3 ∂volume,
        (∫ σ : Sphere2, ‖v - w‖ *
          ((g (vPost v w σ.1) + ε * Meq (vPost v w σ.1)) *
           (g (wPost v w σ.1) + ε * Meq (wPost v w σ.1))) ∂sphereProb) =
        (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε ^ 2 * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) := by
      filter_upwards [hgg1, hgM1, hMg1, hMM1] with w h1 h2 h3 h4
      have hexp : (fun σ : Sphere2 => ‖v - w‖ *
          ((g (vPost v w σ.1) + ε * Meq (vPost v w σ.1)) *
           (g (wPost v w σ.1) + ε * Meq (wPost v w σ.1)))) =
          fun σ => ((‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
            ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) +
            ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) +
            ε ^ 2 * (‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1))) := by ext σ; ring
      have h1' : Integrable (fun σ : Sphere2 => ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) sphereProb := h1
      have h2' : Integrable (fun σ : Sphere2 => ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb :=
        h2.const_mul ε
      have h3' : Integrable (fun σ : Sphere2 => ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) sphereProb :=
        h3.const_mul ε
      have h4' : Integrable (fun σ : Sphere2 => ε ^ 2 * (‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb :=
        h4.const_mul (ε ^ 2)
      have ha1 : Integrable (fun σ : Sphere2 =>
          ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
          ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) sphereProb := h1'.add h2'
      have ha2 : Integrable (fun σ : Sphere2 =>
          (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) +
          ε * (‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)))) +
          ε * (‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)))) sphereProb := ha1.add h3'
      rw [hexp, integral_add ha2 h4', integral_add ha1 h3', integral_add h1' h2',
        integral_const_mul ε, integral_const_mul ε, integral_const_mul (ε ^ 2)]
    rw [integral_congr_ae hae_w]
    have hgM2' : Integrable (fun w : Vec3 => ε * (∫ σ : Sphere2,
        ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume := hgM2.const_mul ε
    have hMg2' : Integrable (fun w : Vec3 => ε * (∫ σ : Sphere2,
        ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb)) volume := hMg2.const_mul ε
    have hMM2' : Integrable (fun w : Vec3 => ε ^ 2 * (∫ σ : Sphere2,
        ‖v - w‖ * (Meq (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume := hMM2.const_mul (ε ^ 2)
    have hb1 : Integrable (fun w : Vec3 =>
        (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) volume :=
      hgg2.add hgM2'
    have hb2 : Integrable (fun w : Vec3 =>
        ((∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb)) +
        ε * (∫ σ : Sphere2, ‖v - w‖ * (Meq (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb)) volume :=
      hb1.add hMg2'
    rw [integral_add hb2 hMM2', integral_add hb1 hMg2', integral_add hgg2 hgM2',
      integral_const_mul ε, integral_const_mul ε, integral_const_mul (ε ^ 2)]
  have hQMeq : Q Meq v = 0 := Q_maxwellian_eq_zero m0 temp u v
  unfold Q at hQMeq ⊢
  rw [hQp_add, hnu_add]
  have hzero_eps2 : ε ^ 2 * (Qplus Meq Meq v - Meq v * nu Meq v) = 0 := by
    rw [hQMeq, mul_zero]
  linarith

/-- Single-slice entropy dissipation estimate for `g + ε M` (`lem:H` core velocity step). -/
private lemma lem_H_vel_slice
    {p M KM C_n m0 temp ε : ℝ} {u : Vec3}
    (hp : 6 < p) (hM0 : 0 ≤ M) (hKM_pos : 0 < KM) (hCn_nn : 0 ≤ C_n)
    (hm0 : 0 < m0) (htemp : 0 < temp) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hKM : ∀ v : Vec3, ang v ^ p * maxwellian m0 u temp v ≤ KM)
    {gx : Vec3 → ℝ} (hgx_meas : Measurable gx) (hgx_nn : ∀ v, 0 ≤ gx v)
    (hx_bd : weightedSupENNVel p gx ≤ ENNReal.ofReal M)
    (hx_log : ∀ᵐ v : Vec3 ∂volume,
      |Real.log ((gx v + ε * maxwellian m0 u temp v) / maxwellian m0 u temp v)| ≤ C_n * ang v ^ 2) :
    let Meq := maxwellian m0 u temp
    let gnx := fun v : Vec3 => gx v + ε * Meq v
    let IpReal := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) < ⊤ ∧
    (∫ v : Vec3, Real.log (gnx v / Meq v) * Q gx v) ≤
      -((1 / 4 : ℝ) * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb).toReal) +
      ε * C_n * (8 * M * KM * IpReal * IpReal) := by
  intro Meq gnx IpReal
  have hM_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hM_pos : ∀ v, 0 < Meq v := fun v => maxwellian_pos hm0 htemp u v
  have hM_nn : ∀ v, 0 ≤ Meq v := fun v => le_of_lt (hM_pos v)
  have hM_bd : weightedSupENNVel p Meq ≤ ENNReal.ofReal KM := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
    dsimp only; rw [abs_of_nonneg (hM_nn v)]; exact ENNReal.ofReal_le_ofReal (hKM v)
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  have hIpReal_nn : 0 ≤ IpReal := ENNReal.toReal_nonneg
  have hgnx_meas : Measurable gnx := hgx_meas.add (measurable_const.mul hM_meas)
  have hgnx_pos : ∀ v, 0 < gnx v := fun v => add_pos_of_nonneg_of_pos (hgx_nn v) (mul_pos hε0 (hM_pos v))
  have hgnx_nn : ∀ v, 0 ≤ gnx v := fun v => le_of_lt (hgnx_pos v)
  have hgnx_bd : weightedSupENNVel p gnx ≤ ENNReal.ofReal (M + KM) := by
    have hae_g : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * gx v ≤ M := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |gx v|))] with v hv
      have hreal := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hv hx_bd)
      rwa [abs_of_nonneg (hgx_nn v)] at hreal
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_g] with v hv
    rw [abs_of_nonneg (hgnx_nn v)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ang v ^ p * (ε * Meq v) ≤ KM := by
      calc ang v ^ p * (ε * Meq v) = ε * (ang v ^ p * Meq v) := by ring
        _ ≤ 1 * KM := mul_le_mul hε1 (hKM v)
            (mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos v)) _) (hM_nn v)) zero_le_one
        _ = KM := one_mul _
    dsimp only [gnx]; linarith
  let ψ : Vec3 → ℝ := fun v =>
    max (-(C_n * ang v ^ 2)) (min (C_n * ang v ^ 2) (Real.log (gnx v / Meq v)))
  have hψ_bd : ∀ v, |ψ v| ≤ C_n * ang v ^ 2 := fun v => by
    dsimp only [ψ]
    have hnn : 0 ≤ C_n * ang v ^ 2 := mul_nonneg hCn_nn (sq_nonneg _)
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψ_meas : Measurable ψ := by
    have h1 : Measurable (fun v : Vec3 => C_n * ang v ^ 2) := by unfold ang angR; fun_prop
    have h2 : Measurable (fun v : Vec3 => Real.log (gnx v / Meq v)) :=
      Real.measurable_log.comp (hgnx_meas.div hM_meas)
    exact h1.neg.max (h1.min h2)
  have hx_ψ : ∀ᵐ v : Vec3 ∂volume, ψ v = Real.log (gnx v / Meq v) := by
    filter_upwards [hx_log] with v hv
    rw [abs_le] at hv; dsimp only [ψ]; rw [min_eq_right hv.2, max_eq_right hv.1]
  obtain ⟨hQ_gnx_int, h4int, hQ_gnx_eq⟩ := integral_mul_Q_eq_quarter hp (add_nonneg hM0 (le_of_lt hKM_pos))
    hCn_nn hgnx_meas hψ_meas hgnx_nn hgnx_bd hψ_bd
  -- Transfer `ψ = log(gnx / Meq)` to `v, w, v', w'` a.e. on `collMeasure`
  let Nset : Set Vec3 := {v | ψ v ≠ Real.log (gnx v / Meq v)}
  have hN_meas : MeasurableSet Nset :=
    (measurableSet_eq_fun hψ_meas (Real.measurable_log.comp (hgnx_meas.div hM_meas))).compl
  have hne_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ‖q.1.1 - q.1.2‖ ≠ 0 := by
    have hprod : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume), vw.1 - vw.2 ≠ 0 := by
      have hmeas_ne : MeasurableSet {vw : Vec3 × Vec3 | vw.1 - vw.2 ≠ 0} :=
        (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl
      exact (Measure.ae_prod_iff_ae_ae hmeas_ne).mpr (Eventually.of_forall fun v => by
        have hzero : volume {w : Vec3 | ¬v - w ≠ 0} = 0 := by
          have heq : {w : Vec3 | ¬v - w ≠ 0} = {v} := by ext w; simp [sub_eq_zero, eq_comm]
          rw [heq]; exact measure_singleton v
        exact ae_iff.mpr hzero)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hprod] with q hq
    exact norm_ne_zero_iff.mpr hq
  have hcoll_ψ_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
      ψ q.1.1 = Real.log (gnx q.1.1 / Meq q.1.1) ∧
      ψ q.1.2 = Real.log (gnx q.1.2 / Meq q.1.2) ∧
      ψ (vPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) ∧
      ψ (wPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) := by
    have h1 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ψ q.1.1 = Real.log (gnx q.1.1 / Meq q.1.1) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hx_ψ)
    have h2 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ψ q.1.2 = Real.log (gnx q.1.2 / Meq q.1.2) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hx_ψ)
    have h3 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ψ (vPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1)) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
          ((measurable_const.indicator hN_meas).comp (by unfold vPost; fun_prop))
      have hl : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1) ∂collMeasure) = 0 := by
        unfold collMeasure
        rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
        rw [collision_exchange_lintegral (fun _ _ v' _ => Nset.indicator (fun _ => (1 : ℝ≥0∞)) v')
          ((measurable_const.indicator hN_meas).comp (measurable_fst.comp measurable_snd))]
        have hm2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) q.1.1) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
            ((measurable_const.indicator hN_meas).comp (measurable_fst.comp measurable_fst))
        refine (lintegral_eq_zero_iff' hm2.lintegral_prod_right'.lintegral_prod_right'.aemeasurable).mpr ?_
        filter_upwards [hx_ψ] with v hv
        have hv' : v ∉ Nset := by simp [Nset, hv]
        simp [Set.indicator_of_notMem hv']
      filter_upwards [(lintegral_eq_zero_iff hm1).mp hl, hne_ae] with q hq1 hq2
      have hpos : ENNReal.ofReal ‖q.1.1 - q.1.2‖ ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq2))
      have hind0 : Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1) = 0 :=
        (mul_eq_zero.mp hq1).resolve_left hpos
      by_contra hne
      have hmem : vPost q.1.1 q.1.2 q.2.1 ∈ Nset := hne
      simp [Set.indicator_of_mem hmem] at hind0
    have h4 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ψ (wPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1)) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
          ((measurable_const.indicator hN_meas).comp (by unfold wPost; fun_prop))
      have hl : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1) ∂collMeasure) = 0 := by
        unfold collMeasure
        rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
        rw [collision_exchange_lintegral (fun _ _ _ w' => Nset.indicator (fun _ => (1 : ℝ≥0∞)) w')
          ((measurable_const.indicator hN_meas).comp (measurable_snd.comp measurable_snd))]
        have hzero_v : ∀ v : Vec3,
            (∫⁻ w : Vec3, ∫⁻ _σ : Sphere2,
              ENNReal.ofReal ‖v - w‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) w ∂sphereProb) = 0 := by
          intro v
          have hm2 : Measurable (fun p : Vec3 × Sphere2 =>
              ENNReal.ofReal ‖v - p.1‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
            (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖v - p.1‖).mul
              ((measurable_const.indicator hN_meas).comp measurable_fst)
          refine (lintegral_eq_zero_iff' hm2.lintegral_prod_right'.aemeasurable).mpr ?_
          filter_upwards [hx_ψ] with w hw
          have hw' : w ∉ Nset := by simp [Nset, hw]
          simp [Set.indicator_of_notMem hw']
        simp_rw [hzero_v]; simp
      filter_upwards [(lintegral_eq_zero_iff hm1).mp hl, hne_ae] with q hq1 hq2
      have hpos : ENNReal.ofReal ‖q.1.1 - q.1.2‖ ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq2))
      have hind0 : Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1) = 0 :=
        (mul_eq_zero.mp hq1).resolve_left hpos
      by_contra hne
      have hmem : wPost q.1.1 q.1.2 q.2.1 ∈ Nset := hne
      simp [Set.indicator_of_mem hmem] at hind0
    filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
    exact ⟨hq1, hq2, hq3, hq4⟩
  have hsym_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1) - gnx q.1.1 * gnx q.1.2) =
      -(‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) := by
    filter_upwards [hcoll_ψ_ae] with q ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    have hM_eq := maxwellian_mul_post m0 temp u q.1.1 q.1.2 q.2
    have hlog_eq :
        Real.log (gnx q.1.1 / Meq q.1.1) + Real.log (gnx q.1.2 / Meq q.1.2) -
        Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) -
        Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) =
        Real.log ((gnx q.1.1 * gnx q.1.2) /
          (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))) := by
      rw [Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (mul_pos (hgnx_pos _) (hgnx_pos _)))
          (ne_of_gt (mul_pos (hgnx_pos _) (hgnx_pos _))),
        Real.log_mul (ne_of_gt (hgnx_pos _)) (ne_of_gt (hgnx_pos _)),
        Real.log_mul (ne_of_gt (hgnx_pos _)) (ne_of_gt (hgnx_pos _))]
      have hMlog : Real.log (Meq q.1.1) + Real.log (Meq q.1.2) =
          Real.log (Meq (vPost q.1.1 q.1.2 q.2.1)) + Real.log (Meq (wPost q.1.1 q.1.2 q.2.1)) := by
        rw [← Real.log_mul (ne_of_gt (hM_pos _)) (ne_of_gt (hM_pos _)),
          ← Real.log_mul (ne_of_gt (hM_pos _)) (ne_of_gt (hM_pos _))]
        exact congrArg Real.log hM_eq.symm
      linarith
    rw [hlog_eq]; ring
  have hdiss_int_coll : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) collMeasure :=
    h4int.neg.congr (by filter_upwards [hsym_ae] with q hq; dsimp only [Pi.neg_apply]; linarith)
  have hdiss_nn : ∀ q : (Vec3 × Vec3) × Sphere2,
      0 ≤ ‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)))) := by
    intro q
    refine mul_nonneg (norm_nonneg _) ?_
    have ha := mul_pos (hgnx_pos q.1.1) (hgnx_pos q.1.2)
    have hb := mul_pos (hgnx_pos (vPost q.1.1 q.1.2 q.2.1)) (hgnx_pos (wPost q.1.1 q.1.2 q.2.1))
    have h2 := two_mul_sub_sq_le_entropy_prod ha hb
    nlinarith [sq_nonneg (gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))]
  have hdiss_term_eq : ∀ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        dissipTerm (gnx q.1.1 * gnx q.1.2)
          (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) =
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) := by
    intro q
    have ha := mul_pos (hgnx_pos q.1.1) (hgnx_pos q.1.2)
    have hb := mul_pos (hgnx_pos (vPost q.1.1 q.1.2 q.2.1)) (hgnx_pos (wPost q.1.1 q.1.2 q.2.1))
    unfold dissipTerm
    rw [ite_eq_right (by intro h; linarith [h.1]),
      ite_eq_right (by intro h; rcases h with h | h <;> linarith),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
  have hlint_eq :
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) =
      ∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
          ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
            Real.log ((gnx q.1.1 * gnx q.1.2) /
              (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) ∂collMeasure := by
    have hm_d : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
          ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
            Real.log ((gnx q.1.1 * gnx q.1.2) /
              (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)))))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => gnx q.1.1 * gnx q.1.2) :=
        (hgnx_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hgnx_meas.comp (measurable_snd.comp measurable_fst))
      have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) :=
        (hgnx_meas.comp (by unfold vPost; fun_prop)).mul
          (hgnx_meas.comp (by unfold wPost; fun_prop))
      exact ENNReal.measurable_ofReal.comp
        (h1.mul ((h2.sub h3).mul (Real.measurable_log.comp (h2.div h3))))
    unfold collMeasure
    rw [lintegral_prod _ hm_d.aemeasurable, lintegral_prod _ hm_d.lintegral_prod_right'.aemeasurable]
    congr 1; ext v; congr 1; ext w; congr 1; ext σ
    exact hdiss_term_eq ((v, w), σ)
  have hlint_lt_top :
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) < ⊤ := by
    rw [hlint_eq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hdiss_nn)).mp hdiss_int_coll.hasFiniteIntegral
  have hQ_gnx_val : (∫ v : Vec3, ψ v * Q gnx v) =
      -((1 / 4 : ℝ) * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb).toReal) := by
    rw [hQ_gnx_eq, integral_congr_ae hsym_ae, integral_neg, hlint_eq,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdiss_nn)
        hdiss_int_coll.aestronglyMeasurable]
    ring
  -- Remainder bound via `integrable_mul_Qplus_and_loss`
  have hgM := integrable_mul_Qplus_and_loss hp hM0 (le_of_lt hKM_pos) hCn_nn
    hgx_meas hM_meas hψ_meas hgx_nn hM_nn hx_bd hM_bd hψ_bd
  have hMg := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) hM0 hCn_nn
    hM_meas hgx_meas hψ_meas hM_nn hgx_nn hM_bd hx_bd hψ_bd
  have hR_int : Integrable (fun v : Vec3 =>
      ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) volume ∧
      |∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)| ≤
        C_n * (8 * M * KM * IpReal * IpReal) := by
    have h1_int : Integrable (fun v : Vec3 => |ψ v| * Qplus gx Meq v) volume := by
      have h1 := hgM.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
          ‖v - w‖ * |ψ v| * (gx (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) =
          fun v => |ψ v| * Qplus gx Meq v := by
        ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w
        rw [← integral_const_mul]; congr 1; ext σ; ring
      rwa [hrew] at h1
    have h2_int : Integrable (fun v : Vec3 => |ψ v| * Qplus Meq gx v) volume := by
      have h1 := hMg.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
          ‖v - w‖ * |ψ v| * (Meq (vPost v w σ.1) * gx (wPost v w σ.1)) ∂sphereProb) =
          fun v => |ψ v| * Qplus Meq gx v := by
        ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w
        rw [← integral_const_mul]; congr 1; ext σ; ring
      rwa [hrew] at h1
    have h3_int : Integrable (fun v : Vec3 => |ψ v| * (gx v * nu Meq v)) volume := by
      have h1 := hgM.2.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
          ‖v - w‖ * |ψ v| * (gx v * Meq w) ∂sphereProb) =
          fun v => |ψ v| * (gx v * nu Meq v) := by
        ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      rwa [hrew] at h1
    have h4_int : Integrable (fun v : Vec3 => |ψ v| * (Meq v * nu gx v)) volume := by
      have h1 := hMg.2.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
          ‖v - w‖ * |ψ v| * (Meq v * gx w) ∂sphereProb) =
          fun v => |ψ v| * (Meq v * nu gx v) := by
        ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      rwa [hrew] at h1
    have hdom_R : Integrable (fun v : Vec3 =>
        |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
        |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v)) volume :=
      ((h1_int.add h2_int).add h3_int).add h4_int
    have hm_R : Measurable (fun v : Vec3 =>
        ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) := by
      have hm1 : Measurable (Qplus gx Meq) := by
        have hq : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ‖q.1.1 - q.1.2‖ * (gx (vPost q.1.1 q.1.2 q.2.1) * Meq (wPost q.1.1 q.1.2 q.2.1))) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
            ((hgx_meas.comp (by unfold vPost; fun_prop)).mul (hM_meas.comp (by unfold wPost; fun_prop)))
        exact (hq.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
      have hm2 : Measurable (Qplus Meq gx) := by
        have hq : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ‖q.1.1 - q.1.2‖ * (Meq (vPost q.1.1 q.1.2 q.2.1) * gx (wPost q.1.1 q.1.2 q.2.1))) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
            ((hM_meas.comp (by unfold vPost; fun_prop)).mul (hgx_meas.comp (by unfold wPost; fun_prop)))
        exact (hq.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
      have hm3 : Measurable (nu Meq) := by
        have hq : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * Meq q.2) :=
          (by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (hM_meas.comp measurable_snd)
        exact hq.stronglyMeasurable.integral_prod_right'.measurable
      have hm4 : Measurable (nu gx) := by
        have hq : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * gx q.2) :=
          (by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (hgx_meas.comp measurable_snd)
        exact hq.stronglyMeasurable.integral_prod_right'.measurable
      exact hψ_meas.mul (((hm1.add hm2).sub (hgx_meas.mul hm3)).sub (hM_meas.mul hm4))
    have hpt_R : ∀ v : Vec3,
        ‖ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ ≤
          |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
          |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v) := by
      intro v
      have ha : 0 ≤ Qplus gx Meq v := integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hgx_nn _) (hM_nn _))
      have hb : 0 ≤ Qplus Meq gx v := integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hM_nn _) (hgx_nn _))
      have hc : 0 ≤ gx v * nu Meq v := mul_nonneg (hgx_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hM_nn _))
      have hd : 0 ≤ Meq v * nu gx v := mul_nonneg (hM_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hgx_nn _))
      rw [Real.norm_eq_abs, abs_mul]
      have htri : |Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v| ≤
          Qplus gx Meq v + Qplus Meq gx v + gx v * nu Meq v + Meq v * nu gx v := by
        rw [abs_le]; constructor <;> linarith
      calc |ψ v| * |Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v|
          ≤ |ψ v| * (Qplus gx Meq v + Qplus Meq gx v + gx v * nu Meq v + Meq v * nu gx v) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = _ := by ring
    have hint_R := hdom_R.mono' hm_R.aestronglyMeasurable (Eventually.of_forall hpt_R)
    refine ⟨hint_R, ?_⟩
    have hfin_bound : ENNReal.ofReal (2 * C_n * M * KM) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) ≠ ⊤ :=
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp).ne
    have htoReal_val : (ENNReal.ofReal (2 * C_n * M * KM) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))))).toReal =
        2 * C_n * M * KM * IpReal * IpReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hb1 : (∫ v : Vec3, |ψ v| * Qplus gx Meq v) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn1 : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus gx Meq v := fun v =>
        mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hgx_nn _) (hM_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn1) h1_int.aestronglyMeasurable
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hgM.2.2.1
    have hb2 : (∫ v : Vec3, |ψ v| * Qplus Meq gx v) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn2 : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus Meq gx v := fun v =>
        mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hM_nn _) (hgx_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn2) h2_int.aestronglyMeasurable
      have hle := hMg.2.2.1
      rw [show 2 * C_n * KM * M = 2 * C_n * M * KM by ring] at hle
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hle
    have hb3 : (∫ v : Vec3, |ψ v| * (gx v * nu Meq v)) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn3 : ∀ v : Vec3, 0 ≤ |ψ v| * (gx v * nu Meq v) := fun v =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (hgx_nn _) (integral_nonneg fun w =>
          mul_nonneg (norm_nonneg _) (hM_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn3) h3_int.aestronglyMeasurable
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hgM.2.2.2
    have hb4 : (∫ v : Vec3, |ψ v| * (Meq v * nu gx v)) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn4 : ∀ v : Vec3, 0 ≤ |ψ v| * (Meq v * nu gx v) := fun v =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (hM_nn _) (integral_nonneg fun w =>
          mul_nonneg (norm_nonneg _) (hgx_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn4) h4_int.aestronglyMeasurable
      have hle := hMg.2.2.2
      rw [show 2 * C_n * KM * M = 2 * C_n * M * KM by ring] at hle
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hle
    have h12 : Integrable (fun v : Vec3 => |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v) volume :=
      h1_int.add h2_int
    have h123 : Integrable (fun v : Vec3 =>
        (|ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v) + |ψ v| * (gx v * nu Meq v)) volume :=
      h12.add h3_int
    calc |∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)|
        = ‖∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ v : Vec3, ‖ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Vec3, (|ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
            |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v)) :=
          integral_mono hint_R.norm hdom_R hpt_R
      _ = (∫ v, |ψ v| * Qplus gx Meq v) + (∫ v, |ψ v| * Qplus Meq gx v) +
          (∫ v, |ψ v| * (gx v * nu Meq v)) + (∫ v, |ψ v| * (Meq v * nu gx v)) := by
          rw [integral_add h123 h4_int, integral_add h12 h3_int, integral_add h1_int h2_int]
      _ ≤ 2 * C_n * M * KM * IpReal * IpReal + 2 * C_n * M * KM * IpReal * IpReal +
          2 * C_n * M * KM * IpReal * IpReal + 2 * C_n * M * KM * IpReal * IpReal := by linarith
      _ = C_n * (8 * M * KM * IpReal * IpReal) := by ring
  refine ⟨hlint_lt_top, ?_⟩
  have hsplit_ae : ∀ᵐ v : Vec3 ∂volume,
      Real.log (gnx v / Meq v) * Q gx v =
        ψ v * Q gnx v -
          ε * (ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) := by
    filter_upwards [hx_ψ, Q_add_eps_maxwellian_ae hp hM0 hm0 htemp hε0 hgx_meas hgx_nn hx_bd] with v hv1 hv2
    rw [← hv1, hv2]; ring
  rw [integral_congr_ae hsplit_ae, integral_sub hQ_gnx_int (hR_int.1.const_mul ε),
    integral_const_mul, hQ_gnx_val]
  have hR_le : -(ε * ∫ v : Vec3, ψ v *
      (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) ≤
      ε * C_n * (8 * M * KM * IpReal * IpReal) := by
    have habs := hR_int.2
    rw [abs_le] at habs
    nlinarith
  linarith

set_option maxHeartbeats 400000 in
/-- **Lemma 3.1 (`lem:H`, Conservation laws and H-theorem):**
For any mild planar solution `f` with `PlanarDatum p (f 0) m0 u temp`, mass, momentum, and energy
are conserved for all `t ≥ 0`, relative entropy is nonnegative, and for all `0 ≤ a ≤ t`,
`H(f(t) | M) + ∫_a^t 𝔇(s) ds ≤ H(f(a) | M)`. -/
theorem lem_H
    (_hZ4 : ZhuGainLossZ4)
    {p m0 temp : ℝ} {u : Vec3} {f : ℝ → Torus1 × Vec3 → ℝ}
    (hsol : IsMildPlanarSol p f)
    (hdat : PlanarDatum p (f 0) m0 u temp) :
    (∀ t ≥ 0, mass1D (f t) = m0 ∧ momentum1D (f t) = m0 • u ∧
      energy1D (f t) = m0 * (‖u‖ ^ 2 + 3 * temp) ∧
      0 ≤ relEntropy1D (f t) (maxwellian m0 u temp)) ∧
    (∀ a t : ℝ, 0 ≤ a → a ≤ t →
      ENNReal.ofReal (relEntropy1D (f t) (maxwellian m0 u temp)) +
        (∫⁻ s in Icc a t, dissipation1D (f s)) ≤
      ENNReal.ofReal (relEntropy1D (f a) (maxwellian m0 u temp))) := by
  have hp : 6 < p := hdat.hp
  have hm0 : 0 < m0 := hdat.hm0
  have htemp : 0 < temp := hdat.htemp
  let Meq : Vec3 → ℝ := maxwellian m0 u temp
  have hM_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hM_pos : ∀ v, 0 < Meq v := fun v => maxwellian_pos hm0 htemp u v
  have hM_nn : ∀ v, 0 ≤ Meq v := fun v => le_of_lt (hM_pos v)
  obtain ⟨KM, hKM_pos, hKM⟩ := maxwellian_weighted_bound p m0 temp u (by linarith) hm0 htemp
  have hM_bd : weightedSupENNVel p Meq ≤ ENNReal.ofReal KM := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
    dsimp only; rw [abs_of_nonneg (hM_nn v)]; exact ENNReal.ofReal_le_ofReal (hKM v)
  have hf_meas_t : ∀ t : ℝ, Measurable (f t) := fun t =>
    hsol.meas.comp (measurable_const.prodMk measurable_id)
  have hQ_meas : Measurable (fun q : ℝ × Torus1 × Vec3 => Q (fun w => f q.1 (q.2.1, w)) q.2.2) :=
    measurable_Q_planar hsol.meas
  -- Helper: integrability of `ang v ^ 2 * f t xv` for any `t ≥ 0`
  have hf_int_ang2 : ∀ t ≥ 0, Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * f t xv) volume := by
    intro t ht
    obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc t ht
    have hdom_v : Integrable (fun v : Vec3 => M * ang v ^ (-(p - 2))) volume :=
      (integrable_ang_rpow_neg (by linarith)).const_mul M
    have hdom : Integrable (fun xv : Torus1 × Vec3 => M * ang xv.2 ^ (-(p - 2))) volume := by
      have h1 : Integrable (fun _ : Torus1 => (1 : ℝ)) volume := integrable_const 1
      rw [Measure.volume_eq_prod]; simpa using h1.mul_prod hdom_v
    refine hdom.mono' ((by unfold ang angR; fun_prop : Measurable fun xv : Torus1 × Vec3 =>
        ang xv.2 ^ 2).mul (hf_meas_t t)).aestronglyMeasurable ?_
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f t xv|))] with xv hxv
    have hnn := hsol.nonneg t ht xv
    have hle := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hM t ⟨ht, le_rfl⟩))
    rw [abs_of_nonneg hnn] at hle
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    have hmul : ang xv.2 ^ 2 * f t xv = ang xv.2 ^ (-(p - 2)) * (ang xv.2 ^ p * f t xv) := by
      rw [← mul_assoc, ← Real.rpow_natCast (ang xv.2) 2, ← Real.rpow_add (ang_pos _)]
      congr 2; push_cast; ring
    rw [hmul, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
  -- Helper: joint integrability of `ψ(s, x, v) * Q(f s (x, ·)) v` on `Ioc a t × (𝕋 × ℝ³)` when
  -- `|ψ(s, x, v)| ≤ Cψ * ang v ^ 2`
  have hjoint_Q_int : ∀ (a t Cψ : ℝ) (ψ : ℝ → Torus1 × Vec3 → ℝ),
      0 ≤ a → a ≤ t → 0 ≤ Cψ →
      Measurable (Function.uncurry ψ) →
      (∀ s ∈ Ioc a t, ∀ᵐ xv : Torus1 × Vec3 ∂volume, |ψ s xv| ≤ Cψ * ang xv.2 ^ 2) →
      Integrable (fun q : ℝ × Torus1 × Vec3 =>
        ψ q.1 (shift1D q.1 q.2) * Q (fun w => f q.1 ((shift1D q.1 q.2).1, w)) q.2.2)
        ((volume.restrict (Ioc a t)).prod volume) := by
    intro a t Cψ ψ ha hat hCψ hψ_meas hψ_bd
    obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc t (le_trans ha hat)
    have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
      lintegral_ang_rpow_neg_lt_top (by linarith)
    have hm_shift : Measurable (fun q : ℝ × Torus1 × Vec3 => (q.1, shift1D q.1 q.2)) := by
      unfold shift1D; fun_prop
    have hm_int : Measurable (fun q : ℝ × Torus1 × Vec3 =>
        ψ q.1 (shift1D q.1 q.2) * Q (fun w => f q.1 ((shift1D q.1 q.2).1, w)) q.2.2) :=
      (hψ_meas.comp hm_shift).mul (hQ_meas.comp hm_shift)
    refine ⟨hm_int.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm_meas : Measurable (fun q : ℝ × Torus1 × Vec3 =>
        ENNReal.ofReal ‖ψ q.1 (shift1D q.1 q.2) * Q (fun w => f q.1 ((shift1D q.1 q.2).1, w)) q.2.2‖) :=
      ENNReal.measurable_ofReal.comp hm_int.norm
    rw [lintegral_prod _ hnorm_meas.aemeasurable]
    have hslice_le : ∀ s ∈ Ioc a t,
        (∫⁻ xv : Torus1 × Vec3,
          ENNReal.ofReal ‖ψ s (shift1D s xv) * Q (fun w => f s ((shift1D s xv).1, w)) xv.2‖) ≤
          ENNReal.ofReal (4 * Cψ * M * M) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans ha (le_of_lt hs.1)
      have hs_Icc : s ∈ Icc (0 : ℝ) t := ⟨hs0, hs.2⟩
      have hm_s : Measurable (fun xv : Torus1 × Vec3 =>
          ENNReal.ofReal ‖ψ s xv * Q (fun w => f s (xv.1, w)) xv.2‖) :=
        ENNReal.measurable_ofReal.comp
          ((hψ_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hQ_meas.comp (measurable_const.prodMk measurable_id))).norm
      have hmp := shift1D_measurePreserving s
      have hcomp_s : (∫⁻ xv : Torus1 × Vec3,
          ENNReal.ofReal ‖ψ s (shift1D s xv) * Q (fun w => f s ((shift1D s xv).1, w)) xv.2‖) =
          ∫⁻ xv : Torus1 × Vec3, ENNReal.ofReal ‖ψ s xv * Q (fun w => f s (xv.1, w)) xv.2‖ :=
        hmp.lintegral_comp hm_s
      rw [hcomp_s, Measure.volume_eq_prod, lintegral_prod _ hm_s.aemeasurable]
      have hx_ae : ∀ᵐ x : Torus1 ∂volume,
          (∫⁻ v : Vec3, ENNReal.ofReal ‖ψ s (x, v) * Q (fun w => f s (x, w)) v‖) ≤
            ENNReal.ofReal (4 * Cψ * M * M) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
        have hψ_s_ae : ∀ᵐ x : Torus1 ∂volume, ∀ᵐ v : Vec3 ∂volume, |ψ s (x, v)| ≤ Cψ * ang v ^ 2 := by
          have h' : ∀ᵐ xv : Torus1 × Vec3 ∂(volume.prod volume), |ψ s xv| ≤ Cψ * ang xv.2 ^ 2 := by
            rw [← Measure.volume_eq_prod]; exact hψ_bd s hs
          exact Measure.ae_ae_of_ae_prod h'
        filter_upwards [ae_slice_weightedSupENNVel_le (hM s hs_Icc), hψ_s_ae] with x hx_bd hx_ψ
        have hgx_meas : Measurable (fun v : Vec3 => f s (x, v)) :=
          (hf_meas_t s).comp (measurable_const.prodMk measurable_id)
        have hψx_meas : Measurable (fun v : Vec3 => ψ s (x, v)) :=
          (hψ_meas.comp (measurable_const.prodMk measurable_id)).comp (measurable_const.prodMk measurable_id)
        have h1 := integrable_mul_Qplus_and_loss hp hM0 hM0 hCψ hgx_meas hgx_meas
          (by unfold ang angR; fun_prop : Measurable fun v : Vec3 => Cψ * ang v ^ 2)
          (fun v => hsol.nonneg s hs0 (x, v)) (fun v => hsol.nonneg s hs0 (x, v))
          hx_bd hx_bd (fun v => by rw [abs_of_nonneg (mul_nonneg hCψ (sq_nonneg _))])
        have hpt : ∀ᵐ v : Vec3 ∂volume,
            ENNReal.ofReal ‖ψ s (x, v) * Q (fun w => f s (x, w)) v‖ ≤
              ENNReal.ofReal ((Cψ * ang v ^ 2) * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) +
              ENNReal.ofReal ((Cψ * ang v ^ 2) * (f s (x, v) * nu (fun w => f s (x, w)) v)) := by
          filter_upwards [hx_ψ] with v hv
          have hQp_nn : 0 ≤ Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v :=
            integral_nonneg fun w => integral_nonneg fun σ =>
              mul_nonneg (norm_nonneg _) (mul_nonneg (hsol.nonneg s hs0 _) (hsol.nonneg s hs0 _))
          have hnu_nn : 0 ≤ f s (x, v) * nu (fun w => f s (x, w)) v :=
            mul_nonneg (hsol.nonneg s hs0 _) (integral_nonneg fun w =>
              mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCψ (sq_nonneg _)) hQp_nn)
              (mul_nonneg (mul_nonneg hCψ (sq_nonneg _)) hnu_nn)]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.norm_eq_abs, abs_mul]
          have hQle : |Q (fun w => f s (x, w)) v| ≤
              Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
              f s (x, v) * nu (fun w => f s (x, w)) v := by
            unfold Q; rw [abs_le]; constructor <;> linarith
          calc |ψ s (x, v)| * |Q (fun w => f s (x, w)) v|
              ≤ (Cψ * ang v ^ 2) * (Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
                  f s (x, v) * nu (fun w => f s (x, w)) v) :=
                mul_le_mul hv hQle (abs_nonneg _) (mul_nonneg hCψ (sq_nonneg _))
            _ = _ := by ring
        refine (lintegral_mono_ae hpt).trans ?_
        have hm_a : Measurable (fun v : Vec3 =>
            ENNReal.ofReal (Cψ * ang v ^ 2 * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v)) := by
          have hmQp : Measurable (fun v : Vec3 =>
              Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) := by
            have h1' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
                ‖q.1.1 - q.1.2‖ * (f s (x, vPost q.1.1 q.1.2 q.2.1) * f s (x, wPost q.1.1 q.1.2 q.2.1))) :=
              (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
                ((hgx_meas.comp (by unfold vPost; fun_prop)).mul (hgx_meas.comp (by unfold wPost; fun_prop)))
            exact (h1'.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
          have hm_ang : Measurable (fun v : Vec3 => Cψ * ang v ^ 2) := by unfold ang angR; fun_prop
          exact ENNReal.measurable_ofReal.comp (hm_ang.mul hmQp)
        rw [lintegral_add_left hm_a]
        have h1_a : (∫⁻ v : Vec3, ENNReal.ofReal (Cψ * ang v ^ 2 *
            Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v)) ≤
            ENNReal.ofReal (2 * Cψ * M * M) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
          simpa [abs_of_nonneg (mul_nonneg hCψ (sq_nonneg _))] using h1.2.2.1
        have h1_b : (∫⁻ v : Vec3, ENNReal.ofReal (Cψ * ang v ^ 2 *
            (f s (x, v) * nu (fun w => f s (x, w)) v))) ≤
            ENNReal.ofReal (2 * Cψ * M * M) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
          simpa [abs_of_nonneg (mul_nonneg hCψ (sq_nonneg _))] using h1.2.2.2
        calc _ ≤ ENNReal.ofReal (2 * Cψ * M * M) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) +
              ENNReal.ofReal (2 * Cψ * M * M) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := add_le_add h1_a h1_b
          _ = ENNReal.ofReal (4 * Cψ * M * M) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
              rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 3; ring
      calc (∫⁻ x : Torus1, ∫⁻ v : Vec3, ENNReal.ofReal ‖ψ s (x, v) * Q (fun w => f s (x, w)) v‖)
          ≤ ∫⁻ _x : Torus1, ENNReal.ofReal (4 * Cψ * M * M) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := lintegral_mono_ae hx_ae
        _ = ENNReal.ofReal (4 * Cψ * M * M) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
              (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
            rw [lintegral_const, volume_torus1_univ, mul_one]
    have hconst_lt : ENNReal.ofReal (4 * Cψ * M * M) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hslice_le) ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hconst_lt ENNReal.ofReal_lt_top
  -- Part 1: Conservation of any collision invariant `φ` with `|φ v| ≤ Cφ * ang v ^ 2`
  have hcons : ∀ (φ : Vec3 → ℝ) (Cφ : ℝ), 0 ≤ Cφ → Measurable φ →
      (∀ v, |φ v| ≤ Cφ * ang v ^ 2) →
      (∀ v w : Vec3, ∀ σ : Sphere2, φ (vPost v w σ.1) + φ (wPost v w σ.1) = φ v + φ w) →
      ∀ t ≥ 0, (∫ xv : Torus1 × Vec3, φ xv.2 * f t xv) = ∫ xv : Torus1 × Vec3, φ xv.2 * f 0 xv := by
    intro φ Cφ hCφ hφ_meas hφ_bd hφ_inv t ht
    obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc t ht
    have h_int_t : Integrable (fun xv : Torus1 × Vec3 => φ xv.2 * f t xv) volume :=
      ((hf_int_ang2 t ht).const_mul Cφ).mono'
        ((hφ_meas.comp measurable_snd).mul (hf_meas_t t)).aestronglyMeasurable
        (Eventually.of_forall fun xv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsol.nonneg t ht xv)]
          calc |φ xv.2| * f t xv ≤ (Cφ * ang xv.2 ^ 2) * f t xv :=
                mul_le_mul_of_nonneg_right (hφ_bd xv.2) (hsol.nonneg t ht xv)
            _ = Cφ * (ang xv.2 ^ 2 * f t xv) := by ring)
    have h_int_0 : Integrable (fun xv : Torus1 × Vec3 => φ xv.2 * f 0 xv) volume :=
      ((hf_int_ang2 0 le_rfl).const_mul Cφ).mono'
        ((hφ_meas.comp measurable_snd).mul (hf_meas_t 0)).aestronglyMeasurable
        (Eventually.of_forall fun xv => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsol.nonneg 0 le_rfl xv)]
          calc |φ xv.2| * f 0 xv ≤ (Cφ * ang xv.2 ^ 2) * f 0 xv :=
                mul_le_mul_of_nonneg_right (hφ_bd xv.2) (hsol.nonneg 0 le_rfl xv)
            _ = Cφ * (ang xv.2 ^ 2 * f 0 xv) := by ring)
    have h_joint := hjoint_Q_int 0 t Cφ (fun _ xv => φ xv.2) le_rfl ht hCφ
      (hφ_meas.comp (measurable_snd.comp measurable_snd))
      (fun _ _ => Eventually.of_forall fun xv => hφ_bd xv.2)
    have hshift_eq : (∫ xv : Torus1 × Vec3, φ xv.2 * f t xv) =
        ∫ xv : Torus1 × Vec3, φ xv.2 * f t (shift1D t xv) :=
      ((shift1DEquiv_mp t).integral_comp' (fun xv => φ xv.2 * f t xv)).symm
    have hae_eq : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        φ xv.2 * f t (shift1D t xv) - φ xv.2 * f 0 xv =
          ∫ s in Ioc (0 : ℝ) t, φ xv.2 * Q (fun w => f s ((shift1D s xv).1, w)) xv.2 := by
      filter_upwards [hsol.mild_eq] with xv hxv
      have h1 := (hxv t ht).2
      rw [h1, mul_add, add_sub_cancel_left, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht]
    have h_int_ts : Integrable (fun xv : Torus1 × Vec3 => φ xv.2 * f t (shift1D t xv)) volume :=
      ((shift1DEquiv_mp t).integrable_comp_emb (shift1DEquiv t).measurableEmbedding).mpr h_int_t
    have hdiff_eq : (∫ xv : Torus1 × Vec3, φ xv.2 * f t xv) - (∫ xv : Torus1 × Vec3, φ xv.2 * f 0 xv) =
        ∫ s in Ioc (0 : ℝ) t, ∫ xv : Torus1 × Vec3,
          φ xv.2 * Q (fun w => f s ((shift1D s xv).1, w)) xv.2 := by
      rw [hshift_eq, ← integral_sub h_int_ts h_int_0, integral_congr_ae hae_eq]
      exact (integral_integral_swap h_joint).symm
    have hzero_s : ∀ s ∈ Ioc (0 : ℝ) t,
        (∫ xv : Torus1 × Vec3, φ xv.2 * Q (fun w => f s ((shift1D s xv).1, w)) xv.2) = 0 := by
      intro s hs
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hcomp_eq : (∫ xv : Torus1 × Vec3, φ xv.2 * Q (fun w => f s ((shift1D s xv).1, w)) xv.2) =
          ∫ xv : Torus1 × Vec3, φ xv.2 * Q (fun w => f s (xv.1, w)) xv.2 :=
        (shift1DEquiv_mp s).integral_comp' (fun yv : Torus1 × Vec3 => φ yv.2 * Q (fun w => f s (yv.1, w)) yv.2)
      rw [hcomp_eq]
      -- Use Fubini on `Torus1 × Vec3` and `integral_mul_Q_eq_quarter` for a.e. `x`!
      have hslice_int : Integrable (fun xv : Torus1 × Vec3 => φ xv.2 * Q (fun w => f s (xv.1, w)) xv.2)
          (volume.prod volume) := by
        have hm_Q_s : Measurable (fun xv : Torus1 × Vec3 => Q (fun w => f s (xv.1, w)) xv.2) :=
          measurable_Q_planar_slice (hf_meas_t s)
        have hm_s : Measurable (fun xv : Torus1 × Vec3 => φ xv.2 * Q (fun w => f s (xv.1, w)) xv.2) :=
          (hφ_meas.comp measurable_snd).mul hm_Q_s
        have hm_sn : Measurable (fun xv : Torus1 × Vec3 =>
            ENNReal.ofReal ‖φ xv.2 * Q (fun w => f s (xv.1, w)) xv.2‖) :=
          ENNReal.measurable_ofReal.comp hm_s.norm
        have hfin : (∫⁻ xv : Torus1 × Vec3,
            ENNReal.ofReal ‖φ xv.2 * Q (fun w => f s (xv.1, w)) xv.2‖ ∂(volume.prod volume)) < ⊤ := by
          rw [lintegral_prod _ hm_sn.aemeasurable]
          have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
            lintegral_ang_rpow_neg_lt_top (by linarith)
          have hax : ∀ᵐ x : Torus1 ∂volume,
              (∫⁻ v : Vec3, ENNReal.ofReal ‖φ v * Q (fun w => f s (x, w)) v‖) ≤
                ENNReal.ofReal (4 * Cφ * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
            filter_upwards [ae_slice_weightedSupENNVel_le (hM s ⟨hs0, hs.2⟩)] with x hx_bd
            have hgx_meas : Measurable (fun v : Vec3 => f s (x, v)) :=
              (hf_meas_t s).comp (measurable_const.prodMk measurable_id)
            have h1 := integrable_mul_Qplus_and_loss hp hM0 hM0 hCφ hgx_meas hgx_meas hφ_meas
              (fun v => hsol.nonneg s hs0 (x, v)) (fun v => hsol.nonneg s hs0 (x, v))
              hx_bd hx_bd hφ_bd
            have hpt : ∀ v : Vec3,
                ENNReal.ofReal ‖φ v * Q (fun w => f s (x, w)) v‖ ≤
                  ENNReal.ofReal (|φ v| * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) +
                  ENNReal.ofReal (|φ v| * (f s (x, v) * nu (fun w => f s (x, w)) v)) := by
              intro v
              have hQp_nn : 0 ≤ Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v :=
                integral_nonneg fun w => integral_nonneg fun σ =>
                  mul_nonneg (norm_nonneg _) (mul_nonneg (hsol.nonneg s hs0 _) (hsol.nonneg s hs0 _))
              have hnu_nn : 0 ≤ f s (x, v) * nu (fun w => f s (x, w)) v :=
                mul_nonneg (hsol.nonneg s hs0 _) (integral_nonneg fun w =>
                  mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))
              rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hQp_nn) (mul_nonneg (abs_nonneg _) hnu_nn)]
              apply ENNReal.ofReal_le_ofReal
              rw [Real.norm_eq_abs, abs_mul]
              have hQle : |Q (fun w => f s (x, w)) v| ≤
                  Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
                  f s (x, v) * nu (fun w => f s (x, w)) v := by
                unfold Q; rw [abs_le]; constructor <;> linarith
              calc |φ v| * |Q (fun w => f s (x, w)) v|
                  ≤ |φ v| * (Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
                      f s (x, v) * nu (fun w => f s (x, w)) v) :=
                    mul_le_mul_of_nonneg_left hQle (abs_nonneg _)
                _ = _ := by ring
            refine (lintegral_mono hpt).trans ?_
            have hmQp : Measurable (fun v : Vec3 => Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) := by
              have h1' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
                  ‖q.1.1 - q.1.2‖ * (f s (x, vPost q.1.1 q.1.2 q.2.1) * f s (x, wPost q.1.1 q.1.2 q.2.1))) :=
                (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
                  ((hgx_meas.comp (by unfold vPost; fun_prop)).mul (hgx_meas.comp (by unfold wPost; fun_prop)))
              exact (h1'.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
            have hm_a : Measurable (fun v : Vec3 =>
                ENNReal.ofReal (|φ v| * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v)) :=
              ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hφ_meas).mul hmQp)
            rw [lintegral_add_left hm_a]
            have hsum : ENNReal.ofReal (2 * Cφ * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) +
                ENNReal.ofReal (2 * Cφ * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) =
                ENNReal.ofReal (4 * Cφ * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
              rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 3; ring
            exact (add_le_add h1.2.2.1 h1.2.2.2).trans_eq hsum
          refine lt_of_le_of_lt (lintegral_mono_ae hax) ?_
          rw [lintegral_const, volume_torus1_univ, mul_one]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
        exact ⟨hm_s.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hfin⟩
      rw [Measure.volume_eq_prod, integral_prod _ hslice_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_slice_weightedSupENNVel_le (hM s ⟨hs0, hs.2⟩)] with x hx_bd
      have hgx_meas : Measurable (fun v : Vec3 => f s (x, v)) :=
        (hf_meas_t s).comp (measurable_const.prodMk measurable_id)
      rw [(integral_mul_Q_eq_quarter hp hM0 hCφ hgx_meas hφ_meas
        (fun v => hsol.nonneg s hs0 (x, v)) hx_bd hφ_bd).2.2]
      have h0 : ∀ q : (Vec3 × Vec3) × Sphere2,
          φ q.1.1 + φ q.1.2 - φ (vPost q.1.1 q.1.2 q.2.1) - φ (wPost q.1.1 q.1.2 q.2.1) = 0 := by
        intro q; linarith [hφ_inv q.1.1 q.1.2 q.2]
      simp [h0]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero_s, integral_zero] at hdiff_eq
    linarith
  -- Deduce Part 1 (mass, momentum, energy conservation + nonnegativity of relative entropy)
  have hpart1 : ∀ t ≥ 0, mass1D (f t) = m0 ∧ momentum1D (f t) = m0 • u ∧
      energy1D (f t) = m0 * (‖u‖ ^ 2 + 3 * temp) ∧
      0 ≤ relEntropy1D (f t) Meq := by
    intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- mass
      unfold mass1D
      have h := hcons (fun _ => 1) 1 zero_le_one measurable_const
        (fun v => by rw [abs_one, one_mul, ang_sq]; linarith [sq_nonneg ‖v‖])
        (fun _ _ _ => by ring) t ht
      simp only [one_mul] at h
      exact h.trans hdat.eq_mass
    · -- momentum
      ext i
      unfold momentum1D
      have hmom_int : ∀ s ≥ 0, Integrable (fun xv : Torus1 × Vec3 => f s xv • xv.2) volume := fun s hs =>
        (hf_int_ang2 s hs).mono' ((hf_meas_t s).smul measurable_snd).aestronglyMeasurable
          (Eventually.of_forall fun xv => by
            rw [norm_smul, Real.norm_of_nonneg (hsol.nonneg s hs xv)]
            have h1 : ‖xv.2‖ ≤ ang xv.2 ^ 2 := by
              have := norm_le_ang xv.2; have := one_le_ang xv.2; nlinarith
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (hsol.nonneg s hs xv))
      have hproj := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm (hmom_int t ht)
      have hproj0 := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm (hmom_int 0 le_rfl)
      have hcoord := hcons (fun v => v i) 1 zero_le_one
        (EuclideanSpace.proj i).continuous.measurable
        (fun v => by
          have hi : |v i| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have h1 : ‖v‖ ≤ ang v ^ 2 := by
            have := norm_le_ang v; have := one_le_ang v; nlinarith
          linarith)
        (fun v w σ => by
          have hv := congrArg (fun z : Vec3 => z i) (vPost_add_wPost v w σ.1)
          simpa using hv) t ht
      have heq_t : (∫ xv : Torus1 × Vec3, f t xv • xv.2) i = ∫ xv : Torus1 × Vec3, xv.2 i * f t xv := by
        change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (∫ xv : Torus1 × Vec3, f t xv • xv.2) = _
        rw [← hproj]
        congr 1; ext xv; simp [mul_comm]
      have heq_0 : (∫ xv : Torus1 × Vec3, f 0 xv • xv.2) i = ∫ xv : Torus1 × Vec3, xv.2 i * f 0 xv := by
        change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (∫ xv : Torus1 × Vec3, f 0 xv • xv.2) = _
        rw [← hproj0]
        congr 1; ext xv; simp [mul_comm]
      rw [heq_t, hcoord, ← heq_0]
      exact congrArg (fun z : Vec3 => z i) hdat.eq_momentum
    · -- energy
      unfold energy1D
      have h := hcons (fun v => ‖v‖ ^ 2) 1 zero_le_one (by fun_prop)
        (fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul, ang_sq]; linarith)
        (fun v w σ => norm_sq_vPost_add_wPost v w σ) t ht
      exact h.trans hdat.eq_energy
    · -- nonnegativity of relative entropy
      unfold relEntropy1D
      exact integral_nonneg fun xv => relEntropy_integrand_nonneg (hsol.nonneg t ht xv) (hM_pos xv.2)
  refine ⟨hpart1, fun a t ha hat => ?_⟩
  -- Part 2: H-theorem via `f_n = f + ε_n Meq` with `ε_n = 1 / (n + 2)`
  obtain ⟨M, hM0, hM⟩ := hsol.bounded_on_Icc t (le_trans ha hat)
  -- Uniform log-bound constant `C_log` (independent of `ε ∈ (0, 1)`)
  let cM : ℝ := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have hcM_pos : 0 < cM := by positivity
  let C_log : ℝ := |Real.log (1 + M / cM)| + (1 + ‖u‖ ^ 2) / temp + 1
  have hC_log_pos : 0 < C_log := by positivity
  have hlog_bd : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) t, ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        |Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2)| ≤ (|Real.log ε| + C_log) * ang xv.2 ^ 2 := by
    intro ε hε0 hε1 s hs
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f s xv|))] with xv hxv
    have hnn := hsol.nonneg s hs.1 xv
    have hle := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hM s hs))
    rw [abs_of_nonneg hnn] at hle
    have hf_le_M : f s xv ≤ M := by
      have h1 : 1 ≤ ang xv.2 ^ p := Real.one_le_rpow (one_le_ang _) (by linarith)
      nlinarith
    have hratio_lo : ε ≤ (f s xv + ε * Meq xv.2) / Meq xv.2 := by
      rw [le_div_iff₀ (hM_pos xv.2)]; linarith
    have hratio_hi : (f s xv + ε * Meq xv.2) / Meq xv.2 ≤
        (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) := by
      rw [div_le_iff₀ (hM_pos xv.2)]
      have hMeq_eq : Meq xv.2 = cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) := rfl
      have hexp_inv : Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
          Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) = 1 := by
        rw [← Real.exp_add, show ‖xv.2 - u‖ ^ 2 / (2 * temp) + -‖xv.2 - u‖ ^ 2 / (2 * temp) = 0 by ring,
          Real.exp_zero]
      have hMeq_le_cM : Meq xv.2 ≤ cM := by
        rw [hMeq_eq]
        have : Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        nlinarith
      have h1 : (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) * Meq xv.2 =
          cM + M := by
        rw [hMeq_eq]
        calc (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
              (cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)))
            = (1 + M / cM) * cM * (Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
                Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp))) := by ring
          _ = (1 + M / cM) * cM * 1 := by rw [hexp_inv]
          _ = cM + M := by field_simp
      rw [h1]; nlinarith
    have hlog_lo : Real.log ε ≤ Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) :=
      Real.log_le_log hε0 hratio_lo
    have hlog_hi : Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) ≤
        Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
      calc Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2)
          ≤ Real.log ((1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp))) :=
            Real.log_le_log (lt_of_lt_of_le hε0 hratio_lo) hratio_hi
        _ = Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have hnorm_sq : ‖xv.2 - u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 := by
      have htri : ‖xv.2 - u‖ ^ 2 ≤ 2 * ‖xv.2‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
        have := norm_sub_le xv.2 u
        nlinarith [norm_nonneg xv.2, norm_nonneg u, norm_nonneg (xv.2 - u), sq_nonneg (‖xv.2‖ - ‖u‖)]
      rw [ang_sq]; nlinarith [sq_nonneg ‖xv.2‖, sq_nonneg ‖u‖]
    have h1_ang : 1 ≤ ang xv.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖xv.2‖]
    rw [abs_le]
    constructor
    · have h1 : -(|Real.log ε| + C_log) ≤ Real.log ε := by linarith [neg_abs_le (Real.log ε)]
      have h2 : (|Real.log ε| + C_log) * 1 ≤ (|Real.log ε| + C_log) * ang xv.2 ^ 2 :=
        mul_le_mul_of_nonneg_left h1_ang (by positivity)
      linarith
    · have h1 : ‖xv.2 - u‖ ^ 2 / (2 * temp) ≤ ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
        have : 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 / (2 * temp) = ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
          field_simp
        rw [← this]
        exact div_le_div_of_nonneg_right hnorm_sq (by positivity)
      have h2 : Real.log (1 + M / cM) ≤ |Real.log (1 + M / cM)| * ang xv.2 ^ 2 :=
        le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) h1_ang)
      have h3 : 0 ≤ |Real.log ε| * ang xv.2 ^ 2 := by positivity
      dsimp only [C_log]
      nlinarith
  -- Uniform majorant for relative entropy integrands `f_ε log(f_ε / M) - f_ε + M` for `ε ∈ [0, 1]`
  have hent_int : ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun xv : Torus1 × Vec3 =>
        (f s xv + ε * Meq xv.2) * Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) -
          (f s xv + ε * Meq xv.2) + Meq xv.2) volume := by
    intro ε hε0 hε1 s hs
    have hMeq_int_ang2 : Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * Meq xv.2) volume := by
      have hdom_v : Integrable (fun v : Vec3 => KM * ang v ^ (-(p - 2))) volume :=
        (integrable_ang_rpow_neg (by linarith)).const_mul KM
      have hdom : Integrable (fun xv : Torus1 × Vec3 => KM * ang xv.2 ^ (-(p - 2))) volume := by
        have h1 : Integrable (fun _ : Torus1 => (1 : ℝ)) volume := integrable_const 1
        rw [Measure.volume_eq_prod]; simpa using h1.mul_prod hdom_v
      have hm_ang2 : Measurable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2) := by unfold ang angR; fun_prop
      refine hdom.mono' (hm_ang2.mul (hM_meas.comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun xv => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn _))]
      have hmul : ang xv.2 ^ 2 * Meq xv.2 = ang xv.2 ^ (-(p - 2)) * (ang xv.2 ^ p * Meq xv.2) := by
        rw [← mul_assoc, ← Real.rpow_natCast (ang xv.2) 2, ← Real.rpow_add (ang_pos _)]
        congr 2; push_cast; ring
      rw [hmul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hKM xv.2) (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
    have hdom : Integrable (fun xv : Torus1 × Vec3 =>
        (C_log + 2) * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * Meq xv.2)) volume :=
      ((hf_int_ang2 s hs.1).add hMeq_int_ang2).const_mul (C_log + 2)
    have hmeas_e : Measurable (fun xv : Torus1 × Vec3 =>
        (f s xv + ε * Meq xv.2) * Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) -
          (f s xv + ε * Meq xv.2) + Meq xv.2) := by
      have hfε : Measurable (fun xv : Torus1 × Vec3 => f s xv + ε * Meq xv.2) :=
        (hf_meas_t s).add (measurable_const.mul (hM_meas.comp measurable_snd))
      exact ((hfε.mul (Real.measurable_log.comp (hfε.div (hM_meas.comp measurable_snd)))).sub hfε).add
        (hM_meas.comp measurable_snd)
    refine hdom.mono' hmeas_e.aestronglyMeasurable ?_
    filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f s xv|))] with xv hxv
    have hnn := hsol.nonneg s hs.1 xv
    have hle := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hM s hs))
    rw [abs_of_nonneg hnn] at hle
    have hf_le_M : f s xv ≤ M := by
      have h1 : 1 ≤ ang xv.2 ^ p := Real.one_le_rpow (one_le_ang _) (by linarith)
      nlinarith
    have hval_nn := relEntropy_integrand_nonneg (add_nonneg hnn (mul_nonneg hε0 (hM_nn xv.2))) (hM_pos xv.2)
    rw [Real.norm_of_nonneg hval_nn]
    have h1_ang : 1 ≤ ang xv.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖xv.2‖]
    have hpos_y : 0 ≤ f s xv + ε * Meq xv.2 := add_nonneg hnn (mul_nonneg hε0 (hM_nn _))
    -- Upper bound `y log(y / M) - y + M ≤ y * max(0, log(y / M)) + M`
    have hlog_ub : (f s xv + ε * Meq xv.2) * Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) ≤
        (f s xv + ε * Meq xv.2) * (C_log * ang xv.2 ^ 2) := by
      rcases eq_or_lt_of_le hpos_y with hy0 | hypos
      · rw [← hy0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hypos)
        have hMeq_eq : Meq xv.2 = cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) := rfl
        have hexp_inv : Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
            Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) = 1 := by
          rw [← Real.exp_add, show ‖xv.2 - u‖ ^ 2 / (2 * temp) + -‖xv.2 - u‖ ^ 2 / (2 * temp) = 0 by ring,
            Real.exp_zero]
        have hMeq_le_cM : Meq xv.2 ≤ cM := by
          rw [hMeq_eq]
          have : Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
          nlinarith
        have hratio_hi : (f s xv + ε * Meq xv.2) / Meq xv.2 ≤
            (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) := by
          rw [div_le_iff₀ (hM_pos xv.2)]
          have h1 : (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) * Meq xv.2 = cM + M := by
            rw [hMeq_eq]
            calc (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
                  (cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)))
                = (1 + M / cM) * cM * (Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
                    Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp))) := by ring
              _ = (1 + M / cM) * cM * 1 := by rw [hexp_inv]
              _ = cM + M := by field_simp
          rw [h1]; nlinarith
        have hlog_hi : Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2) ≤
            Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
          calc Real.log ((f s xv + ε * Meq xv.2) / Meq xv.2)
              ≤ Real.log ((1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp))) :=
                Real.log_le_log (div_pos hypos (hM_pos xv.2)) hratio_hi
            _ = Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
        have hnorm_sq : ‖xv.2 - u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 := by
          have htri : ‖xv.2 - u‖ ^ 2 ≤ 2 * ‖xv.2‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
            have := norm_sub_le xv.2 u
            nlinarith [norm_nonneg xv.2, norm_nonneg u, norm_nonneg (xv.2 - u), sq_nonneg (‖xv.2‖ - ‖u‖)]
          rw [ang_sq]; nlinarith [sq_nonneg ‖xv.2‖, sq_nonneg ‖u‖]
        have h1 : ‖xv.2 - u‖ ^ 2 / (2 * temp) ≤ ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
          have : 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 / (2 * temp) = ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
            field_simp
          rw [← this]; exact div_le_div_of_nonneg_right hnorm_sq (by positivity)
        have h2 : Real.log (1 + M / cM) ≤ |Real.log (1 + M / cM)| * ang xv.2 ^ 2 :=
          le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) h1_ang)
        dsimp only [C_log]; nlinarith
    have hMeq_le : Meq xv.2 ≤ ang xv.2 ^ 2 * Meq xv.2 :=
      le_mul_of_one_le_left (hM_nn _) h1_ang
    have hεM : ε * Meq xv.2 ≤ Meq xv.2 := mul_le_of_le_one_left (hM_nn _) hε1
    have hterm : (f s xv + ε * Meq xv.2) * (C_log * ang xv.2 ^ 2) ≤
        C_log * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * Meq xv.2) := by
      have h1 : (f s xv + ε * Meq xv.2) * (C_log * ang xv.2 ^ 2) =
          C_log * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * (ε * Meq xv.2)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεM (sq_nonneg _))) (le_of_lt hC_log_pos)
    have h1_nn : 0 ≤ ang xv.2 ^ 2 * f s xv := mul_nonneg (sq_nonneg _) hnn
    have h2_nn : 0 ≤ ang xv.2 ^ 2 * Meq xv.2 := mul_nonneg (sq_nonneg _) (hM_nn _)
    linarith [hlog_ub, hterm, hMeq_le, hpos_y, h1_nn, h2_nn]
  -- For each `n : ℕ`, let `ε_n = 1 / (n + 2 : ℝ) ∈ (0, 1)` and prove the approximate H-identity
  let eps : ℕ → ℝ := fun n => 1 / (n + 2 : ℝ)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le1 : ∀ n, eps n ≤ 1 := fun n => by
    dsimp [eps]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  let fn : ℕ → ℝ → Torus1 × Vec3 → ℝ := fun n s xv => f s xv + eps n * Meq xv.2
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  let IpReal : ℝ := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal
  have hIpReal_nn : 0 ≤ IpReal := ENNReal.toReal_nonneg
  let Crem : ℝ := (t - a) * (8 * M * KM * IpReal * IpReal)
  have hCrem_nn : 0 ≤ Crem := mul_nonneg (by linarith) (by positivity)
  -- Key step for each `n`:
  -- `ENNReal.ofReal (relEntropy1D (fn n t) Meq) + ∫⁻ s in Icc a t, dissipation1D (fn n s) ≤`
  -- `ENNReal.ofReal (relEntropy1D (fn n a) Meq + eps n * (|Real.log (eps n)| + C_log) * Crem)`
  have hstep_n : ∀ n : ℕ,
      ENNReal.ofReal (relEntropy1D (fn n t) Meq) + (∫⁻ s in Icc a t, dissipation1D (fn n s)) ≤
      ENNReal.ofReal (relEntropy1D (fn n a) Meq +
        eps n * (|Real.log (eps n)| + C_log) * Crem) := by
    intro n
    let ε := eps n
    have hε0 : 0 < ε := heps_pos n
    have hε1 : ε ≤ 1 := heps_le1 n
    -- Along a.e. characteristic `xv`, apply `ac_comp_sub_eq_integral` to `Ψ(y) = y log(y/M) - y + M`
    have hae_char : ∀ᵐ xv : Torus1 × Vec3 ∂volume,
        (fn n t (shift1D t xv) * Real.log (fn n t (shift1D t xv) / Meq xv.2) -
          fn n t (shift1D t xv) + Meq xv.2) -
        (fn n a (shift1D a xv) * Real.log (fn n a (shift1D a xv) / Meq xv.2) -
          fn n a (shift1D a xv) + Meq xv.2) =
        ∫ s in Ioc a t,
          Real.log (fn n s (shift1D s xv) / Meq xv.2) *
            Q (fun w => f s ((shift1D s xv).1, w)) xv.2 := by
      filter_upwards [hsol.mild_eq] with xv hxv
      let q : ℝ → ℝ := fun s => Q (fun w => f s ((shift1D s xv).1, w)) xv.2
      let g : ℝ → ℝ := fun s => fn n s (shift1D s xv)
      have hq_0t : IntervalIntegrable q volume 0 t := (hxv t (le_trans ha hat)).1
      have hq_at : IntervalIntegrable q volume a t :=
        hq_0t.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (le_trans ha hat)]; exact ⟨ha, hat⟩)
          (by rw [uIcc_of_le (le_trans ha hat)]; exact ⟨le_trans ha hat, le_rfl⟩))
      have hg_prim : ∀ s ∈ Icc a t, g s = g a + ∫ τ in a..s, q τ := by
        intro s hs
        have hs0 : 0 ≤ s := le_trans ha hs.1
        have h1 := (hxv s hs0).2
        have h2 := (hxv a ha).2
        have hq_0a : IntervalIntegrable q volume 0 a := (hxv a ha).1
        have hq_as : IntervalIntegrable q volume a s :=
          hq_at.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hat]))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hq_0a hq_as
        have h1' : f s (shift1D s xv) = f 0 xv + ∫ τ in (0 : ℝ)..s, q τ := h1
        have h2' : f a (shift1D a xv) = f 0 xv + ∫ τ in (0 : ℝ)..a, q τ := h2
        have hgs : g s = f s (shift1D s xv) + ε * Meq xv.2 := rfl
        have hga : g a = f a (shift1D a xv) + ε * Meq xv.2 := rfl
        linarith [h1', h2', hadd, hgs, hga]
      have hg_cont : ContinuousOn g (Icc a t) := by
        have hq_on : IntegrableOn q (uIcc a t) volume := by
          rw [uIcc_of_le hat]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp hq_at
        have hc : ContinuousOn (fun s => g a + ∫ τ in a..s, q τ) (uIcc a t) :=
          continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hq_on)
        rw [uIcc_of_le hat] at hc
        exact hc.congr (fun s hs => hg_prim s hs)
      obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      let c : ℝ := ε * Meq xv.2
      have hc : 0 < c := mul_pos hε0 (hM_pos xv.2)
      let B : ℝ := max c B0
      have hgb : ∀ s ∈ Icc a t, c ≤ g s ∧ g s ≤ B := by
        intro s hs
        refine ⟨?_, ?_⟩
        · have hnn := hsol.nonneg s (le_trans ha hs.1) (shift1D s xv)
          have hgs : g s = f s (shift1D s xv) + ε * Meq xv.2 := rfl
          dsimp only [c]; linarith
        · exact le_trans (le_abs_self _) (le_trans (hB0 s hs) (le_max_right _ _))
      let Ψ : ℝ → ℝ := fun y => y * Real.log (y / Meq xv.2) - y + Meq xv.2
      let Ψ' : ℝ → ℝ := fun y => Real.log (y / Meq xv.2)
      have hΨ : ∀ y ∈ Icc (c / 2) (B + c / 2), HasDerivAt Ψ (Ψ' y) y := by
        intro y hy
        have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
        have h1 : HasDerivAt (fun z => z / Meq xv.2) (1 / Meq xv.2) y :=
          (hasDerivAt_id y).div_const (Meq xv.2)
        have h2 : HasDerivAt (fun z => Real.log (z / Meq xv.2)) (y⁻¹) y := by
          have h := h1.log (ne_of_gt (div_pos hypos (hM_pos xv.2)))
          convert h using 1
          have hMne : Meq xv.2 ≠ 0 := ne_of_gt (hM_pos xv.2)
          have hyne : y ≠ 0 := ne_of_gt hypos
          field_simp
        have h3 : HasDerivAt (fun z => z * Real.log (z / Meq xv.2)) (Real.log (y / Meq xv.2) + 1) y := by
          have h := (hasDerivAt_id' y).fun_mul h2
          simpa [mul_inv_cancel₀ (ne_of_gt hypos)] using h
        have h4 := (h3.fun_sub (hasDerivAt_id' y)).add_const (Meq xv.2)
        simpa [Ψ, Ψ'] using h4
      have hΨ'_cont : ContinuousOn Ψ' (Icc (c / 2) (B + c / 2)) := fun y hy => by
        have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
        exact (((hasDerivAt_id y).div_const (Meq xv.2)).log
          (ne_of_gt (div_pos hypos (hM_pos xv.2)))).continuousAt.continuousWithinAt
      have hftc := ac_comp_sub_eq_integral hat hc (le_max_left c B0) hq_at hg_prim hgb hΨ hΨ'_cont
      rw [intervalIntegral.integral_of_le hat] at hftc
      exact hftc
    -- Integrate over `xv : Torus1 × Vec3` and apply Fubini!
    have hψ_meas : Measurable (Function.uncurry (fun s xv => Real.log (fn n s xv / Meq xv.2))) := by
      have hfε : Measurable (Function.uncurry (fn n)) :=
        hsol.meas.add (measurable_const.mul (hM_meas.comp (measurable_snd.comp measurable_snd)))
      exact Real.measurable_log.comp (hfε.div (hM_meas.comp (measurable_snd.comp measurable_snd)))
    have h_joint := hjoint_Q_int a t (|Real.log ε| + C_log)
      (fun s xv => Real.log (fn n s xv / Meq xv.2)) ha hat (by positivity) hψ_meas
      (fun s hs => hlog_bd ε hε0 hε1 s ⟨le_trans ha (le_of_lt hs.1), hs.2⟩)
    have hent_t_int := hent_int ε (le_of_lt hε0) hε1 t ⟨le_trans ha hat, le_rfl⟩
    have hent_a_int := hent_int ε (le_of_lt hε0) hε1 a ⟨ha, hat⟩
    have hshift_ent : ∀ s : ℝ,
        (∫ xv : Torus1 × Vec3,
          fn n s (shift1D s xv) * Real.log (fn n s (shift1D s xv) / Meq xv.2) -
            fn n s (shift1D s xv) + Meq xv.2) =
        relEntropy1D (fn n s) Meq ∧
        (Integrable (fun xv : Torus1 × Vec3 =>
          fn n s xv * Real.log (fn n s xv / Meq xv.2) - fn n s xv + Meq xv.2) volume →
         Integrable (fun xv : Torus1 × Vec3 =>
          fn n s (shift1D s xv) * Real.log (fn n s (shift1D s xv) / Meq xv.2) -
            fn n s (shift1D s xv) + Meq xv.2) volume) := fun s =>
      ⟨(shift1DEquiv_mp s).integral_comp' (fun xv =>
          fn n s xv * Real.log (fn n s xv / Meq xv.2) - fn n s xv + Meq xv.2),
       fun hi => ((shift1DEquiv_mp s).integrable_comp_emb (shift1DEquiv s).measurableEmbedding).mpr hi⟩
    have hH_diff : relEntropy1D (fn n t) Meq - relEntropy1D (fn n a) Meq =
        ∫ s in Ioc a t, ∫ xv : Torus1 × Vec3,
          Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2 := by
      rw [← (hshift_ent t).1, ← (hshift_ent a).1,
        ← integral_sub ((hshift_ent t).2 hent_t_int) ((hshift_ent a).2 hent_a_int),
        integral_congr_ae hae_char, ← integral_integral_swap h_joint]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      exact (shift1DEquiv_mp s).integral_comp'
        (fun xv => Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2)
    -- Evaluate each time slice `s ∈ Ioc a t` via `lem_H_vel_slice`!
    have hslice_H : ∀ s ∈ Ioc a t,
        dissipation1D (fn n s) < ⊤ ∧
        (∫ xv : Torus1 × Vec3,
          Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2) ≤
          -(dissipation1D (fn n s)).toReal +
            ε * (|Real.log ε| + C_log) * (8 * M * KM * IpReal * IpReal) := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans ha (le_of_lt hs.1)
      have hs_Icc : s ∈ Icc (0 : ℝ) t := ⟨hs0, hs.2⟩
      have hlog_s_ae : ∀ᵐ x : Torus1 ∂volume, ∀ᵐ v : Vec3 ∂volume,
          |Real.log (fn n s (x, v) / Meq v)| ≤ (|Real.log ε| + C_log) * ang v ^ 2 := by
        have h' : ∀ᵐ xv : Torus1 × Vec3 ∂(volume.prod volume),
            |Real.log (fn n s xv / Meq xv.2)| ≤ (|Real.log ε| + C_log) * ang xv.2 ^ 2 := by
          rw [← Measure.volume_eq_prod]; exact hlog_bd ε hε0 hε1 s hs_Icc
        exact Measure.ae_ae_of_ae_prod h'
      let C_n : ℝ := |Real.log ε| + C_log
      have hCn_nn : 0 ≤ C_n := by positivity
      have hx_slice : ∀ᵐ x : Torus1 ∂volume,
          let gx := fun v : Vec3 => f s (x, v)
          let gnx := fun v : Vec3 => fn n s (x, v)
          (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
            ENNReal.ofReal ‖v - w‖ *
              dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) < ⊤ ∧
          (∫ v : Vec3, Real.log (gnx v / Meq v) * Q gx v) ≤
            -((1 / 4 : ℝ) * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
              ENNReal.ofReal ‖v - w‖ *
                dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb).toReal) +
            ε * C_n * (8 * M * KM * IpReal * IpReal) := by
        filter_upwards [ae_slice_weightedSupENNVel_le (hM s hs_Icc), hlog_s_ae] with x hx_bd hx_log
        exact lem_H_vel_slice hp hM0 hKM_pos hCn_nn hm0 htemp hε0 hε1 hKM
          ((hf_meas_t s).comp (measurable_const.prodMk measurable_id))
          (fun v => hsol.nonneg s hs0 (x, v)) hx_bd hx_log
      -- Integrate `hx_slice` over `x : Torus1`!
      have hslice_int_xv : Integrable (fun xv : Torus1 × Vec3 =>
          Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2) (volume.prod volume) := by
        have hslice_map : Measurable (fun xv : Torus1 × Vec3 => (s, xv)) :=
          measurable_const.prodMk measurable_id
        have hm_Q_s : Measurable (fun xv : Torus1 × Vec3 => Q (fun w => f s (xv.1, w)) xv.2) :=
          measurable_Q_planar_slice (hf_meas_t s)
        have hm_s : Measurable (fun xv : Torus1 × Vec3 =>
            Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2) :=
          (hψ_meas.comp hslice_map).mul hm_Q_s
        have hm_sn : Measurable (fun xv : Torus1 × Vec3 =>
            ENNReal.ofReal ‖Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2‖) :=
          ENNReal.measurable_ofReal.comp hm_s.norm
        have hfin : (∫⁻ xv : Torus1 × Vec3,
            ENNReal.ofReal ‖Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2‖
            ∂(volume.prod volume)) < ⊤ := by
          rw [lintegral_prod _ hm_sn.aemeasurable]
          have hx_int_bd : ∀ᵐ x : Torus1 ∂volume,
              (∫⁻ v : Vec3, ENNReal.ofReal ‖Real.log (fn n s (x, v) / Meq v) * Q (fun w => f s (x, w)) v‖) ≤
                ENNReal.ofReal (4 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
            filter_upwards [ae_slice_weightedSupENNVel_le (hM s hs_Icc), hlog_s_ae] with x hx_bd hx_log
            have hgx_meas : Measurable (fun v : Vec3 => f s (x, v)) :=
              (hf_meas_t s).comp (measurable_const.prodMk measurable_id)
            have h1 := integrable_mul_Qplus_and_loss hp hM0 hM0 hCn_nn hgx_meas hgx_meas
              (by unfold ang angR; fun_prop : Measurable fun v : Vec3 => C_n * ang v ^ 2)
              (fun v => hsol.nonneg s hs0 (x, v)) (fun v => hsol.nonneg s hs0 (x, v))
              hx_bd hx_bd (fun v => by rw [abs_of_nonneg (mul_nonneg hCn_nn (sq_nonneg _))])
            have hpt : ∀ᵐ v : Vec3 ∂volume,
                ENNReal.ofReal ‖Real.log (fn n s (x, v) / Meq v) * Q (fun w => f s (x, w)) v‖ ≤
                  ENNReal.ofReal (C_n * ang v ^ 2 * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) +
                  ENNReal.ofReal (C_n * ang v ^ 2 * (f s (x, v) * nu (fun w => f s (x, w)) v)) := by
              filter_upwards [hx_log] with v hv
              have hQp_nn : 0 ≤ Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v :=
                integral_nonneg fun w => integral_nonneg fun σ =>
                  mul_nonneg (norm_nonneg _) (mul_nonneg (hsol.nonneg s hs0 _) (hsol.nonneg s hs0 _))
              have hnu_nn : 0 ≤ f s (x, v) * nu (fun w => f s (x, w)) v :=
                mul_nonneg (hsol.nonneg s hs0 _) (integral_nonneg fun w =>
                  mul_nonneg (norm_nonneg _) (hsol.nonneg s hs0 _))
              rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCn_nn (sq_nonneg _)) hQp_nn)
                (mul_nonneg (mul_nonneg hCn_nn (sq_nonneg _)) hnu_nn)]
              apply ENNReal.ofReal_le_ofReal
              rw [Real.norm_eq_abs, abs_mul]
              have hQle : |Q (fun w => f s (x, w)) v| ≤
                  Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
                  f s (x, v) * nu (fun w => f s (x, w)) v := by
                unfold Q; rw [abs_le]; constructor <;> linarith
              calc |Real.log (fn n s (x, v) / Meq v)| * |Q (fun w => f s (x, w)) v|
                  ≤ (C_n * ang v ^ 2) * (Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
                      f s (x, v) * nu (fun w => f s (x, w)) v) :=
                    mul_le_mul hv hQle (abs_nonneg _) (mul_nonneg hCn_nn (sq_nonneg _))
                _ = _ := by ring
            refine (lintegral_mono_ae hpt).trans ?_
            have hmQp : Measurable (fun v : Vec3 => Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v) := by
              have h1' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
                  ‖q.1.1 - q.1.2‖ * (f s (x, vPost q.1.1 q.1.2 q.2.1) * f s (x, wPost q.1.1 q.1.2 q.2.1))) :=
                (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
                  ((hgx_meas.comp (by unfold vPost; fun_prop)).mul (hgx_meas.comp (by unfold wPost; fun_prop)))
              exact (h1'.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
            have hm_ang : Measurable (fun v : Vec3 => C_n * ang v ^ 2) := by unfold ang angR; fun_prop
            have hm_a : Measurable (fun v : Vec3 =>
                ENNReal.ofReal (C_n * ang v ^ 2 * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v)) :=
              ENNReal.measurable_ofReal.comp (hm_ang.mul hmQp)
            rw [lintegral_add_left hm_a]
            have h1_a : (∫⁻ v : Vec3, ENNReal.ofReal (C_n * ang v ^ 2 *
                Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v)) ≤
                ENNReal.ofReal (2 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
              simpa [abs_of_nonneg (mul_nonneg hCn_nn (sq_nonneg _))] using h1.2.2.1
            have h1_b : (∫⁻ v : Vec3, ENNReal.ofReal (C_n * ang v ^ 2 *
                (f s (x, v) * nu (fun w => f s (x, w)) v))) ≤
                ENNReal.ofReal (2 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
              simpa [abs_of_nonneg (mul_nonneg hCn_nn (sq_nonneg _))] using h1.2.2.2
            have hsum : ENNReal.ofReal (2 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) +
                ENNReal.ofReal (2 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) =
                ENNReal.ofReal (4 * C_n * M * M) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
                  (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
              rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 3; ring
            exact (add_le_add h1_a h1_b).trans_eq hsum
          refine lt_of_le_of_lt (lintegral_mono_ae hx_int_bd) ?_
          rw [lintegral_const, volume_torus1_univ, mul_one]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp
        exact ⟨hm_s.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hfin⟩
      -- Integrability & finiteness of `x ↦ (1/4) * (dissipation_x).toReal` via `hx_slice`!
      let D_x : Torus1 → ℝ≥0∞ := fun x =>
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
          ENNReal.ofReal ‖v - w‖ *
            dissipTerm (fn n s (x, v) * fn n s (x, w))
              (fn n s (x, vPost v w σ.1) * fn n s (x, wPost v w σ.1)) ∂sphereProb
      have hDx_meas : Measurable D_x := by
        have hfn_s : Measurable (fn n s) :=
          (hf_meas_t s).add (measurable_const.mul (hM_meas.comp measurable_snd))
        have hfn_pos : ∀ x v, 0 < fn n s (x, v) := fun x v =>
          add_pos_of_nonneg_of_pos (hsol.nonneg s hs0 (x, v)) (mul_pos hε0 (hM_pos v))
        have hm_all : Measurable (fun p : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
              dissipTerm (fn n s (p.1.1.1, p.1.1.2) * fn n s (p.1.1.1, p.1.2))
                (fn n s (p.1.1.1, vPost p.1.1.2 p.1.2 p.2.1) *
                 fn n s (p.1.1.1, wPost p.1.1.2 p.1.2 p.2.1))) := by
          have heq : (fun p : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
              ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
                dissipTerm (fn n s (p.1.1.1, p.1.1.2) * fn n s (p.1.1.1, p.1.2))
                  (fn n s (p.1.1.1, vPost p.1.1.2 p.1.2 p.2.1) *
                   fn n s (p.1.1.1, wPost p.1.1.2 p.1.2 p.2.1))) =
              fun p => ENNReal.ofReal (‖p.1.1.2 - p.1.2‖ *
                ((fn n s (p.1.1.1, p.1.1.2) * fn n s (p.1.1.1, p.1.2) -
                  fn n s (p.1.1.1, vPost p.1.1.2 p.1.2 p.2.1) * fn n s (p.1.1.1, wPost p.1.1.2 p.1.2 p.2.1)) *
                  Real.log ((fn n s (p.1.1.1, p.1.1.2) * fn n s (p.1.1.1, p.1.2)) /
                    (fn n s (p.1.1.1, vPost p.1.1.2 p.1.2 p.2.1) * fn n s (p.1.1.1, wPost p.1.1.2 p.1.2 p.2.1))))) := by
            ext p
            have ha := mul_pos (hfn_pos p.1.1.1 p.1.1.2) (hfn_pos p.1.1.1 p.1.2)
            have hb := mul_pos (hfn_pos p.1.1.1 (vPost p.1.1.2 p.1.2 p.2.1))
              (hfn_pos p.1.1.1 (wPost p.1.1.2 p.1.2 p.2.1))
            unfold dissipTerm
            rw [ite_eq_right (by intro h; linarith [h.1]),
              ite_eq_right (by intro h; rcases h with h | h <;> linarith),
              ← ENNReal.ofReal_mul (norm_nonneg _)]
          rw [heq]
          have h1 : Measurable (fun p : ((Torus1 × Vec3) × Vec3) × Sphere2 => ‖p.1.1.2 - p.1.2‖) := by fun_prop
          have h2 : Measurable (fun p : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
              fn n s (p.1.1.1, p.1.1.2) * fn n s (p.1.1.1, p.1.2)) :=
            (hfn_s.comp (by fun_prop)).mul (hfn_s.comp (by fun_prop))
          have h3 : Measurable (fun p : ((Torus1 × Vec3) × Vec3) × Sphere2 =>
              fn n s (p.1.1.1, vPost p.1.1.2 p.1.2 p.2.1) * fn n s (p.1.1.1, wPost p.1.1.2 p.1.2 p.2.1)) :=
            (hfn_s.comp (by unfold vPost; fun_prop)).mul (hfn_s.comp (by unfold wPost; fun_prop))
          exact ENNReal.measurable_ofReal.comp
            (h1.mul ((h2.sub h3).mul (Real.measurable_log.comp (h2.div h3))))
        exact hm_all.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
      have hInt_x_int := hslice_int_xv.integral_prod_left
      -- From `hx_slice`, `(1/4) * (D_x x).toReal ≤ ε C_n (...) - ∫_v log(fn/Meq) Q(f) dv` (which is integrable in `x`!)
      have hDx_toReal_int : Integrable (fun x : Torus1 => (1 / 4 : ℝ) * (D_x x).toReal) volume := by
        have hdom : Integrable (fun x : Torus1 =>
            ε * C_n * (8 * M * KM * IpReal * IpReal) -
              ∫ v : Vec3, Real.log (fn n s (x, v) / Meq v) * Q (fun w => f s (x, w)) v) volume :=
          (integrable_const _).sub hInt_x_int
        refine hdom.mono' ((hDx_meas.ennreal_toReal).const_mul (1 / 4 : ℝ)).aestronglyMeasurable ?_
        filter_upwards [hx_slice] with x ⟨_, hx2⟩
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
        linarith
      have hDx_lt_top : (∫⁻ x : Torus1, D_x x) < ⊤ := by
        have hle : (∫⁻ x : Torus1, D_x x) =
            ENNReal.ofReal 4 * ∫⁻ x : Torus1, ENNReal.ofReal ((1 / 4 : ℝ) * (D_x x).toReal) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae ?_
          filter_upwards [hx_slice] with x ⟨hx1, _⟩
          rw [← ENNReal.ofReal_mul (by norm_num), show 4 * ((1 / 4 : ℝ) * (D_x x).toReal) = (D_x x).toReal by ring,
            ENNReal.ofReal_toReal hx1.ne]
        rw [hle]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
          mul_nonneg (by positivity) ENNReal.toReal_nonneg)).mp hDx_toReal_int.hasFiniteIntegral
      have hdiss_lt : dissipation1D (fn n s) < ⊤ := by
        unfold dissipation1D
        exact ENNReal.mul_lt_top (by norm_num) hDx_lt_top
      refine ⟨hdiss_lt, ?_⟩
      have hdiss_toReal : (dissipation1D (fn n s)).toReal =
          ∫ x : Torus1, (1 / 4 : ℝ) * (D_x x).toReal := by
        unfold dissipation1D
        have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
        rw [ENNReal.toReal_mul, h14, integral_const_mul]
        congr 1
        have hDx_ae_fin : ∀ᵐ x : Torus1 ∂volume, D_x x ≠ ⊤ := by
          filter_upwards [hx_slice] with x ⟨hx1, _⟩; exact hx1.ne
        have hDx_int_real : Integrable (fun x : Torus1 => (D_x x).toReal) volume := by
          have := hDx_toReal_int.const_mul 4
          simpa [← mul_assoc] using this
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          hDx_int_real.aestronglyMeasurable]
        congr 1
        refine (lintegral_congr_ae ?_).symm
        filter_upwards [hDx_ae_fin] with x hx
        exact ENNReal.ofReal_toReal hx
      rw [Measure.volume_eq_prod, integral_prod _ hslice_int_xv, hdiss_toReal]
      have hneg_Dx : Integrable (fun x : Torus1 => -((1 / 4 : ℝ) * (D_x x).toReal)) volume :=
        hDx_toReal_int.neg
      have hrhs_int : Integrable (fun x : Torus1 =>
          -((1 / 4 : ℝ) * (D_x x).toReal) + ε * C_n * (8 * M * KM * IpReal * IpReal)) volume :=
        hneg_Dx.add (integrable_const _)
      calc (∫ x : Torus1, ∫ v : Vec3, Real.log (fn n s (x, v) / Meq v) * Q (fun w => f s (x, w)) v)
          ≤ ∫ x : Torus1, (-((1 / 4 : ℝ) * (D_x x).toReal) + ε * C_n * (8 * M * KM * IpReal * IpReal)) :=
            integral_mono_ae hInt_x_int hrhs_int (by filter_upwards [hx_slice] with x ⟨_, hx2⟩; exact hx2)
        _ = -(∫ x : Torus1, (1 / 4 : ℝ) * (D_x x).toReal) + ε * C_n * (8 * M * KM * IpReal * IpReal) := by
            rw [integral_add hneg_Dx (integrable_const _), integral_neg,
              integral_const, probReal_univ, one_smul]
    -- Integrate `hslice_H` over `s ∈ Ioc a t`!
    have hdiss_meas_s : Measurable (fun s : ℝ => dissipation1D (fn n s)) := by
      -- Express `dissipation1D (fn n s)` cleanly on `Ioc a t` — actually `aemeasurable` on `Icc a t` is enough!
      -- Since `f s xv ≥ 0` only for `s ≥ 0`, let's just prove `Measurable` on `s ∈ Icc a t` via `dissipTerm`!
      -- Wait: `dissipTerm` is Borel measurable on `ℝ × ℝ`!
      have hdiss_term_meas : Measurable (Function.uncurry dissipTerm) := by
        unfold Function.uncurry dissipTerm
        have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
          (measurableSet_eq_fun measurable_fst measurable_const).inter
            (measurableSet_eq_fun measurable_snd measurable_const)
        have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
          (measurableSet_le measurable_fst measurable_const).union
            (measurableSet_le measurable_snd measurable_const)
        refine Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const ?_)
        exact ENNReal.measurable_ofReal.comp
          ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
      have hfn_meas : Measurable (Function.uncurry (fn n)) :=
        hsol.meas.add (measurable_const.mul (hM_meas.comp (measurable_snd.comp measurable_snd)))
      have hm_all : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
            dissipTerm (fn n p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * fn n p.1.1.1.1 (p.1.1.1.2, p.1.2))
              (fn n p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
               fn n p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) := by
        have h1 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖p.1.1.2 - p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            fn n p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * fn n p.1.1.1.1 (p.1.1.1.2, p.1.2)) :=
          (hfn_meas.comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, p.1.1.2)))).mul
            (hfn_meas.comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, p.1.2))))
        have h3 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            fn n p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
            fn n p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1)) :=
          (hfn_meas.comp (by unfold vPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1)))).mul
            (hfn_meas.comp (by unfold wPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))))
        exact h1.mul (hdiss_term_meas.comp (h2.prodMk h3))
      unfold dissipation1D
      exact measurable_const.mul
        hm_all.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
    have hInt_s_int : IntegrableOn (fun s : ℝ =>
        ∫ xv : Torus1 × Vec3, Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2)
        (Ioc a t) volume := by
      have h1 := h_joint.integral_prod_left
      refine h1.congr (Eventually.of_forall fun s => ?_)
      exact (shift1DEquiv_mp s).integral_comp'
        (fun xv => Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2)
    have hD_toReal_int : IntegrableOn (fun s : ℝ => (dissipation1D (fn n s)).toReal) (Ioc a t) volume := by
      have hdom : IntegrableOn (fun s : ℝ =>
          ε * (|Real.log ε| + C_log) * (8 * M * KM * IpReal * IpReal) -
            ∫ xv : Torus1 × Vec3, Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2)
          (Ioc a t) volume :=
        (integrableOn_const (by simp)).sub hInt_s_int
      refine hdom.mono' (hdiss_meas_s.ennreal_toReal).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      linarith [(hslice_H s hs).2]
    have hD_lint_eq : (∫⁻ s in Icc a t, dissipation1D (fn n s)) =
        ENNReal.ofReal (∫ s in Ioc a t, (dissipation1D (fn n s)).toReal) := by
      rw [← setLIntegral_congr Ioc_ae_eq_Icc]
      rw [ofReal_integral_eq_lintegral_ofReal hD_toReal_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      exact (ENNReal.ofReal_toReal (hslice_H s hs).1.ne).symm
    have hH_ineq_real : relEntropy1D (fn n t) Meq + (∫ s in Ioc a t, (dissipation1D (fn n s)).toReal) ≤
        relEntropy1D (fn n a) Meq + ε * (|Real.log ε| + C_log) * Crem := by
      have hneg_D : IntegrableOn (fun s : ℝ => -(dissipation1D (fn n s)).toReal) (Ioc a t) volume :=
        hD_toReal_int.neg
      have hrhs_int : IntegrableOn (fun s : ℝ =>
          -(dissipation1D (fn n s)).toReal + ε * (|Real.log ε| + C_log) * (8 * M * KM * IpReal * IpReal))
          (Ioc a t) volume :=
        hneg_D.add (integrableOn_const (by simp))
      have hint_le : relEntropy1D (fn n t) Meq - relEntropy1D (fn n a) Meq ≤
          -(∫ s in Ioc a t, (dissipation1D (fn n s)).toReal) + ε * (|Real.log ε| + C_log) * Crem := by
        rw [hH_diff]
        calc (∫ s in Ioc a t, ∫ xv : Torus1 × Vec3,
                Real.log (fn n s xv / Meq xv.2) * Q (fun w => f s (xv.1, w)) xv.2)
            ≤ ∫ s in Ioc a t, (-(dissipation1D (fn n s)).toReal +
                ε * (|Real.log ε| + C_log) * (8 * M * KM * IpReal * IpReal)) :=
              setIntegral_mono_on hInt_s_int hrhs_int measurableSet_Ioc (fun s hs => (hslice_H s hs).2)
          _ = -(∫ s in Ioc a t, (dissipation1D (fn n s)).toReal) +
              (t - a) * (ε * (|Real.log ε| + C_log) * (8 * M * KM * IpReal * IpReal)) := by
              rw [integral_add hneg_D (integrableOn_const (by simp)), integral_neg,
                setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hat]
          _ = -(∫ s in Ioc a t, (dissipation1D (fn n s)).toReal) +
              ε * (|Real.log ε| + C_log) * Crem := by dsimp [Crem]; ring
      linarith
    have hent_t_nn : 0 ≤ relEntropy1D (fn n t) Meq :=
      integral_nonneg fun xv => relEntropy_integrand_nonneg
        (add_nonneg (hsol.nonneg t (le_trans ha hat) xv) (mul_nonneg (le_of_lt hε0) (hM_nn _))) (hM_pos xv.2)
    have hD_int_nn : 0 ≤ ∫ s in Ioc a t, (dissipation1D (fn n s)).toReal :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => ENNReal.toReal_nonneg
    rw [hD_lint_eq, ← ENNReal.ofReal_add hent_t_nn hD_int_nn]
    exact ENNReal.ofReal_le_ofReal hH_ineq_real
  -- Pass to the limit `n → ∞` using DCT for `relEntropy1D` and Fatou (`lintegral_liminf_le`) for `dissipation1D`!
  have heps_tend : Tendsto eps atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [eps, one_div] using h1
  have hmul_log_tend : Tendsto (fun n : ℕ => eps n * |Real.log (eps n)|) atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ => 2 * (Real.sqrt ((n : ℝ) + 2))⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 2))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
      simpa using h2.const_mul 2
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hupper
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hpos
    have hlog_eq : |Real.log (eps n)| = Real.log ((n : ℝ) + 2) := by
      dsimp [eps]; rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
    rw [hlog_eq]
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
      have hsq : ((n : ℝ) + 2) = Real.sqrt ((n : ℝ) + 2) ^ 2 := (Real.sq_sqrt (le_of_lt hpos)).symm
      calc Real.log ((n : ℝ) + 2) = Real.log (Real.sqrt ((n : ℝ) + 2) ^ 2) := by rw [← hsq]
        _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    dsimp [eps]
    calc (1 / ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2)
        ≤ (1 / ((n : ℝ) + 2)) * (2 * Real.sqrt ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * (Real.sqrt ((n : ℝ) + 2))⁻¹ := by
          have hne : Real.sqrt ((n : ℝ) + 2) ≠ 0 := ne_of_gt hsqrt_pos
          have hsq : Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) = (n : ℝ) + 2 :=
            Real.mul_self_sqrt (le_of_lt hpos)
          field_simp; linarith
  have hrem_tend : Tendsto (fun n : ℕ => eps n * (|Real.log (eps n)| + C_log) * Crem) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => eps n * (|Real.log (eps n)| + C_log)) atTop (nhds 0) := by
      have hrew : (fun n : ℕ => eps n * (|Real.log (eps n)| + C_log)) =
          fun n => eps n * |Real.log (eps n)| + eps n * C_log := by ext n; ring
      rw [hrew]
      simpa using hmul_log_tend.add (heps_tend.mul_const C_log)
    simpa using h1.mul_const Crem
  have hent_tend : ∀ s ∈ Icc (0 : ℝ) t,
      Tendsto (fun n => relEntropy1D (fn n s) Meq) atTop (nhds (relEntropy1D (f s) Meq)) := by
    intro s hs
    have hMeq_int_ang2 : Integrable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2 * Meq xv.2) volume := by
      have hdom_v : Integrable (fun v : Vec3 => KM * ang v ^ (-(p - 2))) volume :=
        (integrable_ang_rpow_neg (by linarith)).const_mul KM
      have hdom : Integrable (fun xv : Torus1 × Vec3 => KM * ang xv.2 ^ (-(p - 2))) volume := by
        have h1 : Integrable (fun _ : Torus1 => (1 : ℝ)) volume := integrable_const 1
        rw [Measure.volume_eq_prod]; simpa using h1.mul_prod hdom_v
      have hm_ang2 : Measurable (fun xv : Torus1 × Vec3 => ang xv.2 ^ 2) := by unfold ang angR; fun_prop
      refine hdom.mono' (hm_ang2.mul (hM_meas.comp measurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun xv => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hM_nn _))]
      have hmul : ang xv.2 ^ 2 * Meq xv.2 = ang xv.2 ^ (-(p - 2)) * (ang xv.2 ^ p * Meq xv.2) := by
        rw [← mul_assoc, ← Real.rpow_natCast (ang xv.2) 2, ← Real.rpow_add (ang_pos _)]
        congr 2; push_cast; ring
      rw [hmul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hKM xv.2) (Real.rpow_nonneg (le_of_lt (ang_pos _)) _)
    let dom : Torus1 × Vec3 → ℝ := fun xv => (C_log + 2) * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * Meq xv.2)
    have hdom_int : Integrable dom volume := ((hf_int_ang2 s hs.1).add hMeq_int_ang2).const_mul (C_log + 2)
    refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro n; exact (hent_int (eps n) (le_of_lt (heps_pos n)) (heps_le1 n) s hs).aestronglyMeasurable
    · intro n
      filter_upwards [ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
        (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |f s xv|))] with xv hxv
      have hnn := hsol.nonneg s hs.1 xv
      have hle := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hxv (hM s hs))
      rw [abs_of_nonneg hnn] at hle
      have hf_le_M : f s xv ≤ M := by
        have h1 : 1 ≤ ang xv.2 ^ p := Real.one_le_rpow (one_le_ang _) (by linarith)
        nlinarith
      have hval_nn := relEntropy_integrand_nonneg
        (add_nonneg hnn (mul_nonneg (le_of_lt (heps_pos n)) (hM_nn xv.2))) (hM_pos xv.2)
      rw [Real.norm_of_nonneg hval_nn]
      have h1_ang : 1 ≤ ang xv.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖xv.2‖]
      have hpos_y : 0 < fn n s xv := add_pos_of_nonneg_of_pos hnn (mul_pos (heps_pos n) (hM_pos xv.2))
      have hMeq_eq : Meq xv.2 = cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) := rfl
      have hexp_inv : Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
          Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) = 1 := by
        rw [← Real.exp_add, show ‖xv.2 - u‖ ^ 2 / (2 * temp) + -‖xv.2 - u‖ ^ 2 / (2 * temp) = 0 by ring,
          Real.exp_zero]
      have hMeq_le_cM : Meq xv.2 ≤ cM := by
        rw [hMeq_eq]
        have : Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        nlinarith
      have hratio_hi : fn n s xv / Meq xv.2 ≤ (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) := by
        rw [div_le_iff₀ (hM_pos xv.2)]
        have h1 : (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) * Meq xv.2 = cM + M := by
          rw [hMeq_eq]
          calc (1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
                (cM * Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp)))
              = (1 + M / cM) * cM * (Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp)) *
                  Real.exp (-‖xv.2 - u‖ ^ 2 / (2 * temp))) := by ring
            _ = (1 + M / cM) * cM * 1 := by rw [hexp_inv]
            _ = cM + M := by field_simp
        rw [h1]; dsimp [fn]; nlinarith [heps_le1 n, hM_nn xv.2]
      have hlog_hi : Real.log (fn n s xv / Meq xv.2) ≤ C_log * ang xv.2 ^ 2 := by
        have hnorm_sq : ‖xv.2 - u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 := by
          have htri : ‖xv.2 - u‖ ^ 2 ≤ 2 * ‖xv.2‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
            have := norm_sub_le xv.2 u
            nlinarith [norm_nonneg xv.2, norm_nonneg u, norm_nonneg (xv.2 - u), sq_nonneg (‖xv.2‖ - ‖u‖)]
          rw [ang_sq]; nlinarith [sq_nonneg ‖xv.2‖, sq_nonneg ‖u‖]
        have h1 : ‖xv.2 - u‖ ^ 2 / (2 * temp) ≤ ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
          have : 2 * (1 + ‖u‖ ^ 2) * ang xv.2 ^ 2 / (2 * temp) = ((1 + ‖u‖ ^ 2) / temp) * ang xv.2 ^ 2 := by
            field_simp
          rw [← this]; exact div_le_div_of_nonneg_right hnorm_sq (by positivity)
        have h2 : Real.log (1 + M / cM) ≤ |Real.log (1 + M / cM)| * ang xv.2 ^ 2 :=
          le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) h1_ang)
        have h3 : Real.log (fn n s xv / Meq xv.2) ≤ Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
          calc Real.log (fn n s xv / Meq xv.2)
              ≤ Real.log ((1 + M / cM) * Real.exp (‖xv.2 - u‖ ^ 2 / (2 * temp))) :=
                Real.log_le_log (div_pos hpos_y (hM_pos xv.2)) hratio_hi
            _ = Real.log (1 + M / cM) + ‖xv.2 - u‖ ^ 2 / (2 * temp) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
        dsimp only [C_log]; nlinarith
      have hMeq_le : Meq xv.2 ≤ ang xv.2 ^ 2 * Meq xv.2 := le_mul_of_one_le_left (hM_nn xv.2) h1_ang
      have hεM : eps n * Meq xv.2 ≤ Meq xv.2 := mul_le_of_le_one_left (hM_nn xv.2) (heps_le1 n)
      have hterm : (f s xv + eps n * Meq xv.2) * (C_log * ang xv.2 ^ 2) ≤
          C_log * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * Meq xv.2) := by
        have h1 : (f s xv + eps n * Meq xv.2) * (C_log * ang xv.2 ^ 2) =
            C_log * (ang xv.2 ^ 2 * f s xv + ang xv.2 ^ 2 * (eps n * Meq xv.2)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεM (sq_nonneg _))) (le_of_lt hC_log_pos)
      have hlog_ub : (f s xv + eps n * Meq xv.2) * Real.log ((f s xv + eps n * Meq xv.2) / Meq xv.2) ≤
          (f s xv + eps n * Meq xv.2) * (C_log * ang xv.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_hi (le_of_lt hpos_y)
      have h1_nn : 0 ≤ ang xv.2 ^ 2 * f s xv := mul_nonneg (sq_nonneg _) hnn
      have h2_nn : 0 ≤ ang xv.2 ^ 2 * Meq xv.2 := mul_nonneg (sq_nonneg _) (hM_nn xv.2)
      dsimp only [dom, fn]
      linarith [hlog_ub, hterm, hMeq_le, hpos_y, h1_nn, h2_nn]
    · refine Eventually.of_forall fun xv => ?_
      have hfn_lim : Tendsto (fun n => fn n s xv) atTop (nhds (f s xv)) := by
        dsimp [fn]; simpa using tendsto_const_nhds.add (heps_tend.mul_const (Meq xv.2))
      have hmul_log_lim : Tendsto (fun n => fn n s xv * Real.log (fn n s xv / Meq xv.2)) atTop
          (nhds (f s xv * Real.log (f s xv / Meq xv.2))) := by
        rcases eq_or_lt_of_le (hsol.nonneg s hs.1 xv) with hf0 | hfpos
        · rw [← hf0, zero_mul]
          have heq : (fun n => fn n s xv * Real.log (fn n s xv / Meq xv.2)) =
              fun n => Meq xv.2 * (eps n * Real.log (eps n)) := by
            ext n; dsimp only [fn]; rw [← hf0, zero_add, mul_div_cancel_right₀ _ (ne_of_gt (hM_pos xv.2))]; ring
          rw [heq]
          have h0 : Tendsto (fun n => eps n * Real.log (eps n)) atTop (nhds 0) := by
            refine squeeze_zero_norm (a := fun n => eps n * |Real.log (eps n)|) (fun n => ?_) hmul_log_tend
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heps_pos n)]
          simpa using h0.const_mul (Meq xv.2)
        · exact hfn_lim.mul ((Real.continuousAt_log (ne_of_gt (div_pos hfpos (hM_pos xv.2)))).tendsto.comp
            (hfn_lim.div_const (Meq xv.2)))
      exact (hmul_log_lim.sub hfn_lim).add tendsto_const_nhds
  -- Elementary ENNReal liminf helpers (no fragile lemma names)
  have hliminf_mul : ∀ (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞),
      c * liminf u atTop ≤ liminf (fun n => c * u n) atTop := by
    intro c u
    rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
    refine iSup_mono fun n => ?_
    refine le_iInf fun m => le_iInf fun hm => ?_
    gcongr
    exact iInf₂_le m hm
  have hliminf_add : ∀ {a : ℝ≥0∞} {an bn : ℕ → ℝ≥0∞},
      a ≠ ⊤ → Tendsto an atTop (nhds a) →
      a + liminf bn atTop ≤ liminf (fun n => an n + bn n) atTop := by
    intro a an bn ha_top han
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδ' : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := ENNReal.coe_pos.mpr hδ
    have hev : ∀ᶠ n in atTop, a ≤ an n + (δ : ℝ≥0∞) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Eventually.of_forall fun _ => zero_le
      · have hlt : a - (δ : ℝ≥0∞) < a := ENNReal.sub_lt_self ha_top ha0 hδ'.ne'
        filter_upwards [han.eventually (Ioi_mem_nhds hlt)] with n hn
        exact tsub_le_iff_right.mp (le_of_lt hn)
    have hstep1 : a + liminf bn atTop ≤ liminf (fun n => a + bn n) atTop := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.add_iSup]
      refine iSup_mono fun n => ?_
      refine le_iInf fun m => le_iInf fun hm => ?_
      exact add_le_add le_rfl (iInf₂_le m hm)
    have hstep2 : liminf (fun n => a + bn n) atTop ≤ liminf (fun n => an n + bn n + (δ : ℝ≥0∞)) atTop :=
      liminf_le_liminf (by filter_upwards [hev] with n hn; calc a + bn n ≤ (an n + ↑δ) + bn n := add_le_add hn le_rfl
        _ = an n + bn n + ↑δ := by abel)
    have hstep3 : liminf (fun n => an n + bn n + (δ : ℝ≥0∞)) atTop ≤
        liminf (fun n => an n + bn n) atTop + (δ : ℝ≥0∞) := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
      refine iSup_le fun n => ?_
      calc (⨅ m, ⨅ (_ : n ≤ m), (an m + bn m + (δ : ℝ≥0∞)))
          = (⨅ m, ⨅ (_ : n ≤ m), (an m + bn m)) + (δ : ℝ≥0∞) := by
            simp_rw [ENNReal.iInf_add]
        _ ≤ (⨆ n, ⨅ m, ⨅ (_ : n ≤ m), (an m + bn m)) + (δ : ℝ≥0∞) :=
            add_le_add (le_iSup (fun n => ⨅ m, ⨅ (_ : n ≤ m), (an m + bn m)) n) le_rfl
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  -- Fatou's lemma for `∫⁻ s in Icc a t, dissipation1D (f s)`!
  have hfatou : (∫⁻ s in Icc a t, dissipation1D (f s)) ≤
      liminf (fun n => ∫⁻ s in Icc a t, dissipation1D (fn n s)) atTop := by
    let μ5 : Measure ((((ℝ × Torus1) × Vec3) × Vec3) × Sphere2) :=
      ((((volume.restrict (Icc a t)).prod volume).prod volume).prod volume).prod sphereProb
    have hD_prod : ∀ (g : ℝ → Torus1 × Vec3 → ℝ), Measurable (Function.uncurry g) →
        (∫⁻ s in Icc a t, dissipation1D (g s)) =
          (1 / 4 : ℝ≥0∞) * ∫⁻ p,
            ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
              dissipTerm (g p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * g p.1.1.1.1 (p.1.1.1.2, p.1.2))
                (g p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
                 g p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1)) ∂μ5 := by
      intro g hg
      have hdiss_term_meas : Measurable (Function.uncurry dissipTerm) := by
        unfold Function.uncurry dissipTerm
        have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
          (measurableSet_eq_fun measurable_fst measurable_const).inter
            (measurableSet_eq_fun measurable_snd measurable_const)
        have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
          (measurableSet_le measurable_fst measurable_const).union
            (measurableSet_le measurable_snd measurable_const)
        refine Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const ?_)
        exact ENNReal.measurable_ofReal.comp
          ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
      have hm_all : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
            dissipTerm (g p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * g p.1.1.1.1 (p.1.1.1.2, p.1.2))
              (g p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
               g p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) := by
        have h1 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖p.1.1.2 - p.1.2‖) := by fun_prop
        have h2 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            g p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * g p.1.1.1.1 (p.1.1.1.2, p.1.2)) :=
          (hg.comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, p.1.1.2)))).mul
            (hg.comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, p.1.2))))
        have h3 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            g p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
            g p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1)) :=
          (hg.comp (by unfold vPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1)))).mul
            (hg.comp (by unfold wPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
              (p.1.1.1.1, (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))))
        exact h1.mul (hdiss_term_meas.comp (h2.prodMk h3))
      unfold dissipation1D μ5
      rw [lintegral_const_mul' _ _ (by norm_num)]
      congr 1
      rw [lintegral_prod _ hm_all.aemeasurable,
        lintegral_prod _ hm_all.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm_all.lintegral_prod_right'.lintegral_prod_right'.aemeasurable,
        lintegral_prod _ hm_all.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.aemeasurable]
    have hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)) := fun n =>
      hsol.meas.add (measurable_const.mul (hM_meas.comp (measurable_snd.comp measurable_snd)))
    rw [hD_prod f hsol.meas]
    simp_rw [fun n => hD_prod (fn n) (hfn_meas n)]
    refine le_trans ?_ (hliminf_mul (1 / 4 : ℝ≥0∞) _)
    gcongr
    have hpt_lsc : ∀ᵐ p ∂μ5,
        ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
          dissipTerm (f p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * f p.1.1.1.1 (p.1.1.1.2, p.1.2))
            (f p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
             f p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1)) ≤
        liminf (fun n =>
          ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
            dissipTerm (fn n p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * fn n p.1.1.1.1 (p.1.1.1.2, p.1.2))
              (fn n p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
               fn n p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) atTop := by
      have hs_ae : ∀ᵐ p ∂μ5, p.1.1.1.1 ∈ Icc a t :=
        Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_fst.ae
            (Measure.quasiMeasurePreserving_fst.ae
              (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))))
      filter_upwards [hs_ae] with p hp_s
      have hs0 : 0 ≤ p.1.1.1.1 := le_trans ha hp_s.1
      refine le_trans ?_ (hliminf_mul (ENNReal.ofReal ‖p.1.1.2 - p.1.2‖) _)
      gcongr
      have hfn_p : ∀ v : Vec3, Tendsto (fun n => fn n p.1.1.1.1 (p.1.1.1.2, v)) atTop
          (nhds (f p.1.1.1.1 (p.1.1.1.2, v))) := fun v => by
        dsimp [fn]; simpa using tendsto_const_nhds.add (heps_tend.mul_const (Meq v))
      refine dissipTerm_lsc
        (mul_nonneg (hsol.nonneg _ hs0 _) (hsol.nonneg _ hs0 _))
        (mul_nonneg (hsol.nonneg _ hs0 _) (hsol.nonneg _ hs0 _))
        (fun n => mul_pos (add_pos_of_nonneg_of_pos (hsol.nonneg _ hs0 _) (mul_pos (heps_pos n) (hM_pos _)))
          (add_pos_of_nonneg_of_pos (hsol.nonneg _ hs0 _) (mul_pos (heps_pos n) (hM_pos _))))
        (fun n => mul_pos (add_pos_of_nonneg_of_pos (hsol.nonneg _ hs0 _) (mul_pos (heps_pos n) (hM_pos _)))
          (add_pos_of_nonneg_of_pos (hsol.nonneg _ hs0 _) (mul_pos (heps_pos n) (hM_pos _))))
        ((hfn_p _).mul (hfn_p _)) ((hfn_p _).mul (hfn_p _))
    have hm_n : ∀ n, Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ *
          dissipTerm (fn n p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * fn n p.1.1.1.1 (p.1.1.1.2, p.1.2))
            (fn n p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
             fn n p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) := by
      intro n
      have hdiss_term_meas : Measurable (Function.uncurry dissipTerm) := by
        unfold Function.uncurry dissipTerm
        have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
          (measurableSet_eq_fun measurable_fst measurable_const).inter
            (measurableSet_eq_fun measurable_snd measurable_const)
        have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
          (measurableSet_le measurable_fst measurable_const).union
            (measurableSet_le measurable_snd measurable_const)
        refine Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const ?_)
        exact ENNReal.measurable_ofReal.comp
          ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
      have h1 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖p.1.1.2 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
          fn n p.1.1.1.1 (p.1.1.1.2, p.1.1.2) * fn n p.1.1.1.1 (p.1.1.1.2, p.1.2)) :=
        ((hfn_meas n).comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            (p.1.1.1.1, (p.1.1.1.2, p.1.1.2)))).mul
          ((hfn_meas n).comp (by fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            (p.1.1.1.1, (p.1.1.1.2, p.1.2))))
      have h3 : Measurable (fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
          fn n p.1.1.1.1 (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
          fn n p.1.1.1.1 (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1)) :=
        ((hfn_meas n).comp (by unfold vPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            (p.1.1.1.1, (p.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1)))).mul
          ((hfn_meas n).comp (by unfold wPost; fun_prop : Measurable fun p : (((ℝ × Torus1) × Vec3) × Vec3) × Sphere2 =>
            (p.1.1.1.1, (p.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))))
      exact h1.mul (hdiss_term_meas.comp (h2.prodMk h3))
    exact (lintegral_mono_ae hpt_lsc).trans (lintegral_liminf_le hm_n)
  -- Final liminf comparison!
  have ht_lim : Tendsto (fun n => ENNReal.ofReal (relEntropy1D (fn n t) Meq)) atTop
      (nhds (ENNReal.ofReal (relEntropy1D (f t) Meq))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hent_tend t ⟨le_trans ha hat, le_rfl⟩)
  have ha_lim : Tendsto (fun n => ENNReal.ofReal (relEntropy1D (fn n a) Meq +
      eps n * (|Real.log (eps n)| + C_log) * Crem)) atTop
      (nhds (ENNReal.ofReal (relEntropy1D (f a) Meq))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using (hent_tend a ⟨ha, hat⟩).add hrem_tend
  calc ENNReal.ofReal (relEntropy1D (f t) Meq) + (∫⁻ s in Icc a t, dissipation1D (f s))
      ≤ ENNReal.ofReal (relEntropy1D (f t) Meq) +
          liminf (fun n => ∫⁻ s in Icc a t, dissipation1D (fn n s)) atTop :=
        add_le_add le_rfl hfatou
    _ ≤ liminf (fun n => ENNReal.ofReal (relEntropy1D (fn n t) Meq) +
          ∫⁻ s in Icc a t, dissipation1D (fn n s)) atTop :=
        hliminf_add ENNReal.ofReal_ne_top ht_lim
    _ ≤ liminf (fun n => ENNReal.ofReal (relEntropy1D (fn n a) Meq +
          eps n * (|Real.log (eps n)| + C_log) * Crem)) atTop :=
        liminf_le_liminf (Eventually.of_forall hstep_n)
    _ = ENNReal.ofReal (relEntropy1D (f a) Meq) := ha_lim.liminf_eq

end BoltzmannRelaxation
