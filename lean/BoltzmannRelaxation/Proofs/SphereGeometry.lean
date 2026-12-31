-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.Elementary

public import Mathlib.MeasureTheory.Function.Jacobian

public import Mathlib.Analysis.SpecialFunctions.PolarCoord

public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

@[expose] public section

/-!
# Three-Dimensional Spherical and Plane Integral Identities

Four pure 3D geometric measure-theory identities used by `Barrier`, `PartA`, `PartB`, and `PartC`:
1. `sphereArea_univ_eq`: `sphereArea Set.univ = ENNReal.ofReal (4 * Real.pi)`.
2. `lintegral_div_norm_eq_sphere_radial`:
   `∫⁻ w, H w / ‖v - w‖ = ∫⁻ ω ∈ 𝕊², ∫⁻ s > 0, s H(v + sω) ds dω`.
3. `sphere_ortho_swap`: symmetry of the `SO(3)`-invariant measure on `{ (ω, e) ∈ 𝕊² × 𝕊² : ω ⊥ e }`:
   `∫⁻ ω, ∫⁻ θ ∈ (0, 2π], F ω (orthoDir ω θ) = ∫⁻ ω, ∫⁻ θ ∈ (0, 2π], F (orthoDir ω θ) ω`.
4. `sphere_dot_uniform` (Archimedes' hat-box theorem):
   for `v ≠ 0`, `∫⁻ ω ∈ 𝕊², F (⟨v, ω⟩) = (2π / ‖v‖) ∫⁻ β ∈ (-‖v‖, ‖v‖), F β`.
5. `plane_radial_integral`: for `ω ∈ 𝕊²`, `v ∈ ℝ³`, `β = ⟨v, ω⟩`, and `F : ℝ → ℝ≥0∞`,
   `∫⁻ θ ∈ (0, 2π], ∫⁻ r > 0, r F (‖v + r • orthoDir ω θ‖²) = π ∫⁻ u > β², F u`.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Pointwise BoundedContinuousFunction

/-- Total surface area of the unit 2-sphere `𝕊² ⊂ ℝ³` is `4π`. -/
theorem sphereArea_univ_eq : sphereArea Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  unfold sphereArea
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball]
  have hdim : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [hdim]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hgamma]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hsqrt3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hfrac : Real.sqrt Real.pi ^ 3 / ((3 / 4 : ℝ) * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
    rw [hsqrt3]; field_simp
  rw [hfrac, ENNReal.ofReal_one, one_pow, one_mul,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- 3D spherical-polar integration with `|v - w|⁻¹` weight:
`∫⁻ w : ℝ³, H w / ENNReal.ofReal ‖v - w‖ = ∫⁻ ω : 𝕊², (∫⁻ s > 0, ENNReal.ofReal s * H (v + s • ω)) ∂sphereArea`. -/
theorem lintegral_div_norm_eq_sphere_radial (v : Vec3) (H : Vec3 → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ w : Vec3, H w / ENNReal.ofReal ‖v - w‖) =
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * H (v + s • ω.1)) ∂sphereArea := by
  have hshift : (∫⁻ w : Vec3, H w / ENNReal.ofReal ‖v - w‖) =
      ∫⁻ w : Vec3, H (v + w) / ENNReal.ofReal ‖w‖ := by
    rw [← MeasureTheory.lintegral_add_left_eq_self (fun w : Vec3 => H w / ENNReal.ofReal ‖v - w‖) v]
    congr 1; ext w
    simp [norm_neg]
  rw [hshift]
  have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
  have hcompl : (∫⁻ w : Vec3, H (v + w) / ENNReal.ofReal ‖w‖) =
      ∫⁻ w : ({(0 : Vec3)}ᶜ : Set Vec3), H (v + w.1) / ENNReal.ofReal ‖w.1‖
        ∂((volume : Measure Vec3).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton 0).compl
      (fun w : Vec3 => H (v + w) / ENNReal.ofReal ‖w‖)]
    rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
    simp [hzero]
  rw [hcompl]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
  have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
  rw [hdim] at hmp
  let e := homeomorphUnitSphereProd Vec3
  have heq :
      (∫⁻ w : ({(0 : Vec3)}ᶜ : Set Vec3), H (v + w.1) / ENNReal.ofReal ‖w.1‖
        ∂((volume : Measure Vec3).comap Subtype.val)) =
      ∫⁻ p : Sphere2 × Ioi (0 : ℝ),
        H (v + p.2.1 • p.1.1) / ENNReal.ofReal p.2.1
        ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
    unfold sphereArea
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    congr 1; ext w
    have hnorm : (e w).2.1 = ‖w.1‖ := by simp [e]
    have hsmul : (e w).2.1 • (e w).1.1 = w.1 := congrArg Subtype.val (e.symm_apply_apply w)
    rw [hsmul, hnorm]
  rw [heq, lintegral_prod]
  · congr 1; ext ω
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun s : ℝ => ENNReal.ofReal (s ^ 2) * (H (v + s • ω.1) / ENNReal.ofReal s))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      have hne0 : ENNReal.ofReal s ≠ 0 := by simp [hs0]
      have hne_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [show ENNReal.ofReal (s ^ 2) = ENNReal.ofReal s * ENNReal.ofReal s by
        rw [sq, ENNReal.ofReal_mul (le_of_lt hs0)]]
      rw [div_eq_mul_inv, mul_comm (H (v + s • ω.1)), ← mul_assoc,
        mul_assoc (ENNReal.ofReal s), ENNReal.mul_inv_cancel hne0 hne_top, mul_one]
    · fun_prop
    · exact (hH.comp (by fun_prop : Measurable fun s : Ioi (0 : ℝ) => v + s.1 • ω.1)).div
        (by fun_prop : Measurable fun s : Ioi (0 : ℝ) => ENNReal.ofReal s.1)
  · exact ((hH.comp (by fun_prop : Measurable fun p : Sphere2 × Ioi (0 : ℝ) => v + p.2.1 • p.1.1)).div
      (by fun_prop : Measurable fun p : Sphere2 × Ioi (0 : ℝ) => ENNReal.ofReal p.2.1)).aemeasurable

/-- `sphereArea` is invariant under every linear isometry `R : Vec3 ≃ₗᵢ[ℝ] Vec3`. -/
theorem sphereArea_isometry_invariant (R : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    MeasurePreserving
      (fun ω : Sphere2 => (⟨R ω.1, by simp [Sphere2]⟩ : Sphere2))
      sphereArea sphereArea := by
  let fR : Sphere2 → Sphere2 := fun ω => ⟨R ω.1, by simp [Sphere2]⟩
  have hfR_meas : Measurable fR :=
    (R.continuous.comp continuous_subtypeVal).measurable.subtype_mk
  refine ⟨hfR_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hfR_meas hs]
  unfold sphereArea
  rw [Measure.toSphere_apply' _ (hfR_meas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have himg : (Subtype.val : Sphere2 → Vec3) '' (fR ⁻¹' s) = R ⁻¹' ((Subtype.val : Sphere2 → Vec3) '' s) := by
    ext x
    simp only [mem_image, mem_preimage, fR, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hmem, rfl⟩
      have hy1 : ‖y‖ = 1 := by simpa [Sphere2] using hy
      exact ⟨R y, by simp [Sphere2, hy1], hmem, rfl⟩
    · rintro ⟨z, hz, hmem, hxz⟩
      have hx : x ∈ Sphere2 := by
        have : ‖x‖ = ‖R x‖ := (R.norm_map x).symm
        rw [← hxz] at this
        simpa [Sphere2, this] using hz
      refine ⟨x, hx, ?_, rfl⟩
      convert hmem using 1
      exact Subtype.ext hxz.symm
  have hsmul : Ioo (0 : ℝ) 1 • (R ⁻¹' ((Subtype.val : Sphere2 → Vec3) '' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere2 → Vec3) '' s)) := by
    ext x
    simp only [Set.mem_smul, mem_preimage]
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨t, ht, R y, hy, by simp [map_smul]⟩
    · rintro ⟨t, ht, z, hz, hxz⟩
      refine ⟨t, ht, R.symm z, by simpa using hz, ?_⟩
      apply R.injective
      simpa [map_smul] using hxz
  rw [himg, hsmul]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

/-- Auxiliary 1D Gaussian-radial integral `∫₀^∞ r² exp(-r²) dr` is strictly positive and finite. -/
lemma lintegral_r2_exp_neg_r2_pos_and_ne_top :
    (0 : ℝ≥0∞) < (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ∧
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ≠ ⊤ := by
  constructor
  · have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans zero_lt_one hx.1
    have hlow : ENNReal.ofReal (Real.exp (-4)) ≤
        ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
      calc ENNReal.ofReal (Real.exp (-4))
          = ENNReal.ofReal (Real.exp (-4)) * volume (Ioc (1 : ℝ) 2) := by
            rw [Real.volume_Ioc]; norm_num
        _ = ∫⁻ _ in Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
            have hr1 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
            have hr4 : -4 ≤ -r ^ 2 := by nlinarith [hr.1, hr.2]
            calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
              _ ≤ r ^ 2 * Real.exp (-r ^ 2) := mul_le_mul hr1 (Real.exp_le_exp.mpr hr4)
                  (by positivity) (by positivity)
    exact lt_of_lt_of_le (by simp [Real.exp_pos]) (le_trans hlow (lintegral_mono_set hsub))
  · have hle : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr => ENNReal.ofReal_le_ofReal ?_
      have hr0 : 0 < r := hr
      have hexp : r ≤ Real.exp (1 / 2 + r ^ 2 / 2) := by
        have h1 := Real.add_one_le_exp (r ^ 2 / 2 - 1 / 2)
        have h2 : r ≤ r ^ 2 / 2 + 1 / 2 := by nlinarith [sq_nonneg (r - 1)]
        calc r ≤ r ^ 2 / 2 + 1 / 2 := h2
          _ ≤ Real.exp (r ^ 2 / 2 - 1 / 2) := by linarith
          _ ≤ Real.exp (1 / 2 + r ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hr0)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-r ^ 2)).le
      calc r ^ 2 * Real.exp (-r ^ 2)
          = (r * r) * Real.exp (-r ^ 2) := by ring
        _ ≤ (r * Real.exp (1 / 2 + r ^ 2 / 2)) * Real.exp (-r ^ 2) := hmul2
        _ = Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add]
            ring_nf
    refine ne_top_of_le_ne_top ?_ hle
    -- `∫₀^∞ r exp(-r²/2) dr = 1`
    let F : ℝ → ℝ := fun r => -Real.exp (-r ^ 2 / 2)
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (r * Real.exp (-r ^ 2 / 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-r) r := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        convert (hp.neg).div_const 2 using 1; ring
      convert h1.exp.neg using 1; ring
    have htend : Tendsto F atTop (nhds 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
      have hexp : Tendsto (fun r : ℝ => Real.exp (-(r ^ 2 / 2))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      have hF : F = fun r => -Real.exp (-(r ^ 2 / 2)) := by ext r; simp [F, neg_div]
      rw [hF]; simpa using hexp.neg
    have hint : IntegrableOn (fun r : ℝ => Real.exp (1 / 2) * (r * Real.exp (-r ^ 2 / 2)))
        (Ioi 0) volume :=
      (integrableOn_Ioi_deriv_of_nonneg (hderiv 0 le_rfl).continuousAt.continuousWithinAt
        (fun r hr => hderiv r (le_of_lt hr))
        (fun r hr => by have := mem_Ioi.mp hr; positivity) htend).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have : 0 < r := hr; positivity)]
    exact ENNReal.ofReal_ne_top

/-- Coordinate-2 marginal of `sphereArea`:
`∫⁻ ω ∈ 𝕊², G (ω 2) dω = 2π ∫⁻ u ∈ (-1, 1), G u du`. -/
lemma sphereArea_coord2 (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω : Sphere2, G (ω.1 2) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, G u := by
  set C : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))
  obtain ⟨hCpos, hCtop⟩ := lintegral_r2_exp_neg_r2_pos_and_ne_top
  have hC0 : C ≠ 0 := ne_of_gt hCpos
  -- Evaluate `I = ∫⁻ x : Vec3, exp(-‖x‖²) * G (x 2 / ‖x‖)` in spherical & cylindrical coords
  let I : ℝ≥0∞ := ∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)
  -- Way A: spherical coordinates (`measurePreserving_homeomorphUnitSphereProd`)
  have hWayA : I = (∫⁻ ω : Sphere2, G (ω.1 2) ∂sphereArea) * C := by
    dsimp only [I]
    have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
    have hcompl : (∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)) =
        ∫⁻ x : ({(0 : Vec3)}ᶜ : Set Vec3),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * G (x.1 2 / ‖x.1‖)
          ∂((volume : Measure Vec3).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl
        (fun x : Vec3 => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖))]
      rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
      simp [hzero]
    rw [hcompl]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
    have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
    rw [hdim] at hmp
    let e := homeomorphUnitSphereProd Vec3
    have heq :
        (∫⁻ x : ({(0 : Vec3)}ᶜ : Set Vec3),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * G (x.1 2 / ‖x.1‖)
          ∂((volume : Measure Vec3).comap Subtype.val)) =
        ∫⁻ p : Sphere2 × Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-p.2.1 ^ 2)) * G (p.1.1 2)
          ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
      unfold sphereArea
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      congr 1; ext x
      have hnorm : (e x).2.1 = ‖x.1‖ := by simp [e]
      have hsmul : (e x).2.1 • (e x).1.1 = x.1 := congrArg Subtype.val (e.symm_apply_apply x)
      have hx_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      have hcoord : x.1 2 / ‖x.1‖ = (e x).1.1 2 := by
        have h2 : (e x).2.1 * (e x).1.1 2 = x.1 2 := by
          have := congrArg (fun v : Vec3 => v 2) hsmul
          simpa using this
        rw [← h2, hnorm, mul_div_cancel_left₀ _ hx_ne]
      rw [hnorm, hcoord]
    rw [heq, lintegral_prod]
    · simp_rw [Measure.volumeIoiPow]
      have hinner : ∀ ω : Sphere2,
          (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r.1 ^ 2)) * G (ω.1 2)
            ∂(Measure.comap Subtype.val volume).withDensity (fun r => ENNReal.ofReal (r.1 ^ 2))) =
          G (ω.1 2) * C := by
        intro ω
        rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * G (ω.1 2)))]
        have hrew : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * G (ω.1 2)) =
            G (ω.1 2) * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
          intro r _
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
          lintegral_const_mul _ (by fun_prop : Measurable fun r : ℝ =>
            ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)))]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ hCtop]
    · exact ((by fun_prop : Measurable fun p : Sphere2 × Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-p.2.1 ^ 2))).mul
        (hG.comp (by fun_prop : Measurable fun p : Sphere2 × Ioi (0 : ℝ) => p.1.1 2))).aemeasurable
  -- Way B: cylindrical coordinates `(x 0, x 1, x 2) = (ρ cos θ, ρ sin θ, z)`
  have hWayB : I = (ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, G u) * C := by
    dsimp only [I]
    let eFin : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))).trans
        (MeasurableEquiv.prodComm)
    have heFin_mp : MeasurePreserving eFin volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
      have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
        volume_preserving_finTwoArrow ℝ
      have h3 : MeasurePreserving
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod h2
      have h4 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ × ℝ))
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have h1' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
          volume (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using h1
      have hcomp := h4.comp (h3.comp h1')
      simpa only [eFin, MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using hcomp
    let e3 : Vec3 ≃ᵐ (ℝ × ℝ) × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans eFin
    have he3_mp : MeasurePreserving e3 volume volume :=
      heFin_mp.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    have he3_apply : ∀ x : Vec3, e3 x = ((x 0, x 1), x 2) := fun _ => rfl
    have hcyl1 : (∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * G (x 2 / ‖x‖)) =
        ∫⁻ p : (ℝ × ℝ) × ℝ,
          ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2))) *
            G (p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)) := by
      rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]
      congr 1; ext x
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_vec3 x
      have hnorm : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg x)]
      rw [he3_apply, hsq, hnorm]
    rw [hcyl1, Measure.volume_eq_prod, lintegral_prod]
    · rw [lintegral_lintegral_swap]
      · have hpolar : ∀ z : ℝ,
            (∫⁻ q : ℝ × ℝ,
              ENNReal.ofReal (Real.exp (-(q.1 ^ 2 + q.2 ^ 2 + z ^ 2))) *
                G (z / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + z ^ 2))) =
            ENNReal.ofReal (2 * Real.pi) *
              ∫⁻ ρ in Ioi (0 : ℝ),
                ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                  G (z / Real.sqrt (ρ ^ 2 + z ^ 2)) := by
          intro z
          rw [← lintegral_comp_polarCoord_symm]
          rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
            Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
          · have hinner : ∀ ρ : ℝ,
                (∫⁻ θ in Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal ρ •
                    (ENNReal.ofReal (Real.exp (-((polarCoord.symm (ρ, θ)).1 ^ 2 +
                      (polarCoord.symm (ρ, θ)).2 ^ 2 + z ^ 2))) *
                    G (z / Real.sqrt ((polarCoord.symm (ρ, θ)).1 ^ 2 +
                      (polarCoord.symm (ρ, θ)).2 ^ 2 + z ^ 2)))) =
                ENNReal.ofReal (2 * Real.pi) *
                  (ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                    G (z / Real.sqrt (ρ ^ 2 + z ^ 2))) := by
              intro ρ
              have hrad : ∀ θ : ℝ,
                  (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
                intro θ; simp only [polarCoord_symm_apply]
                have hcs := Real.cos_sq_add_sin_sq θ; nlinarith
              simp_rw [hrad, smul_eq_mul, setLIntegral_const, Real.volume_Ioo,
                show Real.pi - -Real.pi = 2 * Real.pi by ring]
              by_cases hρ : 0 ≤ ρ
              · rw [← mul_assoc, ← ENNReal.ofReal_mul hρ, mul_comm]
              · have hρ0 : ENNReal.ofReal ρ = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hρ)
                have hρ1 : ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) = 0 :=
                  ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hρ) (by positivity))
                rw [hρ0, hρ1]; simp
            simp_rw [hinner]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
              ((by fun_prop : Measurable fun p : ℝ × ℝ =>
                ENNReal.ofReal (Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2)))).mul
                (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
                  z / Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2))))).aemeasurable
        simp_rw [hpolar]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        · have hsub_z : ∀ ρ ∈ Ioi (0 : ℝ),
              (∫⁻ z : ℝ, ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
                G (z / Real.sqrt (ρ ^ 2 + z ^ 2))) =
              ∫⁻ t in Ioo (-1 : ℝ) 1,
                ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * G t := by
            intro ρ hρ
            have hρpos : 0 < ρ := hρ
            let φ : ℝ → ℝ := fun t => ρ * t / Real.sqrt (1 - t ^ 2)
            have himg : φ '' Ioo (-1 : ℝ) 1 = Set.univ := by
              ext z; simp only [mem_image, mem_Ioo, mem_univ, iff_true]
              set t := z / Real.sqrt (ρ ^ 2 + z ^ 2)
              have hden : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have h1mt2 : 1 - t ^ 2 = ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by
                dsimp [t]; rw [div_pow, Real.sq_sqrt (by positivity)]
                have hne : ρ ^ 2 + z ^ 2 ≠ 0 := by positivity
                field_simp; ring
              have ht1 : -1 < t ∧ t < 1 := by
                have ht2 : t ^ 2 < 1 := by
                  have hpos : 0 < ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by positivity
                  linarith [h1mt2]
                exact abs_lt.mp (by nlinarith [sq_abs t, abs_nonneg t])
              refine ⟨t, ht1, ?_⟩
              dsimp [φ]
              rw [h1mt2, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
              dsimp [t]
              have hne : Real.sqrt (ρ ^ 2 + z ^ 2) ≠ 0 := ne_of_gt hden
              field_simp
            have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
                HasDerivWithinAt φ (ρ * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Ioo (-1) 1) t := by
              intro t ht
              have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
              have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
              have hd_num : HasDerivAt (fun s : ℝ => ρ * s) ρ t := by
                simpa using (hasDerivAt_id t).const_mul ρ
              have hd_in : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
                have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
                convert hp.const_sub (1 : ℝ) using 1; ring
              have hd_den : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
                  (-t / Real.sqrt (1 - t ^ 2)) t := by
                have hpow_d := hd_in.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt h1mt2))
                have heq_f : (fun s : ℝ => Real.sqrt (1 - s ^ 2)) = fun s => (1 - s ^ 2) ^ (1 / 2 : ℝ) := by
                  ext s; exact Real.sqrt_eq_rpow _
                rw [heq_f]
                convert hpow_d using 1
                rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
                  Real.rpow_neg (le_of_lt h1mt2), ← Real.sqrt_eq_rpow]
                field_simp
              have hq := hd_num.div hd_den hsqrt_ne
              have hpow : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) =
                  (Real.sqrt (1 - t ^ 2) * (1 - t ^ 2))⁻¹ := by
                rw [show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
                  Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
                  ← Real.sqrt_eq_rpow, Real.rpow_one]
              convert hq.hasDerivWithinAt using 1
              rw [hpow, Real.sq_sqrt (le_of_lt h1mt2)]
              have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
              field_simp
              rw [Real.sq_sqrt (le_of_lt h1mt2)]; ring
            have hinj : InjOn φ (Ioo (-1) 1) := by
              intro t1 ht1 t2 ht2 heq
              have hmono : StrictMonoOn φ (Ioo (-1) 1) :=
                strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
                  (fun t ht => (hderiv t ht).continuousWithinAt)
                  (fun t ht => by
                    rw [interior_Ioo] at ht
                    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
                    have hd := (hderiv t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
                    rw [hd.deriv]; positivity)
              exact hmono.injOn ht1 ht2 heq
            rw [← setLIntegral_univ, ← himg,
              lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
            refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
            have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
            have hsq : ρ ^ 2 + (φ t) ^ 2 = ρ ^ 2 / (1 - t ^ 2) := by
              dsimp [φ]; rw [div_pow, Real.sq_sqrt (le_of_lt h1mt2)]
              have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
              field_simp; ring
            have hrat : φ t / Real.sqrt (ρ ^ 2 + (φ t) ^ 2) = t := by
              rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
              dsimp [φ]
              have hne1 : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
              field_simp
            rw [hrat, hsq, abs_of_pos (by positivity), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
          rw [setLIntegral_congr_fun measurableSet_Ioi hsub_z, lintegral_lintegral_swap]
          · have hsub_r : ∀ t ∈ Ioo (-1 : ℝ) 1,
                (∫⁻ ρ in Ioi (0 : ℝ),
                  ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                    Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * G t) =
                G t * C := by
              intro t ht
              have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
              set c := Real.sqrt (1 - t ^ 2)
              have hc : 0 < c := Real.sqrt_pos.mpr h1mt2
              have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
              have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi 0 := by
                ext ρ; simp only [mem_image, mem_Ioi]
                constructor
                · rintro ⟨r, hr, rfl⟩; positivity
                · intro hρ; exact ⟨ρ / c, by positivity, mul_div_cancel₀ ρ (ne_of_gt hc)⟩
              have hderiv : ∀ r ∈ Ioi (0 : ℝ),
                  HasDerivWithinAt (fun r : ℝ => c * r) c (Ioi 0) r := fun r _ => by
                simpa using ((hasDerivAt_id' r).const_mul c).hasDerivWithinAt
              have hinj : InjOn (fun r : ℝ => c * r) (Ioi 0) :=
                (mul_right_injective₀ (ne_of_gt hc)).injOn
              rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
              have hsimp : ∀ r ∈ Ioi (0 : ℝ),
                  ENNReal.ofReal |c| *
                    (ENNReal.ofReal ((c * r) ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                      Real.exp (-((c * r) ^ 2 / (1 - t ^ 2)))) * G t) =
                  G t * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
                intro r _
                rw [abs_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), mul_comm _ (G t)]
                congr 2
                have hpow : c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) = 1 := by
                  rw [hc2, show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
                    Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
                    ← Real.sqrt_eq_rpow, Real.rpow_one]
                  change c * ((1 - t ^ 2) * (c * (1 - t ^ 2))⁻¹) = 1
                  have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
                  have hcn : c ≠ 0 := ne_of_gt hc
                  field_simp
                have hexp : (c * r) ^ 2 / (1 - t ^ 2) = r ^ 2 := by
                  rw [mul_pow, hc2, mul_div_cancel_left₀ _ (ne_of_gt h1mt2)]
                rw [hexp, mul_pow]
                calc c * (c ^ 2 * r ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2))
                    = (c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2))) * (r ^ 2 * Real.exp (-r ^ 2)) := by ring
                  _ = r ^ 2 * Real.exp (-r ^ 2) := by rw [hpow, one_mul]
              rw [setLIntegral_congr_fun measurableSet_Ioi hsimp,
                lintegral_const_mul _ (by fun_prop)]
            rw [setLIntegral_congr_fun measurableSet_Ioo hsub_r,
              lintegral_mul_const _ hG, mul_assoc]
          · exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
              ENNReal.ofReal (p.1 ^ 2 * (1 - p.2 ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-(p.1 ^ 2 / (1 - p.2 ^ 2))))).mul
              (hG.comp measurable_snd)).aemeasurable
        · exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (p.2 * Real.exp (-(p.2 ^ 2 + p.1 ^ 2)))).mul
            (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
              p.1 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)))).aemeasurable
      · exact ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).mul
          (hG.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
            p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).aemeasurable
    · exact ((by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).mul
        (hG.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
          p.2 / Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)))).aemeasurable
  exact (ENNReal.mul_left_inj hC0 hCtop).mp (hWayA.symm.trans hWayB)

/-- Archimedes' hat-box theorem on `𝕊²`: for `v ≠ 0`, `ω ↦ ⟨v, ω⟩` pushes `sphereArea` forward
to `(2π / ‖v‖)` times Lebesgue measure on `(-‖v‖, ‖v‖)`. -/
theorem sphere_dot_uniform (v : Vec3) (hv : v ≠ 0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : Sphere2, F (inner ℝ v ω.1) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi / ‖v‖) * ∫⁻ β in Ioo (-‖v‖) ‖v‖, F β := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set ω0 : Vec3 := (‖v‖)⁻¹ • v
  have hω0 : ‖ω0‖ = 1 := by
    simp [ω0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (ne_of_gt hvpos)]
  set e1 : Vec3 := orthoE1 ω0
  set e2 : Vec3 := orthoE2 ω0
  have he1 : ‖e1‖ = 1 := orthoE1_norm hω0
  have he2 : ‖e2‖ = 1 := orthoE2_norm hω0
  have h10 : inner ℝ e1 ω0 = 0 := orthoE1_inner_eq_zero hω0
  have h20 : inner ℝ e2 ω0 = 0 := orthoE2_inner_ω_eq_zero
  have h21 : inner ℝ e2 e1 = 0 := orthoE2_inner_e1_eq_zero
  have h01 : inner ℝ ω0 e1 = 0 := by rw [real_inner_comm]; exact h10
  have h02 : inner ℝ ω0 e2 = 0 := by rw [real_inner_comm]; exact h20
  have h12 : inner ℝ e1 e2 = 0 := by rw [real_inner_comm]; exact h21
  let vecs : Fin 3 → Vec3 := ![e1, e2, ω0]
  have horth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vecs, hω0, he1, he2, h10, h20, h21, h01, h02, h12]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp [Vec3]
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hspan : Submodule.span ℝ (Set.range vecs) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, hcard])
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  let R : Vec3 ≃ₗᵢ[ℝ] Vec3 := b.repr.symm
  have hR_inner : ∀ ω : Sphere2, inner ℝ v (R ω.1) = ‖v‖ * ω.1 2 := by
    intro ω
    have hv_eq : v = ‖v‖ • b 2 := by
      have hb2 : b 2 = ω0 := by simp [b, vecs]
      rw [hb2]; simp [ω0, smul_smul, mul_inv_cancel₀ (ne_of_gt hvpos)]
    conv_lhs => rw [hv_eq]
    rw [inner_smul_left]
    simp only [R, conj_trivial]
    have hrepr : inner ℝ (b 2) (b.repr.symm ω.1) = (b.repr (b.repr.symm ω.1)) 2 :=
      (b.repr_apply_apply (b.repr.symm ω.1) 2).symm
    rw [hrepr, LinearIsometryEquiv.apply_symm_apply]
  let fR : Sphere2 → Sphere2 := fun ω => ⟨R ω.1, by simp [Sphere2]⟩
  have hmp := sphereArea_isometry_invariant R
  have hrot : (∫⁻ ω : Sphere2, F (inner ℝ v ω.1) ∂sphereArea) =
      ∫⁻ ω : Sphere2, F (‖v‖ * ω.1 2) ∂sphereArea := by
    have hemb : MeasurableEmbedding fR :=
      (Homeomorph.mk
        ⟨fR, fun ω => ⟨R.symm ω.1, by simp [Sphere2]⟩,
          fun ω => by ext; simp [fR], fun ω => by ext; simp [fR]⟩
        ((R.continuous.comp continuous_subtypeVal).subtype_mk (fun ω => by simp [Sphere2]))
        ((R.symm.continuous.comp continuous_subtypeVal).subtype_mk (fun ω => by simp [Sphere2]))).measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    congr 1; ext ω; simp only [hR_inner]
  rw [hrot, sphereArea_coord2 (fun u => F (‖v‖ * u)) (hF.comp (measurable_const.mul measurable_id))]
  have himg : (fun u : ℝ => ‖v‖ * u) '' Ioo (-1 : ℝ) 1 = Ioo (-‖v‖) ‖v‖ := by
    ext β; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      refine ⟨β / ‖v‖, ⟨?_, ?_⟩, mul_div_cancel₀ β (ne_of_gt hvpos)⟩
      · rw [lt_div_iff₀ hvpos]; linarith
      · rw [div_lt_iff₀ hvpos]; linarith
  have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => ‖v‖ * u) ‖v‖ (Ioo (-1) 1) u := fun u _ => by
    simpa using ((hasDerivAt_id' u).const_mul ‖v‖).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => ‖v‖ * u) (Ioo (-1) 1) :=
    (mul_right_injective₀ (ne_of_gt hvpos)).injOn
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj F
  rw [himg] at hsub
  rw [hsub]
  simp_rw [abs_of_pos hvpos]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

/-- Plane polar-coordinate shift on `v + ω^⊥`: for `ω ∈ 𝕊²`, `v ∈ ℝ³`, `β = ⟨v, ω⟩`, and
measurable `F : ℝ → ℝ≥0∞`,
`∫⁻ θ ∈ (0, 2π], ∫⁻ r > 0, r * F (‖v + r • orthoDir ω θ‖²) = π * ∫⁻ u > β², F u`. -/
theorem plane_radial_integral (ω : Sphere2) (v : Vec3) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (‖v + r • orthoDir ω θ‖ ^ 2)) =
      ENNReal.ofReal Real.pi * ∫⁻ u in Ioi ((inner ℝ v ω.1) ^ 2), F u := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  set e1 : Vec3 := orthoE1 ω.1
  set e2 : Vec3 := orthoE2 ω.1
  have he1 : ‖e1‖ = 1 := orthoE1_norm hω
  have he2 : ‖e2‖ = 1 := orthoE2_norm hω
  have h10 : inner ℝ e1 ω.1 = 0 := orthoE1_inner_eq_zero hω
  have h20 : inner ℝ e2 ω.1 = 0 := orthoE2_inner_ω_eq_zero
  have h21 : inner ℝ e2 e1 = 0 := orthoE2_inner_e1_eq_zero
  have h01 : inner ℝ ω.1 e1 = 0 := by rw [real_inner_comm]; exact h10
  have h02 : inner ℝ ω.1 e2 = 0 := by rw [real_inner_comm]; exact h20
  have h12 : inner ℝ e1 e2 = 0 := by rw [real_inner_comm]; exact h21
  -- Build the orthonormal basis `![ω.1, e1, e2]` of `Vec3`
  let vecs : Fin 3 → Vec3 := ![ω.1, e1, e2]
  have horth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vecs, hω, he1, he2, h10, h20, h21, h01, h02, h12]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp [Vec3]
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hspan : Submodule.span ℝ (Set.range vecs) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, hcard])
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  have hb0 : b 0 = ω.1 := by simp [b, vecs]
  have hb1 : b 1 = e1 := by simp [b, vecs]
  have hb2 : b 2 = e2 := by simp [b, vecs]
  set β : ℝ := inner ℝ v ω.1
  set v1 : ℝ := inner ℝ v e1
  set v2 : ℝ := inner ℝ v e2
  have hv_sq : ∀ r θ : ℝ,
      ‖v + r • orthoDir ω θ‖ ^ 2 =
        β ^ 2 + (v1 + r * Real.cos θ) ^ 2 + (v2 + r * Real.sin θ) ^ 2 := by
    intro r θ
    have hparseval := b.sum_sq_inner_right (v + r • orthoDir ω θ)
    rw [Fin.sum_univ_three] at hparseval
    have hpi0 : inner ℝ (b 0) (v + r • orthoDir ω θ) = β := by
      rw [hb0, inner_add_right, inner_smul_right, real_inner_comm v ω.1,
        real_inner_comm (orthoDir ω θ) ω.1, orthoDir_inner_eq_zero]
      simp [β]
    have hpi1 : inner ℝ (b 1) (v + r • orthoDir ω θ) = v1 + r * Real.cos θ := by
      rw [hb1, inner_add_right, inner_smul_right, real_inner_comm v e1]
      unfold orthoDir
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        he1, h12]
      simp [v1]
    have hpi2 : inner ℝ (b 2) (v + r • orthoDir ω θ) = v2 + r * Real.sin θ := by
      rw [hb2, inner_add_right, inner_smul_right, real_inner_comm v e2]
      unfold orthoDir
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        he2, h21]
      simp [v2]
    rw [hpi0, hpi1, hpi2] at hparseval
    linarith
  -- Step 1: periodic shift of `θ ∈ Ioc 0 (2π)` to `θ ∈ Ioo (-π) π`
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => F (β ^ 2 + (v1 + p.1) ^ 2 + (v2 + p.2) ^ 2)
  have hg_meas : Measurable g := hF.comp (by fun_prop)
  have hθ_shift : ∀ H : ℝ → ℝ≥0∞, (∀ θ, H (θ + 2 * Real.pi) = H θ) →
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), H θ) = ∫⁻ θ in Ioo (-Real.pi) Real.pi, H θ := by
    intro H hper
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsplit1 : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
      (Ioc_union_Ioc_eq_Ioc (le_of_lt hpi_pos) (by linarith)).symm
    have hdisj1 : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hshift_piece :
        (∫⁻ θ in Ioc Real.pi (2 * Real.pi), H θ) = ∫⁻ θ in Ioc (-Real.pi) 0, H θ := by
      have himg : (fun θ : ℝ => θ + 2 * Real.pi) '' Ioc (-Real.pi) 0 = Ioc Real.pi (2 * Real.pi) := by
        ext x; simp only [mem_image, mem_Ioc]
        constructor
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
        · intro ⟨h1, h2⟩; exact ⟨x - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
      have hderiv : ∀ x ∈ Ioc (-Real.pi) (0 : ℝ),
          HasDerivWithinAt (fun θ : ℝ => θ + 2 * Real.pi) 1 (Ioc (-Real.pi) 0) x := fun x _ =>
        ((hasDerivAt_id' x).add_const (2 * Real.pi)).hasDerivWithinAt
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
        hderiv (add_left_injective (2 * Real.pi)).injOn]
      simp [hper]
    have hsplit2 : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (le_of_lt hpi_pos)).symm
    have hdisj2 : Disjoint (Ioc (-Real.pi) 0) (Ioc 0 Real.pi) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    rw [hsplit1, lintegral_union measurableSet_Ioc hdisj1, hshift_piece, add_comm,
      ← lintegral_union measurableSet_Ioc hdisj2, ← hsplit2,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hstep1 :
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (‖v + r • orthoDir ω θ‖ ^ 2)) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (polarCoord.symm p) := by
    simp_rw [hv_sq]
    rw [hθ_shift _ (fun θ => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi])]
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
    · simp [g, polarCoord_symm_apply]
    · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
        (hg_meas.comp continuous_polarCoord_symm.measurable)).aemeasurable
  rw [hstep1]
  have hstep2 : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (polarCoord.symm p)) =
      ∫⁻ p : ℝ × ℝ, g p := by
    simpa [smul_eq_mul] using lintegral_comp_polarCoord_symm g
  rw [hstep2]
  -- Step 2: translate `(x, y) ↦ (x - v1, y - v2)` on `ℝ × ℝ`
  let g0 : ℝ × ℝ → ℝ≥0∞ := fun p => F (β ^ 2 + p.1 ^ 2 + p.2 ^ 2)
  have hg0_meas : Measurable g0 := hF.comp (by fun_prop)
  have hstep3 : (∫⁻ p : ℝ × ℝ, g p) = ∫⁻ p : ℝ × ℝ, g0 p := by
    rw [← MeasureTheory.lintegral_add_left_eq_self g0 (v1, v2)]
    rfl
  rw [hstep3]
  -- Step 3: back to polar coordinates around `(0, 0)`
  have hstep4 : (∫⁻ p : ℝ × ℝ, g0 p) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g0 (polarCoord.symm p) := by
    simpa [smul_eq_mul] using (lintegral_comp_polarCoord_symm g0).symm
  rw [hstep4, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · have hrad : ∀ r : ℝ, ∀ θ : ℝ, g0 (polarCoord.symm (r, θ)) = F (β ^ 2 + r ^ 2) := by
      intro r θ
      simp only [g0, polarCoord_symm_apply]
      congr 1
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hinner : ∀ r : ℝ,
        (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * g0 (polarCoord.symm (r, θ))) =
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r * F (β ^ 2 + r ^ 2)) := by
      intro r
      simp_rw [hrad r]
      rw [setLIntegral_const, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    -- Step 4: substitute `u = β ^ 2 + r ^ 2` (`du = 2 r dr`)
    have himg : (fun r : ℝ => β ^ 2 + r ^ 2) '' Ioi (0 : ℝ) = Ioi (β ^ 2) := by
      ext u; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨r, hr, rfl⟩; nlinarith
      · intro hu
        refine ⟨Real.sqrt (u - β ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
        rw [Real.sq_sqrt (by linarith)]; ring
    have hinj : InjOn (fun r : ℝ => β ^ 2 + r ^ 2) (Ioi 0) := by
      intro r1 hr1 r2 hr2 heq
      have h1 : 0 < r1 := hr1
      have h2 : 0 < r2 := hr2
      nlinarith
    have hderiv2 : ∀ r ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun r : ℝ => β ^ 2 + r ^ 2) (2 * r) (Ioi 0) r := fun r _ => by
      have h := (hasDerivAt_pow 2 r).const_add (β ^ 2)
      convert h.hasDerivWithinAt using 1
      ring
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      hderiv2 hinj F
    rw [himg] at hsub
    have hsub2 : (∫⁻ u in Ioi (β ^ 2), F u) =
        ENNReal.ofReal 2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (β ^ 2 + r ^ 2) := by
      rw [hsub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := hr
      rw [abs_of_pos (by positivity : 0 < 2 * r), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    rw [hsub2, show (2 * Real.pi : ℝ) = Real.pi * 2 by ring,
      ENNReal.ofReal_mul (le_of_lt Real.pi_pos), mul_assoc]
  · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
      (hg0_meas.comp continuous_polarCoord_symm.measurable)).aemeasurable

/-- Useful bound for the ball integral `∫_{‖w‖ ≤ R} ‖v - w‖⁻¹ dw ≤ 2π R²` (Region 2 of `lem:barrier`). -/
theorem lintegral_ball_inv_norm_le (v : Vec3) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ w in Metric.closedBall (0 : Vec3) R, (ENNReal.ofReal ‖v - w‖)⁻¹) ≤
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hnull : (volume : Measure Vec3) (Metric.closedBall (0 : Vec3) 0) = 0 := by
      simp [Metric.closedBall_zero]
    rw [Measure.restrict_eq_zero.mpr hnull]
    simp
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let B0 := Metric.closedBall (0 : Vec3) R
  let Bv := Metric.closedBall v R
  have hB0_meas : MeasurableSet B0 := Metric.isClosed_closedBall.measurableSet
  have hBv_meas : MeasurableSet Bv := Metric.isClosed_closedBall.measurableSet
  -- Rearrangement: `∫_{B0} ‖v - w‖⁻¹ ≤ ∫_{Bv} ‖v - w‖⁻¹`
  have hvol_eq : (volume : Measure Vec3) B0 = volume Bv := by
    simp [B0, Bv, EuclideanSpace.volume_closedBall]
  have hvol_fin : volume (B0 ∩ Bv) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono Set.inter_subset_left)
  have hdiff_eq : volume (B0 \ Bv) = volume (Bv \ B0) := by
    have h1 : volume (B0 ∩ Bv) + volume (B0 \ Bv) = volume B0 := by
      rw [add_comm]; exact measure_sdiff_add_inter B0 hBv_meas
    have h2 : volume (B0 ∩ Bv) + volume (Bv \ B0) = volume Bv := by
      rw [add_comm, Set.inter_comm]; exact measure_sdiff_add_inter Bv hB0_meas
    exact (ENNReal.add_right_inj hvol_fin).mp (h1.trans (hvol_eq.trans h2.symm))
  have hle_Bv : (∫⁻ w in B0, (ENNReal.ofReal ‖v - w‖)⁻¹) ≤
      ∫⁻ w in Bv, (ENNReal.ofReal ‖v - w‖)⁻¹ := by
    have hsplit1 : (∫⁻ w in B0, (ENNReal.ofReal ‖v - w‖)⁻¹) =
        (∫⁻ w in B0 \ Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) +
        (∫⁻ w in B0 ∩ Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) := by
      rw [← lintegral_union (hB0_meas.inter hBv_meas) disjoint_sdiff_inter, sdiff_union_inter]
    have hsplit2 : (∫⁻ w in Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) =
        (∫⁻ w in Bv \ B0, (ENNReal.ofReal ‖v - w‖)⁻¹) +
        (∫⁻ w in B0 ∩ Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) := by
      rw [← lintegral_union (hB0_meas.inter hBv_meas)
        (disjoint_sdiff_inter.mono_right (by rw [Set.inter_comm])),
        Set.inter_comm B0 Bv, sdiff_union_inter]
    rw [hsplit1, hsplit2]
    have h1 : (∫⁻ w in B0 \ Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) ≤
        (ENNReal.ofReal R)⁻¹ * volume (B0 \ Bv) := by
      calc (∫⁻ w in B0 \ Bv, (ENNReal.ofReal ‖v - w‖)⁻¹)
          ≤ ∫⁻ _ in B0 \ Bv, (ENNReal.ofReal R)⁻¹ := by
            refine setLIntegral_mono' (hB0_meas.diff hBv_meas) fun w hw => ?_
            have hgt : R < ‖v - w‖ := by
              have hnot : ¬ dist w v ≤ R := hw.2
              have hlt : R < dist w v := lt_of_not_ge hnot
              simpa [dist_eq_norm, norm_sub_rev] using hlt
            exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_of_lt hgt))
        _ = (ENNReal.ofReal R)⁻¹ * volume (B0 \ Bv) := by rw [setLIntegral_const]
    have h2 : (ENNReal.ofReal R)⁻¹ * volume (Bv \ B0) ≤
        ∫⁻ w in Bv \ B0, (ENNReal.ofReal ‖v - w‖)⁻¹ := by
      calc (ENNReal.ofReal R)⁻¹ * volume (Bv \ B0)
          = ∫⁻ _ in Bv \ B0, (ENNReal.ofReal R)⁻¹ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ w in Bv \ B0, (ENNReal.ofReal ‖v - w‖)⁻¹ := by
            refine setLIntegral_mono' (hBv_meas.diff hB0_meas) fun w hw => ?_
            have hle : ‖v - w‖ ≤ R := by
              simpa [Bv, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw.1
            exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)
    rw [← hdiff_eq] at h2
    exact add_le_add (le_trans h1 h2) le_rfl
  -- Evaluate `∫_{Bv} ‖v - w‖⁻¹ = 2π R²` via `lintegral_div_norm_eq_sphere_radial`
  refine le_trans hle_Bv ?_
  have heval : (∫⁻ w in Bv, (ENNReal.ofReal ‖v - w‖)⁻¹) =
      ∫⁻ w : Vec3, Bv.indicator (fun _ => (1 : ℝ≥0∞)) w / ENNReal.ofReal ‖v - w‖ := by
    rw [← lintegral_indicator hBv_meas]
    congr 1; ext w
    by_cases hw : w ∈ Bv <;> simp [hw, div_eq_mul_inv]
  rw [heval, lintegral_div_norm_eq_sphere_radial v _ (measurable_const.indicator hBv_meas)]
  have hinner : ∀ ω : Sphere2,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
        Bv.indicator (fun _ => (1 : ℝ≥0∞)) (v + s • ω.1)) = ENNReal.ofReal (R ^ 2 / 2) := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
    have hset : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal s * Bv.indicator (fun _ => (1 : ℝ≥0∞)) (v + s • ω.1) =
        (Ioc (0 : ℝ) R).indicator (fun s => ENNReal.ofReal s) s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hmem : v + s • ω.1 ∈ Bv ↔ s ≤ R := by
        simp [Bv, Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg (le_of_lt hs0), hω]
      by_cases hle : s ≤ R
      · simp [hmem.mpr hle, hs0, hle]
      · simp [show v + s • ω.1 ∉ Bv from mt hmem.mp hle, hle]
    rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    have hint_id : IntegrableOn (fun s : ℝ => s) (Ioc 0 R) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hae : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) R), 0 ≤ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact le_of_lt hs.1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id hae]
    congr 1
    rw [← intervalIntegral.integral_of_le (le_of_lt hRpos)]
    simp
  simp_rw [hinner]
  rw [lintegral_const, sphereArea_univ_eq, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-! ### Cylindrical disintegration of `sphereArea` and `sphere_ortho_swap` -/

lemma measurable_orthoE1 : Measurable orthoE1 := by
  unfold orthoE1
  have hmeas_ref : Measurable (fun ω : Vec3 =>
      if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hproj : Measurable (fun ω : Vec3 =>
      (if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0) -
        (inner ℝ (if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0) ω) • ω) :=
    hmeas_ref.sub (((continuous_inner (𝕜 := ℝ)).measurable.comp (hmeas_ref.prodMk measurable_id)).smul measurable_id)
  exact (hproj.norm.inv).smul hproj

lemma measurable_cross3 : Measurable (fun p : Vec3 × Vec3 => cross3 p.1 p.2) := by
  unfold cross3
  have hcont : Continuous (fun p : Vec3 × Vec3 =>
      WithLp.toLp 2 ![p.1 1 * p.2 2 - p.1 2 * p.2 1,
        p.1 2 * p.2 0 - p.1 0 * p.2 2,
        p.1 0 * p.2 1 - p.1 1 * p.2 0]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> fun_prop
  exact hcont.measurable

lemma measurable_orthoE2 : Measurable orthoE2 :=
  measurable_cross3.comp (measurable_id.prodMk measurable_orthoE1)

lemma measurable_orthoDir : Measurable (fun p : Sphere2 × ℝ => orthoDir p.1 p.2) := by
  unfold orthoDir
  have h1 : Measurable (fun p : Sphere2 × ℝ => Real.cos p.2 • orthoE1 p.1.1) :=
    (Real.continuous_cos.measurable.comp measurable_snd).smul
      (measurable_orthoE1.comp (continuous_subtypeVal.measurable.comp measurable_fst))
  have h2 : Measurable (fun p : Sphere2 × ℝ => Real.sin p.2 • orthoE2 p.1.1) :=
    (Real.continuous_sin.measurable.comp measurable_snd).smul
      (measurable_orthoE2.comp (continuous_subtypeVal.measurable.comp measurable_fst))
  exact h1.add h2

/-- Cylindrical parametrization of `𝕊²`: `u ∈ (-1, 1)` is the 3rd coordinate and `θ` the azimuth. -/
noncomputable def cylSphere (u θ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![Real.sqrt (1 - u ^ 2) * Real.cos θ, Real.sqrt (1 - u ^ 2) * Real.sin θ, u]

lemma continuous_cylSphere : Continuous (fun p : ℝ × ℝ => cylSphere p.1 p.2) := by
  unfold cylSphere
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> dsimp <;> fun_prop

lemma measurable_cylSphere : Measurable (fun p : ℝ × ℝ => cylSphere p.1 p.2) :=
  continuous_cylSphere.measurable

/-- Full cylindrical disintegration of `sphereArea`:
`∫⁻ ω ∈ 𝕊², H ω dω = ∫⁻ u ∈ (-1, 1), ∫⁻ θ ∈ (0, 2π], H (cylSphere u θ) dθ du`. -/
lemma sphereArea_cylindrical (H : Vec3 → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ ω : Sphere2, H ω.1 ∂sphereArea) =
      ∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), H (cylSphere u θ) := by
  set C : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2))
  obtain ⟨hCpos, hCtop⟩ := lintegral_r2_exp_neg_r2_pos_and_ne_top
  have hC0 : C ≠ 0 := ne_of_gt hCpos
  let I : ℝ≥0∞ := ∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * H ((‖x‖)⁻¹ • x)
  have hWayA : I = (∫⁻ ω : Sphere2, H ω.1 ∂sphereArea) * C := by
    dsimp only [I]
    have hzero : (volume : Measure Vec3) ({0} : Set Vec3) = 0 := measure_singleton 0
    have hcompl : (∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * H ((‖x‖)⁻¹ • x)) =
        ∫⁻ x : ({(0 : Vec3)}ᶜ : Set Vec3),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * H ((‖x.1‖)⁻¹ • x.1)
          ∂((volume : Measure Vec3).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl
        (fun x : Vec3 => ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * H ((‖x‖)⁻¹ • x))]
      rw [← lintegral_add_compl _ (measurableSet_singleton (0 : Vec3))]
      simp [hzero]
    rw [hcompl]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
    have hdim : Module.finrank ℝ Vec3 - 1 = 2 := by simp [Vec3]
    rw [hdim] at hmp
    let e := homeomorphUnitSphereProd Vec3
    have heq :
        (∫⁻ x : ({(0 : Vec3)}ᶜ : Set Vec3),
          ENNReal.ofReal (Real.exp (-‖x.1‖ ^ 2)) * H ((‖x.1‖)⁻¹ • x.1)
          ∂((volume : Measure Vec3).comap Subtype.val)) =
        ∫⁻ p : Sphere2 × Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-p.2.1 ^ 2)) * H p.1.1
          ∂(sphereArea.prod (Measure.volumeIoiPow 2)) := by
      unfold sphereArea
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      congr 1; ext x
      have hnorm : (e x).2.1 = ‖x.1‖ := by simp [e]
      have hsmul : (e x).2.1 • (e x).1.1 = x.1 := congrArg Subtype.val (e.symm_apply_apply x)
      have hx_ne : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
      have hunit : (‖x.1‖)⁻¹ • x.1 = (e x).1.1 := by
        have h2 : (e x).2.1⁻¹ • x.1 = (e x).1.1 := by
          rw [← hsmul, smul_smul, inv_mul_cancel₀ (by rw [hnorm]; exact hx_ne), one_smul]
        rw [← hnorm]; exact h2
      rw [hnorm, hunit]
    rw [heq, lintegral_prod]
    · simp_rw [Measure.volumeIoiPow]
      have hinner : ∀ ω : Sphere2,
          (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r.1 ^ 2)) * H ω.1
            ∂(Measure.comap Subtype.val volume).withDensity (fun r => ENNReal.ofReal (r.1 ^ 2))) =
          H ω.1 * C := by
        intro ω
        rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * H ω.1))]
        have hrew : ∀ r ∈ Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.exp (-r ^ 2)) * H ω.1) =
            H ω.1 * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
          intro r _
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
        rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
          lintegral_const_mul _ (by fun_prop : Measurable fun r : ℝ =>
            ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)))]
      simp_rw [hinner]
      rw [lintegral_mul_const' _ _ hCtop]
    · exact ((by fun_prop : Measurable fun p : Sphere2 × Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-p.2.1 ^ 2))).mul
        (hH.comp (continuous_subtypeVal.measurable.comp measurable_fst))).aemeasurable
  have hWayB : I = (∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi, H (cylSphere u θ)) * C := by
    dsimp only [I]
    let eFin : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))).trans
        (MeasurableEquiv.prodComm)
    have heFin_mp : MeasurePreserving eFin volume volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
      have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
        volume_preserving_finTwoArrow ℝ
      have h3 : MeasurePreserving
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
          (volume.prod volume) (volume.prod volume) :=
        (MeasurePreserving.id volume).prod h2
      have h4 : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ × ℝ))
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have h1' : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
          volume (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using h1
      have hcomp := h4.comp (h3.comp h1')
      simpa only [eFin, MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using hcomp
    let e3 : Vec3 ≃ᵐ (ℝ × ℝ) × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans eFin
    have he3_mp : MeasurePreserving e3 volume volume :=
      heFin_mp.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    let mkV : (ℝ × ℝ) × ℝ → Vec3 := fun p => WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
    have hmkV_cont : Continuous mkV := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp <;> fun_prop
    have hmkV_inv : ∀ x : Vec3, mkV (e3 x) = x := by
      intro x; ext i; fin_cases i <;> rfl
    have hcyl1 : (∫⁻ x : Vec3, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) * H ((‖x‖)⁻¹ • x)) =
        ∫⁻ p : (ℝ × ℝ) × ℝ,
          ENNReal.ofReal (Real.exp (-‖mkV p‖ ^ 2)) * H ((‖mkV p‖)⁻¹ • mkV p) := by
      rw [← he3_mp.lintegral_comp_emb e3.measurableEmbedding]
      congr 1; ext x; rw [hmkV_inv]
    have hmeas_p : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (-‖mkV p‖ ^ 2)) * H ((‖mkV p‖)⁻¹ • mkV p)) :=
      (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (Real.exp (-‖mkV p‖ ^ 2))).mul
        (hH.comp ((hmkV_cont.measurable.norm.inv).smul hmkV_cont.measurable))
    rw [hcyl1, Measure.volume_eq_prod, lintegral_prod _ hmeas_p.aemeasurable,
      lintegral_lintegral_swap hmeas_p.aemeasurable]
    have hpolar : ∀ z : ℝ,
        (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (Real.exp (-‖mkV (q, z)‖ ^ 2)) * H ((‖mkV (q, z)‖)⁻¹ • mkV (q, z))) =
        ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
            H ((Real.sqrt (ρ ^ 2 + z ^ 2))⁻¹ • mkV (polarCoord.symm (ρ, θ), z)) := by
      intro z
      rw [← lintegral_comp_polarCoord_symm]
      rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
        have hρ0 : 0 ≤ ρ := le_of_lt hρ
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        have hnorm_sq : ‖mkV (polarCoord.symm (ρ, θ), z)‖ ^ 2 = ρ ^ 2 + z ^ 2 := by
          rw [norm_sq_vec3]; simp [mkV, polarCoord_symm_apply]
          have hcs := Real.cos_sq_add_sin_sq θ; nlinarith
        have hnorm : ‖mkV (polarCoord.symm (ρ, θ), z)‖ = Real.sqrt (ρ ^ 2 + z ^ 2) := by
          rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [smul_eq_mul, hnorm_sq, hnorm, ← mul_assoc, ← ENNReal.ofReal_mul hρ0]
      · have hmk : Measurable (fun p : ℝ × ℝ => mkV (polarCoord.symm p, z)) :=
          hmkV_cont.measurable.comp (continuous_polarCoord_symm.measurable.prodMk measurable_const)
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul
          ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-‖mkV (polarCoord.symm p, z)‖ ^ 2))).mul
            (hH.comp ((hmk.norm.inv).smul hmk)))).aemeasurable
    simp_rw [hpolar]
    -- Swap `z` inside `ρ`, then `z` inside `θ`
    have hmeas_zρ : Measurable (fun p : ℝ × ℝ =>
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (p.2 * Real.exp (-(p.2 ^ 2 + p.1 ^ 2))) *
            H ((Real.sqrt (p.2 ^ 2 + p.1 ^ 2))⁻¹ • mkV (polarCoord.symm (p.2, θ), p.1))) := by
      refine Measurable.lintegral_prod_right ?_
      have hmk : Measurable (fun q : (ℝ × ℝ) × ℝ => mkV (polarCoord.symm (q.1.2, q.2), q.1.1)) :=
        hmkV_cont.measurable.comp
          ((continuous_polarCoord_symm.measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_fst.comp measurable_fst))
      exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (q.1.2 * Real.exp (-(q.1.2 ^ 2 + q.1.1 ^ 2)))).mul
        (hH.comp ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
          (Real.sqrt (q.1.2 ^ 2 + q.1.1 ^ 2))⁻¹).smul hmk))
    rw [lintegral_lintegral_swap hmeas_zρ.aemeasurable]
    have hswap_θ : ∀ ρ ∈ Ioi (0 : ℝ),
        (∫⁻ z : ℝ, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + z ^ 2))) *
            H ((Real.sqrt (ρ ^ 2 + z ^ 2))⁻¹ • mkV (polarCoord.symm (ρ, θ), z))) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * H (cylSphere t θ) := by
      intro ρ hρ
      have hρpos : 0 < ρ := hρ
      rw [lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        let φ : ℝ → ℝ := fun t => ρ * t / Real.sqrt (1 - t ^ 2)
        have himg : φ '' Ioo (-1 : ℝ) 1 = Set.univ := by
          ext z; simp only [mem_image, mem_Ioo, mem_univ, iff_true]
          set t := z / Real.sqrt (ρ ^ 2 + z ^ 2)
          have hden : 0 < Real.sqrt (ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have h1mt2 : 1 - t ^ 2 = ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by
            dsimp [t]; rw [div_pow, Real.sq_sqrt (by positivity)]
            have hne : ρ ^ 2 + z ^ 2 ≠ 0 := by positivity
            field_simp; ring
          have ht1 : -1 < t ∧ t < 1 := by
            have ht2 : t ^ 2 < 1 := by
              have hpos : 0 < ρ ^ 2 / (ρ ^ 2 + z ^ 2) := by positivity
              linarith [h1mt2]
            exact abs_lt.mp (by nlinarith [sq_abs t, abs_nonneg t])
          refine ⟨t, ht1, ?_⟩
          dsimp [φ]
          rw [h1mt2, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
          dsimp [t]
          have hne : Real.sqrt (ρ ^ 2 + z ^ 2) ≠ 0 := ne_of_gt hden
          field_simp
        have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
            HasDerivWithinAt φ (ρ * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) (Ioo (-1) 1) t := by
          intro t ht
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
          have hd_num : HasDerivAt (fun s : ℝ => ρ * s) ρ t := by
            simpa using (hasDerivAt_id t).const_mul ρ
          have hd_in : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
            have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
            convert hp.const_sub (1 : ℝ) using 1; ring
          have hd_den : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2))
              (-t / Real.sqrt (1 - t ^ 2)) t := by
            have hpow_d := hd_in.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt h1mt2))
            have heq_f : (fun s : ℝ => Real.sqrt (1 - s ^ 2)) = fun s => (1 - s ^ 2) ^ (1 / 2 : ℝ) := by
              ext s; exact Real.sqrt_eq_rpow _
            rw [heq_f]
            convert hpow_d using 1
            rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
              Real.rpow_neg (le_of_lt h1mt2), ← Real.sqrt_eq_rpow]
            field_simp
          have hq := hd_num.div hd_den hsqrt_ne
          have hpow : (1 - t ^ 2) ^ (-(3 : ℝ) / 2) =
              (Real.sqrt (1 - t ^ 2) * (1 - t ^ 2))⁻¹ := by
            rw [show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
              Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
              ← Real.sqrt_eq_rpow, Real.rpow_one]
          convert hq.hasDerivWithinAt using 1
          rw [hpow, Real.sq_sqrt (le_of_lt h1mt2)]
          have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
          field_simp
          rw [Real.sq_sqrt (le_of_lt h1mt2)]; ring
        have hinj : InjOn φ (Ioo (-1) 1) := by
          intro t1 ht1 t2 ht2 heq
          have hmono : StrictMonoOn φ (Ioo (-1) 1) :=
            strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
              (fun t ht => (hderiv t ht).continuousWithinAt)
              (fun t ht => by
                rw [interior_Ioo] at ht
                have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
                have hd := (hderiv t ht).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
                rw [hd.deriv]; positivity)
          exact hmono.injOn ht1 ht2 heq
        rw [← setLIntegral_univ, ← himg,
          lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hsq : ρ ^ 2 + (φ t) ^ 2 = ρ ^ 2 / (1 - t ^ 2) := by
          dsimp [φ]; rw [div_pow, Real.sq_sqrt (le_of_lt h1mt2)]
          have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
          field_simp; ring
        have hsqrt_eq : Real.sqrt (ρ ^ 2 + (φ t) ^ 2) = ρ / Real.sqrt (1 - t ^ 2) := by
          rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hρpos)]
        have hvec : (Real.sqrt (ρ ^ 2 + (φ t) ^ 2))⁻¹ • mkV (polarCoord.symm (ρ, θ), φ t) =
            cylSphere t θ := by
          rw [hsqrt_eq]
          ext i
          have hneρ : ρ ≠ 0 := ne_of_gt hρpos
          have hnesq : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mt2)
          fin_cases i
          · simp [mkV, cylSphere, polarCoord_symm_apply]; field_simp
          · simp [mkV, cylSphere, polarCoord_symm_apply]; field_simp
          · simp [mkV, cylSphere, φ]; field_simp
        rw [hvec, hsq, abs_of_pos (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
      · have hmk : Measurable (fun p : ℝ × ℝ => mkV (polarCoord.symm (ρ, p.2), p.1)) :=
          hmkV_cont.measurable.comp
            ((continuous_polarCoord_symm.measurable.comp
              (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
          ENNReal.ofReal (ρ * Real.exp (-(ρ ^ 2 + p.1 ^ 2)))).mul
          (hH.comp ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            (Real.sqrt (ρ ^ 2 + p.1 ^ 2))⁻¹).smul hmk))).aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi hswap_θ]
    -- Swap `ρ` inside `θ`, then `ρ` inside `t`, then swap `θ` and `t`
    have hmeas_ρθ : Measurable (fun p : ℝ × ℝ =>
        ∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (p.1 ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(p.1 ^ 2 / (1 - t ^ 2)))) * H (cylSphere t p.2)) := by
      refine Measurable.lintegral_prod_right ?_
      exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (q.1.1 ^ 2 * (1 - q.2 ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-(q.1.1 ^ 2 / (1 - q.2 ^ 2))))).mul
        (hH.comp (measurable_cylSphere.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    rw [lintegral_lintegral_swap hmeas_ρθ.aemeasurable]
    have hinner_θ : ∀ θ : ℝ,
        (∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * H (cylSphere t θ)) =
        (∫⁻ t in Ioo (-1 : ℝ) 1, H (cylSphere t θ)) * C := by
      intro θ
      rw [lintegral_lintegral_swap]
      · have hsub_r : ∀ t ∈ Ioo (-1 : ℝ) 1,
            (∫⁻ ρ in Ioi (0 : ℝ),
              ENNReal.ofReal (ρ ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-(ρ ^ 2 / (1 - t ^ 2)))) * H (cylSphere t θ)) =
            H (cylSphere t θ) * C := by
          intro t ht
          have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          set c := Real.sqrt (1 - t ^ 2)
          have hc : 0 < c := Real.sqrt_pos.mpr h1mt2
          have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt2)
          have himg : (fun r : ℝ => c * r) '' Ioi (0 : ℝ) = Ioi 0 := by
            ext ρ; simp only [mem_image, mem_Ioi]
            constructor
            · rintro ⟨r, hr, rfl⟩; positivity
            · intro hρ; exact ⟨ρ / c, by positivity, mul_div_cancel₀ ρ (ne_of_gt hc)⟩
          have hderiv : ∀ r ∈ Ioi (0 : ℝ),
              HasDerivWithinAt (fun r : ℝ => c * r) c (Ioi 0) r := fun r _ => by
            simpa using ((hasDerivAt_id' r).const_mul c).hasDerivWithinAt
          have hinj : InjOn (fun r : ℝ => c * r) (Ioi 0) :=
            (mul_right_injective₀ (ne_of_gt hc)).injOn
          rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
          have hsimp : ∀ r ∈ Ioi (0 : ℝ),
              ENNReal.ofReal |c| *
                (ENNReal.ofReal ((c * r) ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-((c * r) ^ 2 / (1 - t ^ 2)))) * H (cylSphere t θ)) =
              H (cylSphere t θ) * ENNReal.ofReal (r ^ 2 * Real.exp (-r ^ 2)) := by
            intro r _
            rw [abs_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), mul_comm _ (H (cylSphere t θ))]
            congr 2
            have hpow : c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2)) = 1 := by
              rw [hc2, show (-(3 : ℝ) / 2) = -(1 / 2 + 1) by norm_num,
                Real.rpow_neg (le_of_lt h1mt2), Real.rpow_add h1mt2,
                ← Real.sqrt_eq_rpow, Real.rpow_one]
              change c * ((1 - t ^ 2) * (c * (1 - t ^ 2))⁻¹) = 1
              have hne : 1 - t ^ 2 ≠ 0 := ne_of_gt h1mt2
              have hcn : c ≠ 0 := ne_of_gt hc
              field_simp
            have hexp : (c * r) ^ 2 / (1 - t ^ 2) = r ^ 2 := by
              rw [mul_pow, hc2, mul_div_cancel_left₀ _ (ne_of_gt h1mt2)]
            rw [hexp, mul_pow]
            calc c * (c ^ 2 * r ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2))
                = (c * (c ^ 2 * (1 - t ^ 2) ^ (-(3 : ℝ) / 2))) * (r ^ 2 * Real.exp (-r ^ 2)) := by ring
              _ = r ^ 2 * Real.exp (-r ^ 2) := by rw [hpow, one_mul]
          rw [setLIntegral_congr_fun measurableSet_Ioi hsimp,
            lintegral_const_mul _ (by fun_prop)]
        rw [setLIntegral_congr_fun measurableSet_Ioo hsub_r,
          lintegral_mul_const' _ _ hCtop]
      · exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 ^ 2 * (1 - p.2 ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-(p.1 ^ 2 / (1 - p.2 ^ 2))))).mul
          (hH.comp (measurable_cylSphere.comp (measurable_snd.prodMk measurable_const)))).aemeasurable
    simp_rw [hinner_θ]
    rw [lintegral_mul_const' _ _ hCtop, lintegral_lintegral_swap]
    exact (hH.comp (measurable_cylSphere.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
  have hbase := (ENNReal.mul_left_inj hC0 hCtop).mp (hWayA.symm.trans hWayB)
  rw [hbase]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  -- Periodic shift from `Ioo (-π) π` to `Ioc 0 (2π)`
  have hper : ∀ θ, H (cylSphere u (θ + 2 * Real.pi)) = H (cylSphere u θ) := fun θ => by
    congr 1; ext i; fin_cases i <;> simp [cylSphere, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsplit1 : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc (le_of_lt hpi_pos) (by linarith)).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hshift_piece :
      (∫⁻ θ in Ioc Real.pi (2 * Real.pi), H (cylSphere u θ)) =
        ∫⁻ θ in Ioc (-Real.pi) 0, H (cylSphere u θ) := by
    have himg : (fun θ : ℝ => θ + 2 * Real.pi) '' Ioc (-Real.pi) 0 = Ioc Real.pi (2 * Real.pi) := by
      ext x; simp only [mem_image, mem_Ioc]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨h1, h2⟩; exact ⟨x - 2 * Real.pi, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ x ∈ Ioc (-Real.pi) (0 : ℝ),
        HasDerivWithinAt (fun θ : ℝ => θ + 2 * Real.pi) 1 (Ioc (-Real.pi) 0) x := fun x _ =>
      ((hasDerivAt_id' x).add_const (2 * Real.pi)).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
      hderiv (add_left_injective (2 * Real.pi)).injOn]
    simp [hper]
  have hsplit2 : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (le_of_lt hpi_pos)).symm
  have hdisj2 : Disjoint (Ioc (-Real.pi) 0) (Ioc 0 Real.pi) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  symm
  rw [hsplit1, lintegral_union measurableSet_Ioc hdisj1, hshift_piece, add_comm,
    ← lintegral_union measurableSet_Ioc hdisj2, ← hsplit2,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Cylindrical disintegration of `sphereArea` centered at an arbitrary pole `ω : Sphere2`. -/
lemma sphereArea_around (ω : Sphere2) (H : Vec3 → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ η : Sphere2, H η.1 ∂sphereArea) =
      ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          H (Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1) := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  set e1 : Vec3 := orthoE1 ω.1
  set e2 : Vec3 := orthoE2 ω.1
  have he1 : ‖e1‖ = 1 := orthoE1_norm hω
  have he2 : ‖e2‖ = 1 := orthoE2_norm hω
  have h10 : inner ℝ e1 ω.1 = 0 := orthoE1_inner_eq_zero hω
  have h20 : inner ℝ e2 ω.1 = 0 := orthoE2_inner_ω_eq_zero
  have h21 : inner ℝ e2 e1 = 0 := orthoE2_inner_e1_eq_zero
  have h01 : inner ℝ ω.1 e1 = 0 := by rw [real_inner_comm]; exact h10
  have h02 : inner ℝ ω.1 e2 = 0 := by rw [real_inner_comm]; exact h20
  have h12 : inner ℝ e1 e2 = 0 := by rw [real_inner_comm]; exact h21
  let vecs : Fin 3 → Vec3 := ![e1, e2, ω.1]
  have horth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vecs, hω, he1, he2, h10, h20, h21, h01, h02, h12]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp [Vec3]
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      have hspan : Submodule.span ℝ (Set.range vecs) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, hcard])
      rw [hspan, Submodule.top_orthogonal_eq_bot])
  let R : Vec3 ≃ₗᵢ[ℝ] Vec3 := b.repr.symm
  let fR : Sphere2 → Sphere2 := fun η => ⟨R η.1, by simp [Sphere2]⟩
  have hmp := sphereArea_isometry_invariant R
  have hemb : MeasurableEmbedding fR :=
    (Homeomorph.mk
      ⟨fR, fun η => ⟨R.symm η.1, by simp [Sphere2]⟩,
        fun η => by ext; simp [fR], fun η => by ext; simp [fR]⟩
      ((R.continuous.comp continuous_subtypeVal).subtype_mk (fun η => by simp [Sphere2]))
      ((R.symm.continuous.comp continuous_subtypeVal).subtype_mk (fun η => by simp [Sphere2]))).measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb]
  change (∫⁻ η : Sphere2, H (R η.1) ∂sphereArea) = _
  rw [sphereArea_cylindrical (fun x => H (R x)) (hH.comp R.continuous.measurable)]
  have hR_cyl : ∀ u θ : ℝ, R (cylSphere u θ) = Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1 := by
    intro u θ
    have hcyl_eq : cylSphere u θ =
        (Real.sqrt (1 - u ^ 2) * Real.cos θ) • b.repr (b 0) +
        (Real.sqrt (1 - u ^ 2) * Real.sin θ) • b.repr (b 1) +
        u • b.repr (b 2) := by
      ext i
      have h0 : b.repr (b 0) = stdBasis 0 := by
        ext j; rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]; fin_cases j <;> simp [stdBasis_apply]
      have h1 : b.repr (b 1) = stdBasis 1 := by
        ext j; rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]; fin_cases j <;> simp [stdBasis_apply]
      have h2 : b.repr (b 2) = stdBasis 2 := by
        ext j; rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]; fin_cases j <;> simp [stdBasis_apply]
      rw [h0, h1, h2]
      fin_cases i <;> simp [cylSphere, stdBasis_apply]
    rw [hcyl_eq]
    simp only [R, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have hb0 : b 0 = e1 := by simp [b, vecs]
    have hb1 : b 1 = e2 := by simp [b, vecs]
    have hb2 : b 2 = ω.1 := by simp [b, vecs]
    rw [hb0, hb1, hb2]
    unfold orthoDir
    rw [smul_add, smul_smul, smul_smul]
  simp_rw [hR_cyl]

/-- Clamped rotation from `orthoDir ω θ` toward `ω`: always lies in `Sphere2`, continuous in `u`,
and equals `⟨orthoDir ω θ, ...⟩` at `u = 0`. -/
noncomputable def rotSphere (ω : Sphere2) (θ u : ℝ) : Sphere2 :=
  let u' := max (-1) (min 1 u)
  ⟨Real.sqrt (1 - u' ^ 2) • orthoDir ω θ + u' • ω.1, by
    have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
    have he : ‖orthoDir ω θ‖ = 1 := orthoDir_norm ω θ
    have horth : inner ℝ (orthoDir ω θ) ω.1 = 0 := orthoDir_inner_eq_zero ω θ
    have hu'1 : -1 ≤ u' := le_max_left _ _
    have hu'2 : u' ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h1mu : 0 ≤ 1 - u' ^ 2 := by nlinarith
    have hsq : ‖Real.sqrt (1 - u' ^ 2) • orthoDir ω θ + u' • ω.1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he, hω, mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h1mu,
        inner_smul_left, inner_smul_right, horth]
      ring
    simp only [Sphere2, Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (Real.sqrt (1 - u' ^ 2) • orthoDir ω θ + u' • ω.1)]⟩

/-- Symmetry of the `SO(3)`-invariant orthonormal-frame measure on `{(ω, e) ∈ 𝕊² × 𝕊² : ω ⊥ e}`:
swapping `ω` and `e = orthoDir ω θ` preserves the double integral `dθ dω`. -/
theorem sphere_ortho_swap (F : Vec3 → Vec3 → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F ω.1 (orthoDir ω θ)) ∂sphereArea) =
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F (orthoDir ω θ) ω.1) ∂sphereArea) := by
  have : IsFiniteMeasure sphereArea := ⟨by rw [sphereArea_univ_eq]; exact ENNReal.ofReal_lt_top⟩
  let νθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure νθ := ⟨by
    simp only [νθ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let φ : Sphere2 × ℝ → Sphere2 × Sphere2 :=
    fun p => (p.1, ⟨orthoDir p.1 p.2, by simp [Sphere2, orthoDir_norm]⟩)
  have hφ_meas : Measurable φ :=
    measurable_fst.prodMk (measurable_orthoDir.subtype_mk)
  let μ : Measure (Sphere2 × Sphere2) := (sphereArea.prod νθ).map φ
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (sphereArea.prod νθ) φ
  have : IsFiniteMeasure (μ.map Prod.swap) := Measure.isFiniteMeasure_map μ Prod.swap
  -- Helper: two continuous functions with equal integrals on `(-ε, ε)` agree at `0`
  have eq_at_zero_of_integral_Ioo_eq : ∀ (Φ Ψ : ℝ → ℝ),
      Continuous Φ → Continuous Ψ →
      (∀ ε ∈ Ioo (0 : ℝ) 1, (∫ u in Ioo (-ε) ε, Φ u) = ∫ u in Ioo (-ε) ε, Ψ u) →
      Φ 0 = Ψ 0 := by
    intro Φ Ψ hΦ hΨ heq
    by_contra hne
    wlog hlt : Ψ 0 < Φ 0 generalizing Φ Ψ
    · exact this Ψ Φ hΨ hΦ (fun ε hε => (heq ε hε).symm) (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) hne)
    set δ := (Φ 0 - Ψ 0) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcont : ContinuousAt (fun u => Φ u - Ψ u) 0 := (hΦ.sub hΨ).continuousAt
    have hev : ∀ᶠ u in nhds (0 : ℝ), δ < Φ u - Ψ u :=
      hcont.eventually (lt_mem_nhds (by dsimp [δ]; linarith))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev
    set ε := min (r / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hΦ_int : IntegrableOn Φ (Ioo (-ε) ε) volume :=
      hΦ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hΨ_int : IntegrableOn Ψ (Ioo (-ε) ε) volume :=
      hΨ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsub_zero : (∫ u in Ioo (-ε) ε, (Φ u - Ψ u)) = 0 := by
      rw [integral_sub hΦ_int hΨ_int, heq ε ⟨hε0, hε1⟩, sub_self]
    have hpos : 0 < ∫ u in Ioo (-ε) ε, (Φ u - Ψ u) := by
      have hconst_int : IntegrableOn (fun _ : ℝ => δ) (Ioo (-ε) ε) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      have hle : (∫ _ in Ioo (-ε) ε, δ) ≤ ∫ u in Ioo (-ε) ε, (Φ u - Ψ u) := by
        refine setIntegral_mono_on hconst_int (hΦ_int.sub hΨ_int) measurableSet_Ioo fun u hu => ?_
        have hdist : dist u 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          have hεr : ε ≤ r / 2 := min_le_left _ _
          constructor <;> linarith [hu.1, hu.2]
        exact le_of_lt (hr_sub hdist)
      have hval : (∫ _ in Ioo (-ε) ε, δ) = (2 * ε) * δ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          show ε - -ε = 2 * ε by ring, ENNReal.toReal_ofReal (by positivity)]
      linarith [mul_pos (by positivity : 0 < 2 * ε) hδ]
    linarith
  -- Step 1: prove `∫ p, f p.1 * g p.2 ∂μ = ∫ p, f p.1 * g p.2 ∂(μ.map Prod.swap)` for `f, g ≥ 0`
  have hnonneg_symm : ∀ (f g : Sphere2 →ᵇ ℝ),
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫ p : Sphere2 × Sphere2, f p.1 * g p.2 ∂μ) =
        ∫ p : Sphere2 × Sphere2, f p.1 * g p.2 ∂(μ.map Prod.swap) := by
    intro f g hf0 hg0
    let Φ : (Sphere2 →ᵇ ℝ) → (Sphere2 →ᵇ ℝ) → ℝ → ℝ := fun a b u =>
      ∫ p : Sphere2 × ℝ, a p.1 * b (rotSphere p.1 p.2 u) ∂(sphereArea.prod νθ)
    have hrot_meas : ∀ u : ℝ, Measurable (fun p : Sphere2 × ℝ => rotSphere p.1 p.2 u) := fun u => by
      unfold rotSphere
      refine Measurable.subtype_mk ?_
      exact ((measurable_const : Measurable fun _ : Sphere2 × ℝ =>
          Real.sqrt (1 - (max (-1 : ℝ) (min 1 u)) ^ 2)).smul measurable_orthoDir).add
        ((measurable_const : Measurable fun _ : Sphere2 × ℝ =>
          max (-1 : ℝ) (min 1 u)).smul (continuous_subtypeVal.measurable.comp measurable_fst))
    have hrot_cont : ∀ p : Sphere2 × ℝ, Continuous (fun u : ℝ => rotSphere p.1 p.2 u) := fun p => by
      unfold rotSphere
      refine Continuous.subtype_mk ?_ _
      have hu' : Continuous (fun u : ℝ => max (-1 : ℝ) (min 1 u)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((Real.continuous_sqrt.comp (continuous_const.sub (hu'.pow 2))).smul continuous_const).add
        (hu'.smul continuous_const)
    have hΦ_cont : ∀ (a b : Sphere2 →ᵇ ℝ), Continuous (Φ a b) := fun a b => by
      refine continuous_of_dominated
        (bound := fun _ : Sphere2 × ℝ => ‖a‖ * ‖b‖) ?_ ?_ ?_ ?_
      · intro u
        exact ((a.continuous.measurable.comp measurable_fst).mul
          (b.continuous.measurable.comp (hrot_meas u))).aestronglyMeasurable
      · intro u
        refine Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (a.norm_coe_le_norm p.1) (b.norm_coe_le_norm _)
          (abs_nonneg _) (norm_nonneg a)
      · exact integrable_const _
      · refine Eventually.of_forall fun p => ?_
        exact continuous_const.mul (b.continuous.comp (hrot_cont p))
    have hΦ_nonneg : ∀ (a b : Sphere2 →ᵇ ℝ), (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
        ∀ u : ℝ, 0 ≤ Φ a b u := fun a b ha0 hb0 u =>
      integral_nonneg fun p => mul_nonneg (ha0 p.1) (hb0 _)
    have hΦ_Ioo : ∀ (a b : Sphere2 →ᵇ ℝ), (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
        ∀ ε ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (∫ u in Ioo (-ε) ε, Φ a b u) =
            ∫⁻ ω : Sphere2, ∫⁻ η : Sphere2,
              (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (a ω * b η)) (inner ℝ ω.1 η.1)
                ∂sphereArea ∂sphereArea := by
      intro a b ha0 hb0 ε hε
      have hΦ_int : IntegrableOn (Φ a b) (Ioo (-ε) ε) volume :=
        (hΦ_cont a b).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [ofReal_integral_eq_lintegral_ofReal hΦ_int
        (Eventually.of_forall fun u => hΦ_nonneg a b ha0 hb0 u)]
      have hΦ_en : ∀ u : ℝ, ENNReal.ofReal (Φ a b u) =
          ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (a ω * b (rotSphere ω θ u))) ∂sphereArea := by
        intro u
        have hint : Integrable (fun p : Sphere2 × ℝ => a p.1 * b (rotSphere p.1 p.2 u))
            (sphereArea.prod νθ) := by
          refine Integrable.mono' (integrable_const (‖a‖ * ‖b‖)) ?_ (Eventually.of_forall fun p => ?_)
          · exact ((a.continuous.measurable.comp measurable_fst).mul
              (b.continuous.measurable.comp (hrot_meas u))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (a.norm_coe_le_norm p.1) (b.norm_coe_le_norm _)
              (abs_nonneg _) (norm_nonneg a)
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun p => mul_nonneg (ha0 p.1) (hb0 _))]
        rw [lintegral_prod (f := fun p : Sphere2 × ℝ => ENNReal.ofReal (a p.1 * b (rotSphere p.1 p.2 u)))
          (((a.continuous.measurable.comp measurable_fst).mul
            (b.continuous.measurable.comp (hrot_meas u))).ennreal_ofReal).aemeasurable]
      simp_rw [hΦ_en]
      have hmeas_uω : Measurable (fun q : ℝ × Sphere2 =>
          ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (a q.2 * b (rotSphere q.2 θ q.1))) := by
        refine Measurable.lintegral_prod_right ?_
        have hrot3 : Measurable (fun r : (ℝ × Sphere2) × ℝ => rotSphere r.1.2 r.2 r.1.1) := by
          unfold rotSphere
          refine Measurable.subtype_mk ?_
          have hu' : Measurable (fun r : (ℝ × Sphere2) × ℝ => max (-1 : ℝ) (min 1 r.1.1)) :=
            measurable_const.max (measurable_const.min (measurable_fst.comp measurable_fst))
          exact ((Real.continuous_sqrt.measurable.comp (measurable_const.sub (hu'.pow_const 2))).smul
            (measurable_orthoDir.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).add
            (hu'.smul (continuous_subtypeVal.measurable.comp (measurable_snd.comp measurable_fst)))
        exact ((a.continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
          (b.continuous.measurable.comp hrot3)).ennreal_ofReal
      rw [lintegral_lintegral_swap hmeas_uω.aemeasurable]
      refine lintegral_congr fun ω => ?_
      -- Extend `b : Sphere2 →ᵇ ℝ` measurably to `Vec3`
      let bExt : Vec3 → ℝ := fun x =>
        if hx : x = 0 then 0 else
          b ⟨(‖x‖)⁻¹ • x, by
            simp only [Sphere2, Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩
      have hbExt_meas : Measurable bExt := by
        have hnorm_vec : Measurable (fun x : Vec3 => (‖x‖)⁻¹ • x) :=
          (measurable_norm.inv).smul measurable_id
        have hsub : MeasurableSet ({(0 : Vec3)} : Set Vec3) := measurableSet_singleton 0
        have hbExt_eq : bExt = ({(0 : Vec3)}ᶜ : Set Vec3).indicator (fun x =>
            b ⟨if hx : x = 0 then ω.1 else (‖x‖)⁻¹ • x, by
              by_cases hx : x = 0
              · simp [hx, Sphere2]
              · simp only [hx, ↓reduceDIte, Sphere2, Metric.mem_sphere, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
                exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩) := by
          ext x
          by_cases hx : x = 0 <;> simp [bExt, hx]
        rw [hbExt_eq]
        refine Measurable.indicator ?_ hsub.compl
        refine b.continuous.measurable.comp (Measurable.subtype_mk ?_)
        exact Measurable.ite hsub measurable_const hnorm_vec
      have hbExt_sphere : ∀ η : Sphere2, bExt η.1 = b η := fun η => by
        have hne : η.1 ≠ 0 := by
          intro h0; have h1 : ‖η.1‖ = 1 := by simp [Sphere2]
          rw [h0, norm_zero] at h1; norm_num at h1
        have h1 : ‖η.1‖ = 1 := by simp [Sphere2]
        simp [bExt, hne, h1]
      let H : Vec3 → ℝ≥0∞ := fun x =>
        (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (a ω * bExt x)) (inner ℝ ω.1 x)
      have hH_meas : Measurable H := by
        refine Measurable.indicator ?_
          (measurableSet_Ioo.preimage (continuous_inner.measurable.comp (measurable_const.prodMk measurable_id)))
        exact (measurable_const.mul hbExt_meas).ennreal_ofReal
      have hLHS_eq : (∫⁻ η : Sphere2,
            (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (a ω * b η)) (inner ℝ ω.1 η.1)
              ∂sphereArea) =
          ∫⁻ η : Sphere2, H η.1 ∂sphereArea := by
        refine lintegral_congr fun η => ?_
        dsimp only [H]; rw [hbExt_sphere]
      rw [hLHS_eq, sphereArea_around ω H hH_meas]
      -- Simplify `H (√(1-u²) • orthoDir ω θ + u • ω.1)` for `u ∈ (-1, 1)`
      have hsub_Ioo : Ioo (-ε) ε ⊆ Ioo (-1 : ℝ) 1 :=
        Ioo_subset_Ioo (by linarith [hε.2]) (le_of_lt hε.2)
      have hinner_eval : ∀ u ∈ Ioo (-1 : ℝ) 1,
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            H (Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1)) =
          (Ioo (-ε) ε).indicator
            (fun u => ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (a ω * b (rotSphere ω θ u))) u := by
        intro u hu
        have hu' : max (-1 : ℝ) (min 1 u) = u := by
          rw [min_eq_right (le_of_lt hu.2), max_eq_right (le_of_lt hu.1)]
        have hdot : ∀ θ : ℝ, inner ℝ ω.1 (Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1) = u := by
          intro θ
          have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
          have horth : inner ℝ ω.1 (orthoDir ω θ) = 0 := by
            rw [real_inner_comm]; exact orthoDir_inner_eq_zero ω θ
          rw [inner_add_right, inner_smul_right, inner_smul_right, horth,
            real_inner_self_eq_norm_sq, hω]
          ring
        have hpt : ∀ θ : ℝ,
            Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1 = (rotSphere ω θ u).1 := by
          intro θ; simp [rotSphere, hu']
        by_cases hmem : u ∈ Ioo (-ε) ε
        · simp only [Set.indicator_of_mem hmem]
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
          dsimp only [H]
          rw [hdot θ, Set.indicator_of_mem hmem, hpt θ, hbExt_sphere]
        · simp only [Set.indicator_of_notMem hmem]
          have hzero : ∀ θ : ℝ, H (Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1) = 0 := by
            intro θ; dsimp only [H]; rw [hdot θ, Set.indicator_of_notMem hmem]
          simp [hzero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eval,
        lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub_Ioo]
    have hIoo_eq : ∀ ε ∈ Ioo (0 : ℝ) 1,
        (∫ u in Ioo (-ε) ε, Φ f g u) = ∫ u in Ioo (-ε) ε, Φ g f u := by
      intro ε hε
      have h1 := hΦ_Ioo f g hf0 hg0 ε hε
      have h2 := hΦ_Ioo g f hg0 hf0 ε hε
      have hswap :
          (∫⁻ ω : Sphere2, ∫⁻ η : Sphere2,
            (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (f ω * g η)) (inner ℝ ω.1 η.1)
              ∂sphereArea ∂sphereArea) =
          ∫⁻ ω : Sphere2, ∫⁻ η : Sphere2,
            (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (g ω * f η)) (inner ℝ ω.1 η.1)
              ∂sphereArea ∂sphereArea := by
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun η => lintegral_congr fun ω => ?_
          rw [real_inner_comm, mul_comm]
        · have hmeas_ind : Measurable (fun p : Sphere2 × Sphere2 =>
              (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (f p.1 * g p.2)) (inner ℝ p.1.1 p.2.1)) := by
            have heq_ite : (fun p : Sphere2 × Sphere2 =>
                (Ioo (-ε) ε).indicator (fun _ => ENNReal.ofReal (f p.1 * g p.2)) (inner ℝ p.1.1 p.2.1)) =
                fun p => if inner ℝ p.1.1 p.2.1 ∈ Ioo (-ε) ε then ENNReal.ofReal (f p.1 * g p.2) else 0 := by
              ext p; simp [Set.indicator]
            rw [heq_ite]
            exact Measurable.ite
              (measurableSet_Ioo.preimage
                ((continuous_inner (𝕜 := ℝ)).measurable.comp
                  ((continuous_subtypeVal.measurable.comp measurable_fst).prodMk
                    (continuous_subtypeVal.measurable.comp measurable_snd))))
              (((f.continuous.measurable.comp measurable_fst).mul
                (g.continuous.measurable.comp measurable_snd)).ennreal_ofReal)
              measurable_const
          exact hmeas_ind.aemeasurable
      have heq_en : ENNReal.ofReal (∫ u in Ioo (-ε) ε, Φ f g u) =
          ENNReal.ofReal (∫ u in Ioo (-ε) ε, Φ g f u) := by
        rw [h1, hswap, ← h2]
      have hnn1 : 0 ≤ ∫ u in Ioo (-ε) ε, Φ f g u :=
        setIntegral_nonneg measurableSet_Ioo fun u _ => hΦ_nonneg f g hf0 hg0 u
      have hnn2 : 0 ≤ ∫ u in Ioo (-ε) ε, Φ g f u :=
        setIntegral_nonneg measurableSet_Ioo fun u _ => hΦ_nonneg g f hg0 hf0 u
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq_en
    have h0 := eq_at_zero_of_integral_Ioo_eq (Φ f g) (Φ g f) (hΦ_cont f g) (hΦ_cont g f) hIoo_eq
    -- Identify `Φ f g 0 = ∫ p, f p.1 * g p.2 ∂μ` and `Φ g f 0 = ∫ p, f p.1 * g p.2 ∂(μ.map Prod.swap)`
    have hrot0 : ∀ p : Sphere2 × ℝ, rotSphere p.1 p.2 0 = (φ p).2 := fun p => by
      ext i; simp [rotSphere, φ]
    have hfg_aesm : AEStronglyMeasurable (fun p : Sphere2 × Sphere2 => f p.1 * g p.2) μ :=
      ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).aestronglyMeasurable
    have hfg_aesm' : AEStronglyMeasurable (fun p : Sphere2 × Sphere2 => f p.1 * g p.2) (μ.map Prod.swap) :=
      ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).aestronglyMeasurable
    have hLHS : (∫ p : Sphere2 × Sphere2, f p.1 * g p.2 ∂μ) = Φ f g 0 := by
      rw [integral_map hφ_meas.aemeasurable hfg_aesm]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [φ, hrot0]
    have hRHS : (∫ p : Sphere2 × Sphere2, f p.1 * g p.2 ∂(μ.map Prod.swap)) = Φ g f 0 := by
      rw [integral_map measurable_swap.aemeasurable hfg_aesm']
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [integral_map (f := fun x : Sphere2 × Sphere2 => f x.2 * g x.1) hφ_meas.aemeasurable
          (((f.continuous.comp continuous_snd).mul (g.continuous.comp continuous_fst)).aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [φ, hrot0, mul_comm]
    rw [hLHS, hRHS, h0]
  -- Step 2: extend to arbitrary bounded continuous `f, g : Sphere2 →ᵇ ℝ` by shifting
  have hμ_symm : μ = μ.map Prod.swap := by
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
    let cA : Sphere2 →ᵇ ℝ := BoundedContinuousFunction.const Sphere2 ‖f‖
    let cB : Sphere2 →ᵇ ℝ := BoundedContinuousFunction.const Sphere2 ‖g‖
    let f' : Sphere2 →ᵇ ℝ := f + cA
    let g' : Sphere2 →ᵇ ℝ := g + cB
    have hf'0 : ∀ x, 0 ≤ f' x := fun x => by
      change 0 ≤ f x + ‖f‖
      have hle : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      linarith [neg_abs_le (f x)]
    have hg'0 : ∀ x, 0 ≤ g' x := fun x => by
      change 0 ≤ g x + ‖g‖
      have hle : |g x| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
      linarith [neg_abs_le (g x)]
    have hcA0 : ∀ x, 0 ≤ cA x := fun _ => norm_nonneg f
    have hcB0 : ∀ x, 0 ≤ cB x := fun _ => norm_nonneg g
    have h1 := hnonneg_symm f' g' hf'0 hg'0
    have h2 := hnonneg_symm f' cB hf'0 hcB0
    have h3 := hnonneg_symm cA g' hcA0 hg'0
    have h4 := hnonneg_symm cA cB hcA0 hcB0
    have hint : ∀ (ν : Measure (Sphere2 × Sphere2)) [IsFiniteMeasure ν] (a b : Sphere2 →ᵇ ℝ),
        Integrable (fun p : Sphere2 × Sphere2 => a p.1 * b p.2) ν := fun ν _ a b => by
      refine Integrable.mono' (integrable_const (‖a‖ * ‖b‖))
        (((a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (a.norm_coe_le_norm p.1) (b.norm_coe_le_norm p.2) (abs_nonneg _) (norm_nonneg a)
    have hdecomp : ∀ (ν : Measure (Sphere2 × Sphere2)) [IsFiniteMeasure ν],
        (∫ p : Sphere2 × Sphere2, f p.1 * g p.2 ∂ν) =
          (∫ p, f' p.1 * g' p.2 ∂ν) - (∫ p, f' p.1 * cB p.2 ∂ν) -
          (∫ p, cA p.1 * g' p.2 ∂ν) + (∫ p, cA p.1 * cB p.2 ∂ν) := by
      intro ν _
      have heq : (fun p : Sphere2 × Sphere2 => f p.1 * g p.2) =
          fun p => ((f' p.1 * g' p.2 - f' p.1 * cB p.2) - cA p.1 * g' p.2) + cA p.1 * cB p.2 := by
        ext p; simp only [f', g', cA, cB,
          FunLike.coe_add, BoundedContinuousFunction.const_apply, Pi.add_apply]; ring
      rw [heq]
      have ha1 : Integrable (fun p : Sphere2 × Sphere2 => f' p.1 * g' p.2 - f' p.1 * cB p.2) ν :=
        (hint ν f' g').sub (hint ν f' cB)
      have ha2 : Integrable (fun p : Sphere2 × Sphere2 => (f' p.1 * g' p.2 - f' p.1 * cB p.2) - cA p.1 * g' p.2) ν :=
        ha1.sub (hint ν cA g')
      rw [integral_add ha2 (hint ν cA cB), integral_sub ha1 (hint ν cA g'),
        integral_sub (hint ν f' g') (hint ν f' cB)]
    rw [hdecomp μ, hdecomp (μ.map Prod.swap), h1, h2, h3, h4]
  -- Conclude `sphere_ortho_swap` from `hμ_symm`
  have hstep := congrArg (fun ν => ∫⁻ p : Sphere2 × Sphere2, F p.1.1 p.2.1 ∂ν) hμ_symm
  have hF' : Measurable (fun p : Sphere2 × Sphere2 => F p.1.1 p.2.1) :=
    hF.comp ((continuous_subtypeVal.measurable.comp measurable_fst).prodMk
      (continuous_subtypeVal.measurable.comp measurable_snd))
  rw [lintegral_map hF' hφ_meas, lintegral_map hF' measurable_swap] at hstep
  simp only [Prod.fst_swap, Prod.snd_swap] at hstep
  have hF'swap : Measurable (fun p : Sphere2 × Sphere2 => F p.2.1 p.1.1) :=
    hF.comp ((continuous_subtypeVal.measurable.comp measurable_snd).prodMk
      (continuous_subtypeVal.measurable.comp measurable_fst))
  rw [lintegral_map hF'swap hφ_meas] at hstep
  rw [lintegral_prod (f := fun a : Sphere2 × ℝ => F (φ a).1.1 (φ a).2.1) (hF'.comp hφ_meas).aemeasurable,
    lintegral_prod (f := fun a : Sphere2 × ℝ => F (φ a).2.1 (φ a).1.1) (hF'swap.comp hφ_meas).aemeasurable] at hstep
  exact hstep

end BoltzmannRelaxation
