-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_Main

public import GasFollowsEuler.Steps.CitedRegularityAux

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-!
# The gain term gains one derivative

With `z = |v - w| σ` the gain term is a superposition of spherical means,
`Q⁺(g, g)(v) = ∫ dz |z| ∫ dω f_z(v - (|z| / 2) ω)`, where `f_z(x) = g(x + z/2) g(x - z/2)`.
A spherical mean of radius `r` gains one derivative in `L²` with the constant `1 / r`
(`sphMean_diff_sq_le_complex`), which cancels the factor `|z|`. The Cauchy--Schwarz inequality in
`z` with the weight `(1 + |z|)⁴ ≤ (1 + |x + z/2|)⁴ (1 + |x - z/2|)⁴` gives the claim.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

/-- `f_z(x) = g(x + z/2) g(x - z/2)`. -/
private noncomputable def pairFn (g : Vec3 → ℝ) (z x : Vec3) : ℝ :=
  g (x + (1 / 2 : ℝ) • z) * g (x - (1 / 2 : ℝ) • z)

private lemma measurable_pairFn {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun p : Vec3 × Vec3 => pairFn g p.1 p.2) := by
  unfold pairFn
  fun_prop

/-- Polar coordinates with the uniform probability on the sphere. -/
private lemma lintegral_polar (Φ : Vec3 → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ y : Vec3, Φ y = sphereArea univ *
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ 2 * Φ (s • ω.1)) ∂sphereProb := by
  have h := lintegral_div_norm_eq_sphere_radial 0 (fun y => ENNReal.ofReal ‖y‖ * Φ y) (by fun_prop)
  have h0 : ∀ᵐ y : Vec3, y ≠ 0 := by simp [ae_iff]
  have hl : ∫⁻ w : Vec3, ENNReal.ofReal ‖w‖ * Φ w / ENNReal.ofReal ‖(0 : Vec3) - w‖ =
      ∫⁻ y, Φ y := by
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with y hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [zero_sub, norm_neg, mul_comm, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top]
  have harea : (sphereArea : Measure Sphere2) = sphereArea univ • sphereProb := by
    rw [sphereProb, smul_smul, ENNReal.mul_inv_cancel sphereArea_univ_ne_zero
      sphereArea_univ_ne_top, one_smul]
  rw [← hl, h, harea, lintegral_smul_measure, smul_eq_mul]
  congr 1
  · simp
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hω : ‖ω.1‖ = 1 := by simp
  have hs0 : 0 < s := hs
  simp only [zero_add, norm_smul, hω, mul_one, Real.norm_of_nonneg hs0.le]
  rw [← mul_assoc, sq]

/-- Exchange of the directions before and after the collision, at fixed length. -/
private lemma polar_swap (K : Vec3 → Vec3 → ℝ≥0∞)
    (hK : Measurable (fun p : Vec3 × Vec3 => K p.1 p.2)) :
    ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, K y (‖y‖ • σ.1) ∂sphereProb =
      ∫⁻ y : Vec3, ∫⁻ σ : Sphere2, K (‖y‖ • σ.1) y ∂sphereProb := by
  have hm3 : Measurable (fun p : (ℝ × Sphere2) × Sphere2 => K (p.1.1 • p.1.2.1) (p.1.1 • p.2.1)) :=
    hK.comp (f := fun p : (ℝ × Sphere2) × Sphere2 => (p.1.1 • p.1.2.1, p.1.1 • p.2.1)) (by fun_prop)
  have hm4 : Measurable (fun p : (ℝ × Sphere2) × Sphere2 => K (p.1.1 • p.2.1) (p.1.1 • p.1.2.1)) :=
    hK.comp (f := fun p : (ℝ × Sphere2) × Sphere2 => (p.1.1 • p.2.1, p.1.1 • p.1.2.1)) (by fun_prop)
  have hm1 : Measurable (fun p : Vec3 × Sphere2 => K p.1 (‖p.1‖ • p.2.1)) :=
    hK.comp (f := fun p : Vec3 × Sphere2 => (p.1, ‖p.1‖ • p.2.1)) (by fun_prop)
  have hm2 : Measurable (fun p : Vec3 × Sphere2 => K (‖p.1‖ • p.2.1) p.1) :=
    hK.comp (f := fun p : Vec3 × Sphere2 => (‖p.1‖ • p.2.1, p.1)) (by fun_prop)
  have hns : ∀ (ω : Sphere2) (s : ℝ), s ∈ Ioi (0 : ℝ) → ‖s • ω.1‖ = s := by
    intro ω s hs
    have hω : ‖ω.1‖ = 1 := by simp
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg (le_of_lt hs)]
  rw [lintegral_polar _ hm1.lintegral_prod_right', lintegral_polar _ hm2.lintegral_prod_right']
  congr 1
  have e1 : ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ 2 *
        ∫⁻ σ : Sphere2, K (s • ω.1) (‖s • ω.1‖ • σ.1) ∂sphereProb) ∂sphereProb =
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ 2 *
        ∫⁻ σ : Sphere2, K (s • ω.1) (s • σ.1) ∂sphereProb) ∂sphereProb :=
    lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [hns ω s hs]
  have e2 : ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ 2 *
        ∫⁻ σ : Sphere2, K (‖s • ω.1‖ • σ.1) (s • ω.1) ∂sphereProb) ∂sphereProb =
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s ^ 2 *
        ∫⁻ σ : Sphere2, K (s • σ.1) (s • ω.1) ∂sphereProb) ∂sphereProb :=
    lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [hns ω s hs]
  refine e1.trans (Eq.trans ?_ e2.symm)
  have hi1 := hm3.lintegral_prod_right' (ν := sphereProb)
  have hi2 := hm4.lintegral_prod_right' (ν := sphereProb)
  refine (lintegral_lintegral_swap ?_).trans (Eq.trans ?_ (lintegral_lintegral_swap ?_).symm)
  · exact (Measurable.mul (by fun_prop) (hi1.comp measurable_swap)).aemeasurable
  · refine lintegral_congr fun s => ?_
    have c1 : Measurable (fun ω : Sphere2 => ∫⁻ σ : Sphere2, K (s • ω.1) (s • σ.1) ∂sphereProb) :=
      hi1.comp measurable_prodMk_left
    have c2 : Measurable (fun ω : Sphere2 => ∫⁻ σ : Sphere2, K (s • σ.1) (s • ω.1) ∂sphereProb) :=
      hi2.comp measurable_prodMk_left
    rw [lintegral_const_mul _ c1, lintegral_const_mul _ c2]
    congr 1
    exact lintegral_lintegral_swap
      (hm3.comp (f := fun p : Sphere2 × Sphere2 => ((s, p.1), p.2)) (by fun_prop)).aemeasurable
  · exact (Measurable.mul (by fun_prop) (hi2.comp measurable_swap)).aemeasurable

/-- The gain term as a superposition of spherical means. -/
private lemma QplusENN_eq_sphMean {g : Vec3 → ℝ} (hg : Measurable g) (v : Vec3) :
    QplusENN g g v = ∫⁻ z : Vec3, ∫⁻ ω : Sphere2,
      ENNReal.ofReal (‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb := by
  have hm := measurable_pairFn hg
  have hsw := polar_swap (fun y y' => ENNReal.ofReal (‖y‖ * pairFn g y' (v - (1 / 2 : ℝ) • y)))
    (ENNReal.measurable_ofReal.comp (Measurable.mul (by fun_prop)
      (hm.comp (f := fun p : Vec3 × Vec3 => (p.2, v - (1 / 2 : ℝ) • p.1)) (by fun_prop))))
  unfold QplusENN
  rw [← lintegral_sub_left_eq_self _ v]
  refine Eq.trans (lintegral_congr fun y => lintegral_congr fun σ => ?_)
    (hsw.trans (lintegral_congr fun z => lintegral_congr fun ω => ?_))
  · have h1 : vPost v (v - y) σ.1 = v - (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (‖y‖ • σ.1) := by
      unfold vPost; rw [sub_sub_cancel]; module
    have h2 : wPost v (v - y) σ.1 = v - (1 / 2 : ℝ) • y - (1 / 2 : ℝ) • (‖y‖ • σ.1) := by
      unfold wPost; rw [sub_sub_cancel]; module
    rw [h1, h2, sub_sub_cancel, pairFn]
  · have hω : ‖ω.1‖ = 1 := by simp
    have h1 : v - (1 / 2 : ℝ) • (‖z‖ • ω.1) = v + (-(‖z‖ / 2)) • ω.1 := by module
    simp only [h1, norm_smul, norm_norm, hω, mul_one]

/-- Integration of a pair product over the centre and the relative velocity. -/
private lemma lintegral_pair (G : Vec3 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : Vec3, ∫⁻ x : Vec3, G (x + (1 / 2 : ℝ) • z) * G (x - (1 / 2 : ℝ) • z) =
      (∫⁻ x, G x) ^ 2 := by
  have h1 : ∀ z : Vec3, ∫⁻ x : Vec3, G (x + (1 / 2 : ℝ) • z) * G (x - (1 / 2 : ℝ) • z) =
      ∫⁻ x : Vec3, G (x + z) * G x := by
    intro z
    rw [← lintegral_add_right_eq_self _ ((1 / 2 : ℝ) • z)]
    refine lintegral_congr fun x => ?_
    rw [show x + (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = x + z by module, add_sub_cancel_right]
  rw [lintegral_congr h1, lintegral_lintegral_swap (by fun_prop)]
  have h2 : ∀ x : Vec3, ∫⁻ z : Vec3, G (x + z) * G x = (∫⁻ x, G x) * G x := by
    intro x
    rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left_eq_self]
  rw [lintegral_congr h2, lintegral_const_mul _ hG, sq]

/-- `∫ (1 + |z|)⁻⁴ dz`. -/
private noncomputable def velWt : ℝ≥0∞ :=
  ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ (-4 : ℝ))

private lemma velWt_lt_top : velWt < ⊤ :=
  finite_integral_one_add_norm (by simp [Vec3]; norm_num)

/-- Cauchy--Schwarz with the weight `(1 + |z|)⁴`. -/
private lemma weighted_cs {u : Vec3 → ℝ≥0∞} (hu : AEMeasurable u) :
    (∫⁻ z, u z) ^ 2 ≤ velWt * ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * u z ^ 2 := by
  have h := lintegral_mul_sq_le (μ := (volume : Measure Vec3))
    (a := fun z => ENNReal.ofReal ((1 + ‖z‖) ^ (-2 : ℝ)))
    (b := fun z => ENNReal.ofReal ((1 + ‖z‖) ^ 2) * u z) (by fun_prop) (by fun_prop)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine lintegral_congr fun z => ?_
    have hpos : 0 < 1 + ‖z‖ := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_add hpos]
    norm_num
  · congr 1
    · refine lintegral_congr fun z => ?_
      have hpos : 0 < 1 + ‖z‖ := by positivity
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    · refine lintegral_congr fun z => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

/-- The mass is finite. -/
private lemma lintegral_ofReal_lt_top {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hfin : ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2) < ⊤) :
    ∫⁻ v, ENNReal.ofReal (g v) < ⊤ := by
  have h := weighted_cs (u := fun v => ENNReal.ofReal (g v)) (by fun_prop)
  have he : ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * ENNReal.ofReal (g z) ^ 2 =
      ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2) :=
    lintegral_congr fun z => by
      rw [← ENNReal.ofReal_pow (hg0 z), ← ENNReal.ofReal_mul (by positivity)]
  rw [he] at h
  have h2 := h.trans_lt (ENNReal.mul_lt_top velWt_lt_top hfin)
  exact (ENNReal.pow_lt_top_iff.mp h2).resolve_right two_ne_zero

/-- The part of a sphere of radius `|z| / 2` inside a ball of radius `R` is small. -/
private lemma cap_bound (R : ℝ) (z x : Vec3) :
    ENNReal.ofReal ‖z‖ * ∫⁻ ω : Sphere2, (Metric.closedBall (0 : Vec3) R).indicator 1
      (x - (-(‖z‖ / 2)) • ω.1) ∂sphereProb ≤ ENNReal.ofReal (2 * R) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set e : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  set A : Set ℝ := Metric.closedBall (-(x 0) / (‖z‖ / 2)) (R / (‖z‖ / 2))
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hle : ∀ ω : Sphere2, (Metric.closedBall (0 : Vec3) R).indicator (1 : Vec3 → ℝ≥0∞)
      (x - (-(‖z‖ / 2)) • ω.1) ≤ A.indicator (1 : ℝ → ℝ≥0∞) ⟪e, ω.1⟫ := by
    intro ω
    by_cases hx : x - (-(‖z‖ / 2)) • ω.1 ∈ Metric.closedBall (0 : Vec3) R
    · have hmem : ⟪e, ω.1⟫ ∈ A := by
        have h1 : ‖x - (-(‖z‖ / 2)) • ω.1‖ ≤ R := by simpa using hx
        have h2 : |x 0 + ‖z‖ / 2 * ω.1 0| ≤ R := by
          have h3 := (PiLp.norm_apply_le (x - (-(‖z‖ / 2)) • ω.1) 0).trans h1
          simpa using h3
        have h4 : ⟪e, ω.1⟫ = ω.1 0 := by simp [e, EuclideanSpace.inner_single_left]
        rw [h4, Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h2
        rw [← abs_of_pos (by positivity : 0 < ‖z‖ / 2), ← abs_mul,
          abs_of_pos (by positivity : 0 < ‖z‖ / 2)]
        congr 1
        field_simp
        ring
      rw [indicator_of_mem hx, indicator_of_mem hmem]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hm : Measurable (fun ω : Sphere2 => ⟪e, ω.1⟫) := by fun_prop
  have hint : ∫⁻ ω : Sphere2, A.indicator (1 : ℝ → ℝ≥0∞) ⟪e, ω.1⟫ ∂sphereProb ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * (R / (‖z‖ / 2))) := by
    rw [← lintegral_map (measurable_one.indicator hA) hm, lintegral_indicator_one hA,
      map_inner_sphereProb he0, he, _root_.smul_apply, smul_eq_mul, mul_one]
    gcongr
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    exact Real.volume_closedBall _ _
  calc _ ≤ ENNReal.ofReal ‖z‖ *
        (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * (R / (‖z‖ / 2)))) := by
        gcongr
        exact (lintegral_mono hle).trans hint
    _ = ENNReal.ofReal (2 * R) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hpos.le]
        congr 1
        field_simp

private lemma measurable_sphMean_integrand {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal (‖q.1.2‖ * pairFn g q.1.2 (q.1.1 + (-(‖q.1.2‖ / 2)) • q.2.1))) :=
  ENNReal.measurable_ofReal.comp (Measurable.mul (by fun_prop)
    ((measurable_pairFn hg).comp (f := fun q : (Vec3 × Vec3) × Sphere2 =>
      (q.1.2, q.1.1 + (-(‖q.1.2‖ / 2)) • q.2.1)) (by fun_prop)))

private lemma measurable_QplusENN {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (QplusENN g g) := by
  rw [funext (QplusENN_eq_sphMean hg)]
  exact ((measurable_sphMean_integrand hg).lintegral_prod_right'
    (ν := sphereProb)).lintegral_prod_right'

/-- Shift of the centre in a spherical mean against a weight. -/
private lemma lintegral_shift_sphere {I F : Vec3 → ℝ≥0∞} (hI : Measurable I) (hF : Measurable F)
    (r : ℝ) :
    ∫⁻ v : Vec3, ∫⁻ ω : Sphere2, I v * F (v + r • ω.1) ∂sphereProb =
      ∫⁻ x : Vec3, (∫⁻ ω : Sphere2, I (x - r • ω.1) ∂sphereProb) * F x := by
  have h1 : ∀ x : Vec3, (∫⁻ ω : Sphere2, I (x - r • ω.1) ∂sphereProb) * F x =
      ∫⁻ ω : Sphere2, I (x - r • ω.1) * F x ∂sphereProb := fun x =>
    (lintegral_mul_const _ (by fun_prop)).symm
  rw [lintegral_congr h1]
  refine (lintegral_lintegral_swap (by fun_prop)).trans
    (Eq.trans ?_ (lintegral_lintegral_swap (by fun_prop)).symm)
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_sub_right_eq_self (fun v => I v * F (v + r • ω.1)) (r • ω.1)]
  refine lintegral_congr fun x => ?_
  rw [sub_add_cancel]

/-- The gain term is integrable on balls. -/
private lemma lintegral_ball_QplusENN_le {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (R : ℝ) :
    ∫⁻ v in Metric.closedBall (0 : Vec3) R, QplusENN g g v ≤
      ENNReal.ofReal (2 * R) * (∫⁻ x, ENNReal.ofReal (g x)) ^ 2 := by
  have hB : MeasurableSet (Metric.closedBall (0 : Vec3) R) :=
    Metric.isClosed_closedBall.measurableSet
  have hJ := (measurable_sphMean_integrand hg).lintegral_prod_right' (ν := sphereProb)
  have e1 : ∫⁻ v in Metric.closedBall (0 : Vec3) R, QplusENN g g v =
      ∫⁻ z : Vec3, ∫⁻ v in Metric.closedBall (0 : Vec3) R, ∫⁻ ω : Sphere2,
        ENNReal.ofReal (‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb := by
    rw [lintegral_congr (QplusENN_eq_sphMean hg)]
    exact lintegral_lintegral_swap hJ.aemeasurable
  have e2 : ∀ z : Vec3, ∫⁻ v in Metric.closedBall (0 : Vec3) R, ∫⁻ ω : Sphere2,
        ENNReal.ofReal (‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb ≤
      ENNReal.ofReal (2 * R) * ∫⁻ x : Vec3, ENNReal.ofReal (g (x + (1 / 2 : ℝ) • z)) *
          ENNReal.ofReal (g (x - (1 / 2 : ℝ) • z)) := by
    intro z
    have hpz : Measurable (pairFn g z) := (measurable_pairFn hg).comp measurable_prodMk_left
    have hsh := lintegral_shift_sphere
      (I := (Metric.closedBall (0 : Vec3) R).indicator (1 : Vec3 → ℝ≥0∞))
      (F := fun x => ENNReal.ofReal (‖z‖ * pairFn g z x)) (measurable_one.indicator hB)
      (by fun_prop) (-(‖z‖ / 2))
    have e3 : ∫⁻ v in Metric.closedBall (0 : Vec3) R, ∫⁻ ω : Sphere2,
          ENNReal.ofReal (‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb =
        ∫⁻ v : Vec3, ∫⁻ ω : Sphere2,
          (Metric.closedBall (0 : Vec3) R).indicator (1 : Vec3 → ℝ≥0∞) v *
            ENNReal.ofReal (‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun v => ?_
      by_cases hv : v ∈ Metric.closedBall (0 : Vec3) R
      · simp only [indicator_of_mem hv, Pi.one_apply, one_mul]
      · simp only [indicator_of_notMem hv, zero_mul, lintegral_zero]
    rw [e3, hsh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg z), ← mul_assoc, mul_comm _ (ENNReal.ofReal ‖z‖), pairFn,
      ENNReal.ofReal_mul (hg0 _)]
    gcongr
    exact cap_bound R z x
  rw [e1]
  refine (lintegral_mono e2).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_pair (fun x => ENNReal.ofReal (g x)) (by fun_prop)]

private lemma QplusENN_lt_top_ae {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hfin : ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2) < ⊤) :
    ∀ᵐ v : Vec3, QplusENN g g v < ⊤ := by
  have hmass := lintegral_ofReal_lt_top hg hg0 hfin
  have key : ∀ n : ℕ, ∫⁻ v in Metric.closedBall (0 : Vec3) n, QplusENN g g v < ⊤ := fun n =>
    (lintegral_ball_QplusENN_le hg hg0 n).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hmass))
  have hall : ∀ᵐ v : Vec3, ∀ n : ℕ, v ∈ Metric.closedBall (0 : Vec3) n → QplusENN g g v < ⊤ := by
    rw [ae_all_iff]
    intro n
    rw [← ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
    exact ae_lt_top (measurable_QplusENN hg) (key n).ne
  filter_upwards [hall] with v hv
  obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
  exact hv n (by simpa using hn)

/-- The increment of the spherical mean of `f_z`. -/
private noncomputable def incr (g : Vec3 → ℝ) (h z v : Vec3) : ℝ :=
  ∫ ω : Sphere2, (pairFn g z (v + (-(‖z‖ / 2)) • ω.1 + h) -
    pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb

private lemma measurable_incr {g : Vec3 → ℝ} (hg : Measurable g) (h : Vec3) :
    Measurable (fun p : Vec3 × Vec3 => incr g h p.1 p.2) := by
  have hpm := measurable_pairFn hg
  have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      pairFn g q.1.1 (q.1.2 + (-(‖q.1.1‖ / 2)) • q.2.1 + h) -
        pairFn g q.1.1 (q.1.2 + (-(‖q.1.1‖ / 2)) • q.2.1)) :=
    (hpm.comp (f := fun q : (Vec3 × Vec3) × Sphere2 =>
      (q.1.1, q.1.2 + (-(‖q.1.1‖ / 2)) • q.2.1 + h)) (by fun_prop)).sub
    (hpm.comp (f := fun q : (Vec3 × Vec3) × Sphere2 =>
      (q.1.1, q.1.2 + (-(‖q.1.1‖ / 2)) • q.2.1)) (by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := sphereProb)).measurable

/-- The gain term as a Bochner integral over the superposition of spherical means. -/
private lemma Qplus_eq_integral {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (v : Vec3)
    (h1 : QplusENN g g v < ⊤) :
    Integrable (fun p : Vec3 × Sphere2 => ‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1))
      ((volume : Measure Vec3).prod sphereProb) ∧
    Qplus g g v = ∫ p : Vec3 × Sphere2, ‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1)
      ∂((volume : Measure Vec3).prod sphereProb) := by
  have hm : Measurable (fun p : Vec3 × Sphere2 =>
      ‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1)) :=
    Measurable.mul (by fun_prop) ((measurable_pairFn hg).comp
      (f := fun p : Vec3 × Sphere2 => (p.1, v + (-(‖p.1‖ / 2)) • p.2.1)) (by fun_prop))
  have h0 : ∀ p : Vec3 × Sphere2, 0 ≤ ‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1) :=
    fun p => mul_nonneg (norm_nonneg _) (mul_nonneg (hg0 _) (hg0 _))
  have he : ∫⁻ p : Vec3 × Sphere2, ENNReal.ofReal
      (‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1))
      ∂((volume : Measure Vec3).prod sphereProb) = QplusENN g g v := by
    have c0 : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal
        (‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1))) := ENNReal.measurable_ofReal.comp hm
    rw [lintegral_prod _ c0.aemeasurable, QplusENN_eq_sphMean hg v]
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), he]
    exact h1
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable, he,
      Qplus_eq_toReal_QplusENN hg hg hg0 hg0 h1]

private lemma Qplus_diff_le {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (h v : Vec3)
    (h1 : QplusENN g g v < ⊤) (h2 : QplusENN g g (v + h) < ⊤) :
    ‖Qplus g g (v + h) - Qplus g g v‖ₑ ≤ ∫⁻ z : Vec3, ENNReal.ofReal ‖z‖ * ‖incr g h z v‖ₑ := by
  obtain ⟨i1, e1⟩ := Qplus_eq_integral hg hg0 v h1
  obtain ⟨i2, e2⟩ := Qplus_eq_integral hg hg0 (v + h) h2
  have i3 : Integrable (fun p : Vec3 × Sphere2 =>
      ‖p.1‖ * pairFn g p.1 (v + h + (-(‖p.1‖ / 2)) • p.2.1) -
        ‖p.1‖ * pairFn g p.1 (v + (-(‖p.1‖ / 2)) • p.2.1))
      ((volume : Measure Vec3).prod sphereProb) := i2.sub i1
  rw [e1, e2, ← integral_sub i2 i1, integral_prod _ i3]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
  have hz : ∫ ω : Sphere2, (‖z‖ * pairFn g z (v + h + (-(‖z‖ / 2)) • ω.1) -
      ‖z‖ * pairFn g z (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb = ‖z‖ * incr g h z v := by
    rw [incr, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [mul_sub, add_right_comm v h]
  rw [hz, eNorm_mul, Real.eNorm_eq_ofReal (norm_nonneg z)]

private lemma incr_sq_le {g : Vec3 → ℝ} (hg : Measurable g) (h z : Vec3) (hz : z ≠ 0)
    (h1 : ∫⁻ x, ‖pairFn g z x‖ₑ < ⊤) (h2 : ∫⁻ x, ‖pairFn g z x‖ₑ ^ 2 < ⊤) :
    ∫⁻ v, (ENNReal.ofReal ‖z‖ * ‖incr g h z v‖ₑ) ^ 2 ≤
      ENNReal.ofReal (4 * ‖h‖ ^ 2) * ∫⁻ x, ‖pairFn g z x‖ₑ ^ 2 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpm : Measurable (pairFn g z) := (measurable_pairFn hg).comp measurable_prodMk_left
  set f : Vec3 → ℂ := fun x => (pairFn g z x : ℂ)
  have hf : Measurable f := Complex.measurable_ofReal.comp hpm
  have hen : ∀ t : ℝ, ‖(t : ℂ)‖ₑ = ‖t‖ₑ := fun t => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hf1 : Integrable f := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simpa only [f, hen] using h1
  have hf2 : MemLp f 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    have h3 := lintegral_enorm_sq_eq (u := f) hf.aestronglyMeasurable
    simp only [f, hen] at h3
    rw [h3] at h2
    exact (ENNReal.pow_lt_top_iff.mp h2).resolve_right two_ne_zero
  have hr : -(‖z‖ / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hmain := sphMean_diff_sq_le_complex hf hf1 hf2 hr h
  have hinc : ∀ v : Vec3, ‖∫ ω : Sphere2, (f (v + (-(‖z‖ / 2)) • ω.1 + h) -
      f (v + (-(‖z‖ / 2)) • ω.1)) ∂sphereProb‖ₑ = ‖incr g h z v‖ₑ := by
    intro v
    simp only [f, ← Complex.ofReal_sub]
    rw [integral_complex_ofReal, hen, incr]
  simp only [hinc] at hmain
  simp only [f, hen] at hmain
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  refine (mul_le_mul_right hmain _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (norm_nonneg z),
    ← ENNReal.ofReal_pow (by positivity)]
  congr 2
  rw [abs_neg, abs_of_pos (by positivity : 0 < ‖z‖ / 2)]
  field_simp
  ring

private lemma weight_pair_le {g : Vec3 → ℝ} (z x : Vec3) :
    ENNReal.ofReal ((1 + ‖z‖) ^ 4) * ‖pairFn g z x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 + ‖x + (1 / 2 : ℝ) • z‖) ^ 4 * g (x + (1 / 2 : ℝ) • z) ^ 2) *
        ENNReal.ofReal ((1 + ‖x - (1 / 2 : ℝ) • z‖) ^ 4 * g (x - (1 / 2 : ℝ) • z) ^ 2) := by
  set a : Vec3 := x + (1 / 2 : ℝ) • z
  set b : Vec3 := x - (1 / 2 : ℝ) • z
  have hz : z = a - b := by simp only [a, b]; module
  have h1 : 1 + ‖z‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) := by
    have h2 : ‖z‖ ≤ ‖a‖ + ‖b‖ := by rw [hz]; exact norm_sub_le _ _
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs, sq_abs]
  calc (1 + ‖z‖) ^ 4 * pairFn g z x ^ 2
      ≤ ((1 + ‖a‖) * (1 + ‖b‖)) ^ 4 * pairFn g z x ^ 2 := by gcongr
    _ = (1 + ‖a‖) ^ 4 * g a ^ 2 * ((1 + ‖b‖) ^ 4 * g b ^ 2) := by
        simp only [pairFn, a, b]; ring

/-- **The gain term gains one derivative** (Bouchut and Desvillettes). -/
theorem gain_regularity : BDGainCompactness := by
  refine ⟨4 * velWt.toReal + 1, by positivity, fun g hg hg0 hfin h => ?_⟩
  set A : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)
  have hpm := measurable_pairFn hg
  have hincm := measurable_incr hg h
  have hmass := lintegral_ofReal_lt_top hg hg0 hfin
  -- the two pair integrals
  have hp1 : ∫⁻ z : Vec3, ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ < ⊤ := by
    have h1 := lintegral_pair (fun x => ENNReal.ofReal (g x)) (by fun_prop)
    have h2 : ∀ z x : Vec3, ‖pairFn g z x‖ₑ = ENNReal.ofReal (g (x + (1 / 2 : ℝ) • z)) *
        ENNReal.ofReal (g (x - (1 / 2 : ℝ) • z)) := fun z x => by
      rw [pairFn, Real.eNorm_eq_ofReal (mul_nonneg (hg0 _) (hg0 _)), ENNReal.ofReal_mul (hg0 _)]
    simp only [h2]
    rw [h1]
    exact ENNReal.pow_lt_top hmass
  have hp2 : ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ ^ 2 ≤
      A ^ 2 := by
    rw [← lintegral_pair (fun v => ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) (by fun_prop)]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => weight_pair_le z x
  have hae1 : ∀ᵐ z : Vec3, ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right'
      (f := fun p : Vec3 × Vec3 => ‖pairFn g p.1 p.2‖ₑ) hpm.eNorm) hp1.ne
  have hae2 : ∀ᵐ z : Vec3, ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ ^ 2 < ⊤ := by
    have hm2 : Measurable (fun z : Vec3 => ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ ^ 2) :=
      Measurable.lintegral_prod_right'
        (f := fun p : Vec3 × Vec3 => ‖pairFn g p.1 p.2‖ₑ ^ 2) (hpm.eNorm.pow_const 2)
    refine ae_lt_top hm2 (lt_of_le_of_lt (lintegral_mono fun z => ?_)
      (hp2.trans_lt (ENNReal.pow_lt_top hfin))).ne
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal]
    exact one_le_pow₀ (by linarith [norm_nonneg z])
  have hae0 : ∀ᵐ z : Vec3, z ≠ 0 := by simp [ae_iff]
  -- finiteness of the gain term
  have hq := QplusENN_lt_top_ae hg hg0 hfin
  have hqh : ∀ᵐ v : Vec3, QplusENN g g (v + h) < ⊤ :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hq
  set d : Vec3 → Vec3 → ℝ≥0∞ := fun z v => ENNReal.ofReal ‖z‖ * ‖incr g h z v‖ₑ
  have hdm : Measurable (fun p : Vec3 × Vec3 => d p.1 p.2) :=
    Measurable.mul (by fun_prop) hincm.eNorm
  have hpt : ∀ᵐ v : Vec3, ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2) ≤
      velWt * ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * d z v ^ 2 := by
    filter_upwards [hq, hqh] with v h1 h2
    have h3 := Qplus_diff_le hg hg0 h v h1 h2
    have h4 : ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2) =
        ‖Qplus g g (v + h) - Qplus g g v‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [h4]
    exact (pow_le_pow_left h3 2).trans
      (weighted_cs (hdm.comp (measurable_prodMk_right (y := v))).aemeasurable)
  have hz : ∀ᵐ z : Vec3, ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * d z v ^ 2 ≤
      ENNReal.ofReal (4 * ‖h‖ ^ 2) *
        (ENNReal.ofReal ((1 + ‖z‖) ^ 4) * ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ ^ 2) := by
    filter_upwards [hae0, hae1, hae2] with z h0 h1 h2
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    gcongr
    exact incr_sq_le hg h z h0 h1 h2
  have hswm : Measurable (fun p : Vec3 × Vec3 =>
      ENNReal.ofReal ((1 + ‖p.2‖) ^ 4) * d p.2 p.1 ^ 2) :=
    Measurable.mul (by fun_prop) ((hdm.comp measurable_swap).pow_const 2)
  calc ∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2)
      ≤ ∫⁻ v : Vec3, velWt * ∫⁻ z : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * d z v ^ 2 :=
        lintegral_mono_ae hpt
    _ = velWt * ∫⁻ z : Vec3, ∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖z‖) ^ 4) * d z v ^ 2 := by
        rw [lintegral_const_mul' _ _ velWt_lt_top.ne, lintegral_lintegral_swap hswm.aemeasurable]
    _ ≤ velWt * ∫⁻ z : Vec3, ENNReal.ofReal (4 * ‖h‖ ^ 2) *
          (ENNReal.ofReal ((1 + ‖z‖) ^ 4) * ∫⁻ x : Vec3, ‖pairFn g z x‖ₑ ^ 2) := by
        gcongr 1
        exact lintegral_mono_ae hz
    _ ≤ velWt * (ENNReal.ofReal (4 * ‖h‖ ^ 2) * A ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ ≤ ENNReal.ofReal ((4 * velWt.toReal + 1) * ‖h‖ ^ 2) * A ^ 2 := by
        rw [← mul_assoc]
        gcongr
        conv_lhs => rw [← ENNReal.ofReal_toReal velWt_lt_top.ne]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg ‖h‖]

end GasFollowsEuler
