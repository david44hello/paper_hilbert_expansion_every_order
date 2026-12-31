-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.ProdFastAuxA

public import HilbertExpansion.Steps.ProdFastAuxB

public import GasFollowsEuler.Steps.TwoBig

import Mathlib.Tactic

@[expose] public section

/-!
# Fast particles and large values with the modified entropy production

With `X = g g_*`, `X' = g' g'_*` and `|Δφ| ≤ 1/2` the entropy density `h[e^{Δφ} X | X']` is at most `2 Λ (log (X'/X) - Δφ)²`. So the proofs for the
entropy production of the first paper hold with other constants.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma pf_scale {c : ℝ} (hc : 0 < c) (y z d : ℝ) : sqTerm (c * y) (c * z) d = ENNReal.ofReal c * sqTerm y z d := by
  have hy : c * y = 0 ↔ y = 0 := by simp [hc.ne']
  have hz : c * z = 0 ↔ z = 0 := by simp [hc.ne']
  have hy' : c * y ≤ 0 ↔ y ≤ 0 := by rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc]
  have hz' : c * z ≤ 0 ↔ z ≤ 0 := by rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc]
  by_cases h1 : y = 0 ∧ z = 0
  · rw [h1.1, h1.2]; simp [sqTerm]
  by_cases h2 : y ≤ 0 ∨ z ≤ 0
  · unfold sqTerm
    simp only [hy, hz, hy', hz']
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, ENNReal.mul_top (by simpa using hc)]
  · rw [not_or, not_le, not_le] at h2
    rw [sqTerm_pos (mul_pos hc h2.1) (mul_pos hc h2.2), sqTerm_pos h2.1 h2.2, ← ENNReal.ofReal_mul hc.le, logMean_smul hc h2.1.le h2.2.le,
      Real.log_mul hc.ne' h2.2.ne', Real.log_mul hc.ne' h2.1.ne']
    congr 1; ring

private lemma pf_affine (U : Vec3) {r : ℝ} (hr : 0 < r) (F : Vec3 → ℝ≥0∞) :
    ∫⁻ v, F v = ENNReal.ofReal (r ^ 3) * ∫⁻ a, F (U + r • a) := tb_affine_lintegral U hr F

/-- `𝔇_ψ(f) = ρ² r 𝔇_ψ̃(g)` for every center `U₀` and radius `r`, where `ψ̃(w) = ψ(U₀ + r w)`. -/
theorem prodCorr_rescale {g φ : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (hρ : 0 < dens g) (U₀ : Vec3) {r : ℝ} (hr : 0 < r) :
    entProdCorr 1 φ g = ENNReal.ofReal (dens g ^ 2 * r) * entProdCorr 1 (fun w => φ (U₀ + r • w)) (rescale U₀ r g) := by
  have _ := h0
  obtain ⟨c, hc⟩ : ∃ c, c = dens g ^ 2 * (r ^ 6)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hprod : ∀ a b : Vec3, g (U₀ + r • a) * g (U₀ + r • b) = c * (rescale U₀ r g a * rescale U₀ r g b) := by
    intro a b
    rw [hc]; simp only [rescale]; field_simp
  have hnorm : ∀ a b : Vec3, ‖(U₀ + r • a) - (U₀ + r • b)‖ = r * ‖a - b‖ := by
    intro a b
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hv : ∀ a b σ : Vec3, vPost (U₀ + r • a) (U₀ + r • b) σ = U₀ + r • vPost a b σ := by
    intro a b σ
    unfold vPost; rw [hnorm]; module
  have hw : ∀ a b σ : Vec3, wPost (U₀ + r • a) (U₀ + r • b) σ = U₀ + r • wPost a b σ := by
    intro a b σ
    unfold wPost; rw [hnorm]; module
  have hpoint : ∀ (a b : Vec3) (σ : Sphere2),
      ENNReal.ofReal ‖(U₀ + r • a) - (U₀ + r • b)‖ * sqTerm (g (U₀ + r • a) * g (U₀ + r • b))
        (g (vPost (U₀ + r • a) (U₀ + r • b) σ.1) * g (wPost (U₀ + r • a) (U₀ + r • b) σ.1)) (collDiff φ (U₀ + r • a) (U₀ + r • b) σ.1 / 1) =
      ENNReal.ofReal (r * c) * (ENNReal.ofReal ‖a - b‖ * sqTerm (rescale U₀ r g a * rescale U₀ r g b)
        (rescale U₀ r g (vPost a b σ.1) * rescale U₀ r g (wPost a b σ.1)) (collDiff (fun w => φ (U₀ + r • w)) a b σ.1 / 1)) := by
    intro a b σ
    have hd : collDiff φ (U₀ + r • a) (U₀ + r • b) σ.1 = collDiff (fun w => φ (U₀ + r • w)) a b σ.1 := by unfold collDiff; rw [hv, hw]
    rw [hd, hv, hw, hprod, hprod, pf_scale hc0, hnorm, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul hr.le]
    ring
  have hcr : ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r * c)) = ENNReal.ofReal (dens g ^ 2 * r) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hc]
    congr 1; field_simp
  unfold entProdCorr
  have hin : ∀ a : Vec3, (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖(U₀ + r • a) - w‖ * sqTerm (g (U₀ + r • a) * g w)
      (g (vPost (U₀ + r • a) w σ.1) * g (wPost (U₀ + r • a) w σ.1)) (collDiff φ (U₀ + r • a) w σ.1 / 1) ∂sphereProb) =
      ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r * c) * ∫⁻ b : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖a - b‖ * sqTerm (rescale U₀ r g a * rescale U₀ r g b)
        (rescale U₀ r g (vPost a b σ.1) * rescale U₀ r g (wPost a b σ.1)) (collDiff (fun w => φ (U₀ + r • w)) a b σ.1 / 1) ∂sphereProb := by
    intro a
    rw [pf_affine U₀ hr, mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal (r * c)) _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun b => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun σ => hpoint a b σ
  rw [pf_affine U₀ hr, ← hcr]
  simp only [hin]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  ring

/-! ### Fast particles -/

/-- The integrand `|v - w| h[e^{Δφ} g g_* | g' g'_*]`. -/
private noncomputable def pfRel (φ g : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal ‖q.1.1 - q.1.2‖ * relDensityENN (Real.exp (collDiff φ q.1.1 q.1.2 q.2.1) * (g q.1.1 * g q.1.2))
    (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))

private lemma pfRel_meas {φ g : Vec3 → ℝ} (hφ : Measurable φ) (hg : Measurable g) : Measurable (pfRel φ g) := by
  have h1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => collDiff φ q.1.1 q.1.2 q.2.1 := by
    unfold collDiff
    exact (((hφ.comp measurable_vPost_triple).add (hφ.comp measurable_wPost_triple)).sub (hφ.comp (measurable_fst.comp measurable_fst))).sub
      (hφ.comp (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => Real.exp (collDiff φ q.1.1 q.1.2 q.2.1) * (g q.1.1 * g q.1.2) :=
    (Real.measurable_exp.comp h1).mul ((hg.comp (measurable_fst.comp measurable_fst)).mul (hg.comp (measurable_snd.comp measurable_fst)))
  have h3 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) :=
    (hg.comp measurable_vPost_triple).mul (hg.comp measurable_wPost_triple)
  unfold pfRel relDensityENN relDensity
  refine Measurable.mul (by fun_prop) (Measurable.ite (measurableSet_le h2 measurable_const) h3.ennreal_ofReal
    (Measurable.ite (measurableSet_le h3 measurable_const) measurable_const ?_))
  exact (((h2.mul (Real.measurable_log.comp (h2.div h3))).sub h2).add h3).ennreal_ofReal

/-- The whole integral is at most `8 𝔇_φ`. -/
private lemma pf_total {φ g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (hd : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, pfRel φ g ((v, w), σ) ∂sphereProb) ≤ 8 * entProdCorr 1 φ g := by
  have h1 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, pfRel φ g ((v, w), σ) ∂sphereProb) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, 2 * (ENNReal.ofReal ‖v - w‖ * sqTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1))
        (collDiff φ v w σ.1 / 1)) ∂sphereProb := by
    refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
    have h2 := rel_le_sqTerm (mul_nonneg (h0 v) (h0 w)) (mul_nonneg (h0 (vPost v w σ.1)) (h0 (wPost v w σ.1))) (hd v w σ)
    unfold pfRel
    rw [div_one]
    calc _ ≤ ENNReal.ofReal ‖v - w‖ * (2 * sqTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) (collDiff φ v w σ.1)) := mul_le_mul_right h2 _
      _ = _ := by ring
  refine h1.trans (le_of_eq ?_)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [lintegral_const_mul' _ _ h2]
  unfold entProdCorr
  rw [← mul_assoc, one_div, show (8 : ℝ≥0∞) * 4⁻¹ = 2 by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]]

private lemma pf_add3 {μ ν : Measure Vec3} [SFinite ν] {A : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hA : Measurable A) (B : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (A ((v, w), σ) + B ((v, w), σ)) ∂sphereProb ∂ν ∂μ) =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb ∂ν ∂μ) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, B ((v, w), σ) ∂sphereProb ∂ν ∂μ := by
  have h3 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, A (q, σ) ∂sphereProb := hA.lintegral_prod_right'
  have h4 : Measurable fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb ∂ν := h3.lintegral_prod_right'
  rw [← lintegral_add_left h4]
  refine lintegral_congr fun v => ?_
  have h5 : Measurable fun w : Vec3 => ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb := h3.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h5]
  refine lintegral_congr fun w => ?_
  have h6 : Measurable fun σ : Sphere2 => A ((v, w), σ) := hA.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h6]

/-- The integral over the collisions of a particle in the unit ball with one in the shell with the number `j`. -/
private noncomputable def pfShell (φ g : Vec3 → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2, pfRel φ g ((v, w), σ) ∂sphereProb

private lemma pf_shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (h3.trans_lt h2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))
  · exact absurd (h1.trans_lt h4) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))

private lemma pf_sum {φ g : Vec3 → ℝ} (hφ : Measurable φ) (hg : IsNormal g) (hd : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2) :
    (∑' j, pfShell φ g j) ≤ 2 * (4 * entProdCorr 1 φ g) := by
  have hHm : Measurable (Function.uncurry fun v w : Vec3 => ∫⁻ σ : Sphere2, pfRel φ g ((v, w), σ) ∂sphereProb) :=
    (pfRel_meas hφ hg.meas).lintegral_prod_right'
  have h1 : (∑' j, pfShell φ g j) = ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∑' j, ∫⁻ w in shell j, ∫⁻ σ : Sphere2, pfRel φ g ((v, w), σ) ∂sphereProb :=
    (lintegral_tsum fun j => (hHm.lintegral_prod_right' (ν := volume.restrict (shell j))).aemeasurable).symm
  rw [h1, ← mul_assoc, show (2 : ℝ≥0∞) * 4 = 8 by norm_num]
  refine le_trans ?_ (pf_total hg.nonneg hd)
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun v => ?_)
  rw [← lintegral_iUnion measurableSet_shell pf_shell_disjoint]
  exact setLIntegral_le_lintegral _ _

/-- The inequality for one shell. -/
private lemma pf_step {φ g : Vec3 → ℝ} (hφ : Measurable φ) (hg : IsNormal g) (hd : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2)
    {j : ℕ} (hj : 3 ≤ j) : (j : ℝ≥0∞) * shellFlux g j ≤
      4 * pfShell φ g j + ENNReal.ofReal (64 / 2 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1)) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = j * Real.log 2 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; exact mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num))
  have hel : Real.exp l = 2 ^ j := by rw [hl, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) 1) := Metric.isClosed_closedBall.measurableSet
  have hSm := measurableSet_shell j
  -- `e^{Δφ} ≥ 3/5`
  have h35 : ∀ (v w : Vec3) (σ : Sphere2), (3 / 5 : ℝ) ≤ Real.exp (collDiff φ v w σ.1) := by
    intro v w σ
    have h1 := (abs_le.mp (hd v w σ)).1
    have h2 : Real.exp (-(1 / 2)) ≤ Real.exp (collDiff φ v w σ.1) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have h4 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
      have h6 : Real.exp (1 / 2) ≤ 5 / 3 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      nlinarith [Real.exp_pos (-(1 / 2) : ℝ)]
    exact h3.trans h2
  -- the lower bound for the collisions before
  have hpt : ∀ v ∈ Metric.closedBall (0 : Vec3) 1, ∀ w ∈ shell j, ∀ σ : Sphere2,
      ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * (ENNReal.ofReal (g v) * ENNReal.ofReal (‖w‖ * g w)) ≤
        pfRel φ g ((v, w), σ) + ENNReal.ofReal (2 ^ j) * ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) := by
    intro v hv w hw σ
    have hv1 : ‖v‖ ≤ 1 := by simpa using hv
    have h2j : (8 : ℝ) ≤ 2 ^ j := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hgg : 0 ≤ g v * g w := mul_nonneg (hg.nonneg v) (hg.nonneg w)
    have hb : 0 ≤ g (vPost v w σ.1) * g (wPost v w σ.1) := mul_nonneg (hg.nonneg _) (hg.nonneg _)
    have hy := relDensityENN_young_add (mul_nonneg (Real.exp_pos (collDiff φ v w σ.1)).le hgg) hb l
    rw [hel] at hy
    have h1 : 7 / 8 * ‖w‖ ≤ ‖v - w‖ := by
      have := norm_sub_norm_le w v
      rw [norm_sub_rev] at this
      have := hw.1
      linarith
    have h2 : l * (3 / 5) * (g v * g w) ≤ l * (Real.exp (collDiff φ v w σ.1) * (g v * g w)) + g (vPost v w σ.1) * g (wPost v w σ.1) := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h35 v w σ) hgg) hl0
      linarith
    calc ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * (ENNReal.ofReal (g v) * ENNReal.ofReal (‖w‖ * g w))
        = ENNReal.ofReal ((7 / 8 * ‖w‖) * (l * (3 / 5) * (g v * g w))) := by
          rw [← ENNReal.ofReal_mul (hg.nonneg v), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (‖v - w‖ * (l * (3 / 5) * (g v * g w))) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (by positivity))
      _ = ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (l * (3 / 5) * (g v * g w)) := ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ ENNReal.ofReal ‖v - w‖ * (relDensityENN (Real.exp (collDiff φ v w σ.1) * (g v * g w)) (g (vPost v w σ.1) * g (wPost v w σ.1)) +
            ENNReal.ofReal (2 ^ j * (g (vPost v w σ.1) * g (wPost v w σ.1)))) := mul_le_mul_right ((ENNReal.ofReal_le_ofReal h2).trans hy) _
      _ = _ := by
          rw [mul_add]
          congr 1
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hprob : sphereProb (univ : Set Sphere2) = 1 := by
    rw [sphereProb, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel sphereArea_univ_ne_zero sphereArea_univ_ne_top
  have hmass : ENNReal.ofReal (3 / 4) ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ENNReal.ofReal (g v) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.nonneg)]
    exact ENNReal.ofReal_le_ofReal hg.ball
  have hmain : ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * (ENNReal.ofReal (3 / 4) * shellFlux g j) ≤
      pfShell φ g j + ENNReal.ofReal (2 ^ j) * (ENNReal.ofReal (16 / 4 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1))) := by
    calc _ ≤ ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * ((∫⁻ v in Metric.closedBall (0 : Vec3) 1, ENNReal.ofReal (g v)) * shellFlux g j) :=
          mul_le_mul_right (mul_le_mul_left hmass _) _
      _ = ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ _σ : Sphere2,
            ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * (ENNReal.ofReal (g v) * ENNReal.ofReal (‖w‖ * g w)) ∂sphereProb := by
          rw [← lintegral_mul_const _ hg.meas.ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          simp only [lintegral_const, hprob, mul_one]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2, (pfRel φ g ((v, w), σ) +
            ENNReal.ofReal (2 ^ j) * ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)))) ∂sphereProb :=
          setLIntegral_mono' hBm fun v hv => setLIntegral_mono' hSm fun w hw => lintegral_mono fun σ => hpt v hv w hw σ
      _ = pfShell φ g j + ENNReal.ofReal (2 ^ j) * ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
            ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb := by
          rw [pf_add3 (pfRel_meas hφ hg.meas) (fun q => ENNReal.ofReal (2 ^ j) *
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))))]
          simp only [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := 2 ^ j))]
          rfl
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (slow_after_le hg hj) _)
  have hcoef : (j : ℝ≥0∞) * shellFlux g j ≤ 4 * (ENNReal.ofReal (l * (3 / 5) * (7 / 8)) * (ENNReal.ofReal (3 / 4) * shellFlux g j)) := by
    rw [← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hl]
    have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 := Real.log_two_gt_d9
    nlinarith
  refine hcoef.trans ((mul_le_mul_right hmain _).trans (le_of_eq ?_))
  rw [mul_add]
  congr 1
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  field_simp
  norm_num

/-- Fast particles: if `|Δψ| ≤ η₀` with a small absolute number `η₀`, the integral of `|v| log |v| g` over `{|v| ≥ K}` is at most
`C 𝔇_ψ(g) + C_N K^{-N}`. -/
theorem fast_corr :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ g φ : Vec3 → ℝ, IsNormal g → Measurable φ →
      (∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ η₀) → ∀ K ≥ (2 : ℝ),
        (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
          ENNReal.ofReal C * entProdCorr 1 φ g + ENNReal.ofReal (CN * (K ^ N)⁻¹) := by
  obtain ⟨C, hC, h⟩ := tail_of_shell
  refine ⟨1 / 2, by norm_num, 4 * C, by linarith, fun N => ?_⟩
  obtain ⟨CN, hCN, hN⟩ := h N
  refine ⟨CN, hCN, fun g φ hg hφ hd K hK => ?_⟩
  have h1 := hN g (4 * entProdCorr 1 φ g) (pfShell φ g) ⟨hg, pf_sum hφ hg hd, fun j hj => pf_step hφ hg hd hj⟩ K hK
  refine h1.trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by simp]
  ring

/-- Large values and fast particles, for normal functions with little entropy production `𝔇(g) ≤ δ₀`. -/
theorem large_fast_corr (H : CitedInputs) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ > (0 : ℝ), ∃ A₁ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ),
      ∀ g φ : Vec3 → ℝ, IsNormal g → Measurable φ → entProd g ≤ ENNReal.ofReal δ₀ →
      (∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ η₀) →
        (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal C * entProdCorr 1 φ g ∧
        ∀ K ≥ (2 : ℝ), (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (ang v * g v * (Real.log (ang v) + |Real.log (g v)|))) ≤
          ENNReal.ofReal CN * (entProdCorr 1 φ g + ENNReal.ofReal (K ^ N)⁻¹) := by
  obtain ⟨δ₀, hδ₀, A₁, hA₁, C, hC, hlarge⟩ := large_values_corr H
  obtain ⟨η₀, hη₀, F, hF, hfast⟩ := fast_corr
  have hlarge' : ∀ g φ : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ₀ → (∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2) →
      (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal (8 * C) * entProdCorr 1 φ g := by
    intro g φ hg hd hφ
    refine (hlarge g φ hg hd hφ).trans ((mul_le_mul_right (pf_total hg.nonneg hφ) _).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 8 = 8 by simp]
    ring
  refine ⟨min η₀ (1 / 2), ⟨lt_min hη₀.1 (by norm_num), (min_le_left _ _).trans_lt hη₀.2⟩, δ₀, hδ₀, A₁, hA₁, 8 * C, by linarith, ?_⟩
  intro N
  obtain ⟨D, hD, htail⟩ := hfast N
  have hB : 0 < bigTailCoeff A₁ N := bigTailCoeff_pos hA₁ N
  refine ⟨max 1 (max (8 * C + bigTailCoeff A₁ N * F) (bigTailCoeff A₁ N * D + bigTailIntegral.toReal)), le_max_left _ _, ?_⟩
  intro g φ hg hφm hd hφ
  have h1 := hlarge' g φ hg hd fun v w σ => (hφ v w σ).trans (min_le_right _ _)
  refine ⟨h1, fun K hK => ?_⟩
  refine (big_tail_integral hA₁ hK N hg).trans ?_
  refine le_trans ?_ (big_tail_algebra (show 0 ≤ 8 * C by linarith) hB.le (show 0 ≤ F by linarith) (show 0 ≤ D by linarith)
    (show 0 ≤ (K ^ N)⁻¹ by positivity) (entProdCorr 1 φ g))
  exact add_le_add (add_le_add h1 (mul_le_mul_right (htail g φ hg hφm (fun v w σ => (hφ v w σ).trans (min_le_left _ _)) K hK) _)) le_rfl

end HilbertExpansion
