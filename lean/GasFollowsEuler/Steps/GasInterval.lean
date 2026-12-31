-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 800000

/-- The Gaussian `G = e^λ e^{-|v|²/(8B)}`. -/
noncomputable def tailGauss (B lam : ℝ) (v : Vec3) : ℝ := Real.exp lam * Real.exp (-(‖v‖ ^ 2 / (8 * B)))

private noncomputable def cost (g : Phase → ℝ) (S : ℝ → State) (z : Phase) : ℝ :=
  relDensity (g z) ((S z.1).gas z.2)

private def Fits (m B H : ℝ) (g : Phase → ℝ) (S : ℝ → State) : Prop :=
  Measurable g ∧ (∀ z, 0 ≤ g z) ∧ Measurable (cost g S) ∧
    (∀ x, (S x).InBox m B) ∧
    (∫⁻ z : Phase, ENNReal.ofReal (cost g S z)) ≤ ENNReal.ofReal H

private lemma fits_of {m B H : ℝ} {g : Phase → ℝ} {S : ℝ → State}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hM : Measurable (fun z : Phase => (S z.1).gas z.2))
    (hbox : ∀ x, (S x).InBox m B)
    (hent : relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal H) :
    Fits m B H g S := by
  refine ⟨hg, hg0, ?_, hbox, hent⟩
  unfold cost relDensity
  exact ((hg.mul (hg.div hM).log).sub hg).add hM

private lemma box_pos {m B : ℝ} (hm : 0 < m) {T : State}
    (hT : T.InBox m B) (v : Vec3) : 0 < T.gas v := by
  exact maxwellian_pos (hm.trans_le hT.1) (hm.trans_le hT.2.2.2.1) _ _

private lemma cost_nonneg {m B H : ℝ} (hm : 0 < m)
    {g : Phase → ℝ} {S : ℝ → State} (h : Fits m B H g S) (z : Phase) :
    0 ≤ cost g S z := by
  exact relEntropy_integrand_nonneg (h.2.1 z)
    (box_pos hm (h.2.2.2.1 z.1) z.2)

private lemma young_density {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (s : ℝ) :
    a * s ≤ relDensity a b + b * Real.exp s - b := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    unfold relDensity
    simp only [zero_mul, sub_zero, zero_add]
    linarith [mul_pos hb (Real.exp_pos s)]
  · have h := relEntropy_integrand_nonneg ha.le (mul_pos hb (Real.exp_pos s))
    rw [Real.log_div ha.ne' (mul_pos hb (Real.exp_pos s)).ne',
      Real.log_mul hb.ne' (Real.exp_pos s).ne', Real.log_exp] at h
    unfold relDensity
    rw [Real.log_div ha.ne' hb.ne']
    linarith

private lemma density_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b / 2 ≤ relDensity a b + a := by
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp 1])
  have hy := young_density ha hb (-1)
  have hh := mul_le_mul_of_nonneg_left he hb.le
  linarith

private lemma density_above {a b G s : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hs : 1 ≤ s) (hG : b * Real.exp s ≤ G) :
    s * max (a - G) 0 ≤ relDensity a b := by
  rcases le_total a G with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact relEntropy_integrand_nonneg ha hb
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hG0 := (mul_pos hb (Real.exp_pos s)).le.trans hG
    have hGs : G ≤ s * G := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hG0]
    have hy := young_density ha hb s
    nlinarith

private noncomputable def prefactor (d t : ℝ) : ℝ :=
  d * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)

private lemma prefactor_pos {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    0 < prefactor d t := by
  unfold prefactor
  positivity

private lemma prefactor_mono {d D t T : ℝ}
    (hd : 0 < d) (hdD : d ≤ D) (ht : 0 < t) (htT : t ≤ T) :
    prefactor d T ≤ prefactor D t := by
  have hD := hd.trans_le hdD
  have hT := ht.trans_le htT
  unfold prefactor
  refine mul_le_mul hdD ?_ (by positivity) hD.le
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

private lemma norm_velocity {m B : ℝ} {T : State} (hT : T.InBox m B) :
    ‖T.u • e1‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs, e1, stdBasis_norm, mul_one]
  exact hT.2.2.1

private def Upper (m B A : ℝ) : Prop :=
  ∀ T : State, T.InBox m B → ∀ v : Vec3,
    T.gas v ≤ A * Real.exp (-(‖v‖ ^ 2 / (4 * B)))

private lemma uniform_upper {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ A > (0 : ℝ), Upper m B A := by
  have hB0 : 0 < B := by linarith
  refine ⟨prefactor B m * Real.exp (B / 2),
    mul_pos (prefactor_pos hB0 hm) (Real.exp_pos _), ?_⟩
  intro T hT v
  have ht : 0 < T.θ := hm.trans_le hT.2.2.2.1
  have hd : 0 < T.ρ := hm.trans_le hT.1
  have hu := norm_velocity hT
  have hv : ‖v‖ ≤ ‖v - T.u • e1‖ + B := by
    calc
      ‖v‖ = ‖v - T.u • e1 + T.u • e1‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - T.u • e1‖ + ‖T.u • e1‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hu
  have hsq : ‖v‖ ^ 2 ≤ 2 * ‖v - T.u • e1‖ ^ 2 + 2 * B ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2,
      sq_nonneg (‖v - T.u • e1‖ - B)]
  have hdiv :
      ‖v - T.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - T.u • e1‖ ^ 2 / (2 * T.θ) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith [hT.2.2.2.2])
  have hsq' :
      ‖v‖ ^ 2 / (4 * B) ≤ ‖v - T.u • e1‖ ^ 2 / (2 * B) + B / 2 := by
    field_simp
    <;> nlinarith
  have hexp : -‖v - T.u • e1‖ ^ 2 / (2 * T.θ) ≤
      B / 2 + -(‖v‖ ^ 2 / (4 * B)) := by
    rw [neg_div]
    linarith
  change prefactor T.ρ T.θ * Real.exp (-‖v - T.u • e1‖ ^ 2 / (2 * T.θ)) ≤ _
  rw [mul_assoc (prefactor B m), ← Real.exp_add]
  exact mul_le_mul (prefactor_mono hd hT.2.1 hm hT.2.2.2.1)
    (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (prefactor_pos hB0 hm).le

private lemma uniform_lower {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ L > (0 : ℝ), ∀ T : State, T.InBox m B →
      ∀ v ∈ Metric.ball (0 : Vec3) 1, L ≤ T.gas v := by
  have hB0 : 0 < B := by linarith
  refine ⟨prefactor m B * Real.exp (-((1 + B) ^ 2 / (2 * m))),
    mul_pos (prefactor_pos hm hB0) (Real.exp_pos _), ?_⟩
  intro T hT v hv
  have ht : 0 < T.θ := hm.trans_le hT.2.2.2.1
  have hd : 0 < T.ρ := hm.trans_le hT.1
  have hv' : ‖v‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hnorm : ‖v - T.u • e1‖ ≤ 1 + B :=
    (norm_sub_le _ _).trans (add_le_add hv'.le (norm_velocity hT))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiv : ‖v - T.u • e1‖ ^ 2 / (2 * T.θ) ≤ (1 + B) ^ 2 / (2 * m) := by
    calc
      _ ≤ (1 + B) ^ 2 / (2 * T.θ) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [hT.2.2.2.1])
  change _ ≤ prefactor T.ρ T.θ * Real.exp (-‖v - T.u • e1‖ ^ 2 / (2 * T.θ))
  refine mul_le_mul (prefactor_mono hm hT.1 ht hT.2.2.2.2) ?_
    (Real.exp_pos _).le (prefactor_pos hd ht).le
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg hdiv

private lemma tilted_upper {m B A : ℝ} (hB : 1 ≤ B) (hu : Upper m B A)
    {T : State} (hT : T.InBox m B) (v : Vec3) (q : ℝ) :
    T.gas v * Real.exp ((q + ‖v‖ ^ 2) / (8 * B)) ≤
      A * Real.exp (q / (8 * B)) * Real.exp (-(1 / (8 * B)) * ‖v‖ ^ 2) := by
  have hB0 : 0 < B := by linarith
  calc
    _ ≤ A * Real.exp (-(‖v‖ ^ 2 / (4 * B))) *
        Real.exp ((q + ‖v‖ ^ 2) / (8 * B)) :=
      mul_le_mul_of_nonneg_right (hu T hT v) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, mul_assoc A (Real.exp (q / (8 * B))),
        ← Real.exp_add, ← Real.exp_add]
      have he : -(‖v‖ ^ 2 / (4 * B)) + (q + ‖v‖ ^ 2) / (8 * B) =
          q / (8 * B) + -(1 / (8 * B)) * ‖v‖ ^ 2 := by
        field_simp
        <;> ring
      rw [he]

private lemma restricted_bound {μ ν : Measure Phase} (hμ : μ ≤ ν)
    {f : Phase → ℝ} {F : ℝ}
    (h : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ ENNReal.ofReal F) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal F := by
  exact (lintegral_mono' hμ (le_refl _)).trans h

private lemma linear_bound {μ : Measure Phase}
    {f g u : Phase → ℝ} {c d F G : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf' : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal F)
    (hg' : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal G)
    (hu : ∀ᵐ z ∂μ, u z ≤ c * f z + d * g z) :
    (∫⁻ z, ENNReal.ofReal (u z) ∂μ) ≤ ENNReal.ofReal (c * F + d * G) := by
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal (f z) +
        ENNReal.ofReal d * ENNReal.ofReal (g z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hu] with z hz
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hd]
      exact (ENNReal.ofReal_le_ofReal hz).trans (by apply ENNReal.ofReal_add_le)
    _ = ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal (f z) ∂μ) +
        ENNReal.ofReal d * (∫⁻ z, ENNReal.ofReal (g z) ∂μ) := by
      rw [lintegral_add_left (hf.ennreal_ofReal.const_mul _),
        lintegral_const_mul _ hf.ennreal_ofReal,
        lintegral_const_mul _ hg.ennreal_ofReal]
    _ ≤ ENNReal.ofReal (c * F + d * G) := by
      rw [ENNReal.ofReal_add (mul_nonneg hc hF) (mul_nonneg hd hG),
        ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hd]
      gcongr

private lemma rect_measure (a r : ℝ) (V : Set Vec3) :
    volume (Icc a (a + r) ×ˢ V) = ENNReal.ofReal r * volume V := by
  change ((volume : Measure ℝ).prod (volume : Measure Vec3))
    (Icc a (a + r) ×ˢ V) = _
  rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left]

private lemma rect_velocity_integral {w : Vec3 → ℝ}
    (hw : Measurable w) (hi : Integrable w volume) (hw0 : ∀ v, 0 ≤ w v)
    (a r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ z in Icc a (a + r) ×ˢ (univ : Set Vec3), ENNReal.ofReal (w z.2)) =
      ENNReal.ofReal (r * ∫ v, w v) := by
  change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (w z.2)
    ∂((volume : Measure ℝ).prod (volume : Measure Vec3)).restrict
      (Icc a (a + r) ×ˢ (univ : Set Vec3))) = _
  have hmz : Measurable (fun z : ℝ × Vec3 => ENNReal.ofReal (w z.2)) :=
    (hw.comp measurable_snd).ennreal_ofReal
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [lintegral_prod _ hmz.aemeasurable]
  have he : (∫⁻ v : Vec3, ENNReal.ofReal (w v)) =
      ENNReal.ofReal (∫ v, w v) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hw0)).symm
  simp only [he, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_mul hr, mul_comm]

private lemma energy_uniform {m B H A r : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hA : 0 < A) (hu : Upper m B A) (hr : 0 ≤ r) :
    ∃ E ≥ (0 : ℝ), ∀ (g : Phase → ℝ) (S : ℝ → State), Fits m B H g S →
      ∀ a, (∫⁻ z in Icc a (a + r) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤ ENNReal.ofReal E := by
  have hB0 : 0 < B := by linarith
  have hH0 : 0 ≤ H := by linarith
  have h8 : 0 < 8 * B := by positivity
  let w : Vec3 → ℝ := fun v => Real.exp (-(1 / (8 * B)) * ‖v‖ ^ 2)
  let D := A * Real.exp (1 / (8 * B))
  let J := ∫ v : Vec3, w v
  have hw : Measurable w := by unfold w; fun_prop
  have hwi : Integrable w volume :=
    integrable_exp_neg_mul_sq_vec3 (a := 1 / (8 * B)) (by positivity)
  have hw0 : ∀ v, 0 ≤ w v := fun v => (Real.exp_pos _).le
  have hJ : 0 ≤ J := integral_nonneg hw0
  have hD : 0 < D := mul_pos hA (Real.exp_pos _)
  refine ⟨8 * B * H + (8 * B * D) * (r * J), by positivity, ?_⟩
  intro g S h a
  let s := Icc a (a + r) ×ˢ (univ : Set Vec3)
  have hc : (∫⁻ z in s, ENNReal.ofReal (cost g S z)) ≤ ENNReal.ofReal H :=
    restricted_bound Measure.restrict_le_self h.2.2.2.2
  have hw' : (∫⁻ z in s, ENNReal.ofReal (w z.2)) ≤ ENNReal.ofReal (r * J) :=
    (rect_velocity_integral hw hwi hw0 a r hr).le
  refine linear_bound (u := fun z => ang z.2 ^ 2 * g z)
    h.2.2.1 (hw.comp measurable_snd) h8.le
    (mul_nonneg h8.le hD.le) hH0 (mul_nonneg hr hJ) hc hw' ?_
  apply ae_of_all
  intro z
  have hbox := h.2.2.2.1 z.1
  have hb := box_pos hm hbox z.2
  have hy := young_density (h.2.1 z) hb ((1 + ‖z.2‖ ^ 2) / (8 * B))
  have ht := tilted_upper hB hu hbox z.2 1
  have hh : ((1 + ‖z.2‖ ^ 2) / (8 * B)) * g z ≤ cost g S z + D * w z.2 := by
    unfold cost D w
    linarith
  rw [ang_sq]
  calc
    _ = 8 * B * (((1 + ‖z.2‖ ^ 2) / (8 * B)) * g z) := by
      field_simp
      <;> ring
    _ ≤ 8 * B * (cost g S z + D * w z.2) :=
      mul_le_mul_of_nonneg_left hh h8.le
    _ = _ := by
      simp only [Function.comp_apply]
      ring

private lemma tail_uniform {m B H A lam : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hA : 0 < A) (hu : Upper m B A)
    (hl : 8 * B ≤ lam) (hl' : 2 * Real.log A ≤ lam)
    {g : Phase → ℝ} {S : ℝ → State} (h : Fits m B H g S) :
    (∫⁻ z : Phase, ENNReal.ofReal
      ((lam + ‖z.2‖ ^ 2) * max (g z - tailGauss B lam z.2) 0)) ≤
      ENNReal.ofReal (8 * B * H) := by
  have hB0 : 0 < B := by linarith
  have h8 : 0 < 8 * B := by positivity
  have hH0 : 0 ≤ H := by linarith
  have hlam : 0 < lam := h8.trans_le hl
  have hdiv : lam / (8 * B) ≤ lam / 2 := by
    exact div_le_div_of_nonneg_left hlam.le (by norm_num) (by linarith)
  have hcoef : A * Real.exp (lam / (8 * B)) ≤ Real.exp lam := by
    calc
      _ = Real.exp (Real.log A + lam / (8 * B)) := by
        rw [Real.exp_add, Real.exp_log hA]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [show 8 * B * H = 8 * B * H + 0 * H by ring]
  refine linear_bound
    (u := fun z => (lam + ‖z.2‖ ^ 2) * max (g z - tailGauss B lam z.2) 0)
    h.2.2.1 h.2.2.1 h8.le (le_refl 0) hH0 hH0
    h.2.2.2.2 h.2.2.2.2 ?_
  apply ae_of_all
  intro z
  have hbox := h.2.2.2.1 z.1
  have hb := box_pos hm hbox z.2
  have hs : 1 ≤ (lam + ‖z.2‖ ^ 2) / (8 * B) := by
    apply (le_div_iff₀ h8).mpr
    nlinarith [sq_nonneg ‖z.2‖]
  have hgau : (S z.1).gas z.2 * Real.exp ((lam + ‖z.2‖ ^ 2) / (8 * B)) ≤
      tailGauss B lam z.2 := by
    refine (tilted_upper hB hu hbox z.2 lam).trans ?_
    unfold tailGauss
    rw [show -(1 / (8 * B)) * ‖z.2‖ ^ 2 = -(‖z.2‖ ^ 2 / (8 * B)) by ring]
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
  have hd := density_above (h.2.1 z) hb hs hgau
  rw [zero_mul, add_zero]
  calc
    _ = 8 * B * (((lam + ‖z.2‖ ^ 2) / (8 * B)) *
        max (g z - tailGauss B lam z.2) 0) := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd h8.le

private lemma mass_floor {m B H : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H) :
    ∃ ℓ ≥ (1 : ℝ), ∀ (g : Phase → ℝ) (S : ℝ → State), Fits m B H g S →
      ∀ a, ENNReal.ofReal 1 ≤
        ∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (g z) := by
  obtain ⟨L, hL, hlow⟩ := uniform_lower hm hB
  let V := Metric.ball (0 : Vec3) 1
  let v := (volume V).toReal
  have hVpos : 0 < volume V := by
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hVfin : volume V ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Vec3) 1).measure_lt_top
  have hv : 0 < v := ENNReal.toReal_pos hVpos.ne' hVfin
  have hVeq : volume V = ENNReal.ofReal v := (ENNReal.ofReal_toReal hVfin).symm
  let ℓ := max 1 ((H + 2) / (L * v))
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ0 : 0 < ℓ := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hbig : H + 2 ≤ L / 2 * (2 * ℓ * v) := by
    have h' : (H + 2) / (L * v) ≤ ℓ := le_max_right _ _
    have h'' := (div_le_iff₀ (mul_pos hL hv)).mp h'
    nlinarith
  refine ⟨ℓ, hℓ, ?_⟩
  intro g S h a
  by_contra hn
  have hsmall := (lt_of_not_ge hn).le
  let s := Icc a (a + 2 * ℓ) ×ˢ V
  let t := Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3)
  have hs : MeasurableSet s := measurableSet_Icc.prod Metric.isOpen_ball.measurableSet
  have hst : s ⊆ t := by
    intro z hz
    exact ⟨hz.1, mem_univ _⟩
  have hg' : (∫⁻ z in s, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal 1 :=
    restricted_bound (Measure.restrict_mono hst le_rfl) hsmall
  have hc : (∫⁻ z in s, ENNReal.ofReal (cost g S z)) ≤ ENNReal.ofReal H :=
    restricted_bound Measure.restrict_le_self h.2.2.2.2
  have hi : (∫⁻ _z in s, ENNReal.ofReal (L / 2)) ≤
      ENNReal.ofReal (1 * H + 1 * 1) := by
    refine linear_bound (u := fun _ => L / 2) h.2.2.1 h.1
      zero_le_one zero_le_one hH0 zero_le_one hc hg' ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    have hbox := h.2.2.2.1 z.1
    have h1 := hlow (S z.1) hbox z.2 hz.2
    have h2 := density_lower (h.2.1 z) (box_pos hm hbox z.2)
    unfold cost
    linarith
  have hvol : volume s = ENNReal.ofReal (2 * ℓ * v) := by
    unfold s
    rw [rect_measure, hVeq, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ℓ)]
  rw [lintegral_const, Measure.restrict_apply_univ, hvol,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ L / 2)] at hi
  have hi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hi'
  linarith

/-- **The gas in an interval** (the first step in the proof of Proposition 4.3). Relative to Maxwellians with parameters in a
box, which may depend on `x`, the entropy is at most `H₁`. Then the gas in intervals of a fixed length `2 ℓ` has bounded
energy, at least a certain mass, little mass at large velocities or near a plane `v₁ = b`, little mass in short intervals,
and little mass above a large Gaussian. -/
theorem gas_in_interval {m B H₁ : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ ℓ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (g : Phase → ℝ) (S : ℝ → State), Measurable g → (∀ z, 0 ≤ g z) →
      Measurable (fun z : Phase => (S z.1).gas z.2) → (∀ x, (S x).InBox m B) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal H₁ →
        (∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤ ENNReal.ofReal C) ∧
        (∀ a, ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (g z)) ∧
        (∀ lam ≥ C, (∫⁻ z : Phase, ENNReal.ofReal ((lam + ‖z.2‖ ^ 2) * max (g z - tailGauss B lam z.2) 0)) ≤
          ENNReal.ofReal C) := by
  obtain ⟨A, hA, hu⟩ := uniform_upper hm hB
  obtain ⟨ℓ, hℓ, hlower⟩ := mass_floor hm hB hH
  obtain ⟨E, hE, henergy⟩ :=
    energy_uniform hm hB hH hA hu (r := 2 * ℓ) (by linarith)
  let C := max 1 (max E (max (8 * B * H₁) (max (8 * B) (2 * Real.log A))))
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : max E (max (8 * B * H₁) (max (8 * B) (2 * Real.log A))) ≤ C :=
    le_max_right _ _
  have hCE : E ≤ C := (le_max_left _ _).trans hC'
  have hC'' : max (8 * B * H₁) (max (8 * B) (2 * Real.log A)) ≤ C :=
    (le_max_right _ _).trans hC'
  have hCH : 8 * B * H₁ ≤ C := (le_max_left _ _).trans hC''
  have hCt : max (8 * B) (2 * Real.log A) ≤ C := (le_max_right _ _).trans hC''
  refine ⟨ℓ, hℓ, C, hC, ?_⟩
  intro g S hg hg0 hM hbox hent
  have h := fits_of hg hg0 hM hbox hent
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (henergy g S h a).trans (ENNReal.ofReal_le_ofReal hCE)
  · intro a
    have hi : C⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ (by linarith : 0 < C)).mpr (by linarith)
    exact (ENNReal.ofReal_le_ofReal hi).trans (hlower g S h a)
  · intro lam hlam
    have h1 : 8 * B ≤ lam := (le_max_left _ _).trans (hCt.trans hlam)
    have h2 : 2 * Real.log A ≤ lam := (le_max_right _ _).trans (hCt.trans hlam)
    exact (tail_uniform hm hB hH hA hu h1 h2 h).trans (ENNReal.ofReal_le_ofReal hCH)

private lemma slab_measurable (b k : ℝ) :
    MeasurableSet {v : Vec3 | |v 0 - b| < k} := by
  have hc : Continuous (fun v : Vec3 => v 0) := by
    simpa only [inner_stdBasis_left] using
      (show Continuous (fun v : Vec3 => inner ℝ (stdBasis 0) v) by fun_prop)
  exact (isOpen_lt (hc.sub continuous_const).abs continuous_const).measurableSet

private lemma slab_packing {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ k > (0 : ℝ), ∀ b : ℝ,
      volume (Metric.closedBall (0 : Vec3) R ∩ {v : Vec3 | |v 0 - b| < k}) ≤
        ENNReal.ofReal q := by
  let U := Metric.closedBall (0 : Vec3) (R + 1)
  have hfin : volume U ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) (R + 1)).measure_lt_top.ne
  obtain ⟨N, hN⟩ := exists_nat_gt ((volume U).toReal / q)
  have hn : 0 < (N : ℝ) :=
    lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg hq.le) hN
  let k := (1 / (N : ℝ)) / 2
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, ?_⟩
  intro b
  let V := Metric.closedBall (0 : Vec3) R ∩ {v : Vec3 | |v 0 - b| < k}
  let shift : Fin N → Vec3 := fun i => ((i.val : ℝ) / (N : ℝ)) • e1
  let T : Fin N → Set Vec3 := fun i => (fun v : Vec3 => v + shift i) ⁻¹' V
  have hV : MeasurableSet V :=
    measurableSet_closedBall.inter (slab_measurable b k)
  have hT : ∀ i, MeasurableSet (T i) := by
    intro i
    exact hV.preimage (measurable_id.add measurable_const)
  have hvol : ∀ i, volume (T i) = volume V := by
    intro i
    unfold T
    rw [measure_preimage_add_right]
  have hshift : ∀ i, ‖shift i‖ ≤ 1 := by
    intro i
    have hi : (i.val : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
    unfold shift
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      e1, stdBasis_norm, mul_one]
    exact (div_le_iff₀ hn).mpr (by linarith)
  have hsub : (⋃ i, T i) ⊆ U := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    have hv' : v + shift i ∈ V := hi
    have hvR : ‖v + shift i‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv'.1
    change dist v 0 ≤ R + 1
    rw [dist_zero_right]
    calc
      ‖v‖ = ‖v + shift i - shift i‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v + shift i‖ + ‖shift i‖ := norm_sub_le _ _
      _ ≤ R + 1 := add_le_add hvR (hshift i)
  have hcoord (i : Fin N) (v : Vec3) (hv : v ∈ T i) :
      |v 0 + (i.val : ℝ) / (N : ℝ) - b| < k := by
    have hv' : v + shift i ∈ V := hv
    have hv'' := hv'.2
    change |v 0 + ((i.val : ℝ) / (N : ℝ)) * stdBasis 0 0 - b| < k at hv''
    simpa only [stdBasis_apply, if_true, mul_one] using hv''
  have hsep {i j : Fin N} (hij : i < j) : Disjoint (T i) (T j) := by
    refine Set.disjoint_left.mpr ?_
    intro v hi hj
    have hi' := abs_lt.mp (hcoord i v hi)
    have hj' := abs_lt.mp (hcoord j v hj)
    have hstep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hdiff :
        (i.val : ℝ) / (N : ℝ) + 2 * k ≤ (j.val : ℝ) / (N : ℝ) := by
      rw [show 2 * k = 1 / (N : ℝ) by unfold k; ring, ← add_div]
      exact div_le_div_of_nonneg_right hstep hn.le
    linarith [hi'.1, hj'.2]
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hsep hij
    · exact (hsep hij).symm
  have hbound : volume (⋃ i, T i) ≤ volume U := measure_mono hsub
  rw [measure_iUnion hdis hT, tsum_fintype] at hbound
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hbound
  change volume V ≤ ENNReal.ofReal q
  by_contra hnot
  have hqV : ENNReal.ofReal q ≤ volume V := (lt_of_not_ge hnot).le
  have hmul : ENNReal.ofReal ((N : ℝ) * q) ≤ volume U := by
    rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast]
    refine le_trans ?_ hbound
    gcongr
  have hreal := ENNReal.toReal_mono hfin hmul
  rw [ENNReal.toReal_ofReal (mul_nonneg hn.le hq.le)] at hreal
  exact (not_le_of_gt ((div_lt_iff₀ hq).mp hN)) hreal

private lemma mass_on_region {m B H A E δ R q : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hA : 0 < A) (hu : Upper m B A) (hE : 0 ≤ E)
    (hδ : 0 < δ) (hR : 1 / δ ≤ R) (hq : 0 ≤ q)
    {g : Phase → ℝ} {S : ℝ → State} (h : Fits m B H g S)
    {s t : Set Phase} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : (∫⁻ z in s, ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤ ENNReal.ofReal E)
    (htv : volume t ≤ ENNReal.ofReal q)
    (hin : ∀ z ∈ s, ‖z.2‖ ≤ R → z ∈ t) :
    (∫⁻ z in s, ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal (δ * (E + H) + (δ * (A * Real.exp (1 / δ))) * q) := by
  let w : Phase → ℝ := fun z => ang z.2 ^ 2 * g z
  let W : Phase → ℝ := fun z => w z + cost g S z
  let i : Phase → ℝ := t.indicator (fun _ => (1 : ℝ))
  let D := δ * (A * Real.exp (1 / δ))
  have hD : 0 < D := by unfold D; positivity
  have hH0 : 0 ≤ H := by linarith
  have hB0 : 0 < B := by linarith
  have hg := h.1
  have hw : Measurable w := by
    unfold w ang angR
    fun_prop
  have hW : Measurable W := hw.add h.2.2.1
  have hi : Measurable i := measurable_const.indicator ht
  have hc : (∫⁻ z in s, ENNReal.ofReal (cost g S z)) ≤ ENNReal.ofReal H :=
    restricted_bound Measure.restrict_le_self h.2.2.2.2
  have hW' : (∫⁻ z in s, ENNReal.ofReal (W z)) ≤ ENNReal.ofReal (E + H) := by
    rw [show E + H = 1 * E + 1 * H by ring]
    refine linear_bound (u := W) hw h.2.2.1 zero_le_one zero_le_one
      hE hH0 he hc ?_
    apply ae_of_all
    intro z
    simp only [W, one_mul, le_refl]
  have hi' : (∫⁻ z in s, ENNReal.ofReal (i z)) ≤ ENNReal.ofReal q := by
    have hi'' : (∫⁻ z : Phase, ENNReal.ofReal (i z)) ≤ ENNReal.ofReal q := by
      have hi_eq : (fun z => ENNReal.ofReal (i z)) =
          t.indicator (fun _ : Phase => (1 : ℝ≥0∞)) := by
        funext z
        by_cases hz : z ∈ t <;> simp [i, hz]
      rw [hi_eq, lintegral_indicator ht, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
      exact htv
    exact restricted_bound Measure.restrict_le_self hi''
  refine linear_bound (u := g) hW hi hδ.le hD.le (add_nonneg hE hH0) hq
    hW' hi' ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  have hg0 := h.2.1 z
  have hw0 : 0 ≤ w z := mul_nonneg (sq_nonneg _) hg0
  have hc0 := cost_nonneg hm h z
  have hi0 : 0 ≤ i z := by
    by_cases hzt : z ∈ t <;> simp [i, hzt]
  by_cases hv : ‖z.2‖ ≤ R
  · have hzi : i z = 1 := indicator_of_mem (hin z hz hv) _
    have hbox := h.2.2.2.1 z.1
    have hb := box_pos hm hbox z.2
    have hgas : (S z.1).gas z.2 ≤ A := by
      refine (hu _ hbox _).trans ?_
      have hexp : Real.exp (-(‖z.2‖ ^ 2 / (4 * B))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      exact (mul_le_mul_of_nonneg_left hexp hA.le).trans (by rw [mul_one])
    have hy := young_density hg0 hb (1 / δ)
    have hb' := mul_le_mul_of_nonneg_right hgas (Real.exp_pos (1 / δ)).le
    have hy' : g z * (1 / δ) ≤ cost g S z + A * Real.exp (1 / δ) := by
      unfold cost
      linarith
    rw [hzi, mul_one]
    calc
      g z = δ * (g z * (1 / δ)) := by
        field_simp
      _ ≤ δ * (cost g S z + A * Real.exp (1 / δ)) :=
        mul_le_mul_of_nonneg_left hy' hδ.le
      _ ≤ δ * W z + D := by
        unfold W D
        nlinarith only [mul_nonneg hδ.le hw0]
  · have hv' : R < ‖z.2‖ := lt_of_not_ge hv
    have hang : ‖z.2‖ ≤ ang z.2 ^ 2 := by
      exact (norm_le_ang z.2).trans (by nlinarith [one_le_ang z.2])
    have hlarge : 1 / δ ≤ ang z.2 ^ 2 := hR.trans (hv'.le.trans hang)
    have hlarge' := (div_le_iff₀ hδ).mp hlarge
    have hwg : g z ≤ δ * w z := by
      unfold w
      nlinarith only [mul_le_mul_of_nonneg_right hlarge' hg0]
    unfold W
    nlinarith only [hwg, mul_nonneg hδ.le hc0, mul_nonneg hD.le hi0]

/-- The parts of the mass that are uniformly small. -/
theorem small_masses {m B H₁ ℓ : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) (hℓ : 1 ≤ ℓ) :
    ∀ κ₁ > (0 : ℝ), ∃ R₁ ≥ (1 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (g : Phase → ℝ) (S : ℝ → State), Measurable g →
      (∀ z, 0 ≤ g z) → Measurable (fun z : Phase => (S z.1).gas z.2) → (∀ x, (S x).InBox m B) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal H₁ →
        (∀ a b, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ {v : Vec3 | R₁ < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (g z)) ≤
          ENNReal.ofReal κ₁) ∧
        (∀ a, (∫⁻ z in Icc a (a + κ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (g z)) ≤ ENNReal.ofReal κ₁) := by
  intro κ₁ hκ₁
  obtain ⟨A, hA, hu⟩ := uniform_upper hm hB
  have hℓ0 : 0 < ℓ := by linarith
  have hH0 : 0 < H₁ := by linarith
  have hlen : 0 < 2 * ℓ := by positivity
  obtain ⟨E, hE, henergy⟩ := energy_uniform hm hB hH hA hu hlen.le
  let δ := κ₁ / (E + H₁ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let D := δ * (A * Real.exp (1 / δ))
  have hD : 0 < D := by unfold D; positivity
  let q := δ / D
  have hq : 0 < q := div_pos hδ hD
  let R := max 1 (1 / δ)
  have hR : 1 ≤ R := le_max_left _ _
  have hR' : 1 / δ ≤ R := le_max_right _ _
  have hsize : δ * (E + H₁) + (δ * (A * Real.exp (1 / δ))) * q ≤ κ₁ := by
    have hDq : D * q = δ := by
      unfold q
      field_simp
    change δ * (E + H₁) + D * q ≤ κ₁
    refine le_of_eq ?_
    calc
      _ = δ * (E + H₁ + 1) := by rw [hDq]; ring
      _ = κ₁ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k₀, hk₀, hslab⟩ :=
    slab_packing hR (div_pos hq hlen)
  let V := Metric.closedBall (0 : Vec3) R
  let v := (volume V).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hvfin : volume V ≠ ⊤ :=
    (isCompact_closedBall (0 : Vec3) R).measure_lt_top.ne
  have hveq : volume V = ENNReal.ofReal v := (ENNReal.ofReal_toReal hvfin).symm
  let κ := min (min (1 / 2) k₀) (q / (v + 1))
  have hκ : 0 < κ := by
    unfold κ
    exact lt_min (lt_min (by norm_num) hk₀) (by positivity)
  have hκhalf : κ ≤ 1 / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hκ0 : κ ≤ k₀ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hκv : κ ≤ q / (v + 1) := min_le_right _ _
  have hκv' : κ * v ≤ q := by
    have hh := (le_div_iff₀ (by positivity : 0 < v + 1)).mp hκv
    nlinarith
  refine ⟨R, hR, κ, ⟨hκ, by linarith⟩, ?_⟩
  intro g S hg hg0 hM hbox hent
  have h := fits_of hg hg0 hM hbox hent
  constructor
  · intro a b
    let s := Icc a (a + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}
    let t := Icc a (a + 2 * ℓ) ×ˢ (V ∩ {v : Vec3 | |v 0 - b| < k₀})
    have hs : MeasurableSet s := by
      apply measurableSet_Icc.prod
      have hfar : MeasurableSet {v : Vec3 | R < ‖v‖} :=
        (isOpen_lt continuous_const continuous_id.norm).measurableSet
      exact hfar.union (slab_measurable b κ)
    have ht : MeasurableSet t :=
      measurableSet_Icc.prod (measurableSet_closedBall.inter (slab_measurable b k₀))
    have hsub : s ⊆ Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3) := by
      intro z hz
      exact ⟨hz.1, mem_univ _⟩
    have he : (∫⁻ z in s, ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤
        ENNReal.ofReal E :=
      restricted_bound (Measure.restrict_mono hsub le_rfl) (henergy g S h a)
    have htv : volume t ≤ ENNReal.ofReal q := by
      unfold t V
      rw [rect_measure]
      calc
        _ ≤ ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal (q / (2 * ℓ)) := by
          gcongr
          exact hslab b
        _ = ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_mul hlen.le]
          congr 1
          field_simp
    have hin : ∀ z ∈ s, ‖z.2‖ ≤ R → z ∈ t := by
      intro z hz hvz
      have hz' : R < ‖z.2‖ ∨ |z.2 0 - b| < κ := hz.2
      have hnear : |z.2 0 - b| < κ := hz'.resolve_left (not_lt.mpr hvz)
      refine ⟨hz.1, ?_, hnear.trans_le hκ0⟩
      simpa only [V, Metric.mem_closedBall, dist_zero_right] using hvz
    exact (mass_on_region hm hB hH hA hu hE hδ hR' hq.le h hs ht he htv hin).trans
      (ENNReal.ofReal_le_ofReal hsize)
  · intro a
    let s := Icc a (a + κ) ×ˢ (univ : Set Vec3)
    let t := Icc a (a + κ) ×ˢ V
    have hs : MeasurableSet s := measurableSet_Icc.prod MeasurableSet.univ
    have ht : MeasurableSet t := measurableSet_Icc.prod measurableSet_closedBall
    have hsub : s ⊆ Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3) := by
      intro z hz
      refine ⟨⟨hz.1.1, ?_⟩, mem_univ _⟩
      linarith [hz.1.2]
    have he : (∫⁻ z in s, ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤
        ENNReal.ofReal E :=
      restricted_bound (Measure.restrict_mono hsub le_rfl) (henergy g S h a)
    have htv : volume t ≤ ENNReal.ofReal q := by
      unfold t
      rw [rect_measure, hveq, ← ENNReal.ofReal_mul hκ.le]
      exact ENNReal.ofReal_le_ofReal hκv'
    have hin : ∀ z ∈ s, ‖z.2‖ ≤ R → z ∈ t := by
      intro z hz hvz
      refine ⟨hz.1, ?_⟩
      simpa only [V, Metric.mem_closedBall, dist_zero_right] using hvz
    exact (mass_on_region hm hB hH hA hu hE hδ hR' hq.le h hs ht he htv hin).trans
      (ENNReal.ofReal_le_ofReal hsize)

end GasFollowsEuler
