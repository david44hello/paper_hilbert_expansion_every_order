-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistenceAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# Two approximate solutions with small errors are close
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

section compare

variable {p η C c σ B τ δ₁ δ₂ r K : ℝ} {f₀ : Phase → ℝ} {k₁ h₁ k₂ h₂ : ℝ → Phase → ℝ}

/-- The balance along almost every free path. -/
lemma uH_path (r : ℝ) (h1 : IsApprox p B τ δ₁ σ f₀ k₁ h₁) (h2 : IsApprox p B τ δ₂ σ f₀ k₂ h₂) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) τ) :
    ∀ᵐ z : Phase ∂volume, uW r (tr t z).1 * (ang (tr t z).2 ^ 2 * |k₁ t (tr t z) - k₂ t (tr t z)|) =
      ∫ s in Ioc 0 t, uH r k₁ h₁ k₂ h₂ s (tr s z) := by
  filter_upwards [h1.mild, h2.mild] with z hz1 hz2
  let D : ℝ → ℝ := fun s => k₁ s (tr s z) - k₂ s (tr s z)
  let q : ℝ → ℝ := fun s => srcF k₁ h₁ s (tr s z) - srcF k₂ h₂ s (tr s z)
  let w : ℝ → ℝ := fun s => uW r (z.1 + s * z.2 0)
  let w' : ℝ → ℝ := fun s => uW' r (z.1 + s * z.2 0) * z.2 0
  have hq : IntervalIntegrable q volume 0 t := (hz1 t ht).1.sub (hz2 t ht).1
  have hD0 : D 0 = 0 := by simp only [D, tr_zero, h1.init, h2.init, sub_self]
  have hD : ∀ s ∈ Icc 0 t, D s = D 0 + ∫ r in (0 : ℝ)..s, q r := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans ht.2⟩
    have e1 := hz1 s hs'
    have e2 := hz2 s hs'
    rw [hD0, show (∫ r in (0 : ℝ)..s, q r) = (∫ r in (0 : ℝ)..s, srcF k₁ h₁ r (tr r z)) -
      ∫ r in (0 : ℝ)..s, srcF k₂ h₂ r (tr r z) from intervalIntegral.integral_sub e1.1 e2.1]
    simp only [D]
    rw [e1.2, e2.2]; ring
  have hw'c : Continuous w' := ((uW'_continuous r).comp (by fun_prop)).mul continuous_const
  have hw : ∀ s ∈ Icc 0 t, w s = w 0 + ∫ r in (0 : ℝ)..s, w' r := by
    intro s _
    have hd : ∀ y ∈ uIcc 0 s, HasDerivAt w (w' y) y := by
      intro y _
      have e1 : HasDerivAt (fun y : ℝ => z.1 + y * z.2 0) (z.2 0) y := by
        have e2 := ((hasDerivAt_id y).mul_const (z.2 0)).const_add z.1
        simpa using e2
      exact (uW_hasDerivAt r _).comp y e1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw'c.intervalIntegrable _ _)]
    ring
  have h := uniq_char ht.1 hq hD hD0 (hw'c.intervalIntegrable _ _) hw
  rw [intervalIntegral.integral_of_le ht.1] at h
  have hG : ∀ s, uH r k₁ h₁ k₂ h₂ s (tr s z) = ang z.2 ^ 2 * (sgn0 (D s) * q s * w s + |D s| * w' s) := fun s => rfl
  simp only [hG, integral_const_mul, ← h]
  change w t * (ang z.2 ^ 2 * |D t|) = _
  ring

lemma uX_tr (r a : ℝ) (f g : ℝ → Phase → ℝ) (t : ℝ) :
    uX r f g t = ∫ z : Phase, uW r (tr a z).1 * (ang (tr a z).2 ^ 2 * |f t (tr a z) - g t (tr a z)|) :=
  ((uShift_mp a).integral_comp (uShift a).measurableEmbedding
    (fun z : Phase => uW r z.1 * (ang z.2 ^ 2 * |f t z - g t z|))).symm

lemma uH_path_meas (r : ℝ) (h1 : IsApprox p B τ δ₁ σ f₀ k₁ h₁) (h2 : IsApprox p B τ δ₂ σ f₀ k₂ h₂) :
    Measurable (fun q : ℝ × Phase => uH r k₁ h₁ k₂ h₂ q.1 (tr q.1 q.2)) := by
  have e1 := (uH_measurable r h1.k_field.meas h1.h_field.meas h2.k_field.meas h2.h_field.meas).comp
    (measurable_fst.prodMk tr_meas2)
  exact e1

/-- The hypotheses on the errors, with one constant for all times. -/
def ErrLe (K r τ δ : ℝ) (k h : ℝ → Phase → ℝ) : Prop := ∀ s ∈ Icc (0 : ℝ) τ,
  (∫⁻ y : Phase, ENNReal.ofReal (uW r y.1 * (ang y.2 ^ 2 * |errF k h s y|))) ≤ ENNReal.ofReal (r * Real.pi * (K * δ))

lemma uH_prod_integrable (hp : 6 < p) (hB : 0 ≤ B) (hr : 1 ≤ r) (h1 : IsApprox p B τ δ₁ σ f₀ k₁ h₁)
    (h2 : IsApprox p B τ δ₂ σ f₀ k₂ h₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hK : 0 ≤ K)
    (he1 : ErrLe K r τ δ₁ k₁ h₁) (he2 : ErrLe K r τ δ₂ k₂ h₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    Integrable (fun q : ℝ × Phase => uH r k₁ h₁ k₂ h₂ q.1 (tr q.1 q.2)) ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hm := uH_path_meas r h1 h2
  let M : ℝ≥0∞ := ENNReal.ofReal (r * Real.pi) * uKc p B + ENNReal.ofReal (r * Real.pi * (K * (δ₁ + δ₂)))
  have hfin : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (uKc_lt_top hp), ENNReal.ofReal_lt_top⟩
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [MeasureTheory.lintegral_prod _ hm.eNorm.aemeasurable]
  have hle : (∫⁻ s in Ioc 0 t, ∫⁻ z : Phase, ‖uH r k₁ h₁ k₂ h₂ s (tr s z)‖ₑ) ≤ ∫⁻ _ in Ioc 0 t, M := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have e1 := (uH_integral (r := r) hp hB hr h1 h2 hs' hδ₁ hδ₂ hK (he1 s hs') (he2 s hs')).2.1
    have hsm : Measurable (uH r k₁ h₁ k₂ h₂ s) := by
      have e3 := (uH_measurable r h1.k_field.meas h1.h_field.meas h2.k_field.meas h2.h_field.meas).comp
        (measurable_const.prodMk measurable_id : Measurable fun y : Phase => (s, y))
      exact e3
    have e2 := (tr_mp s).lintegral_comp hsm.eNorm
    exact e2.le.trans e1
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hfin measure_Ioc_lt_top

lemma uX_gronwall (hp : 6 < p) (hB : 0 ≤ B) (hr : 1 ≤ r) (h1 : IsApprox p B τ δ₁ σ f₀ k₁ h₁)
    (h2 : IsApprox p B τ δ₂ σ f₀ k₂ h₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hK : 0 ≤ K)
    (he1 : ErrLe K r τ δ₁ k₁ h₁) (he2 : ErrLe K r τ δ₂ k₂ h₂) (hτ : 0 ≤ τ) :
    ∀ t ∈ Icc (0 : ℝ) τ, uX r k₁ k₂ t ≤
      (2 * B * Real.pi * uTail p r + r * Real.pi * (K * (δ₁ + δ₂))) * τ *
        Real.exp ((4 * B * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * τ) := by
  have hpi := Real.pi_pos
  have hr0 : 0 < r := by linarith
  have hI3 : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 3)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hI2 : 0 ≤ ∫ v : Vec3, ang v ^ (-(p - 2)) := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  obtain ⟨A, hA, hA0⟩ : ∃ A : ℝ, A = 4 * B * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1 ∧ 0 ≤ A := ⟨_, rfl, by positivity⟩
  have htail := uTail_nonneg p r
  obtain ⟨E, hE, hE0⟩ : ∃ E : ℝ, E = 2 * B * Real.pi * uTail p r + r * Real.pi * (K * (δ₁ + δ₂)) ∧ 0 ≤ E :=
    ⟨_, rfl, by positivity⟩
  have hbd : ∀ s ∈ Icc (0 : ℝ) τ, 0 ≤ uX r k₁ k₂ s ∧
      uX r k₁ k₂ s ≤ (r * Real.pi) * (2 * B * ∫ v : Vec3, ang v ^ (-(p - 2))) := fun s hs =>
    (uX_integrable (r := r) hp hB hr h1.k_field.meas h2.k_field.meas (h1.k_field.bound s hs) (h2.k_field.bound s hs)).2
  have hXm := uX_measurable r h1.k_field.meas h2.k_field.meas
  have hstep : ∀ t ∈ Icc (0 : ℝ) τ, uX r k₁ k₂ t ≤ E * τ + A * ∫ s in (0 : ℝ)..t, uX r k₁ k₂ s := by
    intro t ht
    have hGi := uH_prod_integrable (r := r) hp hB hr h1 h2 hδ₁ hδ₂ hK he1 he2 ht
    have hX : uX r k₁ k₂ t = ∫ s in Ioc 0 t, ∫ z : Phase, uH r k₁ h₁ k₂ h₂ s (tr s z) := by
      rw [uX_tr r t, integral_congr_ae (uH_path r h1 h2 ht)]
      exact (integral_integral_swap (f := fun s z => uH r k₁ h₁ k₂ h₂ s (tr s z)) hGi).symm
    have hXii : IntervalIntegrable (uX r k₁ k₂) volume 0 t := by
      refine uniq_ii hXm (C := (r * Real.pi) * (2 * B * ∫ v : Vec3, ang v ^ (-(p - 2)))) ht.1 fun s hs => ?_
      have e1 := hbd s ⟨hs.1, hs.2.trans ht.2⟩
      rw [abs_of_nonneg e1.1]; exact e1.2
    have hXi : Integrable (uX r k₁ k₂) (volume.restrict (Ioc 0 t)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hXii
    have hci : Integrable (fun _ : ℝ => E) (volume.restrict (Ioc 0 t)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle : (∫ s in Ioc 0 t, ∫ z : Phase, uH r k₁ h₁ k₂ h₂ s (tr s z)) ≤
        ∫ s in Ioc 0 t, (A * uX r k₁ k₂ s + E) := by
      refine integral_mono_ae hGi.integral_prod_left ((hXi.const_mul _).add hci) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2.trans ht.2⟩
      have e1 := (uH_integral (r := r) hp hB hr h1 h2 hs' hδ₁ hδ₂ hK (he1 s hs') (he2 s hs')).2.2
      have e2 := (uShift_mp s).integral_comp (uShift s).measurableEmbedding (uH r k₁ h₁ k₂ h₂ s)
      rw [← hA, ← hE] at e1
      exact e2.le.trans e1
    rw [hX, intervalIntegral.integral_of_le ht.1]
    refine hle.trans ?_
    rw [integral_add (hXi.const_mul _) hci, integral_const_mul, setIntegral_const, smul_eq_mul]
    have hvol : volume.real (Ioc 0 t) = t := by
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1]), sub_zero]
    rw [hvol]
    have e3 : t * E ≤ E * τ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hE0
    linarith
  intro t ht
  rw [← hA, ← hE]
  have h3 := uniq_gronwall (K := E * τ) hτ (by positivity) hA0 (by positivity) hXm hbd hstep t ht
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hA0

end compare

/-- **Two approximate solutions with the same datum are close** if their errors are small. -/
theorem approx_close {p σ B τ : ℝ} (hp : 6 < p) (hσ : 6 < σ) (hσp : σ ≤ p) (hB : 0 ≤ B) (hτ : 0 < τ) :
    ∀ e > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ (δ₁ δ₂ : ℝ) (f₀ : Phase → ℝ) (k₁ h₁ k₂ h₂ : ℝ → Phase → ℝ),
      0 ≤ δ₁ → δ₁ ≤ δ₀ → 0 ≤ δ₂ → δ₂ ≤ δ₀ → IsApprox p B τ δ₁ σ f₀ k₁ h₁ → IsApprox p B τ δ₂ σ f₀ k₂ h₂ →
        ∀ t ∈ Icc (0 : ℝ) τ, uX 1 k₁ k₂ t ≤ e := by
  intro e he
  have hpi := Real.pi_pos
  obtain ⟨η, C, c, hc⟩ := exists_consts hp
  obtain ⟨K, hK, herr⟩ := errF_lintegral (B := B) hc hσ hσp hB
  let X := Real.exp ((4 * B * (∫ v : Vec3, ang v ^ (-(p - 3))) + 1) * τ)
  have hX : 0 < X := Real.exp_pos _
  -- the radius
  have hlim : Tendsto (fun n : ℕ => 2 * B * Real.pi * uTail p n * τ * X) atTop (𝓝 0) := by
    have h := (((uTail_tendsto hp).const_mul (2 * B * Real.pi)).mul_const τ).mul_const X
    simpa using h
  have hev := (hlim.eventually (gt_mem_nhds (half_pos he))).and (eventually_ge_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  -- the errors
  let Y := (n : ℝ) * Real.pi * K * 2 * τ * X
  have hY : 0 ≤ Y := by positivity
  refine ⟨e / 2 / (Y + 1), by positivity, ?_⟩
  intro δ₁ δ₂ f₀ k₁ h₁ k₂ h₂ hδ₁ hδ₁' hδ₂ hδ₂' h1 h2 t ht
  have e1 := herr τ δ₁ n f₀ k₁ h₁ hδ₁ hn0 h1
  have e2 := herr τ δ₂ n f₀ k₂ h₂ hδ₂ hn0 h2
  have h3 := uX_gronwall (r := n) hp hB hn h1 h2 hδ₁ hδ₂ hK e1 e2 hτ.le t ht
  have hmono : uX 1 k₁ k₂ t ≤ uX n k₁ k₂ t := by
    refine integral_mono (uX_integrable hp hB le_rfl h1.k_field.meas h2.k_field.meas (h1.k_field.bound t ht)
      (h2.k_field.bound t ht)).1 (uX_integrable hp hB hn h1.k_field.meas h2.k_field.meas (h1.k_field.bound t ht)
      (h2.k_field.bound t ht)).1 fun z => ?_
    exact mul_le_mul_of_nonneg_right (uW_mono hn z.1) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  refine hmono.trans (h3.trans ?_)
  have h4 : (n : ℝ) * Real.pi * (K * (δ₁ + δ₂)) * τ * X ≤ e / 2 := by
    have h5 : δ₁ + δ₂ ≤ 2 * (e / 2 / (Y + 1)) := by linarith
    calc (n : ℝ) * Real.pi * (K * (δ₁ + δ₂)) * τ * X = ((n : ℝ) * Real.pi * K * τ * X) * (δ₁ + δ₂) := by ring
      _ ≤ ((n : ℝ) * Real.pi * K * τ * X) * (2 * (e / 2 / (Y + 1))) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = Y * (e / 2 / (Y + 1)) := by simp only [Y]; ring
      _ ≤ (Y + 1) * (e / 2 / (Y + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = e / 2 := by field_simp
  change (2 * B * Real.pi * uTail p n + (n : ℝ) * Real.pi * (K * (δ₁ + δ₂))) * τ * X ≤ e
  have h6 : (2 * B * Real.pi * uTail p n + (n : ℝ) * Real.pi * (K * (δ₁ + δ₂))) * τ * X =
      2 * B * Real.pi * uTail p n * τ * X + (n : ℝ) * Real.pi * (K * (δ₁ + δ₂)) * τ * X := by ring
  rw [h6]
  linarith

end GasFollowsEuler.LocalAux
