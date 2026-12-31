-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import Mathlib.MeasureTheory.Integral.MeanInequalities

public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Auxiliary lemmas for the errors in the balance

Weighted integrals of functions with a bound for the norm, two-sided Gaussian bounds for the reference, Hölder's inequality in
the form of an interpolation, and the pointwise bound of `|g - M|` by the density of the relative entropy.
-/

namespace GasFollowsEuler.ErrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The weight -/

lemma cutRadius_ge_one {β t₀ t : ℝ} (hβ : 0 ≤ β) (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) : 1 ≤ cutRadius β t₀ t := by
  unfold cutRadius
  have h1 : 1 ≤ t₀ ^ β := Real.one_le_rpow ht₀ hβ
  have h2 : 1 ≤ Real.exp (β * (t - t₀)) := Real.one_le_exp (mul_nonneg hβ (by linarith))
  nlinarith

lemma measurable_ang : Measurable ang := by
  unfold ang angR; fun_prop

lemma continuous_ang : Continuous ang := by
  unfold ang angR; fun_prop

lemma ang_rpow_pos (v : Vec3) (k : ℝ) : 0 < ang v ^ k := Real.rpow_pos_of_pos (ang_pos v) k

lemma ang_rpow_mono (v : Vec3) {k l : ℝ} (h : k ≤ l) : ang v ^ k ≤ ang v ^ l :=
  Real.rpow_le_rpow_of_exponent_le (one_le_ang v) h

lemma ang_rpow_two (v : Vec3) : ang v ^ (2 : ℝ) = ang v ^ 2 := by
  rw [← Real.rpow_natCast]; norm_num

/-! ### Functions with a bound for the norm -/

lemma adm_ae {p W : ℝ} {g : Vec3 → ℝ} (hW : 0 ≤ W) (h : VelAdm p W g) : ∀ᵐ v : Vec3, g v ≤ W * ang v ^ (-p) := by
  filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
    (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))] with v hv
  have hle := le_trans hv h.bound
  have hreal := (ENNReal.ofReal_le_ofReal_iff hW).mp hle
  rw [abs_of_nonneg (h.nonneg v)] at hreal
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (ang_rpow_pos v p)]
  linarith

lemma adm_moment {p W k : ℝ} {g : Vec3 → ℝ} (hW : 0 ≤ W) (h : VelAdm p W g) (hk : k < p - 3) :
    Integrable (fun v => ang v ^ k * g v) ∧ (∫ v, ang v ^ k * g v) ≤ W * ∫ v, ang v ^ (-(p - k)) := by
  have hint : Integrable (fun v : Vec3 => W * ang v ^ (-(p - k))) :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - k)).const_mul W
  have hle : ∀ᵐ v : Vec3, ang v ^ k * g v ≤ W * ang v ^ (-(p - k)) := by
    filter_upwards [adm_ae hW h] with v hv
    calc ang v ^ k * g v ≤ ang v ^ k * (W * ang v ^ (-p)) :=
          mul_le_mul_of_nonneg_left hv (ang_rpow_pos v k).le
      _ = W * (ang v ^ k * ang v ^ (-p)) := by ring
      _ = W * ang v ^ (-(p - k)) := by rw [← Real.rpow_add (ang_pos v)]; congr 2; ring
  have hi : Integrable (fun v => ang v ^ k * g v) := by
    refine hint.mono' ((measurable_ang.pow_const k).mul h.meas).aestronglyMeasurable ?_
    filter_upwards [hle] with v hv
    rwa [Real.norm_of_nonneg (mul_nonneg (ang_rpow_pos v k).le (h.nonneg v))]
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hi hint hle

/-- A uniform form of `adm_moment`. -/
lemma adm_moment_unif {p k : ℝ} (hk : k < p - 3) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g →
      Integrable (fun v => ang v ^ k * g v) ∧ (∫ v, ang v ^ k * g v) ≤ C :=
  ⟨max 1 (W * ∫ v : Vec3, ang v ^ (-(p - k))), le_max_left _ _, fun _ hg =>
    ⟨(adm_moment hW hg hk).1, (adm_moment hW hg hk).2.trans (le_max_right _ _)⟩⟩

/-! ### Gaussian weights -/

lemma integrable_ang_exp (k : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => ang v ^ k * Real.exp (-(a * ang v ^ 2))) := by
  obtain ⟨K, hK, hKb⟩ := maxwellian_weighted_bound (|k| + 4) 1 (1 / (2 * a)) 0 (by positivity) one_pos (by positivity)
  set c0 : ℝ := (2 * Real.pi * (1 / (2 * a))) ^ (-(3 : ℝ) / 2) with hc0
  have hc0p : 0 < c0 := by positivity
  have hdom : Integrable (fun v : Vec3 => (K / c0) * ang v ^ (-4 : ℝ)) :=
    (integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((measurable_ang.pow_const k).mul (by have := measurable_ang; fun_prop)).aestronglyMeasurable
  · have hap := ang_pos v
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := hKb v
    have h2 : maxwellian 1 0 (1 / (2 * a)) v = c0 * Real.exp (-(a * ‖v‖ ^ 2)) := by
      unfold maxwellian
      rw [one_mul, sub_zero, ← hc0]
      congr 2
      field_simp
    rw [h2] at h1
    have h3 : Real.exp (-(a * ang v ^ 2)) ≤ Real.exp (-(a * ‖v‖ ^ 2)) := by
      apply Real.exp_le_exp.mpr
      rw [ang_sq]; nlinarith
    have h4 : ang v ^ k = ang v ^ (-4 : ℝ) * ang v ^ (k + 4) := by
      rw [← Real.rpow_add hap]; congr 1; ring
    have h5 : ang v ^ (k + 4) ≤ ang v ^ (|k| + 4) := ang_rpow_mono v (by linarith [le_abs_self k])
    rw [h4, mul_assoc, mul_comm (K / c0)]
    refine mul_le_mul_of_nonneg_left ?_ (ang_rpow_pos v _).le
    rw [le_div_iff₀ hc0p]
    calc ang v ^ (k + 4) * Real.exp (-(a * ang v ^ 2)) * c0
        ≤ ang v ^ (|k| + 4) * Real.exp (-(a * ‖v‖ ^ 2)) * c0 := by gcongr
      _ = ang v ^ (|k| + 4) * (c0 * Real.exp (-(a * ‖v‖ ^ 2))) := by ring
      _ ≤ K := h1

/-- Two-sided Gaussian bounds. -/
structure GasBd (K : ℝ) (M : Vec3 → ℝ) : Prop where
  meas : Measurable M
  lower : ∀ v, Real.exp (-(K * ang v ^ 2)) ≤ M v
  upper : ∀ v, M v ≤ K * Real.exp (-(K⁻¹ * ang v ^ 2))

lemma GasBd.pos {K : ℝ} {M : Vec3 → ℝ} (h : GasBd K M) (v : Vec3) : 0 < M v :=
  (Real.exp_pos _).trans_le (h.lower v)

lemma gas_moment (k : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ M : Vec3 → ℝ, GasBd K M →
      Integrable (fun v => ang v ^ k * M v) ∧ (∫ v, ang v ^ k * M v) ≤ C := by
  have hK0 : 0 < K := by linarith
  have hint : Integrable (fun v : Vec3 => K * (ang v ^ k * Real.exp (-(K⁻¹ * ang v ^ 2)))) :=
    (integrable_ang_exp k (inv_pos.mpr hK0)).const_mul K
  refine ⟨max 1 (∫ v : Vec3, K * (ang v ^ k * Real.exp (-(K⁻¹ * ang v ^ 2)))), le_max_left _ _, fun M hM => ?_⟩
  have hle : ∀ v : Vec3, ang v ^ k * M v ≤ K * (ang v ^ k * Real.exp (-(K⁻¹ * ang v ^ 2))) := fun v => by
    have := mul_le_mul_of_nonneg_left (hM.upper v) (ang_rpow_pos v k).le
    linarith
  have hi : Integrable (fun v => ang v ^ k * M v) := by
    refine hint.mono' ((measurable_ang.pow_const k).mul hM.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ang_rpow_pos v k).le (hM.pos v).le)]
    exact hle v
  exact ⟨hi, (integral_mono hi hint hle).trans (le_max_right _ _)⟩

lemma gas_two_sided {c : RefConst} (hc : c.Good) :
    ∃ K ≥ (1 : ℝ), ∀ τ u θ : ℝ, c.m ≤ τ → τ ≤ c.B → |u| ≤ c.B → c.m ≤ θ → θ ≤ c.B →
      GasBd K (maxwellian τ⁻¹ (u • e1) θ) := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hB0 : 0 < c.B := by linarith
  set c1 : ℝ := c.B⁻¹ * (2 * Real.pi * c.B) ^ (-(3 : ℝ) / 2) with hc1
  set c2 : ℝ := c.m⁻¹ * (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set K1 : ℝ := |Real.log c1| + (1 + c.B ^ 2) / c.m with hK1
  set K2 : ℝ := c2 * Real.exp (c.B + 1) with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  have hnorm : ‖e1‖ = 1 := stdBasis_norm 0
  refine ⟨1 + K1 + K2 + 4 * c.B, by linarith, fun τ u θ hτ1 hτ2 hu hθ1 hθ2 => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hθ0 : 0 < θ := by linarith
  set K : ℝ := 1 + K1 + K2 + 4 * c.B with hK
  have hK0 : 0 < K := by linarith
  have hun : ‖u • e1‖ ≤ c.B := by rw [norm_smul, hnorm, mul_one]; exact hu
  refine ⟨by unfold maxwellian; fun_prop, fun v => ?_, fun v => ?_⟩
  · unfold maxwellian
    have h1 : c1 ≤ τ⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
      rw [hc1]
      refine mul_le_mul (inv_anti₀ hτ0 hτ2) ?_ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    have h2 : ‖v - u • e1‖ ^ 2 / (2 * θ) ≤ (1 + c.B ^ 2) / c.m * ang v ^ 2 := by
      have h3 : ‖v - u • e1‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + c.B ^ 2) := by
        have := norm_sub_le v (u • e1)
        nlinarith [norm_nonneg v, norm_nonneg (u • e1), norm_nonneg (v - u • e1), sq_nonneg (‖v‖ - ‖u • e1‖)]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hm, ang_sq]
      have h4 : ‖v‖ ^ 2 + c.B ^ 2 ≤ (1 + c.B ^ 2) * (1 + ‖v‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖, sq_nonneg (c.B * ‖v‖)]
      calc ‖v - u • e1‖ ^ 2 * c.m ≤ (2 * (‖v‖ ^ 2 + c.B ^ 2)) * θ := by gcongr
        _ ≤ (2 * ((1 + c.B ^ 2) * (1 + ‖v‖ ^ 2))) * θ := by gcongr
        _ = _ := by ring
    have h5 : Real.exp (-(|Real.log c1| * ang v ^ 2)) ≤ c1 := by
      rw [← Real.le_log_iff_exp_le hc1p]
      have := one_le_ang v
      have h6 := neg_abs_le (Real.log c1)
      nlinarith [abs_nonneg (Real.log c1), mul_nonneg (abs_nonneg (Real.log c1)) (by nlinarith : (0:ℝ) ≤ ang v ^ 2 - 1)]
    calc Real.exp (-(K * ang v ^ 2)) ≤ Real.exp (-(K1 * ang v ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have : K1 ≤ K := by linarith
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (ang v))
          linarith
      _ = Real.exp (-(|Real.log c1| * ang v ^ 2)) * Real.exp (-((1 + c.B ^ 2) / c.m * ang v ^ 2)) := by
          rw [← Real.exp_add]; congr 1; rw [hK1]; ring
      _ ≤ (τ⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v - u • e1‖ ^ 2 / (2 * θ)) := by
          refine mul_le_mul (h5.trans h1) ?_ (Real.exp_pos _).le (by positivity)
          apply Real.exp_le_exp.mpr
          rw [neg_div]; linarith
  · unfold maxwellian
    have h1 : τ⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ c2 := by
      rw [hc2]
      refine mul_le_mul (inv_anti₀ hm hτ1) ?_ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    have h2 : (4 * c.B)⁻¹ * ang v ^ 2 - (c.B + 1) ≤ ‖v - u • e1‖ ^ 2 / (2 * θ) := by
      have h3 : ‖v‖ ^ 2 ≤ 2 * (‖v - u • e1‖ ^ 2 + c.B ^ 2) := by
        have : ‖v‖ ≤ ‖v - u • e1‖ + ‖u • e1‖ := by
          calc ‖v‖ = ‖(v - u • e1) + u • e1‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        nlinarith [norm_nonneg v, norm_nonneg (u • e1), norm_nonneg (v - u • e1), sq_nonneg (‖v - u • e1‖ - ‖u • e1‖)]
      have h4 : ‖v - u • e1‖ ^ 2 / (2 * c.B) ≤ ‖v - u • e1‖ ^ 2 / (2 * θ) := by gcongr
      refine le_trans ?_ h4
      rw [le_div_iff₀ (by positivity), ang_sq]
      have h5 : ((4 * c.B)⁻¹ * (1 + ‖v‖ ^ 2) - (c.B + 1)) * (2 * c.B) = (1 + ‖v‖ ^ 2) / 2 - 2 * c.B * (c.B + 1) := by
        field_simp; ring
      rw [h5]; nlinarith
    calc (τ⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) * Real.exp (-‖v - u • e1‖ ^ 2 / (2 * θ))
        ≤ c2 * Real.exp ((c.B + 1) + -((4 * c.B)⁻¹ * ang v ^ 2)) := by
          refine mul_le_mul h1 ?_ (Real.exp_pos _).le hc2p.le
          apply Real.exp_le_exp.mpr
          rw [neg_div]; linarith
      _ = K2 * Real.exp (-((4 * c.B)⁻¹ * ang v ^ 2)) := by rw [Real.exp_add, hK2]; ring
      _ ≤ K * Real.exp (-(K⁻¹ * ang v ^ 2)) := by
          refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le hK0.le
          apply Real.exp_le_exp.mpr
          have : K⁻¹ ≤ (4 * c.B)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          have := mul_le_mul_of_nonneg_right this (sq_nonneg (ang v))
          linarith

/-- The reference has two-sided Gaussian bounds that depend only on the constants. -/
lemma ref_gasBd {c : RefConst} (hc : c.Good) :
    ∃ K ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y,
      GasBd K (F.gas t y) := by
  obtain ⟨K, hK, h⟩ := gas_two_sided hc
  refine ⟨K, hK, fun t₀ T F A r hF t ht y => ?_⟩
  exact h _ _ _ (hF.box_τ t ht y).1 (hF.box_τ t ht y).2 (hF.box_u t ht y) (hF.box_θ t ht y).1 (hF.box_θ t ht y).2

/-! ### Hölder's inequality -/

lemma holder_interp {X : Type*} [MeasurableSpace X] {μ : Measure X} {u w : X → ℝ} (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x)
    (hui : Integrable u μ) (hwi : Integrable w μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Integrable (fun x => u x ^ a * w x ^ b) μ ∧
      (∫ x, u x ^ a * w x ^ b ∂μ) ≤ (∫ x, u x ∂μ) ^ a * (∫ x, w x ∂μ) ^ b := by
  have hnn : ∀ x, 0 ≤ u x ^ a * w x ^ b := fun x =>
    mul_nonneg (Real.rpow_nonneg (hu x) a) (Real.rpow_nonneg (hw x) b)
  have hm : AEStronglyMeasurable (fun x => u x ^ a * w x ^ b) μ :=
    ((hui.aestronglyMeasurable.aemeasurable.pow_const a).mul
      (hwi.aestronglyMeasurable.aemeasurable.pow_const b)).aestronglyMeasurable
  have hi : Integrable (fun x => u x ^ a * w x ^ b) μ := by
    refine ((hui.const_mul a).add (hwi.const_mul b)).mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hnn x)]
    exact Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hu x) (hw x) hab
  refine ⟨hi, ?_⟩
  have hU : 0 ≤ ∫ x, u x ∂μ := integral_nonneg hu
  have hV : 0 ≤ ∫ x, w x ∂μ := integral_nonneg hw
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun x => ENNReal.ofReal (u x))
    (g := fun x => ENNReal.ofReal (w x)) hui.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hwi.aestronglyMeasurable.aemeasurable.ennreal_ofReal ha.le hb.le hab
  rw [← ofReal_integral_eq_lintegral_ofReal hui (Eventually.of_forall hu),
    ← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hw),
    ENNReal.ofReal_rpow_of_nonneg hU ha.le, ENNReal.ofReal_rpow_of_nonneg hV hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hU a)] at key
  have h2 : (∫⁻ x, ENNReal.ofReal (u x) ^ a * ENNReal.ofReal (w x) ^ b ∂μ) =
      ENNReal.ofReal (∫ x, u x ^ a * w x ^ b ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hu x) a), ENNReal.ofReal_rpow_of_nonneg (hu x) ha.le,
      ENNReal.ofReal_rpow_of_nonneg (hw x) hb.le]
  rw [h2] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hU a) (Real.rpow_nonneg hV b))).mp key

/-! ### The density of the relative entropy -/

lemma relDensity_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b :=
  relEntropy_integrand_nonneg ha hb

lemma relDensity_hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : (√a - √b) ^ 2 ≤ relDensity a b := by
  unfold relDensity
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp [Real.sq_sqrt hb.le]
  · have hsa : 0 < √a := Real.sqrt_pos.mpr hap
    have hsb : 0 < √b := Real.sqrt_pos.mpr hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsb hsa)
    have h2 : Real.log (√b / √a) = -(1 / 2) * Real.log (a / b) := by
      rw [Real.log_div hsb.ne' hsa.ne', Real.log_div hap.ne' hb.ne', Real.log_sqrt hb.le, Real.log_sqrt hap.le]
      ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hap.le
    have h4 : a * (√b / √a - 1) = √a * √b - a := by
      nth_rewrite 1 [← Real.mul_self_sqrt ha]
      nth_rewrite 5 [← Real.mul_self_sqrt ha]
      field_simp
    rw [h4] at h3
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

/-- The bound of `|a - b|` by the density of the relative entropy, with a Gaussian weight `s = ⟨v⟩²`. -/
lemma pointwise_sq {K s a b : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 < b)
    (hbu : b ≤ K * Real.exp (-(K⁻¹ * s))) :
    s * |a - b| ≤ 50 * K ^ 2 * (relDensity a b + √(relDensity a b) * Real.exp (-((8 * K)⁻¹ * s))) := by
  have hK0 : 0 < K := by linarith
  have hh0 := relDensity_nonneg ha hb
  have hhel := relDensity_hellinger ha hb
  set h := relDensity a b with hdef
  set q := Real.exp (-((8 * K)⁻¹ * s)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := by
    rw [hq]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (8 * K)⁻¹ * s := by positivity
    linarith
  have hq8 : Real.exp (-(K⁻¹ * s)) = q ^ 8 := by
    rw [hq, ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
  have hsq : s * q ≤ 8 * K := by
    have h1 : (8 * K)⁻¹ * s ≤ Real.exp ((8 * K)⁻¹ * s) := by
      have := Real.add_one_le_exp ((8 * K)⁻¹ * s); linarith
    have h2 : Real.exp ((8 * K)⁻¹ * s) * q = 1 := by rw [hq, ← Real.exp_add]; simp
    have h3 : ((8 * K)⁻¹ * s) * q ≤ 1 := by rw [← h2]; gcongr
    have h4 : s * q = 8 * K * (((8 * K)⁻¹ * s) * q) := by field_simp
    rw [h4]; nlinarith
  rw [hq8] at hbu
  have hsb : √b ≤ K * q ^ 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hbu.trans ?_⟩
    have : K * q ^ 8 ≤ K ^ 2 * q ^ 8 := by gcongr; nlinarith
    calc K * q ^ 8 ≤ K ^ 2 * q ^ 8 := this
      _ = (K * q ^ 4) ^ 2 := by ring
  have hsa0 := Real.sqrt_nonneg a
  have hsb0 : 0 < √b := Real.sqrt_pos.mpr hb
  have haa := Real.mul_self_sqrt ha
  have hbb := Real.mul_self_sqrt hb.le
  have hsh0 := Real.sqrt_nonneg h
  have habs : |√a - √b| ≤ √h := Real.abs_le_sqrt hhel
  have hfac : |a - b| = |√a - √b| * (√a + √b) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ √a + √b), ← abs_mul]
    congr 1; nlinarith
  have hq3 : q ^ 3 ≤ q := by
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ q * 1 := by gcongr; exact pow_le_one₀ hq0.le hq1
      _ = q := mul_one q
  by_cases hc1 : a ≤ 2 * b
  · have h1 : √a ≤ 2 * √b := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith
    have h2 : |a - b| ≤ √h * (3 * (K * q ^ 4)) := by
      rw [hfac]
      refine mul_le_mul habs (by linarith) (by positivity) hsh0
    calc s * |a - b| ≤ s * (√h * (3 * (K * q ^ 4))) := by gcongr
      _ = 3 * K * √h * (s * q) * q ^ 3 := by ring
      _ ≤ 3 * K * √h * (8 * K) * q := by gcongr
      _ = 24 * K ^ 2 * (√h * q) := by ring
      _ ≤ 50 * K ^ 2 * (h + √h * q) := by
        have h5 : 0 ≤ √h * q := by positivity
        have h6 : 0 ≤ K ^ 2 := by positivity
        nlinarith [mul_nonneg h6 h5, mul_nonneg h6 hh0]
  · push Not at hc1
    have hab : |a - b| ≤ a := by rw [abs_of_nonneg (by linarith)]; linarith
    have h34 : √b ≤ 3 / 4 * √a := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith
    have h4 : √a ≤ 4 * √h := by
      have := le_abs_self (√a - √b); linarith
    have h16 : a ≤ 16 * h := by
      have hhh := Real.mul_self_sqrt hh0
      nlinarith
    by_cases hc2 : a ^ 2 ≤ b
    · have h5 : a ≤ √b := Real.le_sqrt_of_sq_le hc2
      have h6 : √a ≤ K * q ^ 2 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, (h5.trans hsb).trans ?_⟩
        calc K * q ^ 4 ≤ K ^ 2 * q ^ 4 := by gcongr; nlinarith
          _ = (K * q ^ 2) ^ 2 := by ring
      calc s * |a - b| ≤ s * (√a * √a) := by rw [haa]; gcongr
        _ ≤ s * (4 * √h * (K * q ^ 2)) := by gcongr
        _ = 4 * K * √h * (s * q) * q := by ring
        _ ≤ 4 * K * √h * (8 * K) * q := by gcongr
        _ = 32 * K ^ 2 * (√h * q) := by ring
        _ ≤ 50 * K ^ 2 * (h + √h * q) := by
          have h5 : 0 ≤ √h * q := by positivity
          have h6 : 0 ≤ K ^ 2 := by positivity
          nlinarith [mul_nonneg h6 h5, mul_nonneg h6 hh0]
    · push Not at hc2
      have hap : 0 < a := by linarith
      have h5 : Real.log b ≤ 2 * Real.log a := by
        have := Real.log_le_log hb hc2.le
        rw [Real.log_pow] at this; exact_mod_cast this
      have h6 : Real.log b ≤ K - K⁻¹ * s := by
        have h7 := Real.log_le_log hb hbu
        rw [← hq8, Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
        have h8 := Real.log_le_sub_one_of_pos hK0
        linarith
      have h9 : a * ((K⁻¹ * s - K) / 2 - 1) ≤ h := by
        rw [hdef]; unfold relDensity
        rw [Real.log_div hap.ne' hb.ne']
        have : a * ((K⁻¹ * s - K) / 2) ≤ a * (Real.log a - Real.log b) := by
          gcongr; linarith
        nlinarith
      have h10 : a * s = 2 * K * (a * ((K⁻¹ * s - K) / 2 - 1)) + 2 * K * (a * (K / 2 + 1)) := by
        field_simp; ring
      calc s * |a - b| ≤ a * s := by rw [mul_comm]; gcongr
        _ ≤ 2 * K * h + 2 * K * (16 * h * (K / 2 + 1)) := by rw [h10]; gcongr
        _ = (34 * K + 16 * K ^ 2) * h := by ring
        _ ≤ 50 * K ^ 2 * h := by
          have : 34 * K + 16 * K ^ 2 ≤ 50 * K ^ 2 := by nlinarith
          gcongr
        _ ≤ 50 * K ^ 2 * (h + √h * q) := by
          have h5 : 0 ≤ √h * q := by positivity
          gcongr; linarith

lemma relDensity_upper {K s a b W : ℝ} (hs : 1 ≤ s) (hK : 0 ≤ K) (hW : 1 ≤ W) (ha : 0 ≤ a) (haW : a ≤ W)
    (hbl : Real.exp (-(K * s)) ≤ b) : relDensity a b ≤ (W + K) * (s * a) + b := by
  have hb : 0 < b := (Real.exp_pos _).trans_le hbl
  unfold relDensity
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp
  · rw [Real.log_div hap.ne' hb.ne']
    have h1 := Real.log_le_sub_one_of_pos hap
    have h2 : -(K * s) ≤ Real.log b := (Real.le_log_iff_exp_le hb).mpr hbl
    have h3 : Real.log a - Real.log b ≤ (W + K) * s := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 ha
    nlinarith

lemma one_le_ang_sq (v : Vec3) : 1 ≤ ang v ^ 2 := by
  have := one_le_ang v; nlinarith

lemma measurable_relDensity {g M : Vec3 → ℝ} (hg : Measurable g) (hM : Measurable M) :
    Measurable fun v => relDensity (g v) (M v) := by
  unfold relDensity
  exact ((hg.mul (Real.measurable_log.comp (hg.div hM))).sub hg).add hM

lemma velEnt_bounds {p : ℝ} (hp : 6 < p) {K W : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g M : Vec3 → ℝ, VelAdm p W g → GasBd K M →
      Integrable (fun v => relDensity (g v) (M v)) ∧ 0 ≤ velEnt g M ∧ velEnt g M ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := adm_moment_unif (p := p) (k := 2) (by linarith) (by linarith : 0 ≤ W)
  obtain ⟨C2, hC2, h2⟩ := gas_moment 0 hK
  refine ⟨(W + K) * C1 + C2, by nlinarith, fun g M hg hM => ?_⟩
  obtain ⟨i1, b1⟩ := h1 g hg
  obtain ⟨i2, b2⟩ := h2 M hM
  simp only [Real.rpow_zero, one_mul] at i2 b2
  have hnn : ∀ v, 0 ≤ relDensity (g v) (M v) := fun v => relDensity_nonneg (hg.nonneg v) (hM.pos v)
  have hle : ∀ᵐ v : Vec3, relDensity (g v) (M v) ≤ (W + K) * (ang v ^ (2 : ℝ) * g v) + M v := by
    filter_upwards [adm_ae (by linarith) hg] with v hv
    rw [ang_rpow_two]
    refine relDensity_upper (one_le_ang_sq v) (by linarith) hW (hg.nonneg v) (hv.trans ?_) (hM.lower v)
    have : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
    nlinarith
  have hdi : Integrable (fun v => (W + K) * (ang v ^ (2 : ℝ) * g v) + M v) := (i1.const_mul _).add i2
  have hi : Integrable (fun v => relDensity (g v) (M v)) := by
    refine hdi.mono' (measurable_relDensity hg.meas hM.meas).aestronglyMeasurable ?_
    filter_upwards [hle] with v hv
    rwa [Real.norm_of_nonneg (hnn v)]
  refine ⟨hi, integral_nonneg hnn, ?_⟩
  calc velEnt g M ≤ ∫ v, ((W + K) * (ang v ^ (2 : ℝ) * g v) + M v) := integral_mono_ae hi hdi hle
    _ = (W + K) * (∫ v, ang v ^ (2 : ℝ) * g v) + ∫ v, M v := by
      rw [integral_add (i1.const_mul _) i2, integral_const_mul]
    _ ≤ (W + K) * C1 + C2 := by gcongr

/-! ### Moments of the difference -/

lemma moment_diff {p k : ℝ} (hk : k < p - 3) {K W : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g M : Vec3 → ℝ, VelAdm p W g → GasBd K M →
      Integrable (fun v => ang v ^ k * |g v - M v|) ∧ (∫ v, ang v ^ k * |g v - M v|) ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := adm_moment_unif (p := p) (k := k) hk (by linarith : 0 ≤ W)
  obtain ⟨C2, hC2, h2⟩ := gas_moment k hK
  refine ⟨C1 + C2, by linarith, fun g M hg hM => ?_⟩
  obtain ⟨i1, b1⟩ := h1 g hg
  obtain ⟨i2, b2⟩ := h2 M hM
  have hle : ∀ v : Vec3, ang v ^ k * |g v - M v| ≤ ang v ^ k * g v + ang v ^ k * M v := fun v => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (ang_rpow_pos v k).le
    rw [abs_le]; constructor <;> linarith [hg.nonneg v, (hM.pos v).le]
  have hi : Integrable (fun v => ang v ^ k * |g v - M v|) := by
    refine (i1.add i2).mono' ((measurable_ang.pow_const k).mul
      (continuous_abs.measurable.comp (hg.meas.sub hM.meas))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ang_rpow_pos v k).le (abs_nonneg _))]
    exact hle v
  refine ⟨hi, (integral_mono hi (i1.add i2) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i1 i2]; linarith

lemma second_moment {p : ℝ} (hp : 6 < p) {K W : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g M : Vec3 → ℝ, VelAdm p W g → GasBd K M →
      Integrable (fun v => ang v ^ (2 : ℝ) * |g v - M v|) ∧
        (∫ v, ang v ^ (2 : ℝ) * |g v - M v|) ≤ C * velEnt g M ^ (1 / 2 : ℝ) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨C1, hC1, h1⟩ := velEnt_bounds hp hK hW
  obtain ⟨C3, hC3, h3⟩ := moment_diff (p := p) (k := 2) (by linarith) hK hW
  have hGi : Integrable (fun v : Vec3 => Real.exp (-((4 * K)⁻¹ * ang v ^ 2))) := by
    simpa using integrable_ang_exp 0 (a := (4 * K)⁻¹) (by positivity)
  set G : ℝ := ∫ v : Vec3, Real.exp (-((4 * K)⁻¹ * ang v ^ 2)) with hG
  have hG0 : 0 ≤ G := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨50 * K ^ 2 * (C1 ^ (1 / 2 : ℝ) + G ^ (1 / 2 : ℝ)), ?_, fun g M hg hM => ?_⟩
  · have : 1 ≤ C1 ^ (1 / 2 : ℝ) := Real.one_le_rpow hC1 (by norm_num)
    have : 0 ≤ G ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  obtain ⟨i1, e0, e1⟩ := h1 g M hg hM
  have hnn : ∀ v, 0 ≤ relDensity (g v) (M v) := fun v => relDensity_nonneg (hg.nonneg v) (hM.pos v)
  obtain ⟨i2, b2⟩ := holder_interp hnn (fun v => (Real.exp_pos _).le) i1 hGi
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpt : ∀ v, ang v ^ (2 : ℝ) * |g v - M v| ≤ 50 * K ^ 2 * (relDensity (g v) (M v) +
      relDensity (g v) (M v) ^ (1 / 2 : ℝ) * Real.exp (-((4 * K)⁻¹ * ang v ^ 2)) ^ (1 / 2 : ℝ)) := fun v => by
    have h5 := pointwise_sq hK (one_le_ang_sq v) (hg.nonneg v) (hM.pos v) (hM.upper v)
    rw [ang_rpow_two, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
    have h6 : -((4 * K)⁻¹ * ang v ^ 2) * (1 / 2) = -((8 * K)⁻¹ * ang v ^ 2) := by field_simp; ring
    rw [h6]; exact h5
  have i3 := (i1.add i2).const_mul (50 * K ^ 2)
  refine ⟨(h3 g M hg hM).1, (integral_mono (h3 g M hg hM).1 i3 hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2]
  have h7 : velEnt g M ≤ C1 ^ (1 / 2 : ℝ) * velEnt g M ^ (1 / 2 : ℝ) := by
    calc velEnt g M = velEnt g M ^ (1 / 2 : ℝ) * velEnt g M ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt e0]
      _ ≤ _ := by gcongr
  have h8 : (∫ v, relDensity (g v) (M v)) = velEnt g M := rfl
  rw [h8] at b2 ⊢
  calc 50 * K ^ 2 * (velEnt g M + ∫ v, relDensity (g v) (M v) ^ (1 / 2 : ℝ) *
        Real.exp (-((4 * K)⁻¹ * ang v ^ 2)) ^ (1 / 2 : ℝ))
      ≤ 50 * K ^ 2 * (C1 ^ (1 / 2 : ℝ) * velEnt g M ^ (1 / 2 : ℝ) + velEnt g M ^ (1 / 2 : ℝ) * G ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- Interpolation of a weight between `⟨v⟩²` and the weight `w`. -/
lemma interp_weight {D f w : Vec3 → ℝ} (hD : Measurable D) (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v) (hw0 : ∀ v, 0 ≤ w v)
    {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) (hle : ∀ v, f v ≤ (ang v ^ (2 : ℝ)) ^ ϑ * w v ^ (1 - ϑ))
    (i2 : Integrable fun v => ang v ^ (2 : ℝ) * |D v|) (iw : Integrable fun v => w v * |D v|) :
    Integrable (fun v => f v * |D v|) ∧
      (∫ v, f v * |D v|) ≤ (∫ v, ang v ^ (2 : ℝ) * |D v|) ^ ϑ * (∫ v, w v * |D v|) ^ (1 - ϑ) := by
  obtain ⟨i3, b3⟩ := holder_interp (fun v => mul_nonneg (ang_rpow_pos v 2).le (abs_nonneg (D v)))
    (fun v => mul_nonneg (hw0 v) (abs_nonneg (D v))) i2 iw h0 (by linarith : 0 < 1 - ϑ) (by ring)
  have hpt : ∀ v, f v * |D v| ≤ (ang v ^ (2 : ℝ) * |D v|) ^ ϑ * (w v * |D v|) ^ (1 - ϑ) := fun v => by
    have hd := abs_nonneg (D v)
    rw [Real.mul_rpow (ang_rpow_pos v 2).le hd, Real.mul_rpow (hw0 v) hd]
    have h5 : |D v| ^ ϑ * |D v| ^ (1 - ϑ) = |D v| := by
      rw [← Real.rpow_add_of_nonneg hd h0.le (by linarith)]; simp
    calc f v * |D v| ≤ ((ang v ^ (2 : ℝ)) ^ ϑ * w v ^ (1 - ϑ)) * |D v| := by gcongr; exact hle v
      _ = ((ang v ^ (2 : ℝ)) ^ ϑ * w v ^ (1 - ϑ)) * (|D v| ^ ϑ * |D v| ^ (1 - ϑ)) := by rw [h5]
      _ = _ := by ring
  have hi : Integrable (fun v => f v * |D v|) := by
    refine i3.mono' (hf.mul (continuous_abs.measurable.comp hD)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 v) (abs_nonneg _))]
    exact hpt v
  exact ⟨hi, (integral_mono hi i3 hpt).trans b3⟩

lemma growthExp_bounds {p : ℝ} (hp : 6 < p) : 2 < growthExp p ∧ growthExp p ≤ 3 ∧ growthExp p ≤ (p - 2) / 2 := by
  unfold growthExp
  exact ⟨lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩

/-- The number `α₀` of `moment_errors`. -/
noncomputable def alphaMax (p : ℝ) : ℝ := (p - 6) / 98

/-- A moment of an order slightly above `m + 1` is at most `C 𝖾^α`. -/
lemma high_moment {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {K W α : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) (hα : 0 < α)
    (hα1 : α ≤ alphaMax p) :
    ∃ C ≥ (1 : ℝ), ∀ g M : Vec3 → ℝ, VelAdm p W g → GasBd K M →
      Integrable (fun v => ang v ^ (growthExp p + 1 + α) * |g v - M v|) ∧
        (∫ v, ang v ^ (growthExp p + 1 + α) * |g v - M v|) ≤ C * velEnt g M ^ α := by
  obtain ⟨hm2, hm3, hmp⟩ := growthExp_bounds hp
  unfold alphaMax at hα1
  set m := growthExp p with hm
  set k : ℝ := m + 1 + (p - 6) / 7 with hk
  obtain ⟨C1, hC1, h1⟩ := second_moment hp hK hW
  obtain ⟨C2, hC2, h2⟩ := moment_diff (p := p) (k := k) (by rw [hk]; linarith) hK hW
  refine ⟨C1 ^ (2 * α) * C2 ^ (1 - 2 * α), ?_, fun g M hg hM => ?_⟩
  · have a1 : 1 ≤ C1 ^ (2 * α) := Real.one_le_rpow hC1 (by linarith)
    have a2 : 1 ≤ C2 ^ (1 - 2 * α) := Real.one_le_rpow hC2 (by linarith)
    nlinarith
  obtain ⟨i1, b1⟩ := h1 g M hg hM
  obtain ⟨i2, b2⟩ := h2 g M hg hM
  have he : 0 ≤ velEnt g M := integral_nonneg fun v => relDensity_nonneg (hg.nonneg v) (hM.pos v)
  obtain ⟨i3, b3⟩ := interp_weight (D := fun v => g v - M v) (f := fun v => ang v ^ (m + 1 + α)) (w := fun v => ang v ^ k)
    (hg.meas.sub hM.meas) (measurable_ang.pow_const _) (fun v => (ang_rpow_pos v _).le) (fun v => (ang_rpow_pos v _).le)
    (by linarith : 0 < 2 * α) (by linarith) (fun v => by
      rw [← Real.rpow_mul (ang_pos v).le, ← Real.rpow_mul (ang_pos v).le, ← Real.rpow_add (ang_pos v)]
      apply ang_rpow_mono
      rw [hk]; nlinarith) i1 i2
  refine ⟨i3, b3.trans ?_⟩
  have n1 : 0 ≤ ∫ v, ang v ^ (2 : ℝ) * |g v - M v| := integral_nonneg fun v => mul_nonneg (ang_rpow_pos v _).le (abs_nonneg _)
  have n2 : 0 ≤ ∫ v, ang v ^ k * |g v - M v| := integral_nonneg fun v => mul_nonneg (ang_rpow_pos v _).le (abs_nonneg _)
  calc _ ≤ (C1 * velEnt g M ^ (1 / 2 : ℝ)) ^ (2 * α) * C2 ^ (1 - 2 * α) := by
        refine mul_le_mul (Real.rpow_le_rpow n1 b1 (by linarith)) (Real.rpow_le_rpow n2 b2 (by linarith))
          (Real.rpow_nonneg n2 _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul he]
      rw [show (1 / 2 : ℝ) * (2 * α) = α by ring]; ring

/-! ### The moments with the cut-off -/

lemma one_le_min_ang {Rc : ℝ} (hR : 1 ≤ Rc) (v : Vec3) : 1 ≤ min (ang v) Rc := le_min (one_le_ang v) hR

lemma measurable_min_ang (Rc k : ℝ) : Measurable fun v : Vec3 => min (ang v) Rc ^ k :=
  (measurable_ang.min measurable_const).pow_const k

/-- The moments with the weight that is cut off at `R`. -/
lemma cut_moment {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ (β γ t₀ t : ℝ) (g : Vec3 → ℝ), 0 < β → 8 * β ≤ γ → 1 ≤ t₀ → t₀ ≤ t → Measurable g → (∀ v, 0 ≤ g v) →
      SplitAdm p W (W * Real.exp (-γ * (t - t₀))) g → ∀ k ∈ Icc (0 : ℝ) 8,
        Integrable (fun v => ang v * min (ang v) (cutRadius β t₀ t) ^ k * g v) ∧
          (∫ v, ang v * min (ang v) (cutRadius β t₀ t) ^ k * g v) ≤ C * t₀ ^ (8 * β) := by
  set I1 : ℝ := ∫ v : Vec3, ang v ^ (-(p - 1)) with hI1
  set I2 : ℝ := ∫ v : Vec3, ang v ^ (-((13 : ℝ) - 9)) with hI2
  have n1 : 0 ≤ I1 := integral_nonneg fun v => (ang_rpow_pos v _).le
  have n2 : 0 ≤ I2 := integral_nonneg fun v => (ang_rpow_pos v _).le
  refine ⟨1 + W * I1 + W * I2, by have := mul_nonneg (by linarith : 0 ≤ W) n1; have := mul_nonneg (by linarith : 0 ≤ W) n2; linarith,
    fun β γ t₀ t g hβ hβγ ht₀ ht hgm hg0 hs k hk => ?_⟩
  obtain ⟨g₁, g₂, h1, h2, hg⟩ := hs
  set Rc := cutRadius β t₀ t with hRc
  have hR : 1 ≤ Rc := cutRadius_ge_one hβ.le ht₀ ht
  set μ : ℝ := W * Real.exp (-γ * (t - t₀)) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨i1, b1⟩ := adm_moment (k := 1) hμ0 h1 (by linarith)
  obtain ⟨i2, b2⟩ := adm_moment (k := 9) (by linarith) h2 (by norm_num)
  have hpt : ∀ᵐ v : Vec3, ang v * min (ang v) Rc ^ k * g v ≤ Rc ^ (8 : ℝ) * (ang v ^ (1 : ℝ) * g₁ v) + ang v ^ (9 : ℝ) * g₂ v := by
    filter_upwards [hg] with v hv
    have hv0 := one_le_ang v
    have hmin := one_le_min_ang hR v
    have a1 : min (ang v) Rc ^ k ≤ Rc ^ (8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hmin hk.2).trans (Real.rpow_le_rpow (by linarith) (min_le_right _ _) (by norm_num))
    have a2 : min (ang v) Rc ^ k ≤ ang v ^ (8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hmin hk.2).trans (Real.rpow_le_rpow (by linarith) (min_le_left _ _) (by norm_num))
    have a3 : ang v ^ (9 : ℝ) = ang v * ang v ^ (8 : ℝ) := by
      rw [show (9 : ℝ) = 1 + 8 by norm_num, Real.rpow_add (ang_pos v), Real.rpow_one]
    rw [hv, mul_add, a3, Real.rpow_one]
    have a4 := h1.nonneg v
    have a5 := h2.nonneg v
    have a6 : ang v * min (ang v) Rc ^ k * g₁ v ≤ ang v * Rc ^ (8 : ℝ) * g₁ v := by gcongr
    have a7 : ang v * min (ang v) Rc ^ k * g₂ v ≤ ang v * ang v ^ (8 : ℝ) * g₂ v := by gcongr
    linarith
  have i3 := (i1.const_mul (Rc ^ (8 : ℝ))).add i2
  have hi : Integrable (fun v => ang v * min (ang v) Rc ^ k * g v) := by
    refine i3.mono' ((measurable_ang.mul (measurable_min_ang Rc k)).mul hgm).aestronglyMeasurable ?_
    filter_upwards [hpt] with v hv
    rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ang_pos v).le (Real.rpow_nonneg (by linarith [one_le_min_ang hR v]) _)) (hg0 v))]
  refine ⟨hi, (integral_mono_ae hi i3 hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) i2, integral_const_mul]
  have hT : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow ht₀ (by linarith)
  have hRμ : Rc ^ (8 : ℝ) * μ ≤ W * t₀ ^ (8 * β) := by
    have a1 : Rc ^ (8 : ℝ) = t₀ ^ (8 * β) * Real.exp (8 * β * (t - t₀)) := by
      rw [hRc, cutRadius, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by linarith), ← Real.exp_mul]
      ring_nf
    have a2 : Real.exp (8 * β * (t - t₀)) * Real.exp (-γ * (t - t₀)) ≤ 1 := by
      rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr; nlinarith
    calc Rc ^ (8 : ℝ) * μ = W * t₀ ^ (8 * β) * (Real.exp (8 * β * (t - t₀)) * Real.exp (-γ * (t - t₀))) := by rw [a1, hμ]; ring
      _ ≤ W * t₀ ^ (8 * β) * 1 := by gcongr
      _ = _ := mul_one _
  calc Rc ^ (8 : ℝ) * (∫ v, ang v ^ (1 : ℝ) * g₁ v) + ∫ v, ang v ^ (9 : ℝ) * g₂ v
      ≤ Rc ^ (8 : ℝ) * (μ * I1) + W * I2 := by gcongr
    _ = (Rc ^ (8 : ℝ) * μ) * I1 + W * I2 := by ring
    _ ≤ (W * t₀ ^ (8 * β)) * I1 + W * I2 * t₀ ^ (8 * β) := by
      have : W * I2 * 1 ≤ W * I2 * t₀ ^ (8 * β) := by gcongr
      exact add_le_add (mul_le_mul_of_nonneg_right hRμ n1) (by linarith)
    _ ≤ (1 + W * I1 + W * I2) * t₀ ^ (8 * β) := by nlinarith

lemma cut_moment_gas {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ (Rc : ℝ) (M : Vec3 → ℝ), 1 ≤ Rc → GasBd K M → ∀ k ∈ Icc (0 : ℝ) 8,
      Integrable (fun v => ang v * min (ang v) Rc ^ k * M v) ∧ (∫ v, ang v * min (ang v) Rc ^ k * M v) ≤ C := by
  obtain ⟨C, hC, h⟩ := gas_moment 9 hK
  refine ⟨C, hC, fun Rc M hR hM k hk => ?_⟩
  obtain ⟨i1, b1⟩ := h M hM
  have hpt : ∀ v : Vec3, ang v * min (ang v) Rc ^ k * M v ≤ ang v ^ (9 : ℝ) * M v := fun v => by
    have a2 : min (ang v) Rc ^ k ≤ ang v ^ (8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_min_ang hR v) hk.2).trans
        (Real.rpow_le_rpow (by linarith [one_le_min_ang hR v]) (min_le_left _ _) (by norm_num))
    have a3 : ang v ^ (9 : ℝ) = ang v * ang v ^ (8 : ℝ) := by
      rw [show (9 : ℝ) = 1 + 8 by norm_num, Real.rpow_add (ang_pos v), Real.rpow_one]
    have := (hM.pos v).le
    have := (ang_pos v).le
    rw [a3]; gcongr
  have hi : Integrable (fun v => ang v * min (ang v) Rc ^ k * M v) := by
    refine i1.mono' ((measurable_ang.mul (measurable_min_ang Rc k)).mul hM.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ang_pos v).le (Real.rpow_nonneg (by linarith [one_le_min_ang hR v]) _)) (hM.pos v).le)]
    exact hpt v
  exact ⟨hi, (integral_mono hi i1 hpt).trans b1⟩

end GasFollowsEuler.ErrAux
