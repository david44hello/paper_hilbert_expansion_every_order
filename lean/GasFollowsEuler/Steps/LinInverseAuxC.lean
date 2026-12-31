-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxD

@[expose] public section

/-!
# Bounds for the gain operator

For `m > 2` the gain operator divided by the collision frequency is a contraction for large velocities in the norm
`sup ⟨v⟩^{-m} |f|`, and for bounded velocities it is bounded by the energy.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

/-! ### The mean over the sphere -/

lemma sphere_power {n : Vec3} (hn : ‖n‖ = 1) {p : ℝ} (hp : 0 ≤ p) :
    ∫ σ : Sphere2, (1 + inner ℝ n σ.1) ^ p ∂sphereProb = 2 ^ p / (p + 1) := by
  have hz : ∀ σ : Sphere2, 0 ≤ 1 + inner ℝ n σ.1 := by
    intro σ
    have h1 := abs_real_inner_le_norm n σ.1
    have hσ : ‖σ.1‖ = 1 := by simp [Sphere2]
    rw [hn, hσ, one_mul] at h1
    linarith [(abs_le.mp h1).1]
  have hc : Continuous fun z : ℝ => (1 + z) ^ p := (by fun_prop : Continuous fun z : ℝ => 1 + z).rpow_const fun _ => Or.inr hp
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have h := sphere_dot_uniform n hn0 (fun z => ENNReal.ofReal ((1 + z) ^ p)) (ENNReal.measurable_ofReal.comp hc.measurable)
  have hI : ∫ z in Ioo (-1 : ℝ) 1, (1 + z) ^ p = 2 ^ (p + 1) / (p + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_add_left (fun z : ℝ => z ^ p) 1, integral_rpow (Or.inl (by linarith))]
    norm_num
    rw [Real.zero_rpow (by linarith), sub_zero]
  have hint : IntegrableOn (fun z : ℝ => (1 + z) ^ p) (Ioo (-1) 1) := (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hI' : ∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 + z) ^ p) = ENNReal.ofReal (2 ^ (p + 1) / (p + 1)) := by
    rw [← hI, ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact Real.rpow_nonneg (by linarith [hz.1]) _
  rw [hn, hI', ← ENNReal.ofReal_mul (by positivity)] at h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun σ => Real.rpow_nonneg (hz σ) _)
    (hc.comp (by fun_prop : Continuous fun σ : Sphere2 => inner ℝ n σ.1)).aestronglyMeasurable]
  unfold sphereProb
  rw [lintegral_smul_measure, h, sphereArea_univ_eq, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), Real.rpow_add_one (by norm_num)]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- Two numbers with the mean `a` and the distance `2 b ≤ 2 a` times a number in `[-1, 1]`. -/
lemma two_powers {p a b z : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hab : b ≤ a) (ha : 0 < a) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    (a + b * z) ^ p + (a - b * z) ^ p ≤ a ^ p * ((1 + z) ^ p + (1 - z) ^ p) := by
  have hc := convexOn_rpow hp
  have hs : 0 ≤ (1 + b / a) / 2 := by positivity
  have hba : b / a ≤ 1 := (div_le_one ha).mpr hab
  have ht : 0 ≤ (1 - b / a) / 2 := by linarith
  have h1 := hc.2 (x := a * (1 + z)) (y := a * (1 - z)) (mul_nonneg ha.le (by linarith)) (mul_nonneg ha.le (by linarith))
    hs ht (by ring)
  have h2 := hc.2 (x := a * (1 + z)) (y := a * (1 - z)) (mul_nonneg ha.le (by linarith)) (mul_nonneg ha.le (by linarith))
    ht hs (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 + b / a) / 2 * (a * (1 + z)) + (1 - b / a) / 2 * (a * (1 - z)) = a + b * z := by field_simp; ring
  have e2 : (1 - b / a) / 2 * (a * (1 + z)) + (1 + b / a) / 2 * (a * (1 - z)) = a - b * z := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [Real.mul_rpow ha.le (by linarith), Real.mul_rpow ha.le (by linarith)] at h1 h2
  linarith

lemma exists_dir (c : Vec3) : ∃ n : Vec3, ‖n‖ = 1 ∧ c = ‖c‖ • n := by
  by_cases h : c = 0
  · exact ⟨e1, e1_norm, by simp [h]⟩
  · have := norm_ne_zero_iff.mpr h
    refine ⟨‖c‖⁻¹ • c, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
    · rw [smul_smul, mul_inv_cancel₀ this, one_smul]

/-- **Povzner's inequality** in the form of the paper: the mean over the sphere of the powers after the collision. -/
lemma povzner {m : ℝ} (hm : 2 ≤ m) (v w : Vec3) :
    ∫ σ : Sphere2, (ang (vPost v w σ.1) ^ m + ang (wPost v w σ.1) ^ m) ∂sphereProb ≤
      4 / (m + 2) * (ang v ^ 2 + ang w ^ 2) ^ (m / 2) := by
  obtain ⟨n, hn, hc⟩ := exists_dir (v + w)
  set r := ‖v - w‖ with hr
  set c := ‖v + w‖ with hcd
  set a := (ang v ^ 2 + ang w ^ 2) / 2 with ha
  set b := r * c / 2 with hb
  have hp : 1 ≤ m / 2 := by linarith
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hpar : c ^ 2 + r ^ 2 = 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have := parallelogram_law_with_norm ℝ v w
    rw [hcd, hr]
    nlinarith
  have ha1 : a = 1 + (c ^ 2 + r ^ 2) / 4 := by
    rw [ha, hpar, ang_sq, ang_sq]
    ring
  have ha0 : 0 < a := by rw [ha1]; positivity
  have hb0 : 0 ≤ b := by positivity
  have hba : b ≤ a := by
    rw [ha1, hb]
    nlinarith [sq_nonneg (r - c)]
  have hσ (σ : Sphere2) : ‖σ.1‖ = 1 := by simp [Sphere2]
  have hz (σ : Sphere2) : -1 ≤ inner ℝ n σ.1 ∧ inner ℝ n σ.1 ≤ 1 := by
    have h1 := abs_real_inner_le_norm n σ.1
    rw [hn, hσ, one_mul] at h1
    exact abs_le.mp h1
  have hin (σ : Sphere2) : inner ℝ (v + w) σ.1 = c * inner ℝ n σ.1 := by
    rw [hc, real_inner_smul_left]
  have e1 (σ : Sphere2) : ang (vPost v w σ.1) ^ 2 = a + b * inner ℝ n σ.1 := by
    rw [ang_sq]
    unfold vPost
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hin, norm_smul, norm_smul, hσ, ha1, hb, ← hr, ← hcd]
    simp only [Real.norm_eq_abs, conj_trivial]
    rw [abs_of_nonneg (by positivity : 0 ≤ r / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have e2 (σ : Sphere2) : ang (wPost v w σ.1) ^ 2 = a - b * inner ℝ n σ.1 := by
    rw [ang_sq]
    unfold wPost
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, hin, norm_smul, norm_smul, hσ, ha1, hb, ← hr, ← hcd]
    simp only [Real.norm_eq_abs, conj_trivial]
    rw [abs_of_nonneg (by positivity : 0 ≤ r / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hpw (x : Vec3) : ang x ^ m = (ang x ^ 2) ^ (m / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ang_pos x).le]
    congr 1
    push_cast
    ring
  have hle (σ : Sphere2) : ang (vPost v w σ.1) ^ m + ang (wPost v w σ.1) ^ m ≤
      a ^ (m / 2) * ((1 + inner ℝ n σ.1) ^ (m / 2) + (1 + inner ℝ (-n) σ.1) ^ (m / 2)) := by
    rw [hpw, hpw, e1, e2, inner_neg_left, ← sub_eq_add_neg]
    exact two_powers hp hb0 hba ha0 (hz σ).1 (hz σ).2
  have hct (n : Vec3) : Continuous fun σ : Sphere2 => (1 + inner ℝ n σ.1) ^ (m / 2) :=
    (by fun_prop : Continuous fun σ : Sphere2 => 1 + inner ℝ n σ.1).rpow_const fun _ => Or.inr (by linarith)
  have hcs (n : Vec3) : Integrable (fun σ : Sphere2 => (1 + inner ℝ n σ.1) ^ (m / 2)) sphereProb :=
    (hct n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq1 : Continuous fun σ : Sphere2 => ang (vPost v w σ.1) ^ m + ang (wPost v w σ.1) ^ m := by
    have h1 : Continuous fun σ : Sphere2 => vPost v w σ.1 := by unfold vPost; fun_prop
    have h2 : Continuous fun σ : Sphere2 => wPost v w σ.1 := by unfold wPost; fun_prop
    exact ((continuous_ang_rpow m).comp h1).add ((continuous_ang_rpow m).comp h2)
  calc _ ≤ ∫ σ : Sphere2, a ^ (m / 2) * ((1 + inner ℝ n σ.1) ^ (m / 2) + (1 + inner ℝ (-n) σ.1) ^ (m / 2)) ∂sphereProb :=
        integral_mono (hq1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hcs n).add (hcs (-n))).const_mul _) hle
    _ = a ^ (m / 2) * (2 ^ (m / 2) / (m / 2 + 1) + 2 ^ (m / 2) / (m / 2 + 1)) := by
        rw [integral_const_mul, integral_add (hcs n) (hcs (-n)), sphere_power hn (by linarith),
          sphere_power (by rw [norm_neg]; exact hn) (by linarith)]
    _ = 4 / (m + 2) * (a ^ (m / 2) * 2 ^ (m / 2)) := by
        have : m / 2 + 1 ≠ 0 := by linarith
        have : m + 2 ≠ 0 := by linarith
        field_simp
        ring
    _ = _ := by
        rw [← Real.mul_rpow ha0.le (by norm_num), ha]
        congr 2
        ring

/-- The elementary inequality behind the contraction. -/
lemma power_split {m : ℝ} (hm : 2 ≤ m) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    4 / (m + 2) * (x ^ 2 + y ^ 2) ^ (m / 2) + y ^ m ≤
      x ^ m * (4 / (m + 2) + (m / 2 * 2 ^ (m / 2 - 1) + 1) * y ^ m / x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  set p := m / 2 with hp
  have hp1 : 1 ≤ p := by linarith
  have hsq : ∀ z : ℝ, 0 < z → (z ^ 2) ^ p = z ^ m := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    congr 1
    push_cast
    linarith
  set t := y ^ 2 / x ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ y ^ 2 := div_le_self (by positivity) (one_le_pow₀ hx)
  have h1 : x ^ 2 + y ^ 2 = x ^ 2 * (1 + t) := by rw [ht]; field_simp
  have h2 : (1 + t) ^ p ≤ 1 + p * t * (1 + t) ^ (p - 1) := by
    have hs : -1 ≤ -(t / (1 + t)) := by
      rw [neg_le_neg_iff, div_le_one (by linarith)]
      linarith
    have h3 := one_add_mul_self_le_rpow_one_add hs hp1
    have h4 : 1 + -(t / (1 + t)) = (1 + t)⁻¹ := by field_simp; ring
    rw [h4, Real.inv_rpow (by linarith)] at h3
    have h5 : 0 < (1 + t) ^ p := Real.rpow_pos_of_pos (by linarith) _
    have h6 := mul_le_mul_of_nonneg_right h3 h5.le
    rw [inv_mul_cancel₀ h5.ne'] at h6
    have h7 : (1 + t) ^ p = (1 + t) ^ (p - 1) * (1 + t) := by
      rw [← Real.rpow_add_one (by linarith)]
      congr 1
      ring
    have h8 : (1 + p * -(t / (1 + t))) * (1 + t) ^ p = (1 + t) ^ p - p * t * (1 + t) ^ (p - 1) := by
      rw [h7]
      have : 1 + t ≠ 0 := by linarith
      field_simp
      ring
    rw [h8] at h6
    linarith
  have h3 : t * (1 + t) ^ (p - 1) ≤ 2 ^ (p - 1) * y ^ m / x ^ 2 := by
    have h4 : (1 + t) ^ (p - 1) ≤ (2 * y ^ 2) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by nlinarith [one_le_pow₀ hy (n := 2)]) (by linarith)
    have h5 : (2 * y ^ 2) ^ (p - 1) = 2 ^ (p - 1) * (y ^ m / y ^ 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_sub_one (x := y ^ 2) (by positivity) p, hsq y hy0]
    rw [h5] at h4
    calc _ ≤ t * (2 ^ (p - 1) * (y ^ m / y ^ 2)) := by gcongr
      _ = _ := by rw [ht]; field_simp
  have h4 : x ^ 2 ≤ x ^ m := by
    have := Real.rpow_le_rpow_of_exponent_le hx hm
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h5 : y ^ m ≤ x ^ m * (y ^ m / x ^ 2) := by
    have : 0 < y ^ m := Real.rpow_pos_of_pos hy0 _
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    gcongr
  have hθ : 4 / (m + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hθ0 : 0 < 4 / (m + 2) := by positivity
  have hxm : 0 < x ^ m := Real.rpow_pos_of_pos hx0 _
  have hym : 0 < y ^ m := Real.rpow_pos_of_pos hy0 _
  rw [h1, Real.mul_rpow (by positivity) (by linarith), hsq x hx0]
  have h6 : (1 + t) ^ p ≤ 1 + p * (2 ^ (p - 1) * y ^ m / x ^ 2) := by
    refine h2.trans ?_
    rw [mul_assoc]
    gcongr
  have h7 : 0 ≤ p * (2 ^ (p - 1) * y ^ m / x ^ 2) := by positivity
  calc _ ≤ 4 / (m + 2) * (x ^ m * (1 + p * (2 ^ (p - 1) * y ^ m / x ^ 2))) + x ^ m * (y ^ m / x ^ 2) := by gcongr
    _ = x ^ m * (4 / (m + 2) + 4 / (m + 2) * (p * (2 ^ (p - 1) * y ^ m / x ^ 2)) + y ^ m / x ^ 2) := by ring
    _ ≤ x ^ m * (4 / (m + 2) + 1 * (p * (2 ^ (p - 1) * y ^ m / x ^ 2)) + y ^ m / x ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Large velocities -/

/-- For large velocities the gain operator is a contraction in the weighted supremum norm. -/
lemma gain_far {m : ℝ} (hm : 2 < m) : ∃ q R : ℝ, 0 < q ∧ q < 1 ∧ 0 < R ∧ ∀ (V : ℝ) (f : Vec3 → ℝ), Gr m V f →
    ∀ v, R ≤ ‖v‖ → |gain f v| ≤ q * V * ang v ^ m * nu stdGas v := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨c, hc, hcn⟩ := nu_lower
  set θ := 4 / (m + 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  set Cm := m / 2 * 2 ^ (m / 2 - 1) + 1 with hCm
  have hCm0 : 0 < Cm := by positivity
  set μ := avg (fun w => ang w ^ (1 + m)) with hμ
  have hμ0 : 0 ≤ μ := avg_nonneg fun w => (wpos _ w).le
  set R := 2 * Cm * (2 * μ) / (c * (1 - θ)) + 1 with hR
  have h1θ : 0 < 1 - θ := by linarith
  have hR1 : 1 ≤ R := by
    rw [hR]
    have : 0 ≤ 2 * Cm * (2 * μ) / (c * (1 - θ)) := by positivity
    linarith
  refine ⟨(1 + θ) / 2, R, by linarith, by linarith, by linarith, fun V f hf v hv => ?_⟩
  have hV := hf.nonneg
  have hg := (gr_pow m).smul V
  have h1 := part_mono hm0 hf hg (fun v => hf.bd v) v
  obtain ⟨j1, j2, j3⟩ := parts_int hm0 hg v
  have hav := ang_pos v
  have hav1 := one_le_ang v
  -- the sum of the three parts
  have j12 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * (V * ang (vPost v p.1 p.2.1) ^ m) +
    ‖v - p.1‖ * stdGas p.1 * (V * ang (wPost v p.1 p.2.1) ^ m)) (volume.prod sphereProb) := j1.add j2
  have j123 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * (V * ang (vPost v p.1 p.2.1) ^ m) +
    ‖v - p.1‖ * stdGas p.1 * (V * ang (wPost v p.1 p.2.1) ^ m) + ‖v - p.1‖ * stdGas p.1 * (V * ang p.1 ^ m))
    (volume.prod sphereProb) := j12.add j3
  have hb1 : Gr 1 _ (fun w => V * ang v ^ m * θ * ‖v - w‖) := (gr_dist v).smul _
  have hb2 : Gr (1 + m) _ (fun w => V * ang v ^ m * (Cm / ang v ^ 2) * (‖v - w‖ * ang w ^ m)) :=
    ((gr_dist v).mul (gr_pow m)).smul _
  have h2 : I1 (fun v => V * ang v ^ m) v + I2 (fun v => V * ang v ^ m) v + I3 (fun v => V * ang v ^ m) v ≤
      avg (fun w => V * ang v ^ m * θ * ‖v - w‖ + V * ang v ^ m * (Cm / ang v ^ 2) * (‖v - w‖ * ang w ^ m)) := by
    unfold I1 I2 I3
    rw [← integral_add j1 j2, ← integral_add j12 j3, integral_prod _ j123]
    refine integral_mono j123.integral_prod_left
      (((hb1.up (show (1 : ℝ) ≤ 1 + m by linarith)).add hb2).int (by linarith)) fun w => ?_
    have hw := ang_pos w
    have hs := stdGas_pos w
    have e : ∫ σ : Sphere2, (‖v - w‖ * stdGas w * (V * ang (vPost v w σ.1) ^ m) +
        ‖v - w‖ * stdGas w * (V * ang (wPost v w σ.1) ^ m) + ‖v - w‖ * stdGas w * (V * ang w ^ m)) ∂sphereProb =
        ‖v - w‖ * stdGas w * V * (∫ σ : Sphere2, (ang (vPost v w σ.1) ^ m + ang (wPost v w σ.1) ^ m) ∂sphereProb + ang w ^ m) := by
      have hq1 : Continuous fun σ : Sphere2 => ang (vPost v w σ.1) ^ m + ang (wPost v w σ.1) ^ m := by
        have h1 : Continuous fun σ : Sphere2 => vPost v w σ.1 := by unfold vPost; fun_prop
        have h2 : Continuous fun σ : Sphere2 => wPost v w σ.1 := by unfold wPost; fun_prop
        exact ((continuous_ang_rpow m).comp h1).add ((continuous_ang_rpow m).comp h2)
      have hq2 := hq1.integrable_of_hasCompactSupport (μ := sphereProb) (HasCompactSupport.of_compactSpace _)
      have e2 : ang w ^ m = ∫ _ : Sphere2, ang w ^ m ∂sphereProb := by simp
      nth_rewrite 2 [e2]
      rw [← integral_add hq2 (integrable_const _), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun σ => by ring)
    simp only
    rw [e]
    have h3 := povzner hm.le v w
    have h4 := power_split hm.le hav1 (one_le_ang w)
    rw [← hθ, ← hCm] at h4
    calc _ ≤ ‖v - w‖ * stdGas w * V * (ang v ^ m * (θ + Cm * ang w ^ m / ang v ^ 2)) := by
          gcongr
          linarith
      _ = _ := by ring
  rw [avg_add hb1 hb2 (by norm_num) (by linarith), avg_smul, avg_smul, ← nu_eq] at h2
  have h3 : avg (fun w => ‖v - w‖ * ang w ^ m) ≤ 2 * ang v * μ := by
    rw [hμ, ← avg_smul]
    refine avg_mono_le ((gr_dist v).mul (gr_pow m)) ((gr_pow (1 + m)).smul _) (by linarith) (by linarith) fun w => ?_
    have := norm_sub_le_ang v w
    have hw := ang_pos w
    have h5 := wpos m w
    rw [Real.rpow_add hw, Real.rpow_one]
    calc _ ≤ 2 * (ang v * ang w) * ang w ^ m := by gcongr
      _ = _ := by ring
  have h4 : Cm / ang v ^ 2 * (2 * ang v * μ) ≤ (1 - θ) / 2 * nu stdGas v := by
    have h5 : R ≤ ang v := hv.trans (norm_le_ang v)
    have h6 : 2 * Cm * (2 * μ) / (c * (1 - θ)) ≤ ang v := by
      rw [hR] at h5
      linarith
    rw [div_le_iff₀ (by positivity)] at h6
    have h7 : 2 * Cm * (2 * μ) ≤ ang v * ang v * (c * (1 - θ)) := by
      refine h6.trans ?_
      have : 0 ≤ ang v * (c * (1 - θ)) := by positivity
      nlinarith
    have h8 : Cm / ang v ^ 2 * (2 * ang v * μ) = Cm * (2 * μ) / ang v := by field_simp
    rw [h8, div_le_iff₀ hav]
    have h9 := hcn v
    calc _ ≤ (1 - θ) / 2 * (c * ang v) * ang v := by nlinarith
      _ ≤ _ := by gcongr
  refine h1.trans (h2.trans ?_)
  have hW : 0 ≤ V * ang v ^ m := mul_nonneg hV (wpos m v).le
  have h5 : Cm / ang v ^ 2 * avg (fun w => ‖v - w‖ * ang w ^ m) ≤ (1 - θ) / 2 * nu stdGas v :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  have h6 := mul_le_mul_of_nonneg_left h5 hW
  nlinarith

end GasFollowsEuler.LinInv
