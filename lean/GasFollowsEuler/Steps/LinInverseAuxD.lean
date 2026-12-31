-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxB

@[expose] public section

/-!
# The gain operator for bounded velocities

By Carleman's representation the gain operator is bounded by the energy, uniformly for bounded velocities.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

lemma std_ray {R : ℝ} {v e : Vec3} (hv : ‖v‖ ≤ R) (he : ‖e‖ = 1) (r : ℝ) :
    stdGas (v + r • e) ≤ stdGas 0 * Real.exp (R ^ 2 / 2) * Real.exp (-(1 / 4) * r ^ 2) := by
  have h1 : ‖r • e‖ ≤ ‖v + r • e‖ + ‖v‖ := by
    have := norm_sub_le (v + r • e) v
    rwa [add_sub_cancel_left] at this
  rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h1
  have h2 : r ^ 2 ≤ 2 * ‖v + r • e‖ ^ 2 + 2 * R ^ 2 := by
    rw [← sq_abs]
    have h0 := norm_nonneg v
    have h3 := norm_nonneg (v + r • e)
    have h4 := abs_nonneg r
    nlinarith [sq_nonneg (‖v + r • e‖ - R)]
  unfold stdGas maxwellian
  simp only [sub_zero, norm_zero, one_mul, mul_one]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  gcongr
  linarith

lemma carleman_bound (H : CitedInputs) (R : ℝ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
    ∀ v, ‖v‖ ≤ R → QplusENN g stdGas v ≤ D * ∫⁻ z, ENNReal.ofReal (g z) / ENNReal.ofReal ‖v - z‖ := by
  set A₀ := stdGas 0 * Real.exp (R ^ 2 / 2) with hA₀
  have hA₀0 : 0 < A₀ := mul_pos (stdGas_pos 0) (Real.exp_pos _)
  set A : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (A₀ * (r * Real.exp (-(1 / 4) * r ^ 2))) with hA
  have hAt : A ≠ ⊤ := by
    have hi := ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul A₀).integrableOn (s := Ioi (0 : ℝ))
    exact hi.lintegral_lt_top.ne
  refine ⟨ENNReal.ofReal (1 / Real.pi) * (A * ENNReal.ofReal (2 * Real.pi)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top), fun g hg hg0 v hv => ?_⟩
  rw [H.carleman g stdGas hg continuous_stdGas.measurable hg0 (fun v => (stdGas_pos v).le) v, mul_assoc,
    lintegral_div_norm_eq_sphere_radial v _ hg.ennreal_ofReal]
  refine mul_le_mul_right ?_ _
  have hin : ∀ (ω : Sphere2) (θ : ℝ), (∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (s * g (v + s • ω.1) * (r * stdGas (v + r • orthoDir ω θ)))) ≤
      A * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)) := by
    intro ω θ
    rw [← lintegral_const_mul' _ _ hAt]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [mul_comm A, hA, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul (mul_nonneg hs0 (hg0 _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs0 (hg0 _)))
    have := mul_le_mul_of_nonneg_left (std_ray hv (orthoDir_norm ω θ) r) hr0
    refine this.trans (le_of_eq ?_)
    rw [← hA₀]
    ring
  have hω : ∀ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (s * g (v + s • ω.1) * (r * stdGas (v + r • orthoDir ω θ)))) ≤
      (A * ENNReal.ofReal (2 * Real.pi)) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1)) := by
    intro ω
    refine (lintegral_mono fun θ => hin ω θ).trans (le_of_eq ?_)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    ring
  refine (lintegral_mono hω).trans (le_of_eq ?_)
  exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top)

/-- The integral of the Maxwellian with the weight `|v - z|^{-2}` is bounded for bounded `v`. -/
lemma std_inv_sq (R : ℝ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v : Vec3, ‖v‖ ≤ R →
    ∫⁻ z, ENNReal.ofReal (stdGas z) / ENNReal.ofReal ‖v - z‖ / ENNReal.ofReal ‖v - z‖ ≤ D := by
  set A₀ := stdGas 0 * Real.exp (R ^ 2 / 2) with hA₀
  set A : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (A₀ * Real.exp (-(1 / 4) * r ^ 2)) with hA
  have hAt : A ≠ ⊤ := by
    have hi := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul A₀).integrableOn (s := Ioi (0 : ℝ))
    exact hi.lintegral_lt_top.ne
  refine ⟨A * sphereArea univ, ENNReal.mul_ne_top hAt sphereArea_univ_ne_top, fun v hv => ?_⟩
  have hm : Measurable fun z : Vec3 => ENNReal.ofReal (stdGas z) / ENNReal.ofReal ‖v - z‖ := by
    have := continuous_stdGas.measurable
    fun_prop
  rw [lintegral_div_norm_eq_sphere_radial v _ hm, ← lintegral_const]
  refine lintegral_mono fun ω => ?_
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have e : ‖v - (v + s • ω.1)‖ = s := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hω, mul_one, Real.norm_of_nonneg hs0.le]
  rw [e, ENNReal.mul_div_cancel (by simpa using hs0) ENNReal.ofReal_ne_top]
  exact ENNReal.ofReal_le_ofReal (std_ray hv hω s)

lemma gr_abs {m K : ℝ} {f : Vec3 → ℝ} (hf : Gr m K f) : Gr m K (fun v => |f v|) :=
  ⟨continuous_abs.measurable.comp hf.meas, fun v => by rw [abs_abs]; exact hf.bd v⟩

lemma Qplus_ofReal {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (h0 : ∀ v, 0 ≤ f v) (v : Vec3) :
    ENNReal.ofReal (stdGas v * I1 f v) = QplusENN (fun w => stdGas w * f w) stdGas v := by
  obtain ⟨i1, _, _⟩ := parts_int hm hf v
  unfold I1 QplusENN
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (i1.const_mul _) (Eventually.of_forall fun p =>
    mul_nonneg (stdGas_pos _).le (mul_nonneg (mul_nonneg (norm_nonneg _) (stdGas_pos _).le) (h0 _))),
    lintegral_prod _ ((i1.const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  refine lintegral_congr fun w => lintegral_congr fun σ => ?_
  congr 1
  simp only
  linear_combination -‖v - w‖ * f (vPost v w σ.1) * std_post v w σ

lemma part_mono {m K L : ℝ} (hm : 0 ≤ m) {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr m L g) (h : ∀ v, |f v| ≤ g v) (v : Vec3) :
    |gain f v| ≤ I1 g v + I2 g v + I3 g v := by
  obtain ⟨i1, i2, i3⟩ := parts_int hm hf v
  obtain ⟨j1, j2, j3⟩ := parts_int hm hg v
  have hn (p : Vec3 × Sphere2) : 0 ≤ ‖v - p.1‖ * stdGas p.1 := mul_nonneg (norm_nonneg _) (stdGas_pos _).le
  have key : ∀ F G : Vec3 × Sphere2 → ℝ, Integrable (fun p => ‖v - p.1‖ * stdGas p.1 * G p) (volume.prod sphereProb) →
      (∀ p, |F p| ≤ G p) → |∫ p, ‖v - p.1‖ * stdGas p.1 * F p ∂(volume.prod sphereProb)| ≤
        ∫ p, ‖v - p.1‖ * stdGas p.1 * G p ∂(volume.prod sphereProb) := by
    intro F G hG hFG
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn p)]
    exact mul_le_mul_of_nonneg_left (hFG p) (hn p)
  rw [gain_split hm hf]
  exact asub (aadd (key _ _ j1 fun p => h _) (key _ _ j2 fun p => h _)) (key _ _ j3 fun p => h _)

lemma gr_pow (m : ℝ) : Gr m 1 (fun v => ang v ^ m) := ⟨(continuous_ang_rpow m).measurable, fun v => by
  rw [abs_of_pos (wpos m v), one_mul]⟩

/-- For bounded velocities the gain operator is bounded by the energy. -/
lemma gain_near (H : CitedInputs) {m : ℝ} (hm : 0 ≤ m) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (K U : ℝ) (f : Vec3 → ℝ), Gr m K f → 0 < U →
    energy f ≤ U ^ 2 → ∀ v, ‖v‖ ≤ R → |gain f v| ≤ C * U := by
  obtain ⟨c, hc, hcn⟩ := nu_lower
  obtain ⟨D₁, hD₁, h₁⟩ := carleman_bound H R
  obtain ⟨D₂, hD₂, h₂⟩ := std_inv_sq R
  set D : ℝ≥0∞ := D₁ * (ENNReal.ofReal (1 / c) + D₂) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top hD₁ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hD₂⟩)
  set κ := stdGas 0 * Real.exp (-(R ^ 2 / 2)) with hκ
  have hκ0 : 0 < κ := mul_pos (stdGas_pos 0) (Real.exp_pos _)
  set B := avg (fun w => ang w ^ (2 : ℝ)) with hB
  have hB0 : 0 ≤ B := avg_nonneg fun w => (wpos _ w).le
  refine ⟨2 * (D.toReal / κ) + (4 * (1 + R ^ 2) * B + 1 / c), by positivity, fun K U f hf hU hE v hv => ?_⟩
  have ha := gr_abs hf
  have hfs : avg (fun w => f w ^ 2) ≤ U ^ 2 / c := by
    obtain ⟨C, hC⟩ := gr_energy hf
    have h3 := avg_mono_le ((gr_sq_of hf).smul c) hC (by linarith) (by linarith) (fun w => by
      have h4 := hcn w
      have h5 := one_le_ang w
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    rw [avg_smul] at h3
    rw [le_div_iff₀ hc]
    unfold energy at hE
    linarith
  -- the parts with the velocities after the collision
  have hI1 : I1 (fun v => |f v|) v ≤ D.toReal / κ * U := by
    have h3 : ENNReal.ofReal (stdGas v * I1 (fun v => |f v|) v) ≤ D * ENNReal.ofReal U := by
      rw [Qplus_ofReal hm ha (fun v => abs_nonneg _) v]
      refine (h₁ (fun w => stdGas w * |f w|) (continuous_stdGas.measurable.mul ha.meas)
        (fun v => mul_nonneg (stdGas_pos v).le (abs_nonneg _)) v hv).trans ?_
      rw [hD, mul_assoc]
      refine mul_le_mul_right ?_ _
      have h4 : ∀ z, ENNReal.ofReal (stdGas z * |f z|) / ENNReal.ofReal ‖v - z‖ ≤
          ENNReal.ofReal (stdGas z * (U⁻¹ * f z ^ 2)) +
            ENNReal.ofReal U * (ENNReal.ofReal (stdGas z) / ENNReal.ofReal ‖v - z‖ / ENNReal.ofReal ‖v - z‖) := by
        intro z
        have hs := stdGas_pos z
        rcases (norm_nonneg (v - z)).eq_or_lt with hz | hz
        · have hs' : ENNReal.ofReal (stdGas z) ≠ 0 := by simpa using hs
          have hU' : ENNReal.ofReal U ≠ 0 := by simpa using hU
          rw [← hz, ENNReal.ofReal_zero, ENNReal.div_zero hs', ENNReal.div_zero ENNReal.top_ne_zero, ENNReal.mul_top hU',
            add_top]
          exact le_top
        · rw [← ENNReal.ofReal_div_of_pos hz, ← ENNReal.ofReal_div_of_pos hz, ← ENNReal.ofReal_div_of_pos hz,
            ← ENNReal.ofReal_mul hU.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set r := ‖v - z‖
          have h5 : |f z| / r ≤ U⁻¹ * f z ^ 2 + U * (1 / r ^ 2) := by
            have h6 : 0 ≤ U⁻¹ * (|f z| - U / r) ^ 2 := by positivity
            have h7 : U⁻¹ * (|f z| - U / r) ^ 2 = U⁻¹ * f z ^ 2 + U * (1 / r ^ 2) - 2 * (|f z| / r) := by
              rw [← sq_abs (f z)]
              field_simp
              ring
            have h8 : 0 ≤ |f z| / r := by positivity
            linarith
          calc _ = stdGas z * (|f z| / r) := by ring
            _ ≤ stdGas z * (U⁻¹ * f z ^ 2 + U * (1 / r ^ 2)) := by gcongr
            _ = _ := by field_simp
      refine (lintegral_mono h4).trans ?_
      have hq := (gr_sq_of hf).smul U⁻¹
      have hq' : Measurable fun z => ENNReal.ofReal (stdGas z * (U⁻¹ * f z ^ 2)) :=
        (continuous_stdGas.measurable.mul hq.meas).ennreal_ofReal
      rw [lintegral_add_left hq', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hq.int (by linarith)) (Eventually.of_forall fun z => by
          have := stdGas_pos z
          simp only [Pi.zero_apply]
          positivity), add_mul, mul_comm D₂, ← ENNReal.ofReal_mul (by positivity)]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right (h₂ v hv) _)
      change avg (fun w => U⁻¹ * f w ^ 2) ≤ _
      rw [avg_smul]
      calc _ ≤ U⁻¹ * (U ^ 2 / c) := by gcongr
        _ = _ := by field_simp
    have h4 : κ ≤ stdGas v := by
      rw [hκ]
      unfold stdGas maxwellian
      simp only [sub_zero, norm_zero, one_mul, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have := norm_nonneg v
      nlinarith
    have h5 : 0 ≤ I1 (fun v => |f v|) v :=
      integral_nonneg fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (stdGas_pos _).le) (abs_nonneg _)
    rw [← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
    nlinarith
  have hI3 : I3 (fun v => |f v|) v ≤ (4 * (1 + R ^ 2) * B + 1 / c) * U := by
    rw [I3_eq]
    unfold nu
    have e : ∫ w, ‖v - w‖ * (stdGas w * |f w|) = avg (fun w => ‖v - w‖ * |f w|) :=
      integral_congr_ae (Eventually.of_forall fun w => by ring)
    rw [e]
    have g2 := (gr_pow 2).smul (4 * (1 + R ^ 2) * U)
    have g3 := (gr_sq_of hf).smul U⁻¹
    have h3 := avg_mono_le ((gr_dist v).mul ha) ((g2.up (show (2 : ℝ) ≤ 2 + (m + m) by linarith)).add
      (g3.up (show m + m ≤ 2 + (m + m) by linarith))) (by linarith) (by linarith) (fun w => by
        have h4 := norm_sub_le_ang v w
        have h5 : ang v ^ 2 ≤ 1 + R ^ 2 := by
          rw [ang_sq]
          have := norm_nonneg v
          nlinarith
        have h6 : ‖v - w‖ ^ 2 ≤ 4 * (1 + R ^ 2) * ang w ^ 2 := by
          have h7 : ‖v - w‖ ^ 2 ≤ (2 * (ang v * ang w)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
          have h8 : 0 ≤ ang w ^ 2 := sq_nonneg _
          nlinarith
        have h9 : 0 ≤ U⁻¹ * (|f w| - U * ‖v - w‖) ^ 2 := by positivity
        have h10 : U⁻¹ * (|f w| - U * ‖v - w‖) ^ 2 = U⁻¹ * f w ^ 2 + U * ‖v - w‖ ^ 2 - 2 * (‖v - w‖ * |f w|) := by
          rw [← sq_abs (f w)]
          field_simp
          ring
        have h11 : 0 ≤ ‖v - w‖ * |f w| := by positivity
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h12 := mul_le_mul_of_nonneg_left h6 hU.le
        push_cast
        linarith)
    rw [avg_add g2 g3 (by norm_num) (by linarith), avg_smul, avg_smul] at h3
    refine h3.trans ?_
    have h4 : U⁻¹ * avg (fun w => f w ^ 2) ≤ 1 / c * U := by
      calc _ ≤ U⁻¹ * (U ^ 2 / c) := by gcongr
        _ = _ := by field_simp
    linarith
  have h := part_mono hm hf ha (fun v => le_rfl) v
  rw [I2_eq hm ha] at h
  linarith

end GasFollowsEuler.LinInv
