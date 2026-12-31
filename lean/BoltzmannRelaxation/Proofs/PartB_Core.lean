-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Proofs.PartA_Flux_Loss

public import BoltzmannRelaxation.Proofs.PartA_Main

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal Topology RealInnerProductSpace

private lemma core_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

private lemma core_M_meas (m0 temp : ℝ) (u : Vec3) :
    Measurable (maxwellian m0 u temp) := by
  unfold maxwellian
  fun_prop

private lemma core_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  have h := ang_sq v
  have ha := ang_pos v
  nlinarith [norm_nonneg v]

private lemma core_M_bound (p m0 temp : ℝ) (u : Vec3)
    (hp : 0 ≤ p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ang v ^ p * |maxwellian m0 u temp v| ≤ C := by
  obtain ⟨W, hW, hw⟩ := unitMaxwellian_weighted_bound p hp
  let A := 1 + ‖u‖ + Real.sqrt temp
  let B := m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) /
    ((2 * Real.pi * 1) ^ (-(3 : ℝ) / 2))
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A ^ p * B * W, by positivity, ?_⟩
  intro v
  let z := (Real.sqrt temp)⁻¹ • (v - u)
  have hs : 0 < Real.sqrt temp := Real.sqrt_pos.2 htemp
  have hz : ‖z‖ = (Real.sqrt temp)⁻¹ * ‖v - u‖ := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hvz : ‖v - u‖ = Real.sqrt temp * ‖z‖ := by
    rw [hz, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hnorm : ang v ≤ A * ang z := by
    have hu := one_le_ang z
    have hv := norm_le_ang z
    have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa using (norm_add_le (v - u) u)
    unfold A
    have h1 := mul_le_mul_of_nonneg_left hu (norm_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left hv hs.le
    nlinarith [core_ang_le v]
  have he : -‖z‖ ^ 2 / (2 * (1 : ℝ)) = -‖v - u‖ ^ 2 / (2 * temp) := by
    rw [hvz, mul_pow, Real.sq_sqrt htemp.le]
    field_simp
  have hM : maxwellian m0 u temp v = B * unitMaxwellian z := by
    unfold B unitMaxwellian maxwellian
    rw [sub_zero, he]
    have hn : (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) ≠ 0 := by positivity
    field_simp
  rw [hM, abs_mul, abs_of_pos hB]
  calc
    ang v ^ p * (B * |unitMaxwellian z|) ≤
        (A * ang z) ^ p * (B * |unitMaxwellian z|) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (ang_pos v).le hnorm hp) (by positivity)
    _ = A ^ p * B * (ang z ^ p * |unitMaxwellian z|) := by
      rw [Real.mul_rpow hA.le (ang_pos z).le]
      ring
    _ ≤ A ^ p * B * W :=
      mul_le_mul_of_nonneg_left (hw z) (by positivity)

private lemma core_ofReal_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : essSup (fun x => ENNReal.ofReal (F x)) μ ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, F x ≤ C := by
  have he : ∀ᵐ x ∂μ, ENNReal.ofReal (F x) ≤
      essSup (fun y => ENNReal.ofReal (F y)) μ := by
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [he] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hx.trans h)

private lemma core_toReal_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, F x ≤ C) :
    (essSup (fun x => ENNReal.ofReal (F x)) μ).toReal ≤ C := by
  have he : essSup (fun x => ENNReal.ofReal (F x)) μ ≤ ENNReal.ofReal C := by
    apply essSup_le_of_ae_le
    · filter_upwards [h] with x hx
      exact ENNReal.ofReal_le_ofReal hx
    · exact ⟨⊥, fun _ _ => bot_le⟩
  simpa only [ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private lemma core_ae_weightVel {q : ℝ} {g : Vec3 → ℝ}
    (hg : weightedSupENNVel q g < ⊤) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ q * |g v| ≤ weightedNormVel q g := by
  apply core_ofReal_bound ENNReal.toReal_nonneg
  change weightedSupENNVel q g ≤ ENNReal.ofReal (weightedSupENNVel q g).toReal
  rw [ENNReal.ofReal_toReal hg.ne]

private lemma core_weight_unwrap {q W : ℝ} {v : Vec3} {x : ℝ}
    (hx : ang v ^ q * |x| ≤ W) :
    |x| ≤ W * ang v ^ (-q) := by
  have hv := ang_pos v
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hv _)).2
  simpa only [mul_comm] using hx

private lemma core_difference_bound {p : ℝ} {a b A B : ℝ} (v : Vec3)
    (ha : ang v ^ p * |a| ≤ A) (hb : ang v ^ p * |b| ≤ B) :
    ang v ^ p * |a - b| ≤ A + B := by
  calc
    ang v ^ p * |a - b| ≤ ang v ^ p * (|a| + |b|) :=
      mul_le_mul_of_nonneg_left (abs_sub a b)
        (Real.rpow_nonneg (ang_pos v).le _)
    _ ≤ A + B := by rw [mul_add]; exact add_le_add ha hb

private lemma core_gronwall
    (F : ℝ → ℝ) (T K : ℝ) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t)
    (hb : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, F t ≤ B)
    (hi : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => K * F s) volume 0 t)
    (hs : ∀ t ∈ Icc (0 : ℝ) T,
      F t ≤ F 0 + ∫ s in (0 : ℝ)..t, K * F s) :
    ∀ t ∈ Icc (0 : ℝ) T, F t ≤ Real.exp (K * t) * F 0 := by
  let G := fun s : ℝ => F s / Real.exp (K * s)
  let S := G '' Icc (0 : ℝ) T
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hne : S.Nonempty := ⟨G 0, 0, h0, rfl⟩
  obtain ⟨B, hB⟩ := hb
  have hbd : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs', rfl⟩
    have hge : 1 ≤ Real.exp (K * s) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hK hs'.1)
    exact (div_le_self (hn s hs') hge).trans (hB s hs')
  let A := sSup S
  have hG : ∀ s ∈ Icc (0 : ℝ) T, G s ≤ A := by
    intro s hs'
    exact le_csSup hbd ⟨s, hs', rfl⟩
  have hF : ∀ s ∈ Icc (0 : ℝ) T, F s ≤ A * Real.exp (K * s) := by
    intro s hs'
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hG s hs')
  have hA0 : F 0 ≤ A := by
    simpa using hF 0 h0
  have haux : ∀ t ∈ Icc (0 : ℝ) T,
      F t ≤ F 0 + (A * Real.exp (K * t) - A) := by
    intro t ht
    have hd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => A * Real.exp (K * s))
        (K * (A * Real.exp (K * x))) x := by
      intro x
      have hd' := (((hasDerivAt_id' x).const_mul K).exp).const_mul A
      convert hd' using 1 <;> ring
    have hc : Continuous (fun s : ℝ => K * (A * Real.exp (K * s))) := by
      fun_prop
    have hj := hc.intervalIntegrable (μ := volume) 0 t
    have he : (∫ s in (0 : ℝ)..t, K * (A * Real.exp (K * s))) =
        A * Real.exp (K * t) - A := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hj]
      simp
    apply (hs t ht).trans
    apply add_le_add_right
    rw [← he]
    apply intervalIntegral.integral_mono_on ht.1 (hi t ht) hj
    intro s hs'
    exact mul_le_mul_of_nonneg_left
      (hF s ⟨hs'.1, hs'.2.trans ht.2⟩) hK
  have hA : A ≤ F 0 := by
    by_contra! hlt
    let δ := (A - F 0) / Real.exp (K * T)
    have hd : 0 < δ := div_pos (sub_pos.mpr hlt) (Real.exp_pos _)
    have hb' : A ≤ A - δ := by
      apply csSup_le hne
      rintro _ ⟨s, hs', rfl⟩
      apply (div_le_iff₀ (Real.exp_pos _)).2
      have hmono : Real.exp (K * s) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs'.2 hK)
      have hδ : δ * Real.exp (K * s) ≤ A - F 0 := by
        calc
          δ * Real.exp (K * s) ≤ δ * Real.exp (K * T) :=
            mul_le_mul_of_nonneg_left hmono hd.le
          _ = A - F 0 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
      nlinarith [haux s hs']
    linarith
  intro t ht
  rw [mul_comm]
  exact (hF t ht).trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)

private noncomputable def core_distance3D
    (h k : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h t xv - k t xv|

private lemma core_distance3D_nonneg
    (h k : ℝ → Torus3 × Vec3 → ℝ) (t : ℝ) :
    0 ≤ core_distance3D h k t := by
  apply integral_nonneg
  intro xv
  exact mul_nonneg (sq_nonneg _) (abs_nonneg _)

private lemma core_power_tail (a b : ℝ) (ha : a < -1) (hb : 0 ≤ b) :
    (∫⁻ x in Ioi b, ENNReal.ofReal ((1 + x) ^ a)) =
      ENNReal.ofReal (-((1 + b) ^ (a + 1)) / (a + 1)) := by
  have hc : 0 < 1 + b := by linarith
  have hi : IntegrableOn (fun x : ℝ => x ^ a) (Ioi (1 + b)) volume :=
    integrableOn_Ioi_rpow_of_lt ha hc
  have he : (∫⁻ x in Ioi (1 + b), ENNReal.ofReal (x ^ a)) =
      ENNReal.ofReal (-((1 + b) ^ (a + 1)) / (a + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [integral_Ioi_rpow_of_lt ha hc]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (hc.le.trans (le_of_lt hx)) _
  rw [← he, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  let F := (Ioi (1 + b)).indicator (fun x : ℝ => ENNReal.ofReal (x ^ a))
  have htr : (∫⁻ x : ℝ, F (1 + x)) = ∫⁻ x : ℝ, F x :=
    lintegral_add_left_eq_self F 1
  rw [← htr]
  apply lintegral_congr
  intro x
  unfold F
  simp only [indicator, mem_Ioi, add_lt_add_iff_left]

private lemma core_int_four : Integrable (fun w : Vec3 => ang w ^ (-4 : ℝ)) := by
  let H := fun w : Vec3 => ENNReal.ofReal (ang w ^ (-4 : ℝ))
  have hH : Measurable H := by
    unfold H
    exact (core_ang_meas.pow_const _).ennreal_ofReal
  have hrad := lintegral_div_norm_eq_sphere_radial 0
    (fun w => ENNReal.ofReal ‖w‖ * H w) (by fun_prop)
  have he : (∫⁻ w : Vec3, H w) =
      ∫⁻ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          (ENNReal.ofReal ‖0 + s • ω.1‖ * H (0 + s • ω.1))) ∂sphereArea := by
    rw [← hrad]
    apply lintegral_congr_ae
    have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with w hw
    have hw' : ENNReal.ofReal ‖w‖ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hw)).ne'
    rw [zero_sub, norm_neg, mul_comm, ENNReal.mul_div_cancel_right hw'
      ENNReal.ofReal_ne_top]
  have hray : ∀ ω : Sphere2,
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
        (ENNReal.ofReal ‖0 + s • ω.1‖ * H (0 + s • ω.1))) ≤
          ENNReal.ofReal 4 := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by
      simpa [Metric.mem_sphere] using ω.2
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal 4 *
          ENNReal.ofReal ((1 + s) ^ (-2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 < s := hs
        have hx : ‖0 + s • ω.1‖ = s := by
          rw [zero_add, norm_smul, hω, Real.norm_eq_abs, abs_of_pos hs', mul_one]
        have hy : 0 < ang (0 + s • ω.1) := ang_pos _
        have hy2 := ang_sq (0 + s • ω.1)
        rw [hx] at hy2
        have he4 : ang (0 + s • ω.1) ^ (-4 : ℝ) =
            ((ang (0 + s • ω.1)) ^ 4)⁻¹ := by
          rw [Real.rpow_neg hy.le]
          norm_cast
        have he2 : (1 + s) ^ (-2 : ℝ) = ((1 + s) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (by positivity : 0 ≤ 1 + s)]
          norm_cast
        unfold H
        rw [hx, ← ENNReal.ofReal_mul hs'.le, ← ENNReal.ofReal_mul hs'.le,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), he4, he2]
        apply ENNReal.ofReal_le_ofReal
        have hsq : s * (1 + s) ≤ 2 * ang (0 + s • ω.1) ^ 2 := by
          nlinarith [sq_nonneg (s - 1)]
        have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ s * (1 + s)) hsq 2
        field_simp
        nlinarith
      _ = ENNReal.ofReal 4 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          core_power_tail (-2) 0 (by norm_num) le_rfl]
        norm_num
  have hfin : (∫⁻ w : Vec3, H w) < ⊤ := by
    rw [he]
    apply lt_of_le_of_lt (lintegral_mono hray)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)
  have hm : Measurable (fun w : Vec3 => ang w ^ (-4 : ℝ)) :=
    core_ang_meas.pow_const _
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  convert hfin using 1
  apply lintegral_congr
  intro w
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (ang_pos w).le _)]

private lemma core_nu_envelope {q A : ℝ} (hq : 5 ≤ q) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q)) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * g w) ∧
    nu g v ≤ 2 * ang v * A * (∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have hv := ang_pos v
  have hmaj : ∀ᵐ w : Vec3 ∂volume,
      ‖v - w‖ * g w ≤ 2 * ang v * A * ang w ^ (-4 : ℝ) := by
    filter_upwards [hb] with w hw
    have hw' := ang_pos w
    have hdist : ‖v - w‖ ≤ 2 * ang v * ang w := by
      have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
      have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw'.le
      nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]
    calc
      ‖v - w‖ * g w ≤ (2 * ang v * ang w) * (A * ang w ^ (-q)) :=
        mul_le_mul hdist hw (hn w) (by positivity)
      _ = 2 * ang v * A * ang w ^ (1 + -q) := by
        rw [Real.rpow_add hw', Real.rpow_one]
        ring
      _ ≤ 2 * ang v * A * ang w ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith))
          (by positivity)
  have hi := core_int_four.const_mul (2 * ang v * A)
  have hi' : Integrable (fun w : Vec3 => ‖v - w‖ * g w) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hmaj] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
    exact hw
  refine ⟨hi', ?_⟩
  unfold nu
  rw [← integral_const_mul]
  exact integral_mono_ae hi' hi hmaj

private noncomputable def core_ray (v : Vec3) (g : Vec3 → ℝ) (e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ENNReal.ofReal (g (v + s • e))

private lemma core_ray_meas (v : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (core_ray v g) := by
  unfold core_ray
  exact Measurable.lintegral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun p : Vec3 × ℝ =>
      ENNReal.ofReal p.2 * ENNReal.ofReal (g (v + p.2 • p.1)))
    (by fun_prop)

private lemma core_ray_dist (v : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ ω : Sphere2, core_ray v (fun w => ‖v - w‖ * g w) ω.1 ∂sphereArea) =
      ∫⁻ w : Vec3, ENNReal.ofReal (g w) := by
  unfold core_ray
  rw [← lintegral_div_norm_eq_sphere_radial v
    (fun w => ENNReal.ofReal (‖v - w‖ * g w)) (by fun_prop)]
  apply lintegral_congr_ae
  have hn : ∀ᵐ w : Vec3 ∂volume, w ≠ v := by simp [ae_iff]
  filter_upwards [hn] with w hw
  have hne : ENNReal.ofReal ‖v - w‖ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_sub_pos_iff.mpr (Ne.symm hw))).ne'
  rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm,
    ENNReal.mul_div_cancel_right hne ENNReal.ofReal_ne_top]

private lemma core_ray_ae_mono (v : Vec3) {g G : Vec3 → ℝ}
    (hg : Measurable g) (hG : Measurable G)
    (h : ∀ᵐ w : Vec3 ∂volume, g w ≤ G w) :
    ∀ᵐ ω : Sphere2 ∂sphereArea, core_ray v g ω.1 ≤ core_ray v G ω.1 := by
  let d := fun w : Vec3 => max (g w - G w) 0
  have hd : Measurable d := by unfold d; fun_prop
  have hz : (∫⁻ ω : Sphere2, core_ray v d ω.1 ∂sphereArea) = 0 := by
    unfold core_ray
    rw [← lintegral_div_norm_eq_sphere_radial v
      (fun w => ENNReal.ofReal (d w)) hd.ennreal_ofReal]
    calc
      _ = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [h] with w hw
        simp [d, max_eq_right (sub_nonpos.mpr hw)]
      _ = 0 := by simp
  have hae : ∀ᵐ ω : Sphere2 ∂sphereArea, core_ray v d ω.1 = 0 := by
    exact (lintegral_eq_zero_iff
      ((core_ray_meas v hd).comp measurable_subtype_coe)).mp hz
  filter_upwards [hae] with ω hω
  unfold core_ray at hω ⊢
  have hh : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal s * ENNReal.ofReal (d (v + s • ω.1)) = 0 :=
    (lintegral_eq_zero_iff (by fun_prop)).mp hω
  apply lintegral_mono_ae
  filter_upwards [hh, ae_restrict_mem measurableSet_Ioi] with s hs hs'
  have hsp : 0 < s := hs'
  have hdz : ENNReal.ofReal (d (v + s • ω.1)) = 0 :=
    (mul_eq_zero.mp hs).resolve_left (ENNReal.ofReal_pos.mpr hsp).ne'
  have hle := ENNReal.ofReal_eq_zero.mp hdz
  have hsub : g (v + s • ω.1) - G (v + s • ω.1) ≤ 0 :=
    (le_max_left _ _).trans hle
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_nonpos.mp hsub)) _

private lemma core_z5_rays (hZ5 : ZhuCarlemanZ5)
    {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgn : ∀ w, 0 ≤ g w) (hhn : ∀ w, 0 ≤ h w) (v : Vec3) :
    QplusENN g h v =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          core_ray v g ω.1 * core_ray v h (orthoDir ω θ)) ∂sphereArea := by
  rw [hZ5 g h hg hh hgn hhn v]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  let e := orthoDir ω θ
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s * ENNReal.ofReal (g (v + s • ω.1))) * core_ray v h e := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 ≤ s := le_of_lt hs
      unfold core_ray
      rw [← lintegral_const_mul _ (by fun_prop :
        Measurable (fun r : ℝ => ENNReal.ofReal r *
          ENNReal.ofReal (h (v + r • e))))]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr' : 0 ≤ r := le_of_lt hr
      rw [ENNReal.ofReal_mul (mul_nonneg hs' (hgn _)),
        ENNReal.ofReal_mul hs', ENNReal.ofReal_mul hr']
    _ = core_ray v g ω.1 * core_ray v h e := by
      unfold core_ray
      apply lintegral_mul_const
      fun_prop

private lemma core_QplusENN_mono_second (hZ5 : ZhuCarlemanZ5)
    {M g G : Vec3 → ℝ} (hM : Measurable M) (hg : Measurable g) (hG : Measurable G)
    (hMn : ∀ w, 0 ≤ M w) (hgn : ∀ w, 0 ≤ g w) (hGn : ∀ w, 0 ≤ G w)
    (h : ∀ᵐ w : Vec3 ∂volume, g w ≤ G w) (v : Vec3) :
    QplusENN M g v ≤ QplusENN M G v := by
  rw [core_z5_rays hZ5 hM hg hMn hgn v, core_z5_rays hZ5 hM hG hMn hGn v]
  have hm := core_ray_meas v hM
  have hg' := core_ray_meas v hg
  have hG' := core_ray_meas v hG
  rw [sphere_ortho_swap (fun a b => core_ray v M a * core_ray v g b)
      (by unfold Function.uncurry; fun_prop),
    sphere_ortho_swap (fun a b => core_ray v M a * core_ray v G b)
      (by unfold Function.uncurry; fun_prop)]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [core_ray_ae_mono v hg hG h] with ω hω
  apply lintegral_mono
  intro θ
  exact mul_le_mul_right hω _

private lemma core_ofReal_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf))
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

private lemma core_Qplus_le_ENN {g h : Vec3 → ℝ}
    (hg : ∀ w, 0 ≤ g w) (hh : ∀ w, 0 ≤ h w) (v : Vec3) :
    ENNReal.ofReal (Qplus g h v) ≤ QplusENN g h v := by
  unfold Qplus QplusENN
  apply le_trans (core_ofReal_integral_le _ ?_)
  · apply lintegral_mono
    intro w
    apply core_ofReal_integral_le
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hh _))
  · intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hh _))

private lemma core_ang_power (q : ℝ) (v : Vec3) :
    ang v ^ (-q) = (1 + ‖v‖ ^ 2) ^ (-q / 2) := by
  rw [← ang_sq, ← Real.rpow_natCast_mul (ang_pos v).le]
  congr 1
  push_cast
  ring

private lemma core_plane_power (q A : ℝ) (hq : 6 < q) (hA : 0 ≤ A)
    (v : Vec3) (ω : Sphere2) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      core_ray v (fun w => A * ang w ^ (-q)) (orthoDir ω θ)) =
      ENNReal.ofReal
        (Real.pi * (A * (2 / (q - 2)) * angR (inner ℝ v ω.1) ^ (2 - q))) := by
  let F := fun x : ℝ => ENNReal.ofReal A * ENNReal.ofReal ((1 + x) ^ (-q / 2))
  have hF : Measurable F := by unfold F; fun_prop
  have he :
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        core_ray v (fun w => A * ang w ^ (-q)) (orthoDir ω θ)) =
      ENNReal.ofReal Real.pi *
        ∫⁻ x in Ioi ((inner ℝ v ω.1) ^ 2), F x := by
    rw [← plane_radial_integral ω v F hF]
    apply lintegral_congr
    intro θ
    unfold core_ray
    apply lintegral_congr
    intro r
    unfold F
    rw [ENNReal.ofReal_mul hA, core_ang_power]
  rw [he]
  unfold F
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    core_power_tail (-q / 2) _ (by linarith) (sq_nonneg _)]
  let β := inner ℝ v ω.1
  have hp : (1 + β ^ 2) ^ (-q / 2 + 1) = angR β ^ (2 - q) := by
    rw [← angR_sq, ← Real.rpow_natCast_mul (angR_pos β).le]
    congr 1
    push_cast
    ring
  change ENNReal.ofReal Real.pi *
      (ENNReal.ofReal A * ENNReal.ofReal (-((1 + β ^ 2) ^ (-q / 2 + 1)) /
        (-q / 2 + 1))) = _
  rw [hp, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  change _ = Real.pi * (A * (2 / (q - 2)) * angR β ^ (2 - q))
  have hq' : q - 2 ≠ 0 := by linarith
  have hq'' : -q / 2 + 1 ≠ 0 := by linarith
  have hscalar : -(angR β ^ (2 - q)) / (-q / 2 + 1) =
      2 / (q - 2) * angR β ^ (2 - q) := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_div_iff hq'' hq').2
    ring
  rw [hscalar]
  ring

private lemma core_ray_geometry (v : Vec3) (ω : Sphere2) (s : ℝ) :
    ang v ≤ angR (inner ℝ v ω.1) + ang (v + s • ω.1) ∧
    ang v ≤ ‖v - (v + s • ω.1)‖ + 2 * ang (v + s • ω.1) := by
  have hω : ‖ω.1‖ = 1 := by simpa [Metric.mem_sphere] using ω.2
  have he : ‖v + s • ω.1‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (s * inner ℝ v ω.1) + s ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hω, mul_one,
      Real.norm_eq_abs, sq_abs]
  have h1 := ang_sq v
  have h2 := ang_sq (v + s • ω.1)
  have h3 := angR_sq (inner ℝ v ω.1)
  have h4 := ang_pos v
  have h5 := ang_pos (v + s • ω.1)
  have h6 := angR_pos (inner ℝ v ω.1)
  constructor
  · nlinarith [sq_nonneg (s + inner ℝ v ω.1), mul_pos h5 h6]
  · have ht : ‖v‖ ≤ ‖v - (v + s • ω.1)‖ + ‖v + s • ω.1‖ := by
      simpa using norm_add_le (v - (v + s • ω.1)) (v + s • ω.1)
    linarith [core_ang_le v, norm_le_ang (v + s • ω.1),
      one_le_ang (v + s • ω.1)]

private lemma core_power_geometry {q B : ℝ} (hq : 6 < q) (hB : 1 < B)
    (v : Vec3) (ω : Sphere2) (s : ℝ) :
    ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q) ≤
      B ^ q * ‖v - (v + s • ω.1)‖ ^ 2 +
      (2 * B / (B - 1)) ^ q * ang (v + s • ω.1) ^ q := by
  let a := angR (inner ℝ v ω.1)
  let b := ang v
  let c := ang (v + s • ω.1)
  let d := ‖v - (v + s • ω.1)‖
  let D := 2 * B / (B - 1)
  have ha : 1 ≤ a := one_le_angR _
  have ha' : 0 < a := angR_pos _
  have hb : 0 < b := ang_pos _
  have hc : 0 < c := ang_pos _
  have hd : 0 ≤ d := norm_nonneg _
  have hB' : 0 < B := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨hgeom1, hgeom2⟩ := core_ray_geometry v ω s
  change b ≤ a + c at hgeom1
  change b ≤ d + 2 * c at hgeom2
  change b ^ q * a ^ (2 - q) ≤ B ^ q * d ^ 2 + D ^ q * c ^ q
  by_cases hsmall : b ≤ D * c
  · have hap : a ^ (2 - q) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le ha
        (show 2 - q ≤ (0 : ℝ) by linarith)
    calc
      b ^ q * a ^ (2 - q) ≤ b ^ q :=
        mul_le_of_le_one_right (by positivity) hap
      _ ≤ (D * c) ^ q := Real.rpow_le_rpow hb.le hsmall hq0
      _ = D ^ q * c ^ q := Real.mul_rpow hD.le hc.le
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hbc : 2 * B * c < b * (B - 1) := by
      have hh : D * c < b := lt_of_not_ge hsmall
      unfold D at hh
      rw [div_mul_eq_mul_div] at hh
      exact (div_lt_iff₀ (by linarith : 0 < B - 1)).mp hh
    have hba : b ≤ B * a := by
      have h := mul_le_mul_of_nonneg_left hgeom1 hB'.le
      nlinarith [mul_pos hB' hc]
    have hbd : b ≤ B * d := by
      have h := mul_le_mul_of_nonneg_left hgeom2 hB'.le
      nlinarith
    have hpow : b ^ (q - 2) ≤ (B * a) ^ (q - 2) :=
      Real.rpow_le_rpow hb.le hba (by linarith)
    have hsq : b ^ 2 ≤ (B * d) ^ 2 := pow_le_pow_left₀ hb.le hbd 2
    have he : b ^ q = b ^ (q - 2) * b ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hb]
      congr 1
      push_cast
      ring
    have heB : B ^ (q - 2) * B ^ 2 = B ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hB']
      congr 1
      push_cast
      ring
    have hea : a ^ (q - 2) * a ^ (2 - q) = 1 := by
      rw [← Real.rpow_add ha', show q - 2 + (2 - q) = 0 by ring, Real.rpow_zero]
    calc
      b ^ q * a ^ (2 - q) = (b ^ (q - 2) * b ^ 2) * a ^ (2 - q) := by rw [he]
      _ ≤ ((B * a) ^ (q - 2) * (B * d) ^ 2) * a ^ (2 - q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpow hsq (sq_nonneg _) (by positivity))
          (by positivity)
      _ = (B ^ (q - 2) * B ^ 2) * d ^ 2 *
          (a ^ (q - 2) * a ^ (2 - q)) := by
        rw [Real.mul_rpow hB'.le ha'.le, mul_pow]
        ring
      _ = B ^ q * d ^ 2 := by rw [heB, hea, mul_one]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma core_M_moment (p m0 temp : ℝ) (u : Vec3)
    (hp : 0 ≤ p) (hm0 : 0 < m0) (htemp : 0 < temp) :
    Integrable (fun w : Vec3 => ang w ^ p * maxwellian m0 u temp w) := by
  obtain ⟨C, hC, hbound⟩ :=
    core_M_bound (p + 4) m0 temp u (by linarith) hm0 htemp
  have hm := core_M_meas m0 temp u
  have ha := core_ang_meas
  apply (core_int_four.const_mul C).mono' (by fun_prop)
  filter_upwards with w
  have hw := ang_pos w
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw _)]
  have h := hbound w
  rw [Real.rpow_add hw] at h
  rw [Real.rpow_neg hw.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hw _)).2
  calc
    ang w ^ p * |maxwellian m0 u temp w| * ang w ^ (4 : ℝ) =
        ang w ^ p * ang w ^ (4 : ℝ) * |maxwellian m0 u temp w| := by ring
    _ ≤ C := h

private lemma core_ray_potential_bound (H : Vec3 → ℝ)
    (hH : Measurable H) (hn : ∀ w, 0 ≤ H w) (hi : Integrable H)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w, H w ≤ C) (v : Vec3) :
    (∫⁻ ω : Sphere2, core_ray v H ω.1 ∂sphereArea) ≤
      ENNReal.ofReal (C * (4 * Real.pi) + ∫ w, H w) := by
  let G := fun w : Vec3 => ‖v - w‖ * H w
  have hG : Measurable G := by unfold G; fun_prop
  have hpoint : ∀ ω : Sphere2,
      core_ray v H ω.1 ≤ ENNReal.ofReal C + core_ray v G ω.1 := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simpa [Metric.mem_sphere] using ω.2
    let I := (Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => ENNReal.ofReal C)
    have hI : Measurable I := measurable_const.indicator measurableSet_Ioc
    have hIc : (∫⁻ s in Ioi (0 : ℝ), I s) = ENNReal.ofReal C := by
      unfold I
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    unfold core_ray
    rw [← hIc, ← lintegral_add_left hI]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hd : ‖v - (v + s • ω.1)‖ = s := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, hω,
        Real.norm_eq_abs, abs_of_pos hs', mul_one]
    by_cases hle : s ≤ 1
    · have hmem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs', hle⟩
      have hIe : I s = ENNReal.ofReal C := indicator_of_mem hmem _
      rw [hIe]
      apply le_add_right
      rw [← ENNReal.ofReal_mul hs'.le]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_left (hn _) hle).trans (hb _))
    · apply le_add_left
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      unfold G
      rw [hd]
      exact le_mul_of_one_le_left (hn _) (le_of_not_ge hle)
  calc
    _ ≤ ∫⁻ ω : Sphere2, ENNReal.ofReal C + core_ray v G ω.1 ∂sphereArea :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (C * (4 * Real.pi) + ∫ w, H w) := by
      rw [lintegral_add_left measurable_const, lintegral_const, sphereArea_univ_eq]
      unfold G
      rw [core_ray_dist v hH, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall hn), ← ENNReal.ofReal_mul hC,
        ENNReal.ofReal_add (by positivity) (integral_nonneg hn)]

private lemma core_radial_gain_bound
    {q B : ℝ} (hq : 6 < q) (hB : 1 < B)
    {M : Vec3 → ℝ} (hM : Measurable M) (hn : ∀ w, 0 ≤ M w)
    (v : Vec3) (hi : Integrable (fun w => ‖v - w‖ * M w))
    {U : ℝ} (hU : 0 ≤ U)
    (hpot : (∫⁻ ω : Sphere2,
      core_ray v (fun w => ang w ^ q * M w) ω.1 ∂sphereArea) ≤ ENNReal.ofReal U) :
    (∫⁻ ω : Sphere2, ENNReal.ofReal
      (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)) *
        core_ray v M ω.1 ∂sphereArea) ≤
      ENNReal.ofReal
        (B ^ q * nu M v + (2 * B / (B - 1)) ^ q * U) := by
  let D := 2 * B / (B - 1)
  let L := fun w : Vec3 => ‖v - w‖ * (‖v - w‖ * M w)
  let H := fun w : Vec3 => ang w ^ q * M w
  have ha := core_ang_meas
  have hL : Measurable L := by unfold L; fun_prop
  have hH : Measurable H := by unfold H; fun_prop
  have hB0 : 0 < B := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hν : 0 ≤ nu M v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hn w))
  have hdist : (∫⁻ ω : Sphere2, core_ray v L ω.1 ∂sphereArea) =
      ENNReal.ofReal (nu M v) := by
    unfold L
    rw [core_ray_dist v (by fun_prop : Measurable (fun w => ‖v - w‖ * M w))]
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun w => mul_nonneg (norm_nonneg _) (hn w)))).symm
  have hpoint : ∀ ω : Sphere2,
      ENNReal.ofReal (ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)) *
        core_ray v M ω.1 ≤
      ENNReal.ofReal (B ^ q) * core_ray v L ω.1 +
        ENNReal.ofReal (D ^ q) * core_ray v H ω.1 := by
    intro ω
    unfold core_ray
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← lintegral_add_left (by fun_prop :
      Measurable (fun s : ℝ => ENNReal.ofReal (B ^ q) *
        (ENNReal.ofReal s * ENNReal.ofReal (L (v + s • ω.1)))))]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := le_of_lt hs
    let w := v + s • ω.1
    have hw := ang_pos w
    have hv := ang_pos v
    have hβ := angR_pos (inner ℝ v ω.1)
    have hMw := hn w
    have hLw : 0 ≤ L w := mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hMw)
    have hHw : 0 ≤ H w := mul_nonneg (by positivity) hMw
    change ENNReal.ofReal _ * (ENNReal.ofReal s * ENNReal.ofReal (M w)) ≤
      ENNReal.ofReal (B ^ q) * (ENNReal.ofReal s * ENNReal.ofReal (L w)) +
      ENNReal.ofReal (D ^ q) * (ENNReal.ofReal s * ENNReal.ofReal (H w))
    rw [← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_mul hs',
      ← ENNReal.ofReal_mul hs',
      ← ENNReal.ofReal_mul (by positivity :
        0 ≤ ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ q),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ q),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hgeom := core_power_geometry hq hB v ω s
    change ang v ^ q * angR (inner ℝ v ω.1) ^ (2 - q) ≤
      B ^ q * ‖v - w‖ ^ 2 + D ^ q * ang w ^ q at hgeom
    calc
      _ ≤ (B ^ q * ‖v - w‖ ^ 2 + D ^ q * ang w ^ q) * (s * M w) :=
        mul_le_mul_of_nonneg_right hgeom (mul_nonneg hs' hMw)
      _ = _ := by unfold L H; ring
  have hmL : Measurable (fun ω : Sphere2 =>
      ENNReal.ofReal (B ^ q) * core_ray v L ω.1) :=
    measurable_const.mul ((core_ray_meas v hL).comp measurable_subtype_coe)
  apply le_trans (lintegral_mono hpoint)
  rw [lintegral_add_left hmL, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdist]
  change _ ≤ ENNReal.ofReal (B ^ q * nu M v + D ^ q * U)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ q),
    ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ q)]
  exact add_le_add le_rfl (mul_le_mul_right hpot _)

private lemma core_gain_envelope
    (hZ5 : ZhuCarlemanZ5) {q B A U : ℝ}
    (hq : 6 < q) (hB : 1 < B) (hA : 0 ≤ A) (hU : 0 ≤ U)
    {M g : Vec3 → ℝ} (hM : Measurable M) (hg : Measurable g)
    (hMn : ∀ w, 0 ≤ M w) (hgn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q))
    (v : Vec3) (hi : Integrable (fun w => ‖v - w‖ * M w))
    (hpot : (∫⁻ ω : Sphere2,
      core_ray v (fun w => ang w ^ q * M w) ω.1 ∂sphereArea) ≤ ENNReal.ofReal U) :
    ang v ^ q * Qplus M g v ≤
      A * (2 / (q - 2)) *
        (B ^ q * nu M v + (2 * B / (B - 1)) ^ q * U) := by
  let G := fun w : Vec3 => A * ang w ^ (-q)
  let E := ang v ^ q
  let c := 2 / (q - 2)
  let D := 2 * B / (B - 1)
  have hv := ang_pos v
  have hE : 0 < E := by unfold E; positivity
  have hc : 0 < c := div_pos (by norm_num) (by linarith)
  have hB' : 0 < B := by linarith
  have hD : 0 < D := div_pos (by positivity) (by linarith)
  have hν : 0 ≤ nu M v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hMn w))
  have ha := core_ang_meas
  have hG : Measurable G := by unfold G; fun_prop
  have hGn : ∀ w, 0 ≤ G w := by
    intro w
    exact mul_nonneg hA (Real.rpow_nonneg (ang_pos w).le _)
  have hmono := core_QplusENN_mono_second hZ5 hM hg hG hMn hgn hGn hb v
  have hplane : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        core_ray v M ω.1 * core_ray v G (orthoDir ω θ)) =
      core_ray v M ω.1 * ENNReal.ofReal
        (Real.pi * (A * c * angR (inner ℝ v ω.1) ^ (2 - q))) := by
    intro ω
    have hdir : Measurable (orthoDir ω) := by
      unfold orthoDir
      fun_prop
    have hmeas : Measurable (fun θ : ℝ => core_ray v G (orthoDir ω θ)) :=
      (core_ray_meas v hG).comp hdir
    rw [lintegral_const_mul _ hmeas]
    exact congrArg (fun x => core_ray v M ω.1 * x)
      (core_plane_power q A hq hA v ω)
  have he :
      ENNReal.ofReal E * QplusENN M G v =
      ENNReal.ofReal (A * c) *
        ∫⁻ ω : Sphere2, ENNReal.ofReal
          (E * angR (inner ℝ v ω.1) ^ (2 - q)) *
            core_ray v M ω.1 ∂sphereArea := by
    rw [core_z5_rays hZ5 hM hG hMn hGn v, ← mul_assoc,
      ← ENNReal.ofReal_mul hE.le,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro ω
    rw [hplane ω]
    have hβ := angR_pos (inner ℝ v ω.1)
    rw [mul_comm (core_ray v M ω.1)
        (ENNReal.ofReal (Real.pi * (A * c * angR (inner ℝ v ω.1) ^ (2 - q)))),
      ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ E * (1 / Real.pi))]
    have hreal :
        E * (1 / Real.pi) * (Real.pi * (A * c * angR (inner ℝ v ω.1) ^ (2 - q))) =
        A * c * (E * angR (inner ℝ v ω.1) ^ (2 - q)) := by
      field_simp
      <;> ring
    rw [hreal, ENNReal.ofReal_mul (mul_nonneg hA hc.le), mul_assoc]
  have hrad := core_radial_gain_bound hq hB hM hMn v hi hU hpot
  have hrhs : 0 ≤ A * c * (B ^ q * nu M v + D ^ q * U) := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).mp
  change ENNReal.ofReal (E * Qplus M g v) ≤ _
  rw [ENNReal.ofReal_mul hE.le]
  calc
    _ ≤ ENNReal.ofReal E * QplusENN M G v :=
      mul_le_mul_right ((core_Qplus_le_ENN hMn hgn v).trans hmono) _
    _ = _ := he
    _ ≤ ENNReal.ofReal (A * c) *
        ENNReal.ofReal (B ^ q * nu M v + D ^ q * U) :=
      mul_le_mul_right hrad _
    _ = _ := (ENNReal.ofReal_mul (mul_nonneg hA hc.le)).symm

private lemma core_gain_coefficient (q : ℝ) (hq : 6 < q) :
    ∃ B η : ℝ, 1 < B ∧ 0 < η ∧ η < 1 / 4 ∧
      4 / (q - 2) * B ^ q ≤ 1 - 3 * η := by
  have hq' : 0 < q - 2 := by linarith
  have hlt : 4 / (q - 2) < 1 := by
    rw [div_lt_iff₀ hq']
    linarith
  let η := (1 - 4 / (q - 2)) / 4
  have hη : 0 < η := by unfold η; linarith
  have hη' : η < 1 / 4 := by
    have hp : 0 < 4 / (q - 2) := by positivity
    unfold η
    linarith
  have hc : ContinuousAt (fun x : ℝ => 4 / (q - 2) * x ^ q) 1 := by
    fun_prop
  have hval : 4 / (q - 2) * (1 : ℝ) ^ q < 1 - 3 * η := by
    rw [Real.one_rpow, mul_one]
    unfold η
    linarith
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      4 / (q - 2) * x ^ q < 1 - 3 * η :=
    (hc.eventually (gt_mem_nhds hval)).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨B, hB, hB'⟩ := (hright.and hev).exists
  exact ⟨B, η, hB, hη, hη', hB'.le⟩

private lemma core_M_nu_lower (m0 temp : ℝ) (u : Vec3)
    (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ m L : ℝ, 0 < m ∧ 0 ≤ L ∧ ∀ v : Vec3,
      Integrable (fun w : Vec3 => ‖v - w‖ * maxwellian m0 u temp w) ∧
      m * ‖v‖ - L ≤ nu (maxwellian m0 u temp) v := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := core_M_meas _ _ _
  have hMp : ∀ w, 0 < M w := maxwellian_pos hm0 htemp u
  have hi : Integrable M := by
    simpa [M] using core_M_moment 0 m0 temp u le_rfl hm0 htemp
  have hi1 : Integrable (fun w : Vec3 => ang w * M w) := by
    simpa [M] using core_M_moment 1 m0 temp u (by norm_num) hm0 htemp
  have hmass : 0 < ∫ w, M w := by
    apply (integral_pos_iff_support_of_nonneg (fun w => (hMp w).le) hi).mpr
    have hs : Function.support M = univ := by
      ext w
      simp [Function.mem_support, (hMp w).ne']
    rw [hs]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hiw : Integrable (fun w : Vec3 => ‖w‖ * M w) := by
    apply hi1.mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hMp w).le)]
    exact mul_le_mul_of_nonneg_right (norm_le_ang _) (hMp w).le
  refine ⟨∫ w, M w, ∫ w, ‖w‖ * M w, hmass,
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hMp w).le), ?_⟩
  intro v
  have hiv : Integrable (fun w : Vec3 => ‖v - w‖ * M w) := by
    apply ((hi.const_mul ‖v‖).add hiw).mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hMp w).le)]
    change ‖v - w‖ * M w ≤ ‖v‖ * M w + ‖w‖ * M w
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le v w) (hMp w).le
  refine ⟨hiv, ?_⟩
  change (∫ w, M w) * ‖v‖ - (∫ w, ‖w‖ * M w) ≤
    ∫ w, ‖v - w‖ * M w
  rw [mul_comm, ← integral_const_mul, ← integral_sub (hi.const_mul ‖v‖) hiw]
  apply integral_mono ((hi.const_mul ‖v‖).sub hiw) hiv
  intro w
  change ‖v‖ * M w - ‖w‖ * M w ≤ ‖v - w‖ * M w
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_norm_le v w) (hMp w).le

theorem lem_gainlarge
    (hZ5 : ZhuCarlemanZ5)
    (q m0 temp : ℝ) (u : Vec3)
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ (η1 R : ℝ), 0 < η1 ∧ η1 < 1 / 4 ∧ 1 ≤ R ∧
      ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) → weightedSupENNVel q g < ⊤ →
        ∀ v : Vec3, R ≤ ‖v‖ →
          ang v ^ q * (2 * Qplus M g v + M v * nu g v) ≤
            (1 - 2 * η1) * nu M v * weightedNormVel q g := by
  let M := maxwellian m0 u temp
  have hM : Measurable M := core_M_meas _ _ _
  have hn : ∀ w, 0 ≤ M w := fun w => (maxwellian_pos hm0 htemp u w).le
  obtain ⟨B, η, hB, hη, hη', hcoef⟩ := core_gain_coefficient q hq
  obtain ⟨m, L, hm, hL, hν⟩ := core_M_nu_lower m0 temp u hm0 htemp
  obtain ⟨C, hC, hb⟩ := core_M_bound q m0 temp u (by linarith) hm0 htemp
  obtain ⟨C', hC', hb'⟩ := core_M_bound (q + 1) m0 temp u (by linarith) hm0 htemp
  let H := fun w : Vec3 => ang w ^ q * M w
  have ha := core_ang_meas
  have hHm : Measurable H := by unfold H; fun_prop
  have hHn : ∀ w, 0 ≤ H w :=
    fun w => mul_nonneg (Real.rpow_nonneg (ang_pos w).le _) (hn w)
  have hHi : Integrable H := core_M_moment q m0 temp u (by linarith) hm0 htemp
  have hHb : ∀ w, H w ≤ C := by
    intro w
    simpa [H, M, abs_of_nonneg (hn w)] using hb w
  let U := C * (4 * Real.pi) + ∫ w, H w
  have hU : 0 ≤ U :=
    add_nonneg (by positivity) (integral_nonneg hHn)
  let J := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hJ : 0 ≤ J := integral_nonneg
    (fun w => Real.rpow_nonneg (ang_pos w).le _)
  let D := 2 * B / (B - 1)
  have hB0 : 0 < B := by linarith
  have hD : 0 < D := by unfold D; positivity
  let K := 4 / (q - 2) * (D ^ q * U) + 2 * C' * J
  have hK : 0 ≤ K := by
    have hq' : 0 < q - 2 := by linarith
    unfold K
    positivity
  let R := max 1 ((K / η + L) / m)
  refine ⟨η, R, hη, hη', le_max_left _ _, ?_⟩
  intro g hg hgn hfin v hv
  let A := weightedNormVel q g
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-q) := by
    filter_upwards [core_ae_weightVel hfin] with w hw
    have h := core_weight_unwrap hw
    rw [abs_of_nonneg (hgn w)] at h
    exact h
  have hpot := core_ray_potential_bound H hHm hHn hHi hC hHb v
  have hgain := core_gain_envelope hZ5 hq hB hA hU hM hg hn hgn hgb v
    (hν v).1 hpot
  have hfreq := (core_nu_envelope (show 5 ≤ q by linarith) hA hg hgn hgb v).2
  have hνn : 0 ≤ nu M v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hn w))
  have hlarge : K ≤ η * nu M v := by
    have hr : (K / η + L) / m ≤ ‖v‖ :=
      (le_max_right _ _).trans hv
    have hr' := (div_le_iff₀ hm).mp hr
    have hr'' : K / η ≤ nu M v := by
      have hl : m * ‖v‖ - L ≤ nu M v := (hν v).2
      nlinarith
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp hr''
  have hM' : ang v ^ q * M v * ang v ≤ C' := by
    have hx := hb' v
    rw [Real.rpow_add (ang_pos v), Real.rpow_one,
      abs_of_nonneg (hn v)] at hx
    change ang v ^ q * ang v * M v ≤ C' at hx
    nlinarith
  have hloss : ang v ^ q * (M v * nu g v) ≤ 2 * C' * J * A := by
    have hmv := hn v
    have hav := ang_pos v
    calc
      ang v ^ q * (M v * nu g v) =
          (ang v ^ q * M v) * nu g v := by ring
      _ ≤ (ang v ^ q * M v) * (2 * ang v * A * J) :=
        mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = 2 * (ang v ^ q * M v * ang v) * J * A := by ring
      _ ≤ 2 * C' * J * A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM' (by norm_num)) hJ) hA
  have hcoef' : 4 / (q - 2) * B ^ q * nu M v + K ≤
      (1 - 2 * η) * nu M v := by
    have hc := mul_le_mul_of_nonneg_right hcoef hνn
    nlinarith
  change ang v ^ q * (2 * Qplus M g v + M v * nu g v) ≤
    (1 - 2 * η) * nu M v * A
  change ang v ^ q * Qplus M g v ≤
    A * (2 / (q - 2)) * (B ^ q * nu M v + D ^ q * U) at hgain
  calc
    _ = 2 * (ang v ^ q * Qplus M g v) + ang v ^ q * (M v * nu g v) := by ring
    _ ≤ 2 * (A * (2 / (q - 2)) * (B ^ q * nu M v + D ^ q * U)) +
        2 * C' * J * A :=
      add_le_add (mul_le_mul_of_nonneg_left hgain (by norm_num)) hloss
    _ = (4 / (q - 2) * B ^ q * nu M v + K) * A := by
      unfold K
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' hA

private lemma core_quadratic_gain (hZ4 : ZhuGainLossZ4)
    {p : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec3 → ℝ), Measurable g →
      (∀ w, 0 ≤ g w) → weightedSupENNVel p g < ⊤ →
      ∀ B : ℝ, weightedNormVel p g ≤ B →
      ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * g w) →
        ang v ^ p * g v ≤ B →
        ang v ^ p * (Qplus g g v + g v * nu g v) ≤ B * (C * nu g v) := by
  obtain ⟨ζ, Cp, hζ, _, hCp, hgain⟩ := hZ4 p hp
  refine ⟨2 + Cp, by positivity, ?_⟩
  intro g hg hn hfin B hB v hi hv
  have hν : 0 ≤ nu g v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hn w))
  let S := {w : Vec3 | ζ * ang v ≤ ang w}
  let D := fun w : Vec3 => |w 0 - v 0| * g w
  have hS : MeasurableSet S := measurableSet_le measurable_const core_ang_meas
  have htail : (∫ w in S, D w) ≤ nu g v := by
    rw [← integral_indicator hS]
    by_cases hI : Integrable (S.indicator D)
    · unfold nu
      apply integral_mono hI hi
      intro w
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw]
        unfold D
        apply mul_le_mul_of_nonneg_right _ (hn w)
        calc
          |w 0 - v 0| = |(w - v) 0| := rfl
          _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
          _ = ‖v - w‖ := norm_sub_rev _ _
      · rw [indicator_of_notMem hw]
        exact mul_nonneg (norm_nonneg _) (hn w)
    · rw [integral_undef hI]
      exact hν
  have hcoef : (1 - ζ) * nu g v + Cp * (∫ w in S, D w) ≤
      (1 + Cp) * nu g v := by
    linarith only [mul_nonneg hζ.le hν,
      mul_le_mul_of_nonneg_left htail hCp.le]
  have hnorm : 0 ≤ weightedNormVel p g := ENNReal.toReal_nonneg
  have hplus : ang v ^ p * Qplus g g v ≤ B * ((1 + Cp) * nu g v) := by
    apply (hgain g hg hn hfin v).trans
    exact (mul_le_mul_of_nonneg_left hcoef hnorm).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))
  calc
    ang v ^ p * (Qplus g g v + g v * nu g v) =
        ang v ^ p * Qplus g g v + (ang v ^ p * g v) * nu g v := by ring
    _ ≤ B * ((1 + Cp) * nu g v) + B * nu g v :=
      add_le_add hplus (mul_le_mul_of_nonneg_right hv hν)
    _ = B * ((2 + Cp) * nu g v) := by ring

private lemma core_QplusENN_swap (hZ5 : ZhuCarlemanZ5)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w) (v : Vec3) :
    QplusENN f g v = QplusENN g f v := by
  rw [core_z5_rays hZ5 hf hg hfn hgn v, core_z5_rays hZ5 hg hf hgn hfn v]
  have h1 := core_ray_meas v hf
  have h2 := core_ray_meas v hg
  rw [sphere_ortho_swap (fun a b => core_ray v f a * core_ray v g b)
    (by unfold Function.uncurry; fun_prop)]
  congr 1
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro θ
  exact mul_comm _ _

private lemma core_QplusENN_finite (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    (hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p))
    (v : Vec3) : QplusENN f g v < ⊤ := by
  let G := fun w : Vec3 => A * ang w ^ (-p)
  have ha := core_ang_meas
  have hG : Measurable G := by unfold G; fun_prop
  have hGn : ∀ w, 0 ≤ G w := fun w =>
    mul_nonneg hA (Real.rpow_nonneg (ang_pos w).le _)
  have hGb : ∀ w, G w ≤ A := by
    intro w
    apply mul_le_of_le_one_right hA
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang w)
      (show -p ≤ (0 : ℝ) by linarith)
  have hGi : Integrable G := by
    apply (core_int_four.const_mul A).mono' hG.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (hGn w)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)) hA
  have hpot := core_ray_potential_bound G hG hGn hGi hA hGb v
  have hpot' : (∫⁻ ω : Sphere2, core_ray v G ω.1 ∂sphereArea) < ⊤ :=
    lt_of_le_of_lt hpot ENNReal.ofReal_lt_top
  have hmono : QplusENN f g v ≤ QplusENN G G v := by
    apply (core_QplusENN_mono_second hZ5 hf hg hG hfn hgn hGn hgb v).trans
    rw [core_QplusENN_swap hZ5 hf hG hfn hGn v]
    exact core_QplusENN_mono_second hZ5 hG hf hG hGn hfn hGn hfb v
  apply lt_of_le_of_lt hmono
  rw [core_z5_rays hZ5 hG hG hGn hGn v]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  let K := Real.pi * (A * (2 / (p - 2)))
  have hK : 0 ≤ K := by
    have hp' : 0 < p - 2 := by linarith
    unfold K
    positivity
  have hpoint : ∀ ω : Sphere2,
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        core_ray v G ω.1 * core_ray v G (orthoDir ω θ)) ≤
      core_ray v G ω.1 * ENNReal.ofReal K := by
    intro ω
    have hdir : Measurable (orthoDir ω) := by unfold orthoDir; fun_prop
    have hmeas : Measurable (fun θ : ℝ => core_ray v G (orthoDir ω θ)) :=
      (core_ray_meas v hG).comp hdir
    rw [lintegral_const_mul _ hmeas]
    apply mul_le_mul_right
    unfold G
    rw [core_plane_power p A hp hA v ω]
    apply ENNReal.ofReal_le_ofReal
    have hpow : angR (inner ℝ v ω.1) ^ (2 - p) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (one_le_angR (inner ℝ v ω.1)) (show 2 - p ≤ (0 : ℝ) by linarith)
    rw [← mul_assoc]
    exact mul_le_of_le_one_right hK hpow
  apply lt_of_le_of_lt (lintegral_mono hpoint)
  have hm : Measurable (fun ω : Sphere2 => core_ray v G ω.1) :=
    (core_ray_meas v hG).comp measurable_subtype_coe
  rw [lintegral_mul_const _ hm]
  exact ENNReal.mul_lt_top hpot' ENNReal.ofReal_lt_top

private noncomputable def core_kernel (f g : Vec3 → ℝ) (v : Vec3)
    (z : Vec3 × Sphere2) : ℝ :=
  ‖v - z.1‖ * (f (vPost v z.1 z.2.1) * g (wPost v z.1 z.2.1))

private lemma core_kernel_meas {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (v : Vec3) :
    Measurable (core_kernel f g v) := by
  unfold core_kernel vPost wPost
  fun_prop

private lemma core_kernel_nonneg {f g : Vec3 → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (v : Vec3)
    (z : Vec3 × Sphere2) : 0 ≤ core_kernel f g v z :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (hf _) (hg _))

private lemma core_kernel_lintegral {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (v : Vec3) :
    (∫⁻ z, ENNReal.ofReal (core_kernel f g v z)
      ∂(volume.prod sphereProb)) = QplusENN f g v := by
  exact lintegral_prod _
    (core_kernel_meas hf hg v).ennreal_ofReal.aemeasurable

private lemma core_kernel_integrable (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    (hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p))
    (v : Vec3) :
    Integrable (core_kernel f g v) (volume.prod sphereProb) := by
  refine ⟨(core_kernel_meas hf hg v).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : (∫⁻ z, ‖core_kernel f g v z‖ₑ ∂(volume.prod sphereProb)) =
      QplusENN f g v := by
    rw [← core_kernel_lintegral hf hg v]
    apply lintegral_congr
    intro z
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (core_kernel_nonneg hfn hgn v z)]
  rw [he]
  exact core_QplusENN_finite hZ5 hp hA hf hg hfn hgn hfb hgb v

private lemma core_kernel_integral {f g : Vec3 → ℝ} {v : Vec3}
    (hi : Integrable (core_kernel f g v) (volume.prod sphereProb)) :
    (∫ z, core_kernel f g v z ∂(volume.prod sphereProb)) = Qplus f g v := by
  exact integral_prod _ hi

private lemma core_Qplus_ofReal {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w) {v : Vec3}
    (hi : Integrable (core_kernel f g v) (volume.prod sphereProb)) :
    ENNReal.ofReal (Qplus f g v) = QplusENN f g v := by
  rw [← core_kernel_integral hi,
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (core_kernel_nonneg hfn hgn v))]
  exact core_kernel_lintegral hf hg v

private lemma core_Qplus_swap (hZ5 : ZhuCarlemanZ5)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w) {v : Vec3}
    (hi : Integrable (core_kernel f g v) (volume.prod sphereProb))
    (hi' : Integrable (core_kernel g f v) (volume.prod sphereProb)) :
    Qplus f g v = Qplus g f v := by
  have he : ENNReal.ofReal (Qplus f g v) = ENNReal.ofReal (Qplus g f v) := by
    rw [core_Qplus_ofReal hf hg hfn hgn hi,
      core_Qplus_ofReal hg hf hgn hfn hi',
      core_QplusENN_swap hZ5 hf hg hfn hgn v]
  have hn : 0 ≤ Qplus f g v := by
    rw [← core_kernel_integral hi]
    exact integral_nonneg (core_kernel_nonneg hfn hgn v)
  have hn' : 0 ≤ Qplus g f v := by
    rw [← core_kernel_integral hi']
    exact integral_nonneg (core_kernel_nonneg hgn hfn v)
  exact (ENNReal.ofReal_le_ofReal_iff hn').mp he.le |>.antisymm
    ((ENNReal.ofReal_le_ofReal_iff hn).mp he.ge)

private lemma core_product_error (a b c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |a * b - c * d| ≤ c * |b - d| + |a - c| * d + |a - c| * |b - d| := by
  calc
    |a * b - c * d| =
        |(c * (b - d) + (a - c) * d) + (a - c) * (b - d)| := by
      congr 1
      ring
    _ ≤ |c * (b - d) + (a - c) * d| + |(a - c) * (b - d)| :=
      abs_add_le _ _
    _ ≤ (|c * (b - d)| + |(a - c) * d|) + |(a - c) * (b - d)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]

private lemma core_Qplus_difference (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {f M : Vec3 → ℝ} (hf : Measurable f) (hM : Measurable M)
    (hfn : ∀ w, 0 ≤ f w) (hMn : ∀ w, 0 ≤ M w)
    (hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p))
    (hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3 ∂volume, |f w - M w| ≤ A * ang w ^ (-p))
    (v : Vec3) :
    let g := fun w => |f w - M w|
    |Qplus f f v - Qplus M M v| ≤ 2 * Qplus M g v + Qplus g g v := by
  let g := fun w => |f w - M w|
  have hg : Measurable g := by unfold g; fun_prop
  have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
  have hff := core_kernel_integrable hZ5 hp hA hf hf hfn hfn hfb hfb v
  have hMM := core_kernel_integrable hZ5 hp hA hM hM hMn hMn hMb hMb v
  have hMg := core_kernel_integrable hZ5 hp hA hM hg hMn hgn hMb hgb v
  have hgM := core_kernel_integrable hZ5 hp hA hg hM hgn hMn hgb hMb v
  have hgg := core_kernel_integrable hZ5 hp hA hg hg hgn hgn hgb hgb v
  have he := core_Qplus_swap hZ5 hg hM hgn hMn hgM hMg
  change |Qplus f f v - Qplus M M v| ≤ 2 * Qplus M g v + Qplus g g v
  rw [← core_kernel_integral hff, ← core_kernel_integral hMM,
    ← integral_sub hff hMM]
  refine le_trans abs_integral_le_integral_abs ?_
  calc
    _ ≤ ∫ z, (core_kernel M g v z + core_kernel g M v z) +
        core_kernel g g v z ∂(volume.prod sphereProb) := by
      apply integral_mono (hff.sub hMM).abs ((hMg.add hgM).add hgg)
      intro z
      simp only [Pi.sub_apply, Pi.add_apply, core_kernel, g]
      rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _),
        ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (core_product_error _ _ _ _ (hMn _) (hMn _)) (norm_nonneg _)
    _ = _ := by
      have hadd := integral_add (hMg.add hgM) hgg
      simp only [Pi.add_apply] at hadd
      rw [hadd, integral_add hMg hgM,
        core_kernel_integral hMg, core_kernel_integral hgM,
        core_kernel_integral hgg, he]
      ring

private lemma core_collision_remainder (hZ5 : ZhuCarlemanZ5)
    {p B m0 temp : ℝ} {u : Vec3}
    (hp : 6 < p) (hB : 0 ≤ B) (hm0 : 0 < m0) (htemp : 0 < temp)
    {f : Vec3 → ℝ} (hf : Measurable f) (hfn : ∀ w, 0 ≤ f w)
    (hb : ∀ᵐ w : Vec3 ∂volume,
      ang w ^ p * |f w - maxwellian m0 u temp w| ≤ B)
    (v : Vec3) :
    let M := maxwellian m0 u temp
    let g := fun w => |f w - M w|
    |Q f v + nu M v * (f v - M v)| ≤
      2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v) := by
  let M := maxwellian m0 u temp
  let g := fun w => |f w - M w|
  have hM : Measurable M := core_M_meas _ _ _
  have hMn : ∀ w, 0 ≤ M w := fun w => (maxwellian_pos hm0 htemp u w).le
  have hg : Measurable g := by unfold g; fun_prop
  have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
  obtain ⟨C, hC, hMb'⟩ := core_M_bound p m0 temp u (by linarith) hm0 htemp
  let A := B + C
  have hA : 0 ≤ A := add_nonneg hB hC
  have hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p) := by
    filter_upwards with w
    have h := core_weight_unwrap (hMb' w)
    change |M w| ≤ C * ang w ^ (-p) at h
    rw [abs_of_nonneg (hMn w)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hB) (Real.rpow_nonneg (ang_pos w).le _))
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hb] with w hw
    exact (core_weight_unwrap hw).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
        (Real.rpow_nonneg (ang_pos w).le _))
  have hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p) := by
    filter_upwards [hb] with w hw
    have h1 := core_weight_unwrap hw
    have h2 := core_weight_unwrap (hMb' w)
    change |f w - M w| ≤ B * ang w ^ (-p) at h1
    change |M w| ≤ C * ang w ^ (-p) at h2
    unfold A
    rw [add_mul]
    linarith only [h1, h2, le_abs_self (f w - M w), le_abs_self (M w)]
  have hgain := core_Qplus_difference hZ5 hp hA hf hM hfn hMn hfb hMb hgb v
  have hp' : 5 ≤ p := by linarith
  have hi := (core_nu_envelope hp' hA hf hfn hfb v).1
  have hiM := (core_nu_envelope hp' hA hM hMn hMb v).1
  have hig := (core_nu_envelope hp' hA hg hgn hgb v).1
  have hν : |nu f v - nu M v| ≤ nu g v := by
    unfold nu
    rw [← integral_sub hi hiM]
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono (hi.sub hiM).abs hig
    intro w
    change |‖v - w‖ * f w - ‖v - w‖ * M w| ≤ ‖v - w‖ * |f w - M w|
    rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
    <;> exact le_rfl
  have hνn : 0 ≤ nu g v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have hfv : f v ≤ M v + g v := by
    unfold g
    linarith only [le_abs_self (f v - M v)]
  have hloss : |f v * (nu f v - nu M v)| ≤ (M v + g v) * nu g v := by
    rw [abs_mul, abs_of_nonneg (hfn v)]
    exact (mul_le_mul_of_nonneg_left hν (hfn v)).trans
      (mul_le_mul_of_nonneg_right hfv hνn)
  have heq : Qplus M M v - M v * nu M v = 0 :=
    Q_maxwellian_eq_zero m0 temp u v
  change |Q f v + nu M v * (f v - M v)| ≤
    2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v)
  have he : Q f v + nu M v * (f v - M v) =
      (Qplus f f v - Qplus M M v) - f v * (nu f v - nu M v) := by
    unfold Q
    linarith only [heq]
  rw [he]
  apply (abs_sub _ _).trans
  change |Qplus f f v - Qplus M M v| ≤ 2 * Qplus M g v + Qplus g g v at hgain
  linarith only [hgain, hloss]

private lemma core_subsolution
    (z D : ℝ → ℝ) {a t rate K : ℝ} (hat : a ≤ t)
    (hrate : 0 ≤ rate) (hK : 0 < K) (ha : z a ≤ 0)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧
      z t - z b = ∫ s in b..t, D s)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t), D s ≤ -rate * z s ∧ D s ≤ K) :
    z t ≤ 0 := by
  by_contra! ht
  let S := {s : ℝ | s ∈ Icc a t ∧ z s ≤ 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hat⟩, ha⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
  let r := sSup S
  have har : a ≤ r := le_csSup hbd haS
  have hrt : r ≤ t := csSup_le hne (fun _ hs => hs.1.2)
  have hpos : ∀ s ∈ Ioc r t, 0 < z s := by
    intro s hs
    by_contra! hz
    have hsS : s ∈ S := ⟨⟨har.trans hs.1.le, hs.2⟩, hz⟩
    exact (not_lt_of_ge (le_csSup hbd hsS)) hs.1
  have hr : r - z t / K < sSup S :=
    sub_lt_self _ (div_pos ht hK)
  obtain ⟨b, hb, hbr'⟩ := exists_lt_of_lt_csSup hne hr
  have hbr : b ≤ r := le_csSup hbd hb
  have hsmall : (r - b) * K < z t := by
    apply (lt_div_iff₀ hK).mp
    linarith
  have hi := (he b hb.1).1
  have hir := (he r ⟨har, hrt⟩).1
  have hib := hi.trans hir.symm
  have hright : (∫ s in r..t, D s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hrt]
    apply integral_nonpos_of_ae
    have hd' := ae_mono (Measure.restrict_mono
      (show Ioc r t ⊆ Ioc a t from
        fun _ hs => ⟨har.trans_lt hs.1, hs.2⟩) le_rfl) hd
    filter_upwards [hd', ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact hs.1.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hrate) (hpos s hmem).le)
  have hleft : (∫ s in b..r, D s) ≤ (r - b) * K := by
    have hconst : (∫ _s in b..r, K) = (r - b) * K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst, intervalIntegral.integral_of_le hbr,
      intervalIntegral.integral_of_le hbr]
    have hiK : IntervalIntegrable (fun _ : ℝ => K) volume b r :=
      continuous_const.intervalIntegrable b r
    apply integral_mono_ae hib.1 hiK.1
    have hd' := ae_mono (Measure.restrict_mono
      (show Ioc b r ⊆ Ioc a t from
        fun _ hs => ⟨hb.1.1.trans_lt hs.1, hs.2.trans hrt⟩) le_rfl) hd
    filter_upwards [hd'] with s hs
    exact hs.2
  have hsum := intervalIntegral.integral_add_adjacent_intervals hib hir
  linarith only [hsmall, hb.2, hright, hleft, hsum, (he b hb.1).2]

private lemma core_damped_scalar
    (y D : ℝ → ℝ) {a t rate A B L : ℝ}
    (hat : a ≤ t) (hrate : 0 ≤ rate) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hstart : y a ≤ A)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧
      y t - y b = ∫ s in b..t, D s)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t),
      D s + rate * y s ≤ rate * L ∧ -B ≤ y s) :
    y t ≤ Real.exp (-(rate * (t - a))) * A + L := by
  let φ := fun s : ℝ => Real.exp (-(rate * (s - a))) * A
  let z := fun s => y s - (φ s + L)
  let E := fun s => D s - (-rate * φ s)
  let K := rate * (B + A + L) + 1
  have hK : 0 < K := by unfold K; positivity
  have hφ : ∀ s : ℝ, HasDerivAt φ (-rate * φ s) s := by
    intro s
    have hh := ((((hasDerivAt_id' s).sub_const a).const_mul rate).neg.exp).mul_const A
    simp only [Pi.neg_apply] at hh
    unfold φ
    convert hh using 1 <;> ring
  have hc : Continuous (fun s => -rate * φ s) := by unfold φ; fun_prop
  have hz : z a ≤ 0 := by
    simp only [z, φ, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
    linarith
  have he' : ∀ b ∈ Icc a t, IntervalIntegrable E volume b t ∧
      z t - z b = ∫ s in b..t, E s := by
    intro b hb
    have hi := hc.intervalIntegrable (μ := volume) b t
    have hD := he b hb
    refine ⟨hD.1.sub hi, ?_⟩
    unfold E z
    rw [intervalIntegral.integral_sub hD.1 hi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ s) hi]
    linarith only [hD.2]
  have hd' : ∀ᵐ s ∂volume.restrict (Ioc a t),
      E s ≤ -rate * z s ∧ E s ≤ K := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hφle : φ s ≤ A := by
      apply mul_le_of_le_one_left hA
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hrate (sub_nonneg.mpr hmem.1.le)))
    unfold E z K
    constructor
    · linarith only [hs.1]
    · linarith only [hs.1, mul_le_mul_of_nonneg_left hs.2 hrate,
        mul_le_mul_of_nonneg_left hφle hrate]
  exact sub_nonpos.mp (core_subsolution z E hat hrate hK hz he' hd')

private lemma core_meas_integral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β} [SFinite μ]
    (F : α → β → ℝ) (hf : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ y, F x y ∂μ) := by
  exact (StronglyMeasurable.integral_prod_right' (ν := μ)
    hf.stronglyMeasurable).measurable

private lemma core_Q_meas {α : Type*} [MeasurableSpace α]
    (F : α × Vec3 → ℝ) (v : α → Vec3)
    (hF : Measurable F) (hv : Measurable v) :
    Measurable (fun x => Q (fun w => F (x, w)) (v x)) := by
  unfold Q Qplus nu
  apply Measurable.sub
  · apply core_meas_integral
    unfold Function.uncurry
    apply core_meas_integral
    unfold Function.uncurry vPost wPost
    fun_prop
  · apply Measurable.mul
    · fun_prop
    · apply core_meas_integral
      unfold Function.uncurry
      fun_prop

private lemma core_shift3D_meas :
    Measurable (fun z : ℝ × Torus3 × Vec3 => shift3D z.1 z.2) := by
  have hc : Continuous (fun r : ℝ => (r : Torus1)) := by
    exact continuous_quotient_mk'
  have hm := hc.measurable
  unfold shift3D
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i |>.comp measurable_snd.fst).add
      (hm.comp (by fun_prop))
  · exact measurable_snd.snd

private lemma core_shift3D_mp (t : ℝ) :
    MeasurePreserving (shift3D t) volume volume := by
  have hm : Measurable (shift3D t) :=
    core_shift3D_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (volume.prod volume) (shift3D t ⁻¹' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  let a : Torus3 := fun i => ((t * v i : ℝ) : Torus1)
  have hslice : MeasurableSet ((fun x : Torus3 => (x, v)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure Torus3) a).measure_preimage
    hslice.nullMeasurableSet

private lemma core_slice_sup {p B : ℝ} {g : Vec3 → ℝ}
    (hB : 0 ≤ B) (hb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |g w| ≤ B) :
    weightedSupENNVel p g < ⊤ ∧ weightedNormVel p g ≤ B := by
  have hs : weightedSupENNVel p g ≤ ENNReal.ofReal B := by
    unfold weightedSupENNVel
    apply essSup_le_of_ae_le
    · filter_upwards [hb] with w hw
      exact ENNReal.ofReal_le_ofReal hw
    · exact ⟨⊥, fun _ _ => bot_le⟩
  exact ⟨lt_of_le_of_lt hs ENNReal.ofReal_lt_top, core_toReal_bound hB hb⟩

private lemma core_int_stability_weight {q : ℝ} (hq : 6 < q) :
    Integrable (fun v : Vec3 => ang v ^ (3 - q)) := by
  let a := q - 5
  have ha : 1 < a := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  let F := fun v : Vec3 => ang v ^ (3 - q)
  have hm : Measurable F := core_ang_meas.pow_const _
  have hn : ∀ v, 0 ≤ F v := fun v => Real.rpow_nonneg (ang_pos v).le _
  let C := ENNReal.ofReal ((2 : ℝ) ^ a) *
    ENNReal.ofReal (-((1 + (0 : ℝ)) ^ (-a + 1)) / (-a + 1))
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hbound : ∀ ω : Sphere2,
      core_ray 0 (fun w => ‖0 - w‖ * F w) ω.1 ≤ C := by
    intro ω
    have hω : ‖ω.1‖ = 1 := by simpa [Metric.mem_sphere] using ω.2
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 : ℝ) ^ a) * ENNReal.ofReal ((1 + s) ^ (-a)) := by
        unfold core_ray
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 < s := hs
        let w := (0 : Vec3) + s • ω.1
        have hw : ‖w‖ = s := by
          unfold w
          rw [zero_add, norm_smul, hω, Real.norm_eq_abs, abs_of_pos hs', mul_one]
        have hw' := ang_pos w
        have hsw : s ≤ ang w := hw ▸ norm_le_ang w
        have h1 : 1 + s ≤ 2 * ang w := by linarith [one_le_ang w]
        have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + s) h1 ha0.le
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hw'.le] at h2
        have h3 : ang w ^ (-a) ≤ (2 : ℝ) ^ a * (1 + s) ^ (-a) := by
          rw [Real.rpow_neg hw'.le,
            Real.rpow_neg (by positivity : 0 ≤ 1 + s), ← div_eq_mul_inv]
          apply (le_div_iff₀ (by positivity : 0 < (1 + s) ^ a)).2
          rw [inv_mul_eq_div]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hw' _)).2 h2
        change ENNReal.ofReal s * ENNReal.ofReal (‖0 - w‖ * F w) ≤ _
        rw [zero_sub, norm_neg, hw, ← ENNReal.ofReal_mul hs'.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ a)]
        apply ENNReal.ofReal_le_ofReal
        calc
          s * (s * F w) = s ^ 2 * F w := by ring
          _ ≤ ang w ^ 2 * F w :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs'.le hsw 2) (hn w)
          _ = ang w ^ (-a) := by
            unfold F
            rw [← Real.rpow_natCast, ← Real.rpow_add hw']
            congr 1
            unfold a
            push_cast
            ring
          _ ≤ _ := h3
      _ = C := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          core_power_tail (-a) 0 (by linarith) le_rfl]
  have hfin : (∫⁻ w, ENNReal.ofReal (F w)) < ⊤ := by
    rw [← core_ray_dist 0 hm]
    apply lt_of_le_of_lt (lintegral_mono hbound)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hC (lt_top_iff_ne_top.mpr sphereArea_univ_ne_top)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  convert hfin using 1
  apply lintegral_congr
  intro w
  change ‖F w‖ₑ = ENNReal.ofReal (F w)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn w)]

private noncomputable def core_stab_inc (y D r : ℝ) : ℝ :=
  |D + r * y| - r * |y|

private lemma core_stab_inc_abs (y D r : ℝ) (hr : 0 ≤ r) :
    |core_stab_inc y D r| ≤ |D| := by
  have h1 := abs_add_le D (r * y)
  have h2 := abs_sub (D + r * y) D
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr] at h2
  rw [abs_mul, abs_of_nonneg hr] at h1
  unfold core_stab_inc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma core_time_int {F : ℝ → ℝ} {T K : ℝ}
    (hm : Measurable F)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) T), |F s| ≤ K)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ T) :
    IntervalIntegrable F volume a b := by
  have hc : IntervalIntegrable (fun _ : ℝ => K) volume a b :=
    continuous_const.intervalIntegrable a b
  have hc' : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc a b)) := hc.1
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  apply hc'.mono' hm.aestronglyMeasurable
  have hb' := ae_mono (Measure.restrict_mono
    (show Ioc a b ⊆ Ioc (0 : ℝ) T from
      fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans hbt⟩) le_rfl) hb
  filter_upwards [hb'] with s hs
  rw [Real.norm_eq_abs]
  exact hs

private lemma core_stab_path
    (y D r : ℝ → ℝ) (y0 : ℝ) {t K R : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hy : Measurable y) (hD : Measurable D) (hr : Measurable r)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
      |D s| ≤ K ∧ 0 ≤ r s ∧ r s ≤ R)
    (he : ∀ b ∈ Icc (0 : ℝ) t, y b = y0 + ∫ s in (0 : ℝ)..b, D s) :
    |y t| ≤ |y0| + ∫ s in (0 : ℝ)..t, core_stab_inc (y s) (D s) (r s) := by
  let H := fun s => core_stab_inc (y s) (D s) (r s)
  have hH : Measurable H := by unfold H core_stab_inc; fun_prop
  have hDb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |D s| ≤ K := by
    filter_upwards [hb] with s hs
    exact hs.1
  have hHb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |H s| ≤ K := by
    filter_upwards [hb] with s hs
    exact (core_stab_inc_abs _ _ _ hs.2.1).trans hs.1
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      y b - y a = ∫ s in a..b, D s := by
    intro a b ha hab hbt
    have hi := core_time_int hD hDb le_rfl ha (hab.trans hbt)
    have hj := core_time_int hD hDb ha hab hbt
    have hsum := intervalIntegral.integral_add_adjacent_intervals hi hj
    linarith only [he a ⟨ha, hab.trans hbt⟩, he b ⟨ha.trans hab, hbt⟩, hsum]
  have hlip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      |y b - y a| ≤ (b - a) * K := by
    intro a b ha hab hbt
    have hi := core_time_int hD hDb ha hab hbt
    have hc : IntervalIntegrable (fun _ : ℝ => K) volume a b :=
      continuous_const.intervalIntegrable a b
    have hec : (∫ _s in a..b, K) = (b - a) * K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hdiff a b ha hab hbt, ← hec, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae hi.1.abs hc.1
    exact ae_mono (Measure.restrict_mono
      (show Ioc a b ⊆ Ioc (0 : ℝ) t from
        fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans hbt⟩) le_rfl) hDb
  have hstep : ∀ δ : ℝ, 0 < δ → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ t → b - a ≤ δ →
      |y b| - |y a| ≤ (∫ s in a..b, H s) + (b - a) * (2 * R * K * δ) := by
    intro δ hδ a b ha hab hbt hlen
    obtain ⟨l, hl, hlb⟩ : ∃ l : ℝ, |l| = 1 ∧ l * y b = |y b| := by
      rcases le_total 0 (y b) with h | h
      · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩
    have hla : l * y a ≤ |y a| := by
      apply (le_abs_self _).trans
      rw [abs_mul, hl, one_mul]
    have hd : ∀ᵐ s ∂volume.restrict (Ioc a b),
        l * D s - H s ≤ 2 * R * K * δ := by
      have hb' := ae_mono (Measure.restrict_mono
        (show Ioc a b ⊆ Ioc (0 : ℝ) t from
          fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans hbt⟩) le_rfl) hb
      filter_upwards [hb', ae_restrict_mem measurableSet_Ioc] with s hs hs'
      have hdist : |y b - y s| ≤ δ * K :=
        (hlip s b (ha.trans hs'.1.le) hs'.2 hbt).trans
          (mul_le_mul_of_nonneg_right (by linarith [hs'.1]) hK)
      have hsign : |y s| - l * y s ≤ 2 * (δ * K) := by
        have h1 := abs_sub (y b) (y b - y s)
        rw [sub_sub_cancel] at h1
        have h2 := le_abs_self (l * (y b - y s))
        rw [abs_mul, hl, one_mul, mul_sub, hlb] at h2
        linarith
      have hmain : l * (D s + r s * y s) ≤ |D s + r s * y s| := by
        apply (le_abs_self _).trans
        rw [abs_mul, hl, one_mul]
      have hmul := mul_le_mul_of_nonneg_left hsign hs.2.1
      have hmul' := mul_le_mul_of_nonneg_right hs.2.2
        (by positivity : 0 ≤ 2 * (δ * K))
      unfold H core_stab_inc
      linarith only [hmain, hmul, hmul']
    have hi := core_time_int hD hDb ha hab hbt
    have hj := core_time_int hH hHb ha hab hbt
    have hc : IntervalIntegrable (fun _ : ℝ => 2 * R * K * δ) volume a b :=
      continuous_const.intervalIntegrable a b
    have hI : (∫ s in a..b, l * D s - H s) ≤
        (∫ _s in a..b, 2 * R * K * δ) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_mono_ae ((hi.const_mul l).sub hj).1 hc.1 hd
    rw [intervalIntegral.integral_sub (hi.const_mul l) hj,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, ← hdiff a b ha hab hbt, mul_sub, hlb] at hI
    linarith
  have happrox : ∀ δ : ℝ, 0 < δ →
      |y t| ≤ |y0| + (∫ s in (0 : ℝ)..t, H s) + t * (2 * R * K * δ) := by
    intro δ hδ
    have hind : ∀ n : ℕ, ∀ b ∈ Icc (0 : ℝ) t, b ≤ (n : ℝ) * δ →
        |y b| ≤ |y0| + (∫ s in (0 : ℝ)..b, H s) + b * (2 * R * K * δ) := by
      intro n
      induction n with
      | zero =>
        intro b hb' hbn
        have hzero : b = 0 := by
          simp only [Nat.cast_zero, zero_mul] at hbn
          exact le_antisymm hbn hb'.1
        subst b
        have hy0 := he 0 ⟨le_rfl, ht⟩
        simp only [intervalIntegral.integral_same, add_zero] at hy0
        simp [hy0]
      | succ n ih =>
        intro b hb' hbn
        let a := max 0 (b - δ)
        have ha : 0 ≤ a := le_max_left _ _
        have hab : a ≤ b := max_le hb'.1 (by linarith)
        have hlen : b - a ≤ δ := by
          have h := le_max_right (0 : ℝ) (b - δ)
          unfold a
          linarith
        have han : a ≤ (n : ℝ) * δ := by
          apply max_le (by positivity)
          push_cast at hbn
          linarith
        have hprev := ih a ⟨ha, hab.trans hb'.2⟩ han
        have hnext := hstep δ hδ a b ha hab hb'.2 hlen
        have hi := core_time_int hH hHb le_rfl ha (hab.trans hb'.2)
        have hj := core_time_int hH hHb ha hab hb'.2
        have hsum := intervalIntegral.integral_add_adjacent_intervals hi hj
        linarith only [hprev, hnext, hsum]
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    exact hind n t ⟨ht, le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le
  change |y t| ≤ |y0| + ∫ s in (0 : ℝ)..t, H s
  by_contra! hlt
  let e := |y t| - (|y0| + ∫ s in (0 : ℝ)..t, H s)
  have he' : 0 < e := sub_pos.mpr hlt
  let δ := e / (t * (2 * R * K) + 1)
  have hden : 0 < t * (2 * R * K) + 1 := by positivity
  have hδ : 0 < δ := div_pos he' hden
  have heq : δ * (t * (2 * R * K) + 1) = e := div_mul_cancel₀ _ hden.ne'
  unfold e at heq
  linarith only [heq, hδ, happrox δ hδ]

private lemma core_stab_single (hZ4 : ZhuGainLossZ4)
    {q P : ℝ} (hq : 6 < q) (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : Vec3 → ℝ, Measurable f →
      (∀ v, 0 ≤ f v) →
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |f v| ≤ P) →
      ∀ᵐ v : Vec3 ∂volume,
        0 ≤ nu f v ∧ nu f v ≤ K * ang v ∧
        ang v ^ 2 * |Q f v| ≤ K * ang v ^ (3 - q) ∧
        ang v ^ 2 * |f v| ≤ K * ang v ^ (3 - q) := by
  obtain ⟨C, hC, hgain⟩ := core_quadratic_gain hZ4 hq
  let J := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hJ : 0 ≤ J :=
    integral_nonneg (fun w => Real.rpow_nonneg (ang_pos w).le _)
  let N := 2 * P * J
  have hN : 0 ≤ N := by unfold N; positivity
  let K := P + N + P * (C * N)
  have hK : 0 ≤ K := by unfold K; positivity
  have hKP : P ≤ K := by
    unfold K
    exact (le_add_of_nonneg_right hN).trans (le_add_of_nonneg_right (by positivity))
  have hKN : N ≤ K := by
    unfold K
    exact (le_add_of_nonneg_left hP).trans (le_add_of_nonneg_right (by positivity))
  have hKG : P * (C * N) ≤ K := le_add_of_nonneg_left (add_nonneg hP hN)
  refine ⟨K, hK, ?_⟩
  intro f hf hn hb
  obtain ⟨hfin, hnorm⟩ := core_slice_sup hP hb
  have hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ P * ang w ^ (-q) := by
    filter_upwards [hb] with w hw
    exact (le_abs_self _).trans (core_weight_unwrap hw)
  filter_upwards [hb] with v hv
  have ha := ang_pos v
  obtain ⟨hi, hnu⟩ :=
    core_nu_envelope (show 5 ≤ q by linarith) hP hf hn hfb v
  have hnu' : nu f v ≤ N * ang v := by
    apply hnu.trans
    unfold N J
    exact le_of_eq (by ring)
  have hnun : 0 ≤ nu f v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hn w))
  have hplus : 0 ≤ Qplus f f v := by
    apply integral_nonneg
    intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hn _) (hn _))
  have hQ : |Q f v| ≤ Qplus f f v + f v * nu f v := by
    unfold Q
    simpa only [abs_of_nonneg hplus, abs_of_nonneg (mul_nonneg (hn v) hnun)]
      using abs_sub (Qplus f f v) (f v * nu f v)
  have hpoint : ang v ^ q * f v ≤ P := by
    simpa only [abs_of_nonneg (hn v)] using hv
  have hw : ∀ x : ℝ, ang v ^ q * |x| ≤ K * ang v →
      ang v ^ 2 * |x| ≤ K * ang v ^ (3 - q) := by
    intro x hx
    calc
      ang v ^ 2 * |x| = (ang v ^ q * |x|) * ang v ^ (2 - q) := by
        rw [mul_right_comm, ← Real.rpow_add ha, show q + (2 - q) = 2 by ring]
        norm_cast
      _ ≤ (K * ang v) * ang v ^ (2 - q) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = K * ang v ^ (3 - q) := by
        rw [mul_assoc, show 3 - q = 1 + (2 - q) by ring,
          Real.rpow_add ha, Real.rpow_one]
  refine ⟨hnun, hnu'.trans (mul_le_mul_of_nonneg_right hKN ha.le), hw _ ?_, hw _ ?_⟩
  · calc
      ang v ^ q * |Q f v| ≤ ang v ^ q * (Qplus f f v + f v * nu f v) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ P * (C * nu f v) := hgain f hf hn hfin P hnorm v hi hpoint
      _ ≤ P * (C * (N * ang v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnu' hC.le) hP
      _ = P * (C * N) * ang v := by ring
      _ ≤ K * ang v := mul_le_mul_of_nonneg_right hKG ha.le
  · exact hv.trans (hKP.trans (le_mul_of_one_le_right hK (one_le_ang _)))

private def core_stab_profile (q A : ℝ) (f : Vec3 → ℝ) : Prop :=
  Measurable f ∧ (∀ v, 0 ≤ f v) ∧
    ∀ᵐ v : Vec3 ∂volume, f v ≤ A * ang v ^ (-q)

private noncomputable def core_stab_pre (f g : Vec3 → ℝ)
    (z : Vec3 × Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal ‖z.1 - z.2‖ * ENNReal.ofReal (f z.1 * g z.2)

private noncomputable def core_stab_post (f g : Vec3 → ℝ)
    (z : Vec3 × Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal
    (‖z.1 - z.2‖ * (f (vPost z.1 z.2 σ.1) * g (wPost z.1 z.2 σ.1))) ∂sphereProb

private noncomputable def core_stab_pair (F : Vec3 × Vec3 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2) * ∫⁻ w : Vec3, F (v, w)

private noncomputable def core_stab_loss2 (f g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v ^ 2 * (f v * nu g v)

private noncomputable def core_stab_gain2 (f g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v ^ 2 * Qplus f g v

private lemma core_stab_pre_meas {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (core_stab_pre f g) := by
  unfold core_stab_pre
  fun_prop

private lemma core_stab_post_meas {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (core_stab_post f g) := by
  unfold core_stab_post
  exact Measurable.lintegral_prod_right' (ν := sphereProb)
    (f := fun z : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal (‖z.1.1 - z.1.2‖ *
        (f (vPost z.1.1 z.1.2 z.2.1) * g (wPost z.1.1 z.1.2 z.2.1))))
    (by unfold vPost wPost; fun_prop)

private lemma core_stab_pair_add (F : Vec3 × Vec3 → ℝ≥0∞)
    (hF : Measurable F) :
    core_stab_pair F + core_stab_pair (fun z => F z.swap) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3,
        ENNReal.ofReal (ang v ^ 2 + ang w ^ 2) * F (v, w) := by
  let A := fun z : Vec3 × Vec3 => ENNReal.ofReal (ang z.1 ^ 2) * F z
  let B := fun z : Vec3 × Vec3 => ENNReal.ofReal (ang z.2 ^ 2) * F z
  have ha := core_ang_meas
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hAm : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, A (v, w)) :=
    Measurable.lintegral_prod_right' hA
  have hfirst : core_stab_pair F = ∫⁻ v : Vec3, ∫⁻ w : Vec3, A (v, w) := by
    unfold core_stab_pair
    apply lintegral_congr
    intro v
    change ENNReal.ofReal (ang v ^ 2) * (∫⁻ w : Vec3, F (v, w)) =
      ∫⁻ w : Vec3, ENNReal.ofReal (ang v ^ 2) * F (v, w)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsecond : core_stab_pair (fun z => F z.swap) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, B (v, w) := by
    have hswap :
        (∫⁻ v : Vec3, ∫⁻ w : Vec3, B (v, w)) =
          ∫⁻ w : Vec3, ∫⁻ v : Vec3, B (v, w) :=
      lintegral_lintegral_swap
        (f := fun v w : Vec3 => B (v, w)) hB.aemeasurable
    rw [hswap]
    unfold core_stab_pair
    apply lintegral_congr
    intro w
    change ENNReal.ofReal (ang w ^ 2) * (∫⁻ v : Vec3, F (v, w)) =
      ∫⁻ v : Vec3, ENNReal.ofReal (ang w ^ 2) * F (v, w)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hfirst, hsecond, ← lintegral_add_left hAm]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun w : Vec3 => A (v, w)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hm]
  apply lintegral_congr
  intro w
  change ENNReal.ofReal (ang v ^ 2) * F (v, w) +
    ENNReal.ofReal (ang w ^ 2) * F (v, w) = _
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), add_mul]

private lemma core_stab_exchange {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    core_stab_pair (core_stab_post f g) + core_stab_pair (core_stab_post f g) =
      core_stab_pair (core_stab_pre f g) + core_stab_pair (core_stab_pre g f) := by
  have hpost : (fun z : Vec3 × Vec3 => core_stab_post f g z.swap) =
      core_stab_post f g := by
    funext z
    rcases z with ⟨v, w⟩
    unfold core_stab_post
    apply lintegral_congr
    intro σ
    change ENNReal.ofReal (‖w - v‖ *
      (f (vPost w v σ.1) * g (wPost w v σ.1))) = _
    unfold vPost wPost
    rw [norm_sub_rev w v, add_comm w v]
  have hpre : (fun z : Vec3 × Vec3 => core_stab_pre f g z.swap) =
      core_stab_pre g f := by
    funext z
    rcases z with ⟨v, w⟩
    change ENNReal.ofReal ‖w - v‖ * ENNReal.ofReal (f w * g v) =
      ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * f w)
    rw [norm_sub_rev w v, mul_comm (f w)]
  have hleft := core_stab_pair_add _ (core_stab_post_meas hf hg)
  have hright := core_stab_pair_add _ (core_stab_pre_meas hf hg)
  rw [hpost] at hleft
  rw [hpre] at hright
  rw [hleft, hright]
  have ha := core_ang_meas
  have hex := collision_exchange_lintegral
    (fun a b c d => ENNReal.ofReal (ang a ^ 2 + ang b ^ 2) *
      ENNReal.ofReal (f c * g d)) (by fun_prop)
  refine Eq.trans ?_ (hex.trans ?_)
  · apply lintegral_congr
    intro v
    apply lintegral_congr
    intro w
    unfold core_stab_post
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro σ
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_left_comm]
  · apply lintegral_congr
    intro v
    apply lintegral_congr
    intro w
    calc
      _ = ∫⁻ _σ : Sphere2,
          ENNReal.ofReal (ang v ^ 2 + ang w ^ 2) *
            core_stab_pre f g (v, w) ∂sphereProb := by
        apply lintegral_congr
        intro σ
        have he : ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
            ang v ^ 2 + ang w ^ 2 := by
          rw [ang_sq, ang_sq, ang_sq, ang_sq]
          linarith only [norm_sq_vPost_add_wPost v w σ]
        rw [he, mul_left_comm]
        rfl
      _ = _ := by simp

private lemma core_stab_profile_bound {q A : ℝ} {f : Vec3 → ℝ}
    (hf : core_stab_profile q A f) :
    ∀ᵐ v : Vec3 ∂volume,
      ang v ^ 2 * f v * ang v ≤ A * ang v ^ (3 - q) := by
  filter_upwards [hf.2.2] with v hv
  have ha := ang_pos v
  have he : ang v ^ (3 - q) = ang v ^ 3 * ang v ^ (-q) := by
    rw [sub_eq_add_neg, Real.rpow_add ha]
    norm_cast
  rw [he]
  calc
    ang v ^ 2 * f v * ang v ≤ ang v ^ 2 * (A * ang v ^ (-q)) * ang v :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) ha.le
    _ = _ := by ring

private lemma core_stab_mass_int {q A : ℝ} (hq : 6 < q)
    {f : Vec3 → ℝ} (hf : core_stab_profile q A f) :
    Integrable (fun v : Vec3 => ang v ^ 2 * f v) := by
  have ha := core_ang_meas
  have hm := hf.1
  apply ((core_int_stability_weight hq).const_mul A).mono' (by fun_prop)
  filter_upwards [core_stab_profile_bound hf] with v hv
  have hn := mul_nonneg (sq_nonneg (ang v)) (hf.2.1 v)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (le_mul_of_one_le_right hn (one_le_ang v)).trans hv

private lemma core_stab_nu_int {q A : ℝ} (hq : 6 < q) (hA : 0 ≤ A)
    {f : Vec3 → ℝ} (hf : core_stab_profile q A f) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * f w) :=
  (core_nu_envelope (show 5 ≤ q by linarith) hA hf.1 hf.2.1 hf.2.2 v).1

private lemma core_stab_loss_nonneg {f g : Vec3 → ℝ}
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) (v : Vec3) :
    0 ≤ core_stab_loss2 f g v := by
  have hν : 0 ≤ nu g v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hg w))
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (hf v) hν)

private lemma core_stab_loss_data {q A : ℝ} (hq : 6 < q) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : core_stab_profile q A f)
    (hg : core_stab_profile q A g) :
    Integrable (core_stab_loss2 f g) ∧
    core_stab_pair (core_stab_pre f g) =
      ENNReal.ofReal (∫ v, core_stab_loss2 f g v) := by
  let J := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hJ : 0 ≤ J := integral_nonneg
    (fun w => Real.rpow_nonneg (ang_pos w).le _)
  have ha := core_ang_meas
  have hfm := hf.1
  have hgm := hg.1
  have hνm : Measurable (nu g) := by
    unfold nu
    apply core_meas_integral
    unfold Function.uncurry
    fun_prop
  have hm : Measurable (core_stab_loss2 f g) := by
    unfold core_stab_loss2
    fun_prop
  have hn := core_stab_loss_nonneg hf.2.1 hg.2.1
  have hi : Integrable (core_stab_loss2 f g) := by
    apply ((core_int_stability_weight hq).const_mul
      (A * (2 * A * J))).mono' hm.aestronglyMeasurable
    filter_upwards [core_stab_profile_bound hf] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (hn v)]
    have hν := (core_nu_envelope (show 5 ≤ q by linarith) hA
      hg.1 hg.2.1 hg.2.2 v).2
    calc
      core_stab_loss2 f g v ≤ ang v ^ 2 * (f v * (2 * ang v * A * J)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hν (hf.2.1 v)) (sq_nonneg _)
      _ = (ang v ^ 2 * f v * ang v) * (2 * A * J) := by ring
      _ ≤ (A * ang v ^ (3 - q)) * (2 * A * J) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  unfold core_stab_pair
  apply lintegral_congr
  intro v
  have hν : ENNReal.ofReal (nu g v) =
      ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * g w) :=
    ofReal_integral_eq_lintegral_ofReal (core_stab_nu_int hq hA hg v)
      (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hg.2.1 w))
  unfold core_stab_loss2
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (hf.2.1 v), hν]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  change ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (f v * g w) = _
  rw [ENNReal.ofReal_mul (hf.2.1 v), ENNReal.ofReal_mul (norm_nonneg _),
    mul_left_comm]

private lemma core_stab_gain_data {q A : ℝ} (hq : 6 < q) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : core_stab_profile q A f)
    (hg : core_stab_profile q A g) :
    Integrable (core_stab_gain2 f g) ∧
    (∀ᵐ v : Vec3 ∂volume,
      Integrable (core_kernel f g v) (volume.prod sphereProb)) ∧
    2 * (∫ v, core_stab_gain2 f g v) =
      (∫ v, core_stab_loss2 f g v) + (∫ v, core_stab_loss2 g f v) := by
  let X := core_stab_pair (core_stab_post f g)
  let a := ∫ v, core_stab_loss2 f g v
  let b := ∫ v, core_stab_loss2 g f v
  have ha : 0 ≤ a := integral_nonneg (core_stab_loss_nonneg hf.2.1 hg.2.1)
  have hb : 0 ≤ b := integral_nonneg (core_stab_loss_nonneg hg.2.1 hf.2.1)
  have he : X + X = ENNReal.ofReal a + ENNReal.ofReal b := by
    unfold X a b
    rw [core_stab_exchange hf.1 hg.1,
      (core_stab_loss_data hq hA hf hg).2,
      (core_stab_loss_data hq hA hg hf).2]
  have hfin : X < ⊤ := by
    have hle : X ≤ X + X := le_add_right le_rfl
    apply lt_of_le_of_lt hle
    rw [he]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hm : Measurable (QplusENN f g) :=
    Measurable.lintegral_prod_right' (ν := volume)
      (core_stab_post_meas hf.1 hg.1)
  have hw := core_ang_meas
  have hwm : Measurable (fun v : Vec3 =>
      ENNReal.ofReal (ang v ^ 2) * QplusENN f g v) := by fun_prop
  have hker : ∀ᵐ v : Vec3 ∂volume,
      Integrable (core_kernel f g v) (volume.prod sphereProb) := by
    have hfinite : (∫⁻ v : Vec3,
        ENNReal.ofReal (ang v ^ 2) * QplusENN f g v) ≠ ⊤ := hfin.ne
    filter_upwards [ae_lt_top hwm hfinite] with v hv
    have hpos : ENNReal.ofReal (ang v ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos (ang_pos v) 2)).ne'
    have hqv : QplusENN f g v < ⊤ := by
      by_contra! h
      have hh : QplusENN f g v = ⊤ := top_unique h
      rw [hh, ENNReal.mul_top hpos] at hv
      exact (lt_irrefl _) hv
    refine ⟨(core_kernel_meas hf.1 hg.1 v).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [← core_kernel_lintegral hf.1 hg.1 v] at hqv
    apply lt_of_eq_of_lt _ hqv
    apply lintegral_congr
    intro z
    rw [Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (core_kernel_nonneg hf.2.1 hg.2.1 v z)]
  have hfm := hf.1
  have hgm := hg.1
  have hqm : Measurable (Qplus f g) := by
    unfold Qplus
    apply core_meas_integral
    unfold Function.uncurry
    apply core_meas_integral
    unfold Function.uncurry vPost wPost
    fun_prop
  have hgm' : Measurable (core_stab_gain2 f g) := by
    unfold core_stab_gain2
    fun_prop
  have hgn : ∀ v, 0 ≤ core_stab_gain2 f g v := by
    intro v
    apply mul_nonneg (sq_nonneg _)
    apply integral_nonneg
    intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hf.2.1 _) (hg.2.1 _))
  have hx : (∫⁻ v : Vec3, ENNReal.ofReal (core_stab_gain2 f g v)) = X := by
    change _ = ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2) * QplusENN f g v
    apply lintegral_congr_ae
    filter_upwards [hker] with v hv
    unfold core_stab_gain2
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      core_Qplus_ofReal hf.1 hg.1 hf.2.1 hg.2.1 hv]
  have hi : Integrable (core_stab_gain2 f g) := by
    refine ⟨hgm'.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    apply lt_of_eq_of_lt _ hfin
    rw [← hx]
    apply lintegral_congr
    intro v
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hgn v)]
  refine ⟨hi, hker, ?_⟩
  have hx' : ENNReal.ofReal (∫ v, core_stab_gain2 f g v) = X :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hgn)).trans hx
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfin.ne hfin.ne,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ← hx',
    ENNReal.toReal_ofReal (integral_nonneg hgn)] at hreal
  rw [two_mul]
  exact hreal

private lemma core_stab_cross {q A : ℝ} (hq : 6 < q) (hA : 0 ≤ A)
    {s d : Vec3 → ℝ} (hs : core_stab_profile q A s)
    (hd : core_stab_profile q A d) :
    (∫ v, core_stab_loss2 s d v) ≤
      2 * A * (∫ v : Vec3, ang v ^ (3 - q)) *
        ∫ w : Vec3, ang w ^ 2 * d w := by
  let J := ∫ v : Vec3, ang v ^ (3 - q)
  have hJ : 0 ≤ J :=
    integral_nonneg (fun v => Real.rpow_nonneg (ang_pos v).le _)
  have hD : 0 ≤ ∫ w : Vec3, ang w ^ 2 * d w :=
    integral_nonneg (fun w => mul_nonneg (sq_nonneg _) (hd.2.1 w))
  have hn : 0 ≤ 2 * A * J * ∫ w : Vec3, ang w ^ 2 * d w := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [← (core_stab_loss_data hq hA hs hd).2]
  let F := fun z : Vec3 × Vec3 =>
    ENNReal.ofReal (ang z.1 ^ 2) * core_stab_pre s d z
  have ha := core_ang_meas
  have hm := core_stab_pre_meas hs.1 hd.1
  have hF : Measurable F := by unfold F; fun_prop
  have hswap : core_stab_pair (core_stab_pre s d) =
      ∫⁻ w : Vec3, ∫⁻ v : Vec3, F (v, w) := by
    have he :
        (∫⁻ v : Vec3, ∫⁻ w : Vec3, F (v, w)) =
          ∫⁻ w : Vec3, ∫⁻ v : Vec3, F (v, w) :=
      lintegral_lintegral_swap (f := fun v w : Vec3 => F (v, w)) hF.aemeasurable
    rw [← he]
    unfold core_stab_pair
    apply lintegral_congr
    intro v
    change ENNReal.ofReal (ang v ^ 2) *
        (∫⁻ w : Vec3, core_stab_pre s d (v, w)) =
      ∫⁻ w : Vec3, ENNReal.ofReal (ang v ^ 2) * core_stab_pre s d (v, w)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hswap]
  have hi := core_stab_mass_int hq hd
  have hi' := hi.const_mul (2 * A * J)
  change _ ≤ ENNReal.ofReal (2 * A * J * ∫ w : Vec3, ang w ^ 2 * d w)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi']
  · apply lintegral_mono
    intro w
    have hw := ang_pos w
    have hdw := hd.2.1 w
    calc
      _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (2 * A * (ang w ^ 2 * d w)) *
          ENNReal.ofReal (ang v ^ (3 - q)) := by
        apply lintegral_mono_ae
        filter_upwards [core_stab_profile_bound hs] with v hv
        have hav := ang_pos v
        have hsv := hs.2.1 v
        have hdist : ‖v - w‖ ≤ 2 * ang v * ang w := by
          have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hav.le
          have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw.le
          nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]
        have hww : ang w ≤ ang w ^ 2 := by
          nlinarith [one_le_ang w]
        change ENNReal.ofReal (ang v ^ 2) *
          (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (s v * d w)) ≤ _
        rw [← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A * (ang w ^ 2 * d w))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ang v ^ 2 * ((2 * ang v * ang w) * (s v * d w)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdist (mul_nonneg hsv hdw)) (sq_nonneg _)
          _ = 2 * (ang v ^ 2 * s v * ang v) * (ang w * d w) := by ring
          _ ≤ 2 * (A * ang v ^ (3 - q)) * (ang w ^ 2 * d w) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hv (by norm_num))
              (mul_le_mul_of_nonneg_right hww hdw) (by positivity) (by positivity)
          _ = _ := by ring
      _ = ENNReal.ofReal (2 * A * J * (ang w ^ 2 * d w)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (core_int_stability_weight hq)
            (Eventually.of_forall fun v => Real.rpow_nonneg (ang_pos v).le _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A * (ang w ^ 2 * d w))]
        unfold J
        congr 1
        ring
  · filter_upwards with w
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hd.2.1 w))

private lemma core_stab_product (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |a * b - c * d| ≤
      (1 / 2 : ℝ) * (|a - c| * (b + d) + (a + c) * |b - d|) := by
  have he : a * b - c * d =
      (1 / 2 : ℝ) * ((a - c) * (b + d) + (a + c) * (b - d)) := by ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hb hd),
    abs_of_nonneg (add_nonneg ha hc)]

private lemma core_stab_point {q A : ℝ} (hq : 6 < q) (hA : 0 ≤ A)
    {f g d s : Vec3 → ℝ}
    (hf : core_stab_profile q A f) (hg : core_stab_profile q A g)
    (hd : core_stab_profile q A d) (hs : core_stab_profile q A s)
    (hed : ∀ w, d w = |f w - g w|) (hes : ∀ w, s w = f w + g w)
    (v : Vec3)
    (hff : Integrable (core_kernel f f v) (volume.prod sphereProb))
    (hgg : Integrable (core_kernel g g v) (volume.prod sphereProb))
    (hds : Integrable (core_kernel d s v) (volume.prod sphereProb))
    (hsd : Integrable (core_kernel s d v) (volume.prod sphereProb)) :
    ang v ^ 2 * core_stab_inc (f v - g v) (Q f v - Q g v)
        ((nu f v + nu g v) / 2) ≤
      (1 / 2 : ℝ) * (core_stab_gain2 d s v + core_stab_gain2 s d v +
        core_stab_loss2 s d v - core_stab_loss2 d s v) := by
  have hgain : |Qplus f f v - Qplus g g v| ≤
      (1 / 2 : ℝ) * (Qplus d s v + Qplus s d v) := by
    rw [← core_kernel_integral hff, ← core_kernel_integral hgg,
      ← integral_sub hff hgg]
    refine le_trans abs_integral_le_integral_abs ?_
    calc
      _ ≤ ∫ z, (1 / 2 : ℝ) * (core_kernel d s v z + core_kernel s d v z)
          ∂(volume.prod sphereProb) := by
        apply integral_mono (hff.sub hgg).abs ((hds.add hsd).const_mul (1 / 2 : ℝ))
        intro z
        let a := vPost v z.1 z.2.1
        let b := wPost v z.1 z.2.1
        change |‖v - z.1‖ * (f a * f b) - ‖v - z.1‖ * (g a * g b)| ≤
          (1 / 2 : ℝ) * (‖v - z.1‖ * (d a * s b) + ‖v - z.1‖ * (s a * d b))
        rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _),
          ← mul_add, mul_left_comm (1 / 2 : ℝ), hed a, hed b, hes a, hes b]
        exact mul_le_mul_of_nonneg_left
          (core_stab_product _ _ _ _ (hf.2.1 a) (hf.2.1 b)
            (hg.2.1 a) (hg.2.1 b)) (norm_nonneg _)
      _ = _ := by
        rw [integral_const_mul, integral_add hds hsd,
          core_kernel_integral hds, core_kernel_integral hsd]
  have hif := core_stab_nu_int hq hA hf v
  have hig := core_stab_nu_int hq hA hg v
  have hid := core_stab_nu_int hq hA hd v
  have hνd : |nu f v - nu g v| ≤ nu d v := by
    unfold nu
    rw [← integral_sub hif hig]
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono (hif.sub hig).abs hid
    intro w
    change |‖v - w‖ * f w - ‖v - w‖ * g w| ≤ ‖v - w‖ * d w
    rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _), hed w]
  have hνs : nu s v = nu f v + nu g v := by
    unfold nu
    rw [← integral_add hif hig]
    apply integral_congr_ae
    filter_upwards with w
    rw [hes w, mul_add]
  have hloss : |(s v / 2) * (nu f v - nu g v)| ≤
      (s v / 2) * nu d v := by
    have hsn : 0 ≤ s v / 2 := div_nonneg (hs.2.1 v) (by norm_num)
    rw [abs_mul, abs_of_nonneg hsn]
    exact mul_le_mul_of_nonneg_left hνd hsn
  have he : Q f v - Q g v + (nu f v + nu g v) / 2 * (f v - g v) =
      (Qplus f f v - Qplus g g v) - (s v / 2) * (nu f v - nu g v) := by
    unfold Q
    rw [hes v]
    ring
  have hinc : core_stab_inc (f v - g v) (Q f v - Q g v)
      ((nu f v + nu g v) / 2) ≤
      (1 / 2 : ℝ) * (Qplus d s v + Qplus s d v + s v * nu d v - d v * nu s v) := by
    unfold core_stab_inc
    rw [he, hed v, hνs]
    linarith only [hgain, hloss,
      abs_sub (Qplus f f v - Qplus g g v) ((s v / 2) * (nu f v - nu g v))]
  apply (mul_le_mul_of_nonneg_left hinc (sq_nonneg (ang v))).trans
  unfold core_stab_gain2 core_stab_loss2
  exact le_of_eq (by ring)

private lemma core_stab_velocity (q : ℝ) (hq : 6 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P : ℝ, 0 ≤ P →
      ∀ f g : Vec3 → ℝ, Measurable f → Measurable g →
      (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) →
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |f v| ≤ P) →
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |g v| ≤ P) →
      (∫ v : Vec3, ang v ^ 2 *
        core_stab_inc (f v - g v) (Q f v - Q g v) ((nu f v + nu g v) / 2)) ≤
        Cq * P * ∫ v : Vec3, ang v ^ 2 * |f v - g v| := by
  let J := ∫ v : Vec3, ang v ^ (3 - q)
  have hJ : 0 ≤ J :=
    integral_nonneg (fun v => Real.rpow_nonneg (ang_pos v).le _)
  refine ⟨4 * J + 1, by positivity, ?_⟩
  intro P hP f g hfm hgm hfn hgn hfb hgb
  let A := 2 * P
  let d := fun v => |f v - g v|
  let s := fun v => f v + g v
  let Y := fun v => ang v ^ 2 * d v
  let Z := fun v => ang v ^ 2 *
    core_stab_inc (f v - g v) (Q f v - Q g v) ((nu f v + nu g v) / 2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hds : ∀ᵐ w : Vec3 ∂volume, s w ≤ A * ang w ^ (-q) := by
    filter_upwards [hfb, hgb] with w hw hw'
    have h1 := (le_abs_self (f w)).trans (core_weight_unwrap hw)
    have h2 := (le_abs_self (g w)).trans (core_weight_unwrap hw')
    unfold s A
    linarith only [h1, h2]
  have hs : core_stab_profile q A s :=
    ⟨hfm.add hgm, fun w => add_nonneg (hfn w) (hgn w), hds⟩
  have hf : core_stab_profile q A f := by
    refine ⟨hfm, hfn, ?_⟩
    filter_upwards [hds] with w hw
    exact (le_add_of_nonneg_right (hgn w)).trans hw
  have hg : core_stab_profile q A g := by
    refine ⟨hgm, hgn, ?_⟩
    filter_upwards [hds] with w hw
    exact (le_add_of_nonneg_left (hfn w)).trans hw
  have hd : core_stab_profile q A d := by
    refine ⟨by unfold d; fun_prop, fun w => abs_nonneg _, ?_⟩
    filter_upwards [hds] with w hw
    have h := abs_sub (f w) (g w)
    rw [abs_of_nonneg (hfn w), abs_of_nonneg (hgn w)] at h
    exact h.trans hw
  have hY : 0 ≤ ∫ v : Vec3, Y v :=
    integral_nonneg (fun v => mul_nonneg (sq_nonneg _) (hd.2.1 v))
  have hrhs : 0 ≤ (4 * J + 1) * P * ∫ v : Vec3, Y v := by positivity
  change (∫ v : Vec3, Z v) ≤ (4 * J + 1) * P * ∫ v : Vec3, Y v
  by_cases hi : Integrable Z
  · obtain ⟨_, hff, _⟩ := core_stab_gain_data hq hA hf hf
    obtain ⟨_, hgg, _⟩ := core_stab_gain_data hq hA hg hg
    obtain ⟨hGds, hkds, heds⟩ := core_stab_gain_data hq hA hd hs
    obtain ⟨hGsd, hksd, hesd⟩ := core_stab_gain_data hq hA hs hd
    have hLds := (core_stab_loss_data hq hA hd hs).1
    have hLsd := (core_stab_loss_data hq hA hs hd).1
    have hcross : (∫ v, core_stab_loss2 s d v) ≤ 2 * A * J * ∫ v, Y v :=
      core_stab_cross hq hA hs hd
    calc
      _ ≤ ∫ v : Vec3, (1 / 2 : ℝ) * (core_stab_gain2 d s v +
          core_stab_gain2 s d v + core_stab_loss2 s d v - core_stab_loss2 d s v) := by
        apply integral_mono_ae hi
          ((((hGds.add hGsd).add hLsd).sub hLds).const_mul (1 / 2 : ℝ))
        filter_upwards [hff, hgg, hkds, hksd] with v hv hw hu hz
        exact core_stab_point hq hA hf hg hd hs (fun _ => rfl) (fun _ => rfl)
          v hv hw hu hz
      _ = ∫ v, core_stab_loss2 s d v := by
        have hsub := integral_sub ((hGds.add hGsd).add hLsd) hLds
        have hadd := integral_add (hGds.add hGsd) hLsd
        simp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
        rw [integral_const_mul, hsub, hadd, integral_add hGds hGsd]
        linarith only [heds, hesd]
      _ ≤ 2 * A * J * ∫ v, Y v := hcross
      _ ≤ (4 * J + 1) * P * ∫ v, Y v := by
        apply mul_le_mul_of_nonneg_right _ hY
        unfold A
        linarith only [hP]
  · rw [integral_undef hi]
    exact hrhs

private lemma core_shift_integral3D (f : Torus3 × Vec3 → ℝ)
    (hf : Measurable f) (t : ℝ) :
    (∫ xv : Torus3 × Vec3, f (shift3D t xv)) = ∫ xv, f xv := by
  have h := integral_map (core_shift3D_mp t).measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := volume.map (shift3D t)))
  rw [(core_shift3D_mp t).map_eq] at h
  exact h.symm

private lemma core_stab_integrate
    (Y Z : ℝ × Torus3 × Vec3 → ℝ) (E : Vec3 → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hE : Measurable E) (hiE : Integrable E)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      |Y (s, xv)| ≤ E xv.2 ∧ |Z (s, xv)| ≤ E xv.2)
    (hvel : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x : Torus3 ∂volume,
      (∫ v : Vec3, Z (s, (x, v))) ≤ L * ∫ v : Vec3, Y (s, (x, v)))
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume,
      Y (t, shift3D t xv) ≤ Y (0, xv) +
        ∫ s in (0 : ℝ)..t, Z (s, shift3D s xv)) :
    let F := fun t => ∫ xv : Torus3 × Vec3, Y (t, xv)
    (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, F t ≤ B) ∧
    (∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => L * F s) volume 0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) T, F t ≤ F 0 + ∫ s in (0 : ℝ)..t, L * F s) := by
  let F := fun t => ∫ xv : Torus3 × Vec3, Y (t, xv)
  let G := fun t => ∫ xv : Torus3 × Vec3, Z (t, xv)
  let B := ∫ xv : Torus3 × Vec3, E xv.2
  have hEi : Integrable (fun xv : Torus3 × Vec3 => E xv.2) :=
    hiE.comp_snd volume
  have hFm : Measurable F := core_meas_integral (fun s xv => Y (s, xv)) hY
  have hGm : Measurable G := core_meas_integral (fun s xv => Z (s, xv)) hZ
  have hYm : ∀ s : ℝ, Measurable (fun xv : Torus3 × Vec3 => Y (s, xv)) :=
    fun s => hY.comp (measurable_const.prodMk measurable_id)
  have hZm : ∀ s : ℝ, Measurable (fun xv : Torus3 × Vec3 => Z (s, xv)) :=
    fun s => hZ.comp (measurable_const.prodMk measurable_id)
  have hYi : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus3 × Vec3 => Y (s, xv)) := by
    intro s hs
    apply hEi.mono' (hYm s).aestronglyMeasurable
    filter_upwards [hb s hs] with xv hx
    rw [Real.norm_eq_abs]
    exact hx.1
  have hZi : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun xv : Torus3 × Vec3 => Z (s, xv)) := by
    intro s hs
    apply hEi.mono' (hZm s).aestronglyMeasurable
    filter_upwards [hb s hs] with xv hx
    rw [Real.norm_eq_abs]
    exact hx.2
  have hFb : ∀ s ∈ Icc (0 : ℝ) T, |F s| ≤ B := by
    intro s hs
    unfold F B
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae (hYi s hs).abs hEi
    filter_upwards [hb s hs] with xv hx
    exact hx.1
  have hGb : ∀ s ∈ Icc (0 : ℝ) T, |G s| ≤ B := by
    intro s hs
    unfold G B
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae (hZi s hs).abs hEi
    filter_upwards [hb s hs] with xv hx
    exact hx.2
  have hFi : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => L * F s) volume 0 t := by
    intro t ht
    apply core_time_int (F := fun s => L * F s) (K := L * B) (T := T)
      (measurable_const.mul hFm) _ le_rfl ht.1 ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (hFb s ⟨hs.1.le, hs.2⟩) hL
  have hGi : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable G volume 0 t := by
    intro t ht
    apply core_time_int (K := B) (T := T) hGm _ le_rfl ht.1 ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hGb s ⟨hs.1.le, hs.2⟩
  have hGF : ∀ s ∈ Icc (0 : ℝ) T, G s ≤ L * F s := by
    intro s hs
    have hi : Integrable (fun xv : Torus3 × Vec3 => Y (s, xv))
        (volume.prod volume) := hYi s hs
    have hj : Integrable (fun xv : Torus3 × Vec3 => Z (s, xv))
        (volume.prod volume) := hZi s hs
    change (∫ xv, Z (s, xv) ∂(volume.prod volume)) ≤
      L * ∫ xv, Y (s, xv) ∂(volume.prod volume)
    rw [integral_prod _ hj, integral_prod _ hi, ← integral_const_mul]
    have hi' : Integrable (fun x : Torus3 => ∫ v : Vec3, Y (s, (x, v))) := by
      first | exact hi.integral_prod_left | exact hi.integral_prod_right
    have hj' : Integrable (fun x : Torus3 => ∫ v : Vec3, Z (s, (x, v))) := by
      first | exact hj.integral_prod_left | exact hj.integral_prod_right
    exact integral_mono_ae hj' (hi'.const_mul L) (hvel s hs)
  refine ⟨⟨B, fun s hs => (le_abs_self _).trans (hFb s hs)⟩, hFi, ?_⟩
  intro t ht
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) t)
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let H := fun z : ℝ × Torus3 × Vec3 => Z (z.1, shift3D z.1 z.2)
  have hHm : Measurable H :=
    hZ.comp (measurable_fst.prodMk core_shift3D_meas)
  have hHi : Integrable H (μ.prod volume) := by
    apply (hEi.comp_snd μ).mono' hHm.aestronglyMeasurable
    have hset : MeasurableSet {z : ℝ × Torus3 × Vec3 | ‖H z‖ ≤ E z.2.2} :=
      measurableSet_le hHm.norm (hE.comp measurable_snd.snd)
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hx := (core_shift3D_mp s).quasiMeasurePreserving.ae (hb s hs')
    filter_upwards [hx] with xv hxv
    rw [Real.norm_eq_abs]
    exact hxv.2
  have hiH : Integrable (fun xv : Torus3 × Vec3 => ∫ s, H (s, xv) ∂μ) := by
    first | exact hHi.integral_prod_left | exact hHi.integral_prod_right
  have hH : (∫ xv : Torus3 × Vec3, ∫ s, H (s, xv) ∂μ) =
      ∫ s in (0 : ℝ)..t, G s := by
    rw [← integral_prod_symm _ hHi, integral_prod _ hHi,
      intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards with s
    exact core_shift_integral3D _ (hZm s) s
  have hiY : Integrable (fun xv : Torus3 × Vec3 => Y (t, shift3D t xv)) := by
    apply hEi.mono' ((hYm t).comp (core_shift3D_mp t).measurable).aestronglyMeasurable
    have hx := (core_shift3D_mp t).quasiMeasurePreserving.ae (hb t ht)
    filter_upwards [hx] with xv hxv
    rw [Real.norm_eq_abs]
    exact hxv.1
  have hY0 := hYi 0 ⟨le_rfl, hT⟩
  have hpre : F t ≤ F 0 + ∫ s in (0 : ℝ)..t, G s := by
    unfold F
    rw [← core_shift_integral3D _ (hYm t) t, ← hH, ← integral_add hY0 hiH]
    apply integral_mono_ae hiY (hY0.add hiH)
    filter_upwards [hpath t ht] with xv hx
    rw [intervalIntegral.integral_of_le ht.1] at hx
    exact hx
  apply hpre.trans
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on ht.1 (hGi t ht) (hFi t ht)
  intro s hs
  exact hGF s ⟨hs.1, hs.2.trans ht.2⟩

private noncomputable def core_stab_Q
    (f : ℝ → Torus3 × Vec3 → ℝ) (z : ℝ × Torus3 × Vec3) : ℝ :=
  Q (fun w => f z.1 (z.2.1, w)) z.2.2

private noncomputable def core_stab_nu
    (f : ℝ → Torus3 × Vec3 → ℝ) (z : ℝ × Torus3 × Vec3) : ℝ :=
  nu (fun w => f z.1 (z.2.1, w)) z.2.2

private lemma core_stab_Q_meas {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (core_stab_Q f) := by
  let F := Function.uncurry f
  have hF : Measurable F := hf
  exact core_Q_meas
    (fun z : (ℝ × Torus3 × Vec3) × Vec3 => F (z.1.1, (z.1.2.1, z.2)))
    (fun z => z.2.2) (by fun_prop) (by fun_prop)

private lemma core_stab_nu_meas {f : ℝ → Torus3 × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (core_stab_nu f) := by
  let F := Function.uncurry f
  have hF : Measurable F := hf
  change Measurable (fun z : ℝ × Torus3 × Vec3 =>
    ∫ w : Vec3, ‖z.2.2 - w‖ * F (z.1, (z.2.1, w)))
  apply core_meas_integral
  unfold Function.uncurry
  fun_prop

private lemma core_stability_integral
    (hZ4 : ZhuGainLossZ4)
    (q : ℝ) (hq : 6 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ (T P : ℝ), 0 ≤ T → 0 ≤ P →
        ∀ (h k : ℝ → Torus3 × Vec3 → ℝ),
          Measurable (Function.uncurry h) → Measurable (Function.uncurry k) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv ∧ 0 ≤ k t xv) →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D q (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D q (k t) ≤ ENNReal.ofReal P) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2 ∧
            k t (shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => k s ((shift3D s xv).1, u)) xv.2) →
          (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, core_distance3D h k t ≤ B) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            IntervalIntegrable (fun s => Cq * P * core_distance3D h k s) volume 0 t) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            core_distance3D h k t ≤ core_distance3D h k 0 +
              ∫ s in (0 : ℝ)..t, Cq * P * core_distance3D h k s) := by
  obtain ⟨Cq, hCq, hvel⟩ := core_stab_velocity q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb hm
  obtain ⟨K, hK, hsingle⟩ := core_stab_single hZ4 hq hP
  let d := fun z : ℝ × Torus3 × Vec3 => h z.1 z.2 - k z.1 z.2
  let D := fun z => core_stab_Q h z - core_stab_Q k z
  let r := fun z => (core_stab_nu h z + core_stab_nu k z) / 2
  let Y := fun z : ℝ × Torus3 × Vec3 => ang z.2.2 ^ 2 * |d z|
  let Z := fun z : ℝ × Torus3 × Vec3 =>
    ang z.2.2 ^ 2 * core_stab_inc (d z) (D z) (r z)
  let E := fun v : Vec3 => (2 * K) * ang v ^ (3 - q)
  have ha := core_ang_meas
  have hd : Measurable d := hh.sub hk
  have hQh := core_stab_Q_meas hh
  have hQk := core_stab_Q_meas hk
  have hnh := core_stab_nu_meas hh
  have hnk := core_stab_nu_meas hk
  have hD : Measurable D := hQh.sub hQk
  have hr : Measurable r := by unfold r; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have hZ : Measurable Z := by unfold Z core_stab_inc; fun_prop
  have hE : Measurable E := by unfold E; fun_prop
  have hiE : Integrable E := (core_int_stability_weight hq).const_mul (2 * K)
  have hslices : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ x : Torus3 ∂volume,
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |h s (x, v)| ≤ P) ∧
      (∀ᵐ v : Vec3 ∂volume, ang v ^ q * |k s (x, v)| ≤ P) := by
    intro s hs
    have hh' : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ q * |h s xv| ≤ P :=
      core_ofReal_bound hP (hb s hs).1
    have hk' : ∀ᵐ xv : Torus3 × Vec3 ∂volume, ang xv.2 ^ q * |k s xv| ≤ P :=
      core_ofReal_bound hP (hb s hs).2
    exact (Measure.ae_ae_of_ae_prod hh').and (Measure.ae_ae_of_ae_prod hk')
  have hsm : ∀ s : ℝ, ∀ x : Torus3,
      Measurable (fun v : Vec3 => h s (x, v)) ∧
      Measurable (fun v : Vec3 => k s (x, v)) := by
    intro s x
    exact ⟨hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
      hk.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))⟩
  let Good := fun z : ℝ × Torus3 × Vec3 =>
    |Y z| ≤ E z.2.2 ∧ |Z z| ≤ E z.2.2 ∧
    |core_stab_Q h z| ≤ K ∧ |core_stab_Q k z| ≤ K ∧
    0 ≤ r z ∧ r z ≤ K * ang z.2.2
  have hGood : MeasurableSet {z | Good z} := by
    unfold Good
    simp only [setOf_and, ← Real.norm_eq_abs]
    refine MeasurableSet.inter (measurableSet_le hY.norm (hE.comp measurable_snd.snd)) ?_
    refine MeasurableSet.inter (measurableSet_le hZ.norm (hE.comp measurable_snd.snd)) ?_
    refine MeasurableSet.inter (measurableSet_le hQh.norm measurable_const) ?_
    refine MeasurableSet.inter (measurableSet_le hQk.norm measurable_const) ?_
    exact (measurableSet_le measurable_const hr).inter
      (measurableSet_le hr (measurable_const.mul (ha.comp measurable_snd.snd)))
  have hgood : ∀ s ∈ Icc (0 : ℝ) T, ∀ᵐ xv : Torus3 × Vec3 ∂volume, Good (s, xv) := by
    intro s hs
    have hset : MeasurableSet {xv : Torus3 × Vec3 | Good (s, xv)} :=
      (measurable_const.prodMk measurable_id) hGood
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hslices s hs] with x hx
    let f := fun v : Vec3 => h s (x, v)
    let g := fun v : Vec3 => k s (x, v)
    have hf := hsingle f (hsm s x).1 (fun v => (hn s hs (x, v)).1) hx.1
    have hg := hsingle g (hsm s x).2 (fun v => (hn s hs (x, v)).2) hx.2
    filter_upwards [hf, hg] with v hv hw
    let z := (s, x, v)
    have hr0 : 0 ≤ r z := div_nonneg (add_nonneg hv.1 hw.1) (by norm_num)
    have hr1 : r z ≤ K * ang v := by
      change (nu f v + nu g v) / 2 ≤ K * ang v
      linarith only [hv.2.1, hw.2.1]
    have hsmall : ∀ a : ℝ, ang v ^ 2 * |a| ≤ K * ang v ^ (3 - q) → |a| ≤ K := by
      intro a ha'
      have hpow : ang v ^ (3 - q) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v)
          (show 3 - q ≤ (0 : ℝ) by linarith)
      have hsq : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
      exact (le_mul_of_one_le_left (abs_nonneg a) hsq).trans
        (ha'.trans (mul_le_of_le_one_right hK hpow))
    have hdiff : ∀ a b : ℝ,
        ang v ^ 2 * |a| ≤ K * ang v ^ (3 - q) →
        ang v ^ 2 * |b| ≤ K * ang v ^ (3 - q) →
        ang v ^ 2 * |a - b| ≤ E v := by
      intro a b ha' hb'
      apply (mul_le_mul_of_nonneg_left (abs_sub a b) (sq_nonneg (ang v))).trans
      rw [mul_add]
      unfold E
      linarith only [ha', hb']
    refine ⟨?_, ?_, hsmall _ hv.2.2.1, hsmall _ hw.2.2.1, hr0, hr1⟩
    · change |ang v ^ 2 * (|f v - g v|)| ≤ E v
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      exact hdiff _ _ hv.2.2.2 hw.2.2.2
    · change |ang v ^ 2 * core_stab_inc (d z) (D z) (r z)| ≤ E v
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (core_stab_inc_abs _ _ _ hr0)
        (sq_nonneg (ang v))).trans
      exact hdiff _ _ hv.2.2.1 hw.2.2.1
  apply core_stab_integrate Y Z E hY hZ hE hiE hT (mul_nonneg hCq.le hP)
  · intro s hs
    filter_upwards [hgood s hs] with xv hx
    exact ⟨hx.1, hx.2.1⟩
  · intro s hs
    filter_upwards [hslices s hs] with x hx
    exact hvel P hP _ _ (hsm s x).1 (hsm s x).2
      (fun v => (hn s hs (x, v)).1) (fun v => (hn s hs (x, v)).2) hx.1 hx.2
  · intro t ht
    have htime : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        ∀ᵐ xv : Torus3 × Vec3 ∂volume, Good (s, shift3D s xv) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (core_shift3D_mp s).quasiMeasurePreserving.ae
        (hgood s ⟨hs.1.le, hs.2.trans ht.2⟩)
    have hset : MeasurableSet
        {z : ℝ × Torus3 × Vec3 | Good (z.1, shift3D z.1 z.2)} :=
      (measurable_fst.prodMk core_shift3D_meas) hGood
    have hpaths : ∀ᵐ xv : Torus3 × Vec3 ∂volume,
        ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), Good (s, shift3D s xv) :=
      (Measure.ae_ae_comm hset).mp htime
    filter_upwards [hm, hpaths] with xv he hx
    let A := fun s : ℝ => (s, shift3D s xv)
    have hA : Measurable A :=
      measurable_id.prodMk (core_shift3D_meas.comp
        (measurable_id.prodMk measurable_const))
    let y := fun s => d (A s)
    let U := fun s => core_stab_Q h (A s)
    let V := fun s => core_stab_Q k (A s)
    let R := fun s => r (A s)
    have hU : Measurable U := hQh.comp hA
    have hV : Measurable V := hQk.comp hA
    have hUb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |U s| ≤ K := by
      filter_upwards [hx] with s hs
      exact hs.2.2.1
    have hVb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |V s| ≤ K := by
      filter_upwards [hx] with s hs
      exact hs.2.2.2.1
    have hb' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        |U s - V s| ≤ 2 * K ∧ 0 ≤ R s ∧ R s ≤ K * ang xv.2 := by
      filter_upwards [hx, hUb, hVb] with s hs hu hv
      refine ⟨(abs_sub _ _).trans ?_, hs.2.2.2.2⟩
      linarith
    have he' : ∀ b ∈ Icc (0 : ℝ) t,
        y b = d (0, xv) + ∫ s in (0 : ℝ)..b, U s - V s := by
      intro b hb''
      have hi := core_time_int hU hUb le_rfl hb''.1 hb''.2
      have hj := core_time_int hV hVb le_rfl hb''.1 hb''.2
      rw [intervalIntegral.integral_sub hi hj]
      obtain ⟨heh, hek⟩ := he b ⟨hb''.1, hb''.2.trans ht.2⟩
      change h b (shift3D b xv) = h 0 xv + ∫ s in (0 : ℝ)..b, U s at heh
      change k b (shift3D b xv) = k 0 xv + ∫ s in (0 : ℝ)..b, V s at hek
      change h b (shift3D b xv) - k b (shift3D b xv) =
        h 0 xv - k 0 xv + _
      linarith only [heh, hek]
    have hpath := core_stab_path y (fun s => U s - V s) R (d (0, xv))
      ht.1 (show 0 ≤ 2 * K by positivity)
      (mul_nonneg hK (ang_pos xv.2).le) (hd.comp hA) (hU.sub hV) (hr.comp hA)
      hb' he'
    change ang xv.2 ^ 2 * |y t| ≤ ang xv.2 ^ 2 * |d (0, xv)| +
      ∫ s in (0 : ℝ)..t,
        ang xv.2 ^ 2 * core_stab_inc (y s) (U s - V s) (R s)
    rw [intervalIntegral.integral_const_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpath (sq_nonneg _)

theorem lem_L1stab
    (hZ4 : ZhuGainLossZ4)
    (q : ℝ) (hq : 6 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧
      ∀ (T P : ℝ), 0 ≤ T → 0 ≤ P →
        ∀ (h k : ℝ → Torus3 × Vec3 → ℝ),
          Measurable (Function.uncurry h) → Measurable (Function.uncurry k) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ xv, 0 ≤ h t xv ∧ 0 ≤ k t xv) →
          (∀ t ∈ Icc (0 : ℝ) T,
            weightedSupENN3D q (h t) ≤ ENNReal.ofReal P ∧
            weightedSupENN3D q (k t) ≤ ENNReal.ofReal P) →
          (∀ᵐ xv : Torus3 × Vec3 ∂volume, ∀ t ∈ Icc (0 : ℝ) T,
            h t (shift3D t xv) = h 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => h s ((shift3D s xv).1, u)) xv.2 ∧
            k t (shift3D t xv) = k 0 xv +
              ∫ s in (0 : ℝ)..t, Q (fun u => k s ((shift3D s xv).1, u)) xv.2) →
          ∀ t ∈ Icc (0 : ℝ) T,
            (∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h t xv - k t xv|) ≤
              Real.exp (Cq * P * t) *
                (∫ xv : Torus3 × Vec3, ang xv.2 ^ 2 * |h 0 xv - k 0 xv|) := by
  obtain ⟨Cq, hCq, hstep⟩ := core_stability_integral hZ4 q hq
  refine ⟨Cq, hCq, ?_⟩
  intro T P hT hP h k hh hk hn hb hm
  obtain ⟨hbd, hi, hs⟩ := hstep T P hT hP h k hh hk hn hb hm
  exact core_gronwall (core_distance3D h k) T (Cq * P) hT
    (mul_nonneg hCq.le hP) (fun t _ => core_distance3D_nonneg h k t) hbd hi hs

private lemma core_ang_neg_le_one {p : ℝ} (hp : 0 ≤ p) (v : Vec3) :
    ang v ^ (-p) ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v)
    (neg_nonpos.mpr hp)

private lemma core_coord_le (v : Vec3) : |v 0| ≤ ang v := by
  have h := abs_real_inner_le_norm (stdBasis 0) v
  rw [inner_stdBasis_left, stdBasis_norm, one_mul] at h
  exact h.trans (norm_le_ang _)

private lemma core_planar_gain_potential (hZ5 : ZhuCarlemanZ5)
    {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    (hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p))
    (v : Vec3) :
    ENNReal.ofReal (Qplus f g v) ≤
      ENNReal.ofReal (A * (2 / (p - 2))) *
        ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖ := by
  let G := fun w : Vec3 => A * ang w ^ (-p)
  let K := A * (2 / (p - 2))
  have hp' : 0 < p - 2 := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have ha := core_ang_meas
  have hG : Measurable G := by unfold G; fun_prop
  have hGn : ∀ w, 0 ≤ G w :=
    fun w => mul_nonneg hA (Real.rpow_nonneg (ang_pos w).le _)
  have hle : QplusENN f g v ≤ QplusENN g G v := by
    rw [core_QplusENN_swap hZ5 hf hg hfn hgn v]
    exact core_QplusENN_mono_second hZ5 hg hf hG hgn hfn hGn hfb v
  apply ((core_Qplus_le_ENN hfn hgn v).trans hle).trans
  rw [core_z5_rays hZ5 hg hG hgn hGn v,
    lintegral_div_norm_eq_sphere_radial v
      (fun w => ENNReal.ofReal (g w)) hg.ennreal_ofReal]
  change _ ≤ ENNReal.ofReal K *
    ∫⁻ ω : Sphere2, core_ray v g ω.1 ∂sphereArea
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  have hdir : Measurable (orthoDir ω) := by unfold orthoDir; fun_prop
  have hmeas : Measurable (fun θ : ℝ => core_ray v G (orthoDir ω θ)) :=
    (core_ray_meas v hG).comp hdir
  change ENNReal.ofReal (1 / Real.pi) *
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      core_ray v g ω.1 * core_ray v G (orthoDir ω θ)) ≤
    ENNReal.ofReal K * core_ray v g ω.1
  rw [lintegral_const_mul _ hmeas]
  have hplane :
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v G (orthoDir ω θ)) ≤
        ENNReal.ofReal (Real.pi * K) := by
    unfold G
    rw [core_plane_power p A hp hA v ω]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    apply mul_le_of_le_one_right hK
    simpa using Real.rpow_le_rpow_of_exponent_le
      (one_le_angR (inner ℝ v ω.1)) (show 2 - p ≤ (0 : ℝ) by linarith)
  calc
    _ ≤ ENNReal.ofReal (1 / Real.pi) *
        (core_ray v g ω.1 * ENNReal.ofReal (Real.pi * K)) :=
      mul_le_mul_right (mul_le_mul_right hplane _) _
    _ = ENNReal.ofReal K * core_ray v g ω.1 := by
      rw [mul_comm (core_ray v g ω.1), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)]
      have he : 1 / Real.pi * (Real.pi * K) = K := by
        field_simp
      rw [he]

private lemma core_planar_inverse_integrable :
    Integrable (fun z : Vec3 => ‖z‖⁻¹ * ang z ^ (-4 : ℝ)) := by
  let H := fun z : Vec3 => ang z ^ (-4 : ℝ)
  have hm : Measurable H := core_ang_meas.pow_const _
  have hn : ∀ z, 0 ≤ H z := fun z => Real.rpow_nonneg (ang_pos z).le _
  have hb : ∀ z, H z ≤ 1 := fun z =>
    core_ang_neg_le_one (show (0 : ℝ) ≤ 4 by norm_num) z
  have hpot := core_ray_potential_bound H hm hn core_int_four
    (show (0 : ℝ) ≤ 1 by norm_num) hb 0
  have hfin : (∫⁻ z : Vec3, ENNReal.ofReal (H z) / ENNReal.ofReal ‖0 - z‖) < ⊤ := by
    rw [lintegral_div_norm_eq_sphere_radial 0
      (fun z => ENNReal.ofReal (H z)) hm.ennreal_ofReal]
    exact lt_of_le_of_lt hpot ENNReal.ofReal_lt_top
  have hm' : Measurable (fun z : Vec3 => ‖z‖⁻¹ * H z) := by fun_prop
  refine ⟨hm'.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  apply lt_of_eq_of_lt _ hfin
  apply lintegral_congr_ae
  have hz : ∀ᵐ z : Vec3 ∂volume, z ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with z hz'
  have hp := norm_pos_iff.mpr hz'
  change ‖‖z‖⁻¹ * H z‖ₑ = _
  rw [Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (hn z)),
    ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ENNReal.ofReal_inv_of_pos hp,
    zero_sub, norm_neg, div_eq_mul_inv, mul_comm]

private lemma core_coord_ne_zero :
    ∀ᵐ z : Vec3 ∂volume, z 0 ≠ 0 := by
  let F := fun x : ℝ => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) x
  have hF : Measurable F :=
    measurable_const.indicator (measurableSet_singleton _)
  have he : stdBasis 0 ≠ 0 := by
    intro h
    have hh := stdBasis_norm 0
    rw [h, norm_zero] at hh
    norm_num at hh
  have hs : (∫⁻ ω : Sphere2, F (inner ℝ (stdBasis 0) ω.1) ∂sphereArea) = 0 := by
    rw [sphere_dot_uniform (stdBasis 0) he F hF]
    have hz : (∫⁻ x in Ioo (-‖stdBasis 0‖) ‖stdBasis 0‖, F x) = 0 := by
      unfold F
      rw [lintegral_indicator (measurableSet_singleton _), lintegral_const,
        Measure.restrict_apply_univ, Measure.restrict_apply (measurableSet_singleton _)]
      have hn : volume (({0} : Set ℝ) ∩ Ioo (-‖stdBasis 0‖) ‖stdBasis 0‖) = 0 :=
        measure_mono_null inter_subset_left (measure_singleton _)
      rw [hn, mul_zero]
    rw [hz, mul_zero]
  have hω : ∀ᵐ ω : Sphere2 ∂sphereArea, ω.1 0 ≠ 0 := by
    have hh : ∀ᵐ ω : Sphere2 ∂sphereArea,
        F (inner ℝ (stdBasis 0) ω.1) = 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).mp hs
    filter_upwards [hh] with ω hw
    rw [inner_stdBasis_left] at hw
    intro h
    simp [F, h] at hw
  let G := fun z : Vec3 => if z 0 = 0 then (1 : ℝ) else 0
  have hG : Measurable G := by
    unfold G
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hz : (∫⁻ z : Vec3, ENNReal.ofReal (G z)) = 0 := by
    rw [← core_ray_dist 0 hG]
    calc
      _ = ∫⁻ _ω : Sphere2, (0 : ℝ≥0∞) ∂sphereArea := by
        apply lintegral_congr_ae
        filter_upwards [hω] with ω hw
        unfold core_ray
        calc
          _ = ∫⁻ _s in Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            have hs' : 0 < s := hs
            have hne : (0 + s • ω.1) 0 ≠ 0 := by
              simpa using mul_ne_zero hs'.ne' hw
            have hzero : G (0 + s • ω.1) = 0 := if_neg hne
            rw [hzero, mul_zero, ENNReal.ofReal_zero, mul_zero]
          _ = 0 := by simp
      _ = 0 := by simp
  have hae := (lintegral_eq_zero_iff hG.ennreal_ofReal).mp hz
  filter_upwards [hae] with z hz'
  intro h
  simp [G, h] at hz'

private lemma core_flux_approximation
    (H U : Vec3 → ℝ) (hH : Measurable H) (hU : Measurable U)
    (hnH : ∀ z, 0 ≤ H z) (hnU : ∀ z, 0 ≤ U z)
    (hi : Integrable (fun z => H z * U z))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℝ) (E : Vec3 → ℝ), 0 < N ∧ Measurable E ∧ Integrable E ∧
      (∀ z, 0 ≤ E z) ∧ (∫ z, E z) ≤ δ ∧
      ∀ᵐ z : Vec3 ∂volume, ∀ x : ℝ, 0 ≤ x → x ≤ U z →
        H z * x ≤ E z + N * (|z 0| * x ^ 2) := by
  let E := fun (n : ℕ) (z : Vec3) =>
    min (H z * U z) (H z ^ 2 / (((n : ℝ) + 1) * |z 0|))
  have hm : ∀ n, Measurable (E n) := by
    intro n
    unfold E
    fun_prop
  have hn : ∀ n z, 0 ≤ E n z := by
    intro n z
    exact le_min (mul_nonneg (hnH z) (hnU z)) (by positivity)
  have hb : ∀ n, ∀ᵐ z : Vec3 ∂volume, ‖E n z‖ ≤ H z * U z := by
    intro n
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hn n z)]
    exact min_le_left _ _
  have he : ∀ᵐ z : Vec3 ∂volume,
      Tendsto (fun n : ℕ => E n z) atTop (nhds 0) := by
    filter_upwards [core_coord_ne_zero] with z hz
    have hpos : 0 < |z 0| := abs_pos.mpr hz
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |z 0|) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (b / |z 0|))] with n hn'
      exact (div_le_iff₀ hpos).mp (hn'.trans (by linarith))
    have hu : Tendsto (fun n : ℕ => H z ^ 2 / (((n : ℝ) + 1) * |z 0|))
        atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
        (ht.inv_tendsto_atTop.const_mul (H z ^ 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => hn n z) (fun n => min_le_right _ _)
  have ht : Tendsto (fun n : ℕ => ∫ z : Vec3, E n z) atTop (nhds 0) := by
    have hh := tendsto_integral_of_dominated_convergence
      (F := E) (f := fun _ : Vec3 => (0 : ℝ))
      (fun z : Vec3 => H z * U z)
      (fun n => (hm n).aestronglyMeasurable) hi hb he
    simpa using hh
  obtain ⟨n, hn'⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨(n : ℝ) + 1, E n, by positivity, hm n,
    hi.mono' (hm n).aestronglyMeasurable (hb n), hn n, hn'.le, ?_⟩
  filter_upwards [core_coord_ne_zero] with z hz
  intro x hx hxu
  let a := ((n : ℝ) + 1) * |z 0|
  have ha : 0 < a := mul_pos (by positivity) (abs_pos.mpr hz)
  have h1 : H z * x ≤ H z * U z := mul_le_mul_of_nonneg_left hxu (hnH z)
  have h2 : H z * x ≤ H z ^ 2 / a + a * x ^ 2 := by
    have hsq := sq_nonneg (H z - a * x)
    have haux : H z * x - a * x ^ 2 ≤ H z ^ 2 / a := by
      apply (le_div_iff₀ ha).2
      nlinarith only [hsq, mul_nonneg (mul_nonneg (hnH z) ha.le) hx]
    linarith
  change H z * x ≤ min (H z * U z) (H z ^ 2 / a) +
    ((n : ℝ) + 1) * (|z 0| * x ^ 2)
  rw [← mul_assoc, ← min_add_add_right]
  exact le_min (h1.trans (le_add_of_nonneg_right (by positivity))) h2

private lemma core_square_path
    (y D : ℝ → ℝ) (y0 : ℝ) {t K A : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hy : Measurable y) (hD : Measurable D)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |D s| ≤ K ∧ |y s| ≤ A)
    (he : ∀ b ∈ Icc (0 : ℝ) t, y b = y0 + ∫ s in (0 : ℝ)..b, D s) :
    IntervalIntegrable (fun s => 2 * y s * D s) volume 0 t ∧
    y t ^ 2 = y0 ^ 2 + ∫ s in (0 : ℝ)..t, 2 * y s * D s := by
  let H := fun s => 2 * y s * D s
  have hH : Measurable H := by unfold H; fun_prop
  have hDb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |D s| ≤ K := by
    filter_upwards [hb] with s hs
    exact hs.1
  have hHb : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), |H s| ≤ 2 * A * K := by
    filter_upwards [hb] with s hs
    unfold H
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hs.1
      (abs_nonneg _) (by positivity)
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      y b - y a = ∫ s in a..b, D s := by
    intro a b ha hab hbt
    have hi := core_time_int hD hDb le_rfl ha (hab.trans hbt)
    have hj := core_time_int hD hDb ha hab hbt
    have hsum := intervalIntegral.integral_add_adjacent_intervals hi hj
    linarith only [he a ⟨ha, hab.trans hbt⟩, he b ⟨ha.trans hab, hbt⟩, hsum]
  have hlip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      |y b - y a| ≤ (b - a) * K := by
    intro a b ha hab hbt
    have hi := core_time_int hD hDb ha hab hbt
    have hc : IntervalIntegrable (fun _ : ℝ => K) volume a b :=
      continuous_const.intervalIntegrable a b
    have hec : (∫ _s in a..b, K) = (b - a) * K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hdiff a b ha hab hbt, ← hec, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine le_trans abs_integral_le_integral_abs ?_
    apply integral_mono_ae hi.1.abs hc.1
    exact ae_mono (Measure.restrict_mono
      (show Ioc a b ⊆ Ioc (0 : ℝ) t from
        fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans hbt⟩) le_rfl) hDb
  have hstep : ∀ δ : ℝ, 0 < δ → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      b ≤ t → b - a ≤ δ →
      |y b ^ 2 - y a ^ 2 - (∫ s in a..b, H s)| ≤
        (b - a) * (2 * K ^ 2 * δ) := by
    intro δ hδ a b ha hab hbt hlen
    let l := y b + y a
    have hi := core_time_int hD hDb ha hab hbt
    have hj := core_time_int hH hHb ha hab hbt
    have hc : IntervalIntegrable (fun _ : ℝ => 2 * K ^ 2 * δ) volume a b :=
      continuous_const.intervalIntegrable a b
    have hd : ∀ᵐ s ∂volume.restrict (Ioc a b),
        |l * D s - H s| ≤ 2 * K ^ 2 * δ := by
      have hb' := ae_mono (Measure.restrict_mono
        (show Ioc a b ⊆ Ioc (0 : ℝ) t from
          fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans hbt⟩) le_rfl) hDb
      filter_upwards [hb', ae_restrict_mem measurableSet_Ioc] with s hs hs'
      have h1 : |y b - y s| ≤ δ * K :=
        (hlip s b (ha.trans hs'.1.le) hs'.2 hbt).trans
          (mul_le_mul_of_nonneg_right (by linarith [hs'.1]) hK)
      have h2 : |y s - y a| ≤ δ * K :=
        (hlip a s ha hs'.1.le (hs'.2.trans hbt)).trans
          (mul_le_mul_of_nonneg_right (by linarith [hs'.2]) hK)
      have hh : |l - 2 * y s| ≤ 2 * (δ * K) := by
        have heq : l - 2 * y s = (y b - y s) - (y s - y a) := by
          unfold l
          ring
        rw [heq]
        linarith only [abs_sub (y b - y s) (y s - y a), h1, h2]
      unfold H
      rw [← sub_mul, abs_mul]
      calc
        _ ≤ 2 * (δ * K) * K := mul_le_mul hh hs (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have heq : y b ^ 2 - y a ^ 2 - (∫ s in a..b, H s) =
        ∫ s in a..b, l * D s - H s := by
      rw [intervalIntegral.integral_sub (hi.const_mul l) hj,
        intervalIntegral.integral_const_mul, ← hdiff a b ha hab hbt]
      unfold l
      ring
    have hec : (∫ _s in a..b, 2 * K ^ 2 * δ) = (b - a) * (2 * K ^ 2 * δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [heq, ← hec, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine le_trans abs_integral_le_integral_abs ?_
    exact integral_mono_ae ((hi.const_mul l).sub hj).1.abs hc.1 hd
  have happrox : ∀ δ : ℝ, 0 < δ →
      |y t ^ 2 - y0 ^ 2 - (∫ s in (0 : ℝ)..t, H s)| ≤ t * (2 * K ^ 2 * δ) := by
    intro δ hδ
    have hind : ∀ n : ℕ, ∀ b ∈ Icc (0 : ℝ) t, b ≤ (n : ℝ) * δ →
        |y b ^ 2 - y0 ^ 2 - (∫ s in (0 : ℝ)..b, H s)| ≤ b * (2 * K ^ 2 * δ) := by
      intro n
      induction n with
      | zero =>
        intro b hb' hbn
        have hzero : b = 0 := by
          simp only [Nat.cast_zero, zero_mul] at hbn
          exact le_antisymm hbn hb'.1
        subst b
        have hy0 := he 0 ⟨le_rfl, ht⟩
        simp only [intervalIntegral.integral_same, add_zero] at hy0
        simp [hy0]
      | succ n ih =>
        intro b hb' hbn
        let a := max 0 (b - δ)
        have ha : 0 ≤ a := le_max_left _ _
        have hab : a ≤ b := max_le hb'.1 (by linarith)
        have hlen : b - a ≤ δ := by
          have h := le_max_right (0 : ℝ) (b - δ)
          unfold a
          linarith
        have han : a ≤ (n : ℝ) * δ := by
          apply max_le (by positivity)
          push_cast at hbn
          linarith
        have hprev := ih a ⟨ha, hab.trans hb'.2⟩ han
        have hnext := hstep δ hδ a b ha hab hb'.2 hlen
        have hi := core_time_int hH hHb le_rfl ha (hab.trans hb'.2)
        have hj := core_time_int hH hHb ha hab hb'.2
        have hsum := intervalIntegral.integral_add_adjacent_intervals hi hj
        have heq : y b ^ 2 - y0 ^ 2 - (∫ s in (0 : ℝ)..b, H s) =
            (y a ^ 2 - y0 ^ 2 - (∫ s in (0 : ℝ)..a, H s)) +
            (y b ^ 2 - y a ^ 2 - (∫ s in a..b, H s)) := by
          linarith only [hsum]
        rw [heq]
        apply (abs_add_le _ _).trans
        linarith only [hprev, hnext]
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    exact hind n t ⟨ht, le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le
  refine ⟨core_time_int hH hHb le_rfl ht le_rfl, ?_⟩
  let e := |y t ^ 2 - y0 ^ 2 - (∫ s in (0 : ℝ)..t, H s)|
  have he0 : e ≤ 0 := by
    by_contra! he'
    let δ := e / (t * (2 * K ^ 2) + 1)
    have hden : 0 < t * (2 * K ^ 2) + 1 := by positivity
    have hδ : 0 < δ := div_pos he' hden
    have heq : δ * (t * (2 * K ^ 2) + 1) = e := div_mul_cancel₀ _ hden.ne'
    have hle : e ≤ t * (2 * K ^ 2 * δ) := happrox δ hδ
    linarith only [heq, hδ, hle]
  have hz := abs_eq_zero.mp (le_antisymm he0 (abs_nonneg _))
  change y t ^ 2 = y0 ^ 2 + ∫ s in (0 : ℝ)..t, H s
  linarith only [hz]

private lemma core_damped_integral
    (y D : ℝ → ℝ) {a t rate c A K : ℝ}
    (hat : a ≤ t) (hc : 0 < c) (hrate : c ≤ rate)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hstart : |y a| ≤ A)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧
      y t - y b = ∫ s in b..t, D s)
    (hi : IntervalIntegrable (fun s => |D s + rate * y s|) volume a t)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t), |D s| ≤ K) :
    |y t| ≤ Real.exp (-(c * (t - a))) * A +
      ∫ s in a..t, |D s + rate * y s| := by
  let H := fun s => |D s + rate * y s|
  let J := fun b => ∫ s in a..b, H s
  let φ := fun s : ℝ => Real.exp (-(rate * (s - a))) * A
  obtain ⟨l, hl, hl'⟩ : ∃ l : ℝ, |l| = 1 ∧ l * y t = |y t| := by
    rcases le_total 0 (y t) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let z := fun s => l * y s - φ s - J s
  let E := fun s => l * D s - (-rate * φ s) - H s
  have hr := hc.le.trans hrate
  have hφ : ∀ s : ℝ, HasDerivAt φ (-rate * φ s) s := by
    intro s
    have hh := ((((hasDerivAt_id' s).sub_const a).const_mul rate).neg.exp).mul_const A
    simp only [Pi.neg_apply] at hh
    unfold φ
    convert hh using 1 <;> ring
  have hcφ : Continuous (fun s => -rate * φ s) := by unfold φ; fun_prop
  have hz : z a ≤ 0 := by
    have hla : l * y a ≤ A := by
      apply (le_abs_self _).trans
      rw [abs_mul, hl, one_mul]
      exact hstart
    simp only [z, φ, J, sub_self, mul_zero, neg_zero, Real.exp_zero,
      one_mul, intervalIntegral.integral_same, sub_zero]
    exact sub_nonpos.mpr hla
  have hHi : IntervalIntegrable H volume a t := hi
  have hpart : ∀ b ∈ Icc a t,
      IntervalIntegrable H volume a b ∧ IntervalIntegrable H volume b t := by
    intro b hb
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2
      exact hHi.1.mono_set (fun _ hs => ⟨hs.1, hs.2.trans hb.2⟩)
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.2).2
      exact hHi.1.mono_set (fun _ hs => ⟨hb.1.trans_lt hs.1, hs.2⟩)
  have he' : ∀ b ∈ Icc a t, IntervalIntegrable E volume b t ∧
      z t - z b = ∫ s in b..t, E s := by
    intro b hb
    obtain ⟨hD, hDy⟩ := he b hb
    obtain ⟨h1, h2⟩ := hpart b hb
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hip := hcφ.intervalIntegrable (μ := volume) b t
    refine ⟨((hD.const_mul l).sub hip).sub h2, ?_⟩
    unfold E z J
    rw [intervalIntegral.integral_sub ((hD.const_mul l).sub hip) h2,
      intervalIntegral.integral_sub (hD.const_mul l) hip,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ s) hip,
      ← hDy]
    linarith only [hsum]
  have hd' : ∀ᵐ s ∂volume.restrict (Ioc a t),
      E s ≤ -rate * z s ∧ E s ≤ K + rate * A + 1 := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hj : 0 ≤ J s := by
      unfold J
      rw [intervalIntegral.integral_of_le hmem.1.le]
      exact integral_nonneg (fun _ => abs_nonneg _)
    have hφle : φ s ≤ A := by
      apply mul_le_of_le_one_left hA
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hr (sub_nonneg.mpr hmem.1.le)))
    have hlD : l * D s ≤ K := by
      apply (le_abs_self _).trans
      rw [abs_mul, hl, one_mul]
      exact hs
    have hmain : l * (D s + rate * y s) ≤ H s := by
      apply (le_abs_self _).trans
      rw [abs_mul, hl, one_mul]
    have hn : 0 ≤ H s := abs_nonneg _
    unfold E z
    constructor
    · linarith only [hmain, mul_nonneg hr hj]
    · linarith only [hlD, hn, mul_le_mul_of_nonneg_left hφle hr]
  have hfinal := core_subsolution z E hat hr
    (show 0 < K + rate * A + 1 by positivity) hz he' hd'
  have hφle : φ t ≤ Real.exp (-(c * (t - a))) * A := by
    apply mul_le_mul_of_nonneg_right _ hA
    exact Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hat)))
  change |y t| ≤ Real.exp (-(c * (t - a))) * A + J t
  unfold z at hfinal
  linarith only [hfinal, hl', hφle]

private lemma core_planar_weights {p A x : ℝ} (hp : 6 < p)
    (hA : 0 ≤ A) (w : Vec3) (hx : 0 ≤ x) (hb : ang w ^ p * x ≤ A) :
    ang w * x ≤ A ∧ x ≤ A * ang w ^ (-4 : ℝ) ∧ x ≤ A := by
  have h1 : ang w ≤ ang w ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang w)
      (show (1 : ℝ) ≤ p by linarith)
  have h2 : ang w * x ≤ A :=
    (mul_le_mul_of_nonneg_right h1 hx).trans hb
  have h3 : x ≤ A := (le_mul_of_one_le_left hx (one_le_ang w)).trans h2
  refine ⟨h2, ?_, h3⟩
  have h4 : ang w ^ (4 : ℝ) * |x| ≤ A := by
    rw [abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_ang w)
        (show (4 : ℝ) ≤ p by linarith)) hx).trans hb
  simpa only [abs_of_nonneg hx] using core_weight_unwrap h4

private lemma core_planar_flux_point {A x : ℝ} (w : Vec3) (b : ℝ)
    (hx : ang w * |x| ≤ A) :
    |w 0 - b| * x ^ 2 ≤ ((1 + |b|) * A) * |x| := by
  have h1 : |w 0 - b| ≤ (1 + |b|) * ang w := by
    have h2 := mul_le_mul_of_nonneg_left (one_le_ang w) (abs_nonneg b)
    linarith only [abs_sub (w 0) b, core_coord_le w, h2]
  calc
    _ ≤ ((1 + |b|) * ang w) * x ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ((1 + |b|) * (ang w * |x|)) * |x| := by
      rw [mul_assoc (1 + |b|) (ang w * |x|), mul_assoc (ang w),
        ← sq, sq_abs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by positivity)) (abs_nonneg _)

private lemma core_planar_flux_slice {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A) (b : ℝ) :
    Integrable (fun w : Vec3 => |w 0 - b| * g w ^ 2) ∧
    (∫ w : Vec3, |w 0 - b| * g w ^ 2) ≤
      ((1 + |b|) * A) * A * ∫ w : Vec3, ang w ^ (-4 : ℝ) := by
  let C := ((1 + |b|) * A) * A
  have hmaj : ∀ᵐ w : Vec3 ∂volume,
      |w 0 - b| * g w ^ 2 ≤ C * ang w ^ (-4 : ℝ) := by
    filter_upwards [hb] with w hw
    obtain ⟨h1, h2, _⟩ := core_planar_weights hp hA w (hn w) hw
    have h3 : ang w * |g w| ≤ A := by
      rw [abs_of_nonneg (hn w)]
      exact h1
    apply (core_planar_flux_point w b h3).trans
    rw [abs_of_nonneg (hn w)]
    unfold C
    rw [mul_assoc ((1 + |b|) * A)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hi := core_int_four.const_mul C
  have hi' : Integrable (fun w : Vec3 => |w 0 - b| * g w ^ 2) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hmaj] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |w 0 - b| * g w ^ 2)]
    exact hw
  refine ⟨hi', ?_⟩
  change _ ≤ C * ∫ w : Vec3, ang w ^ (-4 : ℝ)
  rw [← integral_const_mul]
  exact integral_mono_ae hi' hi hmaj

private lemma core_planar_kernel_int {p C A D : ℝ}
    (hp : 6 < p) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    Integrable (fun z : Vec3 =>
      (3 * C * ‖z‖⁻¹ + 2 * A * ‖z‖) * (D * ang z ^ (-p))) := by
  have ha := core_ang_meas
  have hi := (core_planar_inverse_integrable.const_mul (3 * C * D)).add
    (core_int_four.const_mul (2 * A * D))
  apply hi.mono' (by fun_prop)
  filter_upwards with z
  have hz := ang_pos z
  have h1 : ang z ^ (-p) ≤ ang z ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_ang z) (by linarith)
  have h2 : ‖z‖ * ang z ^ (-p) ≤ ang z ^ (-4 : ℝ) := by
    calc
      _ ≤ ang z * ang z ^ (-p) :=
        mul_le_mul_of_nonneg_right (norm_le_ang z) (by positivity)
      _ = ang z ^ (1 + -p) := by rw [Real.rpow_add hz, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_ang z) (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change _ ≤ 3 * C * D * (‖z‖⁻¹ * ang z ^ (-4 : ℝ)) +
    2 * A * D * ang z ^ (-4 : ℝ)
  calc
    _ = 3 * C * D * (‖z‖⁻¹ * ang z ^ (-p)) +
        2 * A * D * (‖z‖ * ang z ^ (-p)) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma core_planar_translate_weight {p A R : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hR : 0 < R)
    (v w : Vec3) (hv : ‖v‖ ≤ R) {x : ℝ}
    (hx : 0 ≤ x) (hb : ang w ^ p * x ≤ A) :
    x ≤ ((2 + R) ^ p * A) * ang (-v + w) ^ (-p) := by
  have h1 : ang (-v + w) ≤ (2 + R) * ang w := by
    have h2 := norm_add_le (-v) w
    rw [norm_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left (one_le_ang w) hR.le
    linarith only [core_ang_le (-v + w), h2, hv, h3, one_le_ang w, norm_le_ang w]
  have hpow := Real.rpow_le_rpow (ang_pos _).le h1 (by linarith : 0 ≤ p)
  have h4 : ang (-v + w) ^ p * |x| ≤ (2 + R) ^ p * A := by
    rw [abs_of_nonneg hx]
    apply (mul_le_mul_of_nonneg_right hpow hx).trans
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 + R) (ang_pos w).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  simpa only [abs_of_nonneg hx] using core_weight_unwrap h4

set_option maxHeartbeats 800000 in
private lemma core_planar_convolution {p A C R δ : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N : ℝ, 0 < N ∧ ∀ g : Vec3 → ℝ, Measurable g →
      (∀ w, 0 ≤ g w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A) →
      ∀ v : Vec3, ‖v‖ ≤ R →
      ENNReal.ofReal (3 * C) *
          (∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖) +
        ENNReal.ofReal (2 * A) *
          (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * g w)) ≤
        ENNReal.ofReal (δ + N * ∫ w : Vec3, |w 0 - v 0| * g w ^ 2) := by
  let D := (2 + R) ^ p * A
  let H := fun z : Vec3 => 3 * C * ‖z‖⁻¹ + 2 * A * ‖z‖
  let U := fun z : Vec3 => D * ang z ^ (-p)
  have hD : 0 ≤ D := by unfold D; positivity
  have ha := core_ang_meas
  have hH : Measurable H := by unfold H; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hnH : ∀ z, 0 ≤ H z := by intro z; unfold H; positivity
  have hnU : ∀ z, 0 ≤ U z := by
    intro z
    exact mul_nonneg hD (Real.rpow_nonneg (ang_pos z).le _)
  obtain ⟨N, E, hN, hE, hiE, hnE, hsmall, happrox⟩ :=
    core_flux_approximation H U hH hU hnH hnU
      (core_planar_kernel_int hp hC hA hD) hδ
  refine ⟨N, hN, ?_⟩
  intro g hg hn hb v hv
  let F := fun w : Vec3 => |w 0 - v 0| * g w ^ 2
  have hiF : Integrable F := (core_planar_flux_slice hp hA hg hn hb (v 0)).1
  have hnF : ∀ w, 0 ≤ F w := by intro w; unfold F; positivity
  have hIF : 0 ≤ ∫ w, F w := integral_nonneg hnF
  have htr : (∫⁻ w : Vec3, ENNReal.ofReal (E (-v + w))) =
      ENNReal.ofReal (∫ z, E z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiE (Eventually.of_forall hnE)]
    exact lintegral_add_left_eq_self (fun z => ENNReal.ofReal (E z)) (-v)
  have htrans := (measurePreserving_add_left (volume : Measure Vec3) (-v)).quasiMeasurePreserving.ae
    happrox
  have hne : ∀ᵐ w : Vec3 ∂volume, w ≠ v := by simp [ae_iff]
  have hfirst : Measurable (fun w : Vec3 =>
      ENNReal.ofReal (3 * C) *
        (ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖)) := by fun_prop
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hfirst]
  calc
    _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (E (-v + w)) +
        ENNReal.ofReal N * ENNReal.ofReal (F w) := by
      apply lintegral_mono_ae
      filter_upwards [htrans, hb, hne] with w hw hw' hne'
      have hx := hw (g w) (hn w)
        (core_planar_translate_weight hp hA hR v w hv (hn w) hw')
      have hd : ‖-v + w‖ = ‖v - w‖ := by
        rw [neg_add_eq_sub, norm_sub_rev]
      have he : (-v + w) 0 = w 0 - v 0 := by
        simp [sub_eq_add_neg, add_comm]
      have he' : H (-v + w) * g w ≤ E (-v + w) + N * F w := by
        change H (-v + w) * g w ≤ E (-v + w) + N * (|w 0 - v 0| * g w ^ 2)
        rw [← he]
        exact hx
      have hpw : 0 < ‖v - w‖ := norm_sub_pos_iff.mpr (Ne.symm hne')
      have hgw := hn w
      have hfw := hnF w
      have hew := hnE (-v + w)
      change ENNReal.ofReal (3 * C) *
          (ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖) +
        ENNReal.ofReal (2 * A) * ENNReal.ofReal (‖v - w‖ * g w) ≤ _
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hpw,
        ← ENNReal.ofReal_mul hgw,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * C),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hN.le,
        ← ENNReal.ofReal_add hew (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply le_trans _ he'
      unfold H
      rw [hd]
      exact le_of_eq (by ring)
    _ ≤ ENNReal.ofReal (δ + N * ∫ w, F w) := by
      have hm : Measurable (fun w : Vec3 => ENNReal.ofReal (E (-v + w))) := by
        fun_prop
      rw [lintegral_add_left hm, htr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hiF (Eventually.of_forall hnF),
        ENNReal.ofReal_add hδ.le (mul_nonneg hN.le hIF),
        ENNReal.ofReal_mul hN.le]
      exact add_le_add (ENNReal.ofReal_le_ofReal hsmall) le_rfl

set_option maxHeartbeats 800000 in
private lemma core_planar_remainder (hZ5 : ZhuCarlemanZ5)
    {p A m0 temp R δ : ℝ} {u : Vec3}
    (hp : 6 < p) (hA : 0 ≤ A) (hm0 : 0 < m0) (htemp : 0 < temp)
    (hM : ∀ w, ang w ^ p * |maxwellian m0 u temp w| ≤ A)
    (hR : 0 < R) (hδ : 0 < δ) :
    let M := maxwellian m0 u temp
    ∃ N : ℝ, 0 < N ∧
      ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - M w| ≤ A) →
      ∀ v : Vec3, ‖v‖ ≤ R → ang v ^ p * |f v - M v| ≤ A →
      |Q f v + nu M v * (f v - M v)| ≤
        δ + N * ∫ w : Vec3, |w 0 - v 0| * (f w - M w) ^ 2 := by
  let M := maxwellian m0 u temp
  let C := A * (2 / (p - 2))
  have hC : 0 ≤ C := mul_nonneg hA (div_nonneg (by norm_num) (by linarith))
  have hm : Measurable M := core_M_meas _ _ _
  have hn : ∀ w, 0 ≤ M w := fun w => (maxwellian_pos hm0 htemp u w).le
  have hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p) := by
    filter_upwards with w
    exact (le_abs_self _).trans (core_weight_unwrap (hM w))
  obtain ⟨N, hN, hconv⟩ := core_planar_convolution hp hA hC hR hδ
  refine ⟨N, hN, ?_⟩
  intro f hf hfn hb v hv hv'
  let g := fun w => |f w - M w|
  let I := ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖
  let L := ∫ w : Vec3, |w 0 - v 0| * g w ^ 2
  have hg : Measurable g := by unfold g; fun_prop
  have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hb] with w hw
    exact core_weight_unwrap hw
  have hgv : g v ≤ A := (core_planar_weights hp hA v (hgn v) hv').2.2
  have hmv : M v ≤ A :=
    (le_abs_self _).trans ((core_planar_weights hp hA v (abs_nonneg _) (hM v)).2.2)
  have hν : 0 ≤ nu g v :=
    integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have hL : 0 ≤ L := integral_nonneg (fun w => by positivity)
  have hplus : ∀ a : Vec3 → ℝ, (∀ w, 0 ≤ a w) → 0 ≤ Qplus a g v := by
    intro a ha
    apply integral_nonneg
    intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (ha _) (hgn _))
  let X := max (Qplus M g v) (Qplus g g v)
  have hX : 0 ≤ X := (hplus M hn).trans (le_max_left _ _)
  have hXb : ENNReal.ofReal X ≤ ENNReal.ofReal C * I := by
    rcases le_total (Qplus M g v) (Qplus g g v) with h | h
    · unfold X
      rw [max_eq_right h]
      exact core_planar_gain_potential hZ5 hp hA hg hg hgn hgn hgb v
    · unfold X
      rw [max_eq_left h]
      exact core_planar_gain_potential hZ5 hp hA hm hg hn hgn hMb v
  have hmain : 3 * X + 2 * A * nu g v ≤ δ + N * L := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ + N * L)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A)]
    apply le_trans _ (hconv g hg hgn hb v hv)
    apply add_le_add
    · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
      exact mul_le_mul_right hXb _
    · apply mul_le_mul_right
      exact core_ofReal_integral_le _ (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have herr := core_collision_remainder hZ5 hp hA hm0 htemp hf hfn hb v
  have hL' : L = ∫ w : Vec3, |w 0 - v 0| * (f w - M w) ^ 2 := by
    unfold L g
    simp only [sq_abs]
  change |Q f v + nu M v * (f v - M v)| ≤
    δ + N * ∫ w : Vec3, |w 0 - v 0| * (f w - M w) ^ 2
  rw [← hL']
  apply le_trans herr
  apply le_trans _ hmain
  change 2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v) ≤
    3 * X + 2 * A * nu g v
  have h1 : Qplus M g v ≤ X := le_max_left _ _
  have h2 : Qplus g g v ≤ X := le_max_right _ _
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hmv hν,
    mul_le_mul_of_nonneg_right hgv hν]

private lemma core_meas_abs {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

end BoltzmannRelaxation
