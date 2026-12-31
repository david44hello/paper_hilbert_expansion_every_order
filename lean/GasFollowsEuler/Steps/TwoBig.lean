-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoClose

import Mathlib.Tactic

@[expose] public section

/-!
# Large values and fast particles at little entropy production (Lemma 7.5)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 1000000

private noncomputable def bigBall : Set Vec3 := Metric.closedBall (0 : Vec3) 1

private noncomputable def bigVol : ℝ := (volume bigBall).toReal

private lemma bigBall_meas : MeasurableSet bigBall :=
  measurableSet_closedBall

private lemma bigBall_finite : volume bigBall ≠ ⊤ :=
  (show volume (Metric.closedBall (0 : Vec3) 1) < ⊤ from measure_closedBall_lt_top).ne

private lemma bigVol_pos : 0 < bigVol := by
  have h : 0 < volume bigBall := by
    have hb : 0 < volume (Metric.ball (0 : Vec3) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
    exact hb.trans_le (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos h.ne' bigBall_finite

private lemma bigVol_eq : ENNReal.ofReal bigVol = volume bigBall :=
  ENNReal.ofReal_toReal bigBall_finite

private lemma big_ang_meas : Measurable (ang : Vec3 → ℝ) := by
  change Measurable (fun v : Vec3 => ang v)
  simp only [ang, angR]
  fun_prop

private lemma big_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  nlinarith [ang_sq v, norm_nonneg v, ang_pos v]

private lemma big_mass {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (hm : dens g = 1) :
    (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
  have hi : Integrable g volume := by
    by_contra hn
    unfold dens at hm
    rw [integral_undef hn] at hm
    norm_num at hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]
  change ENNReal.ofReal (dens g) = 1
  rw [hm, ENNReal.ofReal_one]

private lemma big_cube_bound (v : Vec3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall v r) ≤ ENNReal.ofReal (8 * r ^ 3) := by
  let I : Fin 3 → Set ℝ := fun i => Icc (v i - r) (v i + r)
  let Q := I 0 ×ˢ (I 1 ×ˢ I 2)
  have hQ : MeasurableSet Q :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hsub : Metric.closedBall v r ⊆ vec3EquivProd ⁻¹' Q := by
    intro x hx
    have hd : ‖x - v‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hs := norm_sq_vec3 (x - v)
    simp only [PiLp.sub_apply] at hs
    have hsq : ‖x - v‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    have h0 : |x 0 - v 0| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      nlinarith [sq_nonneg (x 1 - v 1), sq_nonneg (x 2 - v 2)]
    have h1 : |x 1 - v 1| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      nlinarith [sq_nonneg (x 0 - v 0), sq_nonneg (x 2 - v 2)]
    have h2 : |x 2 - v 2| ≤ r := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
      nlinarith [sq_nonneg (x 0 - v 0), sq_nonneg (x 1 - v 1)]
    rw [mem_preimage, vec3EquivProd_apply]
    change x 0 ∈ I 0 ∧ x 1 ∈ I 1 ∧ x 2 ∈ I 2
    simp only [I, mem_Icc]
    rw [abs_le] at h0 h1 h2
    constructor
    · constructor <;> linarith
    constructor <;> constructor <;> linarith
  calc
    volume (Metric.closedBall v r) ≤ volume (vec3EquivProd ⁻¹' Q) :=
      measure_mono hsub
    _ = volume Q := by
      rw [← Measure.map_apply vec3EquivProd.measurable hQ, vec3EquivProd_mp.map_eq]
    _ = ENNReal.ofReal (8 * r ^ 3) := by
      change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
        (I 0 ×ˢ (I 1 ×ˢ I 2)) = _
      rw [Measure.prod_prod, Measure.prod_prod]
      simp only [I, Real.volume_Icc]
      have h (i : Fin 3) : v i + r - (v i - r) = 2 * r := by ring
      rw [h, h, h, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private lemma big_dyadic {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ n : ℕ, d ≤ (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ (n + 1) < d := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  induction m with
  | zero =>
    simp only [pow_zero] at hm
    exact False.elim (hm.not_ge hd1)
  | succ m ih =>
    by_cases h : d ≤ (1 / 2 : ℝ) ^ m
    · exact ⟨m, h, hm⟩
    · exact ih (lt_of_not_ge h)

private noncomputable def bigL : ℝ := bigVol + 64

private lemma bigL_pos : 0 < bigL := by
  unfold bigL
  linarith [bigVol_pos]

private lemma big_inv_sq (v : Vec3) :
    (∫⁻ x in bigBall, ENNReal.ofReal ((‖x - v‖⁻¹) ^ 2)) ≤ ENNReal.ofReal bigL := by
  classical
  let R : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let F : ℕ → Vec3 → ℝ≥0∞ := fun n =>
    (Metric.closedBall v (R n)).indicator
      (fun _ => ENNReal.ofReal (4 * (4 : ℝ) ^ n))
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_const.indicator measurableSet_closedBall
  have hpoint (x : Vec3) :
      ENNReal.ofReal ((‖x - v‖⁻¹) ^ 2) ≤ 1 + ∑' n, F n x := by
    by_cases hd : ‖x - v‖ = 0
    · simp [hd]
    have hp : 0 < ‖x - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    by_cases h1 : ‖x - v‖ ≤ 1
    · obtain ⟨n, hn, hn'⟩ := big_dyadic hp h1
      have hx : x ∈ Metric.closedBall v (R n) := by
        simpa [Metric.mem_closedBall, dist_eq_norm, R] using hn
      have hinv : ‖x - v‖⁻¹ ≤ 2 ^ (n + 1) := by
        have h := one_div_le_one_div_of_le
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1)) hn'.le
        simpa [one_div, inv_pow] using h
      have hsq : (‖x - v‖⁻¹) ^ 2 ≤ 4 * (4 : ℝ) ^ n := by
        calc
          _ ≤ ((2 : ℝ) ^ (n + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv 2
          _ = 4 * (4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm (n + 1) 2, pow_mul,
              show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ (4 : ℝ) n, mul_comm]
      calc
        _ ≤ F n x := by
          unfold F
          rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal hsq
        _ ≤ ∑' k, F k x := ENNReal.le_tsum (f := fun k => F k x) n
        _ ≤ 1 + ∑' k, F k x := le_add_self
    · have hinv : ‖x - v‖⁻¹ ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (le_of_not_ge h1)
      have hu : (‖x - v‖⁻¹) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (by positivity : 0 ≤ ‖x - v‖⁻¹) hinv 2
      exact (ENNReal.ofReal_le_ofReal hu).trans (by simp)
  have hint (n : ℕ) :
      (∫⁻ x in bigBall, F n x) ≤ ENNReal.ofReal (32 * (1 / 2 : ℝ) ^ n) := by
    calc
      _ ≤ ∫⁻ x, F n x := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (4 * (4 : ℝ) ^ n) * volume (Metric.closedBall v (R n)) := by
        unfold F
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ ≤ ENNReal.ofReal (4 * (4 : ℝ) ^ n) * ENNReal.ofReal (8 * (R n) ^ 3) :=
        mul_le_mul_right (big_cube_bound v (by unfold R; positivity)) _
      _ = ENNReal.ofReal (32 * (1 / 2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold R
        rw [← pow_mul, mul_comm n 3, pow_mul]
        have he : (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ 3) ^ n = (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
        linear_combination 32 * he
  have hsum : (∑' n : ℕ, ENNReal.ofReal (32 * (1 / 2 : ℝ) ^ n)) =
      ENNReal.ofReal 64 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 32),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  calc
    _ ≤ ∫⁻ x in bigBall, (1 + ∑' n, F n x) := lintegral_mono hpoint
    _ = volume bigBall + ∑' n, ∫⁻ x in bigBall, F n x := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul,
        lintegral_tsum (fun n => (hF n).aemeasurable)]
    _ ≤ volume bigBall + ∑' n : ℕ, ENNReal.ofReal (32 * (1 / 2 : ℝ) ^ n) :=
      add_le_add_right (ENNReal.tsum_le_tsum hint) _
    _ = ENNReal.ofReal bigL := by
      rw [hsum, ← bigVol_eq, ← ENNReal.ofReal_add bigVol_pos.le (by norm_num)]
      rfl

private noncomputable def bigKernel (v : Vec3) : Vec3 → ℝ :=
  bigBall.indicator (fun x => ‖x - v‖⁻¹)

private lemma bigKernel_meas (v : Vec3) : Measurable (bigKernel v) := by
  apply Measurable.indicator _ bigBall_meas
  fun_prop

private lemma bigKernel_nonneg (v x : Vec3) : 0 ≤ bigKernel v x := by
  unfold bigKernel
  by_cases hx : x ∈ bigBall
  · rw [indicator_of_mem hx]
    positivity
  · rw [indicator_of_notMem hx]

private lemma big_restrict {f : Vec3 → ℝ≥0∞} (hf : ∀ x ∉ bigBall, f x = 0) :
    (∫⁻ x, f x) = ∫⁻ x in bigBall, f x := by
  rw [← lintegral_indicator bigBall_meas]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ bigBall
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf x hx]

private lemma bigKernel_integral (v : Vec3) :
    (∫⁻ x, ENNReal.ofReal (bigKernel v x)) ≤ ENNReal.ofReal (bigVol + bigL) := by
  rw [big_restrict (by
    intro x hx
    simp [bigKernel, hx])]
  calc
    _ ≤ ∫⁻ x in bigBall, (1 + ENNReal.ofReal ((‖x - v‖⁻¹) ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem bigBall_meas] with x hx
      rw [bigKernel, indicator_of_mem hx, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (‖x - v‖⁻¹ - 1)]
    _ ≤ volume bigBall + ENNReal.ofReal bigL := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      exact add_le_add_right (big_inv_sq v) _
    _ = ENNReal.ofReal (bigVol + bigL) := by
      rw [← bigVol_eq, ENNReal.ofReal_add bigVol_pos.le bigL_pos.le]

private lemma bigKernel_inner (v x : Vec3) :
    (∫⁻ y, ENNReal.ofReal (bigKernel v x * bigKernel v y / ‖x - y‖)) ≤
      ENNReal.ofReal (bigKernel v x) * ENNReal.ofReal (bigL + bigL) := by
  rw [big_restrict (by
    intro y hy
    simp [bigKernel, hy])]
  calc
    _ ≤ ∫⁻ y in bigBall, ENNReal.ofReal (bigKernel v x) *
        (ENNReal.ofReal ((‖y - v‖⁻¹) ^ 2) + ENNReal.ofReal ((‖y - x‖⁻¹) ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem bigBall_meas] with y hy
      have hk : bigKernel v y = ‖y - v‖⁻¹ := indicator_of_mem hy _
      rw [hk, norm_sub_rev x y, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (bigKernel_nonneg v x), div_eq_mul_inv, mul_assoc]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (bigKernel_nonneg v x)
      nlinarith [sq_nonneg (‖y - v‖⁻¹ - ‖y - x‖⁻¹),
        sq_nonneg (‖y - v‖⁻¹), sq_nonneg (‖y - x‖⁻¹)]
    _ ≤ ENNReal.ofReal (bigKernel v x) * ENNReal.ofReal (bigL + bigL) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (by fun_prop), ENNReal.ofReal_add bigL_pos.le bigL_pos.le]
      exact mul_le_mul_right (add_le_add (big_inv_sq v) (big_inv_sq x)) _

private noncomputable def bigEnergy : ℝ :=
  1 / Real.pi * ((bigVol + bigL) * (bigL + bigL))

private lemma bigEnergy_pos : 0 < bigEnergy := by
  have h1 := bigVol_pos
  have h2 := bigL_pos
  unfold bigEnergy
  positivity

private lemma big_gain_energy (v : Vec3) :
    (∫⁻ z, gainT v (bigKernel v) z * gainT v (bigKernel v) z) ≤
      ENNReal.ofReal bigEnergy := by
  rw [lintegral_gainT_mul (bigKernel_meas v) (bigKernel_meas v)
    (bigKernel_nonneg v) (bigKernel_nonneg v)]
  have hv := bigVol_pos
  have hl := bigL_pos
  unfold bigEnergy
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (bigKernel v x) * ENNReal.ofReal (bigL + bigL) :=
      lintegral_mono (bigKernel_inner v)
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (bigKernel_integral v) _

private lemma big_section_meas {S : Vec3 → Set Sphere2}
    (hS : MeasurableSet {q : Vec3 × Sphere2 | q.2 ∈ S q.1}) :
    Measurable (fun w => sphereProb (S w)) := by
  classical
  let A := {q : Vec3 × Sphere2 | q.2 ∈ S q.1}
  let F : Vec3 × Sphere2 → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have he : (fun w => sphereProb (S w)) =
      fun w => ∫⁻ σ : Sphere2, F (w, σ) ∂sphereProb := by
    funext w
    have hw : MeasurableSet (S w) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    change sphereProb (S w) =
      ∫⁻ σ : Sphere2, (S w).indicator (fun _ => (1 : ℝ≥0∞)) σ ∂sphereProb
    rw [lintegral_indicator hw, setLIntegral_const, one_mul]
  rw [he]
  exact hF.lintegral_prod_right'

private lemma big_post_meas {g : Vec3 → ℝ} (hg : Measurable g) (s : ℝ) (v : Vec3) :
    Measurable (fun w => sphereProb {σ : Sphere2 |
      s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}) := by
  apply big_section_meas
  change MeasurableSet
    ({q : Vec3 × Sphere2 | s < g (vPost v q.1 q.2.1)} ∪
      {q : Vec3 × Sphere2 | s < g (wPost v q.1 q.2.1)})
  apply MeasurableSet.union
  · apply measurableSet_lt measurable_const
    apply hg.comp
    unfold vPost
    fun_prop
  · apply measurableSet_lt measurable_const
    apply hg.comp
    unfold wPost
    fun_prop

private lemma big_vpost_meas {g : Vec3 → ℝ} (hg : Measurable g) (s : ℝ) (v : Vec3) :
    Measurable (fun w => sphereProb {σ : Sphere2 | s < g (vPost v w σ.1)}) := by
  apply big_section_meas
  change MeasurableSet {q : Vec3 × Sphere2 | s < g (vPost v q.1 q.2.1)}
  apply measurableSet_lt measurable_const
  apply hg.comp
  unfold vPost
  fun_prop

private lemma big_gain_test (H : CitedInputs) {g : Vec3 → ℝ} (hg : Measurable g)
    (s : ℝ) (v : Vec3) :
    (∫⁻ w in bigBall, sphereProb {σ : Sphere2 | s < g (vPost v w σ.1)}) =
      ∫⁻ z, ({z | s < g z} : Set Vec3).indicator (fun _ => (1 : ℝ≥0∞)) z *
        gainT v (bigKernel v) z := by
  classical
  let E := {z | s < g z}
  let ζ : Vec3 → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg
  have hζ : Measurable ζ := measurable_const.indicator hE
  change _ = ∫⁻ z, ζ z * gainT v (bigKernel v) z
  rw [lintegral_mul_gainT H (bigKernel_meas v) (bigKernel_nonneg v) hζ,
    ← lintegral_indicator bigBall_meas]
  apply lintegral_congr_ae
  have hne : ∀ᵐ w : Vec3 ∂volume, w ≠ v := by
    simp [ae_iff]
  filter_upwards [hne] with w hw
  by_cases h : w ∈ bigBall
  · have hd : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
    have hk : ‖w - v‖ * bigKernel v w = 1 := by
      rw [bigKernel, indicator_of_mem h, mul_inv_cancel₀ hd]
    have hsym (σ : Sphere2) : vPost w v σ.1 = vPost v w σ.1 := by
      unfold vPost
      rw [add_comm w v, norm_sub_rev w v]
    have hm : MeasurableSet {σ : Sphere2 | s < g (vPost v w σ.1)} := by
      apply measurableSet_lt measurable_const
      apply hg.comp
      unfold vPost
      fun_prop
    rw [indicator_of_mem h]
    simp only [hk, ENNReal.ofReal_one, one_mul, hsym]
    change sphereProb {σ : Sphere2 | s < g (vPost v w σ.1)} =
      ∫⁻ σ : Sphere2, ({σ : Sphere2 | s < g (vPost v w σ.1)} : Set Sphere2).indicator
        (fun _ => (1 : ℝ≥0∞)) σ ∂sphereProb
    rw [lintegral_indicator hm, setLIntegral_const, one_mul]
  · rw [indicator_of_notMem h]
    simp [bigKernel, h]

private lemma big_test_point {s r : ℝ} (hs : 1 ≤ s) (hr : 0 < r)
    (hrs : 1 ≤ r ^ 2 * s) {a : ℝ} (ha : 0 ≤ a) (u : ℝ≥0∞) :
    (if s < a then 1 else 0 : ℝ≥0∞) * u ≤
      ENNReal.ofReal r * (u * u + ENNReal.ofReal a) := by
  split_ifs with h
  · rw [one_mul]
    by_cases hu : u = ⊤
    · have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
      simp [hu, hne]
    rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ha,
      ← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 ≤ u.toReal := ENNReal.toReal_nonneg
    have hra : 1 ≤ r ^ 2 * a :=
      hrs.trans (mul_le_mul_of_nonneg_left h.le (sq_nonneg _))
    by_cases ht : 1 ≤ r * u.toReal
    · have ht' := mul_le_mul_of_nonneg_right ht hx
      nlinarith [mul_nonneg hr.le ha]
    · have ht' : u.toReal ≤ r * a := by
        apply (mul_le_mul_iff_right₀ hr).mp
        nlinarith
      nlinarith [mul_nonneg hr.le (sq_nonneg u.toReal)]
  · simp

private lemma big_vpost_bound (H : CitedInputs) {g : Vec3 → ℝ} (hg : Measurable g)
    (h0 : ∀ v, 0 ≤ g v) (hm : dens g = 1) {s : ℝ} (hs : 1 ≤ s) (v : Vec3) :
    (∫⁻ w in bigBall, sphereProb {σ : Sphere2 | s < g (vPost v w σ.1)}) ≤
      ENNReal.ofReal ((bigEnergy + 1) * s ^ (-(1 / 3) : ℝ)) := by
  classical
  let r := s ^ (-(1 / 3) : ℝ)
  have hs0 : 0 < s := by linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hs0 _
  have hrs : 1 ≤ r ^ 2 * s := by
    unfold r
    rw [← Real.rpow_mul_natCast hs0.le, ← Real.rpow_add_one hs0.ne']
    apply Real.one_le_rpow hs
    norm_num
  rw [big_gain_test H hg s v]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal r *
        (gainT v (bigKernel v) z * gainT v (bigKernel v) z + ENNReal.ofReal (g z)) := by
      apply lintegral_mono
      intro z
      simpa only [Set.indicator, mem_setOf_eq] using
        big_test_point hs hr hrs (h0 z) (gainT v (bigKernel v) z)
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal bigEnergy + 1) := by
      have hgm : Measurable (fun z => ENNReal.ofReal (g z)) := hg.ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right _ hgm, big_mass h0 hm]
      exact mul_le_mul_right (add_le_add_left (big_gain_energy v) _) _
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add bigEnergy_pos.le (by norm_num),
        ← ENNReal.ofReal_mul hr.le, mul_comm]

private lemma big_wpost_reflect (v w : Vec3) (σ : Sphere2) :
    -(vPost (-v) (-w) σ.1) = wPost v w σ.1 := by
  unfold vPost wPost
  rw [show -v + -w = -(v + w) by abel,
    show -v - -w = -(v - w) by abel, norm_neg]
  simp only [smul_neg, sub_eq_add_neg]
  abel

private lemma big_neg_ball (f : Vec3 → ℝ≥0∞) :
    (∫⁻ w in bigBall, f (-w)) = ∫⁻ w in bigBall, f w := by
  classical
  have he : bigBall.indicator (fun w => f (-w)) =
      fun w => bigBall.indicator f (-w) := by
    funext w
    have h : -w ∈ bigBall ↔ w ∈ bigBall := by
      simp [bigBall, Metric.mem_closedBall]
    by_cases hw : w ∈ bigBall
    · rw [indicator_of_mem hw, indicator_of_mem (h.mpr hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt h.mp hw)]
  rw [← lintegral_indicator bigBall_meas, ← lintegral_indicator bigBall_meas, he]
  exact lintegral_neg_eq_self (bigBall.indicator f)

/-- For every `v`, and for `w` in the unit ball and `σ` on the sphere, both uniformly distributed, the probability of
`g(v') > s` or `g(w') > s` is at most `C s^{-1/3}`, if the mass of `g` is one. -/
theorem prob_large_after (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) → dens g = 1 → ∀ s > (0 : ℝ), ∀ v : Vec3,
      (∫⁻ w in Metric.closedBall (0 : Vec3) 1,
        sphereProb {σ : Sphere2 | s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}) ≤
          ENNReal.ofReal (C * s ^ (-(1 / 3) : ℝ)) := by
  classical
  let C := bigVol + 2 * (bigEnergy + 1)
  have hv := bigVol_pos
  have he := bigEnergy_pos
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C, hC, ?_⟩
  intro g hg h0 hm s hs v
  change (∫⁻ w in bigBall, sphereProb {σ : Sphere2 |
    s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}) ≤ _
  by_cases hs1 : 1 ≤ s
  · let G := fun x : Vec3 => g (-x)
    have hG : Measurable G := hg.comp measurable_neg
    have hG0 : ∀ x, 0 ≤ G x := fun x => h0 (-x)
    have hGm : dens G = 1 := by
      unfold dens G
      rw [integral_neg_eq_self]
      exact hm
    have hw :
        (∫⁻ w in bigBall, sphereProb {σ : Sphere2 | s < g (wPost v w σ.1)}) ≤
          ENNReal.ofReal ((bigEnergy + 1) * s ^ (-(1 / 3) : ℝ)) := by
      have h := big_vpost_bound H hG hG0 hGm hs1 (-v)
      rw [← big_neg_ball] at h
      simpa only [G, big_wpost_reflect] using h
    calc
      _ ≤ ∫⁻ w in bigBall,
          (sphereProb {σ : Sphere2 | s < g (vPost v w σ.1)} +
           sphereProb {σ : Sphere2 | s < g (wPost v w σ.1)}) := by
        apply lintegral_mono
        intro w
        change sphereProb
          ({σ : Sphere2 | s < g (vPost v w σ.1)} ∪
            {σ : Sphere2 | s < g (wPost v w σ.1)}) ≤ _
        exact measure_union_le _ _
      _ ≤ ENNReal.ofReal ((bigEnergy + 1) * s ^ (-(1 / 3) : ℝ)) +
          ENNReal.ofReal ((bigEnergy + 1) * s ^ (-(1 / 3) : ℝ)) := by
        rw [lintegral_add_left (big_vpost_meas hg s v)]
        exact add_le_add (big_vpost_bound H hg h0 hm hs1 v) hw
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        unfold C
        nlinarith [mul_nonneg hv.le
          (Real.rpow_nonneg hs.le (-(1 / 3) : ℝ))]
  · have hr : 1 ≤ s ^ (-(1 / 3) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (le_of_not_ge hs1) (by norm_num)
    calc
      _ ≤ ∫⁻ _w in bigBall, (1 : ℝ≥0∞) := by
        apply lintegral_mono
        intro w
        exact prob_le_one
      _ = ENNReal.ofReal bigVol := by
        rw [setLIntegral_const, one_mul, bigVol_eq]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hvc : bigVol ≤ C := by unfold C; linarith
        exact hvc.trans (le_mul_of_one_le_right (by linarith) hr)

private lemma big_natMax_lower :
    ∃ c > (0 : ℝ), ∀ w ∈ bigBall, 2 * c ≤ natMax w := by
  have hc : Continuous natMax := by
    unfold natMax maxwellian
    fun_prop
  have hcompact : IsCompact bigBall := isCompact_closedBall _ _
  have hne : bigBall.Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  have hp : 0 < natMax x := maxwellian_pos (by norm_num) natTemp_pos _ _
  refine ⟨natMax x / 2, by positivity, ?_⟩
  intro w hw
  have h : natMax x ≤ natMax w := hmin hw
  linarith

private lemma big_abs_diff_meas {g : Vec3 → ℝ} (hg : IsNormal g) :
    Measurable (fun v => |g v - natMax v|) := by
  simp_rw [← Real.norm_eq_abs]
  exact (hg.meas.sub isNormal_natMax.meas).norm

private lemma big_weight_integrable {g : Vec3 → ℝ} (hg : IsNormal g) :
    Integrable (fun v => ang v * |g v - natMax v|) volume := by
  have hi := hg.fin.integrable_ang_cube.add isNormal_natMax.fin.integrable_ang_cube
  apply hi.mono'
  · exact (big_ang_meas.mul (big_abs_diff_meas hg)).aestronglyMeasurable
  filter_upwards with v
  have ha := one_le_ang v
  have ha0 := (ang_pos v).le
  have h1 := hg.nonneg v
  have h2 := isNormal_natMax.nonneg v
  have hle : |g v - natMax v| ≤ g v + natMax v := by
    rw [abs_le]
    constructor <;> linarith
  have hp : ang v ≤ ang v ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (ang v)),
      sq_nonneg (ang v - 1)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha0, abs_abs]
  calc
    _ ≤ ang v ^ 3 * (g v + natMax v) := by
      gcongr
    _ = _ := by ring

private lemma big_close_lintegral {g : Vec3 → ℝ} (hg : IsNormal g) {κ : ℝ}
    (hκ : wInt 1 (fun v => g v - natMax v) ≤ κ) :
    (∫⁻ v, ENNReal.ofReal (ang v * |g v - natMax v|)) ≤ ENNReal.ofReal κ := by
  have h0 : ∀ v, 0 ≤ ang v * |g v - natMax v| :=
    fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (big_weight_integrable hg)
    (Eventually.of_forall h0)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [wInt, Real.rpow_one] using hκ

private lemma big_speed {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {v w : Vec3} (hw : w ∈ bigBall) (hd : r ≤ ‖v - w‖) :
    r / 3 * ang v ≤ ‖v - w‖ := by
  have hw1 : ‖w‖ ≤ 1 := by
    simpa [bigBall, Metric.mem_closedBall] using hw
  have ht : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
    simpa using norm_add_le (v - w) w
  have h : ang v ≤ ‖v - w‖ + 2 := by
    linarith [big_ang_le v]
  have h' := mul_le_mul_of_nonneg_left h hr.le
  nlinarith [mul_le_mul_of_nonneg_right hr1 (norm_nonneg (v - w))]

private lemma big_entropy_point {c s G W b : ℝ}
    (hc : 0 < c) (hG : 2 ≤ G) (hW : c ≤ W) (hb : 0 ≤ b) (hb' : b ≤ s ^ 2)
    (hl : 2 * s ^ 2 / c ≤ Real.log G) :
    ENNReal.ofReal (c / 2 * (G * Real.log G)) ≤ relDensityENN (G * W) b := by
  have hG0 : 0 < G := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hl0 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have hls : 2 * s ^ 2 ≤ Real.log G * c := (div_le_iff₀ hc).mp hl
  refine le_trans ?_ (relDensityENN_young (mul_nonneg hG0.le hW0) hb (Real.log G))
  rw [Real.exp_log hG0]
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left hW (mul_nonneg hG0.le hl0)
  have h2 := mul_le_mul_of_nonneg_left hls hG0.le
  have h3 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ G - 1 by linarith)
  nlinarith [sq_nonneg s]

private lemma big_choose_threshold {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ s > (0 : ℝ), C * s ^ (-(1 / 3) : ℝ) ≤ ε := by
  refine ⟨Real.exp (3 * Real.log (C / ε)), Real.exp_pos _, ?_⟩
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show 3 * Real.log (C / ε) * (-(1 / 3) : ℝ) = -Real.log (C / ε) by ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  exact le_rfl

private noncomputable def bigDiss (g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

private noncomputable def bigBad (g : Vec3 → ℝ) (s : ℝ) (v w : Vec3) : ℝ≥0∞ :=
  sphereProb {σ : Sphere2 | s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}

private lemma big_sphere_lower {g : Vec3 → ℝ} (hg : IsNormal g)
    {s c r : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : 0 < r)
    {v w : Vec3} (hG : 2 ≤ g v) (hl : 2 * s ^ 2 / c ≤ Real.log (g v))
    (hw : c ≤ g w) (hd : r / 3 * ang v ≤ ‖v - w‖) :
    let D := ENNReal.ofReal (r / 3 * (c / 2) * (ang v * (g v * Real.log (g v))))
    D ≤ bigBad g s v w * D + bigDiss g v w := by
  classical
  let D := ENNReal.ofReal (r / 3 * (c / 2) * (ang v * (g v * Real.log (g v))))
  let S := {σ : Sphere2 | s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}
  have hS : MeasurableSet S := by
    change MeasurableSet
      ({σ : Sphere2 | s < g (vPost v w σ.1)} ∪
        {σ : Sphere2 | s < g (wPost v w σ.1)})
    apply MeasurableSet.union
    · apply measurableSet_lt measurable_const
      apply hg.meas.comp
      unfold vPost
      fun_prop
    · apply measurableSet_lt measurable_const
      apply hg.meas.comp
      unfold wPost
      fun_prop
  have hlog : 0 ≤ Real.log (g v) := Real.log_nonneg (by linarith)
  have hgv := hg.nonneg v
  have ha := ang_pos v
  have hpoint (σ : Sphere2) :
      D ≤ S.indicator (fun _ => D) σ +
        ENNReal.ofReal ‖v - w‖ *
          relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) := by
    by_cases hσ : σ ∈ S
    · rw [indicator_of_mem hσ]
      exact le_self_add
    rw [indicator_of_notMem hσ, zero_add]
    have hσ' : g (vPost v w σ.1) ≤ s ∧ g (wPost v w σ.1) ≤ s := by
      simpa only [S, mem_setOf_eq, not_or, not_lt] using hσ
    have hp := hg.nonneg (vPost v w σ.1)
    have hq := hg.nonneg (wPost v w σ.1)
    have hprod : g (vPost v w σ.1) * g (wPost v w σ.1) ≤ s ^ 2 := by
      rw [sq]
      exact mul_le_mul hσ'.1 hσ'.2 hq hs.le
    have he := big_entropy_point hc hG hw (mul_nonneg hp hq) hprod hl
    calc
      D = ENNReal.ofReal (r / 3 * ang v) *
          ENNReal.ofReal (c / 2 * (g v * Real.log (g v))) := by
        unfold D
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hd) he
  change D ≤ sphereProb S * D + bigDiss g v w
  calc
    D = ∫⁻ _σ : Sphere2, D ∂sphereProb := by simp
    _ ≤ ∫⁻ σ : Sphere2, S.indicator (fun _ => D) σ +
        ENNReal.ofReal ‖v - w‖ *
          relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1))
          ∂sphereProb := lintegral_mono hpoint
    _ = sphereProb S * D + bigDiss g v w := by
      rw [lintegral_add_left (measurable_const.indicator hS),
        lintegral_indicator hS, setLIntegral_const, mul_comm D]
      rfl

private lemma big_exception_bound {g : Vec3 → ℝ} (hg : IsNormal g)
    {s c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hrv : 8 * r ^ 3 ≤ bigVol / 8)
    (hclose : wInt 1 (fun v => g v - natMax v) ≤ c * (bigVol / 8))
    (v : Vec3)
    (hpost : (∫⁻ w in bigBall, bigBad g s v w) ≤ ENNReal.ofReal (bigVol / 8)) :
    ∃ b : Vec3 → ℝ≥0∞, Measurable b ∧
      (∫⁻ w in bigBall, b w) ≤ ENNReal.ofReal (bigVol / 2) ∧
      ∀ w ∈ bigBall, bigBad g s v w ≤ b w ∧
        (‖v - w‖ < r → 1 ≤ b w) ∧
        (c ≤ |g w - natMax w| → 1 ≤ b w) := by
  classical
  let b₁ : Vec3 → ℝ≥0∞ := fun w =>
    ENNReal.ofReal c⁻¹ * ENNReal.ofReal (ang w * |g w - natMax w|)
  let b₂ : Vec3 → ℝ≥0∞ :=
    (Metric.closedBall v r).indicator (fun _ => 1)
  have hb₁ : Measurable b₁ :=
    measurable_const.mul
      (big_ang_meas.mul (big_abs_diff_meas hg)).ennreal_ofReal
  have hb₂ : Measurable b₂ := measurable_const.indicator measurableSet_closedBall
  have hb₃ : Measurable (bigBad g s v) := big_post_meas hg.meas s v
  have h₁ : (∫⁻ w in bigBall, b₁ w) ≤ ENNReal.ofReal (bigVol / 8) := by
    calc
      _ ≤ ∫⁻ w, b₁ w := lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * (bigVol / 8)) := by
        unfold b₁
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (big_close_lintegral hg hclose) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hc.ne']
  have h₂ : (∫⁻ w in bigBall, b₂ w) ≤ ENNReal.ofReal (bigVol / 8) := by
    calc
      _ ≤ ∫⁻ w, b₂ w := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = volume (Metric.closedBall v r) := by
        unfold b₂
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
      _ ≤ _ := (big_cube_bound v hr.le).trans (ENNReal.ofReal_le_ofReal hrv)
  refine ⟨fun w => b₁ w + b₂ w + bigBad g s v w,
    (hb₁.add hb₂).add hb₃, ?_, ?_⟩
  · have hb₁₂ : Measurable (fun w => b₁ w + b₂ w) := hb₁.add hb₂
    change (∫⁻ w in bigBall, b₁ w + b₂ w + bigBad g s v w) ≤ _
    rw [lintegral_add_left hb₁₂, lintegral_add_left hb₁]
    refine (add_le_add (add_le_add h₁ h₂) hpost).trans ?_
    have hv := bigVol_pos
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro w hw
    refine ⟨le_add_self, ?_, ?_⟩
    · intro hd
      have hmem : w ∈ Metric.closedBall v r := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hd.le
      have he : b₂ w = 1 := indicator_of_mem hmem _
      change 1 ≤ b₁ w + b₂ w + bigBad g s v w
      rw [he]
      exact le_trans le_add_self le_self_add
    · intro hd
      have hle : c ≤ ang w * |g w - natMax w| :=
        hd.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_ang w))
      have hb : 1 ≤ b₁ w := by
        unfold b₁
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        calc
          (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
      exact hb.trans (le_trans le_self_add le_self_add)

private lemma big_absorb (x y : ℝ≥0∞) (hx : x ≠ ⊤)
    (h : x + x ≤ x + y) : x ≤ y := by
  by_cases hy : y = ⊤
  · simp [hy]
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩) h
  rw [ENNReal.toReal_add hx hx, ENNReal.toReal_add hx hy] at h'
  rw [← ENNReal.toReal_le_toReal hx hy]
  linarith

private lemma big_velocity_lower {g : Vec3 → ℝ} (hg : IsNormal g)
    {s c r : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrv : 8 * r ^ 3 ≤ bigVol / 8) (hM : ∀ w ∈ bigBall, 2 * c ≤ natMax w)
    (hclose : wInt 1 (fun w => g w - natMax w) ≤ c * (bigVol / 8))
    (v : Vec3) (hG : 2 ≤ g v) (hl : 2 * s ^ 2 / c ≤ Real.log (g v))
    (hpost : (∫⁻ w in bigBall, bigBad g s v w) ≤ ENNReal.ofReal (bigVol / 8)) :
    ENNReal.ofReal (bigVol / 2 * (r / 3 * (c / 2))) *
      ENNReal.ofReal (ang v * (g v * Real.log (g v))) ≤
        ∫⁻ w, bigDiss g v w := by
  obtain ⟨b, hb, hbi, hbp⟩ :=
    big_exception_bound hg hc hr hrv hclose v hpost
  let D := ENNReal.ofReal (r / 3 * (c / 2) * (ang v * (g v * Real.log (g v))))
  have hD : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : ∀ w ∈ bigBall, D ≤ b w * D + bigDiss g v w := by
    intro w hw
    obtain ⟨hb0, hb1, hb2⟩ := hbp w hw
    by_cases hbw : 1 ≤ b w
    · have h : D ≤ b w * D := by
        simpa using mul_le_mul_left hbw D
      exact h.trans le_self_add
    have hd : r ≤ ‖v - w‖ := le_of_not_gt (fun h => hbw (hb1 h))
    have hdiff : |g w - natMax w| < c := lt_of_not_ge (fun h => hbw (hb2 h))
    have hgw : c ≤ g w := by
      have h := hM w hw
      rw [abs_lt] at hdiff
      linarith
    have h := big_sphere_lower hg hs hc hr hG hl hgw (big_speed hr hr1 hw hd)
    exact h.trans (add_le_add_left (mul_le_mul_left hb0 D) _)
  have hv := bigVol_pos
  have hi : ENNReal.ofReal bigVol * D ≤
      ENNReal.ofReal (bigVol / 2) * D + ∫⁻ w, bigDiss g v w := by
    calc
      _ = ∫⁻ _w in bigBall, D := by
        rw [setLIntegral_const, bigVol_eq, mul_comm]
      _ ≤ ∫⁻ w in bigBall, b w * D + bigDiss g v w := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem bigBall_meas] with w hw
        exact hp w hw
      _ ≤ _ := by
        have hbD : Measurable (fun w => b w * D) := hb.mul measurable_const
        rw [lintegral_add_left hbD, lintegral_mul_const' _ _ hD]
        exact add_le_add (mul_le_mul_left hbi D)
          (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hhalf : ENNReal.ofReal bigVol =
      ENNReal.ofReal (bigVol / 2) + ENNReal.ofReal (bigVol / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hhalf, add_mul] at hi
  have hlow := big_absorb _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD) hi
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  exact hlow

/-- **Lemma 7.5**, the first claim: `∫_{g ≥ A₁} ⟨v⟩ g log g dv ≤ C 𝔇(g)` for all normal `g` with `𝔇(g) ≤ δ₀`. -/
theorem large_values (H : CitedInputs) :
    ∃ δ₀ > (0 : ℝ), ∃ A₁ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ₀ →
      (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal C * entProd g := by
  obtain ⟨c, hc, hM⟩ := big_natMax_lower
  have hv := bigVol_pos
  let r := min 1 (bigVol / 64)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrv : 8 * r ^ 3 ≤ bigVol / 8 := by
    have h2 : r ^ 2 ≤ 1 := by nlinarith
    have h3 : r ^ 3 ≤ r := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
    have h4 : r ≤ bigVol / 64 := min_le_right _ _
    linarith
  obtain ⟨C₀, hC₀, hp⟩ := prob_large_after H
  obtain ⟨s, hs, hsp⟩ := big_choose_threshold (show 0 < C₀ by linarith)
    (show 0 < bigVol / 8 by positivity)
  obtain ⟨δ, hδ, hclose⟩ := close_natMax H
    (show 0 < c * (bigVol / 8) by positivity)
  let A := max 2 (Real.exp (2 * s ^ 2 / c))
  let q := bigVol / 2 * (r / 3 * (c / 2))
  have hq : 0 < q := by unfold q; positivity
  refine ⟨δ, hδ, A, le_max_left _ _, max 1 (2 / q), le_max_left _ _, ?_⟩
  intro g hg hd
  let I := ∫⁻ v in {v | A ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))
  have hcl := hclose g hg hd
  have hbound : ENNReal.ofReal q * I ≤ ∫⁻ v, ∫⁻ w, bigDiss g v w := by
    unfold I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hAmeas : MeasurableSet {v | A ≤ g v} :=
      measurableSet_le measurable_const hg.meas
    refine le_trans ?_ (lintegral_mono'
      (Measure.restrict_le_self (s := {v | A ≤ g v})) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hAmeas] with v hvA
    have hv' : A ≤ g v := hvA
    have hG : 2 ≤ g v := le_trans (le_max_left _ _) hv'
    have he : Real.exp (2 * s ^ 2 / c) ≤ g v := le_trans (le_max_right _ _) hv'
    have hl : 2 * s ^ 2 / c ≤ Real.log (g v) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr he
    have hpost : (∫⁻ w in bigBall, bigBad g s v w) ≤ ENNReal.ofReal (bigVol / 8) :=
      (hp g hg.meas hg.nonneg hg.mass s hs v).trans (ENNReal.ofReal_le_ofReal hsp)
    exact big_velocity_lower hg hs hc hr hr1 hrv hM hcl v hG hl hpost
  have he : entProd g = (1 / 2 : ℝ≥0∞) * ∫⁻ v, ∫⁻ w, bigDiss g v w :=
    entProd_eq_half hg.meas hg.nonneg
  have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hI : I ≤ ENNReal.ofReal (2 / q) * entProd g := by
    rw [he, ← hh, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    calc
      I = ENNReal.ofReal (2 / q * (1 / 2)) * (ENNReal.ofReal q * I) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h : 2 / q * (1 / 2) * q = 1 := by field_simp
        rw [h, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right hbound _
  exact hI.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

private lemma big_log_bracket {v : Vec3} (hv : 2 ≤ ‖v‖) :
    ang v ≤ 2 * ‖v‖ ∧ Real.log (ang v) ≤ 2 * Real.log ‖v‖ ∧
      1 / 2 ≤ Real.log ‖v‖ := by
  have hn : 0 < ‖v‖ := by linarith
  have h1 : ang v ≤ 2 * ‖v‖ := by linarith [big_ang_le v]
  have h2 : ang v ≤ ‖v‖ ^ 2 := by nlinarith
  have h3 := Real.log_le_log (ang_pos v) h2
  rw [Real.log_pow] at h3
  have h4 := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 2 by norm_num)
  have h5 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hv
  refine ⟨h1, ?_, ?_⟩
  · norm_num at h3
    exact h3
  · linarith

private lemma big_negative_log {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (N : ℕ) :
    -(a * Real.log a) ≤ ((N : ℝ) + 5) * a * Real.log x +
      x ^ (-((N : ℝ) + 5)) := by
  let m := x ^ (-((N : ℝ) + 5))
  have hm : 0 < m := Real.rpow_pos_of_pos hx _
  by_cases h : a = 0
  · simp only [h, zero_mul, mul_zero, neg_zero, zero_add]
    exact hm.le
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have hy := relEntropy_integrand_nonneg ha hm
  rw [Real.log_div ha'.ne' hm.ne'] at hy
  have hlog : Real.log m = -((N : ℝ) + 5) * Real.log x :=
    Real.log_rpow hx _
  rw [hlog] at hy
  change -(a * Real.log a) ≤ ((N : ℝ) + 5) * a * Real.log x + m
  nlinarith

private lemma big_power_tail {x K : ℝ} (hK : 0 < K) (hx : K ≤ x) (N : ℕ) :
    x * x ^ (-((N : ℝ) + 5)) ≤ (K ^ N)⁻¹ * x ^ (-(4 : ℝ)) := by
  have hx0 : 0 < x := hK.trans_le hx
  have hp : (x ^ N)⁻¹ ≤ (K ^ N)⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (show 0 < K ^ N by positivity)
        (pow_le_pow_left₀ hK.le hx N)
  calc
    _ = (x ^ N)⁻¹ * x ^ (-(4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0,
        mul_comm x _, ← Real.rpow_add_one hx0.ne']
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx0.le _)

private noncomputable def bigTailCoeff (A : ℝ) (N : ℕ) : ℝ :=
  4 * (((N : ℝ) + 6) + Real.log A)

private lemma bigTailCoeff_pos {A : ℝ} (hA : 2 ≤ A) (N : ℕ) :
    0 < bigTailCoeff A N := by
  have hl := Real.log_nonneg (show 1 ≤ A by linarith)
  unfold bigTailCoeff
  positivity

private lemma big_tail_point_real {A K : ℝ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (N : ℕ) {v : Vec3} (hv : K ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    ang v * a * (Real.log (ang v) + |Real.log a|) ≤
      (if A ≤ a then ang v * (a * Real.log a) else 0) +
        bigTailCoeff A N * (‖v‖ * Real.log ‖v‖ * a) +
        (K ^ N)⁻¹ * ang v ^ (-(4 : ℝ)) := by
  obtain ⟨hx, hl, hlog⟩ := big_log_bracket (hK.trans hv)
  have hn : 0 < ‖v‖ := by linarith
  have hx0 := ang_pos v
  have hl0 : 0 ≤ Real.log (ang v) := Real.log_nonneg (one_le_ang v)
  have hlog0 : 0 ≤ Real.log ‖v‖ := by linarith
  have hLA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hbase : ang v * a * Real.log (ang v) ≤ 4 * (‖v‖ * Real.log ‖v‖ * a) := by
    calc
      _ ≤ (2 * ‖v‖) * a * (2 * Real.log ‖v‖) := by gcongr
      _ = _ := by ring
  have hflux : 0 ≤ ‖v‖ * Real.log ‖v‖ * a := by positivity
  have hK0 : 0 < K := by linarith
  have hrem : 0 ≤ (K ^ N)⁻¹ * ang v ^ (-(4 : ℝ)) := by positivity
  have hc4 : 4 ≤ bigTailCoeff A N := by
    unfold bigTailCoeff
    linarith
  by_cases hbig : A ≤ a
  · rw [if_pos hbig, abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ a))]
    have hc := mul_le_mul_of_nonneg_right hc4 hflux
    linarith
  rw [if_neg hbig, zero_add]
  by_cases hpos : 1 ≤ a
  · have ha0 : 0 < a := by linarith
    have hla : Real.log a ≤ Real.log A := Real.log_le_log ha0 (le_of_not_ge hbig)
    rw [abs_of_nonneg (Real.log_nonneg hpos)]
    have hlea : Real.log a ≤ 2 * Real.log A * Real.log ‖v‖ := by
      have hmul := mul_le_mul_of_nonneg_left hlog hLA
      linarith
    have hterm : ang v * a * Real.log a ≤
        4 * Real.log A * (‖v‖ * Real.log ‖v‖ * a) := by
      calc
        _ ≤ (2 * ‖v‖) * a * (2 * Real.log A * Real.log ‖v‖) := by
          have hla0 := Real.log_nonneg hpos
          gcongr
        _ = _ := by ring
    have hc : 4 + 4 * Real.log A ≤ bigTailCoeff A N := by
      unfold bigTailCoeff
      linarith
    have hc' := mul_le_mul_of_nonneg_right hc hflux
    linarith
  · have hla : Real.log a ≤ 0 := Real.log_nonpos ha (le_of_not_ge hpos)
    rw [abs_of_nonpos hla]
    have hneg := big_negative_log ha hx0 N
    have hneg' := mul_le_mul_of_nonneg_left hneg hx0.le
    have hpow := big_power_tail hK0 (hv.trans (norm_le_ang v)) N
    have hcoeff : 4 * ((N : ℝ) + 6) ≤ bigTailCoeff A N := by
      unfold bigTailCoeff
      linarith
    have hc := mul_le_mul_of_nonneg_right hcoeff hflux
    have hscaled := mul_le_mul_of_nonneg_left hbase
      (show 0 ≤ (N : ℝ) + 6 by positivity)
    linarith

private noncomputable def bigLargePart (A : ℝ) (g : Vec3 → ℝ) : Vec3 → ℝ≥0∞ :=
  {v | A ≤ g v}.indicator (fun v => ENNReal.ofReal (ang v * (g v * Real.log (g v))))

private lemma big_large_meas {g : Vec3 → ℝ} (hg : Measurable g) (A : ℝ) :
    Measurable (bigLargePart A g) := by
  have hE : MeasurableSet {v | A ≤ g v} := measurableSet_le measurable_const hg
  unfold bigLargePart
  apply Measurable.indicator _ hE
  exact (big_ang_meas.mul (hg.mul hg.log)).ennreal_ofReal

private lemma big_tail_point {A K : ℝ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (N : ℕ) {g : Vec3 → ℝ} (hg : IsNormal g) {v : Vec3} (hv : K ≤ ‖v‖) :
    ENNReal.ofReal (ang v * g v * (Real.log (ang v) + |Real.log (g v)|)) ≤
      bigLargePart A g v +
        ENNReal.ofReal (bigTailCoeff A N) * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) +
        ENNReal.ofReal (K ^ N)⁻¹ * ENNReal.ofReal (ang v ^ (-(4 : ℝ))) := by
  classical
  have h := ENNReal.ofReal_le_ofReal
    (big_tail_point_real hA hK N hv (hg.nonneg v))
  have hc := bigTailCoeff_pos hA N
  have hK0 : 0 < K := by linarith
  have hpart :
      ENNReal.ofReal (if A ≤ g v then ang v * (g v * Real.log (g v)) else 0) =
        bigLargePart A g v := by
    by_cases hv' : A ≤ g v <;> simp [bigLargePart, hv']
  refine h.trans ?_
  rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity), ← hpart]
  refine le_trans ENNReal.ofReal_add_le ?_
  exact add_le_add ENNReal.ofReal_add_le le_rfl

private noncomputable def bigTailIntegral : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(4 : ℝ)))

private lemma bigTailIntegral_finite : bigTailIntegral ≠ ⊤ :=
  (lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 4)).ne

private lemma big_tail_integral {A K : ℝ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (N : ℕ) {g : Vec3 → ℝ} (hg : IsNormal g) :
    (∫⁻ v in {v : Vec3 | K ≤ ‖v‖},
      ENNReal.ofReal (ang v * g v * (Real.log (ang v) + |Real.log (g v)|))) ≤
    (∫⁻ v in {v | A ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) +
    ENNReal.ofReal (bigTailCoeff A N) *
      (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) +
    ENNReal.ofReal (K ^ N)⁻¹ * bigTailIntegral := by
  let S := {v : Vec3 | K ≤ ‖v‖}
  have hn : Measurable (fun v : Vec3 => ‖v‖) := continuous_norm.measurable
  have hS : MeasurableSet S := measurableSet_le measurable_const hn
  have hL := big_large_meas hg.meas A
  have hF : Measurable (fun v : Vec3 =>
      ENNReal.ofReal (bigTailCoeff A N) * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) :=
    measurable_const.mul ((hn.mul hn.log).mul hg.meas).ennreal_ofReal
  have hLF : Measurable (fun v : Vec3 => bigLargePart A g v +
      ENNReal.ofReal (bigTailCoeff A N) * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) :=
    hL.add hF
  calc
    _ ≤ ∫⁻ v in S, bigLargePart A g v +
          ENNReal.ofReal (bigTailCoeff A N) * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) +
          ENNReal.ofReal (K ^ N)⁻¹ * ENNReal.ofReal (ang v ^ (-(4 : ℝ))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with v hv
      exact big_tail_point hA hK N hg hv
    _ ≤ _ := by
      rw [lintegral_add_left hLF, lintegral_add_left hL,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply add_le_add
      · apply add_le_add
        · have hE : MeasurableSet {v | A ≤ g v} :=
            measurableSet_le measurable_const hg.meas
          calc
            _ ≤ ∫⁻ v, bigLargePart A g v :=
              lintegral_mono' Measure.restrict_le_self le_rfl
            _ = _ := by
              unfold bigLargePart
              rw [lintegral_indicator hE]
        · exact le_rfl
      · exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

private lemma big_tail_algebra {C B F D K : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hK : 0 ≤ K) (P : ℝ≥0∞) :
    ENNReal.ofReal C * P +
      ENNReal.ofReal B * (ENNReal.ofReal F * P + ENNReal.ofReal (D * K)) +
      ENNReal.ofReal K * bigTailIntegral ≤
    ENNReal.ofReal (max 1 (max (C + B * F) (B * D + bigTailIntegral.toReal))) *
      (P + ENNReal.ofReal K) := by
  let T := max 1 (max (C + B * F) (B * D + bigTailIntegral.toReal))
  have h₁ : C + B * F ≤ T :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : B * D + bigTailIntegral.toReal ≤ T :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hI : ENNReal.ofReal bigTailIntegral.toReal = bigTailIntegral :=
    ENNReal.ofReal_toReal bigTailIntegral_finite
  calc
    _ = ENNReal.ofReal (C + B * F) * P +
        ENNReal.ofReal (B * D + bigTailIntegral.toReal) * ENNReal.ofReal K := by
      rw [ENNReal.ofReal_add hC (mul_nonneg hB hF),
        ENNReal.ofReal_add (mul_nonneg hB hD) ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hD, hI]
      ring
    _ ≤ ENNReal.ofReal T * P + ENNReal.ofReal T * ENNReal.ofReal K :=
      add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)
    _ = _ := by rw [← mul_add]

/-- **Lemma 7.5.** There are `δ₀ > 0` and `A₁ ≥ 2` such that for all normal `g` with `𝔇(g) ≤ δ₀` the entropy production bounds the
entropy of the large values and, up to `C_N K^{-N}`, the one of the fast particles. The constants are absolute, and `C_N`
depends only on `N`. -/
theorem large_and_fast (H : CitedInputs) :
    ∃ δ₀ > (0 : ℝ), ∃ A₁ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ),
      (∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ₀ →
        (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal C * entProd g) ∧
      ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ₀ → ∀ K ≥ (2 : ℝ),
        (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (ang v * g v * (Real.log (ang v) + |Real.log (g v)|))) ≤
          ENNReal.ofReal CN * (entProd g + ENNReal.ofReal (K ^ N)⁻¹) := by
  obtain ⟨δ₀, hδ₀, A₁, hA₁, C, hC, hlarge⟩ := large_values H
  obtain ⟨F, hF, hfast⟩ := fast_particles
  refine ⟨δ₀, hδ₀, A₁, hA₁, C, hC, hlarge, ?_⟩
  intro N
  obtain ⟨D, hD, htail⟩ := hfast N
  let B := bigTailCoeff A₁ N
  have hB : 0 < B := bigTailCoeff_pos hA₁ N
  refine ⟨max 1 (max (C + B * F) (B * D + bigTailIntegral.toReal)),
    le_max_left _ _, ?_⟩
  intro g hg hd K hK
  have hK0 : 0 < K := by linarith
  refine (big_tail_integral hA₁ hK N hg).trans ?_
  refine le_trans ?_ (big_tail_algebra (show 0 ≤ C by linarith) hB.le
    (show 0 ≤ F by linarith) (show 0 ≤ D by linarith)
    (show 0 ≤ (K ^ N)⁻¹ by positivity) (entProd g))
  exact add_le_add (add_le_add (hlarge g hg hd)
    (mul_le_mul_right (htail g hg K hK) _)) le_rfl

end GasFollowsEuler
