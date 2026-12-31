-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoSpike

public import GasFollowsEuler.Steps.Close

import Mathlib.Tactic

@[expose] public section

/-!
# Little entropy production (Lemma 7.4)

A normal function with little entropy production is close to the Maxwellian `M^♮`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 1000000

private lemma tc_unit_bound {g : Vec3 → ℝ} (hg : Integrable g)
    (U : Vec3)
    (hs : ∀ r < (1 : ℝ), (∫ v in Metric.closedBall U r, g v) ≤ 3 / 4) :
    (∫ v in Metric.closedBall U 1, g v) ≤ 3 / 4 := by
  classical
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n < 1 := by
    dsimp [r]
    exact sub_lt_self _ (by positivity)
  have hrl : Tendsto r atTop (𝓝 1) := by
    simpa [r] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hsph : ∀ᵐ v : Vec3 ∂volume, dist v U ≠ 1 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.addHaar_sphere volume U 1
  have hlim :
      Tendsto
        (fun n => ∫ v, (Metric.closedBall U (r n)).indicator g v)
        atTop (𝓝 (∫ v, (Metric.closedBall U 1).indicator g v)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => ‖g v‖)
    · intro n
      exact (hg.indicator measurableSet_closedBall).aestronglyMeasurable
    · exact hg.norm
    · intro n
      filter_upwards with v
      by_cases hv : v ∈ Metric.closedBall U (r n)
      · simp [hv]
      · simp [hv]
    · filter_upwards [hsph] with v hv
      rcases lt_or_gt_of_ne hv with hv' | hv'
      · have hmem : v ∈ Metric.closedBall U 1 :=
          Metric.mem_closedBall.mpr hv'.le
        apply tendsto_const_nhds.congr'
        filter_upwards [hrl.eventually (lt_mem_nhds hv')] with n hn
        have hn' : v ∈ Metric.closedBall U (r n) :=
          Metric.mem_closedBall.mpr (le_of_lt hn)
        simp [hmem, hn']
      · have hmem : v ∉ Metric.closedBall U 1 :=
          fun h => hv'.not_ge (Metric.mem_closedBall.mp h)
        apply tendsto_const_nhds.congr'
        filter_upwards with n
        have hn' : v ∉ Metric.closedBall U (r n) :=
          fun h => hv'.not_ge ((Metric.mem_closedBall.mp h).trans (hr n).le)
        simp [hmem, hn']
  simp only [integral_indicator measurableSet_closedBall] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hs (r n) (hr n))

private lemma tc_ball_difference_nonempty {U : Vec3} (hU : U ≠ 0) :
    (Metric.ball U 1 ∩ (Metric.closedBall (0 : Vec3) 1)ᶜ).Nonempty := by
  have hu : 0 < ‖U‖ := norm_pos_iff.mpr hU
  let t := 1 - min (‖U‖ / 2) (1 / 2 : ℝ)
  have ht : 0 < t := by
    dsimp [t]
    linarith [min_le_right (‖U‖ / 2) (1 / 2 : ℝ)]
  have ht' : t < 1 := by
    dsimp [t]
    exact sub_lt_self _ (lt_min (by positivity) (by norm_num))
  have htu : 1 < ‖U‖ + t := by
    dsimp [t]
    linarith [min_le_left (‖U‖ / 2) (1 / 2 : ℝ)]
  let x := (1 + t / ‖U‖) • U
  have hx : x - U = (t / ‖U‖) • U := by
    dsimp [x]
    rw [add_smul, one_smul, add_sub_cancel_left]
  have hx' : ‖x‖ = ‖U‖ + t := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      add_mul, one_mul, div_mul_cancel₀ _ hu.ne']
  refine ⟨x, Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm, hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hu.ne']
    exact ht'
  · intro h
    have hx0 := Metric.mem_closedBall.mp h
    rw [dist_zero_right, hx'] at hx0
    exact htu.not_ge hx0

private lemma tc_center_strict {θ : ℝ} (hθ : 0 < θ) {U : Vec3}
    (hU : U ≠ 0) (hi : Integrable (maxwellian 1 U θ)) :
    (∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 U θ v) <
      ∫ v in Metric.closedBall U 1, maxwellian 1 U θ v := by
  classical
  let M := maxwellian 1 U θ
  let c := (1 : ℝ) * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) *
    Real.exp (-1 / (2 * θ))
  let B := fun x : Vec3 => Metric.closedBall x 1
  let F := fun x : Vec3 => fun v : Vec3 =>
    (B x).indicator M v - (B x).indicator (fun _ => c) v
  have hB (x : Vec3) : MeasurableSet (B x) := measurableSet_closedBall
  have hMi (x : Vec3) : Integrable ((B x).indicator M) :=
    hi.indicator (hB x)
  have hci (x : Vec3) : Integrable ((B x).indicator (fun _ => c)) := by
    apply IntegrableOn.integrable_indicator
    · haveI : IsFiniteMeasure ((volume : Measure Vec3).restrict (B x)) := by
        constructor
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall x 1).measure_lt_top
      exact integrable_const c
    · exact hB x
  have hFi (x : Vec3) : Integrable (F x) := (hMi x).sub (hci x)
  have hF (x v : Vec3) :
      F x v = if dist v x ≤ 1 then M v - c else 0 := by
    by_cases hv : dist v x ≤ 1 <;>
      simp [F, B, Set.indicator, Metric.mem_closedBall, hv]
  have hge (v : Vec3) (hv : dist v U ≤ 1) : c ≤ M v := by
    rw [dist_eq_norm] at hv
    dsimp [M, maxwellian, c]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * θ)).mpr
    nlinarith [norm_nonneg (v - U)]
  have hgt (v : Vec3) (hv : dist v U < 1) : c < M v := by
    rw [dist_eq_norm] at hv
    dsimp [M, maxwellian, c]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply Real.exp_lt_exp.mpr
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * θ)).mpr
    nlinarith [norm_nonneg (v - U)]
  have hle (v : Vec3) (hv : ¬ dist v U ≤ 1) : M v ≤ c := by
    rw [dist_eq_norm] at hv
    dsimp [M, maxwellian, c]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * θ)).mpr
    nlinarith [lt_of_not_ge hv]
  have hnonneg : ∀ v, 0 ≤ F U v - F 0 v := by
    intro v
    rw [hF, hF]
    by_cases h₁ : dist v U ≤ 1
    · have h := hge v h₁
      by_cases h₂ : dist v (0 : Vec3) ≤ 1
      · rw [if_pos h₁, if_pos h₂]
        linarith
      · rw [if_pos h₁, if_neg h₂]
        linarith
    · have h := hle v h₁
      by_cases h₂ : dist v (0 : Vec3) ≤ 1
      · rw [if_neg h₁, if_pos h₂]
        linarith
      · rw [if_neg h₁, if_neg h₂]
        linarith
  have hsupport :
      Metric.ball U 1 ∩ (Metric.closedBall (0 : Vec3) 1)ᶜ ⊆
        Function.support (fun v => F U v - F 0 v) := by
    intro v hv
    have hv₁ := Metric.mem_ball.mp hv.1
    have hv₂ : ¬ dist v (0 : Vec3) ≤ 1 :=
      fun h => hv.2 (Metric.mem_closedBall.mpr h)
    change F U v - F 0 v ≠ 0
    rw [hF, hF, if_pos hv₁.le, if_neg hv₂, sub_zero]
    exact (sub_pos.mpr (hgt v hv₁)).ne'
  have hopen : IsOpen (Metric.ball U 1 ∩ (Metric.closedBall (0 : Vec3) 1)ᶜ) :=
    Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
  have hpos :
      0 < ∫ v, F U v - F 0 v := by
    apply (integral_pos_iff_support_of_nonneg hnonneg
      ((hFi U).sub (hFi 0))).mpr
    exact lt_of_lt_of_le
      (hopen.measure_pos volume (tc_ball_difference_nonempty hU))
      (measure_mono hsupport)
  have hconst :
      (∫ v, (B U).indicator (fun _ => c) v) =
        ∫ v, (B 0).indicator (fun _ => c) v := by
    rw [← integral_add_left_eq_self ((B U).indicator (fun _ => c)) U]
    congr 1
    funext v
    simp [B, Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  have hformula (x : Vec3) :
      (∫ v, F x v) =
        (∫ v in B x, M v) - ∫ v, (B x).indicator (fun _ => c) v := by
    dsimp only [F]
    rw [integral_sub (hMi x) (hci x), integral_indicator (hB x)]
  rw [integral_sub (hFi U) (hFi 0), hformula U, hformula 0, hconst] at hpos
  change (∫ v in B 0, M v) < ∫ v in B U, M v
  linarith

private lemma tc_rigidity {g : Vec3 → ℝ} (hi : Integrable g)
    (hm : dens g = 1)
    (hb : 3 / 4 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, g v)
    (hs : ∀ U : Vec3, ∀ r < (1 : ℝ),
      (∫ v in Metric.closedBall U r, g v) ≤ 3 / 4)
    {a θ : ℝ} {U : Vec3} (hθ : 0 < θ)
    (h : g =ᵐ[volume] maxwellian a U θ) :
    g =ᵐ[volume] natMax := by
  have ha : a = 1 := by
    calc
      a = ∫ v, maxwellian a U θ v := (integral_maxwellian hθ U).symm
      _ = ∫ v, g v := (integral_congr_ae h).symm
      _ = 1 := hm
  subst a
  have hball (x : Vec3) (r : ℝ) :
      (∫ v in Metric.closedBall x r, g v) =
        ∫ v in Metric.closedBall x r, maxwellian 1 U θ v :=
    integral_congr_ae (ae_restrict_of_ae h)
  have hupper (x : Vec3) :
      (∫ v in Metric.closedBall x 1, maxwellian 1 U θ v) ≤ 3 / 4 := by
    rw [← hball]
    exact tc_unit_bound hi x (hs x)
  have hlower :
      3 / 4 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 U θ v := by
    rw [← hball]
    exact hb
  have hU : U = 0 := by
    by_contra hne
    exact (tc_center_strict hθ hne (hi.congr h)).not_ge
      ((hupper U).trans hlower)
  subst U
  have ht : θ = natTemp := natTemp_unique hθ (le_antisymm (hupper 0) hlower)
  subst θ
  exact h

private lemma tc_ang_one (v : Vec3) : 1 ≤ ang v := by
  unfold ang angR
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (1 + ‖v‖ ^ 2), sq_nonneg ‖v‖]

private lemma tc_ang_upper (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  unfold ang angR
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (1 + ‖v‖ ^ 2), norm_nonneg v]

private lemma tc_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

private lemma tc_abs_meas {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

private lemma tc_abs_sub_meas {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun v => |f v - g v|) :=
  tc_abs_meas (show Measurable (fun v => f v - g v) from hf.sub hg)

private lemma tc_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  unfold ang angR
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg (1 + ‖v‖ ^ 2), norm_nonneg v]

private lemma tc_linear_int {f : Vec3 → ℝ} (hf : VelFin f)
    {ψ : Vec3 → ℝ} (hψ : Measurable ψ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ v, |ψ v| ≤ C * ang v) :
    Integrable (fun v => ψ v * f v) := by
  refine (hf.integrable_ang_cube.const_mul C).mono'
    (hψ.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards with v
  have ha := tc_ang_one v
  have ha0 : 0 ≤ ang v := by linarith
  have hsq : 1 ≤ ang v ^ 2 := by nlinarith
  have hcub : ang v ≤ ang v ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq ha0]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg v)]
  calc
    _ ≤ (C * ang v) * f v :=
      mul_le_mul_of_nonneg_right (hb v) (hf.nonneg v)
    _ ≤ (C * ang v ^ 3) * f v :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcub hC) (hf.nonneg v)
    _ = _ := by ring

private lemma tc_ang_int {f : Vec3 → ℝ} (hf : VelFin f) :
    Integrable (fun v => ang v * f v) := by
  apply tc_linear_int hf tc_ang_meas 1 zero_le_one
  intro v
  rw [abs_of_nonneg (le_trans zero_le_one (tc_ang_one v)), one_mul]

private lemma tc_norm_int {f : Vec3 → ℝ} (hf : VelFin f) :
    Integrable (fun v => ‖v‖ * f v) := by
  apply tc_linear_int hf measurable_norm 1 zero_le_one
  intro v
  rw [abs_of_nonneg (norm_nonneg _), one_mul]
  exact tc_norm_le_ang v

private lemma tc_speed_bound (v w : Vec3) :
    |‖v - w‖| ≤ (1 + ‖v‖) * ang w := by
  rw [abs_of_nonneg (norm_nonneg _)]
  have h := mul_le_mul_of_nonneg_left (tc_ang_one w) (norm_nonneg v)
  nlinarith [norm_sub_le v w, tc_norm_le_ang w]

private lemma tc_speed_int {f : Vec3 → ℝ} (hf : VelFin f) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * f w) := by
  apply tc_linear_int hf (by fun_prop) (1 + ‖v‖) (by positivity)
  exact tc_speed_bound v

private noncomputable def tcDist (f g : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ang v * |f v - g v|)

private lemma tc_dist_symm (f g : Vec3 → ℝ) : tcDist f g = tcDist g f := by
  unfold tcDist
  apply lintegral_congr
  intro v
  rw [abs_sub_comm]

private lemma tc_dist_triangle {f g h : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    tcDist f h ≤ tcDist f g + tcDist g h := by
  unfold tcDist
  have hme : Measurable (fun v => ENNReal.ofReal (ang v * |f v - g v|)) :=
    (tc_ang_meas.mul (tc_abs_sub_meas hf hg)).ennreal_ofReal
  rw [← lintegral_add_left hme]
  apply lintegral_mono
  intro v
  have hv : 0 ≤ ang v := le_trans zero_le_one (tc_ang_one v)
  calc
    ENNReal.ofReal (ang v * |f v - h v|) ≤
        ENNReal.ofReal (ang v * (|f v - g v| + |g v - h v|)) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (abs_sub_le (f v) (g v) (h v)) hv)
    _ = _ := by
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma tc_uniform_cut (H : CitedInputs) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ 1 →
      ∃ f : Vec3 → ℝ, VelAdm 7 W f ∧ (∀ v, f v ≤ g v) ∧
        tcDist g f ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨C, hC, htail⟩ := fast_particles
  obtain ⟨D, hD, htail'⟩ := htail 0
  obtain ⟨B, hB, hbeam⟩ := dense_beams H
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  let L := (2 * (C + D) + 16 * (B * (1 + 1))) / ε
  have hL : 0 < L := by dsimp [L]; positivity
  let K := Real.exp L + 2
  have hK : 2 ≤ K := by
    dsimp [K]
    linarith [Real.exp_pos L]
  have hK0 : 0 < K := by linarith
  refine ⟨(1 + K) ^ (7 : ℝ) * K, by positivity, ?_⟩
  intro g hg hd
  let S := {v : Vec3 | ‖v‖ < K ∧ g v < K}
  let f := S.indicator g
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt hg.meas measurable_const)
  have hf0 (v : Vec3) : 0 ≤ f v := by
    by_cases hv : v ∈ S
    · simpa [f, hv] using hg.nonneg v
    · simp [f, hv]
  have hfg (v : Vec3) : f v ≤ g v := by
    by_cases hv : v ∈ S
    · simp [f, hv]
    · simpa [f, hv] using hg.nonneg v
  have hf : VelAdm 7 ((1 + K) ^ (7 : ℝ) * K) f := by
    refine ⟨hg.meas.indicator hS, hf0, ?_⟩
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with v
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (hf0 v)]
    by_cases hv : v ∈ S
    · have hv₁ : ‖v‖ < K := hv.1
      have hv₂ : g v < K := hv.2
      have hav : 0 ≤ ang v := le_trans zero_le_one (tc_ang_one v)
      have hav' : ang v ≤ 1 + K := by linarith [tc_ang_upper v]
      rw [show f v = g v from Set.indicator_of_mem hv g]
      exact mul_le_mul (Real.rpow_le_rpow hav hav' (by norm_num))
        hv₂.le (hg.nonneg v) (by positivity)
    · rw [show f v = 0 from Set.indicator_of_notMem hv g, mul_zero]
      positivity
  refine ⟨f, hf, hfg, ?_⟩
  let T := {v : Vec3 | K ≤ ‖v‖}
  let A := T.indicator
    (fun v : Vec3 => ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v))
  let E := fun v : Vec3 =>
    ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))
  have hT : MeasurableSet T := measurableSet_le measurable_const measurable_norm
  have hA : Measurable A := by
    apply Measurable.indicator _ hT
    exact ((measurable_norm.mul measurable_norm.log).mul hg.meas).ennreal_ofReal
  have hAt : (∫⁻ v, A v) ≤ ENNReal.ofReal (C + D) := by
    dsimp only [A]
    rw [lintegral_indicator hT]
    calc
      _ ≤ ENNReal.ofReal C * entProd g + ENNReal.ofReal (D * (K ^ (0 : ℕ))⁻¹) :=
        htail' g hg K hK
      _ ≤ ENNReal.ofReal C * 1 + ENNReal.ofReal D := by
        simp only [pow_zero, inv_one, mul_one]
        exact add_le_add_left (by simpa using
          (mul_le_mul_right hd (ENNReal.ofReal C))) _
      _ = _ := by
        rw [mul_one, ENNReal.ofReal_add hC0.le hD0.le]
  have hEt : (∫⁻ v, E v) ≤ ENNReal.ofReal (B * (1 + 1)) := by
    calc
      _ ≤ ENNReal.ofReal B * (1 + entProd g) := hbeam g hg
      _ ≤ ENNReal.ofReal B * (1 + 1) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_add (by norm_num)
          (by norm_num), ENNReal.ofReal_one]
  have hlog (x : ℝ) (hx : K ≤ x) : L ≤ Real.log x := by
    have he : Real.exp L ≤ x := by
      dsimp [K] at hx
      linarith
    exact (Real.le_log_iff_exp_le (hK0.trans_le hx)).mpr he
  have hpoint (v : Vec3) :
      ENNReal.ofReal (ang v * |g v - f v|) ≤
        ENNReal.ofReal (2 / L) * A v + ENNReal.ofReal (16 / L) * E v := by
    by_cases hv : v ∈ S
    · simp [f, hv]
    rw [show f v = 0 from Set.indicator_of_notMem hv g, sub_zero,
      abs_of_nonneg (hg.nonneg v)]
    have hav : 0 ≤ ang v := le_trans zero_le_one (tc_ang_one v)
    by_cases hv₁ : K ≤ ‖v‖
    · apply le_trans _ le_self_add
      rw [show A v = ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)
        from Set.indicator_of_mem hv₁ _]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / L)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      have hav' : ang v ≤ 2 * ‖v‖ := by linarith [tc_ang_upper v]
      calc
        ang v * g v * L ≤ 2 * ‖v‖ * g v * Real.log ‖v‖ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hav' (hg.nonneg v))
            (hlog _ hv₁) hL.le (by have := hg.nonneg v; positivity)
        _ = _ := by ring
    · have hv₂ : K ≤ g v := by
        by_contra h
        exact hv ⟨lt_of_not_ge hv₁, lt_of_not_ge h⟩
      apply le_trans _ le_add_self
      dsimp only [E]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 / L)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      have hν : ang v ≤ 16 * nu g v := by linarith [hg.nu_lower_ang v]
      have hν0 : 0 ≤ nu g v := by linarith [hg.nu_lower v]
      have hl : L ≤ |Real.log (g v)| :=
        (hlog _ hv₂).trans (le_abs_self _)
      calc
        ang v * g v * L ≤ 16 * nu g v * g v * |Real.log (g v)| :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hν (hg.nonneg v))
            hl hL.le (by have := hg.nonneg v; positivity)
        _ = _ := by ring
  calc
    tcDist g f ≤ ∫⁻ v, ENNReal.ofReal (2 / L) * A v +
        ENNReal.ofReal (16 / L) * E v := lintegral_mono hpoint
    _ = ENNReal.ofReal (2 / L) * (∫⁻ v, A v) +
        ENNReal.ofReal (16 / L) * (∫⁻ v, E v) := by
      have hma : Measurable (fun v => ENNReal.ofReal (2 / L) * A v) :=
        measurable_const.mul hA
      rw [lintegral_add_left hma,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 / L) * ENNReal.ofReal (C + D) +
        ENNReal.ofReal (16 / L) * ENNReal.ofReal (B * (1 + 1)) := by
      gcongr
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / L),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 / L),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hLe : L * ε = 2 * (C + D) + 16 * (B * (1 + 1)) := by
        dsimp [L]
        exact div_mul_cancel₀ _ hε.ne'
      field_simp
      nlinarith

private noncomputable def tcGain (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus f f v / max (ang v / 16) (nu f v)

private lemma tc_nu_meas {f : Vec3 → ℝ} (hf : Measurable f) :
    Measurable (nu f) := by
  have h : Measurable (fun q : Vec3 × Vec3 =>
      ‖q.1 - q.2‖ * f q.2) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private lemma tc_qplus_meas {f : Vec3 → ℝ} (hf : Measurable f) :
    Measurable (Qplus f f) := by
  have h : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        (f (vPost q.1.1 q.1.2 q.2.1) * f (wPost q.1.1 q.1.2 q.2.1))) := by
    unfold vPost wPost
    fun_prop
  have h' : Measurable (fun q : Vec3 × Vec3 =>
      ∫ σ : Sphere2, ‖q.1 - q.2‖ *
        (f (vPost q.1 q.2 σ.1) * f (wPost q.1 q.2 σ.1)) ∂sphereProb) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  exact h'.stronglyMeasurable.integral_prod_right'.measurable

private lemma tc_gain_meas {f : Vec3 → ℝ} (hf : Measurable f) :
    Measurable (tcGain f) :=
  (tc_qplus_meas hf).div
    ((tc_ang_meas.div measurable_const).max (tc_nu_meas hf))

private lemma tc_div_bound (v : Vec3) (q d : ℝ) (hd : ang v / 16 ≤ d) :
    ang v * |q / d| ≤ 16 * |q| := by
  have hpos : 0 < d := by linarith [tc_ang_one v]
  rw [abs_div, abs_of_pos hpos, ← mul_div_assoc, div_le_iff₀ hpos]
  nlinarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg q)]

private lemma tc_nu_cut {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v)
    {δ : ℝ} (hδ : 0 < δ) (hc : tcDist g f ≤ ENNReal.ofReal δ)
    (v : Vec3) :
    nu f v ≤ nu g v ∧ nu g v - nu f v ≤ (1 + ‖v‖) * δ := by
  have hi : Integrable (fun w => ang w * (g w - f w)) := by
    refine ((tc_ang_int hg.fin).sub (tc_ang_int hf)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have hcut : (∫ w, ang w * (g w - f w)) ≤ δ := by
    apply (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · unfold tcDist at hc
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hfg _))] using hc
    · filter_upwards with w
      exact mul_nonneg (le_trans zero_le_one (tc_ang_one w))
        (sub_nonneg.mpr (hfg w))
  constructor
  · exact integral_mono (tc_speed_int hf v) (tc_speed_int hg.fin v)
      (fun w => mul_le_mul_of_nonneg_left (hfg w) (norm_nonneg _))
  · unfold nu
    rw [← integral_sub (tc_speed_int hg.fin v) (tc_speed_int hf v)]
    calc
      _ ≤ ∫ w, (1 + ‖v‖) * (ang w * (g w - f w)) := by
        apply integral_mono
          ((tc_speed_int hg.fin v).sub (tc_speed_int hf v))
          (hi.const_mul _)
        intro w
        have h := tc_speed_bound v w
        rw [abs_of_nonneg (norm_nonneg _)] at h
        change ‖v - w‖ * g w - ‖v - w‖ * f w ≤
          (1 + ‖v‖) * (ang w * (g w - f w))
        rw [← mul_sub, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hfg w))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hcut (by positivity)

private abbrev TcCollision := (Vec3 × Vec3) × Sphere2

private noncomputable def tcPre (g : Vec3 → ℝ) (q : TcCollision) : ℝ :=
  g q.1.1 * g q.1.2

private noncomputable def tcPost (g : Vec3 → ℝ) (q : TcCollision) : ℝ :=
  g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)

private noncomputable def tcSpeed (q : TcCollision) : ℝ :=
  ‖q.1.1 - q.1.2‖

private noncomputable def tcIn (g : Vec3 → ℝ) (q : TcCollision) : ℝ :=
  tcSpeed q * tcPre g q

private noncomputable def tcOut (g : Vec3 → ℝ) (q : TcCollision) : ℝ :=
  tcSpeed q * tcPost g q

private noncomputable def tcGap (g : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal |tcIn g q - tcOut g q| ∂collMeasure

private lemma tc_pre_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (tcPre g) := by
  unfold tcPre
  fun_prop

private lemma tc_post_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (tcPost g) := by
  unfold tcPost vPost wPost
  fun_prop

private lemma tc_speed_meas : Measurable tcSpeed := by
  unfold tcSpeed
  fun_prop

private lemma tc_in_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (tcIn g) :=
  tc_speed_meas.mul (tc_pre_meas hg)

private lemma tc_out_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (tcOut g) :=
  tc_speed_meas.mul (tc_post_meas hg)

private lemma tc_pre_nn {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : TcCollision) : 0 ≤ tcPre g q :=
  mul_nonneg (hg _) (hg _)

private lemma tc_post_nn {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : TcCollision) : 0 ≤ tcPost g q :=
  mul_nonneg (hg _) (hg _)

private lemma tc_in_nn {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : TcCollision) : 0 ≤ tcIn g q :=
  mul_nonneg (norm_nonneg _) (tc_pre_nn hg q)

private lemma tc_out_nn {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : TcCollision) : 0 ≤ tcOut g q :=
  mul_nonneg (norm_nonneg _) (tc_post_nn hg q)

private lemma tc_diss_meas :
    Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  refine Measurable.ite
    ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const))
    measurable_const ?_
  refine Measurable.ite
    ((measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const))
    measurable_const ?_
  exact ((measurable_fst.sub measurable_snd).mul
    (measurable_fst.div measurable_snd).log).ennreal_ofReal

private lemma tc_coll_split {F : TcCollision → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂collMeasure) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ hF.lintegral_prod_right'.aemeasurable

private lemma tc_diss_total {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ q, ENNReal.ofReal (tcSpeed q) *
      dissipTerm (tcPre g q) (tcPost g q) ∂collMeasure) =
      4 * entProd g := by
  have hm : Measurable (fun q => ENNReal.ofReal (tcSpeed q) *
      dissipTerm (tcPre g q) (tcPost g q)) :=
    tc_speed_meas.ennreal_ofReal.mul
      (tc_diss_meas.comp ((tc_pre_meas hg).prodMk (tc_post_meas hg)))
  unfold entProd
  rw [← mul_assoc, one_div,
    ENNReal.mul_inv_cancel (by norm_num) (by finiteness), one_mul]
  exact tc_coll_split hm

private lemma tc_exchange {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ q, ENNReal.ofReal (tcOut g q) ∂collMeasure) =
      ∫⁻ q, ENNReal.ofReal (tcIn g q) ∂collMeasure := by
  rw [tc_coll_split (tc_out_meas hg).ennreal_ofReal,
    tc_coll_split (tc_in_meas hg).ennreal_ofReal]
  simp only [tcOut, tcIn, tcSpeed, tcPre, tcPost,
    ENNReal.ofReal_mul (norm_nonneg _)]
  exact collision_exchange_lintegral
    (fun _ _ v' w' => ENNReal.ofReal (g v' * g w'))
    (ENNReal.measurable_ofReal.comp
      ((hg.comp (measurable_fst.comp measurable_snd)).mul
        (hg.comp (measurable_snd.comp measurable_snd))))

private lemma tc_loss_int {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v) :
    Integrable (fun v => f v * nu f v) := by
  have hm := firstMoment_nonneg hg.nonneg
  have hi : Integrable (fun v => ‖v‖ * g v + g v * firstMoment g) :=
    (tc_norm_int hg.fin).add (hg.integrable.mul_const _)
  refine hi.mono' (hf.meas.mul (tc_nu_meas hf.meas)).aestronglyMeasurable ?_
  filter_upwards with v
  have hn : 0 ≤ nu f v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg w)
  have hν : nu f v ≤ nu g v :=
    integral_mono (tc_speed_int hf v) (tc_speed_int hg.fin v)
      (fun w => mul_le_mul_of_nonneg_left (hfg w) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg v) hn)]
  calc
    _ ≤ g v * (‖v‖ + firstMoment g) :=
      mul_le_mul (hfg v) (hν.trans (hg.nu_upper v)) hn (hg.nonneg v)
    _ = _ := by ring

private lemma tc_loss_bound {g : Vec3 → ℝ} (hg : IsNormal g) :
    (∫ v, g v * nu g v) ≤ 2 * firstMoment g := by
  have hi := tc_loss_int hg hg.fin (fun _ => le_rfl)
  calc
    _ ≤ ∫ v, ‖v‖ * g v + g v * firstMoment g := by
      apply integral_mono hi
        ((tc_norm_int hg.fin).add (hg.integrable.mul_const _))
      intro v
      calc
        _ ≤ g v * (‖v‖ + firstMoment g) :=
          mul_le_mul_of_nonneg_left (hg.nu_upper v) (hg.nonneg v)
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = _ := by
      rw [integral_add (tc_norm_int hg.fin) (hg.integrable.mul_const _),
        integral_mul_const]
      change firstMoment g + dens g * firstMoment g = _
      rw [hg.mass]
      ring

private lemma tc_in_total {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v) :
    (∫⁻ q, ENNReal.ofReal (tcIn f q) ∂collMeasure) =
      ENNReal.ofReal (∫ v, f v * nu f v) := by
  have hi := tc_loss_int hg hf hfg
  have hn (v : Vec3) : 0 ≤ nu f v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg w)
  rw [tc_coll_split (tc_in_meas hf.meas).ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun v => mul_nonneg (hf.nonneg v) (hn v))]
  apply lintegral_congr
  intro v
  simp only [tcIn, tcPre, tcSpeed, lintegral_const, measure_univ, mul_one]
  have hv := (tc_speed_int hf v).const_mul (f v)
  unfold nu
  rw [← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hv
      (Eventually.of_forall fun w =>
        mul_nonneg (hf.nonneg v) (mul_nonneg (norm_nonneg _) (hf.nonneg w)))]
  apply lintegral_congr
  intro w
  congr 1
  ring

private lemma tc_integrable_of_total {F : TcCollision → ℝ}
    (hF : Measurable F) (hn : ∀ q, 0 ≤ F q) {a : ℝ}
    (he : (∫⁻ q, ENNReal.ofReal (F q) ∂collMeasure) = ENNReal.ofReal a) :
    Integrable F collMeasure := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), he]
  exact ENNReal.ofReal_lt_top

private lemma tc_in_int {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v) :
    Integrable (tcIn f) collMeasure :=
  tc_integrable_of_total (tc_in_meas hf.meas) (tc_in_nn hf.nonneg)
    (tc_in_total hg hf hfg)

private lemma tc_out_int {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v) :
    Integrable (tcOut f) collMeasure :=
  tc_integrable_of_total (tc_out_meas hf.meas) (tc_out_nn hf.nonneg)
    ((tc_exchange hf.meas).trans (tc_in_total hg hf hfg))

private lemma tc_out_total {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v) :
    (∫ q, tcOut f q ∂collMeasure) = ∫ v, f v * nu f v := by
  have hn (v : Vec3) : 0 ≤ nu f v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf.nonneg w)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (tc_out_nn hf.nonneg))
    (tc_out_meas hf.meas).aestronglyMeasurable,
    tc_exchange hf.meas, tc_in_total hg hf hfg,
    ENNReal.toReal_ofReal (integral_nonneg fun v =>
      mul_nonneg (hf.nonneg v) (hn v))]

private lemma tc_entropy_ordered {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hδ : 0 < δ) :
    b - a ≤ δ * (a + b) + (1 / δ) * ((b - a) * Real.log (b / a)) := by
  have hb := ha.trans_le hab
  have hl : 1 - a / b ≤ Real.log (b / a) := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h
    rw [Real.log_div hb.ne' ha.ne']
    linarith
  have hl0 : 0 ≤ Real.log (b / a) :=
    Real.log_nonneg ((one_le_div ha).mpr hab)
  by_cases hd : b - a ≤ δ * b
  · have hp := mul_nonneg (one_div_pos.mpr hδ).le
      (mul_nonneg (sub_nonneg.mpr hab) hl0)
    nlinarith [mul_pos hδ ha]
  · have hlt : δ ≤ Real.log (b / a) := by
      apply le_trans _ hl
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le',
        div_le_iff₀ hb]
      nlinarith [lt_of_not_ge hd]
    have hmul := mul_le_mul_of_nonneg_left hlt (sub_nonneg.mpr hab)
    have h : b - a ≤ (1 / δ) * ((b - a) * Real.log (b / a)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      exact hmul
    exact h.trans (le_add_of_nonneg_left (by positivity))

private lemma tc_entropy_abs {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) :
    |a - b| ≤ δ * (a + b) + (1 / δ) * ((a - b) * Real.log (a / b)) := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := tc_entropy_ordered ha hab hδ
    rw [Real.log_div hb.ne' ha.ne'] at h
    rw [Real.log_div ha.ne' hb.ne']
    nlinarith only [h]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [add_comm b a] using tc_entropy_ordered hb hba hδ

private lemma tc_entropy_point {r a b δ : ℝ} (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    ENNReal.ofReal |r * a - r * b| ≤
      ENNReal.ofReal δ * (ENNReal.ofReal (r * a) + ENNReal.ofReal (r * b)) +
      ENNReal.ofReal (1 / δ) * (ENNReal.ofReal r * dissipTerm a b) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1, hz.2]
  by_cases hbad : a ≤ 0 ∨ b ≤ 0
  · have hrn : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr').ne'
    have hdn : ENNReal.ofReal (1 / δ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hδ)).ne'
    have hdn' : ENNReal.ofReal δ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hδ)).ne'
    simp [dissipTerm, hz, hbad, ENNReal.mul_top, hrn, hdn']
  push_neg at hbad
  have ha' := hbad.1
  have hb' := hbad.2
  have hd : 0 ≤ (a - b) * Real.log (a / b) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
        (Real.log_nonpos (div_nonneg ha hb) ((div_le_one hb').mpr hab))
    · exact mul_nonneg (sub_nonneg.mpr hba)
        (Real.log_nonneg ((one_le_div hb').mpr hba))
  rw [dissipTerm, if_neg hz, if_neg (not_or.mpr ⟨ha'.not_ge, hb'.not_ge⟩),
    ← ENNReal.ofReal_add (mul_nonneg hr ha) (mul_nonneg hr hb),
    ← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_mul hr,
    ← ENNReal.ofReal_mul (one_div_pos.mpr hδ).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_sub, abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ r * (δ * (a + b) + (1 / δ) * ((a - b) * Real.log (a / b))) :=
      mul_le_mul_of_nonneg_left (tc_entropy_abs ha' hb' hδ) hr
    _ = _ := by ring

private lemma tc_gap_bound {g : Vec3 → ℝ} (hg : IsNormal g)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : entProd g ≤ ENNReal.ofReal (δ ^ 2)) :
    tcGap g ≤ ENNReal.ofReal (4 * (1 + firstMoment g) * δ) := by
  let A := fun q => ENNReal.ofReal (tcIn g q)
  let B := fun q => ENNReal.ofReal (tcOut g q)
  let D := fun q => ENNReal.ofReal (tcSpeed q) *
    dissipTerm (tcPre g q) (tcPost g q)
  have hA : Measurable A := (tc_in_meas hg.meas).ennreal_ofReal
  have hB : Measurable B := (tc_out_meas hg.meas).ennreal_ofReal
  have hAB : Measurable (fun q => ENNReal.ofReal δ * (A q + B q)) :=
    measurable_const.mul (hA.add hB)
  have hAi : (∫⁻ q, A q ∂collMeasure) ≤
      ENNReal.ofReal (2 * firstMoment g) := by
    rw [show (∫⁻ q, A q ∂collMeasure) =
      ENNReal.ofReal (∫ v, g v * nu g v) from
      tc_in_total hg hg.fin (fun _ => le_rfl)]
    exact ENNReal.ofReal_le_ofReal (tc_loss_bound hg)
  have hBi : (∫⁻ q, B q ∂collMeasure) ≤
      ENNReal.ofReal (2 * firstMoment g) := by
    exact le_trans (tc_exchange hg.meas).le hAi
  have hDi : (∫⁻ q, D q ∂collMeasure) ≤
      4 * ENNReal.ofReal (δ ^ 2) := by
    rw [show (∫⁻ q, D q ∂collMeasure) = 4 * entProd g from
      tc_diss_total hg.meas]
    exact mul_le_mul' le_rfl hd
  have hscaled : ENNReal.ofReal (1 / δ) * (4 * ENNReal.ofReal (δ ^ 2)) =
      ENNReal.ofReal δ * 4 := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (one_div_pos.mpr hδ).le,
      show 1 / δ * δ ^ 2 = δ by field_simp, mul_comm]
  have hm := firstMoment_nonneg hg.nonneg
  calc
    tcGap g ≤ ∫⁻ q, ENNReal.ofReal δ * (A q + B q) +
        ENNReal.ofReal (1 / δ) * D q ∂collMeasure := by
      apply lintegral_mono
      intro q
      exact tc_entropy_point (norm_nonneg _) (tc_pre_nn hg.nonneg q)
        (tc_post_nn hg.nonneg q) hδ
    _ = ENNReal.ofReal δ * ((∫⁻ q, A q ∂collMeasure) +
        (∫⁻ q, B q ∂collMeasure)) +
        ENNReal.ofReal (1 / δ) * (∫⁻ q, D q ∂collMeasure) := by
      rw [lintegral_add_left hAB,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hA,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal (2 * firstMoment g) +
        ENNReal.ofReal (2 * firstMoment g)) +
        ENNReal.ofReal (1 / δ) * (4 * ENNReal.ofReal (δ ^ 2)) := by
      gcongr
    _ = _ := by
      rw [hscaled, ← mul_add,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h4, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hδ.le]
      congr 1
      ring

private lemma tc_loss_cut {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v)
    {δ : ℝ} (hδ : 0 < δ) (hc : tcDist g f ≤ ENNReal.ofReal δ) :
    (∫ v, g v * nu g v) - (∫ v, f v * nu f v) ≤
      2 * (1 + firstMoment g) * δ := by
  have hm := firstMoment_nonneg hg.nonneg
  have hi : Integrable (fun v => ang v * (g v - f v)) := by
    refine ((tc_ang_int hg.fin).sub (tc_ang_int hf)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have hcut : (∫ v, ang v * (g v - f v)) ≤ δ := by
    apply (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · unfold tcDist at hc
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hfg _))] using hc
    · filter_upwards with v
      exact mul_nonneg (le_trans zero_le_one (tc_ang_one v))
        (sub_nonneg.mpr (hfg v))
  have h₁ := tc_loss_int hg hg.fin (fun _ => le_rfl)
  have h₂ := tc_loss_int hg hf hfg
  have h₃ := hi.const_mul (1 + firstMoment g)
  have h₄ := (hg.integrable.add (tc_norm_int hg.fin)).mul_const δ
  rw [← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ v, (1 + firstMoment g) * (ang v * (g v - f v)) +
        (g v + ‖v‖ * g v) * δ := by
      apply integral_mono (h₁.sub h₂) (h₃.add h₄)
      intro v
      obtain ⟨hν, hν'⟩ := tc_nu_cut hg hf hfg hδ hc v
      have hνb : nu g v ≤ (1 + firstMoment g) * ang v := by
        have hh := mul_le_mul_of_nonneg_left (tc_ang_one v) hm
        nlinarith [hg.nu_upper v, tc_norm_le_ang v]
      have ha := mul_le_mul_of_nonneg_left hνb (sub_nonneg.mpr (hfg v))
      have hb := mul_le_mul_of_nonneg_left hν' (hf.nonneg v)
      have hc' := mul_le_mul_of_nonneg_right (hfg v)
        (show 0 ≤ (1 + ‖v‖) * δ by positivity)
      change g v * nu g v - f v * nu f v ≤
        (1 + firstMoment g) * (ang v * (g v - f v)) +
          (g v + ‖v‖ * g v) * δ
      nlinarith only [ha, hb, hc']
    _ ≤ _ := by
      have h₄' : Integrable (fun x => (g x + ‖x‖ * g x) * δ) := h₄
      rw [integral_add h₃ h₄', integral_const_mul, integral_mul_const,
        integral_add hg.integrable (tc_norm_int hg.fin)]
      change (1 + firstMoment g) * (∫ v, ang v * (g v - f v)) +
        (dens g + firstMoment g) * δ ≤ _
      rw [hg.mass]
      nlinarith [mul_le_mul_of_nonneg_left hcut
        (show 0 ≤ 1 + firstMoment g by positivity)]

private lemma tc_project_abs {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [SigmaFinite ν] {F G : α × β → ℝ}
    (hF : Integrable F (μ.prod ν)) (hG : Integrable G (μ.prod ν)) :
    (∫ x, |(∫ y, F (x, y) ∂ν) - ∫ y, G (x, y) ∂ν| ∂μ) ≤
      ∫ q, |F q - G q| ∂μ.prod ν := by
  have hi : Integrable (fun q => |F q - G q|) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hF.sub hG).norm
  have hj : Integrable (fun x =>
      |(∫ y, F (x, y) ∂ν) - ∫ y, G (x, y) ∂ν|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (hF.integral_prod_left.sub hG.integral_prod_left).norm
  rw [integral_prod _ hi]
  apply integral_mono_ae hj hi.integral_prod_left
  filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with x hx hy
  rw [← integral_sub hx hy]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := ν)
      (fun y => F (x, y) - G (x, y)))

private lemma tc_gain_loss_error {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : entProd g ≤ ENNReal.ofReal (δ ^ 2))
    (hc : tcDist g f ≤ ENNReal.ofReal δ) :
    (∫⁻ v, ENNReal.ofReal |g v * nu g v - Qplus f f v|) ≤
      ENNReal.ofReal (15 * (1 + firstMoment g) * δ) := by
  have hi := tc_in_int hg hg.fin (fun _ => le_rfl)
  have ho := tc_out_int hg hg.fin (fun _ => le_rfl)
  have hfout := tc_out_int hg hf hfg
  have hgap : Integrable (fun q => |tcIn g q - tcOut g q|) collMeasure := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hi.sub ho).norm
  have hgap' : (∫ q, |tcIn g q - tcOut g q| ∂collMeasure) ≤
      4 * (1 + firstMoment g) * δ := by
    have hm := firstMoment_nonneg hg.nonneg
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hgap
      (Eventually.of_forall fun q => abs_nonneg _)]
    exact tc_gap_bound hg hδ hd
  have hdiff : Integrable (fun q => |tcIn g q - tcOut f q|) collMeasure := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hi.sub hfout).norm
  have hbound : (∫ q, |tcIn g q - tcOut f q| ∂collMeasure) ≤
      15 * (1 + firstMoment g) * δ := by
    calc
      _ ≤ ∫ q, |tcIn g q - tcOut g q| +
          (tcOut g q - tcOut f q) ∂collMeasure := by
        apply integral_mono hdiff (hgap.add (ho.sub hfout))
        intro q
        have hle : tcOut f q ≤ tcOut g q := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_mul (hfg _) (hfg _) (hf.nonneg _) (hg.nonneg _)
        have h := abs_sub_le (tcIn g q) (tcOut g q) (tcOut f q)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
        exact h
      _ ≤ _ := by
        have hsub : Integrable (fun q => tcOut g q - tcOut f q) collMeasure := ho.sub hfout
        rw [integral_add hgap hsub, integral_sub ho hfout,
          tc_out_total hg hg.fin (fun _ => le_rfl),
          tc_out_total hg hf hfg]
        have hm := firstMoment_nonneg hg.nonneg
        have hp : 0 ≤ (1 + firstMoment g) * δ := by positivity
        linarith [tc_loss_cut hg hf hfg hδ hc]
  let A := fun z : Vec3 × Vec3 =>
    ∫ σ : Sphere2, tcIn g (z, σ) ∂sphereProb
  let B := fun z : Vec3 × Vec3 =>
    ∫ σ : Sphere2, tcOut f (z, σ) ∂sphereProb
  have hAi : Integrable A (volume.prod volume) := hi.integral_prod_left
  have hBi : Integrable B (volume.prod volume) := hfout.integral_prod_left
  have he (v : Vec3) : (∫ w : Vec3, A (v, w)) = g v * nu g v := by
    dsimp only [A, tcIn, tcPre, tcSpeed]
    simp only [integral_const, probReal_univ, one_smul]
    unfold nu
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    ring
  have he' (v : Vec3) : (∫ w : Vec3, B (v, w)) = Qplus f f v := rfl
  have hproj : (∫ v, |g v * nu g v - Qplus f f v|) ≤
      ∫ q, |tcIn g q - tcOut f q| ∂collMeasure := by
    have h₁ := tc_project_abs hAi hBi
    simp only [he, he'] at h₁
    exact h₁.trans (tc_project_abs hi hfout)
  have hint : Integrable (fun v => |g v * nu g v - Qplus f f v|) := by
    have h := (hAi.integral_prod_left.sub hBi.integral_prod_left).norm
    simpa only [Pi.sub_apply, Real.norm_eq_abs, he, he'] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun v => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hproj.trans hbound)

private lemma tc_gain_error {g f : Vec3 → ℝ} (hg : IsNormal g)
    (hf : VelFin f) (hfg : ∀ v, f v ≤ g v)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : entProd g ≤ ENNReal.ofReal (δ ^ 2))
    (hc : tcDist g f ≤ ENNReal.ofReal δ) :
    tcDist g (tcGain f) ≤ ENNReal.ofReal (256 * (1 + firstMoment g) * δ) := by
  let A := fun v => ENNReal.ofReal |g v * nu g v - Qplus f f v|
  let B := fun v : Vec3 => (g v + ‖v‖ * g v) * δ
  have hA : Measurable A := by
    apply Measurable.ennreal_ofReal
    apply tc_abs_meas
    exact (hg.meas.mul (tc_nu_meas hg.meas)).sub (tc_qplus_meas hf.meas)
  have hB (v : Vec3) : 0 ≤ B v := by
    have := hg.nonneg v
    dsimp [B]
    positivity
  have hBi : Integrable B :=
    (hg.integrable.add (tc_norm_int hg.fin)).mul_const δ
  have hBsum : (∫⁻ v, ENNReal.ofReal (B v)) =
      ENNReal.ofReal ((1 + firstMoment g) * δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hBi
      (Eventually.of_forall hB)]
    dsimp only [B]
    rw [integral_mul_const, integral_add hg.integrable (tc_norm_int hg.fin)]
    change ENNReal.ofReal ((dens g + firstMoment g) * δ) = _
    rw [hg.mass]
  have hpt (v : Vec3) :
      ENNReal.ofReal (ang v * |g v - tcGain f v|) ≤
        ENNReal.ofReal 16 * (A v + ENNReal.ofReal (B v)) := by
    let d := max (ang v / 16) (nu f v)
    have hd₁ : ang v / 16 ≤ d := le_max_left _ _
    have hd₀ : 0 < d := by linarith [tc_ang_one v]
    obtain ⟨hν, hν'⟩ := tc_nu_cut hg hf hfg hδ hc v
    have hd₂ : d ≤ nu g v := max_le (hg.nu_lower_ang v) hν
    have hd₃ : nu g v - d ≤ (1 + ‖v‖) * δ :=
      (sub_le_sub_left (le_max_right _ _) _).trans hν'
    have herr : |g v * d - g v * nu g v| ≤ B v := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hg.nonneg v),
        abs_of_nonpos (sub_nonpos.mpr hd₂)]
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left hd₃ (hg.nonneg v)]
    dsimp only [A]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (hB v),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    apply ENNReal.ofReal_le_ofReal
    change ang v * |g v - Qplus f f v / d| ≤ _
    have he : g v - Qplus f f v / d = (g v * d - Qplus f f v) / d := by
      rw [sub_div, mul_div_cancel_right₀ _ hd₀.ne']
    rw [he]
    apply (tc_div_bound v _ d hd₁).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ |g v * d - g v * nu g v| + |g v * nu g v - Qplus f f v| :=
        abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hM := firstMoment_nonneg hg.nonneg
  calc
    tcDist g (tcGain f) ≤
        ∫⁻ v, ENNReal.ofReal 16 * (A v + ENNReal.ofReal (B v)) :=
      lintegral_mono hpt
    _ = ENNReal.ofReal 16 * ((∫⁻ v, A v) +
        ENNReal.ofReal ((1 + firstMoment g) * δ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hA, hBsum]
    _ ≤ ENNReal.ofReal 16 * (ENNReal.ofReal (15 * (1 + firstMoment g) * δ) +
        ENNReal.ofReal ((1 + firstMoment g) * δ)) := by
      exact mul_le_mul_right
        (add_le_add (tc_gain_loss_error hg hf hfg hδ hd hc) le_rfl) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
      congr 1
      ring

private noncomputable def tcLift (g : Vec3 → ℝ) (_t : ℝ)
    (z : Torus1 × Vec3) : ℝ := g z.2

private def tcWeak {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ ψ : α → ℝ, Integrable ψ μ →
    Tendsto (fun n => ∫ x, f n x * ψ x ∂μ) atTop (𝓝 (∫ x, g x * ψ x ∂μ))

private lemma tc_time_prob :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ioo]

private lemma tc_snd_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν] :
    MeasurePreserving (@Prod.snd α β) (μ.prod ν) ν := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  have he : (@Prod.snd α β) ⁻¹' s = (univ : Set α) ×ˢ s := by
    ext z
    simp
  rw [he, Measure.prod_prod, measure_univ, one_mul]

private lemma tc_vel_mp :
    MeasurePreserving (fun q : ℝ × Torus1 × Vec3 => q.2.2) stMeasure volume := by
  letI := tc_time_prob
  exact (tc_snd_mp (volume : Measure Torus1) (volume : Measure Vec3)).comp
    (tc_snd_mp ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
      (volume : Measure (Torus1 × Vec3)))

private lemma tc_lift_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (tcLift g)) :=
  hg.comp (measurable_snd.comp measurable_snd)

private lemma tc_lift_bound {p W : ℝ} {g : Vec3 → ℝ}
    (hg : VelAdm p W g) (t : ℝ) :
    weightedSupENN1D p (tcLift g t) ≤ ENNReal.ofReal W := by
  refine essSup_le_of_ae_le _ ?_
  have h := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))
  have h' : ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g v|) ≤ ENNReal.ofReal W := by
    filter_upwards [h] with v hv
    exact hv.trans hg.bound
  exact (tc_snd_mp (volume : Measure Torus1)
    (volume : Measure Vec3)).quasiMeasurePreserving.ae h'

private lemma tc_seven (v : Vec3) : 1 ≤ ang v ^ (7 : ℝ) :=
  Real.one_le_rpow (tc_ang_one v) (by norm_num)

private lemma tc_ae_bound {W : ℝ} (hW : 0 ≤ W) {f : Vec3 → ℝ}
    (hf : VelAdm 7 W f) : ∀ᵐ v : Vec3 ∂volume, |f v| ≤ W := by
  have h := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ENNReal.ofReal (ang v ^ (7 : ℝ) * |f v|))
  filter_upwards [h] with v hv
  exact (le_mul_of_one_le_left (abs_nonneg _) (tc_seven v)).trans
    ((ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hf.bound))

private lemma tc_point_bound {α : Type*} {w g : α → ℝ} {W : ℝ}
    (hw : ∀ x, 1 ≤ w x) (hg : ∀ x, 0 ≤ g x ∧ w x * g x ≤ W) (x : α) :
    |g x| ≤ W := by
  rw [abs_of_nonneg (hg x).1]
  exact (le_mul_of_one_le_left (hg x).1 (hw x)).trans (hg x).2

private lemma tc_bounded_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f ψ : α → ℝ} {W : ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ W) (hψ : Integrable ψ μ) :
    Integrable (fun x => f x * ψ x) μ := by
  refine (hψ.norm.const_mul W).mono'
    (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma tc_weak_down {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν]
    {W : ℝ} (hW : 0 ≤ W) (w : β → ℝ) (hw : ∀ b, 1 ≤ w b)
    (f : ℕ → β → ℝ) (G : α × β → ℝ)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n, ∀ᵐ b ∂ν, |f n b| ≤ W)
    (hG : Measurable G) (hGb : ∀ z, 0 ≤ G z ∧ w z.2 * G z ≤ W)
    (hweak : tcWeak (μ.prod ν) (fun n z => f n z.2) G) :
    ∃ g : β → ℝ, Measurable g ∧
      (∀ b, 0 ≤ g b ∧ w b * g b ≤ W) ∧ tcWeak ν f g := by
  let g : β → ℝ := fun b => ∫ a, G (a, b) ∂μ
  have hgm : Measurable g :=
    hG.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨g, hgm, ?_, ?_⟩
  · intro b
    constructor
    · exact integral_nonneg fun a => (hGb (a, b)).1
    · change w b * (∫ a, G (a, b) ∂μ) ≤ W
      rw [← integral_const_mul]
      by_cases hi : Integrable (fun a => w b * G (a, b)) μ
      · calc
          _ ≤ ∫ _a : α, W ∂μ :=
            integral_mono hi (integrable_const W) (fun a => (hGb (a, b)).2)
          _ = W := by simp
      · rw [integral_undef hi]
        exact hW
  · intro ψ hψ
    have hψ' : Integrable (fun z : α × β => ψ z.2) (μ.prod ν) :=
      (tc_snd_mp μ ν).integrable_comp_of_integrable hψ
    have h := hweak (fun z => ψ z.2) hψ'
    have hi : Integrable (fun z : α × β => G z * ψ z.2) (μ.prod ν) :=
      tc_bounded_mul hG
        (Eventually.of_forall (tc_point_bound (fun z => hw z.2) hGb)) hψ'
    have hlim : (∫ z, G z * ψ z.2 ∂μ.prod ν) = ∫ b, g b * ψ b ∂ν := by
      rw [integral_prod_symm _ hi]
      simp only [integral_mul_const, g]
    have he (n : ℕ) :
        (∫ z : α × β, f n z.2 * ψ z.2 ∂μ.prod ν) =
          ∫ b, f n b * ψ b ∂ν := by
      have hin : Integrable (fun z : α × β => f n z.2 * ψ z.2) (μ.prod ν) :=
        (tc_snd_mp μ ν).integrable_comp_of_integrable
          (tc_bounded_mul (hf n) (hb n) hψ)
      rw [integral_prod_symm _ hin]
      simp
    simp only [he, hlim] at h
    exact h

private lemma tc_weak_compact {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm 7 W (f n)) :
    ∃ (φ : ℕ → ℕ) (g : Vec3 → ℝ), StrictMono φ ∧ Measurable g ∧
      (∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W) ∧
      tcWeak volume (fun n => f (φ n)) g := by
  letI := tc_time_prob
  obtain ⟨φ, G, hφ, hG, hGb, hw⟩ :=
    weak_star_compact_planar_seq (p := 7) (by norm_num) hW
      (fun n => tcLift (f n))
      (fun n => tc_lift_meas (hf n).meas)
      (fun n _ z => (hf n).nonneg z.2)
      (fun n t _ => tc_lift_bound (hf n) t)
  let a := fun n (z : Torus1 × Vec3) => f (φ n) z.2
  have ha (n : ℕ) : Measurable (a n) :=
    (hf (φ n)).meas.comp measurable_snd
  have hb (n : ℕ) : ∀ᵐ z : Torus1 × Vec3 ∂volume, |a n z| ≤ W :=
    (tc_snd_mp (volume : Measure Torus1)
      (volume : Measure Vec3)).quasiMeasurePreserving.ae
        (tc_ae_bound hW (hf (φ n)))
  have hweak : tcWeak stMeasure (fun n q => a n q.2) (Function.uncurry G) := by
    rw [stMeasure_eq_restrict]
    exact hw
  obtain ⟨F, hF, hFb, hwF⟩ :=
    tc_weak_down ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
      (volume : Measure (Torus1 × Vec3)) hW
      (fun z => ang z.2 ^ (7 : ℝ)) (fun z => tc_seven z.2)
      a (Function.uncurry G) ha hb hG (fun z => hGb z.1 z.2) hweak
  obtain ⟨g, hg, hgb, hwg⟩ :=
    tc_weak_down (volume : Measure Torus1) (volume : Measure Vec3)
      hW (fun v => ang v ^ (7 : ℝ)) tc_seven
      (fun n => f (φ n)) F (fun n => (hf _).meas)
      (fun n => tc_ae_bound hW (hf _)) hF hFb hwF
  exact ⟨φ, g, hφ, hg, hgb, hwg⟩

private lemma tc_avg {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ)
    (hf : ∀ n, VelAdm 7 W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W)
    (hw : tcWeak volume f g) :
    ∀ (ψ : Vec3 → ℝ) (C : ℝ), Continuous ψ → 0 ≤ C →
      (∀ v, |ψ v| ≤ C * ang v) →
      Tendsto (fun n => ∫⁻ _tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (f n v - g v) * ψ v| ∂txMeasure)
        atTop (𝓝 0) := by
  let a := fun n v => min (f n v) W
  have ha (n : ℕ) : Measurable (a n) :=
    (hf n).meas.min measurable_const
  have he (n : ℕ) : a n =ᵐ[volume] f n := by
    filter_upwards [tc_ae_bound hW (hf n)] with v hv
    exact min_eq_left ((le_abs_self _).trans hv)
  have hd : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |tcLift (f n) q.1 q.2 - tcLift (a n) q.1 q.2|
        ∂stMeasure) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    symm
    calc
      _ = ∫⁻ _q : ℝ × Torus1 × Vec3, (0 : ℝ≥0∞) ∂stMeasure := by
        apply lintegral_congr_ae
        filter_upwards [tc_vel_mp.quasiMeasurePreserving.ae (he n)] with q hq
        change a n q.2.2 = f n q.2.2 at hq
        simp [tcLift, hq]
      _ = 0 := by simp
  have hcc : ∀ ψ : Vec3 → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫⁻ _tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (a n v - g v) * ψ v| ∂txMeasure)
        atTop (𝓝 0) := by
    intro ψ hψ hs
    have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hs
    have hgi := tc_bounded_mul hg
      (Eventually.of_forall (tc_point_bound tc_seven hgb)) hi
    have heq (n : ℕ) :
        (∫ v, (a n v - g v) * ψ v) =
          (∫ v, f n v * ψ v) - ∫ v, g v * ψ v := by
      rw [← integral_sub (tc_bounded_mul (hf n).meas
        (tc_ae_bound hW (hf n)) hi) hgi]
      apply integral_congr_ae
      filter_upwards [he n] with v hv
      rw [hv, sub_mul]
    have ht : Tendsto (fun n => ∫ v, (a n v - g v) * ψ v) atTop (𝓝 0) := by
      simp only [heq]
      simpa only [sub_self] using
        (hw ψ hi).sub (tendsto_const_nhds (x := ∫ v, g v * ψ v))
    simp only [lintegral_const, txMeasure_univ, mul_one]
    have hr := (ENNReal.continuous_ofReal.tendsto _).comp ht.abs
    rw [abs_zero, ENNReal.ofReal_zero] at hr
    exact hr
  intro ψ C hψ hC hψb
  exact vel_avg_conv_of_ang_bound (p := 7) (by norm_num) hW
    (fun n => tcLift (f n)) (fun n => tcLift (a n)) (tcLift g)
    (fun n => tc_lift_meas (hf n).meas)
    (fun n => tc_lift_meas (ha n)) (tc_lift_meas hg)
    (fun n _ z => (hf n).nonneg z.2)
    (fun n t _ => tc_lift_bound (hf n) t)
    (fun n _ z => ⟨le_min ((hf n).nonneg z.2) hW, min_le_right _ _⟩)
    (fun _ z => hgb z.2) hd hcc hψ hC hψb

private lemma tc_adm_of_point {W : ℝ} {g : Vec3 → ℝ}
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W) :
    VelAdm 7 W g := by
  refine ⟨hg, fun v => (hgb v).1, essSup_le_of_ae_le _ ?_⟩
  filter_upwards with v
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (hgb v).1]
  exact (hgb v).2

private lemma tc_qplus_limit (H : CitedInputs) {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ)
    (hf : ∀ n, VelAdm 7 W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W)
    (hw : tcWeak volume f g) :
    Tendsto (fun n => ∫⁻ v, ENNReal.ofReal |Qplus (f n) (f n) v - Qplus g g v|)
      atTop (𝓝 0) := by
  have havg := tc_avg hW f g hf hg hgb hw
  have htest (ψ : Vec3 → ℝ) (hc : Continuous ψ) (hs : HasCompactSupport ψ) :=
    Qplus_test_conv (p := 7) (by norm_num) hW
      (fun n => tcLift (f n)) (tcLift g)
      (fun n => tc_lift_meas (hf n).meas) (tc_lift_meas hg)
      (fun n _ z => (hf n).nonneg z.2)
      (fun n t _ => tc_lift_bound (hf n) t)
      (fun _ z => hgb z.2) havg hc hs
  have ht := Qplus_L1_conv_of_BD H.gainLoss H.gainRegularity
    (p := 7) (by norm_num) hW
    (fun n => tcLift (f n)) (tcLift g)
    (fun n => tc_lift_meas (hf n).meas) (tc_lift_meas hg)
    (fun n _ z => (hf n).nonneg z.2)
    (fun n t _ => tc_lift_bound (hf n) t)
    (fun _ z => hgb z.2) htest
  apply ht.congr'
  filter_upwards with n
  have hme : Measurable (fun v =>
      ENNReal.ofReal |Qplus (f n) (f n) v - Qplus g g v|) :=
    (tc_abs_sub_meas (tc_qplus_meas (hf n).meas)
      (tc_qplus_meas hg)).ennreal_ofReal
  exact tc_vel_mp.lintegral_comp hme

private lemma tc_nu_limit {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ)
    (hf : ∀ n, VelAdm 7 W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W)
    (hw : tcWeak volume f g) (v : Vec3) :
    Tendsto (fun n => nu (f n) v) atTop (𝓝 (nu g v)) := by
  have hgi : VelFin g := ⟨7, by norm_num, W, tc_adm_of_point hg hgb⟩
  have hfi (n : ℕ) : VelFin (f n) := ⟨7, by norm_num, W, hf n⟩
  have h := tc_avg hW f g hf hg hgb hw
    (fun w => ‖v - w‖) (1 + ‖v‖) (by fun_prop)
    (by positivity) (tc_speed_bound v)
  simp only [lintegral_const, txMeasure_univ, mul_one] at h
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply ht.congr'
  filter_upwards with n
  rw [Real.norm_eq_abs, nu, nu,
    ← integral_sub (tc_speed_int (hfi n) v) (tc_speed_int hgi v)]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  ring

private lemma tc_decay_int :
    Integrable (fun v : Vec3 => ang v ^ (1 - (7 : ℝ))) := by
  let a := fun v : Vec3 => ang v ^ (-(7 : ℝ))
  have ha : VelFin a := by
    refine ⟨7, by norm_num, 1, tc_adm_of_point ?_ ?_⟩
    · dsimp [a]
      exact tc_ang_meas.pow_const _
    · intro v
      have hp : 0 < ang v := lt_of_lt_of_le zero_lt_one (tc_ang_one v)
      dsimp only [a]
      constructor
      · positivity
      · rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
  apply (tc_ang_int ha).congr
  filter_upwards with v
  have hp : 0 < ang v := lt_of_lt_of_le zero_lt_one (tc_ang_one v)
  dsimp only [a]
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]

private lemma tc_qplus_int (H : CitedInputs) {W : ℝ} (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg : VelAdm 7 W g) :
    Integrable (fun v => |Qplus g g v|) := by
  obtain ⟨C, hC, hb⟩ :=
    Qplus_tail_bound_of_Z4 H.gainLoss (p := 7) (by norm_num) hW
  refine (tc_decay_int.const_mul C).mono'
    (tc_abs_meas (tc_qplus_meas hg.meas)).aestronglyMeasurable ?_
  filter_upwards with v
  have hv := hb g hg.meas hg.nonneg hg.bound v
  rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg hv.1]
  exact hv.2

private noncomputable def tcDen (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  max (ang v / 16) (nu f v)

private lemma tc_den_meas {f : Vec3 → ℝ} (hf : Measurable f) :
    Measurable (tcDen f) :=
  (tc_ang_meas.div measurable_const).max (tc_nu_meas hf)

private lemma tc_den_pos (f : Vec3 → ℝ) (v : Vec3) : 0 < tcDen f v :=
  lt_of_lt_of_le (by linarith [tc_ang_one v] : 0 < ang v / 16)
    (le_max_left _ _)

private lemma tc_den_error {f : ℕ → Vec3 → ℝ} {g : Vec3 → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hi : Integrable (fun v => |Qplus g g v|))
    (hν : ∀ v, Tendsto (fun n => nu (f n) v) atTop (𝓝 (nu g v))) :
    Tendsto (fun n => ∫⁻ v, ENNReal.ofReal
      (ang v * |Qplus g g v / tcDen (f n) v - tcGain g v|))
      atTop (𝓝 0) := by
  let R := fun n v => ang v * |Qplus g g v / tcDen (f n) v - tcGain g v|
  have hrm (n : ℕ) : Measurable (R n) :=
    tc_ang_meas.mul (tc_abs_sub_meas
      ((tc_qplus_meas hg).div (tc_den_meas (hf n))) (tc_gain_meas hg))
  have hr0 (n : ℕ) (v : Vec3) : 0 ≤ R n v :=
    mul_nonneg (le_trans zero_le_one (tc_ang_one v)) (abs_nonneg _)
  have hrb (n : ℕ) (v : Vec3) : ‖R n v‖ ≤ 32 * |Qplus g g v| := by
    have ha : 0 ≤ ang v := le_trans zero_le_one (tc_ang_one v)
    rw [Real.norm_eq_abs, abs_of_nonneg (hr0 n v)]
    change ang v * |Qplus g g v / tcDen (f n) v -
      Qplus g g v / tcDen g v| ≤ _
    have hb := abs_sub_le (Qplus g g v / tcDen (f n) v) 0
      (Qplus g g v / tcDen g v)
    rw [sub_zero, zero_sub, abs_neg] at hb
    apply (mul_le_mul_of_nonneg_left hb ha).trans
    rw [mul_add]
    linarith [tc_div_bound v (Qplus g g v) (tcDen (f n) v) (le_max_left _ _),
      tc_div_bound v (Qplus g g v) (tcDen g v) (le_max_left _ _)]
  have hri (n : ℕ) : Integrable (R n) :=
    (hi.const_mul 32).mono' (hrm n).aestronglyMeasurable
      (Eventually.of_forall (hrb n))
  have hr : Tendsto (fun n => ∫ v, R n v) atTop
      (𝓝 (∫ _v : Vec3, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun v => 32 * |Qplus g g v|)
    · exact fun n => (hrm n).aestronglyMeasurable
    · exact hi.const_mul 32
    · exact fun n => Eventually.of_forall (hrb n)
    · filter_upwards with v
      have hd : Tendsto (fun n => tcDen (f n) v) atTop (𝓝 (tcDen g v)) :=
        (tendsto_const_nhds (x := ang v / 16)).max (hν v)
      have hq := (tendsto_const_nhds (x := Qplus g g v)).div hd
        (tc_den_pos g v).ne'
      have h := (tendsto_const_nhds (x := ang v)).mul
        (hq.sub (tendsto_const_nhds (x := Qplus g g v / tcDen g v))).abs
      simpa only [R, tcGain, tcDen, Pi.div_apply, Pi.sub_apply, Pi.mul_apply,
        sub_self, abs_zero, mul_zero] using h
  rw [integral_zero] at hr
  have ht : Tendsto (fun n => ENNReal.ofReal (∫ v, R n v)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hr
  apply ht.congr'
  filter_upwards with n
  exact ofReal_integral_eq_lintegral_ofReal (hri n)
    (Eventually.of_forall (hr0 n))

private lemma tc_times_nat_zero {a : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (k : ℝ≥0∞) * a n) atTop (𝓝 0) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact tendsto_const_nhds
  | succ k ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    simpa only [zero_add] using ih.add ha

private lemma tc_gain_limit (H : CitedInputs) {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ)
    (hf : ∀ n, VelAdm 7 W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ (7 : ℝ) * g v ≤ W)
    (hw : tcWeak volume f g) :
    Tendsto (fun n => tcDist (tcGain (f n)) (tcGain g)) atTop (𝓝 0) := by
  let A := fun n v => ENNReal.ofReal |Qplus (f n) (f n) v - Qplus g g v|
  let B := fun n v => ENNReal.ofReal
    (ang v * |Qplus g g v / tcDen (f n) v - tcGain g v|)
  have hA : Tendsto (fun n => ∫⁻ v, A n v) atTop (𝓝 0) :=
    tc_qplus_limit H hW f g hf hg hgb hw
  have hB : Tendsto (fun n => ∫⁻ v, B n v) atTop (𝓝 0) :=
    tc_den_error (fun n => (hf n).meas) hg
      (tc_qplus_int H hW (tc_adm_of_point hg hgb))
      (tc_nu_limit hW f g hf hg hgb hw)
  have h16 : Tendsto (fun n => ENNReal.ofReal 16 * (∫⁻ v, A n v))
      atTop (𝓝 0) := by
    convert tc_times_nat_zero hA 16 using 1
    ext n
    norm_num
  have ht : Tendsto (fun n => ENNReal.ofReal 16 * (∫⁻ v, A n v) +
      ∫⁻ v, B n v) atTop (𝓝 0) := by
    simpa only [zero_add] using h16.add hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro n
  change tcDist (tcGain (f n)) (tcGain g) ≤
    ENNReal.ofReal 16 * (∫⁻ v, A n v) + ∫⁻ v, B n v
  have hm : Measurable (fun v => ENNReal.ofReal 16 * A n v) :=
    measurable_const.mul
      (tc_abs_sub_meas (tc_qplus_meas (hf n).meas)
        (tc_qplus_meas hg)).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hm]
  apply lintegral_mono
  intro v
  have ha : 0 ≤ ang v := le_trans zero_le_one (tc_ang_one v)
  dsimp only [A, B]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := abs_sub_le (tcGain (f n) v)
    (Qplus g g v / tcDen (f n) v) (tcGain g v)
  apply (mul_le_mul_of_nonneg_left h ha).trans
  rw [mul_add]
  apply add_le_add _ le_rfl
  change ang v * |Qplus (f n) (f n) v / tcDen (f n) v -
    Qplus g g v / tcDen (f n) v| ≤ _
  rw [← sub_div]
  exact tc_div_bound _ _ _ (le_max_left _ _)

private lemma tc_gain_compact (H : CitedInputs) {W : ℝ} (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm 7 W (f n)) :
    (∀ n, Measurable (tcGain (f n))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        tcDist (tcGain (f (φ i))) (tcGain (f (φ j))) ≤ ENNReal.ofReal ε := by
  have hm (n : ℕ) : Measurable (tcGain (f n)) :=
    tc_gain_meas (hf n).meas
  obtain ⟨φ, g, hφ, hg, hgb, hw⟩ := tc_weak_compact hW f hf
  have ht := tc_gain_limit H hW (fun n => f (φ n)) g
    (fun n => hf _) hg hgb hw
  refine ⟨hm, φ, hφ, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))
  refine ⟨N, ?_⟩
  intro i hi j hj
  calc
    _ ≤ tcDist (tcGain (f (φ i))) (tcGain g) +
        tcDist (tcGain g) (tcGain (f (φ j))) :=
      tc_dist_triangle (hm _) (tc_gain_meas hg)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [tc_dist_symm (tcGain g)]
      exact add_le_add (hN i hi).le (hN j hj).le
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
        add_halves]

private lemma tc_small_subseq (H : CitedInputs) {G : ℕ → Vec3 → ℝ}
    (hG : ∀ n, IsNormal (G n))
    (hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, tcDist (G (φ i)) (G (φ j)) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hmoment⟩ := firstMoment_le
  have hC0 : 0 < C := by linarith
  let K := 256 * (1 + C * (1 + 1))
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := (ε / 3) / K
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : K * δ = ε / 3 := by
    dsimp [δ]
    exact mul_div_cancel₀ _ hK.ne'
  obtain ⟨W, hW, hcut⟩ := tc_uniform_cut H hδ
  have hev : ∀ᶠ n in atTop,
      entProd (G n) < min 1 (ENNReal.ofReal (δ ^ 2)) :=
    hD.eventually (gt_mem_nhds (lt_min zero_lt_one
      (ENNReal.ofReal_pos.mpr (by positivity))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let F := fun n : ℕ => G (N + n)
  have hF (n : ℕ) : IsNormal (F n) := hG _
  have hd (n : ℕ) : entProd (F n) ≤ 1 ∧
      entProd (F n) ≤ ENNReal.ofReal (δ ^ 2) :=
    le_min_iff.mp (hN (N + n) (by omega)).le
  have hchoose (n : ℕ) :
      ∃ f : Vec3 → ℝ, VelAdm 7 W f ∧ (∀ v, f v ≤ F n v) ∧
        tcDist (F n) f ≤ ENNReal.ofReal δ :=
    hcut (F n) (hF n) (hd n).1
  choose f hf hle hc using hchoose
  have hm (n : ℕ) : firstMoment (F n) ≤ C * (1 + 1) := by
    have h : ENNReal.ofReal (firstMoment (F n)) ≤
        ENNReal.ofReal (C * (1 + 1)) := by
      calc
        _ ≤ ENNReal.ofReal C * (1 + entProd (F n)) := hmoment _ (hF n)
        _ ≤ ENNReal.ofReal C * (1 + 1) := by
          have := (hd n).1
          gcongr
        _ = _ := by
          rw [ENNReal.ofReal_mul hC0.le,
            ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have herr (n : ℕ) :
      tcDist (F n) (tcGain (f n)) ≤ ENNReal.ofReal (ε / 3) := by
    have hvf : VelFin (f n) := ⟨7, by norm_num, W, hf n⟩
    apply (tc_gain_error (hF n) hvf (hle n) hδ (hd n).2 (hc n)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← hδK]
    dsimp only [K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (hm n) 1)
        (by norm_num)) hδ.le
  obtain ⟨hmeas, φ, hφ, hφc⟩ := tc_gain_compact H hW f hf
  obtain ⟨M, hM⟩ := hφc (ε / 3) (by positivity)
  refine ⟨fun n => N + φ (M + n), ?_, ?_⟩
  · intro i j hij
    have hh := hφ (show M + i < M + j by omega)
    exact Nat.add_lt_add_left hh N
  · intro i j
    let a := φ (M + i)
    let b := φ (M + j)
    change tcDist (F a) (F b) ≤ _
    have hab : tcDist (tcGain (f a)) (tcGain (f b)) ≤
        ENNReal.ofReal (ε / 3) :=
      hM (M + i) (by omega) (M + j) (by omega)
    have hb : tcDist (tcGain (f b)) (F b) ≤ ENNReal.ofReal (ε / 3) := by
      rw [tc_dist_symm]
      exact herr b
    calc
      tcDist (F a) (F b) ≤
          tcDist (F a) (tcGain (f a)) + tcDist (tcGain (f a)) (F b) :=
        tc_dist_triangle (hF a).meas (hmeas a)
      _ ≤ tcDist (F a) (tcGain (f a)) +
          (tcDist (tcGain (f a)) (tcGain (f b)) +
            tcDist (tcGain (f b)) (F b)) := by
        exact add_le_add le_rfl (tc_dist_triangle (hmeas a) (hmeas b))
      _ ≤ ENNReal.ofReal (ε / 3) +
          (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
        add_le_add (herr a) (add_le_add hab hb)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private lemma tc_diagonal (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ k : ℕ, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, P k (ψ (φ i)) (ψ (φ j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ∀ i ≥ k + 1, ∀ j ≥ k + 1, P k (φ i) (φ j) := by
  classical
  let I := {ψ : ℕ → ℕ // StrictMono ψ}
  have h' (k : ℕ) (ψ : I) :
      ∃ φ : I, ∀ i j, P k (ψ.val (φ.val i)) (ψ.val (φ.val j)) := by
    obtain ⟨φ, hφ, hp⟩ := h k ψ.val ψ.property
    exact ⟨⟨φ, hφ⟩, hp⟩
  choose step hstep using h'
  let S : ℕ → I := Nat.rec (motive := fun _ => I)
    ⟨id, strictMono_id⟩
    (fun k ψ => ⟨ψ.val ∘ (step k ψ).val,
      ψ.property.comp (step k ψ).property⟩)
  have hsucc (k i : ℕ) :
      (S (k + 1)).val i = (S k).val ((step k (S k)).val i) := by
    rfl
  have hnested (k n : ℕ) (hkn : k ≤ n) (i : ℕ) :
      ∃ j, (S n).val i = (S k).val j := by
    induction hkn generalizing i with
    | refl => exact ⟨i, rfl⟩
    | @step n _ ih =>
      rw [hsucc]
      exact ih _
  refine ⟨fun n => (S n).val n, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    change (S n).val n < (S (n + 1)).val (n + 1)
    rw [hsucc]
    apply (S n).property
    exact lt_of_lt_of_le (Nat.lt_succ_self n)
      ((step n (S n)).property.id_le (n + 1))
  · intro k i hi j hj
    obtain ⟨a, ha⟩ := hnested (k + 1) i hi i
    obtain ⟨b, hb⟩ := hnested (k + 1) j hj j
    change P k ((S i).val i) ((S j).val j)
    rw [ha, hb, hsucc, hsucc]
    exact hstep k (S k) a b

private lemma tc_weighted_integrable {g : Vec3 → ℝ} (hg : IsNormal g) :
    Integrable (fun v => ang v * g v) := by
  refine hg.fin.integrable_ang_cube.mono'
    (tc_ang_meas.mul hg.meas).aestronglyMeasurable ?_
  filter_upwards with v
  have ha := tc_ang_one v
  have ha0 : 0 ≤ ang v := by linarith
  have hg0 := hg.nonneg v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha0 hg0)]
  apply mul_le_mul_of_nonneg_right _ hg0
  have hsq : 1 ≤ ang v ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq ha0]

private lemma tc_enorm (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
  simpa only [edist_eq_enorm_sub, dist_eq_norm, sub_zero, Real.norm_eq_abs]
    using (edist_dist x (0 : ℝ))

private lemma tc_complete {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    (hc : ∀ k : ℕ, ∀ i ≥ k + 1, ∀ j ≥ k + 1,
      tcDist (G i) (G j) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    ∃ g : Vec3 → ℝ, Measurable g ∧ (∀ v, 0 ≤ g v) ∧
      Tendsto (fun n => tcDist (G n) g) atTop (𝓝 0) := by
  let F := fun n v => ang v * G n v
  have hp (n : ℕ) : MemLp (F n) 1 volume :=
    memLp_one_iff_integrable.mpr (tc_weighted_integrable (hG n))
  let u := fun n => (hp n).toLp (F n)
  have hu (n : ℕ) : ⇑(u n) =ᵐ[volume] F n := (hp n).coeFn_toLp
  have hed (i j : ℕ) : edist (u i) (u j) = tcDist (G i) (G j) := by
    rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
    · unfold tcDist
      apply lintegral_congr_ae
      filter_upwards [hu i, hu j] with v hi hj
      change ‖u i v - u j v‖ₑ = _
      rw [hi, hj, tc_enorm]
      dsimp only [F]
      rw [← mul_sub, abs_mul,
        abs_of_nonneg (le_trans zero_le_one (tc_ang_one v))]
    · exact (Lp.stronglyMeasurable (u i)).aestronglyMeasurable.sub
        (Lp.stronglyMeasurable (u j)).aestronglyMeasurable
  have hzero : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hcu : CauchySeq u := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := (hzero.eventually (gt_mem_nhds hε)).exists
    refine ⟨k + 1, ?_⟩
    intro i hi j hj
    rw [hed]
    exact lt_of_le_of_lt (hc k i hi j hj) hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcu
  let g : Vec3 → ℝ := fun v => max (L v) 0 / ang v
  have hLm : Measurable (⇑L : Vec3 → ℝ) :=
    (Lp.stronglyMeasurable L).measurable
  have hgm : Measurable g := (hLm.max measurable_const).div tc_ang_meas
  have hg0 (v : Vec3) : 0 ≤ g v :=
    div_nonneg (le_max_right _ _) (le_trans zero_le_one (tc_ang_one v))
  refine ⟨g, hgm, hg0, ?_⟩
  have ht : Tendsto (fun n => edist (u n) L) atTop (𝓝 0) := by
    simpa only [edist_dist, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro n
  change tcDist (G n) g ≤ edist (u n) L
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
  swap
  · exact (Lp.stronglyMeasurable (u n)).aestronglyMeasurable.sub
      (Lp.stronglyMeasurable L).aestronglyMeasurable
  unfold tcDist
  apply lintegral_mono_ae
  filter_upwards [hu n] with v hv
  change ENNReal.ofReal (ang v * |G n v - g v|) ≤ ‖u n v - L v‖ₑ
  rw [hv, tc_enorm]
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 < ang v := lt_of_lt_of_le zero_lt_one (tc_ang_one v)
  have hn := (hG n).nonneg v
  rw [← abs_of_pos ha, ← abs_mul, mul_sub]
  dsimp only [F, g]
  rw [mul_div_cancel₀ _ ha.ne']
  by_cases hv' : 0 ≤ L v
  · rw [max_eq_left hv']
  · rw [max_eq_right (le_of_not_ge hv'), sub_zero,
      abs_of_nonneg (mul_nonneg ha.le hn)]
    exact le_trans (by linarith : ang v * G n v ≤ ang v * G n v - L v)
      (le_abs_self _)

/-- The compactness: normal functions whose entropy production tends to zero have a subsequence that converges in the norm
with the weight `⟨v⟩`. -/
theorem normal_compact (H : CitedInputs) {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    (hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : Vec3 → ℝ), StrictMono φ ∧ Measurable g ∧ (∀ v, 0 ≤ g v) ∧
      Tendsto (fun n => ∫⁻ v, ENNReal.ofReal (ang v * |G (φ n) v - g v|)) atTop (𝓝 0) := by
  let P := fun k i j : ℕ =>
    tcDist (G i) (G j) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have hp (k : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, P k (ψ (φ i)) (ψ (φ j)) := by
    exact tc_small_subseq H (G := fun n => G (ψ n))
      (fun n => hG _) (hD.comp hψ.tendsto_atTop)
      (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  obtain ⟨φ, hφ, hc⟩ := tc_diagonal P hp
  obtain ⟨g, hg, h0, hlim⟩ :=
    tc_complete (G := fun n => G (φ n)) (fun n => hG _) hc
  exact ⟨φ, g, hφ, hg, h0, hlim⟩

private lemma tc_unweighted {G : ℕ → Vec3 → ℝ} {g : Vec3 → ℝ}
    (hlim : Tendsto (fun n => tcDist (G n) g) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ v, ENNReal.ofReal |G n v - g v|)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) ?_
  intro n
  unfold tcDist
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_left (abs_nonneg _) (tc_ang_one v))

private lemma tc_set_limits {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    {g : Vec3 → ℝ} (hg : Measurable g)
    (hlim : Tendsto (fun n => tcDist (G n) g) atTop (𝓝 0)) :
    Integrable g ∧ ∀ s : Set Vec3,
      Tendsto (fun n => ∫ v in s, G n v) atTop (𝓝 (∫ v in s, g v)) := by
  have hL := tc_unweighted hlim
  obtain ⟨n, hn⟩ := (hL.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))).exists
  have hi : Integrable (fun v => G n v - g v) := by
    refine ⟨((hG n).meas.sub hg).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hn
  have hgi : Integrable g := by
    apply ((hG n).integrable.sub hi).congr
    filter_upwards with v
    exact sub_sub_cancel (G n v) (g v)
  refine ⟨hgi, ?_⟩
  intro s
  have hreal :
      Tendsto (fun n => ∫ v, |G n v - g v|) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    simp only [Function.comp_def, ENNReal.toReal_zero] at ht
    apply ht.congr'
    filter_upwards with m
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun v => abs_nonneg (G m v - g v))
      (tc_abs_sub_meas (hG m).meas hg).aestronglyMeasurable).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
    (fun _ => norm_nonneg _) ?_
  intro m
  change ‖(∫ v in s, G m v) - ∫ v in s, g v‖ ≤ ∫ v, |G m v - g v|
  rw [← integral_sub (hG m).integrable.integrableOn hgi.integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  have hi' : Integrable (fun v => |G m v - g v|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((hG m).integrable.sub hgi).norm
  exact setIntegral_le_integral hi'
    (Eventually.of_forall fun v => abs_nonneg _)

private lemma tc_limit_mass_balls {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    {g : Vec3 → ℝ} (hg : Measurable g)
    (hlim : Tendsto (fun n => tcDist (G n) g) atTop (𝓝 0)) :
    Integrable g ∧ dens g = 1 ∧
      (3 / 4 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, g v) ∧
      (∀ U : Vec3, ∀ r < (1 : ℝ),
        (∫ v in Metric.closedBall U r, g v) ≤ 3 / 4) := by
  obtain ⟨hi, hs⟩ := tc_set_limits hG hg hlim
  refine ⟨hi, ?_, ?_, ?_⟩
  · have ht := hs univ
    simp only [Measure.restrict_univ] at ht
    have hm : Tendsto (fun n => ∫ v, G n v) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => (hG n).mass.symm
    exact tendsto_nhds_unique ht hm
  · exact ge_of_tendsto (hs (Metric.closedBall (0 : Vec3) 1))
      (Eventually.of_forall fun n => (hG n).ball)
  · intro U r hr
    exact le_of_tendsto (hs (Metric.closedBall U r))
      (Eventually.of_forall fun n => ((hG n).small_ball U hr).le)

private lemma tc_support_product {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v)
    (v w : Vec3) :
    (if 0 < g v then natMax v else 0) *
      (if 0 < g w then natMax w else 0) =
      if 0 < g v * g w then natMax v * natMax w else 0 := by
  by_cases hv : 0 < g v
  · by_cases hw : 0 < g w
    · simp [hv, hw, mul_pos hv hw]
    · have hw' : g w = 0 := le_antisymm (le_of_not_gt hw) (h0 w)
      simp [hw']
  · have hv' : g v = 0 := le_antisymm (le_of_not_gt hv) (h0 v)
    simp [hv']

private lemma tc_natMax_collision (v w : Vec3) (σ : Sphere2) :
    natMax v * natMax w =
      natMax (vPost v w σ.1) * natMax (wPost v w σ.1) := by
  have hσ : ‖σ.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have henergy :
      ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    unfold vPost wPost
    rw [parallelogram_law_with_norm ℝ, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖ / 2)]
    have h := parallelogram_law_with_norm ℝ v w
    nlinarith
  unfold natMax maxwellian
  simp only [sub_zero]
  rw [mul_mul_mul_comm, ← Real.exp_add,
    mul_mul_mul_comm (1 * (2 * Real.pi * natTemp) ^ (-(3 : ℝ) / 2))
      (Real.exp _), ← Real.exp_add]
  congr 2
  rw [← add_div, ← add_div, ← neg_add, ← neg_add, henergy]

private lemma tc_support_equilibrium {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v)
    (heq : ∀ᵐ q ∂collMeasure, tcPre g q = tcPost g q) :
    let b := fun v => if 0 < g v then natMax v else 0
    ∀ᵐ q ∂collMeasure, tcPre b q = tcPost b q := by
  intro b
  filter_upwards [heq] with q hq
  unfold tcPre tcPost at hq ⊢
  dsimp only [b]
  rw [tc_support_product h0, tc_support_product h0, hq,
    tc_natMax_collision _ _ q.2]

private lemma tc_zero_diss {g : Vec3 → ℝ} (hg : Measurable g)
    (h0 : ∀ v, 0 ≤ g v)
    (heq : ∀ᵐ q ∂collMeasure, tcPre g q = tcPost g q) :
    entProd g = 0 := by
  have hz : (∫⁻ q, ENNReal.ofReal (tcSpeed q) *
      dissipTerm (tcPre g q) (tcPost g q) ∂collMeasure) = 0 := by
    calc
      _ = ∫⁻ _q : TcCollision, (0 : ℝ≥0∞) ∂collMeasure := by
        apply lintegral_congr_ae
        filter_upwards [heq] with q hq
        rw [hq]
        by_cases hp : tcPost g q = 0
        · simp [dissipTerm, hp]
        · have hn : 0 < tcPost g q :=
            lt_of_le_of_ne (tc_post_nn h0 q) (Ne.symm hp)
          simp [dissipTerm, hp, hn.not_ge]
      _ = 0 := by simp
  rw [tc_diss_total hg] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private lemma tc_bounded_equilibrium (H : CitedInputs)
    {b : Vec3 → ℝ} (hb : Measurable b) (hb0 : ∀ v, 0 ≤ b v)
    (hbn : ∀ v, b v ≤ natMax v)
    (heq : ∀ᵐ q ∂collMeasure, tcPre b q = tcPost b q) :
    (∀ᵐ v : Vec3 ∂volume, b v = 0) ∨
      ∃ (a θ : ℝ) (U : Vec3), 0 < a ∧ 0 < θ ∧
        b =ᵐ[volume] maxwellian a U θ := by
  obtain ⟨p, hp, W, hw⟩ := isNormal_natMax.fin
  let M := max W 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * b v ≤ M := by
    have h := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
      (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |natMax v|))
    filter_upwards [h] with v hv
    have ha : 0 < ang v := lt_of_lt_of_le zero_lt_one (tc_ang_one v)
    have hle : ENNReal.ofReal (ang v ^ p * |natMax v|) ≤
        ENNReal.ofReal M :=
      (hv.trans hw.bound).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    apply le_trans _ ((ENNReal.ofReal_le_ofReal_iff hM).mp hle)
    exact mul_le_mul_of_nonneg_left
      ((hbn v).trans (le_abs_self _)) (by positivity)
  let S := {v : Vec3 | ang v ^ p * b v ≤ M}
  let B := S.indicator b
  have hS : MeasurableSet S :=
    measurableSet_le ((tc_ang_meas.pow_const p).mul hb) measurable_const
  have hBm : Measurable B := hb.indicator hS
  have hBe : B =ᵐ[volume] b := by
    filter_upwards [hbound] with v hv
    exact Set.indicator_of_mem hv b
  have hBb (v : Vec3) : 0 ≤ B v ∧ ang v ^ p * B v ≤ M := by
    by_cases hv : v ∈ S
    · rw [show B v = b v from Set.indicator_of_mem hv b]
      exact ⟨hb0 v, hv⟩
    · rw [show B v = 0 from Set.indicator_of_notMem hv b, mul_zero]
      exact ⟨le_rfl, hM⟩
  have hL : Tendsto (fun _n : ℕ => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |tcLift b q.1 q.2 - tcLift B q.1 q.2| ∂stMeasure)
      atTop (𝓝 0) := by
    have hz : (∫⁻ q : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |tcLift b q.1 q.2 - tcLift B q.1 q.2|
          ∂stMeasure) = 0 := by
      calc
        _ = ∫⁻ _q : ℝ × Torus1 × Vec3, (0 : ℝ≥0∞) ∂stMeasure := by
          apply lintegral_congr_ae
          filter_upwards [tc_vel_mp.quasiMeasurePreserving.ae hBe] with q hq
          change B q.2.2 = b q.2.2 at hq
          simp [tcLift, hq]
        _ = 0 := by simp
    simp only [hz]
    exact tendsto_const_nhds
  have hd : Tendsto (fun _n : ℕ => ∫⁻ t in Ioo (0 : ℝ) 1,
      dissipation1D (tcLift b t)) atTop (𝓝 0) := by
    have hz (t : ℝ) : dissipation1D (tcLift b t) = 0 := by
      have h := tc_zero_diss hb hb0 heq
      unfold dissipation1D tcLift
      simp only [lintegral_const, measure_univ, mul_one]
      exact h
    simp only [hz, lintegral_zero]
    exact tendsto_const_nhds
  have hlocal := local_maxwellian_of_zero_dissipation H.maxwellians hp hM
    (fun _ => tcLift b) (tcLift B)
    (fun _ => tc_lift_meas hb) (tc_lift_meas hBm)
    (fun _ _ z => hb0 z.2) (fun _ z => hBb z.2) hL hd
  haveI : NeZero txMeasure := ⟨by
    intro h
    have hu := txMeasure_univ
    rw [h] at hu
    simp at hu⟩
  obtain ⟨tx, htx⟩ := hlocal.exists
  rcases htx with hz | ⟨a, θ, U, ha, hθ, he⟩
  · left
    filter_upwards [hBe, hz] with v hv hv'
    exact hv.symm.trans hv'
  · right
    exact ⟨a, θ, U, ha, hθ, hBe.symm.trans he⟩

private lemma tc_equilibrium_pos (H : CitedInputs)
    {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (hm : dens g = 1)
    (heq : ∀ᵐ q ∂collMeasure, tcPre g q = tcPost g q) :
    ∀ᵐ v : Vec3 ∂volume, 0 < g v := by
  let b := fun v => if 0 < g v then natMax v else 0
  have hb : Measurable b :=
    Measurable.ite (measurableSet_lt measurable_const hg)
      isNormal_natMax.meas measurable_const
  have hb0 (v : Vec3) : 0 ≤ b v := by
    dsimp only [b]
    split
    · exact isNormal_natMax.nonneg v
    · exact le_rfl
  have hbn (v : Vec3) : b v ≤ natMax v := by
    dsimp only [b]
    split
    · exact le_rfl
    · exact isNormal_natMax.nonneg v
  have hbe : ∀ᵐ q ∂collMeasure, tcPre b q = tcPost b q :=
    tc_support_equilibrium h0 heq
  rcases tc_bounded_equilibrium H hb hb0 hbn hbe with
    hz | ⟨a, θ, U, ha, hθ, hM⟩
  · have hg0 : g =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hz] with v hv
      by_contra hne
      have hp : 0 < g v := lt_of_le_of_ne (h0 v) (Ne.symm hne)
      have hn : 0 < natMax v := by
        unfold natMax maxwellian
        have := natTemp_pos
        positivity
      change (if 0 < g v then natMax v else 0) = 0 at hv
      rw [if_pos hp] at hv
      exact hn.ne' hv
    have hmass : dens g = 0 := by
      unfold dens
      rw [integral_congr_ae hg0, integral_zero]
    exact False.elim (zero_ne_one (hmass.symm.trans hm))
  · filter_upwards [hM] with v hv
    by_contra hne
    have hp : 0 < maxwellian a U θ v := by
      unfold maxwellian
      positivity
    change (if 0 < g v then natMax v else 0) = maxwellian a U θ v at hv
    rw [if_neg hne] at hv
    exact hp.ne hv

private lemma tc_limit_collision {G : ℕ → Vec3 → ℝ}
    (hG : ∀ n, IsNormal (G n))
    (hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0))
    {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (hL : Tendsto (fun n => ∫⁻ v, ENNReal.ofReal |G n v - g v|)
      atTop (𝓝 0)) :
    ∀ᵐ q ∂collMeasure, tcPre g q = tcPost g q := by
  -- the gap tends to zero
  obtain ⟨C, hC, hmoment⟩ := firstMoment_le
  have hC0 : 0 < C := by linarith
  have hgap : Tendsto (fun n => tcGap (G n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with h | h
      · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
    set K : ℝ := 4 * (1 + C * (1 + 1)) with hK
    have hK0 : 0 < K := by positivity
    have hδ : 0 < r / K := by positivity
    have hev : ∀ᶠ n in atTop, entProd (G n) < min 1 (ENNReal.ofReal ((r / K) ^ 2)) :=
      hD.eventually (gt_mem_nhds (lt_min zero_lt_one (ENNReal.ofReal_pos.mpr (by positivity))))
    filter_upwards [hev] with n hn
    obtain ⟨h1, h2⟩ := le_min_iff.mp hn.le
    have hm : firstMoment (G n) ≤ C * (1 + 1) := by
      have h : ENNReal.ofReal (firstMoment (G n)) ≤ ENNReal.ofReal (C * (1 + 1)) := by
        refine (hmoment (G n) (hG n)).trans ?_
        rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_add zero_le_one zero_le_one, ENNReal.ofReal_one]
        exact mul_le_mul' le_rfl (add_le_add le_rfl h1)
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    refine (tc_gap_bound (hG n) hδ h2).trans ((ENNReal.ofReal_le_ofReal ?_).trans hrε)
    calc 4 * (1 + firstMoment (G n)) * (r / K) ≤ K * (r / K) := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          rw [hK]; linarith
      _ = r := by field_simp
  -- a subsequence that converges almost everywhere
  have hme : TendstoInMeasure volume G atTop g := by
    have hn : Tendsto (fun n => eLpNorm (G n - g) 1 volume) atTop (𝓝 0) := by
      refine hL.congr fun n => ?_
      rw [eLpNorm_one_eq_lintegral_eNorm ((hG n).meas.sub hg).aestronglyMeasurable]
      refine lintegral_congr fun v => ?_
      rw [Real.enorm_eq_ofReal_abs]; rfl
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    all_goals
      first
      | exact one_ne_zero
      | exact fun n => (hG n).meas.aestronglyMeasurable
      | exact hg.aestronglyMeasurable
      | exact hn
  obtain ⟨φ, hφ, hconv⟩ := hme.exists_seq_tendsto_ae
  have hpre : ∀ᵐ q : TcCollision ∂collMeasure, Tendsto (fun n => G (φ n) q.1.1) atTop (𝓝 (g q.1.1)) ∧
      Tendsto (fun n => G (φ n) q.1.2) atTop (𝓝 (g q.1.2)) := by
    unfold collMeasure
    have h1 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3)) |>.ae hconv
    have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3)) |>.ae hconv
    exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)
  have hdeg : ∀ q : TcCollision, q.1.1 = q.1.2 → tcPre g q = tcPost g q := by
    intro q hq
    have e1 : vPost q.1.1 q.1.2 q.2.1 = q.1.1 := by
      unfold vPost; rw [← hq, sub_self, norm_zero, zero_div, zero_smul, add_zero, ← two_smul ℝ q.1.1, smul_smul]; norm_num
    have e2 : wPost q.1.1 q.1.2 q.2.1 = q.1.1 := by
      unfold wPost; rw [← hq, sub_self, norm_zero, zero_div, zero_smul, sub_zero, ← two_smul ℝ q.1.1, smul_smul]; norm_num
    unfold tcPre tcPost
    rw [e1, e2, ← hq]
  have hlim : ∀ᵐ q : TcCollision ∂collMeasure, ENNReal.ofReal |tcIn g q - tcOut g q| ≤
      liminf (fun n => ENNReal.ofReal |tcIn (G (φ n)) q - tcOut (G (φ n)) q|) atTop := by
    filter_upwards [hpre, ts_ae_post hconv] with q h1 h2
    by_cases hq : q.1.1 = q.1.2
    · have h3 := hdeg q hq
      have h4 : tcIn g q - tcOut g q = 0 := by unfold tcIn tcOut; rw [h3, sub_self]
      rw [h4, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
    · obtain ⟨h3, h4⟩ := h2 hq
      have h5 : Tendsto (fun n => tcIn (G (φ n)) q - tcOut (G (φ n)) q) atTop (𝓝 (tcIn g q - tcOut g q)) :=
        ((h1.1.mul h1.2).const_mul (tcSpeed q)).sub ((h3.mul h4).const_mul (tcSpeed q))
      exact ((ENNReal.continuous_ofReal.tendsto _).comp h5.abs).liminf_eq.ge
  have hzero : (∫⁻ q, ENNReal.ofReal |tcIn g q - tcOut g q| ∂collMeasure) = 0 := by
    have hmn : ∀ n, Measurable fun q : TcCollision => ENNReal.ofReal |tcIn (G (φ n)) q - tcOut (G (φ n)) q| := fun n =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((tc_in_meas (hG _).meas).sub (tc_out_meas (hG _).meas)))
    have h1 := (lintegral_mono_ae hlim).trans (lintegral_liminf_le hmn)
    have h2 : Tendsto (fun n => ∫⁻ q, ENNReal.ofReal |tcIn (G (φ n)) q - tcOut (G (φ n)) q| ∂collMeasure) atTop (𝓝 0) :=
      hgap.comp hφ.tendsto_atTop
    rw [h2.liminf_eq] at h1
    exact le_antisymm h1 bot_le
  have hmg : Measurable fun q : TcCollision => ENNReal.ofReal |tcIn g q - tcOut g q| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((tc_in_meas hg).sub (tc_out_meas hg)))
  filter_upwards [(lintegral_eq_zero_iff hmg).1 hzero] with q hq
  by_cases hv : q.1.1 = q.1.2
  · exact hdeg q hv
  · have h1 : |tcIn g q - tcOut g q| ≤ 0 := ENNReal.ofReal_eq_zero.1 hq
    have h2 : tcIn g q - tcOut g q = 0 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    have h3 : 0 < tcSpeed q := norm_pos_iff.2 (sub_ne_zero.2 hv)
    have h4 : tcSpeed q * (tcPre g q - tcPost g q) = 0 := by unfold tcIn tcOut at h2; linarith
    have h5 := (mul_eq_zero.1 h4).resolve_left h3.ne'
    linarith

private lemma tc_equilibrium_gaussian (H : CitedInputs)
    {g : Vec3 → ℝ} (hg : Measurable g) (hi : Integrable g)
    (hm : dens g = 1) (hp : ∀ᵐ v : Vec3 ∂volume, 0 < g v)
    (heq : ∀ᵐ q ∂collMeasure, tcPre g q = tcPost g q) :
    ∃ (a θ : ℝ) (U : Vec3), 0 < a ∧ 0 < θ ∧
      g =ᵐ[volume] maxwellian a U θ := by
  have hlog : ∀ᵐ q : TcCollision ∂collMeasure,
      Real.log (g (vPost q.1.1 q.1.2 q.2.1)) +
        Real.log (g (wPost q.1.1 q.1.2 q.2.1)) =
      Real.log (g q.1.1) + Real.log (g q.1.2) := by
    have hfirst : ∀ᵐ z : Vec3 × Vec3 ∂volume.prod volume, 0 < g z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hp
    have hsecond : ∀ᵐ z : Vec3 × Vec3 ∂volume.prod volume, 0 < g z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hp
    have hpre : ∀ᵐ q : TcCollision ∂collMeasure, 0 < tcPre g q := by
      have hh : ∀ᵐ z : Vec3 × Vec3 ∂volume.prod volume, 0 < g z.1 * g z.2 := by
        filter_upwards [hfirst, hsecond] with z hz hz'
        exact mul_pos hz hz'
      exact Measure.quasiMeasurePreserving_fst.ae hh
    filter_upwards [heq, hpre] with q hq hq'
    have hpost : 0 < tcPost g q := hq ▸ hq'
    simp only [tcPre, tcPost] at hq hq' hpost
    have h₁ := mul_ne_zero_iff.mp hq'.ne'
    have h₂ := mul_ne_zero_iff.mp hpost.ne'
    rw [← Real.log_mul h₂.1 h₂.2, ← Real.log_mul h₁.1 h₁.2, hq]
  obtain ⟨a, c, b, habc⟩ := H.maxwellians.collision_invariant
    (fun v => Real.log (g v)) hg.log hlog
  let F := fun v : Vec3 => Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2)
  have he : g =ᵐ[volume] F := by
    filter_upwards [hp, habc] with v hv h
    dsimp only [F]
    rw [← h, Real.exp_log hv]
  have hFi : Integrable F := hi.congr he
  have hFm : (∫ v, F v) = 1 := (integral_congr_ae he).symm.trans hm
  have hc : c < 0 := by
    by_contra hc'
    have hc0 := le_of_not_gt hc'
    have hneg : (∫ v : Vec3, F (-v)) = 1 := by
      rw [integral_neg_eq_self, hFm]
    have hni : Integrable (fun v : Vec3 => F (-v)) := by
      by_contra h
      rw [integral_undef h] at hneg
      exact zero_ne_one hneg
    have hl (v : Vec3) : Real.exp a ≤ F v + F (-v) := by
      have hn := mul_nonneg hc0 (sq_nonneg ‖v‖)
      dsimp only [F]
      rw [inner_neg_right, norm_neg]
      rcases le_total 0 (inner ℝ b v) with hb | hb
      · exact le_add_of_le_of_nonneg
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by linarith))
    have hci : Integrable (fun _v : Vec3 => Real.exp a) := by
      refine (hFi.add hni).mono' measurable_const.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hl v
    have hconst := hci.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hconst
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      lintegral_const, Real.volume_univ] at hconst
    have hn : ENNReal.ofReal (Real.exp a) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne'
    simp [ENNReal.mul_top, hn] at hconst
  let θ := -1 / (2 * c)
  have hθ : 0 < θ := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  let U := θ • b
  let A := (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hA : 0 < A := by dsimp [A]; positivity
  let m := Real.exp (a + ‖U‖ ^ 2 / (2 * θ)) / A
  have hm' : 0 < m := div_pos (Real.exp_pos _) hA
  have hcθ : c = -1 / (2 * θ) := by
    dsimp only [θ]
    field_simp
  refine ⟨m, θ, U, hm', hθ, he.trans (Eventually.of_forall ?_)⟩
  intro v
  change Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2) =
    m * A * Real.exp (-‖v - U‖ ^ 2 / (2 * θ))
  dsimp only [m]
  rw [div_mul_cancel₀ _ hA.ne', ← Real.exp_add]
  congr 1
  have hinner : inner ℝ v U = θ * inner ℝ b v := by
    dsimp only [U]
    rw [real_inner_smul_right, real_inner_comm]
  rw [norm_sub_sq_real, hinner, hcθ]
  field_simp
  <;> ring

private lemma tc_limit_maxwellian (H : CitedInputs)
    {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    (hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0))
    {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (hi : Integrable g) (hm : dens g = 1)
    (hL : Tendsto (fun n => ∫⁻ v, ENNReal.ofReal |G n v - g v|)
      atTop (𝓝 0)) :
    ∃ (a θ : ℝ) (U : Vec3), 0 < a ∧ 0 < θ ∧
      g =ᵐ[volume] maxwellian a U θ := by
  have heq := tc_limit_collision hG hD hg h0 hL
  have hp := tc_equilibrium_pos H hg h0 hm heq
  exact tc_equilibrium_gaussian H hg hi hm hp heq

/-- The limit is `M^♮`. -/
theorem normal_limit (H : CitedInputs) {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    (hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0)) {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (hlim : Tendsto (fun n => ∫⁻ v, ENNReal.ofReal (ang v * |G n v - g v|)) atTop (𝓝 0)) : g =ᵐ[volume] natMax := by
  obtain ⟨hi, hm, hb, hs⟩ := tc_limit_mass_balls hG hg hlim
  obtain ⟨a, θ, U, ha, hθ, hM⟩ :=
    tc_limit_maxwellian H hG hD hg h0 hi hm (tc_unweighted hlim)
  exact tc_rigidity hi hm hb hs hθ hM

private lemma tc_wInt_limit {G : ℕ → Vec3 → ℝ} (hG : ∀ n, IsNormal (G n))
    {g : Vec3 → ℝ} (heq : g =ᵐ[volume] natMax)
    (hlim : Tendsto (fun n => tcDist (G n) g) atTop (𝓝 0)) :
    Tendsto (fun n => wInt 1 (fun v => G n v - natMax v)) atTop (𝓝 0) := by
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simp only [Function.comp_def, ENNReal.toReal_zero] at hreal
  apply hreal.congr'
  filter_upwards with n
  have he : tcDist (G n) g = tcDist (G n) natMax := by
    unfold tcDist
    apply lintegral_congr_ae
    filter_upwards [heq] with v hv
    rw [hv]
  rw [he]
  unfold tcDist wInt
  simp only [Real.rpow_one]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · filter_upwards with v
    exact mul_nonneg (le_trans zero_le_one (tc_ang_one v)) (abs_nonneg _)
  · exact (tc_ang_meas.mul
      (tc_abs_sub_meas (hG n).meas isNormal_natMax.meas)).aestronglyMeasurable

/-- **Lemma 7.4.** For every `κ > 0` there is `δ > 0` such that `∫ ⟨v⟩ |g - M^♮| dv ≤ κ` for all normal `g` with `𝔇(g) ≤ δ`. -/
theorem close_natMax (H : CitedInputs) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ → wInt 1 (fun v => g v - natMax v) ≤ κ := by
  by_contra h
  push_neg at h
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) :
      ∃ g : Vec3 → ℝ, IsNormal g ∧ entProd g ≤ ENNReal.ofReal (δ n) ∧
        κ < wInt 1 (fun v => g v - natMax v) :=
    h (δ n) (hδ n)
  choose G hG hd hfar using hex
  have hD : Tendsto (fun n => entProd (G n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hδlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) hd
  obtain ⟨φ, g, hφ, hg, h0, hlim⟩ := normal_compact H hG hD
  have hsub : ∀ n, IsNormal (G (φ n)) := fun n => hG _
  have hDsub : Tendsto (fun n => entProd (G (φ n))) atTop (𝓝 0) :=
    hD.comp hφ.tendsto_atTop
  have heq : g =ᵐ[volume] natMax :=
    normal_limit H (G := fun n => G (φ n)) hsub hDsub hg h0 hlim
  have ht := tc_wInt_limit (G := fun n => G (φ n)) hsub heq hlim
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hκ)).exists
  exact (hfar (φ n)).not_ge (le_of_lt hn)

end GasFollowsEuler
