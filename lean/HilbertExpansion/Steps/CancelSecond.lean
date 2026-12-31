-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelBd

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the second integral in (3.12)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma cs_meas {α : Type*} [MeasurableSpace α] {x y : α → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => mDist (x z) (y z) := by
  unfold mDist
  exact (((hx.sub hy).pow_const 2).div hy).min (continuous_abs.measurable.comp (hx.sub hy))

/-- The weighted entropy density is integrable. -/
private lemma cs_rel_int {g F : Vec3 → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : VelFin g) (hFm : Measurable F) (hF : ∀ v, 0 < F v)
    (iF : Integrable fun v => ang v * |F v|) (hlog : ∀ v, |Real.log (F v)| ≤ L * ang v ^ 2) :
    Integrable fun v => ang v * relDensity (g v) (F v) := by
  have i1 := hg.integrable_mul_log.norm
  have i2 := hg.integrable_ang_cube.const_mul (L + 1)
  have hm : Measurable fun v => ang v * relDensity (g v) (F v) := by
    unfold relDensity
    exact ErrDenseAux.measurable_ang.mul (((hg.meas.mul (Real.measurable_log.comp (hg.meas.div hFm))).sub hg.meas).add hFm)
  refine ((i1.add i2).add iF).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  show ‖ang v * relDensity (g v) (F v)‖ ≤ ‖ang v ^ 2 * (g v * Real.log (g v))‖ + (L + 1) * (ang v ^ 3 * g v) + ang v * |F v|
  have a1 := one_le_ang v
  have a0 : 0 ≤ ang v := by linarith
  have g0 := hg.nonneg v
  rw [lb_rel g0 (hF v), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hF v)]
  have e : ang v * (g v * (Real.log (g v) - Real.log (F v)) - g v + F v) =
      ang v * (g v * Real.log (g v)) + (-(ang v * g v * Real.log (F v))) + (-(ang v * g v)) + ang v * F v := by ring
  rw [e]
  have b1 : |ang v * (g v * Real.log (g v))| ≤ |ang v ^ 2 * (g v * Real.log (g v))| := by
    rw [abs_mul, abs_mul (ang v ^ 2), abs_of_nonneg a0, abs_of_nonneg (pow_nonneg a0 2)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ a1 (by norm_num)) (abs_nonneg _)
  have b2 : |(-(ang v * g v * Real.log (F v)))| ≤ L * (ang v ^ 3 * g v) := by
    rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg a0 g0)]
    have := mul_le_mul_of_nonneg_left (hlog v) (mul_nonneg a0 g0)
    linarith only [this]
  have b3 : |(-(ang v * g v))| ≤ ang v ^ 3 * g v := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg a0 g0)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ a1 (by norm_num)) g0
  have b4 : |ang v * F v| = ang v * F v := abs_of_nonneg (mul_nonneg a0 (hF v).le)
  have c1 := abs_add_le (ang v * (g v * Real.log (g v)) + (-(ang v * g v * Real.log (F v))) + (-(ang v * g v))) (ang v * F v)
  have c2 := abs_add_three (ang v * (g v * Real.log (g v))) (-(ang v * g v * Real.log (F v))) (-(ang v * g v))
  linarith only [b1, b2, b3, b4, c1, c2]

/-- The numbers at the end. -/
private lemma cs_numbers {C₁ ε T c H t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hc : 0 ≤ c) (ht : 0 ≤ t) {R : ℝ} (hR : 0 ≤ R) (q : ℕ)
    (hT : T = C₁ * ε * R ^ q) (hH : H ≤ c * R ^ 7 * t) : 480 * T ^ 2 * H ≤ 480 * C₁ ^ 2 * c * (ε * R ^ (2 * q + 7)) * t := by
  have h1 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 480 * T ^ 2)
  have h2 : 480 * T ^ 2 * (c * R ^ 7 * t) = ε * (480 * C₁ ^ 2 * c * (ε * R ^ (2 * q + 7)) * t) := by
    rw [hT]
    ring
  have h3 : 0 ≤ 480 * C₁ ^ 2 * c * (ε * R ^ (2 * q + 7)) * t := by
    have := hε.1.le
    positivity
  have h4 := mul_le_mul_of_nonneg_right hε.2 h3
  linarith only [h1, h2, h4]

/-- The second integral in (3.12), with `logMean_remainder`. -/
theorem cn_second {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) (Cb Kn C2 C4 : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ),
      CnData Cb Kn C2 C4 q b ε N P g a V ϑ →
        |∫ z, cnJ P.ψ g (P.locGas a V ϑ) z ∂collMeasure| ≤ C * (ε * (ε ^ (-b)) ^ (2 * q + 7)) * P.tt ε N g := by
  by_cases hCb : 1 ≤ Cb
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Cb hCb⟩
  by_cases hKn : 1 ≤ Kn
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Kn hKn⟩
  obtain ⟨L, hL, hmain⟩ := bd_main hCb hKn q C2 C4 hb N
  obtain ⟨C₁, hC₁, hdiff⟩ := collDiff_le K q
  obtain ⟨L', hL', hloc⟩ := lb_locGas hCb
  obtain ⟨c, hc⟩ : ∃ c, c = 36 * (2 * (4 * |C2| + L) * L + L ^ 2) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    have k1 := mul_nonneg (by linarith [abs_nonneg C2] : 0 ≤ 2 * (4 * |C2| + L)) (by linarith : 0 ≤ L)
    have k2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    rw [hc]
    linarith
  have hCc : 1 ≤ C₁ ^ 2 * c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₁) hc1
  refine ⟨480 * C₁ ^ 2 * c, by linarith, fun ε hε δ P hP g a V ϑ D => ?_⟩
  have hgas : ∀ v, 0 ≤ P.gas v := fun v => (mul_pos (gas_nonneg hm hP.box v) (Real.exp_pos _)).le
  obtain ⟨iF, iG, iG1, eF, eG1, eG⟩ := hmain ε hε P g a V ϑ hP.meas hgas D
  have hCb0 : 0 < Cb⁻¹ := by positivity
  have fF := cn_fine_loc (P := P) V (hCb0.trans_le D.a_lo) (hCb0.trans_le D.t_lo) hP.meas D.psi
  have hF0 := cn_loc_pos P V (hCb0.trans_le D.a_lo) (hCb0.trans_le D.t_lo)
  have hcoll := cn_loc_coll P a V ϑ
  obtain ⟨_, hlo⟩ := hloc P a V ϑ hP.meas (fun v => (D.psi v).trans (by norm_num)) ⟨D.a_lo, D.a_hi, D.V_le, D.t_lo, D.t_hi⟩
  have hlog : ∀ v, |Real.log (P.locGas a V ϑ v)| ≤ L' * ang v ^ 2 := fun v => by
    obtain ⟨h1, h2, h3⟩ := hlo v
    have h4 := Real.log_le_self h1.le
    have h5 : L' ≤ L' * ang v ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_le_ang v))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have irel := cs_rel_int (by linarith) D.fin fF.meas hF0 iF hlog
  have hrel := D.rel
  have fg := cn_fine_of_fin D.fin
  have hR1 := one_le_R hb.le hε
  have hS : MeasurableSet (ballB (ε ^ (-b)) g) := lb_ball_meas _ _
  have ht0 : 0 ≤ P.tt ε N g := lb_tt_nonneg hε.1.le N g
  have hd1 : ∀ z : (Vec3 × Vec3) × Sphere2, |cnD P.ψ z| ≤ 1 / 2 := fun z => D.half z.1.1 z.1.2 z.2
  have hd2 : ∀ z : (Vec3 × Vec3) × Sphere2, |cnD P.ψ z| ≤ C₁ * ε * (ε ^ (-b)) ^ q := fun z =>
    (hdiff ε hε b hb m B δ P hP z.1.1 z.1.2 z.2).2
  obtain ⟨F, hF⟩ : ∃ F, F = P.locGas a V ϑ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = ballB (ε ^ (-b)) g := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = P.tt ε N g := ⟨_, rfl⟩
  rw [← hF, ← hSd, ← hR, ← ht] at hrel
  rw [← hF, ← hSd, ← ht] at eG1
  rw [← hF, ← ht] at eG
  rw [← hF] at iF iG iG1 eF fF hF0 hcoll irel
  rw [← hSd] at iG1 hS
  rw [← ht] at ht0
  rw [← hF, ← hR, ← ht]
  rw [← hR] at hR1 hd2
  clear hF hSd hR ht hlog hlo
  obtain ⟨T, hT⟩ : ∃ T, T = C₁ * ε * R ^ q := ⟨_, rfl⟩
  rw [← hT] at hd2
  have hg0 := fg.nonneg
  have hFm := fF.meas
  have mG : Measurable fun v => g v - F v := fg.meas.sub hFm
  -- the distance of `g` and `F_b`
  have mM : Measurable fun v => mDist (g v) (F v) := cs_meas fg.meas hFm
  have m0 : ∀ v, 0 ≤ mDist (g v) (F v) := fun v => mDist_nonneg (hF0 v).le
  have mle : ∀ v, mDist (g v) (F v) ≤ |g v - F v| := fun v => min_le_right _ _
  have iM : Integrable fun v => ang v * |mDist (g v) (F v)| := by
    refine iG.mono' (ErrDenseAux.measurable_ang.mul (continuous_abs.measurable.comp mM)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _)), abs_of_nonneg (m0 v)]
    exact mul_le_mul_of_nonneg_left (mle v) (ang_pos v).le
  have eM : (∫ v, ang v * |mDist (g v) (F v)|) ≤ (4 * |C2| + L) * (R ^ 7 * t) := by
    have i5 : Integrable (S.indicator fun v => ang v * relDensity (g v) (F v)) := irel.indicator hS
    have h1 : (∫ v, ang v * |mDist (g v) (F v)|) ≤ 4 * (∫ v, S.indicator (fun v => ang v * relDensity (g v) (F v)) v) +
        ∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v| := by
      rw [← integral_const_mul, ← integral_add (i5.const_mul 4) iG1]
      refine integral_mono iM ((i5.const_mul 4).add iG1) fun v => ?_
      show ang v * |mDist (g v) (F v)| ≤ 4 * S.indicator (fun v => ang v * relDensity (g v) (F v)) v + ang v * |Sᶜ.indicator (fun v => g v - F v) v|
      rw [abs_of_nonneg (m0 v)]
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv), abs_zero, mul_zero, add_zero]
        have := mul_le_mul_of_nonneg_left (bd_dist_rel (hg0 v) (hF0 v)) (ang_pos v).le
        linarith only [this]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem (Set.mem_compl hv), mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (mle v) (ang_pos v).le
    rw [integral_indicator hS] at h1
    have h2 : 0 ≤ R ^ 7 * t := mul_nonneg (pow_nonneg (by linarith) 7) ht0
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self C2) h2
    have h4 : t ≤ R ^ 7 * t := le_mul_of_one_le_left ht0 (one_le_pow₀ hR1)
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ L)
    linarith only [h1, hrel, eG1, h3, h5]
  -- the integral of the distance of the products
  have one : ∀ z : (Vec3 × Vec3) × Sphere2, |(fun _ : (Vec3 × Vec3) × Sphere2 => (1 : ℝ)) z| ≤ 1 := fun z => by simp
  obtain ⟨j1, b1⟩ := bd_bilin mM hFm measurable_const one iM iF
  obtain ⟨j2, b2⟩ := bd_bilin hFm mM measurable_const one iF iM
  have mA : Measurable fun v => |g v - F v| := continuous_abs.measurable.comp mG
  have iA : Integrable fun v => ang v * |(|g v - F v|)| := by simpa only [abs_abs] using iG
  obtain ⟨j3, b3⟩ := bd_bilin mA mA measurable_const one iA iA
  simp only [mul_one, abs_abs] at j1 b1 j2 b2 j3 b3
  have hX0 : ∀ z, 0 ≤ cnX g z := fun z => mul_nonneg (hg0 _) (hg0 _)
  have hY0 : ∀ z, 0 ≤ cnY g z := fun z => mul_nonneg (hg0 _) (hg0 _)
  have hXF : ∀ z, 0 < cnX F z := fun z => mul_pos (hF0 _) (hF0 _)
  have hYF : ∀ z, 0 < cnY F z := fun z => mul_pos (hF0 _) (hF0 _)
  have hle : ∀ z : (Vec3 × Vec3) × Sphere2, cnR z * mDist (cnX g z) (cnX F z) ≤
      9 * (‖z.1.1 - z.1.2‖ * (mDist (g z.1.1) (F z.1.1) * F z.1.2) + ‖z.1.1 - z.1.2‖ * (F z.1.1 * mDist (g z.1.2) (F z.1.2)) +
        ‖z.1.1 - z.1.2‖ * (|g z.1.1 - F z.1.1| * |g z.1.2 - F z.1.2|)) := fun z => by
    have h1 := mul_le_mul_of_nonneg_left (bd_dist_mul (x := g z.1.1) (y := g z.1.2) (hF0 z.1.1) (hF0 z.1.2)) (norm_nonneg (z.1.1 - z.1.2))
    show ‖z.1.1 - z.1.2‖ * mDist (g z.1.1 * g z.1.2) (F z.1.1 * F z.1.2) ≤ _
    linarith only [h1]
  have hnn : ∀ z : (Vec3 × Vec3) × Sphere2, 0 ≤ cnR z * mDist (cnX g z) (cnX F z) := fun z =>
    mul_nonneg (norm_nonneg _) (mDist_nonneg (hXF z).le)
  have iH : Integrable (fun z => cnR z * mDist (cnX g z) (cnX F z)) collMeasure := by
    refine (((j1.add j2).add j3).const_mul 9).mono' (cn_meas_R.mul (cs_meas (cn_meas_X fg.meas) (cn_meas_X hFm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact hle z
  have eH : (∫ z, cnR z * mDist (cnX g z) (cnX F z) ∂collMeasure) ≤ c * R ^ 7 * t := by
    have h1 := integral_mono iH (((j1.add j2).add j3).const_mul 9) hle
    have h4 : (∫ z : (Vec3 × Vec3) × Sphere2, 9 * (‖z.1.1 - z.1.2‖ * (mDist (g z.1.1) (F z.1.1) * F z.1.2) +
        ‖z.1.1 - z.1.2‖ * (F z.1.1 * mDist (g z.1.2) (F z.1.2)) + ‖z.1.1 - z.1.2‖ * (|g z.1.1 - F z.1.1| * |g z.1.2 - F z.1.2|)) ∂collMeasure) =
        9 * ∫ z : (Vec3 × Vec3) × Sphere2, (‖z.1.1 - z.1.2‖ * (mDist (g z.1.1) (F z.1.1) * F z.1.2) +
        ‖z.1.1 - z.1.2‖ * (F z.1.1 * mDist (g z.1.2) (F z.1.2)) + ‖z.1.1 - z.1.2‖ * (|g z.1.1 - F z.1.1| * |g z.1.2 - F z.1.2|)) ∂collMeasure :=
      integral_const_mul _ _
    have h2 := h1.trans_eq (h4.trans (congrArg (fun x => 9 * x) (cn_split_three j1 j2 j3 (fun z => rfl))))
    beta_reduce at h2
    have n1 : 0 ≤ ∫ v, ang v * |F v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    have n2 : 0 ≤ ∫ v, ang v * |mDist (g v) (F v)| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    have n3 : 0 ≤ ∫ v, ang v * |g v - F v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    have h7 : 0 ≤ R ^ 7 * t := mul_nonneg (pow_nonneg (by linarith) 7) ht0
    have p1 := mul_le_mul eM eF n1 (mul_nonneg (by linarith [abs_nonneg C2]) h7)
    have p3 := mul_le_mul eG eG n3 (mul_nonneg (by linarith) (Real.sqrt_nonneg t))
    have p3' : L * Real.sqrt t * (L * Real.sqrt t) = L ^ 2 * t := by
      have := Real.mul_self_sqrt ht0
      linear_combination L ^ 2 * this
    rw [p3'] at p3
    have p4 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht0 (one_le_pow₀ hR1) : t ≤ R ^ 7 * t) (sq_nonneg L)
    rw [mul_comm (∫ v, ang v * |F v|)] at b2
    have q1 := (le_abs_self _).trans b1
    have q2 := (le_abs_self _).trans b2
    have q3 := (le_abs_self _).trans b3
    rw [hc]
    linarith only [h2, p1, p3, p4, q1, q2, q3]
  -- the exchange of the velocities
  have m1 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.2 := measurable_snd.comp measurable_fst
  obtain ⟨iH', eH'⟩ := cn_exchange (fun v w _ _ => mDist (g v * g w) (F v * F w))
    (cs_meas ((fg.meas.comp m1).mul (fg.meas.comp m2)) ((hFm.comp m1).mul (hFm.comp m2))) iH
  have hpt : ∀ z, ‖cnJ P.ψ g F z‖ ≤ 240 * T ^ 2 * (cnR z * mDist (cnX g z) (cnX F z) +
      cnR z * mDist (g (vPost z.1.1 z.1.2 z.2.1) * g (wPost z.1.1 z.1.2 z.2.1)) (F (vPost z.1.1 z.1.2 z.2.1) * F (wPost z.1.1 z.1.2 z.2.1))) := by
    intro z
    have h1 := logMean_remainder (hd1 z) (hX0 z) (hY0 z) (hXF z)
    rw [← hcoll z] at h1
    have h2 : cnD P.ψ z ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd2 z) 2
    have hr : 0 ≤ cnR z := norm_nonneg _
    have h3 : 0 ≤ mDist (cnX g z) (cnX F z) + mDist (cnY g z) (cnY F z) :=
      add_nonneg (mDist_nonneg (hXF z).le) (mDist_nonneg (hYF z).le)
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg T)) hr
    unfold cnJ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (sq_nonneg (cnD P.ψ z))]
    refine h4.trans (le_of_eq ?_)
    show _ = 240 * T ^ 2 * (cnR z * mDist (cnX g z) (cnX F z) + cnR z * mDist (cnY g z) (cnY F z))
    ring
  have h1 := norm_integral_le_of_norm_le ((iH.add iH').const_mul (240 * T ^ 2)) (Filter.Eventually.of_forall hpt)
  have h2 : (∫ z : (Vec3 × Vec3) × Sphere2, 240 * T ^ 2 * (cnR z * mDist (cnX g z) (cnX F z) +
      cnR z * mDist (g (vPost z.1.1 z.1.2 z.2.1) * g (wPost z.1.1 z.1.2 z.2.1)) (F (vPost z.1.1 z.1.2 z.2.1) * F (wPost z.1.1 z.1.2 z.2.1))) ∂collMeasure) =
      240 * T ^ 2 * ((∫ z, cnR z * mDist (cnX g z) (cnX F z) ∂collMeasure) + ∫ z, cnR z * mDist (cnX g z) (cnX F z) ∂collMeasure) := by
    rw [integral_const_mul]
    exact congrArg (fun x => 240 * T ^ 2 * x) ((integral_add iH iH').trans (congrArg (fun x => (∫ z, cnR z * mDist (cnX g z) (cnX F z) ∂collMeasure) + x) eH'))
  have h3 := cs_numbers hε (by linarith : 0 ≤ c) ht0 (by linarith : 0 ≤ R) q hT eH
  rw [← Real.norm_eq_abs]
  refine h1.trans (le_of_eq_of_le h2 ?_)
  linarith only [h3]

end HilbertExpansion
