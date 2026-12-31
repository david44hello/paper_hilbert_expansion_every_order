-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import HilbertExpansion.Steps.LogMean

public import GasFollowsEuler.Steps.TwoBig

import Mathlib.Tactic

@[expose] public section

/-!
# Large values with the modified entropy production

The proof of Lemma 7.5 in the first paper, with `h[e^{Δφ} g g_* | g' g'_*]` in place of `h[g g_* | g' g'_*]`.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def bigBall : Set Vec3 := Metric.closedBall (0 : Vec3) 1

private noncomputable def bigVol : ℝ := (volume bigBall).toReal

noncomputable def bigTailCoeff (A : ℝ) (N : ℕ) : ℝ :=
  4 * (((N : ℝ) + 6) + Real.log A)

noncomputable def bigTailIntegral : ℝ≥0∞ :=
  ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(4 : ℝ)))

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

private noncomputable def bigDiss (φ g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    relDensityENN (Real.exp (collDiff φ v w σ.1) * (g v * g w)) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

private noncomputable def bigBad (g : Vec3 → ℝ) (s : ℝ) (v w : Vec3) : ℝ≥0∞ :=
  sphereProb {σ : Sphere2 | s < g (vPost v w σ.1) ∨ s < g (wPost v w σ.1)}

private lemma big_sphere_lower {g φ : Vec3 → ℝ} (hg : IsNormal g) (hφ : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2)
    {s c r : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : 0 < r)
    {v w : Vec3} (hG : 2 ≤ g v) (hl : 2 * s ^ 2 / c ≤ Real.log (g v))
    (hw : 2 * c ≤ g w) (hd : r / 3 * ang v ≤ ‖v - w‖) :
    let D := ENNReal.ofReal (r / 3 * (c / 2) * (ang v * (g v * Real.log (g v))))
    D ≤ bigBad g s v w * D + bigDiss φ g v w := by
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
          relDensityENN (Real.exp (collDiff φ v w σ.1) * (g v * g w)) (g (vPost v w σ.1) * g (wPost v w σ.1)) := by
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
    have hW : c ≤ Real.exp (collDiff φ v w σ.1) * g w := by
      have h1 := Real.add_one_le_exp (collDiff φ v w σ.1)
      have h2 := (abs_le.mp (hφ v w σ)).1
      nlinarith [hg.nonneg w]
    have he := big_entropy_point hc hG hW (mul_nonneg hp hq) hprod hl
    rw [show g v * (Real.exp (collDiff φ v w σ.1) * g w) = Real.exp (collDiff φ v w σ.1) * (g v * g w) by ring] at he
    calc
      D = ENNReal.ofReal (r / 3 * ang v) *
          ENNReal.ofReal (c / 2 * (g v * Real.log (g v))) := by
        unfold D
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hd) he
  change D ≤ sphereProb S * D + bigDiss φ g v w
  calc
    D = ∫⁻ _σ : Sphere2, D ∂sphereProb := by simp
    _ ≤ ∫⁻ σ : Sphere2, S.indicator (fun _ => D) σ +
        ENNReal.ofReal ‖v - w‖ *
          relDensityENN (Real.exp (collDiff φ v w σ.1) * (g v * g w)) (g (vPost v w σ.1) * g (wPost v w σ.1))
          ∂sphereProb := lintegral_mono hpoint
    _ = sphereProb S * D + bigDiss φ g v w := by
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

private lemma big_velocity_lower {g φ : Vec3 → ℝ} (hg : IsNormal g) (hφ : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2)
    {s c r : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrv : 8 * r ^ 3 ≤ bigVol / 8) (hM : ∀ w ∈ bigBall, 3 * c ≤ natMax w)
    (hclose : wInt 1 (fun w => g w - natMax w) ≤ c * (bigVol / 8))
    (v : Vec3) (hG : 2 ≤ g v) (hl : 2 * s ^ 2 / c ≤ Real.log (g v))
    (hpost : (∫⁻ w in bigBall, bigBad g s v w) ≤ ENNReal.ofReal (bigVol / 8)) :
    ENNReal.ofReal (bigVol / 2 * (r / 3 * (c / 2))) *
      ENNReal.ofReal (ang v * (g v * Real.log (g v))) ≤
        ∫⁻ w, bigDiss φ g v w := by
  obtain ⟨b, hb, hbi, hbp⟩ :=
    big_exception_bound hg hc hr hrv hclose v hpost
  let D := ENNReal.ofReal (r / 3 * (c / 2) * (ang v * (g v * Real.log (g v))))
  have hD : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : ∀ w ∈ bigBall, D ≤ b w * D + bigDiss φ g v w := by
    intro w hw
    obtain ⟨hb0, hb1, hb2⟩ := hbp w hw
    by_cases hbw : 1 ≤ b w
    · have h : D ≤ b w * D := by
        simpa using mul_le_mul_left hbw D
      exact h.trans le_self_add
    have hd : r ≤ ‖v - w‖ := le_of_not_gt (fun h => hbw (hb1 h))
    have hdiff : |g w - natMax w| < c := lt_of_not_ge (fun h => hbw (hb2 h))
    have hgw : 2 * c ≤ g w := by
      have h := hM w hw
      rw [abs_lt] at hdiff
      linarith
    have h := big_sphere_lower hg hφ hs hc hr hG hl hgw (big_speed hr hr1 hw hd)
    exact h.trans (add_le_add_left (mul_le_mul_left hb0 D) _)
  have hv := bigVol_pos
  have hi : ENNReal.ofReal bigVol * D ≤
      ENNReal.ofReal (bigVol / 2) * D + ∫⁻ w, bigDiss φ g v w := by
    calc
      _ = ∫⁻ _w in bigBall, D := by
        rw [setLIntegral_const, bigVol_eq, mul_comm]
      _ ≤ ∫⁻ w in bigBall, b w * D + bigDiss φ g v w := by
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

/-- The large values with the modified production, for all normal `g` with `𝔇(g) ≤ δ₀`. -/
theorem large_values_corr (H : CitedInputs) :
    ∃ δ₀ > (0 : ℝ), ∃ A₁ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ g φ : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal δ₀ →
      (∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ 1 / 2) →
      (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal C * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        relDensityENN (Real.exp (collDiff φ v w σ.1) * (g v * g w)) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb := by
  obtain ⟨c₀, hc₀, hM₀⟩ := big_natMax_lower
  obtain ⟨c, hcd⟩ : ∃ c, c = c₀ / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcd]; positivity
  have hM : ∀ w ∈ bigBall, 3 * c ≤ natMax w := fun w hw => by have := hM₀ w hw; rw [hcd]; linarith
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
  intro g φ hg hd hφ
  let I := ∫⁻ v in {v | A ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))
  have hcl := hclose g hg hd
  have hbound : ENNReal.ofReal q * I ≤ ∫⁻ v, ∫⁻ w, bigDiss φ g v w := by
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
    exact big_velocity_lower hg hφ hs hc hr hr1 hrv hM hcl v hG hl hpost
  change I ≤ ENNReal.ofReal (max 1 (2 / q)) * ∫⁻ v, ∫⁻ w, bigDiss φ g v w
  calc
    I = ENNReal.ofReal (1 / q) * (ENNReal.ofReal q * I) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h : 1 / q * q = 1 := by field_simp
      rw [h, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / q) * ∫⁻ v, ∫⁻ w, bigDiss φ g v w := mul_le_mul_right hbound _
    _ ≤ _ := by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _))) _
      exact div_le_div_of_nonneg_right (by norm_num) hq.le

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

theorem bigTailCoeff_pos {A : ℝ} (hA : 2 ≤ A) (N : ℕ) :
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

private lemma bigTailIntegral_finite : bigTailIntegral ≠ ⊤ :=
  (lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 4)).ne

theorem big_tail_integral {A K : ℝ} (hA : 2 ≤ A) (hK : 2 ≤ K)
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

theorem big_tail_algebra {C B F D K : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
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

end HilbertExpansion
