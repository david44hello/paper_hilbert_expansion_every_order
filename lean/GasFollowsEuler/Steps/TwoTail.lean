-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBulk

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# Fast particles (Lemma 7.1)

A collision of two fast particles rarely gives a slow one. So the entropy production bounds the energy flux of the fast
particles, without any bound for the density at a point.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The shell `2^j ≤ |w| < 2^{j+1}`. -/
def shell (j : ℕ) : Set Vec3 := {w | (2 : ℝ) ^ j ≤ ‖w‖ ∧ ‖w‖ < 2 ^ (j + 1)}

/-- `ω_j`, the integral of `|w| g` over the shell with the number `j`. -/
noncomputable def shellFlux (g : Vec3 → ℝ) (j : ℕ) : ℝ≥0∞ := ∫⁻ w in shell j, ENNReal.ofReal (‖w‖ * g w)

theorem measurableSet_shell (j : ℕ) : MeasurableSet (shell j) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

/-- The integral over the collisions is additive, for general measures. -/
private lemma tt_add3 {μ ν : Measure Vec3} [SFinite ν] {A : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hA : Measurable A)
    (B : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (A ((v, w), σ) + B ((v, w), σ)) ∂sphereProb ∂ν ∂μ) =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb ∂ν ∂μ) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, B ((v, w), σ) ∂sphereProb ∂ν ∂μ := by
  have h3 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, A (q, σ) ∂sphereProb := hA.lintegral_prod_right'
  have h4 : Measurable fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb ∂ν :=
    h3.lintegral_prod_right'
  rw [← lintegral_add_left h4]
  refine lintegral_congr fun v => ?_
  have h5 : Measurable fun w : Vec3 => ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb :=
    h3.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h5]
  refine lintegral_congr fun w => ?_
  have h6 : Measurable fun σ : Sphere2 => A ((v, w), σ) := hA.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h6]

theorem measurable_vPost_triple : Measurable fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1 := by
  unfold vPost; fun_prop

theorem measurable_wPost_triple : Measurable fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1 := by
  unfold wPost; fun_prop

theorem norm_vPost_sub_wPost (v w : Vec3) (σ : Sphere2) : ‖vPost v w σ.1 - wPost v w σ.1‖ = ‖v - w‖ := by
  have h : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by unfold vPost wPost; module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere σ, mul_one]

/-- For fixed `v` and `w` with `|v - w| ≥ 4` the probability of `|v'| ≤ 1` is at most `2 |v - w|⁻²`. -/
theorem prob_slow_le {v w : Vec3} (h : 4 ≤ ‖v - w‖) :
    sphereProb {σ : Sphere2 | ‖vPost v w σ.1‖ ≤ 1} ≤ ENNReal.ofReal (2 / ‖v - w‖ ^ 2) := by
  set c : Vec3 := (1 / 2 : ℝ) • (v + w) with hc
  set r : ℝ := ‖v - w‖ / 2 with hr
  have hr2 : 2 ≤ r := by rw [hr]; linarith
  have hv : ∀ σ : Sphere2, vPost v w σ.1 = c + r • σ.1 := fun σ => rfl
  have hσ : ∀ σ : Sphere2, ‖σ.1‖ = 1 := fun σ => norm_eq_of_mem_sphere σ
  rcases lt_or_ge ‖c‖ (r / 2) with h1 | h1
  · have he : {σ : Sphere2 | ‖vPost v w σ.1‖ ≤ 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun σ hs => ?_
      have hs' : ‖c + r • σ.1‖ ≤ 1 := by rw [← hv]; exact hs
      have h2 := norm_sub_le (c + r • σ.1) c
      rw [add_sub_cancel_left, norm_smul, hσ, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
      linarith
    rw [he, measure_empty]
    exact zero_le
  have hc0 : 0 < ‖c‖ := by linarith
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  set t : ℝ := (1 - ‖c‖ ^ 2 - r ^ 2) / (2 * r) with ht
  have hsub : {σ : Sphere2 | ‖vPost v w σ.1‖ ≤ 1} ⊆ {σ : Sphere2 | inner ℝ c σ.1 ≤ t} := by
    intro σ hs
    have hs' : ‖c + r • σ.1‖ ≤ 1 := by rw [← hv]; exact hs
    have h2 : ‖c + r • σ.1‖ ^ 2 = ‖c‖ ^ 2 + 2 * (r * inner ℝ c σ.1) + r ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul r, hσ, mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : ‖c + r • σ.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c + r • σ.1)]
    change inner ℝ c σ.1 ≤ t
    rw [ht, le_div_iff₀ (by linarith)]
    linarith
  have hmeas : MeasurableSet {σ : Sphere2 | inner ℝ c σ.1 ≤ t} := measurableSet_le (by fun_prop) measurable_const
  have harea : sphereArea {σ : Sphere2 | inner ℝ c σ.1 ≤ t} ≤ ENNReal.ofReal (2 * Real.pi / ‖c‖ * (t + ‖c‖)) := by
    have h := sphere_dot_uniform c hcne ((Iic t).indicator fun _ => 1) (measurable_const.indicator measurableSet_Iic)
    have hl : (∫⁻ ω : Sphere2, (Iic t).indicator (fun _ => (1 : ℝ≥0∞)) (inner ℝ c ω.1) ∂sphereArea) =
        sphereArea {σ : Sphere2 | inner ℝ c σ.1 ≤ t} := by
      rw [← lintegral_indicator_one hmeas]
      rfl
    rw [← hl, h, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [lintegral_indicator measurableSet_Iic, setLIntegral_one, Measure.restrict_apply measurableSet_Iic]
    calc volume (Iic t ∩ Ioo (-‖c‖) ‖c‖) ≤ volume (Icc (-‖c‖) t) :=
          measure_mono fun x hx => ⟨hx.2.1.le, hx.1⟩
      _ = ENNReal.ofReal (t + ‖c‖) := by rw [Real.volume_Icc, sub_neg_eq_add]
  have hpi := Real.pi_pos
  calc sphereProb {σ : Sphere2 | ‖vPost v w σ.1‖ ≤ 1} ≤ sphereProb {σ : Sphere2 | inner ℝ c σ.1 ≤ t} :=
        measure_mono hsub
    _ = (sphereArea univ)⁻¹ * sphereArea {σ : Sphere2 | inner ℝ c σ.1 ≤ t} := by
        rw [sphereProb, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi / ‖c‖ * (t + ‖c‖)) := by
        rw [sphereArea_univ_eq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
        exact mul_le_mul_right harea _
    _ = ENNReal.ofReal ((4 * Real.pi)⁻¹ * (2 * Real.pi / ‖c‖ * (t + ‖c‖))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (2 / ‖v - w‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hvw : ‖v - w‖ = 2 * r := by rw [hr]; ring
        have h5 : t + ‖c‖ ≤ 1 / (2 * r) := by
          rw [ht, div_add' _ _ _ (by linarith : 2 * r ≠ 0)]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          nlinarith [sq_nonneg (‖c‖ - r)]
        have h6 : (4 * Real.pi)⁻¹ * (2 * Real.pi / ‖c‖ * (t + ‖c‖)) = (t + ‖c‖) / (2 * ‖c‖) := by
          field_simp
          ring
        rw [h6, hvw]
        calc (t + ‖c‖) / (2 * ‖c‖) ≤ 1 / (2 * r) / (2 * ‖c‖) := div_le_div_of_nonneg_right h5 (by positivity)
          _ ≤ 1 / (2 * r) / r := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          _ = 2 / (2 * r) ^ 2 := by field_simp

private lemma tt_vol_mass {g : Vec3 → ℝ} (hg : IsNormal g) : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
  have : ∫ v, g v = 1 := hg.mass
  rw [this, ENNReal.ofReal_one]

/-- The part of the mass in a shell. -/
private lemma tt_shell_mass {g : Vec3 → ℝ} (hg : IsNormal g) (i : ℕ) :
    (∫⁻ w in shell i, ENNReal.ofReal (g w)) ≤ ENNReal.ofReal (1 / 2 ^ i) * shellFlux g i := by
  rw [shellFlux, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_shell i) fun w hw => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [← mul_assoc, one_div, inv_mul_eq_div]
  exact le_mul_of_one_le_left (hg.nonneg w) ((one_le_div h2).mpr hw.1)

/-- The large shell that contains the faster one of the two particles before the collision. -/
private def tt_wide (j : ℕ) : Set Vec3 := {w | (2 : ℝ) ^ j ≤ 2 * ‖w‖ ∧ ‖w‖ < 4 * 2 ^ j}

private lemma tt_wide_meas (j : ℕ) : MeasurableSet (tt_wide j) :=
  (measurableSet_le measurable_const (measurable_norm.const_mul 2)).inter (measurableSet_lt measurable_norm measurable_const)

private lemma tt_wide_mass {g : Vec3 → ℝ} (hg : IsNormal g) {j : ℕ} (hj : 1 ≤ j) :
    (∫⁻ w in tt_wide j, ENNReal.ofReal (g w)) ≤
      ENNReal.ofReal (2 / 2 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hsub : tt_wide (k + 1) ⊆ shell k ∪ shell (k + 1) ∪ shell (k + 1 + 1) := by
    rintro w ⟨h1, h2⟩
    rw [pow_succ] at h1
    simp only [mem_union, shell, mem_setOf_eq]
    rcases lt_or_ge ‖w‖ (2 ^ (k + 1)) with h3 | h3
    · exact Or.inl (Or.inl ⟨by linarith, h3⟩)
    · rcases lt_or_ge ‖w‖ (2 ^ (k + 1 + 1)) with h4 | h4
      · exact Or.inl (Or.inr ⟨h3, h4⟩)
      · refine Or.inr ⟨h4, h2.trans_eq ?_⟩
        ring
  have hb : ∀ i ≥ k, (∫⁻ w in shell i, ENNReal.ofReal (g w)) ≤ ENNReal.ofReal (2 / 2 ^ (k + 1)) * shellFlux g i := by
    intro i hi
    refine (tt_shell_mass hg i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have : (2 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k := by rw [pow_succ]; field_simp
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hi)
  calc (∫⁻ w in tt_wide (k + 1), ENNReal.ofReal (g w))
      ≤ ∫⁻ w in shell k ∪ shell (k + 1) ∪ shell (k + 1 + 1), ENNReal.ofReal (g w) := lintegral_mono_set hsub
    _ ≤ (∫⁻ w in shell k, ENNReal.ofReal (g w)) + (∫⁻ w in shell (k + 1), ENNReal.ofReal (g w)) +
          ∫⁻ w in shell (k + 1 + 1), ENNReal.ofReal (g w) :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ ≤ _ := by
        rw [Nat.add_sub_cancel, mul_add, mul_add]
        exact add_le_add (add_le_add (hb k le_rfl) (hb (k + 1) (by omega))) (hb (k + 1 + 1) (by omega))

/-- The upper bound for `B_j`: `∫_{|v| ≤ 1, w ∈ shell j} |v - w| g' g'_* ≤ 16 · 4^{-j} (ω_{j-1} + ω_j + ω_{j+1})`. -/
theorem slow_after_le {g : Vec3 → ℝ} (hg : IsNormal g) {j : ℕ} (hj : 3 ≤ j) :
    (∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb) ≤
      ENNReal.ofReal (16 / 4 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1)) := by
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) 1 with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hSm := measurableSet_shell j
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun a b c d =>
    B.indicator 1 a * (shell j).indicator 1 b * ENNReal.ofReal (g c * g d) with hF
  have hgm := hg.meas
  have hFm : Measurable fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2 := by
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact (measurable_one.indicator hBm).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_one.indicator hSm).comp (measurable_snd.comp measurable_fst)
    · exact ((hgm.comp (measurable_fst.comp measurable_snd)).mul
        (hgm.comp (measurable_snd.comp measurable_snd))).ennreal_ofReal
  have hex := collision_exchange_lintegral F hFm
  -- the left side
  have hleft : (∫⁻ v in B, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb := by
    rw [← lintegral_indicator hBm]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv, ← lintegral_indicator hSm]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ shell j
      · rw [indicator_of_mem hw]
        refine lintegral_congr fun σ => ?_
        simp only [hF, indicator_of_mem hv, indicator_of_mem hw, Pi.one_apply, one_mul]
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
      · rw [indicator_of_notMem hw]
        simp only [hF, indicator_of_notMem hw, mul_zero, zero_mul, lintegral_zero]
    · rw [indicator_of_notMem hv]
      simp only [hF, indicator_of_notMem hv, mul_zero, zero_mul, lintegral_zero]
  rw [hleft, hex]
  -- the bound for fixed velocities
  have h2j : (8 : ℝ) ≤ 2 ^ j := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hpt : ∀ v w : Vec3, (∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) ≤
      ENNReal.ofReal (4 / 2 ^ j) * ((tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) v * ENNReal.ofReal (g w) +
        ENNReal.ofReal (g v) * (tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) w) := by
    intro v w
    set S : Set Sphere2 := {σ | vPost v w σ.1 ∈ B ∧ wPost v w σ.1 ∈ shell j} with hS
    have hSme : MeasurableSet S := by
      have h1 : Measurable fun σ : Sphere2 => vPost v w σ.1 := by unfold vPost; fun_prop
      have h2 : Measurable fun σ : Sphere2 => wPost v w σ.1 := by unfold wPost; fun_prop
      exact (h1 hBm).inter (h2 hSm)
    have hint : (∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) =
        ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w) * sphereProb S := by
      rw [← lintegral_indicator_one hSme, ← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun σ => ?_
      simp only [hF]
      by_cases h1 : vPost v w σ.1 ∈ B
      · by_cases h2 : wPost v w σ.1 ∈ shell j
        · rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (show σ ∈ S from ⟨h1, h2⟩)]
          simp
        · rw [indicator_of_notMem h2, indicator_of_notMem (show σ ∉ S from fun h => h2 h.2)]
          simp
      · rw [indicator_of_notMem h1, indicator_of_notMem (show σ ∉ S from fun h => h1 h.1)]
        simp
    rw [hint]
    rcases S.eq_empty_or_nonempty with he | ⟨σ, h1, h2⟩
    · rw [he, measure_empty, mul_zero]
      exact zero_le
    have hv1 : ‖vPost v w σ.1‖ ≤ 1 := by simpa [hB] using h1
    obtain ⟨hw1, hw2⟩ := h2
    rw [pow_succ] at hw2
    have hvw : 2 ^ j ≤ 2 * ‖v - w‖ := by
      have := norm_sub_norm_le (wPost v w σ.1) (vPost v w σ.1)
      rw [norm_sub_rev, norm_vPost_sub_wPost] at this
      linarith
    have hen := norm_sq_vPost_add_wPost v w σ
    have hvw0 : 0 < ‖v - w‖ := by linarith
    have hprob : sphereProb S ≤ ENNReal.ofReal (2 / ‖v - w‖ ^ 2) :=
      (measure_mono fun τ hτ => by simpa [hB] using hτ.1).trans (prob_slow_le (by linarith))
    have hcoef : ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w) * sphereProb S ≤
        ENNReal.ofReal (4 / 2 ^ j) * (ENNReal.ofReal (g v) * ENNReal.ofReal (g w)) := by
      calc _ ≤ ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w) * ENNReal.ofReal (2 / ‖v - w‖ ^ 2) :=
            mul_le_mul_right hprob _
        _ = ENNReal.ofReal (2 / ‖v - w‖ * (g v * g w)) := by
            rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul
              (mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg v) (hg.nonneg w)))]
            congr 1
            field_simp
        _ ≤ ENNReal.ofReal (4 / 2 ^ j * (g v * g w)) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hg.nonneg v) (hg.nonneg w)))
            rw [div_le_div_iff₀ hvw0 (by positivity)]
            linarith
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hg.nonneg v)]
    refine hcoef.trans (mul_le_mul_right ?_ _)
    have hor : v ∈ tt_wide j ∨ w ∈ tt_wide j := by
      have hup : ∀ x : Vec3, ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 → ‖x‖ < 4 * 2 ^ j := by
        intro x hx
        by_contra! h
        nlinarith [norm_nonneg (vPost v w σ.1), norm_nonneg (wPost v w σ.1)]
      rcases le_total ‖w‖ ‖v‖ with h | h
      · refine Or.inl ⟨?_, hup v (by nlinarith [norm_nonneg w])⟩
        by_contra! hlt
        nlinarith [norm_nonneg v, norm_nonneg w, norm_nonneg (vPost v w σ.1)]
      · refine Or.inr ⟨?_, hup w (by nlinarith [norm_nonneg v])⟩
        by_contra! hlt
        nlinarith [norm_nonneg v, norm_nonneg w, norm_nonneg (vPost v w σ.1)]
    rcases hor with h | h
    · rw [indicator_of_mem h]
      exact le_self_add
    · rw [indicator_of_mem h]
      exact le_add_self
  have hWm : Measurable ((tt_wide j).indicator fun v => ENNReal.ofReal (g v)) :=
    hgm.ennreal_ofReal.indicator (tt_wide_meas j)
  set W := ∫⁻ v in tt_wide j, ENNReal.ofReal (g v) with hW
  have hWi : (∫⁻ v, (tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) v) = W := lintegral_indicator (tt_wide_meas j) _
  have h1 := tt_vol_mass hg
  calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (4 / 2 ^ j) *
        ((tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) v * ENNReal.ofReal (g w) +
        ENNReal.ofReal (g v) * (tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) w) :=
        lintegral_mono fun v => lintegral_mono fun w => hpt v w
    _ = ∫⁻ v : Vec3, ENNReal.ofReal (4 / 2 ^ j) *
        ((tt_wide j).indicator (fun v => ENNReal.ofReal (g v)) v + ENNReal.ofReal (g v) * W) := by
        refine lintegral_congr fun v => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hgm.ennreal_ofReal.const_mul _),
          lintegral_const_mul _ hgm.ennreal_ofReal, h1, mul_one, lintegral_const_mul _ hWm, hWi]
    _ = ENNReal.ofReal (4 / 2 ^ j) * (W + W) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hWm, hWi,
          lintegral_mul_const _ hgm.ennreal_ofReal, h1, one_mul]
    _ ≤ ENNReal.ofReal (4 / 2 ^ j) * (2 * (ENNReal.ofReal (2 / 2 ^ j) *
          (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1)))) := by
        rw [← two_mul]
        exact mul_le_mul_right (mul_le_mul_right (tt_wide_mass hg (by omega)) _) _
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
        field_simp
        norm_num

/-- The inequality of Young for `h[a|b]`, in a form with sums of numbers in `[0, ∞]`. -/
theorem relDensityENN_young_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℝ) :
    ENNReal.ofReal (l * a + b) ≤ relDensityENN a b + ENNReal.ofReal (Real.exp l * b) := by
  calc ENNReal.ofReal (l * a + b) = ENNReal.ofReal ((l * a - (Real.exp l - 1) * b) + Real.exp l * b) := by
        congr 1; ring
    _ ≤ ENNReal.ofReal (l * a - (Real.exp l - 1) * b) + ENNReal.ofReal (Real.exp l * b) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add_left (relDensityENN_young ha hb l) _

/-- The production of the collisions of a particle in the unit ball with one in the shell with the number `j`. -/
noncomputable def shellProd (g : Vec3 → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

theorem measurable_relDensityENN_coll {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      relDensityENN (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) := by
  refine Measurable.mul (by fun_prop) (tb_relENN_meas.comp (Measurable.prodMk ?_ ?_))
  · exact (hg.comp (measurable_fst.comp measurable_fst)).mul (hg.comp (measurable_snd.comp measurable_fst))
  · exact (hg.comp measurable_vPost_triple).mul (hg.comp measurable_wPost_triple)

private lemma tt_prob : sphereProb (univ : Set Sphere2) = 1 := by
  rw [sphereProb, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel sphereArea_univ_ne_zero sphereArea_univ_ne_top

private lemma tt_ball_mass {g : Vec3 → ℝ} (hg : IsNormal g) :
    ENNReal.ofReal (3 / 4) ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ENNReal.ofReal (g v) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.nonneg)]
  exact ENNReal.ofReal_le_ofReal hg.ball

/-- The lower bound for `A_j`. -/
private lemma tt_before_ge {g : Vec3 → ℝ} (hg : IsNormal g) {j : ℕ} (hj : 3 ≤ j) :
    ENNReal.ofReal (21 / 32) * shellFlux g j ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ _σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * (g v * g w)) ∂sphereProb := by
  have hSm := measurableSet_shell j
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) 1) := Metric.isClosed_closedBall.measurableSet
  have h2j : (8 : ℝ) ≤ 2 ^ j := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  calc ENNReal.ofReal (21 / 32) * shellFlux g j = ENNReal.ofReal (3 / 4) * (ENNReal.ofReal (7 / 8) * shellFlux g j) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ (∫⁻ v in Metric.closedBall (0 : Vec3) 1, ENNReal.ofReal (g v)) * (ENNReal.ofReal (7 / 8) * shellFlux g j) :=
        mul_le_mul_left (tt_ball_mass hg) _
    _ = ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ENNReal.ofReal (g v) * (ENNReal.ofReal (7 / 8) * shellFlux g j) :=
        (lintegral_mul_const _ hg.meas.ennreal_ofReal).symm
    _ ≤ _ := by
        refine setLIntegral_mono' hBm fun v hv => ?_
        have hv1 : ‖v‖ ≤ 1 := by simpa using hv
        rw [shellFlux, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hSm fun w hw => ?_
        rw [lintegral_const, tt_prob, mul_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (hg.nonneg v)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 7 / 8 * ‖w‖ ≤ ‖v - w‖ := by
          have := norm_sub_norm_le w v
          rw [norm_sub_rev] at this
          have := hw.1
          linarith
        calc g v * (7 / 8 * (‖w‖ * g w)) = 7 / 8 * ‖w‖ * (g v * g w) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hg.nonneg v) (hg.nonneg w))

/-- The inequality for one shell. The sum of the first terms on the right side over `j` is at most `2 𝔇(g)`. -/
theorem shell_le {g : Vec3 → ℝ} (hg : IsNormal g) {j : ℕ} (hj : 3 ≤ j) :
    (j : ℝ≥0∞) * shellFlux g j ≤
      4 * (∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) +
      ENNReal.ofReal (64 / 2 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1)) := by
  change _ ≤ 4 * shellProd g j + _
  set B : Set Vec3 := Metric.closedBall (0 : Vec3) 1 with hB
  set l : ℝ := j * Real.log 2 with hl
  have hl0 : 0 ≤ l := mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num))
  have hel : Real.exp l = 2 ^ j := by rw [hl, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  set SF := shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1) with hSF
  have hmain : ENNReal.ofReal l * (∫⁻ v in B, ∫⁻ w in shell j, ∫⁻ _σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * (g v * g w)) ∂sphereProb) ≤
      shellProd g j + ENNReal.ofReal (2 ^ j) * (∫⁻ v in B, ∫⁻ w in shell j, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))) ∂sphereProb) := by
    have hadd := tt_add3 (μ := volume.restrict B) (ν := volume.restrict (shell j)) (measurable_relDensityENN_coll hg.meas)
      (fun q => ENNReal.ofReal (2 ^ j) *
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))))
    simp only [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := 2 ^ j))] at hadd
    rw [shellProd, ← hadd]
    simp only [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := l))]
    refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
    have ha : 0 ≤ g v * g w := mul_nonneg (hg.nonneg v) (hg.nonneg w)
    have hb : 0 ≤ g (vPost v w σ.1) * g (wPost v w σ.1) := mul_nonneg (hg.nonneg _) (hg.nonneg _)
    have hy := relDensityENN_young_add ha hb l
    rw [hel] at hy
    calc ENNReal.ofReal l * ENNReal.ofReal (‖v - w‖ * (g v * g w)) =
          ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (l * (g v * g w)) := by
          rw [← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
      _ ≤ ENNReal.ofReal ‖v - w‖ * (relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) +
            ENNReal.ofReal (2 ^ j * (g (vPost v w σ.1) * g (wPost v w σ.1)))) :=
          mul_le_mul_right ((ENNReal.ofReal_le_ofReal (by linarith)).trans hy) _
      _ = _ := by
          rw [mul_add]
          congr 1
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef : (j : ℝ≥0∞) * shellFlux g j ≤ 4 * (ENNReal.ofReal l * (ENNReal.ofReal (21 / 32) * shellFlux g j)) := by
    rw [← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [hl]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  calc (j : ℝ≥0∞) * shellFlux g j ≤ 4 * (ENNReal.ofReal l * (ENNReal.ofReal (21 / 32) * shellFlux g j)) := hcoef
    _ ≤ 4 * (shellProd g j + ENNReal.ofReal (2 ^ j) * (ENNReal.ofReal (16 / 4 ^ j) * SF)) := by
        refine mul_le_mul_right ?_ _
        refine (mul_le_mul_right (tt_before_ge hg hj) _).trans (hmain.trans ?_)
        exact add_le_add_right (mul_le_mul_right (slow_after_le hg hj) _) _
    _ = 4 * shellProd g j + ENNReal.ofReal (64 / 2 ^ j) * SF := by
        rw [mul_add]
        congr 1
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
        field_simp
        norm_num

private lemma tt_shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (h3.trans_lt h2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))
  · exact absurd (h1.trans_lt h4) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))

/-- The sum of the integrals over the shells is at most the integral. -/
private lemma tt_sum_shell (F : Vec3 → ℝ≥0∞) : (∑' j, ∫⁻ w in shell j, F w) ≤ ∫⁻ w, F w := by
  rw [← lintegral_iUnion measurableSet_shell tt_shell_disjoint]
  exact setLIntegral_le_lintegral _ _

private lemma tt_sum_prod {g : Vec3 → ℝ} (hg : IsNormal g) : (∑' j, shellProd g j) ≤ 2 * entProd g := by
  have hm := measurable_relDensityENN_coll hg.meas
  set H : Vec3 → Vec3 → ℝ≥0∞ := fun v w => ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb with hH
  have hHm : Measurable (Function.uncurry H) := hm.lintegral_prod_right'
  have h1 : (∑' j, shellProd g j) = ∫⁻ v in Metric.closedBall (0 : Vec3) 1, ∑' j, ∫⁻ w in shell j, H v w :=
    (lintegral_tsum fun j => (hHm.lintegral_prod_right' (ν := volume.restrict (shell j))).aemeasurable).symm
  rw [h1, entProd_eq_half hg.meas hg.nonneg, ← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
    rw [one_div]; exact ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun v => tt_sum_shell _)

/-- `X_J = ∑_{j ≥ J} j ω_j`. -/
private noncomputable def tt_X (g : Vec3 → ℝ) (J : ℕ) : ℝ≥0∞ := ∑' i : ℕ, ((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i)

private lemma tt_X_finite {g : Vec3 → ℝ} (hg : IsNormal g) (J : ℕ) : tt_X g J ≠ ⊤ := by
  have hi := (hg.fin.integrable_log_ang).const_mul 2
  have hfin : (∫⁻ v, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v))) < ⊤ := hi.lintegral_lt_top
  have h1 : ∀ j : ℕ, (j : ℝ≥0∞) * shellFlux g j ≤ ∫⁻ v in shell j, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v)) := by
    intro j
    rw [shellFlux, ← ENNReal.ofReal_natCast, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_shell j) fun w hw => ?_
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw1 : (2 : ℝ) ^ j ≤ ang w := hw.1.trans (norm_le_ang w)
    have hlog : j * Real.log 2 ≤ Real.log (ang w) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hw1
    have h2 : (j : ℝ) ≤ 2 * Real.log (ang w) := by
      have := Real.log_two_gt_d9
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have h3 : ‖w‖ ≤ ang w ^ 2 := (norm_le_ang w).trans (le_self_pow₀ (one_le_ang w) (by norm_num))
    calc (j : ℝ) * (‖w‖ * g w) ≤ 2 * Real.log (ang w) * (ang w ^ 2 * g w) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (hg.nonneg w)) (mul_nonneg (norm_nonneg w) (hg.nonneg w))
            (mul_nonneg (by norm_num) (Real.log_nonneg (one_le_ang w)))
      _ = _ := by ring
  refine ne_top_of_le_ne_top hfin.ne ?_
  calc tt_X g J ≤ ∑' j : ℕ, (j : ℝ≥0∞) * shellFlux g j :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => J + i) (add_right_injective J) fun j => (j : ℝ≥0∞) * shellFlux g j
    _ ≤ ∑' j : ℕ, ∫⁻ v in shell j, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v)) := ENNReal.tsum_le_tsum h1
    _ ≤ _ := tt_sum_shell _

private lemma tt_absorb {x a : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ a + 2⁻¹ * x) : x ≤ 2 * a := by
  have hh : 2⁻¹ * x ≠ ⊤ := ENNReal.mul_ne_top (by simp) hx
  have h1 : 2⁻¹ * x + 2⁻¹ * x = x := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : 2⁻¹ * x ≤ a := by
    refine (ENNReal.add_le_add_iff_right hh).mp ?_
    rw [h1]; exact h
  calc x = 2 * (2⁻¹ * x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * a := mul_le_mul_right h2 _

/-- The recursion `X_J ≤ 16 𝔇(g) + 128 · 2^{-J} ω_{J-1}` for `J ≥ 7`. -/
private lemma tt_X_rec {g : Vec3 → ℝ} (hg : IsNormal g) {J : ℕ} (hJ : 7 ≤ J) :
    tt_X g J ≤ 16 * entProd g + ENNReal.ofReal (128 / 2 ^ J) * shellFlux g (J - 1) := by
  set u : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (64 / 2 ^ (J + i)) with hu
  set ω : ℕ → ℝ≥0∞ := shellFlux g with hω
  have hstep : tt_X g J ≤ 4 * (∑' i, shellProd g (J + i)) +
      ((∑' i, u i * ω (J + i - 1)) + (∑' i, u i * ω (J + i)) + ∑' i, u i * ω (J + i + 1)) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h := shell_le hg (show 3 ≤ J + i by omega)
    rw [mul_add, mul_add] at h
    exact h
  have hprod : (∑' i, shellProd g (J + i)) ≤ 2 * entProd g :=
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => J + i) (add_right_injective J) (shellProd g)).trans (tt_sum_prod hg)
  have h2J : (128 : ℝ) ≤ 2 ^ J := by
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  have hu2 : ∀ i, u (i + 1) ≤ u i := fun i => by
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (∑' i, u i * ω (J + i - 1)) ≤ u 0 * ω (J - 1) + ∑' i, u i * ω (J + i) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
    rw [show J + (i + 1) - 1 = J + i by omega]
    exact mul_le_mul_left (hu2 i) _
  have h3 : (∑' i, u i * ω (J + i + 1)) ≤ 2 * ∑' i, u i * ω (J + i) := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun i : ℕ => i + 1) (add_left_injective 1) fun i => 2 * (u i * ω (J + i)))
    rw [show J + (i + 1) = J + i + 1 by omega, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [hu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← add_assoc, pow_succ]
    field_simp
  have h4 : (∑' i, u i * ω (J + i)) ≤ ENNReal.ofReal (1 / 8) * tt_X g J := by
    rw [tt_X, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 : (128 : ℝ) ≤ 2 ^ (J + i) := h2J.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h6 : (7 : ℝ) ≤ ((J + i : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ J + i by omega)
    calc (64 : ℝ) / 2 ^ (J + i) ≤ 64 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      _ ≤ _ := by linarith
  set Y := ∑' i, u i * ω (J + i) with hY
  have h7 : tt_X g J ≤ (8 * entProd g + u 0 * ω (J - 1)) + 2⁻¹ * tt_X g J := by
    calc tt_X g J ≤ 4 * (2 * entProd g) + ((u 0 * ω (J - 1) + Y) + Y + 2 * Y) :=
          hstep.trans (add_le_add (mul_le_mul_right hprod _) (add_le_add (add_le_add h1 le_rfl) h3))
      _ = (8 * entProd g + u 0 * ω (J - 1)) + 4 * Y := by ring
      _ ≤ (8 * entProd g + u 0 * ω (J - 1)) + 4 * (ENNReal.ofReal (1 / 8) * tt_X g J) :=
          add_le_add le_rfl (mul_le_mul_right h4 _)
      _ = _ := by
          rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
            show (4 : ℝ) * (1 / 8) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
  refine (tt_absorb (tt_X_finite hg J) h7).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, hu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  congr 1
  · norm_num
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    rw [add_zero]; ring

private lemma tt_X_anti (g : Vec3 → ℝ) {J J' : ℕ} (h : J ≤ J') : tt_X g J' ≤ tt_X g J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => k + i) (add_right_injective k)
    fun i => ((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i))
  simp only [tt_X, add_assoc]

private lemma tt_flux_le_X (g : Vec3 → ℝ) {J : ℕ} (hJ : 1 ≤ J) : shellFlux g J ≤ tt_X g J := by
  refine le_trans ?_ (ENNReal.le_tsum 0)
  rw [add_zero]
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast hJ)

private lemma tt_X_seven {g : Vec3 → ℝ} (hg : IsNormal g) : tt_X g 7 ≤ 16 * entProd g + ENNReal.ofReal 128 := by
  refine (tt_X_rec hg le_rfl).trans (add_le_add le_rfl ?_)
  have h1 : shellFlux g 6 ≤ ENNReal.ofReal (2 ^ 7) := by
    calc shellFlux g 6 ≤ ∫⁻ w in shell 6, ENNReal.ofReal (2 ^ 7) * ENNReal.ofReal (g w) := by
          refine setLIntegral_mono' (measurableSet_shell 6) fun w hw => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw.2.le (hg.nonneg w))
      _ ≤ ∫⁻ w, ENNReal.ofReal (2 ^ 7) * ENNReal.ofReal (g w) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tt_vol_mass hg, mul_one]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The bound for `X_J` with a power of `2^{-J}`. -/
private lemma tt_X_decay (N : ℕ) : ∃ c ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → ∀ J ≥ 7,
    tt_X g J ≤ 32 * entProd g + ENNReal.ofReal (c / 2 ^ (N * J)) := by
  induction N with
  | zero =>
    refine ⟨128, by norm_num, fun g hg J hJ => ?_⟩
    refine (tt_X_anti g hJ).trans ((tt_X_seven hg).trans (add_le_add (mul_le_mul_left (by norm_num) _) ?_))
    simp
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨128 * 2 ^ N * c + 128 * 2 ^ ((N + 1) * 7), by positivity, fun g hg J hJ => ?_⟩
    rcases hJ.eq_or_lt with rfl | hJ'
    · refine (tt_X_seven hg).trans (add_le_add (mul_le_mul_left (by norm_num) _) (ENNReal.ofReal_le_ofReal ?_))
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ 128 * 2 ^ N * c := by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      have h1 := tt_X_rec hg hJ
      rw [Nat.add_sub_cancel] at h1
      have h2 : shellFlux g k ≤ 32 * entProd g + ENNReal.ofReal (c / 2 ^ (N * k)) :=
        (tt_flux_le_X g (by omega)).trans (h g hg k (by omega))
      have h3 : (256 : ℝ) ≤ 2 ^ (k + 1) := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : ENNReal.ofReal (128 / 2 ^ (k + 1)) * 32 ≤ 16 := by
        rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by simp, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      calc tt_X g (k + 1) ≤ 16 * entProd g + ENNReal.ofReal (128 / 2 ^ (k + 1)) *
            (32 * entProd g + ENNReal.ofReal (c / 2 ^ (N * k))) := h1.trans (add_le_add le_rfl (mul_le_mul_right h2 _))
        _ = 16 * entProd g + ENNReal.ofReal (128 / 2 ^ (k + 1)) * 32 * entProd g +
            ENNReal.ofReal (128 / 2 ^ (k + 1) * (c / 2 ^ (N * k))) := by
            rw [mul_add, ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ 16 * entProd g + 16 * entProd g +
            ENNReal.ofReal ((128 * 2 ^ N * c + 128 * 2 ^ ((N + 1) * 7)) / 2 ^ ((N + 1) * (k + 1))) := by
            refine add_le_add (add_le_add le_rfl (mul_le_mul_left h4 _)) (ENNReal.ofReal_le_ofReal ?_)
            have h5 : 128 / 2 ^ (k + 1) * (c / 2 ^ (N * k)) = 128 * 2 ^ N * c / 2 ^ ((N + 1) * (k + 1)) := by
              rw [show (N + 1) * (k + 1) = (k + 1) + N * k + N by ring, pow_add, pow_add]
              field_simp
              try ring
            rw [h5]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : (0 : ℝ) ≤ 128 * 2 ^ ((N + 1) * 7) := by positivity
            linarith
        _ = _ := by rw [← add_mul]; norm_num

/-- The integral over `|v| ≥ 2^J` is at most `2 X_J`. -/
private lemma tt_tail_le_X {g : Vec3 → ℝ} (hg : IsNormal g) {J : ℕ} (hJ : 1 ≤ J) :
    (∫⁻ v in {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤ 2 * tt_X g J := by
  have hsub : {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖} ⊆ ⋃ i, shell (J + i) := by
    intro v hv
    have hv' : (2 : ℝ) ^ J ≤ ‖v‖ := hv
    have h1 : (1 : ℝ) ≤ ‖v‖ := (one_le_pow₀ (by norm_num)).trans hv'
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    have hJn : J ≤ n := by
      by_contra! hlt
      exact absurd (hv'.trans_lt hn2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) hlt))
    exact mem_iUnion.mpr ⟨n - J, by rw [Nat.add_sub_cancel' hJn]; exact ⟨hn1, hn2⟩⟩
  have hd : Pairwise (Function.onFun Disjoint fun i => shell (J + i)) := fun a b hab =>
    tt_shell_disjoint (fun h => hab (by omega))
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_iUnion (fun i => measurableSet_shell _) hd, tt_X, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hc : 2 * (((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i)) =
      ENNReal.ofReal (2 * ((J + i : ℕ) : ℝ)) * shellFlux g (J + i) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_assoc]
    simp
  rw [hc, shellFlux, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_shell _) fun w hw => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw.1
  have hlog : Real.log ‖w‖ ≤ 2 * ((J + i : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hw0 hw.2.le
    rw [Real.log_pow] at h1
    have h2 : (1 : ℝ) ≤ ((J + i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + i by omega)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1 h2 ⊢
    nlinarith
  calc ‖w‖ * Real.log ‖w‖ * g w = Real.log ‖w‖ * (‖w‖ * g w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (mul_nonneg hw0.le (hg.nonneg w))

/-- **Lemma 7.1.** For normal `g` and `K ≥ 2` the integral of `|v| log|v| g` over `{|v| ≥ K}` is at most
`C 𝔇(g) + C_N K^{-N}` for every `N`. The constant `C` is absolute, and `C_N` depends only on `N`. -/
theorem fast_particles :
    ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → ∀ K ≥ (2 : ℝ),
      (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal C * entProd g + ENNReal.ofReal (CN * (K ^ N)⁻¹) := by
  refine ⟨64, by norm_num, fun N => ?_⟩
  obtain ⟨c, hc, h⟩ := tt_X_decay N
  -- the tail from `2^J` on
  have htail : ∀ g : Vec3 → ℝ, IsNormal g → ∀ J ≥ 7,
      (∫⁻ v in {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal 64 * entProd g + ENNReal.ofReal (2 * c / 2 ^ (N * J)) := by
    intro g hg J hJ
    refine (tt_tail_le_X hg (by omega)).trans ((mul_le_mul_right (h g hg J hJ) _).trans (le_of_eq ?_))
    rw [mul_add, ← mul_assoc]
    congr 1
    · norm_num
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
  refine ⟨2 * c * 2 ^ N + (128 * 128 + 2 * c) * 128 ^ N + 1, ?_, fun g hg K hK => ?_⟩
  · have : 0 ≤ 2 * c * 2 ^ N + (128 * 128 + 2 * c) * 128 ^ N := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  rcases le_or_gt 128 K with h1 | h1
  · obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (show 1 ≤ K by linarith) (by norm_num : (1 : ℝ) < 2)
    have hJ7 : 7 ≤ J := by
      by_contra! hlt
      have : (2 : ℝ) ^ (J + 1) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this
      linarith
    have hs : {v : Vec3 | K ≤ ‖v‖} ⊆ {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖} := fun v hv => hJ1.trans hv
    refine (lintegral_mono_set hs).trans ((htail g hg J hJ7).trans ?_)
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h2 : K ^ N ≤ 2 ^ N * 2 ^ (N * J) := by
      calc K ^ N ≤ (2 ^ (J + 1)) ^ N := pow_le_pow_left₀ hK0.le hJ2.le N
        _ = 2 ^ N * 2 ^ (N * J) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    calc 2 * c / 2 ^ (N * J) ≤ 2 * c * 2 ^ N * (K ^ N)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * c * K ^ N ≤ 2 * c * (2 ^ N * 2 ^ (N * J)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (128 * 128 + 2 * c) * 128 ^ N := by positivity
          linarith
  · have hsplit : {v : Vec3 | K ≤ ‖v‖} ⊆ {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128} ∪ {v : Vec3 | (2 : ℝ) ^ 7 ≤ ‖v‖} := by
      intro v hv
      rcases lt_or_ge ‖v‖ 128 with h2 | h2
      · exact Or.inl ⟨hv, h2⟩
      · exact Or.inr (show (2 : ℝ) ^ 7 ≤ ‖v‖ by norm_num; exact h2)
    have hmid : (∫⁻ v in {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal (128 * 128) := by
      calc _ ≤ ∫⁻ v in {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128}, ENNReal.ofReal (128 * 128) * ENNReal.ofReal (g v) := by
            refine setLIntegral_mono' ((measurableSet_le measurable_const measurable_norm).inter
              (measurableSet_lt measurable_norm measurable_const)) fun v hv => ?_
            rw [← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg.nonneg v))
            have hv0 : 0 < ‖v‖ := by linarith [hv.1]
            have hl : Real.log ‖v‖ ≤ 128 := by linarith [Real.log_le_sub_one_of_pos hv0, hv.2]
            nlinarith [hv.1, hv.2]
        _ ≤ ∫⁻ v, ENNReal.ofReal (128 * 128) * ENNReal.ofReal (g v) := setLIntegral_le_lintegral _ _
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tt_vol_mass hg, mul_one]
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add hmid (htail g hg 7 le_rfl)).trans ?_))
    rw [add_left_comm, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 2 * c / 2 ^ (N * 7) ≤ 2 * c := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have h4 : K ^ N ≤ 128 ^ N := pow_le_pow_left₀ hK0.le h1.le N
    calc 128 * 128 + 2 * c / 2 ^ (N * 7) ≤ 128 * 128 + 2 * c := by linarith
      _ ≤ (128 * 128 + 2 * c) * 128 ^ N * (K ^ N)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 2 * c * 2 ^ N := by positivity
          linarith

/-- **Lemma 7.1**, the last claim: `m₁ ≤ C (1 + 𝔇(g))`. -/
theorem firstMoment_le :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → ENNReal.ofReal (firstMoment g) ≤ ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C, hC, hN⟩ := fast_particles
  obtain ⟨c, hc, h⟩ := hN 0
  refine ⟨4 + C + c, by linarith, fun g hg => ?_⟩
  have h1 := h g hg 4 (by norm_num)
  rw [pow_zero, inv_one, mul_one] at h1
  have hm : MeasurableSet {v : Vec3 | (4 : ℝ) ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  have h2 : ENNReal.ofReal (firstMoment g) = ∫⁻ v, ENNReal.ofReal (‖v‖ * g v) :=
    ofReal_integral_eq_lintegral_ofReal (tb_norm_int hg.fin)
      (ae_of_all _ fun v => mul_nonneg (norm_nonneg v) (hg.nonneg v))
  have h3 : (∫⁻ v in {v : Vec3 | (4 : ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * g v)) ≤
      ∫⁻ v in {v : Vec3 | (4 : ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) := by
    refine setLIntegral_mono' hm fun v (hv : (4 : ℝ) ≤ ‖v‖) => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg v) ?_) (hg.nonneg v)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h4 : (∫⁻ v in {v : Vec3 | (4 : ℝ) ≤ ‖v‖}ᶜ, ENNReal.ofReal (‖v‖ * g v)) ≤ ENNReal.ofReal 4 := by
    calc _ ≤ ∫⁻ v in {v : Vec3 | (4 : ℝ) ≤ ‖v‖}ᶜ, ENNReal.ofReal 4 * ENNReal.ofReal (g v) := by
          refine setLIntegral_mono' hm.compl fun v hv => ?_
          have hv' : ‖v‖ < 4 := not_le.mp hv
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hv'.le (hg.nonneg v))
      _ ≤ ∫⁻ v, ENNReal.ofReal 4 * ENNReal.ofReal (g v) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tt_vol_mass hg, mul_one]
  rw [h2, ← lintegral_add_compl _ hm]
  calc _ ≤ (ENNReal.ofReal C * entProd g + ENNReal.ofReal c) + ENNReal.ofReal 4 := add_le_add (h3.trans h1) h4
    _ ≤ ENNReal.ofReal (4 + C + c) * entProd g + ENNReal.ofReal (4 + C + c) := by
        rw [add_assoc, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
        exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
          (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by ring

end GasFollowsEuler
