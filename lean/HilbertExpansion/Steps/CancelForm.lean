-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the form of the second term, (3.11)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

theorem cf_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  unfold ang angR
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem cf_exp {d : ℝ} (hd : |d| ≤ 1 / 2) : |Real.exp d - 1| ≤ 1 := by
  have := Real.abs_exp_sub_one_le (x := d) (by linarith)
  linarith

/-- The kernel of `Q(h, h) / h`. -/
noncomputable def cfK (ψ h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * (h p.1 * (Real.exp (cnD ψ ((v, p.1), p.2)) - 1)) ∂((volume : Measure Vec3).prod sphereProb)

private lemma cf_int_one {h : Vec3 → ℝ} (hh : CnFine h) (v : Vec3) : Integrable fun w => ‖v - w‖ * h w := by
  refine (hh.int.const_mul (‖v‖ + 1)).mono' ((by fun_prop : Measurable fun w : Vec3 => ‖v - w‖).mul hh.meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have h1 := norm_sub_le v w
  have h2 := cf_norm_le w
  have h3 := one_le_ang w
  have h4 : ‖v - w‖ ≤ (‖v‖ + 1) * ang w := by nlinarith only [h1, h2, h3, norm_nonneg v]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

/-- `Q(h, h)(v) = h(v) ∫ |v - w| h(w) (e^δ - 1)`, if `h' h'_* = e^δ h h_*`. -/
theorem cf_quot {h ψ : Vec3 → ℝ} (hψ : Measurable ψ) (hd : ∀ q, |cnD ψ q| ≤ 1 / 2) (hh : CnFine h)
    (hc : ∀ q, cnY h q = Real.exp (cnD ψ q) * cnX h q) (v : Vec3) : Q h v = h v * cfK ψ h v := by
  have i0 := cf_int_one hh v
  have i1 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * h p.1) ((volume : Measure Vec3).prod sphereProb) := i0.comp_fst sphereProb
  have hmap : Measurable fun p : Vec3 × Sphere2 => ((v, p.1), p.2) := by fun_prop
  have mE : Measurable fun p : Vec3 × Sphere2 => Real.exp (cnD ψ ((v, p.1), p.2)) :=
    Real.measurable_exp.comp ((ErrAux.measurable_collDiff hψ).comp hmap)
  have mN : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖ := by fun_prop
  have i2 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (h p.1 * Real.exp (cnD ψ ((v, p.1), p.2))))
      ((volume : Measure Vec3).prod sphereProb) := by
    refine (i1.const_mul 2).mono' (mN.mul ((hh.meas.comp measurable_fst).mul mE)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have h1 := abs_le.1 (cf_exp (hd ((v, p.1), p.2)))
    have h2 : 0 ≤ ‖v - p.1‖ * h p.1 := mul_nonneg (norm_nonneg _) (hh.nonneg _)
    have h3 := Real.exp_pos (cnD ψ ((v, p.1), p.2))
    rw [Real.norm_eq_abs, ← mul_assoc, abs_of_nonneg (mul_nonneg h2 h3.le), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [h1.2]) h2
  have q1 : Qplus h h v = ∫ p : Vec3 × Sphere2, h v * (‖v - p.1‖ * (h p.1 * Real.exp (cnD ψ ((v, p.1), p.2))))
      ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [integral_prod _ (i2.const_mul (h v))]
    unfold Qplus
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_))
    have h5 : h (vPost v w σ.1) * h (wPost v w σ.1) = Real.exp (cnD ψ ((v, w), σ)) * (h v * h w) := hc ((v, w), σ)
    show ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) = h v * (‖v - w‖ * (h w * Real.exp (cnD ψ ((v, w), σ))))
    rw [h5]
    ring
  have q2 : nu h v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * h p.1 ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [integral_prod _ i1]
    unfold nu
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show ‖v - w‖ * h w = ∫ _ : Sphere2, ‖v - w‖ * h w ∂sphereProb
    simp
  have q3 : cfK ψ h v = (∫ p : Vec3 × Sphere2, ‖v - p.1‖ * (h p.1 * Real.exp (cnD ψ ((v, p.1), p.2)))
      ∂((volume : Measure Vec3).prod sphereProb)) - ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * h p.1 ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← integral_sub i2 i1]
    unfold cfK
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  unfold Q
  rw [q1, q2, q3, integral_const_mul]
  ring

private lemma cf_bilin {a b ψ : Vec3 → ℝ} (hψ : Measurable ψ) (hd : ∀ q, |cnD ψ q| ≤ 1 / 2) (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable fun v => ang v * |a v|) (ib : Integrable fun v => ang v * |b v|) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * (Real.exp (cnD ψ q) - 1)) collMeasure := by
  have ia' : Integrable (fun v => ang v * (1 : ℝ) * |a v|) := by simpa using ia
  have ib' : Integrable (fun v => ang v * (1 : ℝ) * |b v|) := by simpa using ib
  exact (ErrAux.bilin_bound (a := a) (b := b) (μ := fun _ => (1 : ℝ)) (Ψ := fun q => Real.exp (cnD ψ q) - 1) (S := 1) zero_le_one
    ha hb ((Real.measurable_exp.comp (ErrAux.measurable_collDiff hψ)).sub measurable_const) (fun _ => zero_le_one)
    (fun q => (cf_exp (hd q)).trans (by norm_num)) ia ia' ib ib').1

/-- (3.11), the form of `𝖶₂`. -/
theorem cn_second_form {g h ψ : Vec3 → ℝ} {S : Set Vec3} (hS : MeasurableSet S) (hψ : Measurable ψ)
    (hd : ∀ q, |cnD ψ q| ≤ 1 / 2) (hg : CnFine g) (hh : CnFine h) (hpos : ∀ v, 0 < h v)
    (hc : ∀ q, cnY h q = Real.exp (cnD ψ q) * cnX h q) :
    Integrable (fun v => (g v - h v) * (Q h v / h v)) (volume.restrict S) ∧ Integrable (cnU ψ g h S) collMeasure ∧
      (∫ v in S, (g v - h v) * (Q h v / h v)) = 1 / 2 * (∫ q, cnU ψ g h S q ∂collMeasure) := by
  obtain ⟨G, hG⟩ : ∃ G : Vec3 → ℝ, G = S.indicator (fun v => g v - h v) := ⟨_, rfl⟩
  have mG : Measurable G := by
    rw [hG]
    exact (hg.meas.sub hh.meas).indicator hS
  have iG : Integrable fun v => ang v * |G v| := by
    refine (hg.int.add hh.int).mono' (ErrDenseAux.measurable_ang.mul (continuous_abs.measurable.comp mG)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have h1 : |G v| ≤ |g v| + |h v| := by
      rw [hG]
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
        exact abs_sub (g v) (h v)
      · rw [Set.indicator_of_notMem hv, abs_zero]
        positivity
    have h2 := mul_le_mul_of_nonneg_left h1 (ang_pos v).le
    show ‖ang v * |G v|‖ ≤ ang v * |g v| + ang v * |h v|
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _))]
    linarith only [h2]
  have iT := cf_bilin hψ hd mG hh.meas iG hh.int
  have iT' := cf_bilin hψ hd hh.meas mG hh.int iG
  -- the exchange of the two particles
  have eT : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (h q.1.1 * G q.1.2) * (Real.exp (cnD ψ q) - 1) ∂collMeasure) =
      ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1) ∂collMeasure := by
    have m1 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.1 := measurable_fst.comp measurable_fst
    have m2 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.2 := measurable_snd.comp measurable_fst
    have m3 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.1 := measurable_fst.comp measurable_snd
    have m4 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.2 := measurable_snd.comp measurable_snd
    have hH : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) =>
        G z.1.1 * h z.1.2 * (Real.exp (ψ z.2.1 + ψ z.2.2 - ψ z.1.1 - ψ z.1.2) - 1) :=
      ((mG.comp m1).mul (hh.meas.comp m2)).mul
        ((Real.measurable_exp.comp ((((hψ.comp m3).add (hψ.comp m4)).sub (hψ.comp m1)).sub (hψ.comp m2))).sub measurable_const)
    have key := collision_swap_vw_integral
      (fun v w v' w' => G v * h w * (Real.exp (ψ v' + ψ w' - ψ v - ψ w) - 1)) hH
      (iT.congr (Filter.Eventually.of_forall fun q => by
        show ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1) = _
        rw [cn_diff, mul_assoc]))
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      have e : ψ (wPost q.1.1 q.1.2 q.2.1) + ψ (vPost q.1.1 q.1.2 q.2.1) - ψ q.1.2 - ψ q.1.1 = cnD ψ q := by
        rw [cn_diff]
        ring
      show ‖q.1.1 - q.1.2‖ * (h q.1.1 * G q.1.2) * (Real.exp (cnD ψ q) - 1) = ‖q.1.1 - q.1.2‖ * (G q.1.2 * h q.1.1 *
        (Real.exp (ψ (wPost q.1.1 q.1.2 q.2.1) + ψ (vPost q.1.1 q.1.2 q.2.1) - ψ q.1.2 - ψ q.1.1) - 1))
      rw [e]
      ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      show ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2 *
        (Real.exp (ψ (vPost q.1.1 q.1.2 q.2.1) + ψ (wPost q.1.1 q.1.2 q.2.1) - ψ q.1.1 - ψ q.1.2) - 1)) =
          ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1)
      rw [cn_diff]
      ring
  -- the integral over the velocities as an integral over the collisions
  obtain ⟨F, hF⟩ : ∃ F : Vec3 × (Vec3 × Sphere2) → ℝ,
      F = fun z => ‖z.1 - z.2.1‖ * (G z.1 * h z.2.1) * (Real.exp (cnD ψ ((z.1, z.2.1), z.2.2)) - 1) := ⟨_, rfl⟩
  have mp : MeasurePreserving (MeasurableEquiv.prodAssoc : (Vec3 × Vec3) × Sphere2 ≃ᵐ Vec3 × (Vec3 × Sphere2)) collMeasure
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb)) := measurePreserving_prodAssoc _ _ _
  have iF : Integrable F ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb)) := by
    refine (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 (iT.congr (Filter.Eventually.of_forall fun q => ?_))
    rw [hF]
    rfl
  have eF : (∫ z, F z ∂((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))) =
      ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1) ∂collMeasure := by
    rw [← mp.integral_comp' F, hF]
    rfl
  have hin : ∀ v, (∫ p, F (v, p) ∂((volume : Measure Vec3).prod sphereProb)) = S.indicator (fun v => (g v - h v) * (Q h v / h v)) v := by
    intro v
    have e1 : (∫ p, F (v, p) ∂((volume : Measure Vec3).prod sphereProb)) = G v * cfK ψ h v := by
      unfold cfK
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      rw [hF]
      show ‖v - p.1‖ * (G v * h p.1) * (Real.exp (cnD ψ ((v, p.1), p.2)) - 1) = _
      ring
    rw [e1, hG]
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, cf_quot hψ hd hh hc v, mul_div_cancel_left₀ _ (hpos v).ne']
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]
  have iV : Integrable (S.indicator (fun v => (g v - h v) * (Q h v / h v))) :=
    iF.integral_prod_left.congr (Filter.Eventually.of_forall hin)
  have eV : (∫ v in S, (g v - h v) * (Q h v / h v)) = ∫ z, F z ∂((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb)) := by
    rw [← integral_indicator hS, integral_prod _ iF]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => (hin v).symm)
  have hU : ∀ q, cnU ψ g h S q = ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1) +
      ‖q.1.1 - q.1.2‖ * (h q.1.1 * G q.1.2) * (Real.exp (cnD ψ q) - 1) := by
    intro q
    rw [hG]
    unfold cnU cnT cnR
    ring
  refine ⟨(integrable_indicator_iff hS).1 iV, (iT.add iT').congr (Filter.Eventually.of_forall fun q => (hU q).symm), ?_⟩
  have eU : (∫ q, cnU ψ g h S q ∂collMeasure) =
      (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (G q.1.1 * h q.1.2) * (Real.exp (cnD ψ q) - 1) ∂collMeasure) +
        ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (h q.1.1 * G q.1.2) * (Real.exp (cnD ψ q) - 1) ∂collMeasure :=
    (integral_congr_ae (Filter.Eventually.of_forall hU)).trans (integral_add iT iT')
  rw [eV, eF, eU, eT]
  ring

end HilbertExpansion
