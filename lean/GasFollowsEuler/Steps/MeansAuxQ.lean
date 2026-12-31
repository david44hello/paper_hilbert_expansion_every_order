-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxVel

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: the collision operator is small if the entropy production is
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Measurability of `dissipTerm : ℝ × ℝ → ℝ≥0∞`. -/
lemma measurable_dissipTerm :
    Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  have h3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const h3)

lemma prodAssoc_symm_coll_mp :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3,
      ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) =
        (Prod.mk v ⁻¹' s) ×ˢ u := by ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

lemma lintegral_abs_Q_slice_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|)
        ∂sphereProb := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hg_meas hg_meas measurable_const hg_nn hg_nn hg_bd hg_bd (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 =>
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1)))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (g v * g ws.1))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  refine lintegral_mono_ae ?_
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus g g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : g v * nu g v =
      ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have habs_le : |Q g v| ≤
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [hQ_eq]
    calc |∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
            ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ ws : Vec3 × Sphere2,
            |‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)|
            ∂((volume : Measure Vec3).prod sphereProb) := abs_integral_le_integral_abs
      _ = ∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
            ∂((volume : Measure Vec3).prod sphereProb) := by
          congr 1; ext ws; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h_abs_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
      ((volume : Measure Vec3).prod sphereProb) :=
    hdiff_int.abs.congr (Eventually.of_forall fun ws => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)])
  have h_ofReal : ENNReal.ofReal |Q g v| ≤
      ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ *
          |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int
      (Eventually.of_forall fun ws => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hvp_meas : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) :=
    (by unfold vPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1).measurable
  have hwp_meas : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) :=
    (by unfold wPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1).measurable
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ *
        |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).norm).mul
        (continuous_abs.measurable.comp
          (((hg_meas.comp hvp_meas).mul (hg_meas.comp hwp_meas)).sub
            (measurable_const.mul (hg_meas.comp measurable_fst)))))
  rw [MeasureTheory.lintegral_prod _ hmeas_ws.aemeasurable] at h_ofReal
  exact h_ofReal

end GasFollowsEuler.MeansAux
