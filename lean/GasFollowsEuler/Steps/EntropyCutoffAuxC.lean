-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part C: the entropy production of one velocity slice

The estimate for one slice from the proof of the H-theorem on the circle (`lem_H_vel_slice`, a private lemma of
`BoltzmannRelaxation.Proofs.PartA_H_K`), repeated here because private lemmas cannot be imported.
-/

namespace BoltzmannRelaxation

open MeasureTheory Set Filter

open scoped ENNReal RealInnerProductSpace

/-- Single-slice entropy dissipation estimate for `g + ε M` (`lem:H` core velocity step). -/
theorem ec_vel_slice
    {p M KM C_n m0 temp ε : ℝ} {u : Vec3}
    (hp : 6 < p) (hM0 : 0 ≤ M) (hKM_pos : 0 < KM) (hCn_nn : 0 ≤ C_n)
    (hm0 : 0 < m0) (htemp : 0 < temp) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hKM : ∀ v : Vec3, ang v ^ p * maxwellian m0 u temp v ≤ KM)
    {gx : Vec3 → ℝ} (hgx_meas : Measurable gx) (hgx_nn : ∀ v, 0 ≤ gx v)
    (hx_bd : weightedSupENNVel p gx ≤ ENNReal.ofReal M)
    (hx_log : ∀ᵐ v : Vec3 ∂volume,
      |Real.log ((gx v + ε * maxwellian m0 u temp v) / maxwellian m0 u temp v)| ≤ C_n * ang v ^ 2) :
    let Meq := maxwellian m0 u temp
    let gnx := fun v : Vec3 => gx v + ε * Meq v
    let IpReal := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) < ⊤ ∧
    (∫ v : Vec3, Real.log (gnx v / Meq v) * Q gx v) ≤
      -((1 / 4 : ℝ) * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb).toReal) +
      ε * C_n * (8 * M * KM * IpReal * IpReal) := by
  intro Meq gnx IpReal
  have hM_meas : Measurable Meq := by unfold Meq maxwellian; fun_prop
  have hM_pos : ∀ v, 0 < Meq v := fun v => maxwellian_pos hm0 htemp u v
  have hM_nn : ∀ v, 0 ≤ Meq v := fun v => le_of_lt (hM_pos v)
  have hM_bd : weightedSupENNVel p Meq ≤ ENNReal.ofReal KM := by
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ?_)
    dsimp only; rw [abs_of_nonneg (hM_nn v)]; exact ENNReal.ofReal_le_ofReal (hKM v)
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  have hIpReal_nn : 0 ≤ IpReal := ENNReal.toReal_nonneg
  have hgnx_meas : Measurable gnx := hgx_meas.add (measurable_const.mul hM_meas)
  have hgnx_pos : ∀ v, 0 < gnx v := fun v => add_pos_of_nonneg_of_pos (hgx_nn v) (mul_pos hε0 (hM_pos v))
  have hgnx_nn : ∀ v, 0 ≤ gnx v := fun v => le_of_lt (hgnx_pos v)
  have hgnx_bd : weightedSupENNVel p gnx ≤ ENNReal.ofReal (M + KM) := by
    have hae_g : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * gx v ≤ M := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |gx v|))] with v hv
      have hreal := (ENNReal.ofReal_le_ofReal_iff hM0).mp (le_trans hv hx_bd)
      rwa [abs_of_nonneg (hgx_nn v)] at hreal
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae_g] with v hv
    rw [abs_of_nonneg (hgnx_nn v)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ang v ^ p * (ε * Meq v) ≤ KM := by
      calc ang v ^ p * (ε * Meq v) = ε * (ang v ^ p * Meq v) := by ring
        _ ≤ 1 * KM := mul_le_mul hε1 (hKM v)
            (mul_nonneg (Real.rpow_nonneg (le_of_lt (ang_pos v)) _) (hM_nn v)) zero_le_one
        _ = KM := one_mul _
    dsimp only [gnx]; linarith
  let ψ : Vec3 → ℝ := fun v =>
    max (-(C_n * ang v ^ 2)) (min (C_n * ang v ^ 2) (Real.log (gnx v / Meq v)))
  have hψ_bd : ∀ v, |ψ v| ≤ C_n * ang v ^ 2 := fun v => by
    dsimp only [ψ]
    have hnn : 0 ≤ C_n * ang v ^ 2 := mul_nonneg hCn_nn (sq_nonneg _)
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hψ_meas : Measurable ψ := by
    have h1 : Measurable (fun v : Vec3 => C_n * ang v ^ 2) := by unfold ang angR; fun_prop
    have h2 : Measurable (fun v : Vec3 => Real.log (gnx v / Meq v)) :=
      Real.measurable_log.comp (hgnx_meas.div hM_meas)
    exact h1.neg.max (h1.min h2)
  have hx_ψ : ∀ᵐ v : Vec3 ∂volume, ψ v = Real.log (gnx v / Meq v) := by
    filter_upwards [hx_log] with v hv
    rw [abs_le] at hv; dsimp only [ψ]; rw [min_eq_right hv.2, max_eq_right hv.1]
  obtain ⟨hQ_gnx_int, h4int, hQ_gnx_eq⟩ := integral_mul_Q_eq_quarter hp (add_nonneg hM0 (le_of_lt hKM_pos))
    hCn_nn hgnx_meas hψ_meas hgnx_nn hgnx_bd hψ_bd
  -- Transfer `ψ = log(gnx / Meq)` to `v, w, v', w'` a.e. on `collMeasure`
  let Nset : Set Vec3 := {v | ψ v ≠ Real.log (gnx v / Meq v)}
  have hN_meas : MeasurableSet Nset :=
    (measurableSet_eq_fun hψ_meas (Real.measurable_log.comp (hgnx_meas.div hM_meas))).compl
  have hne_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ‖q.1.1 - q.1.2‖ ≠ 0 := by
    have hprod : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume), vw.1 - vw.2 ≠ 0 := by
      have hmeas_ne : MeasurableSet {vw : Vec3 × Vec3 | vw.1 - vw.2 ≠ 0} :=
        (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).compl
      exact (Measure.ae_prod_iff_ae_ae hmeas_ne).mpr (Eventually.of_forall fun v => by
        have hzero : volume {w : Vec3 | ¬v - w ≠ 0} = 0 := by
          have heq : {w : Vec3 | ¬v - w ≠ 0} = {v} := by ext w; simp [sub_eq_zero, eq_comm]
          rw [heq]; exact measure_singleton v
        exact ae_iff.mpr hzero)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hprod] with q hq
    exact norm_ne_zero_iff.mpr hq
  have hcoll_ψ_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
      ψ q.1.1 = Real.log (gnx q.1.1 / Meq q.1.1) ∧
      ψ q.1.2 = Real.log (gnx q.1.2 / Meq q.1.2) ∧
      ψ (vPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) ∧
      ψ (wPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) := by
    have h1 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ψ q.1.1 = Real.log (gnx q.1.1 / Meq q.1.1) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hx_ψ)
    have h2 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ψ q.1.2 = Real.log (gnx q.1.2 / Meq q.1.2) :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hx_ψ)
    have h3 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ψ (vPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1)) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
          ((measurable_const.indicator hN_meas).comp (by unfold vPost; fun_prop))
      have hl : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1) ∂collMeasure) = 0 := by
        unfold collMeasure
        rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
        rw [collision_exchange_lintegral (fun _ _ v' _ => Nset.indicator (fun _ => (1 : ℝ≥0∞)) v')
          ((measurable_const.indicator hN_meas).comp (measurable_fst.comp measurable_snd))]
        have hm2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) q.1.1) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
            ((measurable_const.indicator hN_meas).comp (measurable_fst.comp measurable_fst))
        refine (lintegral_eq_zero_iff' hm2.lintegral_prod_right'.lintegral_prod_right'.aemeasurable).mpr ?_
        filter_upwards [hx_ψ] with v hv
        have hv' : v ∉ Nset := by simp [Nset, hv]
        simp [Set.indicator_of_notMem hv']
      filter_upwards [(lintegral_eq_zero_iff hm1).mp hl, hne_ae] with q hq1 hq2
      have hpos : ENNReal.ofReal ‖q.1.1 - q.1.2‖ ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq2))
      have hind0 : Nset.indicator (fun _ => (1 : ℝ≥0∞)) (vPost q.1.1 q.1.2 q.2.1) = 0 :=
        (mul_eq_zero.mp hq1).resolve_left hpos
      by_contra hne
      have hmem : vPost q.1.1 q.1.2 q.2.1 ∈ Nset := hne
      simp [Set.indicator_of_mem hmem] at hind0
    have h4 : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
        ψ (wPost q.1.1 q.1.2 q.2.1) = Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) := by
      have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1)) :=
        (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
          ((measurable_const.indicator hN_meas).comp (by unfold wPost; fun_prop))
      have hl : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1) ∂collMeasure) = 0 := by
        unfold collMeasure
        rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
        rw [collision_exchange_lintegral (fun _ _ _ w' => Nset.indicator (fun _ => (1 : ℝ≥0∞)) w')
          ((measurable_const.indicator hN_meas).comp (measurable_snd.comp measurable_snd))]
        have hzero_v : ∀ v : Vec3,
            (∫⁻ w : Vec3, ∫⁻ _σ : Sphere2,
              ENNReal.ofReal ‖v - w‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) w ∂sphereProb) = 0 := by
          intro v
          have hm2 : Measurable (fun p : Vec3 × Sphere2 =>
              ENNReal.ofReal ‖v - p.1‖ * Nset.indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
            (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖v - p.1‖).mul
              ((measurable_const.indicator hN_meas).comp measurable_fst)
          refine (lintegral_eq_zero_iff' hm2.lintegral_prod_right'.aemeasurable).mpr ?_
          filter_upwards [hx_ψ] with w hw
          have hw' : w ∉ Nset := by simp [Nset, hw]
          simp [Set.indicator_of_notMem hw']
        simp_rw [hzero_v]; simp
      filter_upwards [(lintegral_eq_zero_iff hm1).mp hl, hne_ae] with q hq1 hq2
      have hpos : ENNReal.ofReal ‖q.1.1 - q.1.2‖ ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq2))
      have hind0 : Nset.indicator (fun _ => (1 : ℝ≥0∞)) (wPost q.1.1 q.1.2 q.2.1) = 0 :=
        (mul_eq_zero.mp hq1).resolve_left hpos
      by_contra hne
      have hmem : wPost q.1.1 q.1.2 q.2.1 ∈ Nset := hne
      simp [Set.indicator_of_mem hmem] at hind0
    filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
    exact ⟨hq1, hq2, hq3, hq4⟩
  have hsym_ae : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure,
      ‖q.1.1 - q.1.2‖ *
        (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
        (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1) - gnx q.1.1 * gnx q.1.2) =
      -(‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) := by
    filter_upwards [hcoll_ψ_ae] with q ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    have hM_eq := maxwellian_mul_post m0 temp u q.1.1 q.1.2 q.2
    have hlog_eq :
        Real.log (gnx q.1.1 / Meq q.1.1) + Real.log (gnx q.1.2 / Meq q.1.2) -
        Real.log (gnx (vPost q.1.1 q.1.2 q.2.1) / Meq (vPost q.1.1 q.1.2 q.2.1)) -
        Real.log (gnx (wPost q.1.1 q.1.2 q.2.1) / Meq (wPost q.1.1 q.1.2 q.2.1)) =
        Real.log ((gnx q.1.1 * gnx q.1.2) /
          (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))) := by
      rw [Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (hgnx_pos _)) (ne_of_gt (hM_pos _)),
        Real.log_div (ne_of_gt (mul_pos (hgnx_pos _) (hgnx_pos _)))
          (ne_of_gt (mul_pos (hgnx_pos _) (hgnx_pos _))),
        Real.log_mul (ne_of_gt (hgnx_pos _)) (ne_of_gt (hgnx_pos _)),
        Real.log_mul (ne_of_gt (hgnx_pos _)) (ne_of_gt (hgnx_pos _))]
      have hMlog : Real.log (Meq q.1.1) + Real.log (Meq q.1.2) =
          Real.log (Meq (vPost q.1.1 q.1.2 q.2.1)) + Real.log (Meq (wPost q.1.1 q.1.2 q.2.1)) := by
        rw [← Real.log_mul (ne_of_gt (hM_pos _)) (ne_of_gt (hM_pos _)),
          ← Real.log_mul (ne_of_gt (hM_pos _)) (ne_of_gt (hM_pos _))]
        exact congrArg Real.log hM_eq.symm
      linarith
    rw [hlog_eq]; ring
  have hdiss_int_coll : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) collMeasure :=
    h4int.neg.congr (by filter_upwards [hsym_ae] with q hq; dsimp only [Pi.neg_apply]; linarith)
  have hdiss_nn : ∀ q : (Vec3 × Vec3) × Sphere2,
      0 ≤ ‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)))) := by
    intro q
    refine mul_nonneg (norm_nonneg _) ?_
    have ha := mul_pos (hgnx_pos q.1.1) (hgnx_pos q.1.2)
    have hb := mul_pos (hgnx_pos (vPost q.1.1 q.1.2 q.2.1)) (hgnx_pos (wPost q.1.1 q.1.2 q.2.1))
    have h2 := two_mul_sub_sq_le_entropy_prod ha hb
    nlinarith [sq_nonneg (gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))]
  have hdiss_term_eq : ∀ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        dissipTerm (gnx q.1.1 * gnx q.1.2)
          (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) =
      ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
        ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
          Real.log ((gnx q.1.1 * gnx q.1.2) /
            (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) := by
    intro q
    have ha := mul_pos (hgnx_pos q.1.1) (hgnx_pos q.1.2)
    have hb := mul_pos (hgnx_pos (vPost q.1.1 q.1.2 q.2.1)) (hgnx_pos (wPost q.1.1 q.1.2 q.2.1))
    unfold dissipTerm
    rw [ite_eq_right (by intro h; linarith [h.1]),
      ite_eq_right (by intro h; rcases h with h | h <;> linarith),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
  have hlint_eq :
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) =
      ∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
          ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
            Real.log ((gnx q.1.1 * gnx q.1.2) /
              (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1))))) ∂collMeasure := by
    have hm_d : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
          ((gnx q.1.1 * gnx q.1.2 - gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) *
            Real.log ((gnx q.1.1 * gnx q.1.2) /
              (gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)))))) := by
      have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
      have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => gnx q.1.1 * gnx q.1.2) :=
        (hgnx_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hgnx_meas.comp (measurable_snd.comp measurable_fst))
      have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          gnx (vPost q.1.1 q.1.2 q.2.1) * gnx (wPost q.1.1 q.1.2 q.2.1)) :=
        (hgnx_meas.comp (by unfold vPost; fun_prop)).mul
          (hgnx_meas.comp (by unfold wPost; fun_prop))
      exact ENNReal.measurable_ofReal.comp
        (h1.mul ((h2.sub h3).mul (Real.measurable_log.comp (h2.div h3))))
    unfold collMeasure
    rw [lintegral_prod _ hm_d.aemeasurable, lintegral_prod _ hm_d.lintegral_prod_right'.aemeasurable]
    congr 1; ext v; congr 1; ext w; congr 1; ext σ
    exact hdiss_term_eq ((v, w), σ)
  have hlint_lt_top :
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb) < ⊤ := by
    rw [hlint_eq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hdiss_nn)).mp hdiss_int_coll.hasFiniteIntegral
  have hQ_gnx_val : (∫ v : Vec3, ψ v * Q gnx v) =
      -((1 / 4 : ℝ) * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ *
          dissipTerm (gnx v * gnx w) (gnx (vPost v w σ.1) * gnx (wPost v w σ.1)) ∂sphereProb).toReal) := by
    rw [hQ_gnx_eq, integral_congr_ae hsym_ae, integral_neg, hlint_eq,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdiss_nn)
        hdiss_int_coll.aestronglyMeasurable]
    ring
  -- Remainder bound via `integrable_mul_Qplus_and_loss`
  have hgM := integrable_mul_Qplus_and_loss hp hM0 (le_of_lt hKM_pos) hCn_nn
    hgx_meas hM_meas hψ_meas hgx_nn hM_nn hx_bd hM_bd hψ_bd
  have hMg := integrable_mul_Qplus_and_loss hp (le_of_lt hKM_pos) hM0 hCn_nn
    hM_meas hgx_meas hψ_meas hM_nn hgx_nn hM_bd hx_bd hψ_bd
  have hR_int : Integrable (fun v : Vec3 =>
      ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) volume ∧
      |∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)| ≤
        C_n * (8 * M * KM * IpReal * IpReal) := by
    have h1_int : Integrable (fun v : Vec3 => |ψ v| * Qplus gx Meq v) volume := by
      have h1 := hgM.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
          ‖v - w‖ * |ψ v| * (gx (vPost v w σ.1) * Meq (wPost v w σ.1)) ∂sphereProb) =
          fun v => |ψ v| * Qplus gx Meq v := by
        ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w
        rw [← integral_const_mul]; congr 1; ext σ; ring
      rwa [hrew] at h1
    have h2_int : Integrable (fun v : Vec3 => |ψ v| * Qplus Meq gx v) volume := by
      have h1 := hMg.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
          ‖v - w‖ * |ψ v| * (Meq (vPost v w σ.1) * gx (wPost v w σ.1)) ∂sphereProb) =
          fun v => |ψ v| * Qplus Meq gx v := by
        ext v; unfold Qplus; rw [← integral_const_mul]; congr 1; ext w
        rw [← integral_const_mul]; congr 1; ext σ; ring
      rwa [hrew] at h1
    have h3_int : Integrable (fun v : Vec3 => |ψ v| * (gx v * nu Meq v)) volume := by
      have h1 := hgM.2.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
          ‖v - w‖ * |ψ v| * (gx v * Meq w) ∂sphereProb) =
          fun v => |ψ v| * (gx v * nu Meq v) := by
        ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      rwa [hrew] at h1
    have h4_int : Integrable (fun v : Vec3 => |ψ v| * (Meq v * nu gx v)) volume := by
      have h1 := hMg.2.1.integral_prod_left.integral_prod_left
      have hrew : (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2,
          ‖v - w‖ * |ψ v| * (Meq v * gx w) ∂sphereProb) =
          fun v => |ψ v| * (Meq v * nu gx v) := by
        ext v; unfold nu; simp only [integral_const, probReal_univ, one_smul]
        rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext w; ring
      rwa [hrew] at h1
    have hdom_R : Integrable (fun v : Vec3 =>
        |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
        |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v)) volume :=
      ((h1_int.add h2_int).add h3_int).add h4_int
    have hm_R : Measurable (fun v : Vec3 =>
        ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) := by
      have hm1 : Measurable (Qplus gx Meq) := by
        have hq : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ‖q.1.1 - q.1.2‖ * (gx (vPost q.1.1 q.1.2 q.2.1) * Meq (wPost q.1.1 q.1.2 q.2.1))) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
            ((hgx_meas.comp (by unfold vPost; fun_prop)).mul (hM_meas.comp (by unfold wPost; fun_prop)))
        exact (hq.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
      have hm2 : Measurable (Qplus Meq gx) := by
        have hq : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ‖q.1.1 - q.1.2‖ * (Meq (vPost q.1.1 q.1.2 q.2.1) * gx (wPost q.1.1 q.1.2 q.2.1))) :=
          (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
            ((hM_meas.comp (by unfold vPost; fun_prop)).mul (hgx_meas.comp (by unfold wPost; fun_prop)))
        exact (hq.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
      have hm3 : Measurable (nu Meq) := by
        have hq : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * Meq q.2) :=
          (by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (hM_meas.comp measurable_snd)
        exact hq.stronglyMeasurable.integral_prod_right'.measurable
      have hm4 : Measurable (nu gx) := by
        have hq : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * gx q.2) :=
          (by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (hgx_meas.comp measurable_snd)
        exact hq.stronglyMeasurable.integral_prod_right'.measurable
      exact hψ_meas.mul (((hm1.add hm2).sub (hgx_meas.mul hm3)).sub (hM_meas.mul hm4))
    have hpt_R : ∀ v : Vec3,
        ‖ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ ≤
          |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
          |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v) := by
      intro v
      have ha : 0 ≤ Qplus gx Meq v := integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hgx_nn _) (hM_nn _))
      have hb : 0 ≤ Qplus Meq gx v := integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hM_nn _) (hgx_nn _))
      have hc : 0 ≤ gx v * nu Meq v := mul_nonneg (hgx_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hM_nn _))
      have hd : 0 ≤ Meq v * nu gx v := mul_nonneg (hM_nn _) (integral_nonneg fun w =>
        mul_nonneg (norm_nonneg _) (hgx_nn _))
      rw [Real.norm_eq_abs, abs_mul]
      have htri : |Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v| ≤
          Qplus gx Meq v + Qplus Meq gx v + gx v * nu Meq v + Meq v * nu gx v := by
        rw [abs_le]; constructor <;> linarith
      calc |ψ v| * |Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v|
          ≤ |ψ v| * (Qplus gx Meq v + Qplus Meq gx v + gx v * nu Meq v + Meq v * nu gx v) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = _ := by ring
    have hint_R := hdom_R.mono' hm_R.aestronglyMeasurable (Eventually.of_forall hpt_R)
    refine ⟨hint_R, ?_⟩
    have hfin_bound : ENNReal.ofReal (2 * C_n * M * KM) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) ≠ ⊤ :=
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp).ne
    have htoReal_val : (ENNReal.ofReal (2 * C_n * M * KM) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))))).toReal =
        2 * C_n * M * KM * IpReal * IpReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hb1 : (∫ v : Vec3, |ψ v| * Qplus gx Meq v) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn1 : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus gx Meq v := fun v =>
        mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hgx_nn _) (hM_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn1) h1_int.aestronglyMeasurable
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hgM.2.2.1
    have hb2 : (∫ v : Vec3, |ψ v| * Qplus Meq gx v) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn2 : ∀ v : Vec3, 0 ≤ |ψ v| * Qplus Meq gx v := fun v =>
        mul_nonneg (abs_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hM_nn _) (hgx_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn2) h2_int.aestronglyMeasurable
      have hle := hMg.2.2.1
      rw [show 2 * C_n * KM * M = 2 * C_n * M * KM by ring] at hle
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hle
    have hb3 : (∫ v : Vec3, |ψ v| * (gx v * nu Meq v)) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn3 : ∀ v : Vec3, 0 ≤ |ψ v| * (gx v * nu Meq v) := fun v =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (hgx_nn _) (integral_nonneg fun w =>
          mul_nonneg (norm_nonneg _) (hM_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn3) h3_int.aestronglyMeasurable
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hgM.2.2.2
    have hb4 : (∫ v : Vec3, |ψ v| * (Meq v * nu gx v)) ≤ 2 * C_n * M * KM * IpReal * IpReal := by
      have hnn4 : ∀ v : Vec3, 0 ≤ |ψ v| * (Meq v * nu gx v) := fun v =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (hM_nn _) (integral_nonneg fun w =>
          mul_nonneg (norm_nonneg _) (hgx_nn _)))
      have heq := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn4) h4_int.aestronglyMeasurable
      have hle := hMg.2.2.2
      rw [show 2 * C_n * KM * M = 2 * C_n * M * KM by ring] at hle
      rw [heq, ← htoReal_val]
      exact ENNReal.toReal_mono hfin_bound hle
    have h12 : Integrable (fun v : Vec3 => |ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v) volume :=
      h1_int.add h2_int
    have h123 : Integrable (fun v : Vec3 =>
        (|ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v) + |ψ v| * (gx v * nu Meq v)) volume :=
      h12.add h3_int
    calc |∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)|
        = ‖∫ v : Vec3, ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ v : Vec3, ‖ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Vec3, (|ψ v| * Qplus gx Meq v + |ψ v| * Qplus Meq gx v +
            |ψ v| * (gx v * nu Meq v) + |ψ v| * (Meq v * nu gx v)) :=
          integral_mono hint_R.norm hdom_R hpt_R
      _ = (∫ v, |ψ v| * Qplus gx Meq v) + (∫ v, |ψ v| * Qplus Meq gx v) +
          (∫ v, |ψ v| * (gx v * nu Meq v)) + (∫ v, |ψ v| * (Meq v * nu gx v)) := by
          rw [integral_add h123 h4_int, integral_add h12 h3_int, integral_add h1_int h2_int]
      _ ≤ 2 * C_n * M * KM * IpReal * IpReal + 2 * C_n * M * KM * IpReal * IpReal +
          2 * C_n * M * KM * IpReal * IpReal + 2 * C_n * M * KM * IpReal * IpReal := by linarith
      _ = C_n * (8 * M * KM * IpReal * IpReal) := by ring
  refine ⟨hlint_lt_top, ?_⟩
  have hsplit_ae : ∀ᵐ v : Vec3 ∂volume,
      Real.log (gnx v / Meq v) * Q gx v =
        ψ v * Q gnx v -
          ε * (ψ v * (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) := by
    filter_upwards [hx_ψ, Q_add_eps_maxwellian_ae hp hM0 hm0 htemp hε0 hgx_meas hgx_nn hx_bd] with v hv1 hv2
    rw [← hv1, hv2]; ring
  rw [integral_congr_ae hsplit_ae, integral_sub hQ_gnx_int (hR_int.1.const_mul ε),
    integral_const_mul, hQ_gnx_val]
  have hR_le : -(ε * ∫ v : Vec3, ψ v *
      (Qplus gx Meq v + Qplus Meq gx v - gx v * nu Meq v - Meq v * nu gx v)) ≤
      ε * C_n * (8 * M * KM * IpReal * IpReal) := by
    have habs := hR_int.2
    rw [abs_le] at habs
    nlinarith
  linarith

end BoltzmannRelaxation
