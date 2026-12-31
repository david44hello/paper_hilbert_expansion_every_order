-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoffAuxB

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part E: the inequality for `∫∫ χ k f log f`

The function `(f + ε M_*) log (f + ε M_*)` along the free paths, and the limit `ε → 0`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `(f + ε M_*) log (f + ε M_*)`. For `ε = 0` it is `f log f`. -/
noncomputable def ecL (ε : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  (f r z + ε * stdGas z.2) * Real.log (f r z + ε * stdGas z.2)

/-- The derivative of `ecL` along a free path. -/
noncomputable def ecDL (ε : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  (Real.log (f r z + ε * stdGas z.2) + 1) * Q (fun w => f r (z.1, w)) z.2

theorem ec_feps_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (ε : ℝ) :
    Measurable fun q : ℝ × Phase => f q.1 q.2 + ε * stdGas q.2.2 :=
  Measurable.add hf ((ec_std_meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul ε)

theorem ecL_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (ε : ℝ) :
    Measurable (Function.uncurry (ecL ε f)) :=
  (ec_feps_meas hf ε).mul (Real.measurable_log.comp (ec_feps_meas hf ε))

theorem ec_Qf_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × Phase => Q (fun w => f q.1 (q.2.1, w)) q.2.2 := by
  have h1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) (w : Vec3) => f p.1 (p.2, w)) :=
    hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
  have h2 := (ec_Q_meas h1).comp (by fun_prop : Measurable fun q : ℝ × Phase => ((q.1, q.2.1), q.2.2))
  simp only [Function.comp_def] at h2
  exact h2

/-- Along almost every free path `ecL ε f` is the integral of `ecDL ε f`. -/
theorem ecL_mild {p t₀ T : ℝ} (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc t₀ T,
      IntervalIntegrable (fun q => ecDL ε f q (ecShift (q - t₀) z)) volume t₀ r ∧
        ecL ε f r (ecShift (r - t₀) z) = ecL ε f t₀ z + ∫ q in t₀..r, ecDL ε f q (ecShift (q - t₀) z) := by
  filter_upwards [hf.mild] with z hz r hr
  set c := ε * stdGas z.2 with hc
  have hcpos : 0 < c := mul_pos hε (ec_std_pos _)
  set φ : ℝ → ℝ := fun q => f q (z.1 + (q - t₀) * z.2 0, z.2) + c with hφ
  set qq : ℝ → ℝ := fun q => Q (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 with hqq
  have ht0 : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT⟩
  have hsub : ∀ q ∈ Icc t₀ r, q ∈ Icc t₀ T := fun q hq => ⟨hq.1, hq.2.trans hr.2⟩
  have hq_int : IntervalIntegrable qq volume t₀ r := (hz r hr).1
  have hφ0 : φ t₀ = f t₀ z + c := by simp [hφ]
  have hφ_eq : ∀ q ∈ Icc t₀ r, φ q = φ t₀ + ∫ s in t₀..q, qq s := by
    intro q hq
    have h := (hz q (hsub q hq)).2
    rw [hφ0]; simp only [hφ, hqq]
    rw [h]; simp only [inv_one, one_mul]; ring
  have hφ_cont : ContinuousOn φ (Icc t₀ r) := by
    have hon : IntegrableOn qq (uIcc t₀ r) volume := by
      rw [uIcc_of_le hr.1]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mp hq_int
    have h1 : ContinuousOn (fun q => φ t₀ + ∫ s in t₀..q, qq s) (uIcc t₀ r) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval hon)
    rw [uIcc_of_le hr.1] at h1
    exact h1.congr hφ_eq
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hφ_lo : ∀ q ∈ Icc t₀ r, c ≤ φ q := fun q hq => by
    have := hf.nonneg q (hsub q hq) (z.1 + (q - t₀) * z.2 0, z.2)
    simp only [hφ]; linarith
  have hφ_pos : ∀ q ∈ Icc t₀ r, φ q ≠ 0 := fun q hq => (hcpos.trans_le (hφ_lo q hq)).ne'
  have hcomp := ac_comp_sub_eq_integral (a := t₀) (t := r) (c := c) (B := max B c) (g := φ) (q := qq)
    (Ψ := fun x => x * Real.log x) (Ψ' := fun x => Real.log x + 1) hr.1 hcpos (le_max_right _ _) hq_int hφ_eq
    (fun q hq => ⟨hφ_lo q hq, ((le_abs_self _).trans (hB q hq)).trans (le_max_left _ _)⟩)
    (fun x hx => Real.hasDerivAt_mul_log (by have := hx.1; intro h0; rw [h0] at this; linarith))
    (by
      refine ContinuousOn.add (Real.continuousOn_log.mono fun x hx => ?_) continuousOn_const
      have := hx.1
      intro h0
      rw [mem_singleton_iff] at h0
      rw [h0] at this; linarith)
  have hint : IntervalIntegrable (fun q => (Real.log (φ q) + 1) * qq q) volume t₀ r := by
    refine hq_int.continuousOn_mul ?_
    rw [uIcc_of_le hr.1]
    exact (hφ_cont.log hφ_pos).add continuousOn_const
  have e0 : ecL ε f t₀ z = φ t₀ * Real.log (φ t₀) := by rw [hφ0]; simp only [ecL, hc]
  have e1 : ecL ε f r (ecShift (r - t₀) z) = φ r * Real.log (φ r) := rfl
  have e2 : (fun q => ecDL ε f q (ecShift (q - t₀) z)) = fun q => (Real.log (φ q) + 1) * qq q := rfl
  rw [e2]
  refine ⟨hint, ?_⟩
  rw [e0, e1]
  linarith [hcomp]

/-- The bound for `ecL ε f`, uniform for `ε ∈ [0, 1]`. -/
theorem ecL_bound {p W t₀ T : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ}
    (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z) (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ r ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume,
      |ecL ε f r z| ≤ C * ang z.2 ^ (-5 : ℝ) := by
  obtain ⟨KM, hKM, _, hKM2⟩ := ec_std_bound (p := p) (by linarith)
  obtain ⟨C, hC, hCb⟩ := ec_ent_bound (K := W + KM) hp
  refine ⟨C, hC, fun ε hε0 hε1 r hr => ?_⟩
  filter_upwards [ec_ae_bound hW (hb r hr)] with z hz
  rw [abs_of_nonneg (hf0 r hr z)] at hz
  have hs := ec_std_pos z.2
  refine hCb z.2 _ (add_nonneg (hf0 r hr z) (mul_nonneg hε0 hs.le)) ?_
  have h1 : ε * stdGas z.2 ≤ KM * ang z.2 ^ (-p) := (mul_le_of_le_one_left hs.le hε1).trans (hKM2 z.2)
  rw [add_mul]; exact add_le_add hz h1

/-! ### Integrals against `Q(f, f)` over `(t, x, v)` -/

theorem ec_joint_Q {p W C s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hC : 0 ≤ C) {f : ℝ → Phase → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) {ψ : ℝ × Phase → ℝ} (hψm : Measurable ψ)
    (hψ : ∀ r ∈ Icc s t, ∀ᵐ z : Phase ∂volume, |ψ (r, z)| ≤ C * ang z.2 ^ 2) :
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (c (q.1, q.2.1) * (ψ q * Q (fun w => f q.1 (q.2.1, w)) q.2.2)))
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hQm := ec_Qf_meas hfm
  obtain ⟨K, hK0, hK⟩ := ec_bdd hχs hc
  have hbase : Integrable (fun q : ℝ × Phase => χ q.2.1 * (ψ q * Q (fun w => f q.1 (q.2.1, w)) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) := by
    have hm : Measurable fun q : ℝ × Phase => χ q.2.1 * (ψ q * Q (fun w => f q.1 (q.2.1, w)) q.2.2) :=
      (hχ.measurable.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.1)).mul (hψm.mul hQm)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hmn : Measurable fun q : ℝ × Phase =>
        ENNReal.ofReal ‖χ q.2.1 * (ψ q * Q (fun w => f q.1 (q.2.1, w)) q.2.2)‖ :=
      ENNReal.measurable_ofReal.comp hm.norm
    rw [lintegral_prod _ hmn.aemeasurable]
    set I := ENNReal.ofReal (4 * C * W * W) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) with hI
    have hItop : I < ⊤ := ec_Ip_lt hp _
    have hslice : ∀ r ∈ Ioc s t, (∫⁻ z : Phase,
        ENNReal.ofReal ‖χ z.1 * (ψ (r, z) * Q (fun w => f r (z.1, w)) z.2)‖) ≤
          (∫⁻ x : ℝ, ENNReal.ofReal ‖χ x‖) * I := by
      intro r hr
      have hrI := Ioc_subset_Icc_self hr
      have hmr : Measurable fun z : Phase => ENNReal.ofReal ‖χ z.1 * (ψ (r, z) * Q (fun w => f r (z.1, w)) z.2)‖ :=
        hmn.comp (measurable_prodMk_left (x := r))
      have hψ' : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, |ψ (r, (x, v))| ≤ C * ang v ^ 2 := by
        have h' := hψ r hrI
        rw [Measure.volume_eq_prod] at h'
        exact Measure.ae_ae_of_ae_prod h'
      have hmχ : Measurable fun x : ℝ => ENNReal.ofReal ‖χ x‖ := ENNReal.measurable_ofReal.comp hχ.measurable.norm
      rw [Measure.volume_eq_prod, lintegral_prod _ hmr.aemeasurable, ← lintegral_mul_const _ hmχ]
      refine lintegral_mono_ae ?_
      filter_upwards [ec_ae_velAdm (ec_meas_slice hfm r) (hf0 r hrI) (hb r hrI), hψ'] with x hx1 hx2
      have h1 := ec_psiQ_le hp hW hC hx1 hx2
      calc (∫⁻ v : Vec3, ENNReal.ofReal ‖χ x * (ψ (r, (x, v)) * Q (fun w => f r (x, w)) v)‖)
          = ∫⁻ v : Vec3, ENNReal.ofReal ‖χ x‖ * ENNReal.ofReal ‖ψ (r, (x, v)) * Q (fun w => f r (x, w)) v‖ := by
            refine lintegral_congr fun v => ?_
            rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
        _ = ENNReal.ofReal ‖χ x‖ * ∫⁻ v : Vec3, ENNReal.ofReal ‖ψ (r, (x, v)) * Q (fun w => f r (x, w)) v‖ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ‖χ x‖ * I := by gcongr
    have hχfin : (∫⁻ x : ℝ, ENNReal.ofReal ‖χ x‖) < ⊤ :=
      (hasFiniteIntegral_iff_norm _).mp (hχ.integrable_of_hasCompactSupport hχs).hasFiniteIntegral
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hslice) ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hχfin hItop) ENNReal.ofReal_lt_top
  have hmall : AEStronglyMeasurable (fun q : ℝ × Phase => χ q.2.1 * (c (q.1, q.2.1) *
      (ψ q * Q (fun w => f q.1 (q.2.1, w)) q.2.2))) ((volume.restrict (Ioc s t)).prod volume) :=
    ((hχ.measurable.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.1)).aestronglyMeasurable).mul
      ((ec_aesm hc).mul (hψm.mul hQm).aestronglyMeasurable)
  refine (hbase.norm.const_mul K).mono' hmall ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with q hq
  have h1 := hK q.1 (Ioc_subset_Icc_self hq) q.2.1
  rw [← mul_assoc, norm_mul, norm_mul (χ q.2.1) (ψ q * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-! ### Fubini in the form `∫∫ (∫ dv) dx dt` -/

theorem ec_assoc_mp (s t : ℝ) : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × Vec3 ≃ᵐ ℝ × ℝ × Vec3)
    (((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)).prod (volume : Measure Vec3))
    ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  rw [Measure.volume_eq_prod ℝ Vec3]
  exact measurePreserving_prodAssoc _ _ _

theorem ec_ae_velAdm_prod {p W s t : ℝ} {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z) (hb : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W) :
    ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)),
      q.1 ∈ Ioc s t ∧ VelAdm p W (fun v => f q.1 (q.2, v)) := by
  have hm : Measurable fun q : ℝ × Phase => ENNReal.ofReal (ang q.2.2 ^ p * |f q.1 q.2|) :=
    ENNReal.measurable_ofReal.comp (((ec_ang_rpow_meas p).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).mul
      (continuous_abs.measurable.comp hfm))
  have h1 := ec_ae_prod (s := s) (t := t)
    (P := fun q => ENNReal.ofReal (ang q.2.2 ^ p * |f q.1 q.2|) ≤ ENNReal.ofReal W)
    (measurableSet_le hm measurable_const) fun r hr => by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
        (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f r z|))] with z hz
      exact hz.trans (hb r (Ioc_subset_Icc_self hr))
  have h2 := Measure.ae_ae_of_ae_prod ((ec_assoc_mp s t).quasiMeasurePreserving.ae h1)
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h2, hmem] with q hq1 hq2
  refine ⟨hq2, (ec_meas_slice hfm q.1).comp (measurable_const.prodMk measurable_id),
    fun v => hf0 q.1 (Ioc_subset_Icc_self hq2) _, essSup_le_of_ae_le _ hq1⟩

theorem ec_assoc {s t : ℝ} {H : ℝ × Phase → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) :
    Integrable (fun p : ℝ × ℝ => ∫ v : Vec3, H (p.1, (p.2, v))) ((volume.restrict (Ioc s t)).prod volume) ∧
      ∫ p, (∫ v : Vec3, H (p.1, (p.2, v))) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) =
        ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  have hmp := ec_assoc_mp s t
  have h1 : Integrable (fun p : (ℝ × ℝ) × Vec3 => H (p.1.1, (p.1.2, p.2)))
      (((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)).prod (volume : Measure Vec3)) :=
    (hmp.integrable_comp hH.aestronglyMeasurable).mpr hH
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← ec_mp_integral hmp hH.aestronglyMeasurable]
  exact (integral_prod _ h1).symm

/-! ### The inequality for a fixed `ε` -/

theorem ec_eps_ineq {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc t₀ T ×ˢ univ)) (hc0 : ∀ q ∈ Icc t₀ T ×ˢ (univ : Set ℝ), 0 ≤ c q) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun q : ℝ × Phase => χ q.2.1 * (c (q.1, q.2.1) * ecDL ε f q.1 q.2))
        ((volume.restrict (Ioc s t)).prod volume) ∧
      (∫⁻ q, ENNReal.ofReal (χ q.2 * c q) * entProd (fun v => f q.1 (q.2, v) + ε * stdGas v)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) ≤
        ENNReal.ofReal (-(∫ q, χ q.2.1 * (c (q.1, q.2.1) * ecDL ε f q.1 q.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) + ε * (|Real.log ε| + C) * C) := by
  have hsubI : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs ht
  have hf0' : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z := fun r hr => hf0 r (hsubI hr)
  have hb' : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W := fun r hr => hb r (hsubI hr)
  have hc' : ContinuousOn c (Icc s t ×ˢ univ) := hc.mono (prod_mono_left hsubI)
  obtain ⟨C, C₁, hC, hC₁, hslice⟩ := ec_slice_log hp hW
  obtain ⟨CL, hCL, hlog⟩ := ec_log_bound hW
  set ν2 := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ) with hν2
  have hmem : ∀ᵐ q ∂ν2, q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hχc : Integrable (fun q : ℝ × ℝ => χ q.2 * c q) ν2 := by
    obtain ⟨K, hK0, hK⟩ := ec_bdd hχs hc'
    have hd : Integrable (fun q : ℝ × ℝ => K * |χ q.2|) ν2 :=
      (integrable_const (μ := volume.restrict (Ioc s t)) K).mul_prod (hχ.integrable_of_hasCompactSupport hχs).abs
    refine hd.mono' ((hχ.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hc')) ?_
    filter_upwards [hmem] with q hq using hK q.1 (Ioc_subset_Icc_self hq) q.2
  have hχc0 : ∀ q : ℝ × ℝ, q.1 ∈ Ioc s t → 0 ≤ χ q.2 * c q := fun q hq =>
    mul_nonneg (hχ0 _) (hc0 q ⟨hsubI (Ioc_subset_Icc_self hq), mem_univ _⟩)
  set X := ∫ q, χ q.2 * c q ∂ν2 with hX
  have hX0 : 0 ≤ X := integral_nonneg_of_ae (by filter_upwards [hmem] with q hq using hχc0 q hq)
  refine ⟨C + X * C₁, fun ε hε0 hε1 => ?_⟩
  have hN : 0 ≤ |Real.log ε| := abs_nonneg _
  have hψm : Measurable fun q : ℝ × Phase => Real.log (f q.1 q.2 + ε * stdGas q.2.2) + 1 :=
    (Real.measurable_log.comp (ec_feps_meas hfm ε)).add_const 1
  have hH : Integrable (fun q : ℝ × Phase => χ q.2.1 * (c (q.1, q.2.1) * ecDL ε f q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume) := by
    refine ec_joint_Q (C := |Real.log ε| + CL + 1) hp hW (by positivity) hfm hf0' hb' hχ hχs hc' hψm ?_
    intro r hr
    filter_upwards [ec_ae_bound hW (hb' r hr)] with z hz
    rw [abs_of_nonneg (hf0' r hr z)] at hz
    have hzW : f r z ≤ W := hz.trans (mul_le_of_le_one_right hW
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang _) (by linarith)))
    have h1 := (hlog ε hε0 hε1 z.2 (f r z) (hf0' r hr z) hzW).1
    have h2 : 1 ≤ ang z.2 ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖z.2‖]
    calc |Real.log (f r z + ε * stdGas z.2) + 1| ≤ |Real.log (f r z + ε * stdGas z.2)| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ (|Real.log ε| + CL) * ang z.2 ^ 2 + ang z.2 ^ 2 := by rw [abs_one]; exact add_le_add h1 h2
      _ = (|Real.log ε| + CL + 1) * ang z.2 ^ 2 := by ring
  refine ⟨hH, ?_⟩
  obtain ⟨hA1, hA2⟩ := ec_assoc hH
  set R := ε * (|Real.log ε| + C) * C₁ with hR
  set g : ℝ × ℝ → ℝ := fun q => -(∫ v : Vec3, χ q.2 * (c (q.1, q.2) * ecDL ε f q.1 (q.2, v))) + χ q.2 * c q * R with hg
  have hgint : Integrable g ν2 := hA1.neg.add (hχc.mul_const R)
  have hkey : ∀ᵐ q ∂ν2, ENNReal.ofReal (χ q.2 * c q) * entProd (fun v => f q.1 (q.2, v) + ε * stdGas v) ≤
      ENNReal.ofReal (g q) ∧ 0 ≤ g q := by
    filter_upwards [ec_ae_velAdm_prod hfm hf0' hb'] with q hq
    obtain ⟨_, h2, h3⟩ := hslice _ hq.2 ε hε0 hε1
    have ha := hχc0 q hq.1
    have hJ : (∫ v : Vec3, χ q.2 * (c (q.1, q.2) * ecDL ε f q.1 (q.2, v))) =
        χ q.2 * c q * ∫ v : Vec3, (Real.log (f q.1 (q.2, v) + ε * stdGas v) + 1) * Q (fun w => f q.1 (q.2, w)) v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [ecDL]; ring
    set E := entProd (fun v => f q.1 (q.2, v) + ε * stdGas v) with hE
    have hle : χ q.2 * c q * E.toReal ≤ g q := by
      simp only [hg]; rw [hJ]
      have := mul_le_mul_of_nonneg_left h3 ha
      linarith
    refine ⟨?_, (mul_nonneg ha ENNReal.toReal_nonneg).trans hle⟩
    rw [← ENNReal.ofReal_toReal h2.ne, ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal hle
  calc (∫⁻ q, ENNReal.ofReal (χ q.2 * c q) * entProd (fun v => f q.1 (q.2, v) + ε * stdGas v) ∂ν2)
      ≤ ∫⁻ q, ENNReal.ofReal (g q) ∂ν2 := lintegral_mono_ae (by filter_upwards [hkey] with q hq using hq.1)
    _ = ENNReal.ofReal (∫ q, g q ∂ν2) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (by filter_upwards [hkey] with q hq using hq.2)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (∫ q, g q ∂ν2) = -(∫ q, χ q.2.1 * (c (q.1, q.2.1) * ecDL ε f q.1 q.2)
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) + X * R := by
          rw [← hA2, ← integral_neg, hX, ← integral_mul_const]
          exact integral_add hA1.neg (hχc.mul_const R)
        rw [e1]
        have e2 : X * R ≤ ε * (|Real.log ε| + (C + X * C₁)) * (C + X * C₁) := by
          have hXC : 0 ≤ X * C₁ := mul_nonneg hX0 hC₁
          calc X * R = ε * (|Real.log ε| + C) * (X * C₁) := by rw [hR]; ring
            _ ≤ ε * (|Real.log ε| + (C + X * C₁)) * (C + X * C₁) := by
                gcongr
                · linarith
                · linarith
        linarith

/-! ### The limit -/

/-- The bounds with the weight `⟨v⟩⁻⁴` for `h`, `(v₁ ρ - m) h` and `v₁ h`, if `h` is bounded by `⟨v⟩⁻⁵`. -/
theorem ec_weights {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T) {f : ℝ → Phase → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : ℝ → Phase → ℝ) (C : ℝ), Measurable (Function.uncurry h) → 0 ≤ C →
      (∀ r ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, |h r z| ≤ C * ang z.2 ^ (-5 : ℝ)) →
      (∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
        |h q.1 q.2| ≤ C * ang q.2.2 ^ (-4 : ℝ)) ∧
      (∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
        |ecV f q.1 q.2 * h q.1 q.2| ≤ D * C * ang q.2.2 ^ (-4 : ℝ)) ∧
      (∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
        |q.2.2 0 * h q.1 q.2| ≤ C * ang q.2.2 ^ (-4 : ℝ)) := by
  obtain ⟨D, hD, hDb⟩ := ecV_bound hp hW hb
  have hsubT : ∀ r ∈ Ioc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1.le, hr.2.trans ht⟩
  refine ⟨2 * D, by positivity, fun h C hhm hC hhb => ?_⟩
  have hbh : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
      |h q.1 q.2| ≤ C * ang q.2.2 ^ (-5 : ℝ) :=
    ec_ae_prod (P := fun q => |h q.1 q.2| ≤ C * ang q.2.2 ^ (-5 : ℝ))
      (measurableSet_le (continuous_abs.measurable.comp hhm)
        (((ec_ang_rpow_meas (-5)).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul C))
      fun r hr => hhb r (hsubT r hr)
  have hbV : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
      |ecV f q.1 q.2| ≤ 2 * D * ang q.2.2 :=
    ec_ae_prod (P := fun q => |ecV f q.1 q.2| ≤ 2 * D * ang q.2.2)
      (measurableSet_le (continuous_abs.measurable.comp (ecV_meas hfm))
        ((ec_ang_meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul (2 * D)))
      fun r hr => by
        filter_upwards [ec_ae_phase_of_line (hDb r (hsubT r hr))] with z hz using hz.2.2 z.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hbh] with q hq
    exact hq.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hC)
  · filter_upwards [hbh, hbV] with q hq1 hq2
    rw [abs_mul]
    calc |ecV f q.1 q.2| * |h q.1 q.2| ≤ (2 * D * ang q.2.2) * (C * ang q.2.2 ^ (-5 : ℝ)) :=
          mul_le_mul hq2 hq1 (abs_nonneg _) (mul_nonneg (by positivity) (ang_pos _).le)
      _ = 2 * D * C * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring
  · filter_upwards [hbh] with q hq1
    rw [abs_mul]
    calc |q.2.2 0| * |h q.1 q.2| ≤ ang q.2.2 * (C * ang q.2.2 ^ (-5 : ℝ)) :=
          mul_le_mul (ec_coord_le _ 0) hq1 (abs_nonneg _) (ang_pos _).le
      _ = C * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring

theorem ecL_tendsto {f : ℝ → Phase → ℝ} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (r : ℝ) (z : Phase) :
    Tendsto (fun n => ecL (e n) f r z) atTop (𝓝 (ecL 0 f r z)) := by
  have h1 : Tendsto (fun n => f r z + e n * stdGas z.2) atTop (𝓝 (f r z + 0 * stdGas z.2)) :=
    tendsto_const_nhds.add (he.mul_const _)
  exact (Real.continuous_mul_log.tendsto _).comp h1

/-- The entropy inequality for `∫∫ χ k(t, y(t, x)) f log f dv dx`. -/
theorem ec_entropy_log {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x)
    {k : ℝ → ℝ → ℝ} (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y'))
    (hk0 : ∀ r ∈ Icc t₀ T, ∀ y', 0 ≤ k r y') :
    (∫⁻ q, ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * (k s (y s z.1) * ecL 0 f s z)) -
        (∫ z : Phase, χ z.1 * (k t (y t z.1) * ecL 0 f t z)) +
        (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
          deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
        ∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2)
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  obtain ⟨CL, hCL, hCLb⟩ := ecL_bound hp hW hf.nonneg hb
  obtain ⟨hc0, hct, hcy⟩ := ec_kappa_cont hk hy.cont
  obtain ⟨D, hD, hDw⟩ := ec_weights (s := s) (t := t) hp hW hs ht hf.meas hb
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left (Icc_subset_Icc hs ht)
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  obtain ⟨C, hCε⟩ := ec_eps_ineq (s := s) (t := t) hp hW hs ht hf.meas hf.nonneg hb hχ.continuous hχs hχ0 hc0
    (fun q hq => hk0 q.1 hq.1 _)
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by simp only [he]; positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [he]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set μ := (volume.restrict (Ioc s t)).prod (volume : Measure Phase) with hμ
  -- the bounds, uniform in `ε`
  have hw := fun (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) => hDw (ecL ε f) CL (ecL_meas hf.meas ε) hCL (hCLb ε h0 h1)
  have hLm : ∀ ε, Measurable fun q : ℝ × Phase => ecL ε f q.1 q.2 := fun ε => ecL_meas hf.meas ε
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hf.meas
  have hwt := ecW_prod hχ.continuous hχs (hct.mono hsub)
  have hwy := ecW_prod hχ.continuous hχs (hcy.mono hsub)
  have hwd := ecW_prod hdχ hχs.deriv (hc0.mono hsub)
  -- the limits of the four terms
  have hA : ∀ r ∈ Icc t₀ T, Tendsto (fun n => ∫ z : Phase, χ z.1 * (k r (y r z.1) * ecL (e n) f r z)) atTop
      (𝓝 (∫ z : Phase, χ z.1 * (k r (y r z.1) * ecL 0 f r z))) := by
    intro r hr
    have h1 := (ecW_slice hχ.continuous hχs (ec_slice_cont hc0 hr)).tendsto (hn := fun n z => ecL (e n) f r z)
      (h := ecL 0 f r) (C := CL) (fun n => (ec_meas_slice (ecL_meas hf.meas (e n)) r).aestronglyMeasurable)
      (fun n => by
        filter_upwards [hCLb (e n) (he0 n).le (he1 n) r hr] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hCL))
      (Eventually.of_forall fun z => ecL_tendsto helim r z)
    simpa only [mul_assoc] using h1
  have hB1 : Tendsto (fun n => ∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL (e n) f q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL (e n) f q.1 q.2)) ∂μ) atTop
      (𝓝 (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2)) ∂μ)) := by
    have hsp : ∀ ε, 0 ≤ ε → ε ≤ 1 →
        (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL ε f q.1 q.2 +
          deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL ε f q.1 q.2)) ∂μ) =
        (∫ q, χ q.2.1 * deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL ε f q.1 q.2 ∂μ) +
          ∫ q, χ q.2.1 * deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL ε f q.1 q.2) ∂μ := by
      intro ε h0 h1
      have i1 := hwt.int (hLm ε).aestronglyMeasurable (hw ε h0 h1).1
      have i2 := hwy.int (h := fun q => ecV f q.1 q.2 * ecL ε f q.1 q.2) (hVm.mul (hLm ε)).aestronglyMeasurable
        (hw ε h0 h1).2.1
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only; ring
    rw [hsp 0 le_rfl zero_le_one]
    simp_rw [fun n => hsp (e n) (he0 n).le (he1 n)]
    refine Tendsto.add ?_ ?_
    · exact hwt.tendsto (hn := fun n q => ecL (e n) f q.1 q.2) (h := fun q => ecL 0 f q.1 q.2) (C := CL)
        (fun n => (hLm (e n)).aestronglyMeasurable) (fun n => (hw (e n) (he0 n).le (he1 n)).1)
        (Eventually.of_forall fun q => ecL_tendsto helim q.1 q.2)
    · exact hwy.tendsto (hn := fun n q => ecV f q.1 q.2 * ecL (e n) f q.1 q.2)
        (h := fun q => ecV f q.1 q.2 * ecL 0 f q.1 q.2) (C := D * CL)
        (fun n => (hVm.mul (hLm (e n))).aestronglyMeasurable) (fun n => (hw (e n) (he0 n).le (he1 n)).2.1)
        (Eventually.of_forall fun q => (ecL_tendsto helim q.1 q.2).const_mul _)
  have hB2 : Tendsto (fun n => ∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL (e n) f q.1 q.2) ∂μ) atTop
      (𝓝 (∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2) ∂μ)) := by
    have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
    have h1 := hwd.tendsto (hn := fun n q => q.2.2 0 * ecL (e n) f q.1 q.2)
        (h := fun q => q.2.2 0 * ecL 0 f q.1 q.2) (C := CL)
        (fun n => (hv0.mul (hLm (e n))).aestronglyMeasurable) (fun n => (hw (e n) (he0 n).le (he1 n)).2.2)
        (Eventually.of_forall fun q => (ecL_tendsto helim q.1 q.2).const_mul _)
    have hrew : ∀ ε, (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL ε f q.1 q.2)) =
        fun q => deriv χ q.2.1 * k q.1 (y q.1 q.2.1) * (q.2.2 0 * ecL ε f q.1 q.2) := by
      intro ε; funext q; ring
    simp_rw [hrew]
    exact h1
  have herr : Tendsto (fun n => e n * (|Real.log (e n)| + C) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |e n * Real.log (e n)|) atTop (𝓝 0) := by
      have := ((Real.continuous_mul_log.tendsto 0).comp helim).abs
      simpa using this
    have h2 : Tendsto (fun n => (|e n * Real.log (e n)| + e n * C) * C) atTop (𝓝 ((0 + 0 * C) * C)) :=
      (h1.add (helim.mul_const C)).mul_const C
    simp only [zero_mul, add_zero] at h2
    refine h2.congr fun n => ?_
    rw [abs_mul, abs_of_pos (he0 n)]; ring
  -- the inequality for every `n`
  have hs' : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hn : ∀ n, (∫⁻ q, ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)) *
        entProd (fun v => f q.1 (q.2, v) + e n * stdGas v)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * (k s (y s z.1) * ecL (e n) f s z)) -
        (∫ z : Phase, χ z.1 * (k t (y t z.1) * ecL (e n) f t z)) +
        (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL (e n) f q.1 q.2 +
          deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL (e n) f q.1 q.2)) ∂μ) +
        (∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL (e n) f q.1 q.2) ∂μ) +
        e n * (|Real.log (e n)| + C) * C) := by
    intro n
    obtain ⟨h1, h2⟩ := hCε (e n) (he0 n) (he1 n)
    have h3 := (ec_transport_mul hp hT hf hy hs hst ht hχ hχs hk (ecL_meas hf.meas (e n)) hCL
      (hCLb (e n) (he0 n).le (he1 n)) (ecL_mild hT hf (he0 n)) h1).2.2
    refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    linarith [h3]
  -- Fatou
  have hEm : ∀ ε, Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v) + ε * stdGas v) := by
    intro ε
    refine ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v) + ε * stdGas v) ?_
    exact (ec_feps_meas hf.meas ε).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
  have hcm : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)))
      ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hχ.continuous.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line (hc0.mono hsub))).aemeasurable)
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  calc (∫⁻ q, ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)))
      ≤ ∫⁻ q, liminf (fun n => ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)) *
          entProd (fun v => f q.1 (q.2, v) + e n * stdGas v)) atTop
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmem] with q hq
        refine le_trans ?_ (ec_liminf_mul _ _)
        gcongr
        exact ec_entProd_fatou ((ec_meas_slice hf.meas q.1).comp (measurable_const.prodMk measurable_id))
          (fun v => hf.nonneg q.1 ⟨hs.trans hq.1.le, hq.2.trans ht⟩ _) he0 helim
    _ ≤ liminf (fun n => ∫⁻ q, ENNReal.ofReal (χ q.2 * k q.1 (y q.1 q.2)) *
          entProd (fun v => f q.1 (q.2, v) + e n * stdGas v)
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) atTop :=
        lintegral_liminf_le' fun n => hcm.mul (hEm (e n)).aemeasurable
    _ ≤ liminf (fun n => ENNReal.ofReal ((∫ z : Phase, χ z.1 * (k s (y s z.1) * ecL (e n) f s z)) -
        (∫ z : Phase, χ z.1 * (k t (y t z.1) * ecL (e n) f t z)) +
        (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL (e n) f q.1 q.2 +
          deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL (e n) f q.1 q.2)) ∂μ) +
        (∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL (e n) f q.1 q.2) ∂μ) +
        e n * (|Real.log (e n)| + C) * C)) atTop := liminf_le_liminf (Eventually.of_forall hn)
    _ = _ := by
        refine Tendsto.liminf_eq ?_
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have h := ((((hA s hs').sub (hA t ht')).add hB1).add hB2).add herr
        rw [add_zero] at h
        exact h

end GasFollowsEuler
