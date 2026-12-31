-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.EntropyCutoffAux

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part B: bounds, dominated integrals, products

Bounds and measurability for a solution, integrals with the cut-off in space that are dominated by `⟨v⟩⁻⁴`, and the
balance of `∫∫ χ k(t, y(t, x)) h dv dx`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The weight -/

theorem ec_ang_cont : Continuous ang := by unfold ang angR; fun_prop

theorem ec_ang_meas : Measurable ang := ec_ang_cont.measurable

theorem ec_ang_rpow_meas (a : ℝ) : Measurable fun v : Vec3 => ang v ^ a := ec_ang_meas.pow_const a

theorem ec_coord_le (v : Vec3) (i : Fin 3) : |v i| ≤ ang v :=
  (by simpa using PiLp.norm_apply_le v i : |v i| ≤ ‖v‖).trans (norm_le_ang v)

theorem ec_int4 : Integrable (fun v : Vec3 => ang v ^ (-4 : ℝ)) volume :=
  integrable_ang_rpow_neg (α := 4) (by norm_num)

theorem ec_rpow_mono {a b : ℝ} (h : a ≤ b) (v : Vec3) : ang v ^ a ≤ ang v ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_ang v) h

theorem ec_rpow_nonneg (a : ℝ) (v : Vec3) : 0 ≤ ang v ^ a := Real.rpow_nonneg (ang_pos v).le a

theorem ec_ang_mul5 (v : Vec3) : ang v * ang v ^ (-5 : ℝ) = ang v ^ (-4 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one (ang v)]
  rw [← Real.rpow_add (ang_pos v)]; norm_num

/-! ### Bounds for a solution -/

theorem ec_sol_bound {p t₀ T : ℝ} (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W := by
  obtain ⟨W, hW⟩ := hf.bounded T ⟨hT, le_rfl⟩
  exact ⟨max W 0, le_max_right _ _, fun r hr => (hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

theorem ec_ae_bound {p W : ℝ} (hW : 0 ≤ W) {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ z : Phase ∂volume, |g z| ≤ W * ang z.2 ^ (-p) := by
  filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
    (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
  have h1 := (ENNReal.ofReal_le_ofReal_iff hW).mp (hz.trans h)
  rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _)]
  linarith [mul_comm (|g z|) (ang z.2 ^ p)]

theorem ec_ae_slice {p W : ℝ} {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal W := by
  have hae : ∀ᵐ z : Phase ∂(volume.prod volume), ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ ENNReal.ofReal W := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
    exact hz.trans h
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

theorem ec_ae_vel {p W : ℝ} (hW : 0 ≤ W) {g : Vec3 → ℝ} (h : weightedSupENNVel p g ≤ ENNReal.ofReal W) :
    ∀ᵐ v : Vec3 ∂volume, |g v| ≤ W * ang v ^ (-p) := by
  filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
    (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))] with v hv
  have h1 := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans h)
  rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _)]
  linarith [mul_comm (|g v|) (ang v ^ p)]

theorem ec_ae_velAdm {p W : ℝ} {g : Phase → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (h : phaseNorm p g ≤ ENNReal.ofReal W) : ∀ᵐ x : ℝ ∂volume, VelAdm p W (fun v => g (x, v)) := by
  filter_upwards [ec_ae_slice h] with x hx
  exact ⟨hgm.comp (measurable_const.prodMk measurable_id), fun v => hg0 _, hx⟩

theorem ec_meas_slice {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) : Measurable (f r) :=
  hf.comp (measurable_const.prodMk measurable_id)

/-! ### Density and flux of mass -/

theorem ec_dens_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => dens (fun v => f q.1 (q.2, v)) := by
  unfold dens
  have h : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
    hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem ec_flux_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => massFlux (fun v => f q.1 (q.2, v)) := by
  unfold massFlux
  have h : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0 * f q.1.1 (q.1.2, q.2) :=
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0).mul
      (hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem ec_dens_le {K : ℝ} (hK : 0 ≤ K) {g : Vec3 → ℝ} (hb : ∀ᵐ v ∂volume, |g v| ≤ K * ang v ^ (-5 : ℝ)) :
    |dens g| ≤ K * ∫ v, ang v ^ (-4 : ℝ) ∧ |massFlux g| ≤ K * ∫ v, ang v ^ (-4 : ℝ) := by
  have hi : Integrable (fun v : Vec3 => K * ang v ^ (-4 : ℝ)) volume := ec_int4.const_mul K
  rw [← integral_const_mul]
  constructor
  · change ‖∫ v, g v‖ ≤ _
    refine norm_integral_le_of_norm_le hi ?_
    filter_upwards [hb] with v hv
    exact hv.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) v) hK)
  · change ‖∫ v, v 0 * g v‖ ≤ _
    refine norm_integral_le_of_norm_le hi ?_
    filter_upwards [hb] with v hv
    rw [Real.norm_eq_abs, abs_mul]
    calc |v 0| * |g v| ≤ ang v * (K * ang v ^ (-5 : ℝ)) :=
          mul_le_mul (ec_coord_le v 0) hv (abs_nonneg _) (ang_pos v).le
      _ = K * ang v ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring

/-- `ρ (v₁ - u) = v₁ ρ - m`. -/
noncomputable def ecV (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))

theorem ecV_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (ecV f)) := by
  have h1 := (ec_dens_meas hf).comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))
  have h2 := (ec_flux_meas hf).comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))
  exact ((by fun_prop : Measurable fun q : ℝ × Phase => q.2.2 0).mul h1).sub h2

/-! ### From almost all `z` for every time to almost all `(t, z)` -/

theorem ec_ae_prod {s t : ℝ} {P : ℝ × Phase → Prop} (hP : MeasurableSet {q | P q})
    (h : ∀ r ∈ Ioc s t, ∀ᵐ z : Phase ∂volume, P (r, z)) :
    ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), P q :=
  (Measure.ae_prod_iff_ae_ae hP).mpr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using h r hr)

theorem ec_ae_phase_of_line {P : ℝ → Prop} (h : ∀ᵐ x : ℝ ∂volume, P x) : ∀ᵐ z : Phase ∂volume, P z.1 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae h

/-! ### Dominated integrals -/

theorem ec_int_add3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ} (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ q, a q ∂μ) + (∫ q, b q ∂μ) + ∫ q, c q ∂μ = ∫ q, (a q + b q + c q) ∂μ := by
  have hab : Integrable (fun q => a q + b q) μ := ha.add hb
  rw [integral_add hab hc, integral_add ha hb]

/-- The factor `a` can be integrated against every function that is bounded by the weight `w`. -/
def EcW {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w a : Ω → ℝ) : Prop :=
  AEStronglyMeasurable a μ ∧ Integrable (fun q => |a q| * w q) μ

theorem EcW.int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w a : Ω → ℝ} (ha : EcW μ w a) {h : Ω → ℝ}
    (hh : AEStronglyMeasurable h μ) {C : ℝ} (hb : ∀ᵐ q ∂μ, |h q| ≤ C * w q) :
    Integrable (fun q => a q * h q) μ := by
  refine (ha.2.const_mul C).mono' (ha.1.mul hh) ?_
  filter_upwards [hb] with q hq
  rw [Real.norm_eq_abs, abs_mul]
  calc |a q| * |h q| ≤ |a q| * (C * w q) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = C * (|a q| * w q) := by ring

theorem EcW.tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w a : Ω → ℝ} (ha : EcW μ w a)
    {hn : ℕ → Ω → ℝ} {h : Ω → ℝ} (hh : ∀ n, AEStronglyMeasurable (hn n) μ) {C : ℝ}
    (hb : ∀ n, ∀ᵐ q ∂μ, |hn n q| ≤ C * w q) (hlim : ∀ᵐ q ∂μ, Tendsto (fun n => hn n q) atTop (𝓝 (h q))) :
    Tendsto (fun n => ∫ q, a q * hn n q ∂μ) atTop (𝓝 (∫ q, a q * h q ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun q => C * (|a q| * w q)) (fun n => ha.1.mul (hh n))
    (ha.2.const_mul C) (fun n => ?_) ?_
  · filter_upwards [hb n] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    calc |a q| * |hn n q| ≤ |a q| * (C * w q) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ = C * (|a q| * w q) := by ring
  · filter_upwards [hlim] with q hq using hq.const_mul _

theorem ec_bdd {s t : ℝ} {χ : ℝ → ℝ} (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc s t, ∀ x, |χ x * c (r, x)| ≤ K * |χ x| := by
  have hcomp : IsCompact (Icc s t ×ˢ tsupport χ) := isCompact_Icc.prod hχs
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn (hc.mono (prod_mono_right (subset_univ _)))
  refine ⟨max K 0, le_max_right _ _, fun r hr x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hK (r, x) ⟨hr, hx⟩).trans (le_max_left _ _)) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem ec_int_weight {a : ℝ} (ha : 3 < a) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) (K : ℝ) :
    Integrable (fun z : Phase => K * |χ z.1| * ang z.2 ^ (-a)) volume := by
  have h1 : Integrable (fun x => K * |χ x|) volume := ((hχ.integrable_of_hasCompactSupport hχs).abs).const_mul K
  rw [Measure.volume_eq_prod]
  exact h1.mul_prod (integrable_ang_rpow_neg ha)

theorem ec_aesm {s t : ℝ} {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    AEStronglyMeasurable (fun q : ℝ × Phase => c (q.1, q.2.1))
      ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  have h1 : (volume.restrict (Ioc s t)).prod (volume : Measure Phase) =
      ((volume : Measure ℝ).prod (volume : Measure Phase)).restrict (Ioc s t ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod MeasurableSet.univ)
  exact hc.comp (by fun_prop) fun q hq => ⟨Ioc_subset_Icc_self hq.1, mem_univ _⟩

theorem ec_aesm_line {s t : ℝ} {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    AEStronglyMeasurable c ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  have h1 : (volume.restrict (Ioc s t)).prod (volume : Measure ℝ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc s t ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1]
  exact (hc.mono (prod_mono_left Ioc_subset_Icc_self)).aestronglyMeasurable
    (measurableSet_Ioc.prod MeasurableSet.univ)

theorem ecW_prod_gen {a : ℝ} (ha : 3 < a) {s t : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    EcW ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) (fun q => ang q.2.2 ^ (-a))
      (fun q => χ q.2.1 * c (q.1, q.2.1)) := by
  obtain ⟨K, hK0, hK⟩ := ec_bdd hχs hc
  have hm : AEStronglyMeasurable (fun q : ℝ × Phase => χ q.2.1 * c (q.1, q.2.1))
      ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) :=
    (hχ.comp (by fun_prop : Continuous fun q : ℝ × Phase => q.2.1)).aestronglyMeasurable.mul (ec_aesm hc)
  refine ⟨hm, ?_⟩
  have hd : Integrable (fun q : ℝ × Phase => (1 : ℝ) * (K * |χ q.2.1| * ang q.2.2 ^ (-a)))
      ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) :=
    (integrable_const (1 : ℝ)).mul_prod (ec_int_weight ha hχ hχs K)
  refine hd.mono' (hm.norm.mul ((ec_ang_rpow_meas (-a)).comp
    (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).aestronglyMeasurable) ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with q hq
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (ec_rpow_nonneg _ _)), one_mul]
  exact mul_le_mul_of_nonneg_right (hK q.1 (Ioc_subset_Icc_self hq) q.2.1) (ec_rpow_nonneg _ _)

theorem ecW_prod {s t : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    EcW ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) (fun q => ang q.2.2 ^ (-4 : ℝ))
      (fun q => χ q.2.1 * c (q.1, q.2.1)) := ecW_prod_gen (a := 4) (by norm_num) hχ hχs hc

theorem ecW_slice_gen {a : ℝ} (ha : 3 < a) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ → ℝ}
    (hc : Continuous c) : EcW (volume : Measure Phase) (fun z => ang z.2 ^ (-a)) (fun z => χ z.1 * c z.1) := by
  obtain ⟨K, hK0, hK⟩ := ec_bdd (s := 0) (t := 0) (c := fun q => c q.2) hχs (by fun_prop)
  have hm : AEStronglyMeasurable (fun z : Phase => χ z.1 * c z.1) volume :=
    (by fun_prop : Continuous fun z : Phase => χ z.1 * c z.1).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  refine (ec_int_weight ha hχ hχs K).mono' (hm.norm.mul ((ec_ang_rpow_meas (-a)).comp
    (by fun_prop : Measurable fun z : Phase => z.2)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (ec_rpow_nonneg _ _))]
  exact mul_le_mul_of_nonneg_right (hK 0 (by simp) z.1) (ec_rpow_nonneg _ _)

theorem ecW_slice {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ → ℝ} (hc : Continuous c) :
    EcW (volume : Measure Phase) (fun z => ang z.2 ^ (-4 : ℝ)) (fun z => χ z.1 * c z.1) :=
  ecW_slice_gen (a := 4) (by norm_num) hχ hχs hc

/-! ### Functions of `(t, y(t, x))` -/

theorem ec_kappa_cont {t₀ T : ℝ} {k y : ℝ → ℝ → ℝ}
    (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y'))
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ => k q.1 (y q.1 q.2)) (Icc t₀ T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun s' => k s' (y q.1 q.2)) q.1) (Icc t₀ T ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (k q.1) (y q.1 q.2)) (Icc t₀ T ×ˢ univ) := by
  have hP : ContinuousOn (fun q : ℝ × ℝ => (q.1, y q.1 q.2)) (Icc t₀ T ×ˢ univ) := continuousOn_fst.prodMk hy
  have hF : ∀ q ∈ Icc t₀ T ×ˢ (univ : Set ℝ),
      ContinuousWithinAt (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry k) (q.1, y q.1 q.2)) (Icc t₀ T ×ˢ univ) q := by
    intro q hq
    have h1 : ContinuousAt (fderiv ℝ (Function.uncurry k)) (q.1, y q.1 q.2) :=
      ((hk q.1 hq.1 (y q.1 q.2)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ => (q.1, y q.1 q.2)) h1 (hP q hq)
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ => (q.1, y q.1 q.2))
      (g := Function.uncurry k) (hk q.1 hq.1 (y q.1 q.2)).continuousAt (hP q hq)
  · have h2 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry k) (q.1, y q.1 q.2) (1, 0))
        (Icc t₀ T ×ˢ univ) := fun q hq => (hF q hq).clm_apply continuousWithinAt_const
    refine h2.congr fun q hq => ?_
    have h3 := ((hk q.1 hq.1 (y q.1 q.2)).differentiableAt one_ne_zero).hasFDerivAt
    have h4 : HasDerivAt (fun s' : ℝ => (s', y q.1 q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 _)
    exact (h3.comp_hasDerivAt q.1 h4).deriv
  · have h2 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry k) (q.1, y q.1 q.2) (0, 1))
        (Icc t₀ T ×ˢ univ) := fun q hq => (hF q hq).clm_apply continuousWithinAt_const
    refine h2.congr fun q hq => ?_
    have h3 := ((hk q.1 hq.1 (y q.1 q.2)).differentiableAt one_ne_zero).hasFDerivAt
    have h4 : HasDerivAt (fun s' : ℝ => (q.1, s')) (0, 1) (y q.1 q.2) :=
      (hasDerivAt_const (y q.1 q.2) q.1).prodMk (hasDerivAt_id (y q.1 q.2))
    exact (h3.comp_hasDerivAt (y q.1 q.2) h4).deriv

theorem ec_slice_cont {t₀ T : ℝ} {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (Icc t₀ T ×ˢ univ)) {r : ℝ}
    (hr : r ∈ Icc t₀ T) : Continuous fun x => c (r, x) := by
  rw [← continuousOn_univ]
  exact hc.comp (by fun_prop) fun x _ => ⟨hr, mem_univ _⟩

/-- `v₁ ρ - m` grows at most like `⟨v⟩`. -/
theorem ecV_bound {p W t₀ T : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ}
    (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Icc t₀ T, ∀ᵐ x : ℝ ∂volume, |dens (fun v => f r (x, v))| ≤ D ∧
      |massFlux (fun v => f r (x, v))| ≤ D ∧ ∀ v, |ecV f r (x, v)| ≤ 2 * D * ang v := by
  refine ⟨W * ∫ v, ang v ^ (-4 : ℝ), mul_nonneg hW (integral_nonneg fun v => ec_rpow_nonneg _ _), fun r hr => ?_⟩
  filter_upwards [ec_ae_slice (hb r hr)] with x hx
  have h1 : ∀ᵐ v : Vec3 ∂volume, |f r (x, v)| ≤ W * ang v ^ (-5 : ℝ) := by
    filter_upwards [ec_ae_vel hW hx] with v hv
    exact hv.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by linarith) v) hW)
  obtain ⟨h2, h3⟩ := ec_dens_le hW h1
  refine ⟨h2, h3, fun v => ?_⟩
  set D := W * ∫ v, ang v ^ (-4 : ℝ)
  have hD : 0 ≤ D := (abs_nonneg _).trans h2
  unfold ecV
  calc |v 0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v))|
      ≤ |v 0 * dens (fun v => f r (x, v))| + |massFlux (fun v => f r (x, v))| := abs_sub _ _
    _ ≤ ang v * D + D := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul (ec_coord_le v 0) h2 (abs_nonneg _) (ang_pos v).le) h3
    _ ≤ 2 * D * ang v := by nlinarith [one_le_ang v]

/-- The balance of `∫∫ χ k(t, y(t, x)) h dv dx`, where `h` is along almost every free path the integral of `η`. -/
theorem ec_transport_mul {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {k : ℝ → ℝ → ℝ} (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y'))
    {h η : ℝ → Phase → ℝ} (hhm : Measurable (Function.uncurry h)) {C : ℝ} (hC : 0 ≤ C)
    (hhb : ∀ r ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, |h r z| ≤ C * ang z.2 ^ (-5 : ℝ))
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc t₀ T,
      IntervalIntegrable (fun q => η q (ecShift (q - t₀) z)) volume t₀ r ∧
        h r (ecShift (r - t₀) z) = h t₀ z + ∫ q in t₀..r, η q (ecShift (q - t₀) z))
    (hη : Integrable (fun q : ℝ × Phase => χ q.2.1 * (k q.1 (y q.1 q.2.1) * η q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume)) :
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * h q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * h q.1 q.2))) ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * h q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Phase, χ z.1 * (k t (y t z.1) * h t z)) - (∫ z : Phase, χ z.1 * (k s (y s z.1) * h s z)) =
      (∫ q, χ q.2.1 * (k q.1 (y q.1 q.2.1) * η q.1 q.2) ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * h q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * h q.1 q.2))
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * h q.1 q.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  obtain ⟨D, hD, hDb⟩ := ecV_bound hp hW hb
  obtain ⟨hc0, hct, hcy⟩ := ec_kappa_cont hk hy.cont
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left (Icc_subset_Icc hs ht)
  have hsubT : ∀ r ∈ Ioc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1.le, hr.2.trans ht⟩
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hVm := ecV_meas hf.meas
  set μ := (volume.restrict (Ioc s t)).prod (volume : Measure Phase) with hμ
  have hbh : ∀ᵐ q ∂μ, |h q.1 q.2| ≤ C * ang q.2.2 ^ (-5 : ℝ) :=
    ec_ae_prod (P := fun q => |h q.1 q.2| ≤ C * ang q.2.2 ^ (-5 : ℝ))
      (measurableSet_le (continuous_abs.measurable.comp hhm)
        (((ec_ang_rpow_meas (-5)).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul C))
      fun r hr => hhb r (hsubT r hr)
  have hbV : ∀ᵐ q ∂μ, |ecV f q.1 q.2| ≤ 2 * D * ang q.2.2 :=
    ec_ae_prod (P := fun q => |ecV f q.1 q.2| ≤ 2 * D * ang q.2.2)
      (measurableSet_le (continuous_abs.measurable.comp hVm)
        ((ec_ang_meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul (2 * D)))
      fun r hr => by
        filter_upwards [ec_ae_phase_of_line (hDb r (hsubT r hr))] with z hz using hz.2.2 z.2
  have hbh4 : ∀ᵐ q ∂μ, |h q.1 q.2| ≤ C * ang q.2.2 ^ (-4 : ℝ) := by
    filter_upwards [hbh] with q hq
    exact hq.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hC)
  have hbVh : ∀ᵐ q ∂μ, |ecV f q.1 q.2 * h q.1 q.2| ≤ 2 * D * C * ang q.2.2 ^ (-4 : ℝ) := by
    filter_upwards [hbh, hbV] with q hq1 hq2
    rw [abs_mul]
    calc |ecV f q.1 q.2| * |h q.1 q.2| ≤ (2 * D * ang q.2.2) * (C * ang q.2.2 ^ (-5 : ℝ)) :=
          mul_le_mul hq2 hq1 (abs_nonneg _) (mul_nonneg (by positivity) (ang_pos _).le)
      _ = 2 * D * C * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring
  have hbvh : ∀ᵐ q ∂μ, |q.2.2 0 * h q.1 q.2| ≤ C * ang q.2.2 ^ (-4 : ℝ) := by
    filter_upwards [hbh] with q hq1
    rw [abs_mul]
    calc |q.2.2 0| * |h q.1 q.2| ≤ ang q.2.2 * (C * ang q.2.2 ^ (-5 : ℝ)) :=
          mul_le_mul (ec_coord_le _ 0) hq1 (abs_nonneg _) (ang_pos _).le
      _ = C * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring
  have hhm' : Measurable fun q : ℝ × Phase => h q.1 q.2 := hhm
  have hVm' : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := hVm
  have hI2 : Integrable (fun q : ℝ × Phase => χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * h q.1 q.2 +
      deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * h q.1 q.2))) μ := by
    have h1 := (ecW_prod hχ.continuous hχs (hct.mono hsub)).int hhm'.aestronglyMeasurable hbh4
    have h2 := (ecW_prod hχ.continuous hχs (hcy.mono hsub)).int (hVm'.mul hhm').aestronglyMeasurable hbVh
    refine (h1.add h2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hI3 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * h q.1 q.2)) μ := by
    have h1 := (ecW_prod hdχ hχs.deriv (hc0.mono hsub)).int
      ((by fun_prop : Measurable fun q : ℝ × Phase => q.2.2 0).mul hhm').aestronglyMeasurable hbvh
    refine h1.congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]; ring
  refine ⟨hI2, hI3, ?_⟩
  have hslice : ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (k r (y r z.1) * h r z)) volume := by
    intro r hr
    have h1 := (ecW_slice hχ.continuous hχs (ec_slice_cont hc0 hr)).int (h := h r) (C := C)
      (ec_meas_slice hhm r).aestronglyMeasurable (by
        filter_upwards [hhb r hr] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hC))
    refine h1.congr (Eventually.of_forall fun z => ?_)
    ring
  have hsum : Integrable (fun q : ℝ × Phase => χ q.2.1 * (k q.1 (y q.1 q.2.1) * η q.1 q.2 +
      (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * h q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * h q.1 q.2))) +
      q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * h q.1 q.2)) μ := by
    refine ((hη.add hI2).add hI3).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  have hmain := ec_transport hs hst ht hχ (G := fun r z => k r (y r z.1) * h r z)
    (Γ := fun r z => k r (y r z.1) * η r z + (deriv (fun s' => k s' (y r z.1)) r * h r z +
      deriv (k r) (y r z.1) * (ecV f r z * h r z))) ?_ hsum
    (hslice s ⟨hs, hst.trans ht⟩) (hslice t ⟨hs.trans hst, ht⟩)
  · rw [hmain, ec_int_add3 hη hI2 hI3]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; ring
  · filter_upwards [hmild, massCoord_transport hp hT hf hy hk] with z hz1 hz2 r hr
    have ht0 : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT⟩
    have hzero : ecShift (t₀ - t₀) z = z := by simp [ecShift]
    have hsubr : ∀ q ∈ Icc t₀ r, q ∈ Icc t₀ T := fun q hq => ⟨hq.1, hq.2.trans hr.2⟩
    have hpr := ec_prod_ac (A := fun q => k q (y q (ecShift (q - t₀) z).1)) (B := fun q => h q (ecShift (q - t₀) z))
      hr.1 (hz2 r hr).1 (hz1 r hr).1
      (fun q hq => by
        have := (hz2 q (hsubr q hq)).2
        simp only [hzero]
        exact this)
      (fun q hq => by
        have := (hz1 q (hsubr q hq)).2
        simp only [hzero]
        exact this)
    simp only [hzero] at hpr
    have hfun : (fun q => k q (y q (ecShift (q - t₀) z).1) * η q (ecShift (q - t₀) z) +
        (deriv (fun s' => k s' (y q (ecShift (q - t₀) z).1)) q * h q (ecShift (q - t₀) z) +
          deriv (k q) (y q (ecShift (q - t₀) z).1) * (ecV f q (ecShift (q - t₀) z) * h q (ecShift (q - t₀) z)))) =
        fun q => (deriv (fun s' => k s' (y q (z.1 + (q - t₀) * z.2 0))) q +
          (z.2 0 * dens (fun v => f q (z.1 + (q - t₀) * z.2 0, v)) -
            massFlux (fun v => f q (z.1 + (q - t₀) * z.2 0, v))) *
            deriv (k q) (y q (z.1 + (q - t₀) * z.2 0))) * h q (ecShift (q - t₀) z) +
          k q (y q (ecShift (q - t₀) z).1) * η q (ecShift (q - t₀) z) := by
      funext q; simp only [ecShift, ecV]; ring
    rw [hfun]
    exact hpr

end GasFollowsEuler
