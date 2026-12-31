-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixedIdentityAux

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Lemma 8.2, part B: the pressure, the part `θ̄ M̂`, and the algebra at one point
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

section

variable {C C₀ ε T : ℝ} {M : MixRef}

/-- The integration by parts in `x` for `p̄(t, y(t, x)) u^E(t, x)` at a fixed time. -/
theorem mi_ibp (h : IsMixRef C C₀ ε T M) {p T' x₀ : ℝ} (hp : 6 < p) (hT' : T' ∈ Icc 0 T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {r : ℝ} (hr : r ∈ Icc 0 T') {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    ∫ x : ℝ, deriv χ x * (M.p r (y r x) * M.u r x) =
      -∫ x : ℝ, χ x * (M.ux r x * M.p r (y r x) + M.u r x * (M.dp r (y r x) * dens (fun v => f r (x, v)))) := by
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hT'.2⟩
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT'.1 hf
  -- an interval that contains the support
  obtain ⟨R, hR⟩ := hχs.isCompact.isBounded.subset_ball 0
  have hR' : tsupport χ ⊆ Metric.ball 0 (max R 1) := hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = max R 1 := ⟨_, rfl⟩
  rw [← hR₁] at hR'
  have hR0 : 0 < R₁ := by rw [hR₁]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hab : -R₁ ≤ R₁ := by linarith
  have hout : ∀ x, x ∉ Ioo (-R₁) R₁ → χ x = 0 ∧ deriv χ x = 0 := by
    intro x hx
    have h1 : x ∉ tsupport χ := fun h2 => hx (by
      have h3 := hR' h2
      rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at h3)
    exact ⟨image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport fun h2 => h1 (tsupport_deriv_subset h2)⟩
  -- the factors are absolutely continuous
  have hu : ContDiff ℝ 1 (M.u r) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact ContDiffAt.comp (g := Function.uncurry M.u) (f := fun x : ℝ => ((r, x) : ℝ × ℝ)) x (h.smooth_u r hrT x) (by fun_prop)
  obtain ⟨Ky, hKy⟩ := massCoord_lipschitz hp W hW
  have hyl : LipschitzWith Ky (y r) := by
    have h1 := hKy 0 T' x₀ f f₀ y hT'.1 hf hb hy
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h2 := h1.dist_le_mul (r, x) ⟨hr, mem_univ _⟩ (r, x') ⟨hr, mem_univ _⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h2
    exact h2
  have hpd : ∀ z, HasDerivAt (M.p r) (M.dp r z) z := fun z => (ec_partial (h.smooth_p r hrT z)).2
  have hpl : LipschitzWith (Real.toNNReal (C * ε)) (M.p r) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun z => (hpd z).differentiableAt) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact (h.dp_le r hrT z).trans (Real.le_coe_toNNReal _)
  have hac1 : AbsolutelyContinuousOnInterval χ (-R₁) R₁ := hχ.contDiffOn.absolutelyContinuousOnInterval
  have hac2 : AbsolutelyContinuousOnInterval (M.u r) (-R₁) R₁ := hu.contDiffOn.absolutelyContinuousOnInterval
  have hac3 : AbsolutelyContinuousOnInterval (fun x => M.p r (y r x)) (-R₁) R₁ :=
    ((hpl.comp hyl).lipschitzOnWith (s := uIcc (-R₁) R₁)).absolutelyContinuousOnInterval
  have hP := hac1.mul (hac2.mul hac3)
  have h0 := hP.integral_deriv_eq_sub
  have e1 : χ R₁ = 0 := (hout R₁ (fun hx => lt_irrefl _ hx.2)).1
  have e2 : χ (-R₁) = 0 := (hout (-R₁) (fun hx => lt_irrefl _ hx.1)).1
  simp only [Pi.mul_apply, e1, e2, zero_mul, sub_zero] at h0
  -- the density
  have hρi : IntervalIntegrable (fun x => dens (fun v => f r (x, v))) volume (-R₁) R₁ :=
    SFlow.dens_intervalIntegrable hp hW (ec_meas_slice hf.meas r) (hb r hr) _ _
  have hyd : ∀ᵐ x : ℝ, x ∈ Ioo (-R₁) R₁ → HasDerivAt (y r) (dens (fun v => f r (x, v))) x := by
    filter_upwards [hρi.ae_hasDerivAt_integral] with x hx hxm
    have h2 := (hx (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hxm) (-R₁) left_mem_uIcc).const_add (y r (-R₁))
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    have h3 := hy.space r hr (-R₁) z
    simp only; linarith
  have hne : ∀ᵐ x : ℝ, x ≠ R₁ := by simp [ae_iff, measure_singleton]
  -- the derivative of the product
  have hder : ∀ᵐ x : ℝ, x ∈ uIoc (-R₁) R₁ → deriv (χ * (M.u r * fun x => M.p r (y r x))) x =
      deriv χ x * (M.p r (y r x) * M.u r x) +
        χ x * (M.ux r x * M.p r (y r x) + M.u r x * (M.dp r (y r x) * dens (fun v => f r (x, v)))) := by
    filter_upwards [hyd, hne] with x h1 h2 hx
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Ioo (-R₁) R₁ := ⟨hx.1, lt_of_le_of_ne hx.2 h2⟩
    have d1 : HasDerivAt χ (deriv χ x) x := ((hχ.differentiable one_ne_zero) x).hasDerivAt
    have d2 : HasDerivAt (M.u r) (M.ux r x) x := ((hu.differentiable one_ne_zero) x).hasDerivAt
    have d3 : HasDerivAt (fun x => M.p r (y r x)) (M.dp r (y r x) * dens (fun v => f r (x, v))) x :=
      HasDerivAt.comp (h₂ := M.p r) x (hpd _) (h1 hx')
    rw [(d1.mul (d2.mul d3)).deriv]
    simp only [Pi.mul_apply]; ring
  have cp : Continuous fun x => M.p r (y r x) := (hpl.comp hyl).continuous
  have cdp : Continuous fun x => M.dp r (y r x) := by
    have h1 : LipschitzWith (Real.toNNReal (C * ε ^ 2)) (M.dp r) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (h.dp_lip r hrT a b).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact h1.continuous.comp hyl.continuous
  have cux : Continuous (M.ux r) := hu.continuous_deriv le_rfl
  have cχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have i1 : IntervalIntegrable (fun x => deriv χ x * (M.p r (y r x) * M.u r x)) volume (-R₁) R₁ :=
    (cχ'.mul (cp.mul hu.continuous)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => χ x * (M.ux r x * M.p r (y r x) +
      M.u r x * (M.dp r (y r x) * dens (fun v => f r (x, v))))) volume (-R₁) R₁ := by
    have j1 : IntervalIntegrable (fun x => χ x * (M.ux r x * M.p r (y r x))) volume (-R₁) R₁ :=
      (hχ.continuous.mul (cux.mul cp)).intervalIntegrable _ _
    have j2 := hρi.continuousOn_mul (g := fun x => χ x * (M.u r x * M.dp r (y r x)))
      (hχ.continuous.mul (hu.continuous.mul cdp)).continuousOn
    refine (j1.add j2).congr fun x _ => ?_
    ring
  rw [intervalIntegral.integral_congr_ae hder, intervalIntegral.integral_add i1 i2] at h0
  have s1 : ∫ x in (-R₁)..R₁, deriv χ x * (M.p r (y r x) * M.u r x) = ∫ x : ℝ, deriv χ x * (M.p r (y r x) * M.u r x) := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
    by_contra h1
    exact hx (by simp only; rw [(hout x fun h2 => h1 (Ioo_subset_Ioc_self h2)).2, zero_mul])
  have s2 : ∫ x in (-R₁)..R₁, χ x * (M.ux r x * M.p r (y r x) + M.u r x * (M.dp r (y r x) * dens (fun v => f r (x, v)))) =
      ∫ x : ℝ, χ x * (M.ux r x * M.p r (y r x) + M.u r x * (M.dp r (y r x) * dens (fun v => f r (x, v)))) := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
    by_contra h1
    exact hx (by simp only; rw [(hout x fun h2 => h1 (Ioo_subset_Ioc_self h2)).1, zero_mul])
  rw [s1, s2] at h0
  linarith

/-! ### The part `θ̄ M̂` -/

/-- `θ̄ M̂` is bounded by `⟨v⟩⁻⁵`, uniformly on the strip. -/
theorem mi_gas_bound (h : IsMixRef C C₀ ε T M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x y v,
    |M.θ t y * (M.state t x y).gas v| ≤ K * ang v ^ (-5 : ℝ) := by
  have hC := h.C_pos
  have hB : 1 ≤ C * Real.exp C := by nlinarith [h.one_le_C, Real.one_le_exp hC.le]
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (m := (C * Real.exp C)⁻¹) (B := C * Real.exp C) (by positivity) hB 5 (by norm_num)
  refine ⟨C * Real.exp C * A, by positivity, fun t ht x y v => ?_⟩
  have hb := h.box ht x y
  have h1 := hAb _ hb v
  have h2 := h.θ_pos ht y
  have h3 : 0 < (M.state t x y).gas v := maxwellian_pos (h.ρ_pos ht y) h2 _ _
  have h4 := Real.rpow_pos_of_pos (ang_pos v) 5
  rw [abs_of_pos (mul_pos h2 h3), Real.rpow_neg (ang_pos v).le, mul_assoc]
  refine mul_le_mul hb.2.2.2.2 ?_ h3.le (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]; exact h1

theorem mi_gas_moments (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) :
    ∫ v, M.θ t y * (M.state t x y).gas v = M.p t y ∧ ∫ v : Vec3, v 0 * (M.θ t y * (M.state t x y).gas v) = M.p t y * M.u t x := by
  obtain ⟨_, _, _, h1, h2⟩ := ec_max_line (h.ρ_pos ht y) (h.θ_pos ht y) (M.u t x)
  have hpr := h.pres ht y
  constructor
  · rw [integral_const_mul]
    change M.θ t y * ∫ v, maxwellian (M.ρ t y) (M.u t x • e1) (M.θ t y) v = _
    rw [h1, mul_comm, hpr]
  · have e1 : (fun v : Vec3 => v 0 * (M.θ t y * (M.state t x y).gas v)) =
        fun v => M.θ t y * (v 0 * maxwellian (M.ρ t y) (M.u t x • e1) (M.θ t y) v) := by
      funext v; change v 0 * (M.θ t y * maxwellian (M.ρ t y) (M.u t x • e1) (M.θ t y) v) = _; ring
    rw [e1, integral_const_mul, h2, ← hpr]; ring

private theorem mi_phi_meas : Measurable fun q : (ℝ × ℝ × ℝ) × Vec3 =>
    q.1.2.2 * maxwellian q.1.1 (q.1.2.1 • e1) q.1.2.2 q.2 := by
  unfold maxwellian; fun_prop

theorem mi_smooth_ρ (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry M.ρ) (t, y) :=
  (h.smooth_p t ht y).div (h.smooth_θ ht y) (h.θ_pos ht y).ne'

/-- The integrals of `θ̄ M̂` with the cut-off. -/
theorem mi_gas_int (h : IsMixRef C C₀ ε T M) {T' : ℝ} (hT' : T' ∈ Icc 0 T) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T' ×ˢ univ)) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T')
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    (∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (M.θ r (y r z.1) * M.gas y r z)) volume ∧
      ∫ z : Phase, χ z.1 * (M.θ r (y r z.1) * M.gas y r z) = ∫ x : ℝ, χ x * M.p r (y r x)) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    ∫ q, q.2.2 0 * deriv χ q.2.1 * (M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) =
      ∫ q, deriv χ q.2 * (M.p q.1 (y q.1 q.2) * M.u q.1 q.2) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  obtain ⟨K, hK, hKb⟩ := mi_gas_bound h
  have hI : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc 0 T' ×ˢ univ := prod_mono_left hsubI
  have cid : ContinuousOn (Function.uncurry fun _ x : ℝ => x) (Icc 0 T' ×ˢ univ) := continuous_snd.continuousOn
  have cρ := (ec_kappa_cont (fun r hr Y => mi_smooth_ρ h (hI hr) Y) hy).1
  have cu := (ec_kappa_cont (fun r hr Y => h.smooth_u r (hI hr) Y) cid).1
  have cθ := (ec_kappa_cont (fun r hr Y => h.smooth_θ (hI hr) Y) hy).1
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hmem' : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨fun r hr => ?_, ?_⟩
  · have hm : Measurable fun z : Phase => M.θ r (y r z.1) * M.gas y r z := by
      have h1 : Measurable fun z : Phase => ((M.ρ r (y r z.1), M.u r z.1, M.θ r (y r z.1)), z.2) :=
        (((ec_slice_cont cρ hr).measurable.comp measurable_fst).prodMk
          (((ec_slice_cont cu hr).measurable.comp measurable_fst).prodMk
            ((ec_slice_cont cθ hr).measurable.comp measurable_fst))).prodMk measurable_snd
      exact mi_phi_meas.comp h1
    have i1 : Integrable (fun z : Phase => χ z.1 * (M.θ r (y r z.1) * M.gas y r z)) volume := by
      have := (ecW_slice hχ.continuous hχs (continuous_const (y := (1 : ℝ)))).int
        (h := fun z : Phase => M.θ r (y r z.1) * M.gas y r z) hm.aestronglyMeasurable (C := K) (Eventually.of_forall fun z =>
          (hKb r (hI hr) _ _ _).trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hK))
      simpa only [mul_one] using this
    refine ⟨i1, ?_⟩
    have i2 := i1
    rw [Measure.volume_eq_prod] at i2 ⊢
    rw [integral_prod _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul]
    exact congrArg _ (mi_gas_moments h (hI hr) x _).1
  · have hm : AEStronglyMeasurable (fun q : ℝ × Phase => M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2)
        ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
      have h1 : AEMeasurable (fun q : ℝ × Phase => ((M.ρ q.1 (y q.1 q.2.1), M.u q.1 q.2.1,
          M.θ q.1 (y q.1 q.2.1)), q.2.2)) ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) :=
        ((ec_aesm (cρ.mono hsub)).aemeasurable.prodMk ((ec_aesm (cu.mono hsub)).aemeasurable.prodMk
          (ec_aesm (cθ.mono hsub)).aemeasurable)).prodMk
            (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2).aemeasurable
      exact (mi_phi_meas.comp_aemeasurable h1).aestronglyMeasurable
    have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
    have i1 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2))
        ((volume.restrict (Ioc s t)).prod volume) := by
      have := (ecW_prod (s := s) (t := t) (hχ.continuous_deriv le_rfl) hχs.deriv
        (c := fun _ => (1 : ℝ)) continuousOn_const).int
        (h := fun q : ℝ × Phase => q.2.2 0 * (M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2))
        (hv0.aestronglyMeasurable.mul hm) (C := K)
        (by
          filter_upwards [hmem] with q hq
          rw [abs_mul]
          calc |q.2.2 0| * |M.θ q.1 (y q.1 q.2.1) * M.gas y q.1 q.2| ≤ ang q.2.2 * (K * ang q.2.2 ^ (-5 : ℝ)) :=
                mul_le_mul (ec_coord_le _ 0) (hKb q.1 (hI (hsubI (Ioc_subset_Icc_self hq))) _ _ _) (abs_nonneg _) (ang_pos _).le
            _ = K * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring)
      refine this.congr (Eventually.of_forall fun q => ?_)
      dsimp only; ring
    refine ⟨i1, ?_⟩
    rw [← (ec_assoc i1).2]
    refine integral_congr_ae ?_
    filter_upwards [hmem'] with q hq
    have e1 : (fun v : Vec3 => v 0 * deriv χ q.2 * (M.θ q.1 (y q.1 q.2) * M.gas y q.1 (q.2, v))) =
        fun v => deriv χ q.2 * (v 0 * (M.θ q.1 (y q.1 q.2) * (M.state q.1 q.2 (y q.1 q.2)).gas v)) := by
      funext v; change v 0 * deriv χ q.2 * (M.θ q.1 (y q.1 q.2) * (M.state q.1 q.2 (y q.1 q.2)).gas v) = _; ring
    rw [e1, integral_const_mul, (mi_gas_moments h (hI (hsubI (Ioc_subset_Icc_self hq))) _ _).2]

/-! ### The algebra at one point -/

/-- The macroscopic terms in terms of the moments of the gas. -/
theorem mixB_eq {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (M : MixRef) (t x Y : ℝ) :
    mixB M t x Y g = -((∫ v : Vec3, v 0 ^ 2 * g v) - 2 * M.u t x * massFlux g + M.u t x ^ 2 * dens g - M.p t Y) * M.ux t x
      + M.θ t Y * M.b t Y * (2 / 3 * (-(∫ v, g v * Real.log (g v)) - entC₀ * dens g - dens g * M.s Y) + 5 / 3 * (dens g - M.ρ t Y))
      + (massFlux g - dens g * M.u t x) * (M.dp t (M.yE t x) - M.dp t Y) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := ec_moments hp hW hg
  have hd0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  have h1 : dens g * velU g = massFlux g := by
    rcases eq_or_lt_of_le hd0 with h0 | hρ
    · have hz := ec_ae_zero hp hW hg h0.symm
      have z1 : massFlux g = 0 := by
        unfold massFlux
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with v hv; rw [hv]; simp
      rw [z1, ← h0, zero_mul]
    · unfold velU; rw [mul_div_cancel₀ _ hρ.ne']
  have h2 : momP g = (∫ v : Vec3, v 0 ^ 2 * g v) - dens g * velU g ^ 2 := by
    unfold momP
    have e1 : (fun v : Vec3 => (v 0 - velU g) ^ 2 * g v) =
        fun v => (v 0 ^ 2 * g v + (-(2 * velU g)) * (v 0 * g v)) + velU g ^ 2 * g v := by funext v; ring
    have j1 : Integrable (fun v : Vec3 => v 0 ^ 2 * g v + (-(2 * velU g)) * (v 0 * g v)) volume := i3.add (i2.const_mul _)
    have d1 : ∫ v, g v = dens g := rfl
    have d2 : ∫ v : Vec3, v 0 * g v = massFlux g := rfl
    rw [e1, integral_add j1 (i1.const_mul _), integral_add i3 (i2.const_mul _), integral_const_mul, integral_const_mul,
      d1, d2, ← h1]
    ring
  have h3 : dens g * velU g ^ 2 = massFlux g * velU g := by rw [← h1]; ring
  unfold mixB entMass
  rw [h2]
  linear_combination (2 * M.ux t x * M.u t x + (M.dp t (M.yE t x) - M.dp t Y)) * h1

/-- The velocity integral of the terms from the free paths, together with the terms of the pressure, is `χ mixRate`. -/
theorem mi_slice (h : IsMixRef C C₀ ε T M) {r : ℝ} (hr : r ∈ Icc 0 T) (Y X : ℝ) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {f : ℝ → Phase → ℝ} {x : ℝ} (hg : VelAdm p W (fun v => f r (x, v))) :
    X * mixRate M r x Y (fun v => f r (x, v)) =
      (∫ v : Vec3, X * (f r (x, v) * (miD M r x Y v + ecV f r (x, v) * deriv (miA M r) Y))) +
      (∫ v : Vec3, X * (deriv (fun s' => M.θ s' Y) r * ecL 0 f r (x, v) +
        deriv (M.θ r) Y * (ecV f r (x, v) * ecL 0 f r (x, v)))) +
      X * (deriv (fun s' => M.p s' Y) r +
        deriv (M.p r) Y * (0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v)))) +
      X * (M.ux r x * M.p r Y + M.u r x * (M.dp r Y * dens (fun v => f r (x, v)))) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := ec_moments hp hW hg
  have hB := mixB_eq hp hW hg M r x Y
  have hut := h.u_t r hr x
  have hAt := mi_A_t h hr Y
  have hθt := (h.θ_t hr Y).deriv
  have hpt := (h.p_t hr Y).deriv
  have hpr := h.pres hr Y
  set g := fun v => f r (x, v) with hgd
  set ρ := dens g with hρ
  set m := massFlux g with hm
  set P2 := ∫ v : Vec3, v 0 ^ 2 * g v with hP2
  set L := ∫ v, g v * Real.log (g v) with hL
  set E1 := ∫ v : Vec3, v 0 * (g v * Real.log (g v)) with hE1
  have h1 : ∫ v, g v = ρ := rfl
  have h2 : ∫ v : Vec3, v 0 * g v = m := rfl
  have e1 : (∫ v : Vec3, X * (f r (x, v) * (miD M r x Y v + ecV f r (x, v) * deriv (miA M r) Y))) =
      X * (deriv (fun r => miA M r Y) r * ρ + M.u r x * deriv (fun r => M.u r x) r * ρ - deriv (fun r => M.u r x) r * m +
        M.u r x * M.ux r x * m - M.ux r x * P2) := by
    set a1 := deriv (fun r => miA M r Y) r
    set a2 := deriv (fun r => M.u r x) r
    set a3 := deriv (miA M r) Y
    have e : (fun v : Vec3 => X * (f r (x, v) * (miD M r x Y v + ecV f r (x, v) * a3))) =
        fun v => ((X * (a1 + M.u r x * a2 - m * a3)) * g v + (X * (-a2 + M.u r x * M.ux r x + ρ * a3)) * (v 0 * g v)) +
          (X * (-M.ux r x)) * (v 0 ^ 2 * g v) := by
      funext v
      change X * (g v * ((a1 + (M.u r x - v 0) * (a2 + v 0 * M.ux r x)) + (v 0 * ρ - m) * a3)) = _
      ring
    have j1 : Integrable (fun v : Vec3 => (X * (a1 + M.u r x * a2 - m * a3)) * g v +
        (X * (-a2 + M.u r x * M.ux r x + ρ * a3)) * (v 0 * g v)) volume := (i1.const_mul _).add (i2.const_mul _)
    rw [e, integral_add j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, h1, h2]
    ring
  have e2 : (∫ v : Vec3, X * (deriv (fun s' => M.θ s' Y) r * ecL 0 f r (x, v) +
        deriv (M.θ r) Y * (ecV f r (x, v) * ecL 0 f r (x, v)))) =
      X * (deriv (fun s' => M.θ s' Y) r * L + deriv (M.θ r) Y * (ρ * E1 - m * L)) := by
    set a1 := deriv (fun s' => M.θ s' Y) r
    set a2 := deriv (M.θ r) Y
    have e : (fun v : Vec3 => X * (a1 * ecL 0 f r (x, v) + a2 * (ecV f r (x, v) * ecL 0 f r (x, v)))) =
        fun v => (X * (a1 - a2 * m)) * (g v * Real.log (g v)) + (X * (a2 * ρ)) * (v 0 * (g v * Real.log (g v))) := by
      funext v
      have h3 : ecL 0 f r (x, v) = g v * Real.log (g v) := by simp only [ecL, zero_mul, add_zero, hgd]
      rw [h3]
      change X * (a1 * _ + a2 * ((v 0 * ρ - m) * _)) = _
      ring
    rw [e, integral_add (i4.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul]
    ring
  -- the flux of the entropy
  have hd0 : 0 ≤ ρ := integral_nonneg hg.nonneg
  have hfl : ρ * entFlux g = ρ * E1 - m * L := by
    have h3 : entFlux g = E1 - velU g * L := by
      unfold entFlux
      have h4 : (fun v : Vec3 => (v 0 - velU g) * (g v * Real.log (g v))) =
          fun v => v 0 * (g v * Real.log (g v)) - velU g * (g v * Real.log (g v)) := by funext v; ring
      rw [h4, integral_sub i5 (i4.const_mul _), integral_const_mul]
    rw [h3]
    rcases eq_or_lt_of_le hd0 with h0 | hρ0
    · have hz := ec_ae_zero hp hW hg h0.symm
      have z1 : m = 0 := by
        rw [hm]; unfold massFlux
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with v hv; rw [hv]; simp
      rw [← h0, z1]; ring
    · have h5 : velU g = m / ρ := rfl
      rw [h5]; field_simp
  have hθy : deriv (M.θ r) Y = M.dθ r Y := rfl
  have hpy : deriv (M.p r) Y = M.dp r Y := rfl
  unfold mixRate mixFlux
  rw [e1, e2, hB, hAt, hθt, hpt, hθy, hpy]
  have hut' : deriv (fun r => M.u r x) r = -M.dp r (M.yE r x) - M.u r x * M.ux r x := by linarith
  rw [hut']
  have hpr' : M.p r Y = M.ρ r Y * M.θ r Y := hpr.symm
  linear_combination X * M.dθ r Y * hfl + (5 / 3 * X * M.b r Y) * hpr'

end

end GasFollowsEuler
