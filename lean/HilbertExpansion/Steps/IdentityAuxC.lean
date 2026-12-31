-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.IdentityAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Lemma 4.1, part C: the balance of the entropy with a cut-off in space

The proof follows `mi_cutoff_key` of our earlier paper (TwoMixedIdentity.lean).
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- An iterated integral over `(t, z)` as an integral over the product. -/
theorem id_iter {s t : ℝ} (hst : s ≤ t) {H : ℝ × Phase → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) {G : ℝ → Phase → ℝ}
    (h : ∀ r ∈ Ioc s t, ∀ z, G r z = H (r, z)) :
    ∫ r in s..t, ∫ z : Phase, G r z = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  rw [intervalIntegral.integral_of_le hst, integral_prod _ hH]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
    integral_congr_ae (Eventually.of_forall fun z => h r hr z)

/-- The integral over `(t, x)` of functions that agree almost everywhere. -/
theorem id_iter_line {s t : ℝ} (hst : s ≤ t) {B H : ℝ × ℝ → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)))
    (h : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), B q = H q) :
    ∫ r in s..t, ∫ x : ℝ, B (r, x) = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  have hB : Integrable B ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
    hH.congr (by filter_upwards [h] with q hq using hq.symm)
  rw [intervalIntegral.integral_of_le hst, ← integral_prod _ hB]
  exact integral_congr_ae h

/-- The terms with `f log f` are integrable. -/
theorem id_L_int {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y')) :
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod volume) ∧
      Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2))
        ((volume.restrict (Ioc s t)).prod volume) ∧
      ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (k r (y r z.1) * ecL 0 f r z)) volume := by
  obtain ⟨CL, hCL, hCLb⟩ := ecL_bound hp hW hf0 hb
  obtain ⟨hc0, hct, hcy⟩ := ec_kappa_cont hk hy
  obtain ⟨D, hD, hDw⟩ := ec_weights (s := s) (t := t) hp hW hs ht hfm hb
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left (Icc_subset_Icc hs ht)
  obtain ⟨w1, w2, w3⟩ := hDw (ecL 0 f) CL (ecL_meas hfm 0) hCL (hCLb 0 le_rfl zero_le_one)
  have hLm : Measurable fun q : ℝ × Phase => ecL 0 f q.1 q.2 := ecL_meas hfm 0
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hfm
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · have i1 := (ecW_prod hχ.continuous hχs (hct.mono hsub)).int hLm.aestronglyMeasurable w1
    have i2 := (ecW_prod hχ.continuous hχs (hcy.mono hsub)).int (h := fun q => ecV f q.1 q.2 * ecL 0 f q.1 q.2)
      (hVm.mul hLm).aestronglyMeasurable w2
    refine (i1.add i2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  · have i1 := (ecW_prod (hχ.continuous_deriv le_rfl) hχs.deriv (hc0.mono hsub)).int
      (h := fun q => q.2.2 0 * ecL 0 f q.1 q.2) (hv0.mul hLm).aestronglyMeasurable w3
    refine i1.congr (Eventually.of_forall fun q => ?_)
    dsimp only; ring
  · have i1 := (ecW_slice hχ.continuous hχs (ec_slice_cont hc0 hr)).int (h := ecL 0 f r) (C := CL)
      (ec_meas_slice (ecL_meas hfm 0) r).aestronglyMeasurable (by
        filter_upwards [hCLb 0 le_rfl zero_le_one r hr] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hCL))
    refine i1.congr (Eventually.of_forall fun z => ?_)
    dsimp only; ring

/-- A continuous coefficient with a cut-off is integrable over `(t, x)`. -/
theorem id_line_int {s t : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    Integrable (fun q : ℝ × ℝ => χ q.2 * c q) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨K, hK, hKb⟩ := ec_bdd hχs hc
  have h1 : Integrable (fun q : ℝ × ℝ => K * |χ q.2|) ((volume.restrict (Ioc s t)).prod volume) := by
    have h2 : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc s t)) := integrable_const _
    exact h2.mul_prod (hχ.integrable_of_hasCompactSupport hχs).abs
  refine h1.mono' ((hχ.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hc)) ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with q hq
  exact hKb q.1 (Ioc_subset_Icc_self hq) q.2

/-- The integration by parts in `x` for `P(y(t, x)) u(x)` at a fixed time. -/
theorem id_ibp {p T' x₀ : ℝ} (hp : 6 < p) (hT0 : 0 ≤ T') {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {r : ℝ} (hr : r ∈ Icc 0 T') {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {P dP u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hpd : ∀ z, HasDerivAt P (dP z) z) (hdP : Continuous dP) {KP : NNReal} (hpl : LipschitzWith KP P) :
    ∫ x : ℝ, deriv χ x * (P (y r x) * u x) =
      -∫ x : ℝ, χ x * (deriv u x * P (y r x) + u x * (dP (y r x) * dens (fun v => f r (x, v)))) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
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
  obtain ⟨Ky, hKy⟩ := massCoord_lipschitz hp W hW
  have hyl : LipschitzWith Ky (y r) := by
    have h1 := hKy 0 T' x₀ f f₀ y hT0 hf hb hy
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h2 := h1.dist_le_mul (r, x) ⟨hr, mem_univ _⟩ (r, x') ⟨hr, mem_univ _⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h2
    exact h2
  have hac1 : AbsolutelyContinuousOnInterval χ (-R₁) R₁ := hχ.contDiffOn.absolutelyContinuousOnInterval
  have hac2 : AbsolutelyContinuousOnInterval u (-R₁) R₁ := hu.contDiffOn.absolutelyContinuousOnInterval
  have hac3 : AbsolutelyContinuousOnInterval (fun x => P (y r x)) (-R₁) R₁ :=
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
  have hder : ∀ᵐ x : ℝ, x ∈ uIoc (-R₁) R₁ → deriv (χ * (u * fun x => P (y r x))) x =
      deriv χ x * (P (y r x) * u x) +
        χ x * (deriv u x * P (y r x) + u x * (dP (y r x) * dens (fun v => f r (x, v)))) := by
    filter_upwards [hyd, hne] with x h1 h2 hx
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Ioo (-R₁) R₁ := ⟨hx.1, lt_of_le_of_ne hx.2 h2⟩
    have d1 : HasDerivAt χ (deriv χ x) x := ((hχ.differentiable one_ne_zero) x).hasDerivAt
    have d2 : HasDerivAt u (deriv u x) x := ((hu.differentiable one_ne_zero) x).hasDerivAt
    have d3 : HasDerivAt (fun x => P (y r x)) (dP (y r x) * dens (fun v => f r (x, v))) x :=
      HasDerivAt.comp (h₂ := P) x (hpd _) (h1 hx')
    rw [(d1.mul (d2.mul d3)).deriv]
    simp only [Pi.mul_apply]; ring
  have cp : Continuous fun x => P (y r x) := (hpl.comp hyl).continuous
  have cdp : Continuous fun x => dP (y r x) := hdP.comp hyl.continuous
  have cux : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have cχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have i1 : IntervalIntegrable (fun x => deriv χ x * (P (y r x) * u x)) volume (-R₁) R₁ :=
    (cχ'.mul (cp.mul hu.continuous)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => χ x * (deriv u x * P (y r x) +
      u x * (dP (y r x) * dens (fun v => f r (x, v))))) volume (-R₁) R₁ := by
    have j1 : IntervalIntegrable (fun x => χ x * (deriv u x * P (y r x))) volume (-R₁) R₁ :=
      (hχ.continuous.mul (cux.mul cp)).intervalIntegrable _ _
    have j2 := hρi.continuousOn_mul (g := fun x => χ x * (u x * dP (y r x)))
      (hχ.continuous.mul (hu.continuous.mul cdp)).continuousOn
    refine (j1.add j2).congr fun x _ => ?_
    ring
  rw [intervalIntegral.integral_congr_ae hder, intervalIntegral.integral_add i1 i2] at h0
  have s1 : ∫ x in (-R₁)..R₁, deriv χ x * (P (y r x) * u x) = ∫ x : ℝ, deriv χ x * (P (y r x) * u x) := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
    by_contra h1
    exact hx (by simp only; rw [(hout x fun h2 => h1 (Ioo_subset_Ioc_self h2)).2, zero_mul])
  have s2 : ∫ x in (-R₁)..R₁, χ x * (deriv u x * P (y r x) + u x * (dP (y r x) * dens (fun v => f r (x, v)))) =
      ∫ x : ℝ, χ x * (deriv u x * P (y r x) + u x * (dP (y r x) * dens (fun v => f r (x, v)))) := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
    by_contra h1
    exact hx (by simp only; rw [(hout x fun h2 => h1 (Ioo_subset_Ioc_self h2)).1, zero_mul])
  rw [s1, s2] at h0
  linarith

/-- The pressure `p̄ = ρ̄ θ̄`. -/
noncomputable def idp (F : Approx) (t y : ℝ) : ℝ := F.ρ t y * F.θ t y

/-- The density `θ̄ h[f | F̂]` of the entropy. -/
noncomputable def idE (F : Approx) (Y y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  F.θ t (y t z.1) * relDensity (f t z) ((F.hat Y t z.1 (y t z.1)).gas z.2)

/-- The right side of the identity without the entropy production. -/
noncomputable def idRate (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (g : Vec3 → ℝ) : ℝ :=
  -(F.θ t y' * ∫ v, Q g v * (F.hat Y t x y').ψ v) + ∫ v, F.jRate Y t x y' g v

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

theorem idp_smooth (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) : ContDiffAt ℝ 1 (Function.uncurry (idp F)) (t, z) :=
  ((id_fields hF ht z).1.mul (id_fields hF ht z).2.2.1).of_le (by norm_num)

/-- The three parts of the density of the entropy. -/
theorem id_entDens (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ → ℝ → ℝ) {f : ℝ → Phase → ℝ} (z : Phase)
    (hf0 : 0 ≤ f t z) :
    idE F Y y f t z = F.θ t (y t z.1) * ecL 0 f t z + f t z * idK F (F.u t (Y t z.1)) t (y t z.1) z.2 +
      F.θ t (y t z.1) * (F.hat Y t z.1 (y t z.1)).gas z.2 := by
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hF.good.one_le_K])
  have hP := hat_bdd (Y := Y) hF hbq ht z.1 (y t z.1)
  have hρ : 0 < F.ρ t (y t z.1) := hKi.trans_le (approx_ρ_box hF ht _).1
  have hθ : 0 < F.θ t (y t z.1) := hKi.trans_le (hF.box_θ t ht _).1
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlog : Real.log ((F.hat Y t z.1 (y t z.1)).gas z.2) = Real.log (F.ρ t (y t z.1)) - 3 / 2 * Real.log (2 * Real.pi) -
      3 / 2 * Real.log (F.θ t (y t z.1)) - ‖z.2 - F.u t (Y t z.1) • e1‖ ^ 2 / (2 * F.θ t (y t z.1)) +
        F.ψ t (y t z.1) (z.2 - F.u t (Y t z.1) • e1) := by
    change Real.log (maxwellian (F.ρ t (y t z.1)) (F.u t (Y t z.1) • e1) (F.θ t (y t z.1)) z.2 *
      Real.exp (F.ψ t (y t z.1) (z.2 - F.u t (Y t z.1) • e1))) = _
    rw [Real.log_mul (maxwellian_pos hρ hθ _ _).ne' (Real.exp_pos _).ne', Real.log_exp, ec_log_max hρ hθ]
  unfold idE
  rw [ec_relDensity hf0 (hP.gas_pos hKi z.2), hlog, SFlow.norm_sub_e1_sq]
  unfold ecL idK idA idφ
  rw [zero_mul, add_zero, Real.log_mul hpi.ne' hθ.ne']
  field_simp
  ring

/-- The integrals of `θ̄ F̂` with the cut-off. -/
theorem id_gas_int (hS : Setting k T ε p T' U F r Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T')
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    (∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2)) volume ∧
      ∫ z : Phase, χ z.1 * (F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2) = ∫ x : ℝ, χ x * idp F r (y r x)) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (F.θ q.1 (y q.1 q.2.1) * (F.hat Y q.1 q.2.1 (y q.1 q.2.1)).gas q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    ∫ q, q.2.2 0 * deriv χ q.2.1 * (F.θ q.1 (y q.1 q.2.1) * (F.hat Y q.1 q.2.1 (y q.1 q.2.1)).gas q.2.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) =
      ∫ q, deriv χ q.2 * (idp F q.1 (y q.1 q.2) * F.u q.1 (Y q.1 q.2)) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  have hF := hS.approx
  have hK1 := hF.good.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr hK0
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (B := k.K) hKi hK1 5 (by norm_num)
  obtain ⟨K, hKd⟩ : ∃ K, K = k.K * (Real.exp k.L * A) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKd]; positivity
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hKb : ∀ t ∈ Icc 0 T', ∀ x y' v, |F.θ t y' * (F.hat Y t x y').gas v| ≤ K * ang v ^ (-5 : ℝ) := by
    intro t ht x y' v
    have ht' := setting_time hS ht
    have hP := hat_bdd (Y := Y) hF hbq ht' x y'
    obtain ⟨c1, c2⟩ := hF.box_θ t ht' y'
    have h4 := Real.rpow_pos_of_pos (ang_pos v) 5
    have h5 := hP.gas_pos hKi v
    rw [abs_of_pos (mul_pos (hKi.trans_le c1) h5), Real.rpow_neg (ang_pos v).le, hKd, mul_assoc]
    refine mul_le_mul c2 ((hP.gas_le hKi v).trans ?_) h5.le hK0.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]; exact hAb _ hP.box v
  have hmom : ∀ t ∈ Icc 0 T', ∀ x y', ∫ v, F.θ t y' * (F.hat Y t x y').gas v = idp F t y' ∧
      ∫ v : Vec3, v 0 * (F.θ t y' * (F.hat Y t x y').gas v) = idp F t y' * F.u t (Y t x) := by
    intro t ht x y'
    obtain ⟨-, -, h3, h4⟩ := hat_moments (Y := Y) hF hbq (setting_time hS ht) x y'
    constructor
    · rw [integral_const_mul, h3]; unfold idp; ring
    · have e : (fun v : Vec3 => v 0 * (F.θ t y' * (F.hat Y t x y').gas v)) = fun v => F.θ t y' * (v 0 * (F.hat Y t x y').gas v) := by
        funext v; ring
      rw [e, integral_const_mul, h4]; unfold idp; ring
  have cθ := (ec_kappa_cont (fun r hr z => (hF.smooth_θ r (setting_time hS hr) z).of_le (by norm_num)) hS.coord.cont).1
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hmem' : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨fun r hr => ?_, ?_⟩
  · have hm : Measurable fun z : Phase => F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2 :=
      ((ec_slice_cont cθ hr).measurable.comp measurable_fst).mul (hat_meas hF (setting_time hS hr) (setting_cY hS hr) (setting_cy hS hr))
    have i1 : Integrable (fun z : Phase => χ z.1 * (F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2)) volume := by
      have := (ecW_slice hχ.continuous hχs (continuous_const (y := (1 : ℝ)))).int
        (h := fun z : Phase => F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2) hm.aestronglyMeasurable (C := K)
        (Eventually.of_forall fun z => (hKb r hr _ _ _).trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hK))
      simpa only [mul_one] using this
    refine ⟨i1, ?_⟩
    have i2 := i1
    rw [Measure.volume_eq_prod] at i2 ⊢
    rw [integral_prod _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul]
    exact congrArg _ (hmom r hr x _).1
  · have hm : AEStronglyMeasurable (fun q : ℝ × Phase => F.θ q.1 (y q.1 q.2.1) * (F.hat Y q.1 q.2.1 (y q.1 q.2.1)).gas q.2.2)
        ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
      have h1 : Measurable fun q : ℝ × Phase => (clampHat F Y y T' q.1 q.2.1).S.θ * (clampHat F Y y T' q.1 q.2.1).gas q.2.2 :=
        ((clampHat_meas hS).2.2.1.measurable.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.1))).mul
          ((clampHat_gas_meas hS).comp (by fun_prop : Measurable fun q : ℝ × Phase => ((q.1, q.2.1), q.2.2)))
      refine h1.aestronglyMeasurable.congr ?_
      filter_upwards [hmem] with q hq
      rw [clampHat_eq (hsubI (Ioc_subset_Icc_self hq))]; rfl
    have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
    have i1 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (F.θ q.1 (y q.1 q.2.1) * (F.hat Y q.1 q.2.1 (y q.1 q.2.1)).gas q.2.2))
        ((volume.restrict (Ioc s t)).prod volume) := by
      have := (ecW_prod (s := s) (t := t) (hχ.continuous_deriv le_rfl) hχs.deriv
        (c := fun _ => (1 : ℝ)) continuousOn_const).int
        (h := fun q : ℝ × Phase => q.2.2 0 * (F.θ q.1 (y q.1 q.2.1) * (F.hat Y q.1 q.2.1 (y q.1 q.2.1)).gas q.2.2))
        (hv0.aestronglyMeasurable.mul hm) (C := K)
        (by
          filter_upwards [hmem] with q hq
          rw [abs_mul]
          calc _ ≤ ang q.2.2 * (K * ang q.2.2 ^ (-5 : ℝ)) :=
                mul_le_mul (ec_coord_le _ 0) (hKb q.1 (hsubI (Ioc_subset_Icc_self hq)) _ _ _) (abs_nonneg _) (ang_pos _).le
            _ = K * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring)
      refine this.congr (Eventually.of_forall fun q => ?_)
      dsimp only; ring
    refine ⟨i1, ?_⟩
    rw [← (ec_assoc i1).2]
    refine integral_congr_ae ?_
    filter_upwards [hmem'] with q hq
    have e : (fun v : Vec3 => v 0 * deriv χ q.2 * (F.θ q.1 (y q.1 q.2) * (F.hat Y q.1 q.2 (y q.1 q.2)).gas v)) =
        fun v => deriv χ q.2 * (v 0 * (F.θ q.1 (y q.1 q.2) * (F.hat Y q.1 q.2 (y q.1 q.2)).gas v)) := by
      funext v; ring
    rw [e, integral_const_mul, (hmom q.1 (hsubI (Ioc_subset_Icc_self hq)) _ _).2]

/-- The velocity integral of the terms from the free paths, together with the collisions and the terms of the pressure, is `χ idRate`. -/
theorem id_slice (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y' X : ℝ) {W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {f : ℝ → Phase → ℝ} {x : ℝ} (hg : VelAdm p W (fun v => f t (x, v))) :
    X * idRate F Y t x y' (fun v => f t (x, v)) =
      (∫ v : Vec3, X * (Q (fun w => f t (x, w)) v * idK F (uA F Y (T / ε) t x) t y' v)) +
      (∫ v : Vec3, X * (f t (x, v) * (idKt F Y t x y' v + ecV f t (x, v) * idKy F Y t x y' v))) +
      (∫ v : Vec3, X * (deriv (fun s' => F.θ s' y') t * ecL 0 f t (x, v) +
        deriv (F.θ t) y' * (ecV f t (x, v) * ecL 0 f t (x, v)))) +
      X * (deriv (fun s' => idp F s' y') t +
        deriv (idp F t) y' * (0 * dens (fun v => f t (x, v)) - massFlux (fun v => f t (x, v)))) +
      X * (F.ux t (Y t x) * idp F t y' + F.u t (Y t x) * (deriv (idp F t) y' * dens (fun v => f t (x, v)))) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := ec_moments hp hW hg
  have hfin : VelFin (fun v => f t (x, v)) := ⟨p, hp, W, hg⟩
  obtain ⟨-, iφ, hJ⟩ := jRate_integral (Y := Y) hF ht x y' hfin
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hF.good.one_le_K])
  have hP := hat_bdd (Y := Y) hF hbq ht x y'
  rw [uA_eq ht]
  set g := fun v => f t (x, v) with hgd
  set ρ := dens g with hρ
  set m := massFlux g with hm
  set L := ∫ v, g v * Real.log (g v) with hL
  set E1 := ∫ v : Vec3, v 0 * (g v * Real.log (g v)) with hE1
  obtain ⟨w, hw⟩ : ∃ w, w = F.u t (Y t x) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = F.acc t (Y t x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = F.ux t (Y t x) := ⟨_, rfl⟩
  have h1 : ∫ v, g v = ρ := rfl
  have h2 : ∫ v : Vec3, v 0 * g v = m := rfl
  have i6 : Integrable fun v : Vec3 => (v 0 - w) ^ 2 * g v := by
    have h3 := (i3.add (i2.const_mul (-(2 * w)))).add (i1.const_mul (w ^ 2))
    refine h3.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; ring
  -- the collisions
  have e0 : (∫ v : Vec3, X * (Q (fun w => f t (x, w)) v * idK F (F.u t (Y t x)) t y' v)) =
      -(X * (F.θ t y' * ∫ v, Q g v * (F.hat Y t x y').ψ v)) := by
    obtain ⟨j1, j2⟩ := ec_invariant hp hW hg (idA F t y' + w ^ 2 / 2) (-w) (1 / 2)
    have j3 := ec_psiQ_int (ψ := (F.hat Y t x y').ψ) hp hW (Consts.L_pos hF.good.one_le_K).le hg hP.meas
      (Eventually.of_forall fun v => (hP.bound v).trans (le_mul_of_one_le_right (Consts.L_pos hF.good.one_le_K).le (one_le_ang_sq v)))
    have e : (fun v : Vec3 => X * (Q g v * idK F (F.u t (Y t x)) t y' v)) = fun v =>
        X * ((idA F t y' + w ^ 2 / 2 + -w * v 0 + 1 / 2 * ‖v‖ ^ 2) * Q g v) + (-(X * F.θ t y')) * ((F.hat Y t x y').ψ v * Q g v) := by
      funext v
      have : idφ F t y' (v - F.u t (Y t x) • e1) = F.θ t y' * (F.hat Y t x y').ψ v := rfl
      unfold idK; rw [this, hw]; ring
    have e' : (fun v => Q g v * (F.hat Y t x y').ψ v) = fun v => (F.hat Y t x y').ψ v * Q g v := by funext v; ring
    change (∫ v : Vec3, X * (Q g v * idK F (F.u t (Y t x)) t y' v)) = _
    rw [e, integral_add (j1.const_mul _) (j3.const_mul _), integral_const_mul, integral_const_mul, j2, e']; ring
  -- the free paths
  have ek : (∫ v : Vec3, X * (f t (x, v) * (idKt F Y t x y' v + ecV f t (x, v) * idKy F Y t x y' v))) =
      X * (deriv (fun s => idA F s y') t * ρ + w * a * ρ - a * m - b * (∫ v : Vec3, (v 0 - w) ^ 2 * g v) - ∫ v, g v * F.phiRate Y t x y' g v) := by
    obtain ⟨a1, ha1⟩ : ∃ a1, a1 = deriv (fun s => idA F s y') t := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ a2, a2 = deriv (idA F t) y' := ⟨_, rfl⟩
    have e : (fun v : Vec3 => X * (f t (x, v) * (idKt F Y t x y' v + ecV f t (x, v) * idKy F Y t x y' v))) =
        fun v => (((X * (a1 - m * a2 + w * a)) * g v + (X * (ρ * a2 - a)) * (v 0 * g v)) + (-(X * b)) * ((v 0 - w) ^ 2 * g v)) +
          (-X) * (g v * F.phiRate Y t x y' g v) := by
      funext v
      have h3 : F.phiRate Y t x y' g v = idP F Y t x y' v + (v 0 * ρ - m) *
          deriv (fun y => F.θ t y * F.ψ t y (v - F.u t (Y t x) • e1)) y' := by
        unfold Approx.phiRate idP idw; ring
      rw [h3]
      unfold idKt idKy idw
      rw [← ha1, ← ha2, ← hw, ← ha, ← hb]
      change X * (g v * ((a1 - (v 0 - w) * (a + (v 0 - w) * b) - idP F Y t x y' v) + (v 0 * ρ - m) *
        (a2 - deriv (fun y => F.θ t y * F.ψ t y (v - w • e1)) y'))) = _
      ring
    have j1 := (i1.const_mul (X * (a1 - m * a2 + w * a))).add (i2.const_mul (X * (ρ * a2 - a)))
    have j2 := j1.add (i6.const_mul (-(X * b)))
    have k1 := integral_add j2 (iφ.const_mul (-X))
    have k2 := integral_add j1 (i6.const_mul (-(X * b)))
    have k3 := integral_add (i1.const_mul (X * (a1 - m * a2 + w * a))) (i2.const_mul (X * (ρ * a2 - a)))
    simp only [Pi.add_apply] at k1 k2 k3
    rw [e, k1, k2, k3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h1, h2, ← ha1]
    ring
  have e2 : (∫ v : Vec3, X * (deriv (fun s' => F.θ s' y') t * ecL 0 f t (x, v) +
        deriv (F.θ t) y' * (ecV f t (x, v) * ecL 0 f t (x, v)))) =
      X * (deriv (fun s' => F.θ s' y') t * L + deriv (F.θ t) y' * (ρ * E1 - m * L)) := by
    set a1 := deriv (fun s' => F.θ s' y') t
    set a2 := deriv (F.θ t) y'
    have e : (fun v : Vec3 => X * (a1 * ecL 0 f t (x, v) + a2 * (ecV f t (x, v) * ecL 0 f t (x, v)))) =
        fun v => (X * (a1 - a2 * m)) * (g v * Real.log (g v)) + (X * (a2 * ρ)) * (v 0 * (g v * Real.log (g v))) := by
      funext v
      have h3 : ecL 0 f t (x, v) = g v * Real.log (g v) := by simp only [ecL, zero_mul, add_zero, hgd]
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
  have hA : deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t =
      deriv (fun s => idA F s y') t := rfl
  have hp1 : deriv (fun s => F.ρ s y' * F.θ s y') t = deriv (fun s => idp F s y') t := rfl
  have hp2 : deriv (fun y => F.ρ t y * F.θ t y) y' = deriv (idp F t) y' := rfl
  have hp3 : F.ρ t y' * F.θ t y' = idp F t y' := rfl
  rw [hA, hp1, hp2, hp3, ← hw, ← ha, ← hb] at hJ
  unfold idRate
  rw [e0, ek, e2, hJ, ← hw, ← hb]
  linear_combination X * deriv (F.θ t) y' * hfl

/-- The balance with a cut-off as a statement on real numbers, and the integrability of all terms. -/
theorem id_cutoff_key (hS : Setting k T ε p T' U F r Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') :
    0 ≤ (∫ z : Phase, χ z.1 * idE F Y y f s z) - (∫ z : Phase, χ z.1 * idE F Y y f t z)
        + (∫ r in s..t, ∫ x : ℝ, χ x * idRate F Y r x (y r x) (fun v => f r (x, v)))
        + (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z) ∧
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * idE F Y y f s z) - (∫ z : Phase, χ z.1 * idE F Y y f t z)
        + (∫ r in s..t, ∫ x : ℝ, χ x * idRate F Y r x (y r x) (fun v => f r (x, v)))
        + ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z) ∧
    Integrable (fun q : ℝ × ℝ => χ q.2 * idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * idE F Y y f r z) := by
  have hF := hS.approx
  have hY := hS.map
  have hp := hS.hp
  have hf := hS.sol
  have hy := hS.coord
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hF.good.one_le_K])
  have hT0 : (0 : ℝ) ≤ T' := hS.hT'.1
  have hI : Icc 0 T' ⊆ Icc 0 (T / ε) := Icc_subset_Icc_right hS.hT'.2
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  have hθC : ∀ r ∈ Icc 0 T', ∀ z, ContDiffAt ℝ 1 (Function.uncurry F.θ) (r, z) := fun r hr z => (hF.smooth_θ r (hI hr) z).of_le (by norm_num)
  have hθ0 : ∀ r ∈ Icc 0 T', ∀ z, 0 ≤ F.θ r z := fun r hr z => (hKi.trans_le (hF.box_θ r (hI hr) z).1).le
  have hpC : ∀ r ∈ Icc 0 T', ∀ z, ContDiffAt ℝ 1 (Function.uncurry (idp F)) (r, z) := fun r hr z => idp_smooth hF (hI hr) z
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc 0 T' ×ˢ univ := prod_mono_left hsubI
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
  have hIoc : ∀ r ∈ Ioc s t, r ∈ Icc 0 T' := fun r hr => hsubI (Ioc_subset_Icc_self hr)
  -- the inequality for `f log f`, and the exact balance of the other terms
  have hlog := ec_entropy_log hp hT0 hf hy hs hst ht hχ hχs hχ0 hθC hθ0
  obtain ⟨l1, l2, l3⟩ := id_L_int (s := s) (t := t) hp hW hs ht hf.meas hf.nonneg hb hy.cont hχ hχs hθC
  obtain ⟨Ck, hCk⟩ := idK_bounds (Y := Y) hF hbq
  obtain ⟨t1, t0, t2, t3, t4⟩ := id_test_smooth (k := fun t x y' v => idK F (uA F Y (T / ε) t x) t y' v) (kt := idKt F Y) (ky := idKy F Y)
    hp hT0 hf hy hs hst ht hχ hχs (fun r hr x y' v => idK_smooth hF hY (hI hr) x y' v) (fun r hr x y' v => idK_t hF hY (hI hr) x y' v)
    (fun r hr x y' v => idK_y hF (hI hr) x y' v) (Ck := Ck) (fun r hr x y' v => hCk r (hI hr) x y' v)
  obtain ⟨p1, _, p3⟩ := ec_transport_line hp hT0 hf hy hs hst ht hχ hχs hpC 0
  obtain ⟨m1, m2, m3⟩ := id_gas_int hS hbq hs ht hχ hχs
  have hdens : ∀ r ∈ Icc 0 T', ∀ z : Phase, idE F Y y f r z = F.θ r (y r z.1) * ecL 0 f r z +
      f r z * idK F (uA F Y (T / ε) r z.1) r (y r z.1) z.2 + F.θ r (y r z.1) * (F.hat Y r z.1 (y r z.1)).gas z.2 := fun r hr z => by
    rw [uA_eq (hI hr)]; exact id_entDens hF hbq (hI hr) y z (hf.nonneg r hr z)
  -- the entropy at a fixed time
  have hE : ∀ r ∈ Icc 0 T', (∫ z : Phase, χ z.1 * idE F Y y f r z) =
      (∫ z : Phase, χ z.1 * (F.θ r (y r z.1) * ecL 0 f r z)) +
      (∫ z : Phase, χ z.1 * (f r z * idK F (uA F Y (T / ε) r z.1) r (y r z.1) z.2)) + ∫ x : ℝ, χ x * idp F r (y r x) := by
    intro r hr
    rw [← (m1 r hr).2, ec_int_add3 (l3 r hr) (t1 r hr) (m1 r hr).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hdens r hr z]; ring
  -- the flux term
  have hflux : (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z) =
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (F.θ q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * idK F (uA F Y (T / ε) q.1 q.2.1) q.1 (y q.1 q.2.1) q.2.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, deriv χ q.2 * (idp F q.1 (y q.1 q.2) * F.u q.1 (Y q.1 q.2)) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    rw [← m3, ec_int_add3 l2 t3 m2]
    refine id_iter hst ((l2.add t3).add m2) fun r hr z => ?_
    rw [hdens r (hIoc r hr) z]
    simp only [Pi.add_apply]; ring
  -- the integration by parts for the pressure
  have cid : ContinuousOn (Function.uncurry fun _ x : ℝ => x) (Icc 0 T' ×ˢ univ) := continuous_snd.continuousOn
  obtain ⟨hu0', -, hux'⟩ := ec_kappa_cont (fun r hr x => uA_smooth hF hY (hI hr) x) cid
  have hu0 : ContinuousOn (fun q : ℝ × ℝ => F.u q.1 (Y q.1 q.2)) (Icc 0 T' ×ˢ univ) := hu0'.congr fun q hq => (uA_eq (hI hq.1) q.2).symm
  have hux : ContinuousOn (fun q : ℝ × ℝ => F.ux q.1 (Y q.1 q.2)) (Icc 0 T' ×ˢ univ) :=
    hux'.congr fun q hq => (uA_deriv hF hY (hI hq.1) q.2).2.symm
  obtain ⟨hp0, -, hpy⟩ := ec_kappa_cont hpC hy.cont
  have n1 : Integrable (fun q : ℝ × ℝ => deriv χ q.2 * (idp F q.1 (y q.1 q.2) * F.u q.1 (Y q.1 q.2)))
      ((volume.restrict (Ioc s t)).prod volume) :=
    id_line_int (hχ.continuous_deriv le_rfl) hχs.deriv ((hp0.mul hu0).mono hsub)
  have n2 : Integrable (fun q : ℝ × ℝ => χ q.2 * (F.ux q.1 (Y q.1 q.2) * idp F q.1 (y q.1 q.2) +
      F.u q.1 (Y q.1 q.2) * (deriv (idp F q.1) (y q.1 q.2) * dens (fun v => f q.1 (q.2, v))))) ((volume.restrict (Ioc s t)).prod volume) := by
    have j1 : Integrable (fun q : ℝ × ℝ => χ q.2 * (F.ux q.1 (Y q.1 q.2) * idp F q.1 (y q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod volume) := id_line_int hχ.continuous hχs ((ContinuousOn.mul hux hp0).mono hsub)
    have hc : ContinuousOn (fun q : ℝ × ℝ => F.u q.1 (Y q.1 q.2) * deriv (idp F q.1) (y q.1 q.2)) (Icc 0 T' ×ˢ univ) := ContinuousOn.mul hu0 hpy
    have j2 := (ec_assoc (ec_f_int (φ := fun _ => 1) (C := 1) hp hW hf.meas (fun r hr => hb r (hsubI hr)) hχ.continuous hχs
      (hc.mono hsub) measurable_const zero_le_one
      (Eventually.of_forall fun q => by rw [abs_one, one_mul]; exact (ec_pow_le3 q.2.2).1))).1
    refine (j1.add j2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]
    rw [integral_const_mul]
    simp only [one_mul]
    change _ + _ * dens (fun v => f q.1 (q.2, v)) = _
    ring
  have hibp : ∫ q, deriv χ q.2 * (idp F q.1 (y q.1 q.2) * F.u q.1 (Y q.1 q.2)) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) =
      -∫ q, χ q.2 * (F.ux q.1 (Y q.1 q.2) * idp F q.1 (y q.1 q.2) +
        F.u q.1 (Y q.1 q.2) * (deriv (idp F q.1) (y q.1 q.2) * dens (fun v => f q.1 (q.2, v)))) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    rw [integral_prod _ n1, integral_prod _ n2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrT := hIoc r hr
    have hueq : uA F Y (T / ε) r = fun x => F.u r (Y r x) := funext fun x => uA_eq (hI hrT) x
    have hu : ContDiff ℝ 1 (uA F Y (T / ε) r) := by
      rw [contDiff_iff_contDiffAt]; intro x
      exact ContDiffAt.comp (g := Function.uncurry (uA F Y (T / ε))) (f := fun x : ℝ => ((r, x) : ℝ × ℝ)) x (uA_smooth hF hY (hI hrT) x) (by fun_prop)
    have hdP : Continuous (deriv (idp F r)) := by
      have h1 := (ec_kappa_cont hpC cid).2.2
      exact ec_slice_cont h1 hrT
    have hpl : LipschitzWith (Real.toNNReal (k.K ^ 3 * ε * k.K + k.K * (k.K * ε))) (idp F r) := by
      have hK0 : 0 < k.K := inv_pos.mp hKi
      have hε0 := hF.ε_pos
      refine LipschitzWith.of_dist_le_mul fun z z' => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      obtain ⟨q1, q2⟩ := approx_lip hF (hI hrT) z z'
      obtain ⟨q3, q4⟩ := approx_ρ_box hF (hI hrT) z'
      obtain ⟨q5, q6⟩ := hF.box_θ r (hI hrT) z
      calc |idp F r z - idp F r z'| = |(F.ρ r z - F.ρ r z') * F.θ r z + F.ρ r z' * (F.θ r z - F.θ r z')| := by unfold idp; congr 1; ring
        _ ≤ |F.ρ r z - F.ρ r z'| * |F.θ r z| + |F.ρ r z'| * |F.θ r z - F.θ r z'| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (k.K ^ 3 * ε * |z - z'|) * k.K + k.K * (k.K * ε * |z - z'|) := by
            rw [abs_of_pos (hKi.trans_le q5), abs_of_pos (hKi.trans_le q3)]
            exact add_le_add (mul_le_mul q1 q6 (hKi.trans_le q5).le (by positivity)) (mul_le_mul q4 q2 (abs_nonneg _) hK0.le)
        _ = _ := by ring
    have h1 := id_ibp hp hT0 hf hy hrT hχ hχs hu (fun z => (ec_partial (hpC r hrT z)).2) hdP hpl
    simp only [(uA_deriv hF hY (hI hrT) _).2, uA_eq (hI hrT)] at h1
    exact h1
  -- the macroscopic part
  obtain ⟨b1, b2⟩ := ec_assoc t0
  obtain ⟨c1, c2⟩ := ec_assoc t2
  obtain ⟨d1, d2⟩ := ec_assoc l1
  have hsl := (ec_ae_velAdm_prod hf.meas (fun r hr => hf.nonneg r (hsubI hr)) (fun r hr => hb r (hsubI hr))).mono
    fun q hq => id_slice (Y := Y) hF hbq (hI (hIoc q.1 hq.1)) (y q.1 q.2) (χ q.2) hp hW hq.2
  have hrate : Integrable (fun q : ℝ × ℝ => χ q.2 * idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
      ((volume.restrict (Ioc s t)).prod volume) :=
    ((((b1.add c1).add d1).add p1).add n2).congr (hsl.mono fun q hq => hq.symm)
  have hbal : (∫ r in s..t, ∫ x : ℝ, χ x * idRate F Y r x (y r x) (fun v => f r (x, v))) =
      (∫ q, χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * idK F (uA F Y (T / ε) q.1 q.2.1) q.1 (y q.1 q.2.1) q.2.2)
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        (idKt F Y q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * idKy F Y q.1 q.2.1 (y q.1 q.2.1) q.2.2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (deriv (fun s' => F.θ s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (F.θ q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2 * (deriv (fun s' => idp F s' (y q.1 q.2)) q.1 + deriv (idp F q.1) (y q.1 q.2) *
        (0 * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) +
      ∫ q, χ q.2 * (F.ux q.1 (Y q.1 q.2) * idp F q.1 (y q.1 q.2) +
        F.u q.1 (Y q.1 q.2) * (deriv (idp F q.1) (y q.1 q.2) * dens (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    have h5 := (((b1.add c1).add d1).add p1).add n2
    have h6 := integral_add (((b1.add c1).add d1).add p1) n2
    have h7 := integral_add ((b1.add c1).add d1) p1
    have h8 := integral_add (b1.add c1) d1
    have h9 := integral_add b1 c1
    simp only [Pi.add_apply] at h6 h7 h8 h9
    rw [← b2, ← c2, ← d2, ← h9, ← h8, ← h7, ← h6]
    exact id_iter_line (B := fun q => χ q.2 * idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) hst h5 hsl
  -- the left side as an integral over the product
  have hleft : (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ r (y r x)) * entProd (fun v => f r (x, v))) =
      ∫⁻ q, ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    have hθm := (ec_kappa_cont hθC hy.cont).1.mono hsub
    have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
      ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
    have hcm : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hχ.continuous.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hθm)).aemeasurable)
    have hprod : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)) *
        entProd (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      hcm.mul hEm.aemeasurable
    rw [lintegral_prod _ hprod, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hreal := EntAux.en_entropy_log hp hT0 hf hy hs hst ht hχ hχs hχ0 hθC hθ0
  have hEint : ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * idE F Y y f r z) := by
    intro r hr
    refine (((l3 r hr).add (t1 r hr)).add (m1 r hr).1).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    rw [hdens r hr z]; ring
  simp only [mul_zero, integral_zero, add_zero] at p3
  refine ⟨?_, ?_, hrate, hEint⟩
  · rw [hE s hsT, hE t htT, hflux, hbal, hibp]
    linarith [t4, p3]
  · rw [hleft]
    refine hlog.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hE s hsT, hE t htT, hflux, hbal, hibp]
    linarith [t4, p3]

end

end HilbertExpansion
