-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.TwoMixed

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# The balance of a test function that depends on the point `x` and on the mass coordinate of the gas

This is `test_balance` of Part I for functions `k(t, x, y(t, x), v)`. The mixed reference and the correction in Section 13 are of this
kind: the velocity of the flow is taken at the point `x`, and the density and the temperature at the mass coordinate. The proof is the one in
TestBalance.lean, with one more variable.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Absolutely continuous functions of one variable -/

private lemma tb_ac_pair {u w : ℝ → ℝ} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hw : AbsolutelyContinuousOnInterval w a b) : AbsolutelyContinuousOnInterval (fun s => (u s, w s)) a b := by
  unfold AbsolutelyContinuousOnInterval at hu hw ⊢
  have h := hu.add hw
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (.of_forall fun E => ?_) h
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Prod.dist_eq]; exact max_le_add_of_nonneg dist_nonneg dist_nonneg

private lemma tb_ac_prim {F q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hF : ∀ s ∈ Icc a b, F s = F a + ∫ τ in a..s, q τ) :
    AbsolutelyContinuousOnInterval F a b ∧ ∀ᵐ s : ℝ, s ∈ Ioo a b → HasDerivAt F (q s) s := by
  have h1 := hq.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
    ((LipschitzWith.const (F a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  refine ⟨(hc.add h1).congr ?_, ?_⟩
  · intro s hs
    rw [uIcc_of_le hab] at hs
    exact (hF s hs).symm
  · filter_upwards [hq.ae_hasDerivAt_integral] with s hs hsm
    have h2 := (hs (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hsm) a left_mem_uIcc).const_add (F a)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hsm.1 hsm.2] with r hr
    exact hF r (Ioo_subset_Icc_self hr)

private lemma tb_ac_comp {Y m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (hYd : ∀ᵐ s : ℝ, s ∈ Ioo a b → HasDerivAt Y (m s) s) {κ : ℝ × ℝ → ℝ}
    (hκ : ∀ s ∈ Icc a b, ∀ y', ContDiffAt ℝ 1 κ (s, y')) :
    AbsolutelyContinuousOnInterval (fun s => κ (s, Y s)) a b ∧
      ∀ᵐ s : ℝ, s ∈ Ioo a b → HasDerivAt (fun s => κ (s, Y s))
        (deriv (fun s' => κ (s', Y s)) s + m s * deriv (fun y' => κ (s, y')) (Y s)) s := by
  constructor
  · obtain ⟨R, hR⟩ := hY.exists_bound
    have hcd : ContDiffOn ℝ 1 κ (Icc a b ×ˢ Icc (-R) R) := fun q hq => (hκ q.1 hq.1 q.2).contDiffWithinAt
    obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by decide) ((convex_Icc _ _).prod (convex_Icc _ _))
      (isCompact_Icc.prod isCompact_Icc)
    have hid : AbsolutelyContinuousOnInterval (fun s : ℝ => s) a b :=
      (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    refine hK.comp_absolutelyContinuousOnInterval (g := fun s => (s, Y s)) ?_ (tb_ac_pair hid hY)
    intro s hs
    refine ⟨by rwa [uIcc_of_le hab] at hs, ?_⟩
    have := hR s hs
    exact abs_le.mp this
  · filter_upwards [hYd] with s hs hsm
    have hd := ((hκ s (Ioo_subset_Icc_self hsm) (Y s)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasDerivAt (fun s => κ (s, Y s)) (fderiv ℝ κ (s, Y s) (1, m s)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (s, Y s)) s hd ((hasDerivAt_id' s).prodMk (hs hsm))
    have h2 : HasDerivAt (fun s' => κ (s', Y s)) (fderiv ℝ κ (s, Y s) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun s' => (s', Y s)) s hd ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (Y s)))
    have h3 : HasDerivAt (fun y' => κ (s, y')) (fderiv ℝ κ (s, Y s) (0, 1)) (Y s) :=
      HasFDerivAt.comp_hasDerivAt (f := fun y' => (s, y')) (Y s) hd
        ((hasDerivAt_const (Y s) s).prodMk (hasDerivAt_id' (Y s)))
    refine h1.congr_deriv ?_
    rw [h2.deriv, h3.deriv, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    simp

/-- The balance along one free path. -/
private lemma tb_path {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {x c t₀ : ℝ} {F q Y m : ℝ → ℝ}
    (hq : IntervalIntegrable q volume a b) (hF : ∀ s ∈ Icc a b, F s = F a + ∫ τ in a..s, q τ)
    (hm : IntervalIntegrable m volume a b) (hY : ∀ s ∈ Icc a b, Y s = Y a + ∫ τ in a..s, m τ)
    {κ : ℝ × ℝ → ℝ} (hκ : ∀ s ∈ Icc a b, ∀ y', ContDiffAt ℝ 1 κ (s, y')) :
    χ (x + (b - t₀) * c) * (F b * κ (b, Y b)) - χ (x + (a - t₀) * c) * (F a * κ (a, Y a)) =
      ∫ r in a..b, (χ (x + (r - t₀) * c) * (q r * κ (r, Y r) + F r * (deriv (fun s' => κ (s', Y r)) r +
        m r * deriv (fun y' => κ (r, y')) (Y r))) + c * deriv χ (x + (r - t₀) * c) * (F r * κ (r, Y r))) := by
  obtain ⟨hFa, hFd⟩ := tb_ac_prim hab hq hF
  obtain ⟨hYa, hYd⟩ := tb_ac_prim hab hm hY
  obtain ⟨hKa, hKd⟩ := tb_ac_comp hab hYa hYd hκ
  have hw : ContDiff ℝ 1 (fun r : ℝ => χ (x + (r - t₀) * c)) := hχ.comp (by fun_prop)
  have hwa : AbsolutelyContinuousOnInterval (fun r : ℝ => χ (x + (r - t₀) * c)) a b :=
    hw.contDiffOn.absolutelyContinuousOnInterval
  have hP := hwa.mul (hFa.mul hKa)
  have h := hP.integral_deriv_eq_sub
  simp only [Pi.mul_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hFd, hKd, hne] with r h1 h2 hrb hr
  rw [uIoc_of_le hab] at hr
  have hr' : r ∈ Ioo a b := ⟨hr.1, lt_of_le_of_ne hr.2 hrb⟩
  have h3 : HasDerivAt (fun r : ℝ => χ (x + (r - t₀) * c)) (deriv χ (x + (r - t₀) * c) * c) r := by
    have h4 : HasDerivAt (fun r : ℝ => x + (r - t₀) * c) c r := by
      have h5 := (((hasDerivAt_id' r).sub_const t₀).mul_const c).const_add x
      simpa using h5
    exact HasDerivAt.comp (h₂ := χ) r ((hχ.differentiable one_ne_zero) _).hasDerivAt h4
  have h6 := (h3.mul ((h1 hr').mul (h2 hr'))).deriv
  rw [h6]
  simp only [Pi.mul_apply]
  ring

/-! ### Transport, measurability and slices -/

private lemma tb_shift_meas (a : ℝ) : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by
  fun_prop

/-- The free transport `(x, v) ↦ (x + a v₁, v)`. -/
private noncomputable def tbShift (a : ℝ) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 + a * z.2 0, z.2)
  invFun := fun z => (z.1 + (-a) * z.2 0, z.2)
  left_inv := fun z => by ext <;> simp
  right_inv := fun z => by ext <;> simp
  measurable_toFun := tb_shift_meas a
  measurable_invFun := tb_shift_meas (-a)

private lemma tbShift_apply (a : ℝ) (z : Phase) : tbShift a z = (z.1 + a * z.2 0, z.2) := rfl

private lemma tbShift_mp (a : ℝ) : MeasurePreserving (tbShift a) (volume : Measure Phase) volume := by
  refine ⟨(tbShift a).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (tbShift a).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((tbShift a).measurable hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-! ### Measurability and slices -/

private lemma tb_measurable_Q {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × Phase =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × Phase => nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

private lemma tb_ae_slice {p M : ℝ} {g : Phase → ℝ} (hg : phaseNorm p g ≤ ENNReal.ofReal M) :
    ∀ᵐ x : ℝ ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal M := by
  have hae : ∀ᵐ xv : ℝ × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang xv.2 ^ p * |g xv|) ≤ ENNReal.ofReal M := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun xv : Phase => ENNReal.ofReal (ang xv.2 ^ p * |g xv|))] with xv hxv
    exact le_trans hxv hg
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

private lemma tb_decay {p M v y : ℝ} (hv : 0 < v) (hM : 0 ≤ M)
    (h : ENNReal.ofReal (v ^ p * |y|) ≤ ENNReal.ofReal M) : |y| ≤ M * v ^ (-p) := by
  have h1 := (ENNReal.ofReal_le_ofReal_iff hM).mp h
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hv p), mul_comm]
  exact h1

/-! ### The integrand -/

/-- The integrand on the right side. -/
private noncomputable def tbH (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) (χ : ℝ → ℝ) (k : ℝ → ℝ → ℝ → Vec3 → ℝ) (r : ℝ)
    (z : Phase) : ℝ :=
  χ z.1 * (Q (fun w => f r (z.1, w)) z.2 * k r z.1 (y r z.1) z.2 +
      f r z * (deriv (fun s' => k s' (z.1 + (s' - r) * z.2 0) (y r z.1) z.2) r +
        (z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) *
          deriv (fun y' => k r z.1 y' z.2) (y r z.1))) +
    z.2 0 * deriv χ z.1 * (f r z * k r z.1 (y r z.1) z.2)

private lemma tb_limit_measurable {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {u : ℕ → α → ℝ} (hu : ∀ n, Measurable (u n)) {g : α → ℝ}
    (h : ∀ a ∈ S, Tendsto (fun n => u n a) atTop (𝓝 (g a))) : Measurable (S.indicator g) := by
  refine measurable_of_tendsto_metrizable (f := fun n => S.indicator (u n)) (fun n => (hu n).indicator hS) ?_
  rw [tendsto_pi_nhds]
  intro a
  by_cases ha : a ∈ S
  · simpa only [indicator_of_mem ha] using h a ha
  · simp only [indicator_of_notMem ha]; exact tendsto_const_nhds

private lemma tb_quotient {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1))⁻¹ * (g (t + 1 / (n + 1)) - g t)) atTop (𝓝 (deriv g t)) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  exact h1.comp h2

/-- The derivatives of `k` are measurable for the times in the interval. -/
private lemma tb_deriv_measurable {t₀ T : ℝ} {k : ℝ → ℝ → ℝ → Vec3 → ℝ}
    (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2)
    (hkd : ∀ t ∈ Icc t₀ T, ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y')) :
    Measurable ({q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T}.indicator
        fun q => deriv (fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) q.1.1) ∧
      Measurable ({q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T}.indicator
        fun q => deriv (fun y' => k q.1.1 q.2.1 y' q.2.2) q.1.2) := by
  have hS : MeasurableSet {q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T} :=
    measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)
  constructor
  · refine tb_limit_measurable hS (u := fun n q => ((1 : ℝ) / (n + 1))⁻¹ *
      (k (q.1.1 + 1 / (n + 1)) (q.2.1 + (q.1.1 + 1 / (n + 1) - q.1.1) * q.2.2 0) q.1.2 q.2.2 -
        k q.1.1 (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0) q.1.2 q.2.2)) (fun n => ?_) fun q hq => ?_
    · have h1 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1 + 1 / ((n : ℝ) + 1), q.1.2), (q.2.1 + (q.1.1 + 1 / ((n : ℝ) + 1) - q.1.1) * q.2.2 0, q.2.2)) :
            (ℝ × ℝ) × Phase) := by fun_prop
      have h2 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1, q.1.2), (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0, q.2.2)) : (ℝ × ℝ) × Phase) := by fun_prop
      exact ((hkm.comp h1).sub (hkm.comp h2)).const_mul _
    · refine tb_quotient (g := fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) ?_
      have h1 := (hkd q.1.1 hq (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0) q.1.2 q.2.2).differentiableAt one_ne_zero
      exact DifferentiableAt.comp (g := fun q' : ℝ × ℝ × ℝ => k q'.1 q'.2.1 q'.2.2 q.2.2)
        (f := fun s' : ℝ => (s', q.2.1 + (s' - q.1.1) * q.2.2 0, q.1.2)) q.1.1 h1 (by fun_prop)
  · refine tb_limit_measurable hS (u := fun n q => ((1 : ℝ) / (n + 1))⁻¹ *
      (k q.1.1 q.2.1 (q.1.2 + 1 / (n + 1)) q.2.2 - k q.1.1 q.2.1 q.1.2 q.2.2)) (fun n => ?_) fun q hq => ?_
    · have h1 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1, q.1.2 + 1 / ((n : ℝ) + 1)), q.2) : (ℝ × ℝ) × Phase) := by fun_prop
      exact ((hkm.comp h1).sub hkm).const_mul _
    · refine tb_quotient (g := fun y' => k q.1.1 q.2.1 y' q.2.2) ?_
      have h1 := (hkd q.1.1 hq q.2.1 q.1.2 q.2.2).differentiableAt one_ne_zero
      exact DifferentiableAt.comp (g := fun q' : ℝ × ℝ × ℝ => k q'.1 q'.2.1 q'.2.2 q.2.2)
        (f := fun y' : ℝ => (q.1.1, q.2.1, y')) q.1.2 h1 (by fun_prop)

/-- The mass coordinate agrees on the time interval with a measurable function. -/
private lemma tb_coord_measurable {t₀ T : ℝ} (hT : t₀ ≤ T) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) :
    ∃ y' : ℝ × ℝ → ℝ, Measurable y' ∧ ∀ r ∈ Icc t₀ T, ∀ x, y' (r, x) = y r x := by
  refine ⟨fun q => y (projIcc t₀ T hT q.1) q.2, ?_, fun r hr x => by
    simp only [projIcc_of_mem hT hr]⟩
  refine Continuous.measurable ?_
  have h1 : Continuous fun q : ℝ × ℝ => (((projIcc t₀ T hT q.1 : Icc t₀ T) : ℝ), q.2) :=
    (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hy.comp_continuous h1 fun q => ⟨(projIcc t₀ T hT q.1).2, mem_univ _⟩

/-- The integrand agrees on the time interval with a measurable function. -/
private lemma tb_H_measurable {t₀ T : ℝ} (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    {y : ℝ → ℝ → ℝ} (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {k : ℝ → ℝ → ℝ → Vec3 → ℝ} (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2)
    (hkd : ∀ t ∈ Icc t₀ T, ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y')) :
    ∃ H : ℝ × Phase → ℝ, Measurable H ∧ ∀ r ∈ Icc t₀ T, ∀ z, H (r, z) = tbH f y χ k r z := by
  obtain ⟨y', hy'm, hy'⟩ := tb_coord_measurable hT hy
  obtain ⟨hD1, hD2⟩ := tb_deriv_measurable hkm hkd
  set S : Set ((ℝ × ℝ) × Phase) := {q | q.1.1 ∈ Icc t₀ T} with hS
  have hj : Measurable fun q : ℝ × Phase => (((q.1, y' (q.1, q.2.1)), q.2) : (ℝ × ℝ) × Phase) :=
    (measurable_fst.prodMk (hy'm.comp (by fun_prop))).prodMk (by fun_prop)
  have hdens : Measurable fun q : ℝ × Phase => dens (fun v => f q.1 (q.2.1, v)) := by
    have h1 : Measurable fun q : (ℝ × Phase) × Vec3 => f q.1.1 (q.1.2.1, q.2) :=
      hf.comp (by fun_prop : Measurable fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase)))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hflux : Measurable fun q : ℝ × Phase => massFlux (fun v => f q.1 (q.2.1, v)) := by
    have h1 : Measurable fun q : (ℝ × Phase) × Vec3 => q.2 0 * f q.1.1 (q.1.2.1, q.2) :=
      (by fun_prop : Measurable fun q : (ℝ × Phase) × Vec3 => q.2 0).mul
        (hf.comp (by fun_prop : Measurable fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hχm : Measurable fun q : ℝ × Phase => χ q.2.1 :=
    hχ.continuous.measurable.comp (measurable_fst.comp measurable_snd)
  have hχ'm : Measurable fun q : ℝ × Phase => deriv χ q.2.1 :=
    (measurable_deriv χ).comp (measurable_fst.comp measurable_snd)
  have hv : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  have hk := hkm.comp hj
  refine ⟨fun q => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y' (q.1, q.2.1)) q.2.2 +
      f q.1 q.2 * (S.indicator (fun q => deriv (fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) q.1.1)
          ((q.1, y' (q.1, q.2.1)), q.2) +
        (q.2.2 0 * dens (fun v => f q.1 (q.2.1, v)) - massFlux (fun v => f q.1 (q.2.1, v))) *
          S.indicator (fun q => deriv (fun y' => k q.1.1 q.2.1 y' q.2.2) q.1.2) ((q.1, y' (q.1, q.2.1)), q.2))) +
    q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y' (q.1, q.2.1)) q.2.2), ?_, ?_⟩
  · exact (hχm.mul (((tb_measurable_Q hf).mul hk).add (hf.mul ((hD1.comp hj).add
      (((hv.mul hdens).sub hflux).mul (hD2.comp hj)))))).add ((hv.mul hχ'm).mul (hf.mul hk))
  · intro r hr z
    have hmem : ∀ (a : ℝ) (v : Phase), ((r, a), v) ∈ S := fun a v => hr
    simp only [indicator_of_mem (hmem _ _), hy' r hr, tbH]

/-! ### Bounds -/

private lemma tb_v0 (v : Vec3) : |v 0| ≤ ang v := by
  have := PiLp.norm_apply_le v 0
  exact (by simpa [Real.norm_eq_abs] using this : |v 0| ≤ ‖v‖).trans (norm_le_ang v)

private lemma tb_pow (p : ℝ) (v : Vec3) (n : ℕ) : ang v ^ n * ang v ^ (-p) = ang v ^ (-(p - n)) := by
  rw [← Real.rpow_natCast (ang v) n, ← Real.rpow_add (ang_pos v)]; ring_nf

/-- The bounds for the density and the flux of mass. -/
private lemma tb_moments {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    |dens g| ≤ M * ∫ v : Vec3, ang v ^ (-(p - 1)) ∧ |massFlux g| ≤ M * ∫ v : Vec3, ang v ^ (-(p - 1)) := by
  have hd : ∀ᵐ v : Vec3 ∂volume, |g v| ≤ M * ang v ^ (-p) := by
    filter_upwards [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) (μ := volume)] with v hv
    exact tb_decay (ang_pos v) hM (hv.trans hg)
  have hi := (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul M
  have hpt : ∀ v : Vec3, ang v * (M * ang v ^ (-p)) = M * ang v ^ (-(p - 1)) := fun v => by
    have h := tb_pow p v 1
    rw [pow_one, Nat.cast_one] at h
    rw [← h]; ring
  constructor
  · unfold dens
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi ?_
    filter_upwards [hd] with v hv
    rw [Real.norm_eq_abs, ← hpt v]
    refine hv.trans (le_mul_of_one_le_left ?_ (one_le_ang v))
    have := Real.rpow_nonneg (ang_pos v).le (-p)
    positivity
  · unfold massFlux
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi ?_
    filter_upwards [hd] with v hv
    rw [Real.norm_eq_abs, abs_mul, ← hpt v]
    exact mul_le_mul (tb_v0 v) hv (abs_nonneg _) (ang_pos v).le

private lemma tb_Q_slice {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ} (hgm : Measurable g)
    (hg0 : ∀ v, 0 ≤ g v) (hg : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |Q g v|)) ≤
      4 * (ENNReal.ofReal (2 * 1 * M * M) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
        ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
  refine le_trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
    (lintegral_ang_sq_Q_majorant_le hp hM hgm hgm hg0 hg0 hg hg)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : 0 ≤ Qplus g g v :=
    integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hg0 _) (hg0 _))
  have h2 : 0 ≤ g v * nu g v :=
    mul_nonneg (hg0 _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg0 _))
  unfold Q
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The pointwise bound of the integrand. -/
private lemma tb_H_point {A X X' q K K1 K2 F v0 ρ m D C M P : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hK : |K| ≤ C * A ^ 2) (hK1 : |K1| ≤ C * A ^ 2) (hK2 : |K2| ≤ C * A ^ 2) (hF : |F| ≤ M * P) (hv : |v0| ≤ A)
    (hρ : |ρ| ≤ D) (hm : |m| ≤ D) :
    |X * (q * K + F * (K1 + (v0 * ρ - m) * K2)) + v0 * X' * (F * K)| ≤
      C * |X| * (A ^ 2 * |q|) + (|X| + |X'|) * (M * C * (1 + 2 * D) * (A ^ 3 * P)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hρ
  have hA0 : 0 ≤ A := by linarith
  have h1 : |v0 * ρ - m| ≤ 2 * D * A := by
    calc |v0 * ρ - m| ≤ |v0 * ρ| + |m| := abs_sub _ _
      _ ≤ A * D + D := by rw [abs_mul]; gcongr
      _ ≤ 2 * D * A := by nlinarith
  have h2 : |K1 + (v0 * ρ - m) * K2| ≤ C * (1 + 2 * D) * A ^ 3 := by
    calc |K1 + (v0 * ρ - m) * K2| ≤ |K1| + |(v0 * ρ - m) * K2| := abs_add_le _ _
      _ ≤ C * A ^ 2 + 2 * D * A * (C * A ^ 2) := by rw [abs_mul]; gcongr
      _ ≤ C * A ^ 2 * A + 2 * D * A * (C * A ^ 2) := by
          have := le_mul_of_one_le_right (by positivity : 0 ≤ C * A ^ 2) hA
          linarith
      _ = C * (1 + 2 * D) * A ^ 3 := by ring
  have h3 : |F * (K1 + (v0 * ρ - m) * K2)| ≤ M * C * (1 + 2 * D) * (A ^ 3 * P) := by
    rw [abs_mul]
    calc |F| * |K1 + (v0 * ρ - m) * K2| ≤ M * P * (C * (1 + 2 * D) * A ^ 3) := by gcongr
      _ = _ := by ring
  have h4 : |v0 * (F * K)| ≤ M * C * (1 + 2 * D) * (A ^ 3 * P) := by
    rw [abs_mul, abs_mul]
    calc |v0| * (|F| * |K|) ≤ A * (M * P * (C * A ^ 2)) := by gcongr
      _ = M * C * 1 * (A ^ 3 * P) := by ring
      _ ≤ M * C * (1 + 2 * D) * (A ^ 3 * P) := by gcongr; linarith
  have h5 : |q * K| ≤ C * (A ^ 2 * |q|) := by
    rw [abs_mul]
    calc |q| * |K| ≤ |q| * (C * A ^ 2) := by gcongr
      _ = _ := by ring
  calc |X * (q * K + F * (K1 + (v0 * ρ - m) * K2)) + v0 * X' * (F * K)|
      = |X * (q * K) + X * (F * (K1 + (v0 * ρ - m) * K2)) + X' * (v0 * (F * K))| := by congr 1; ring
    _ ≤ |X * (q * K)| + |X * (F * (K1 + (v0 * ρ - m) * K2))| + |X' * (v0 * (F * K))| := abs_add_three _ _ _
    _ = |X| * |q * K| + |X| * |F * (K1 + (v0 * ρ - m) * K2)| + |X'| * |v0 * (F * K)| := by
        rw [abs_mul X (q * K), abs_mul X (F * _), abs_mul X' (v0 * (F * K))]
    _ ≤ |X| * (C * (A ^ 2 * |q|)) + |X| * (M * C * (1 + 2 * D) * (A ^ 3 * P)) +
        |X'| * (M * C * (1 + 2 * D) * (A ^ 3 * P)) := by gcongr
    _ = _ := by ring

private lemma tb_H_ae {p r M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {f : ℝ → Phase → ℝ}
    (hfb : phaseNorm p (f r) ≤ ENNReal.ofReal M) (y : ℝ → ℝ → ℝ)
    (χ : ℝ → ℝ) {k : ℝ → ℝ → ℝ → Vec3 → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck)
    (hkb : ∀ x y' v, |k r x y' v| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun s => k s (x + (s - r) * v 0) y' v) r| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun y'' => k r x y'' v) y'| ≤ Ck * ang v ^ 2) :
    ∀ᵐ z : Phase ∂volume, ‖tbH f y χ k r z‖ₑ ≤
      ENNReal.ofReal (Ck * |χ z.1|) * ENNReal.ofReal (ang z.2 ^ 2 * |Q (fun w => f r (z.1, w)) z.2|) +
        ENNReal.ofReal ((|χ z.1| + |deriv χ z.1|) *
          (M * Ck * (1 + 2 * (M * ∫ v : Vec3, ang v ^ (-(p - 1)))) * ang z.2 ^ (-(p - 3)))) := by
  have hslz : ∀ᵐ z : Phase ∂volume, weightedSupENNVel p (fun v => f r (z.1, v)) ≤ ENNReal.ofReal M := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (tb_ae_slice hfb)
  filter_upwards [hslz, ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f r z|)) (μ := volume)]
    with z hz1 hz2
  have hF := tb_decay (ang_pos z.2) hM (hz2.trans hfb)
  obtain ⟨hm1, hm2⟩ := tb_moments hp hM hz1
  obtain ⟨hk1, hk2, hk3⟩ := hkb z.1 (y r z.1) z.2
  have hP : 0 ≤ ang z.2 ^ (-p) := Real.rpow_nonneg (ang_pos z.2).le _
  have h := tb_H_point (X := χ z.1) (X' := deriv χ z.1) (q := Q (fun w => f r (z.1, w)) z.2)
    (one_le_ang z.2) hCk hM hP hk1 hk2 hk3 hF (tb_v0 z.2) hm1 hm2
  have h3 := tb_pow p z.2 3
  rw [Nat.cast_ofNat] at h3
  rw [h3] at h
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hCk (abs_nonneg _))]
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

private lemma tb_lintegral_split {a : ℝ → ℝ≥0∞} (ha : Measurable a) {q : Phase → ℝ≥0∞} (hq : Measurable q)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (h : ∀ᵐ x : ℝ ∂volume, (∫⁻ v : Vec3, q (x, v)) ≤ K) :
    (∫⁻ z : Phase, a z.1 * q z) ≤ (∫⁻ x : ℝ, a x) * K := by
  have hm : Measurable fun z : Phase => a z.1 * q z := (ha.comp measurable_fst).mul hq
  rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hm.aemeasurable, ← lintegral_mul_const' _ _ hK]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  have hqx : Measurable fun v : Vec3 => q (x, v) := hq.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ v : Vec3, a x * q (x, v)) ≤ a x * K
  rw [lintegral_const_mul _ hqx]
  gcongr

private lemma tb_weight {p B : ℝ} (hp : 6 < p) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    Integrable χ volume ∧ Integrable
      (fun z : Phase => (|χ z.1| + |deriv χ z.1|) * (B * ang z.2 ^ (-(p - 3)))) volume := by
  have hχi : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hχ'i : Integrable (deriv χ) volume :=
    (hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hχs.deriv
  refine ⟨hχi, ?_⟩
  have h1 : Integrable (fun x : ℝ => |χ x| + |deriv χ x|) volume := hχi.abs.add hχ'i.abs
  have h2 : Integrable (fun v : Vec3 => B * ang v ^ (-(p - 3))) volume :=
    (integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul B
  rw [Measure.volume_eq_prod]
  exact h1.mul_prod h2

private lemma tb_Q_weight_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * |Q (fun w => f r (z.1, w)) z.2|) := by
  have h1 : Measurable fun z : Phase => (r, z) := measurable_const.prodMk measurable_id
  have h2 := (tb_measurable_Q hf).comp h1
  have h3 : Measurable fun z : Phase => Q (fun w => f r (z.1, w)) z.2 := h2
  have h4 : Measurable fun z : Phase => |Q (fun w => f r (z.1, w)) z.2| := continuous_abs.measurable.comp h3
  have h5 : Measurable fun z : Phase => ang z.2 ^ 2 := (measurable_ang.comp measurable_snd).pow_const 2
  exact ENNReal.measurable_ofReal.comp (h5.mul h4)

/-- The integral of the integrand over the phase space is bounded uniformly in the time. -/
private lemma tb_H_lintegral {p t₀ T M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z)
    (hfb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal M) (y : ℝ → ℝ → ℝ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {k : ℝ → ℝ → ℝ → Vec3 → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck)
    (hkb : ∀ t ∈ Icc t₀ T, ∀ x y' v, |k t x y' v| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun s => k s (x + (s - t) * v 0) y' v) t| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun y'' => k t x y'' v) y'| ≤ Ck * ang v ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r ∈ Icc t₀ T, (∫⁻ z : Phase, ‖tbH f y χ k r z‖ₑ) ≤ C := by
  have hI3 : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  obtain ⟨K, hKt, hK⟩ : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      weightedSupENNVel p g ≤ ENNReal.ofReal M → (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |Q g v|)) ≤ K :=
    ⟨_, ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI3) hI3),
      fun g hgm hg0 hg => tb_Q_slice hp hM hgm hg0 hg⟩
  obtain ⟨hχi, hW⟩ := tb_weight (B := M * Ck * (1 + 2 * (M * ∫ v : Vec3, ang v ^ (-(p - 1))))) hp hχ hχs
  have ha : Measurable fun x : ℝ => ENNReal.ofReal (Ck * |χ x|) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hχ.continuous.measurable).const_mul _)
  refine ⟨_, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (hχi.abs.const_mul Ck).lintegral_lt_top hKt,
      hW.lintegral_lt_top⟩, fun r hr => ?_⟩
  have hQm' := tb_Q_weight_measurable hf r
  have hm1 : Measurable fun z : Phase => ENNReal.ofReal (Ck * |χ z.1|) *
      ENNReal.ofReal (ang z.2 ^ 2 * |Q (fun w => f r (z.1, w)) z.2|) := (ha.comp measurable_fst).mul hQm'
  refine (lintegral_mono_ae (tb_H_ae hp hM (hfb r hr) y χ hCk (hkb r hr))).trans ?_
  rw [lintegral_add_left hm1]
  refine add_le_add ?_ le_rfl
  refine tb_lintegral_split ha hQm' hKt.ne ?_
  filter_upwards [tb_ae_slice (hfb r hr)] with x hx
  exact hK _ (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (fun v => hf0 r hr (x, v)) hx

/-- The integrand on the left side is integrable. -/
private lemma tb_G_integrable {p t₀ T M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) {r : ℝ} (hr : r ∈ Icc t₀ T)
    (hfb : phaseNorm p (f r) ≤ ENNReal.ofReal M) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {k : ℝ → ℝ → ℝ → Vec3 → ℝ} {Ck : ℝ}
    (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2) (hkb : ∀ x y' v, |k r x y' v| ≤ Ck * ang v ^ 2) :
    Integrable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) volume := by
  have hχi : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hdom : Integrable (fun z : Phase => |χ z.1| * (M * Ck * ang z.2 ^ (-(p - 2)))) volume := by
    rw [Measure.volume_eq_prod]
    exact hχi.abs.mul_prod ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul _)
  have hyc : Continuous (y r) := by
    have h1 : Continuous fun x : ℝ => (r, x) := by fun_prop
    exact hy.comp_continuous h1 fun x => ⟨hr, mem_univ _⟩
  have hfm : Measurable (f r) := hf.comp (measurable_const.prodMk measurable_id : Measurable fun z : Phase => (r, z))
  have hkm' : Measurable fun z : Phase => k r z.1 (y r z.1) z.2 :=
    hkm.comp ((measurable_const.prodMk (hyc.measurable.comp measurable_fst)).prodMk measurable_id :
      Measurable fun z : Phase => (((r, y r z.1), z) : (ℝ × ℝ) × Phase))
  have hm : Measurable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) :=
    (hχ.continuous.measurable.comp measurable_fst).mul (hfm.mul hkm')
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f r z|)) (μ := volume)] with z hz
  have hF := tb_decay (ang_pos z.2) hM (hz.trans hfb)
  have hP : 0 ≤ ang z.2 ^ (-p) := Real.rpow_nonneg (ang_pos z.2).le _
  have h2 := tb_pow p z.2 2
  rw [Nat.cast_ofNat] at h2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |f r z| * |k r z.1 (y r z.1) z.2| ≤ (M * ang z.2 ^ (-p)) * (Ck * ang z.2 ^ 2) :=
        mul_le_mul hF (hkb _ _ _) (abs_nonneg _) (by positivity)
    _ = M * Ck * ang z.2 ^ (-(p - 2)) := by rw [← h2]; ring

/-- The balance along almost every free path. -/
private lemma tb_ae_path {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {k : ℝ → ℝ → ℝ → Vec3 → ℝ}
    (hkd : ∀ t ∈ Icc t₀ T, ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y'))
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∀ᵐ z : Phase ∂volume,
      χ (tbShift (t - t₀) z).1 * (f t (tbShift (t - t₀) z) * k t (tbShift (t - t₀) z).1 (y t (tbShift (t - t₀) z).1) (tbShift (t - t₀) z).2) -
        χ (tbShift (s - t₀) z).1 * (f s (tbShift (s - t₀) z) * k s (tbShift (s - t₀) z).1 (y s (tbShift (s - t₀) z).1) (tbShift (s - t₀) z).2)
      = ∫ r in Ioc s t, tbH f y χ k r (tbShift (r - t₀) z) := by
  have htr := massCoord_transport hp hT hf hy (k := fun _ y' => y')
    (fun t _ y' => (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := 1)).contDiffAt)
  filter_upwards [hf.mild, htr] with z hfz hyz
  have hsub : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hsm : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have hgen : ∀ (F q : ℝ → ℝ) (F₀ : ℝ), (∀ r ∈ Icc t₀ T, IntervalIntegrable q volume t₀ r ∧ F r = F₀ + ∫ τ in t₀..r, q τ) →
      IntervalIntegrable q volume s t ∧ ∀ r ∈ Icc s t, F r = F s + ∫ τ in s..r, q τ := by
    intro F q F₀ h
    refine ⟨(h s hsm).1.symm.trans (h t (hsub t ⟨hst, le_rfl⟩)).1, fun r hr => ?_⟩
    rw [(h r (hsub r hr)).2, (h s hsm).2, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (h s hsm).1 ((h s hsm).1.symm.trans (h r (hsub r hr)).1)]
  obtain ⟨hq, hF⟩ := hgen (fun r => f r (z.1 + (r - t₀) * z.2 0, z.2)) _ (f t₀ z) (fun r hr => by
    have h := hfz r hr
    simpa only [inv_one, one_mul] using h)
  obtain ⟨hm, hY⟩ := hgen (fun r => y r (z.1 + (r - t₀) * z.2 0))
    (fun r => z.2 0 * dens (fun v => f r (z.1 + (r - t₀) * z.2 0, v)) -
      massFlux (fun v => f r (z.1 + (r - t₀) * z.2 0, v))) (y t₀ z.1) (fun r hr => by
    have h := hyz r hr
    simpa only [deriv_const, deriv_id'', mul_one, zero_add] using h)
  have h := tb_path hst hχ (x := z.1) (c := z.2 0) (t₀ := t₀) hq hF hm hY
    (κ := fun q => k q.1 (z.1 + (q.1 - t₀) * z.2 0) q.2 z.2)
    (fun r hr y' => ContDiffAt.comp (g := fun q' : ℝ × ℝ × ℝ => k q'.1 q'.2.1 q'.2.2 z.2)
      (f := fun q : ℝ × ℝ => (q.1, z.1 + (q.1 - t₀) * z.2 0, q.2)) (r, y') (hkd r (hsub r hr) _ y' z.2) (by fun_prop))
  rw [intervalIntegral.integral_of_le hst] at h
  refine h.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  have h1 : (fun s' => k s' (z.1 + (s' - t₀) * z.2 0) (y r (z.1 + (r - t₀) * z.2 0)) z.2) =
      fun s' => k s' (z.1 + (r - t₀) * z.2 0 + (s' - r) * z.2 0) (y r (z.1 + (r - t₀) * z.2 0)) z.2 := by
    funext s'; congr 1; ring
  simp only [tbH, tbShift_apply]
  rw [h1]

/-- The integrand along the free paths is integrable. -/
private lemma tb_shear_integrable {s t t₀ : ℝ} {H : ℝ × Phase → ℝ} (hH : Measurable H) {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : ∀ r ∈ Ioc s t, (∫⁻ z : Phase, ‖H (r, z)‖ₑ) ≤ C) :
    Integrable (fun q : ℝ × Phase => H (q.1, tbShift (q.1 - t₀) q.2)) ((volume.restrict (Ioc s t)).prod volume) := by
  have h1 : Measurable (fun q : ℝ × Phase => (q.1, tbShift (q.1 - t₀) q.2)) := by
    simp only [tbShift_apply]; fun_prop
  have hm : Measurable (fun q : ℝ × Phase => H (q.1, tbShift (q.1 - t₀) q.2)) := hH.comp h1
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [MeasureTheory.lintegral_prod _ hm.eNorm.aemeasurable]
  have hle : (∫⁻ r in Ioc s t, ∫⁻ z : Phase, ‖H (r, tbShift (r - t₀) z)‖ₑ) ≤ ∫⁻ _ in Ioc s t, C := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h2 : Measurable fun z : Phase => H (r, z) := hH.comp (measurable_const.prodMk measurable_id)
    exact ((tbShift_mp (r - t₀)).lintegral_comp h2.eNorm).le.trans (hb r hr)
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hC measure_Ioc_lt_top

/-- The balance of `∫∫ χ f k(t, x, y(t, x), v) dv dx` for a function `k` that is continuously differentiable in `(t, x, y)` and grows with
its derivatives at most like `⟨v⟩²`. The derivative `∂_t k + v₁ ∂_x k` is written as the derivative along the free path. -/
theorem mixed_test_balance {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {k : ℝ → ℝ → ℝ → Vec3 → ℝ} (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2)
    (hkd : ∀ t ∈ Icc t₀ T, ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y'))
    {Ck : ℝ} (hkb : ∀ t ∈ Icc t₀ T, ∀ x y' v, |k t x y' v| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun s => k s (x + (s - t) * v 0) y' v) t| ≤ Ck * ang v ^ 2 ∧
      |deriv (fun y'' => k t x y'' v) y'| ≤ Ck * ang v ^ 2)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ z : Phase, χ z.1 * (f t z * k t z.1 (y t z.1) z.2)) - (∫ z : Phase, χ z.1 * (f s z * k s z.1 (y s z.1) z.2)) =
      ∫ r in s..t, ∫ z : Phase,
        (χ z.1 * (Q (fun w => f r (z.1, w)) z.2 * k r z.1 (y r z.1) z.2 +
            f r z * (deriv (fun s' => k s' (z.1 + (s' - r) * z.2 0) (y r z.1) z.2) r +
              (z.2 0 * dens (fun v => f r (z.1, v)) - massFlux (fun v => f r (z.1, v))) *
                deriv (fun y' => k r z.1 y' z.2) (y r z.1))) +
          z.2 0 * deriv χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) := by
  have hsm : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htm : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hsub : ∀ r ∈ Ioc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1.le, hr.2.trans ht⟩
  obtain ⟨W, hW⟩ := hf.bounded T ⟨hT, le_rfl⟩
  obtain ⟨M, hM, hWM⟩ : ∃ M : ℝ, 0 ≤ M ∧ W ≤ M := ⟨max 0 W, le_max_left _ _, le_max_right _ _⟩
  have hfb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal M := fun r hr =>
    (hW r hr).trans (ENNReal.ofReal_le_ofReal hWM)
  have hCk : 0 ≤ Ck := by
    have h1 := (abs_nonneg _).trans (hkb s hsm 0 0 0).1
    exact nonneg_of_mul_nonneg_left h1 (pow_pos (ang_pos _) 2)
  have hGi : ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) volume := fun r hr =>
    tb_G_integrable hp hM hf.meas hr (hfb r hr) hy.cont hχ hχs hkm fun x y' v => (hkb r hr x y' v).1
  have hGs : ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ (tbShift (r - t₀) z).1 *
      (f r (tbShift (r - t₀) z) * k r (tbShift (r - t₀) z).1 (y r (tbShift (r - t₀) z).1) (tbShift (r - t₀) z).2)) volume ∧
      (∫ z : Phase, χ (tbShift (r - t₀) z).1 *
        (f r (tbShift (r - t₀) z) * k r (tbShift (r - t₀) z).1 (y r (tbShift (r - t₀) z).1) (tbShift (r - t₀) z).2)) =
          ∫ z : Phase, χ z.1 * (f r z * k r z.1 (y r z.1) z.2) := fun r hr =>
    ⟨((tbShift_mp (r - t₀)).integrable_comp_emb (tbShift (r - t₀)).measurableEmbedding).mpr (hGi r hr),
      (tbShift_mp (r - t₀)).integral_comp (tbShift (r - t₀)).measurableEmbedding
        (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2))⟩
  obtain ⟨H, hHm, hH⟩ := tb_H_measurable hT hf.meas hy.cont hχ hkm hkd
  obtain ⟨C, hC, hCb⟩ := tb_H_lintegral hp hM hf.meas hf.nonneg hfb y hχ hχs hCk hkb
  have hHi := tb_shear_integrable (s := s) (t := t) (t₀ := t₀) hHm hC (fun r hr => by
    simp only [hH r (hsub r hr)]; exact hCb r (hsub r hr))
  rw [← (hGs t htm).2, ← (hGs s hsm).2, ← integral_sub (hGs t htm).1 (hGs s hsm).1,
    integral_congr_ae (tb_ae_path hp hT hf hy hχ hkd hs hst ht), intervalIntegral.integral_of_le hst]
  have h1 : ∀ z : Phase, (∫ r in Ioc s t, tbH f y χ k r (tbShift (r - t₀) z)) =
      ∫ r in Ioc s t, H (r, tbShift (r - t₀) z) := fun z =>
    setIntegral_congr_fun measurableSet_Ioc fun r hr => (hH r (hsub r hr) _).symm
  simp only [h1]
  rw [← integral_prod_symm _ hHi, integral_prod _ hHi]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have h2 := (tbShift_mp (r - t₀)).integral_comp (tbShift (r - t₀)).measurableEmbedding (fun z => H (r, z))
  refine h2.trans ?_
  simp only [hH r (hsub r hr)]
  rfl

end GasFollowsEuler
