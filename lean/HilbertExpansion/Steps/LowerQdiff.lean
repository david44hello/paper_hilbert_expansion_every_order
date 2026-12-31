-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The tested collision term is Lipschitz near a Maxwellian
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Real numbers and abstract integrals -/

private lemma lqd_split {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |a * b - c * d| ≤ |a - c| * b + c * |b - d| := by
  have e : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  have h1 : |(a - c) * b| = |a - c| * b := by rw [abs_mul, abs_of_nonneg hb]
  have h2 : |c * (b - d)| = c * |b - d| := by rw [abs_mul, abs_of_nonneg hc]
  calc |a * b - c * d| = |(a - c) * b + c * (b - d)| := by rw [e]
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * b + c * |b - d| := by rw [h1, h2]

private lemma lqd_le_sq {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 2 := by
  nlinarith only [hx, sq_nonneg (x - 1)]

private lemma lqd_final {c G H D A : ℝ} (hc : 0 ≤ c) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hA : 1 ≤ A) (hH : H ≤ A) :
    c * ((G + H) * D) ≤ (c * A + 1) * (1 + G) * D := by
  have h1 : G + H ≤ A * (1 + G) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hA) hG, hH]
  have h2 : c * ((G + H) * D) ≤ c * (A * (1 + G) * D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hD) hc
  have h3 : 0 ≤ (1 + G) * D := mul_nonneg (add_nonneg zero_le_one hG) hD
  nlinarith only [h2, h3]

/-- The weight times the difference is integrable. -/
private lemma lqd_diff_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {a g h : α → ℝ}
    (ha : ∀ v, 0 ≤ a v) (ig : Integrable (fun v => a v * g v) μ)
    (ih : Integrable (fun v => a v * h v) μ) :
    Integrable (fun v => a v * |g v - h v|) μ := by
  refine (ig.sub ih).abs.congr (Eventually.of_forall fun v => ?_)
  show |a v * g v - a v * h v| = a v * |g v - h v|
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha v)]

private lemma lqd_moment_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {a k : α → ℝ}
    (ha : ∀ v, 1 ≤ a v) (hk : ∀ v, 0 ≤ k v) (i1 : Integrable (fun v => a v * k v) μ)
    (i2 : Integrable (fun v => a v ^ 2 * k v) μ) :
    (∫ v, a v * k v ∂μ) ≤ ∫ v, a v ^ 2 * k v ∂μ := by
  refine integral_mono i1 i2 fun v => ?_
  show a v * k v ≤ a v ^ 2 * k v
  exact mul_le_mul_of_nonneg_right (lqd_le_sq (ha v)) (hk v)

private lemma lqd_pair_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {a k : α → ℝ} {K : α × α → ℝ} {c : ℝ} (hk : ∀ v, 0 ≤ k v)
    (ik : Integrable (fun v => a v * k v) μ) (km : AEStronglyMeasurable k μ)
    (hK : Measurable K) (hKb : ∀ z, |K z| ≤ c * (a z.1 * a z.2)) :
    Integrable (fun z : α × α => K z * (k z.1 * k z.2)) (μ.prod μ) := by
  have hd : Integrable (fun z : α × α => c * ((a z.1 * k z.1) * (a z.2 * k z.2))) (μ.prod μ) :=
    (ik.mul_prod ik).const_mul c
  have hm : AEStronglyMeasurable (fun z : α × α => K z * (k z.1 * k z.2)) (μ.prod μ) :=
    hK.aestronglyMeasurable.mul (km.comp_fst.mul km.comp_snd)
  refine hd.mono' hm (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ k z.1 * k z.2 := mul_nonneg (hk _) (hk _)
  calc ‖K z * (k z.1 * k z.2)‖ = |K z| * (k z.1 * k z.2) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    _ ≤ c * (a z.1 * a z.2) * (k z.1 * k z.2) := mul_le_mul_of_nonneg_right (hKb z) h0
    _ = c * ((a z.1 * k z.1) * (a z.2 * k z.2)) := by ring

private lemma lqd_fubini {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {k : α → ℝ} {K : α × α → ℝ}
    (hi : Integrable (fun z : α × α => K z * (k z.1 * k z.2)) (μ.prod μ)) :
    (∫ v, ∫ w, K (v, w) * (k v * k w) ∂μ ∂μ) = ∫ z, K z * (k z.1 * k z.2) ∂(μ.prod μ) :=
  (integral_prod (fun z : α × α => K z * (k z.1 * k z.2)) hi).symm

/-- The difference of two quadratic integrals with a kernel of the size `a(v) a(w)`. -/
private lemma lqd_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {a g h : α → ℝ} {K : α × α → ℝ} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ v, 1 ≤ a v)
    (hg : ∀ v, 0 ≤ g v) (hh : ∀ v, 0 ≤ h v)
    (ig1 : Integrable (fun v => a v * g v) μ) (ig2 : Integrable (fun v => a v ^ 2 * g v) μ)
    (ih1 : Integrable (fun v => a v * h v) μ) (ih2 : Integrable (fun v => a v ^ 2 * h v) μ)
    (gm : AEStronglyMeasurable g μ) (hm : AEStronglyMeasurable h μ)
    (hK : Measurable K) (hKb : ∀ z, |K z| ≤ c * (a z.1 * a z.2)) :
    |(∫ v, ∫ w, K (v, w) * (g v * g w) ∂μ ∂μ) - (∫ v, ∫ w, K (v, w) * (h v * h w) ∂μ ∂μ)| ≤
      c * (((∫ v, a v ^ 2 * g v ∂μ) + (∫ v, a v ^ 2 * h v ∂μ)) *
        ∫ v, a v ^ 2 * |g v - h v| ∂μ) := by
  have ha0 : ∀ v, 0 ≤ a v := fun v => zero_le_one.trans (ha v)
  have d1 : Integrable (fun v => a v * |g v - h v|) μ := lqd_diff_int ha0 ig1 ih1
  have d2 : Integrable (fun v => a v ^ 2 * |g v - h v|) μ :=
    lqd_diff_int (a := fun v => a v ^ 2) (fun v => sq_nonneg (a v)) ig2 ih2
  have Pg := lqd_pair_int hg ig1 gm hK hKb
  have Ph := lqd_pair_int hh ih1 hm hK hKb
  have i1 : Integrable (fun z : α × α => (a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2))
      (μ.prod μ) := d1.mul_prod ig1
  have i2 : Integrable (fun z : α × α => (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|))
      (μ.prod μ) := ih1.mul_prod d1
  have p1 : (∫ z : α × α, (a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2) ∂(μ.prod μ)) =
      (∫ v, a v * |g v - h v| ∂μ) * ∫ v, a v * g v ∂μ :=
    integral_prod_mul (fun v => a v * |g v - h v|) (fun v => a v * g v)
  have p2 : (∫ z : α × α, (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|) ∂(μ.prod μ)) =
      (∫ v, a v * h v ∂μ) * ∫ v, a v * |g v - h v| ∂μ :=
    integral_prod_mul (fun v => a v * h v) (fun v => a v * |g v - h v|)
  have hs : (∫ z : α × α, (K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)) ∂(μ.prod μ)) =
      (∫ z : α × α, K z * (g z.1 * g z.2) ∂(μ.prod μ)) -
        ∫ z : α × α, K z * (h z.1 * h z.2) ∂(μ.prod μ) := integral_sub Pg Ph
  have hdom : Integrable (fun z : α × α => c * ((a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2) +
      (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|))) (μ.prod μ) := (i1.add i2).const_mul c
  have hpt : ∀ z : α × α, |K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)| ≤
      c * ((a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2) +
        (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|)) := by
    intro z
    have h0 : |g z.1 * g z.2 - h z.1 * h z.2| ≤
        |g z.1 - h z.1| * g z.2 + h z.1 * |g z.2 - h z.2| := lqd_split (hg z.2) (hh z.1)
    calc |K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)|
        = |K z| * |g z.1 * g z.2 - h z.1 * h z.2| := by rw [← mul_sub, abs_mul]
      _ ≤ c * (a z.1 * a z.2) * (|g z.1 - h z.1| * g z.2 + h z.1 * |g z.2 - h z.2|) :=
          mul_le_mul (hKb z) h0 (abs_nonneg _)
            (mul_nonneg hc (mul_nonneg (ha0 _) (ha0 _)))
      _ = c * ((a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2) +
            (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|)) := by ring
  have hbig : |∫ z : α × α, (K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)) ∂(μ.prod μ)| ≤
      c * ((∫ v, a v * |g v - h v| ∂μ) * (∫ v, a v * g v ∂μ) +
        (∫ v, a v * h v ∂μ) * ∫ v, a v * |g v - h v| ∂μ) := by
    calc |∫ z : α × α, (K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)) ∂(μ.prod μ)|
        ≤ ∫ z : α × α, |K z * (g z.1 * g z.2) - K z * (h z.1 * h z.2)| ∂(μ.prod μ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : α × α, c * ((a z.1 * |g z.1 - h z.1|) * (a z.2 * g z.2) +
            (a z.1 * h z.1) * (a z.2 * |g z.2 - h z.2|)) ∂(μ.prod μ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hdom
            (Eventually.of_forall hpt)
      _ = c * ((∫ v, a v * |g v - h v| ∂μ) * (∫ v, a v * g v ∂μ) +
            (∫ v, a v * h v ∂μ) * ∫ v, a v * |g v - h v| ∂μ) := by
          rw [integral_const_mul, integral_add i1 i2, p1, p2]
  have mg := lqd_moment_mono ha hg ig1 ig2
  have mh := lqd_moment_mono ha hh ih1 ih2
  have md : (∫ v, a v * |g v - h v| ∂μ) ≤ ∫ v, a v ^ 2 * |g v - h v| ∂μ :=
    lqd_moment_mono (k := fun v => |g v - h v|) ha (fun v => abs_nonneg _) d1 d2
  have nd : 0 ≤ ∫ v, a v * |g v - h v| ∂μ :=
    integral_nonneg fun v => mul_nonneg (ha0 v) (abs_nonneg _)
  have ng : 0 ≤ ∫ v, a v ^ 2 * g v ∂μ :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg (a v)) (hg v)
  have nh : 0 ≤ ∫ v, a v ^ 2 * h v ∂μ :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg (a v)) (hh v)
  rw [lqd_fubini Pg, lqd_fubini Ph, ← hs]
  refine hbig.trans (mul_le_mul_of_nonneg_left ?_ hc)
  calc (∫ v, a v * |g v - h v| ∂μ) * (∫ v, a v * g v ∂μ) +
        (∫ v, a v * h v ∂μ) * (∫ v, a v * |g v - h v| ∂μ)
      = ((∫ v, a v * g v ∂μ) + (∫ v, a v * h v ∂μ)) * ∫ v, a v * |g v - h v| ∂μ := by ring
    _ ≤ ((∫ v, a v ^ 2 * g v ∂μ) + (∫ v, a v ^ 2 * h v ∂μ)) *
          ∫ v, a v ^ 2 * |g v - h v| ∂μ :=
        mul_le_mul (add_le_add mg mh) md nd (add_nonneg ng nh)

/-! ### The facts that depend on the definitions -/

private lemma lqd_ang (v : Vec3) : 1 ≤ ang v := by
  first
    | exact one_le_ang v
    | (unfold ang; exact Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg ‖v‖]))
    | (unfold ang; linarith only [norm_nonneg v])
    | (unfold ang; exact Real.one_le_rpow (by nlinarith only [sq_nonneg ‖v‖]) (by norm_num))

private lemma lqd_ang_meas : Measurable (fun v : Vec3 => ang v) := by
  first
    | exact measurable_ang
    | (unfold ang; fun_prop)

private lemma lqd_nonneg {g : Vec3 → ℝ} (hg : VelFin g) (v : Vec3) : 0 ≤ g v := by
  first
    | exact hg.nonneg v
    | exact hg.1 v
    | exact hg.2.1 v
    | exact hg.2.2 v

private lemma lqd_meas {g : Vec3 → ℝ} (hg : VelFin g) : Measurable g := by
  first
    | exact hg.measurable
    | exact hg.meas
    | exact hg.1
    | exact hg.2.1

/-- The second moment of a gas with a finite norm is finite. -/
private lemma lqd_int2 {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v : Vec3 => ang v ^ 2 * g v) := by
  first
    | exact velFin_int hg
        (by first
          | fun_prop
          | exact lqd_ang_meas.pow_const 2
          | exact (lqd_ang_meas.pow_const 2).aestronglyMeasurable
          | (unfold ang angR; fun_prop))
        (C := 1) (by first | exact zero_le_one | exact zero_lt_one)
        (fun v => by
          show |ang v ^ 2| ≤ 1 * ang v ^ 2
          rw [one_mul, abs_of_nonneg (sq_nonneg (ang v))])

private lemma lqd_int1 {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v : Vec3 => ang v * g v) := by
  have hm : AEStronglyMeasurable (fun v : Vec3 => ang v * g v) volume :=
    (lqd_ang_meas.mul (lqd_meas hg)).aestronglyMeasurable
  refine (lqd_int2 hg).mono' hm (Eventually.of_forall fun v => ?_)
  have h0 : 0 ≤ ang v * g v := mul_nonneg (zero_le_one.trans (lqd_ang v)) (lqd_nonneg hg v)
  calc ‖ang v * g v‖ = ang v * g v := by rw [Real.norm_eq_abs, abs_of_nonneg h0]
    _ ≤ ang v ^ 2 * g v :=
      mul_le_mul_of_nonneg_right (lqd_le_sq (lqd_ang v)) (lqd_nonneg hg v)

set_option maxHeartbeats 1000000 in
/-- A Maxwellian with parameters in a box has a finite norm. -/
private lemma lqd_gas_fin {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) :
    VelFin S.gas := velFin_gas (hm.trans_le hS.1) (hm.trans_le hS.2.2.2.1)

/-- The entropy of a Maxwellian relative to itself is zero. -/
private lemma lqd_self {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) :
    velEnt S.gas S.gas = 0 := by
  have h0 : ∀ v, 0 ≤ S.gas v := lqd_nonneg (lqd_gas_fin hm hS)
  have h1 : ∀ a : ℝ, 0 ≤ a → relDensity a a = 0 := by
    intro a ha
    by_cases hne : a = 0
    · first
        | (simp [relDensity, hne]; done)
    · first
        | (simp [relDensity, hne]; done)
        | (unfold relDensity; rw [div_self hne]; simp; done)
  have h2 : ∀ v, relDensity (S.gas v) (S.gas v) = 0 := fun v => h1 _ (h0 v)
  first
    | (unfold velEnt; simp only [h2, integral_zero]; done)
    | (simp [velEnt, h2]; done)

private lemma lqd_wInt (g k : Vec3 → ℝ) :
    (∫ v, ang v ^ 2 * |g v - k v|) = wInt 2 (fun v => g v - k v) := by
  first
    | rfl
    | (unfold wInt; rfl)
    | (simp [wInt]; done)
    | (simp [wInt, Real.norm_eq_abs, mul_comm]; done)

/-! ### The change of variables `(v, w, σ) ↦ (v', w', σ')` -/

/-- The velocities before and after the collision. -/
private noncomputable def lqdT (t : (Vec3 × Vec3) × Sphere2) :
    (Vec3 × Vec3) × (Vec3 × Vec3) :=
  (t.1, (vPost t.1.1 t.1.2 t.2.1, wPost t.1.1 t.1.2 t.2.1))

/-- The measure `dσ dw dv`. -/
private noncomputable abbrev lqdM : Measure ((Vec3 × Vec3) × Sphere2) :=
  ((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb

private lemma lqdT_meas : Measurable lqdT := by
  first
    | have h1 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => t.1.1 := measurable_fst.fst
      have h2 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => t.1.2 := measurable_fst.snd
      have h3 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => t.2.1 :=
        measurable_subtype_coe.comp measurable_snd
      have h4 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => (1 / 2 : ℝ) • (t.1.1 + t.1.2) :=
        (h1.add h2).const_smul (1 / 2 : ℝ)
      have h5 : Measurable fun t : (Vec3 × Vec3) × Sphere2 =>
          (‖t.1.1 - t.1.2‖ / 2) • t.2.1 := ((h1.sub h2).norm.div_const 2).smul h3
      exact measurable_fst.prodMk ((h4.add h5).prodMk (h4.sub h5))
    | have h : Continuous lqdT := by
        unfold lqdT vPost wPost
        fun_prop
      exact h.measurable

/-- Polar coordinates for the integral of a function that is not negative. -/
private lemma lqd_polar : ∃ ν : Measure (Ioi (0 : ℝ)), SFinite ν ∧
    ∀ F : Vec3 → ℝ≥0∞, Measurable F →
      (∫⁻ z, F z) = ∫⁻ q : Sphere2 × Ioi (0 : ℝ), F (q.2.1 • q.1.1)
        ∂((volume : Measure Vec3).toSphere.prod ν) := by
  first
    | haveI : Nontrivial Vec3 := by
        first
          | infer_instance
          | exact Module.nontrivial_of_finrank_pos (R := ℝ)
              (by rw [finrank_euclideanSpace_fin]; norm_num)
      refine ⟨Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1), inferInstance, fun F hF => ?_⟩
      have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Vec3)
      have hs : Measurable (fun q : Sphere2 × Ioi (0 : ℝ) => q.2.1 • q.1.1) :=
        (measurable_subtype_coe.comp measurable_snd).smul
          (measurable_subtype_coe.comp measurable_fst)
      have hm : Measurable (fun q : Sphere2 × Ioi (0 : ℝ) => F (q.2.1 • q.1.1)) := hF.comp hs
      have h1 := hmp.lintegral_comp hm
      refine Eq.trans ?_ h1
      have h0 : (∫⁻ z, F z) = ∫⁻ x : ({0}ᶜ : Set Vec3), F x.1
          ∂((volume : Measure Vec3).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton (0 : Vec3)).compl F,
          restrict_compl_singleton]
      refine h0.trans (lintegral_congr fun x => ?_)
      have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 fun h => x.2 h
      have e : (homeomorphUnitSphereProd Vec3 x).2.1 • (homeomorphUnitSphereProd Vec3 x).1.1 =
          x.1 := by
        first
          | rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
              smul_smul, mul_inv_cancel₀ hx, one_smul]
          | (show ‖x.1‖ • (‖x.1‖⁻¹ • x.1) = x.1
             rw [smul_smul, mul_inv_cancel₀ hx, one_smul])
          | (simp [smul_smul, hx]; done)
      exact congrArg F e.symm

/-- The integral over `z` and `σ` does not change if `z` and `|z| σ` are exchanged. -/
private lemma lqd_sphere_swap {Φ : Vec3 × Vec3 → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ z : Vec3, ∫⁻ σ : Sphere2, Φ (z, ‖z‖ • σ.1) ∂sphereProb) =
      ∫⁻ z : Vec3, ∫⁻ σ : Sphere2, Φ (‖z‖ • σ.1, z) ∂sphereProb := by
  obtain ⟨ν, hν, hpol⟩ := lqd_polar
  first
    | obtain ⟨S, hS⟩ : ∃ S : Measure Sphere2, S = (volume : Measure Vec3).toSphere := ⟨_, rfl⟩
      haveI : IsFiniteMeasure S := by rw [hS]; infer_instance
      rw [← hS] at hpol
      obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, sphereProb = c • S := ⟨(S univ)⁻¹, by rw [hS]; rfl⟩
      have h3 : ∀ q : Sphere2 × Ioi (0 : ℝ), ‖q.2.1 • q.1.1‖ = q.2.1 := by
        intro q
        have hq : (0 : ℝ) < q.2.1 := q.2.2
        have hq1 : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq, hq1, mul_one]
      have key : ∀ Ψ : Vec3 × Vec3 → ℝ≥0∞, Measurable Ψ →
          (∫⁻ z : Vec3, ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂sphereProb) =
            c * ∫⁻ r : Ioi (0 : ℝ), ∫⁻ s : Sphere2, ∫⁻ σ : Sphere2,
              Ψ (r.1 • s.1, r.1 • σ.1) ∂S ∂S ∂ν := by
        intro Ψ hΨ
        have a1 : Measurable fun p : Vec3 × Sphere2 => (p.1, ‖p.1‖ • p.2.1) :=
          measurable_fst.prodMk
            (measurable_fst.norm.smul (measurable_subtype_coe.comp measurable_snd))
        have a2 : Measurable fun p : Vec3 × Sphere2 => Ψ (p.1, ‖p.1‖ • p.2.1) := hΨ.comp a1
        have hm : Measurable fun z : Vec3 => ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂S :=
          a2.lintegral_prod_right'
        have b0 : Measurable fun p : (Sphere2 × Ioi (0 : ℝ)) × Sphere2 => p.1.2.1 :=
          measurable_subtype_coe.comp measurable_fst.snd
        have b1 : Measurable fun p : (Sphere2 × Ioi (0 : ℝ)) × Sphere2 =>
            (p.1.2.1 • p.1.1.1, p.1.2.1 • p.2.1) :=
          (b0.smul (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
            (b0.smul (measurable_subtype_coe.comp measurable_snd))
        have b2 : Measurable fun p : (Sphere2 × Ioi (0 : ℝ)) × Sphere2 =>
            Ψ (p.1.2.1 • p.1.1.1, p.1.2.1 • p.2.1) := hΨ.comp b1
        have h4 : Measurable fun q : Sphere2 × Ioi (0 : ℝ) =>
            ∫⁻ σ : Sphere2, Ψ (q.2.1 • q.1.1, q.2.1 • σ.1) ∂S := b2.lintegral_prod_right'
        have h1 : ∀ z : Vec3, (∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂sphereProb) =
            c * ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂S := by
          intro z
          rw [hc]
          first
            | exact lintegral_smul_measure _ _
            | (rw [lintegral_smul_measure]; rfl)
            | (simp [lintegral_smul_measure]; done)
        calc (∫⁻ z : Vec3, ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂sphereProb)
            = ∫⁻ z : Vec3, c * ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂S := lintegral_congr h1
          _ = c * ∫⁻ z : Vec3, ∫⁻ σ : Sphere2, Ψ (z, ‖z‖ • σ.1) ∂S := lintegral_const_mul c hm
          _ = c * ∫⁻ q : Sphere2 × Ioi (0 : ℝ), ∫⁻ σ : Sphere2,
                Ψ (q.2.1 • q.1.1, ‖q.2.1 • q.1.1‖ • σ.1) ∂S ∂(S.prod ν) :=
              congrArg (fun x => c * x) (hpol _ hm)
          _ = c * ∫⁻ q : Sphere2 × Ioi (0 : ℝ), ∫⁻ σ : Sphere2,
                Ψ (q.2.1 • q.1.1, q.2.1 • σ.1) ∂S ∂(S.prod ν) := by
              refine congrArg (fun x => c * x)
                (lintegral_congr fun q => lintegral_congr fun σ => ?_)
              show Ψ (q.2.1 • q.1.1, ‖q.2.1 • q.1.1‖ • σ.1) = Ψ (q.2.1 • q.1.1, q.2.1 • σ.1)
              rw [h3 q]
          _ = c * ∫⁻ r : Ioi (0 : ℝ), ∫⁻ s : Sphere2, ∫⁻ σ : Sphere2,
                Ψ (r.1 • s.1, r.1 • σ.1) ∂S ∂S ∂ν :=
              congrArg (fun x => c * x)
                (by first
                  | exact lintegral_prod_symm' _ h4
                  | exact lintegral_prod_symm _ h4.aemeasurable)
      have e1 := key Φ hΦ
      have e2 := key (fun p => Φ (p.2, p.1)) (hΦ.comp (measurable_snd.prodMk measurable_fst))
      refine e1.trans (Eq.trans ?_ e2.symm)
      refine congrArg (fun x => c * x) (lintegral_congr fun r => ?_)
      have d1 : Measurable fun p : Sphere2 × Sphere2 => (r.1 • p.1.1, r.1 • p.2.1) :=
        ((measurable_subtype_coe.comp measurable_fst).const_smul r.1).prodMk
          ((measurable_subtype_coe.comp measurable_snd).const_smul r.1)
      have d2 : Measurable fun p : Sphere2 × Sphere2 => Φ (r.1 • p.1.1, r.1 • p.2.1) :=
        hΦ.comp d1
      exact lintegral_lintegral_swap (f := fun s σ : Sphere2 => Φ (r.1 • s.1, r.1 • σ.1))
        d2.aemeasurable

/-- The variables `c = (v + w) / 2` and `z = v - w`. -/
private lemma lqd_centre {H : Vec3 × Vec3 → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, H (v, w)) =
      ∫⁻ c : Vec3, ∫⁻ z : Vec3, H (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) := by
  first
    | have a1 : Measurable fun p : Vec3 × Vec3 => H (p.1, p.1 - p.2) :=
        hH.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
      have a2 : Measurable fun p : Vec3 × Vec3 =>
          H (p.2 + (1 / 2 : ℝ) • p.1, p.2 - (1 / 2 : ℝ) • p.1) :=
        hH.comp ((measurable_snd.add (measurable_fst.const_smul (1 / 2 : ℝ))).prodMk
          (measurable_snd.sub (measurable_fst.const_smul (1 / 2 : ℝ))))
      have a3 : ∀ v : Vec3, Measurable fun w : Vec3 => H (v, w) := fun v =>
        hH.comp (measurable_const.prodMk measurable_id)
      calc (∫⁻ v : Vec3, ∫⁻ w : Vec3, H (v, w))
          = ∫⁻ v : Vec3, ∫⁻ z : Vec3, H (v, v - z) := by
            refine lintegral_congr fun v => ?_
            first
              | exact ((measurePreserving_sub_left (volume : Measure Vec3) v).lintegral_comp
                  (a3 v)).symm
              | exact (lintegral_sub_left_eq_self (fun w => H (v, w)) v).symm
        _ = ∫⁻ z : Vec3, ∫⁻ v : Vec3, H (v, v - z) :=
            lintegral_lintegral_swap (f := fun v z : Vec3 => H (v, v - z)) a1.aemeasurable
        _ = ∫⁻ z : Vec3, ∫⁻ c : Vec3, H (c + (1 / 2 : ℝ) • z, c + (1 / 2 : ℝ) • z - z) :=
            lintegral_congr fun z =>
              (lintegral_add_right_eq_self (fun v => H (v, v - z)) ((1 / 2 : ℝ) • z)).symm
        _ = ∫⁻ z : Vec3, ∫⁻ c : Vec3, H (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) := by
            refine lintegral_congr fun z => lintegral_congr fun c => ?_
            have e : c + (1 / 2 : ℝ) • z - z = c - (1 / 2 : ℝ) • z := by module
            exact congrArg (fun y => H (c + (1 / 2 : ℝ) • z, y)) e
        _ = ∫⁻ c : Vec3, ∫⁻ z : Vec3, H (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) :=
            lintegral_lintegral_swap
              (f := fun z c : Vec3 => H (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z))
              a2.aemeasurable

private lemma lqdT_centre (c z : Vec3) (σ : Sphere2) :
    lqdT ((c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z), σ) =
      ((c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z),
        (c + (1 / 2 : ℝ) • (‖z‖ • σ.1), c - (1 / 2 : ℝ) • (‖z‖ • σ.1))) := by
  first
    | have e1 : c + (1 / 2 : ℝ) • z - (c - (1 / 2 : ℝ) • z) = z := by module
      have e2 : (1 / 2 : ℝ) • (c + (1 / 2 : ℝ) • z + (c - (1 / 2 : ℝ) • z)) = c := by module
      have e3 : (‖z‖ / 2) • σ.1 = (1 / 2 : ℝ) • (‖z‖ • σ.1) := by
        rw [smul_smul]
        congr 1
        ring
      have p1 : vPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) σ.1 =
          c + (1 / 2 : ℝ) • (‖z‖ • σ.1) := by
        unfold vPost
        rw [e1, e2, e3]
      have p2 : wPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) σ.1 =
          c - (1 / 2 : ℝ) • (‖z‖ • σ.1) := by
        unfold wPost
        rw [e1, e2, e3]
      show ((c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z),
        (vPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) σ.1,
          wPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) σ.1)) = _
      rw [p1, p2]

private lemma lqd_red {G : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ t, G (lqdT t) ∂lqdM) = ∫⁻ c : Vec3, ∫⁻ z : Vec3, ∫⁻ σ : Sphere2,
      G ((c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z),
        (c + (1 / 2 : ℝ) • (‖z‖ • σ.1), c - (1 / 2 : ℝ) • (‖z‖ • σ.1))) ∂sphereProb := by
  first
    | have hm : Measurable fun t : (Vec3 × Vec3) × Sphere2 => G (lqdT t) := hG.comp lqdT_meas
      have hH : Measurable fun p : Vec3 × Vec3 =>
          ∫⁻ σ : Sphere2, G (lqdT (p, σ)) ∂sphereProb := hm.lintegral_prod_right'
      have h1 : (∫⁻ t, G (lqdT t) ∂lqdM) = ∫⁻ p : Vec3 × Vec3, ∫⁻ σ : Sphere2,
          G (lqdT (p, σ)) ∂sphereProb ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
        lintegral_prod _ hm.aemeasurable
      have h2 : (∫⁻ p : Vec3 × Vec3, ∫⁻ σ : Sphere2,
          G (lqdT (p, σ)) ∂sphereProb ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) =
          ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, G (lqdT ((v, w), σ)) ∂sphereProb :=
        lintegral_prod _ hH.aemeasurable
      refine h1.trans (h2.trans ((lqd_centre hH).trans ?_))
      exact lintegral_congr fun c => lintegral_congr fun z => lintegral_congr fun σ =>
        congrArg G (lqdT_centre c z σ)

private lemma lqd_coll_lint {G : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ t, G (lqdT t) ∂lqdM) = ∫⁻ t, G (lqdT t).swap ∂lqdM := by
  first
    | have h1 := lqd_red hG
      have h2 := lqd_red (G := fun x => G x.swap) (hG.comp measurable_swap)
      refine h1.trans (Eq.trans ?_ h2.symm)
      refine lintegral_congr fun c => ?_
      have k1 : Measurable fun q : Vec3 × Vec3 => (1 / 2 : ℝ) • q.1 :=
        measurable_fst.const_smul (1 / 2 : ℝ)
      have k2 : Measurable fun q : Vec3 × Vec3 => (1 / 2 : ℝ) • q.2 :=
        measurable_snd.const_smul (1 / 2 : ℝ)
      have k3 : Measurable fun q : Vec3 × Vec3 =>
          ((c + (1 / 2 : ℝ) • q.1, c - (1 / 2 : ℝ) • q.1),
            (c + (1 / 2 : ℝ) • q.2, c - (1 / 2 : ℝ) • q.2)) :=
        ((measurable_const.add k1).prodMk (measurable_const.sub k1)).prodMk
          ((measurable_const.add k2).prodMk (measurable_const.sub k2))
      have hΦ : Measurable fun q : Vec3 × Vec3 =>
          G ((c + (1 / 2 : ℝ) • q.1, c - (1 / 2 : ℝ) • q.1),
            (c + (1 / 2 : ℝ) • q.2, c - (1 / 2 : ℝ) • q.2)) := hG.comp k3
      exact lqd_sphere_swap hΦ

/-- The collision measure is invariant if the velocities before and after are exchanged. -/
private lemma lqd_map_swap : (lqdM.map lqdT).map Prod.swap = lqdM.map lqdT := by
  first
    | refine Measure.ext fun s hs => ?_
      have hi : Measurable (s.indicator (1 : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ≥0∞)) :=
        measurable_one.indicator hs
      have hi2 : Measurable fun x : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          s.indicator (1 : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ≥0∞) x.swap := hi.comp measurable_swap
      have c1 := lintegral_indicator_one (μ := (lqdM.map lqdT).map Prod.swap) hs
      have c2 := lintegral_map (μ := lqdM.map lqdT) hi measurable_swap
      have c3 := lintegral_map (μ := lqdM) hi2 lqdT_meas
      have c4 := lintegral_map (μ := lqdM) hi lqdT_meas
      have c5 := lintegral_indicator_one (μ := lqdM.map lqdT) hs
      exact c1.symm.trans (c2.trans (c3.trans ((lqd_coll_lint hi).symm.trans (c4.symm.trans c5))))

private lemma lqd_inv {F : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ} (hF : Measurable F) :
    (∫ t, F (lqdT t) ∂lqdM) = (∫ t, F (lqdT t).swap ∂lqdM) ∧
      (Integrable (fun t => F (lqdT t)) lqdM → Integrable (fun t => F (lqdT t).swap) lqdM) := by
  have hl := lqd_map_swap
  first
    | have hF2 : Measurable fun x : (Vec3 × Vec3) × (Vec3 × Vec3) => F x.swap :=
        hF.comp measurable_swap
      have mT : AEMeasurable lqdT lqdM := lqdT_meas.aemeasurable
      have mS : AEMeasurable (Prod.swap : (Vec3 × Vec3) × (Vec3 × Vec3) → _) (lqdM.map lqdT) :=
        measurable_swap.aemeasurable
      constructor
      · have c1 : (∫ x, F x ∂(lqdM.map lqdT)) = ∫ t, F (lqdT t) ∂lqdM :=
          integral_map mT hF.aestronglyMeasurable
        have c2 : (∫ x, F x ∂((lqdM.map lqdT).map Prod.swap)) =
            ∫ x, F x.swap ∂(lqdM.map lqdT) := integral_map mS hF.aestronglyMeasurable
        have c3 : (∫ x, F x.swap ∂(lqdM.map lqdT)) = ∫ t, F (lqdT t).swap ∂lqdM :=
          integral_map mT hF2.aestronglyMeasurable
        rw [hl] at c2
        exact c1.symm.trans (c2.trans c3)
      · intro h
        have h1 : Integrable F (lqdM.map lqdT) :=
          (integrable_map_measure hF.aestronglyMeasurable mT).2 h
        have h2 : Integrable F ((lqdM.map lqdT).map Prod.swap) := by
          rw [hl]
          exact h1
        have h3 : Integrable (fun x => F x.swap) (lqdM.map lqdT) :=
          (integrable_map_measure hF.aestronglyMeasurable mS).1 h2
        exact (integrable_map_measure hF2.aestronglyMeasurable mT).1 h3

/-! ### The weak form -/

private lemma lqd_post_norm (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1 - wPost v w σ.1‖ = ‖v - w‖ := by
  first
    | have h0 : ∀ a b : Vec3, a + b - (a - b) = b + b := by
        intro a b
        abel
      have e : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by
        unfold vPost wPost
        rw [h0, ← add_smul, add_halves]
      have h1 : ‖σ.1‖ = 1 := mem_sphere_zero_iff_norm.1 σ.2
      rw [e, norm_smul, norm_norm, h1, mul_one]

private lemma lqd_rel (v w : Vec3) : ‖v - w‖ ≤ 2 * (ang v * ang w) := by
  have hn : ∀ u : Vec3, ‖u‖ ≤ ang u := by
    intro u
    first
      | exact norm_le_ang u
      | (unfold ang angR; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
  have h1 := norm_sub_le v w
  have h2 := mul_nonneg (sub_nonneg.2 (lqd_ang v)) (zero_le_one.trans (lqd_ang w))
  have h3 := mul_nonneg (sub_nonneg.2 (lqd_ang w)) (zero_le_one.trans (lqd_ang v))
  nlinarith only [h1, h2, h3, hn v, hn w]

private lemma lqd_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f φ : α → ℝ} {b : ℝ}
    (hf : Integrable f μ) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ b) :
    Integrable (fun x => f x * φ x) μ := by
  refine (hf.abs.const_mul b).mono' (hf.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  show ‖f x * φ x‖ ≤ b * |f x|
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_comm |f x| |φ x|).le.trans (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (f x)))

private lemma lqd_fub3 {E : (Vec3 × Vec3) × Sphere2 → ℝ} (hE : Integrable E lqdM) :
    Integrable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, E ((v, w), σ) ∂sphereProb) ∧
      (∫ v : Vec3, ∫ w : Vec3, ∫ σ : Sphere2, E ((v, w), σ) ∂sphereProb) = ∫ t, E t ∂lqdM := by
  first
    | have h1 : Integrable (fun p : Vec3 × Vec3 => ∫ σ : Sphere2, E (p, σ) ∂sphereProb)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) := hE.integral_prod_left
      exact ⟨h1.integral_prod_left, ((integral_prod E hE).trans (integral_prod _ h1)).symm⟩

private lemma lqd_const (c : ℝ) : (∫ _σ : Sphere2, c ∂sphereProb) = c := by
  first
    | rw [integral_const, probReal_univ, one_smul]
    | (simp; done)

private lemma lqd_Q_split (g ψ : Vec3 → ℝ) (v : Vec3) :
    Q g v * ψ v =
      (∫ w : Vec3, ∫ σ : Sphere2,
        ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) * ψ v ∂sphereProb) -
      ∫ w : Vec3, ∫ _σ : Sphere2, ‖v - w‖ * (g v * g w) * ψ v ∂sphereProb := by
  first
    | have h1 : Qplus g g v * ψ v = ∫ w : Vec3, ∫ σ : Sphere2,
          ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) * ψ v ∂sphereProb := by
        unfold Qplus
        refine (integral_mul_const _ _).symm.trans
          (integral_congr_ae (Eventually.of_forall fun w => ?_))
        exact (integral_mul_const _ _).symm
      have h2 : g v * nu g v * ψ v = ∫ w : Vec3, ∫ _σ : Sphere2,
          ‖v - w‖ * (g v * g w) * ψ v ∂sphereProb := by
        have h3 : (∫ w : Vec3, (g v * ψ v) * (‖v - w‖ * g w)) = (g v * ψ v) * nu g v :=
          integral_const_mul _ _
        have h4 : (∫ w : Vec3, (g v * ψ v) * (‖v - w‖ * g w)) = ∫ w : Vec3, ∫ _σ : Sphere2,
            ‖v - w‖ * (g v * g w) * ψ v ∂sphereProb := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          show (g v * ψ v) * (‖v - w‖ * g w) =
            ∫ _σ : Sphere2, ‖v - w‖ * (g v * g w) * ψ v ∂sphereProb
          rw [lqd_const]
          ring
        rw [← h4, h3]
        ring
      rw [← h1, ← h2]
      unfold Q
      ring

/-- The weak form for a function that is measurable and has a finite first moment. -/
private lemma lqd_weak_aux {g ψ : Vec3 → ℝ} {b : ℝ} (gm : Measurable g) (g0 : ∀ v, 0 ≤ g v)
    (i1 : Integrable (fun v : Vec3 => ang v * g v)) (ψm : Measurable ψ) (hb : ∀ v, |ψ v| ≤ b) :
    (∫ v, Q g v * ψ v) = ∫ v : Vec3, ∫ w : Vec3,
      (∫ σ : Sphere2, ‖v - w‖ * (ψ (vPost v w σ.1) - ψ v) ∂sphereProb) * (g v * g w) := by
  first
    | have hA0 : Integrable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * (g p.1 * g p.2))
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
        lqd_pair_int (a := ang) (K := fun p : Vec3 × Vec3 => ‖p.1 - p.2‖) (c := 2) g0 i1
          gm.aestronglyMeasurable (measurable_fst.sub measurable_snd).norm (fun p => by
            show |‖p.1 - p.2‖| ≤ 2 * (ang p.1 * ang p.2)
            rw [abs_of_nonneg (norm_nonneg _)]
            exact lqd_rel p.1 p.2)
      have hA : Integrable (fun t : (Vec3 × Vec3) × Sphere2 =>
          ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2)) lqdM := hA0.comp_fst sphereProb
      have F0m : Measurable fun x : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          ‖x.1.1 - x.1.2‖ * (g x.1.1 * g x.1.2) :=
        (measurable_fst.fst.sub measurable_fst.snd).norm.mul
          ((gm.comp measurable_fst.fst).mul (gm.comp measurable_fst.snd))
      have F1m : Measurable fun x : (Vec3 × Vec3) × (Vec3 × Vec3) =>
          ‖x.1.1 - x.1.2‖ * (g x.1.1 * g x.1.2) * ψ x.2.1 :=
        F0m.mul (ψm.comp measurable_snd.fst)
      have hB : Integrable (fun t : (Vec3 × Vec3) × Sphere2 => ‖t.1.1 - t.1.2‖ *
          (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1))) lqdM := by
        refine ((lqd_inv F0m).2 hA).congr (Eventually.of_forall fun t => ?_)
        show ‖vPost t.1.1 t.1.2 t.2.1 - wPost t.1.1 t.1.2 t.2.1‖ *
            (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1)) =
          ‖t.1.1 - t.1.2‖ * (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1))
        rw [lqd_post_norm]
      have m1 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => ψ t.1.1 :=
        ψm.comp measurable_fst.fst
      have m2 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => ψ (vPost t.1.1 t.1.2 t.2.1) :=
        ψm.comp (measurable_fst.comp (measurable_snd.comp lqdT_meas))
      have hE1 : Integrable (fun t : (Vec3 × Vec3) × Sphere2 => ‖t.1.1 - t.1.2‖ *
          (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1)) * ψ t.1.1) lqdM :=
        lqd_bdd hB m1 fun t => hb _
      have hE2 : Integrable (fun t : (Vec3 × Vec3) × Sphere2 =>
          ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2) * ψ t.1.1) lqdM := lqd_bdd hA m1 fun t => hb _
      have hE3 : Integrable (fun t : (Vec3 × Vec3) × Sphere2 =>
          ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2) * ψ (vPost t.1.1 t.1.2 t.2.1)) lqdM :=
        lqd_bdd hA m2 fun t => hb _
      have hE4 : Integrable (fun t : (Vec3 × Vec3) × Sphere2 =>
          ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2) * ψ (vPost t.1.1 t.1.2 t.2.1) -
            ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2) * ψ t.1.1) lqdM := hE3.sub hE2
      have hsw : (∫ t : (Vec3 × Vec3) × Sphere2, ‖t.1.1 - t.1.2‖ *
          (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1)) * ψ t.1.1 ∂lqdM) =
          ∫ t : (Vec3 × Vec3) × Sphere2,
            ‖t.1.1 - t.1.2‖ * (g t.1.1 * g t.1.2) * ψ (vPost t.1.1 t.1.2 t.2.1) ∂lqdM := by
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) (lqd_inv F1m).1.symm
        show ‖t.1.1 - t.1.2‖ *
            (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1)) * ψ t.1.1 =
          ‖vPost t.1.1 t.1.2 t.2.1 - wPost t.1.1 t.1.2 t.2.1‖ *
            (g (vPost t.1.1 t.1.2 t.2.1) * g (wPost t.1.1 t.1.2 t.2.1)) * ψ t.1.1
        rw [lqd_post_norm]
      have s1 : (∫ v, Q g v * ψ v) =
          (∫ v : Vec3, ∫ w : Vec3, ∫ σ : Sphere2,
            ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) * ψ v ∂sphereProb) -
          ∫ v : Vec3, ∫ w : Vec3, ∫ _σ : Sphere2,
            ‖v - w‖ * (g v * g w) * ψ v ∂sphereProb := by
        refine Eq.trans ?_ (integral_sub (lqd_fub3 hE1).1 (lqd_fub3 hE2).1)
        exact integral_congr_ae (Eventually.of_forall fun v => lqd_Q_split g ψ v)
      have s2 := congrArg₂ (fun x y : ℝ => x - y) ((lqd_fub3 hE1).2.trans hsw) (lqd_fub3 hE2).2
      have s3 := (integral_sub hE3 hE2).symm.trans (lqd_fub3 hE4).2.symm
      refine s1.trans (s2.trans (s3.trans ?_))
      refine integral_congr_ae (Eventually.of_forall fun v =>
        integral_congr_ae (Eventually.of_forall fun w => ?_))
      show (∫ σ : Sphere2, (‖v - w‖ * (g v * g w) * ψ (vPost v w σ.1) -
          ‖v - w‖ * (g v * g w) * ψ v) ∂sphereProb) =
        (∫ σ : Sphere2, ‖v - w‖ * (ψ (vPost v w σ.1) - ψ v) ∂sphereProb) * (g v * g w)
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      show ‖v - w‖ * (g v * g w) * ψ (vPost v w σ.1) - ‖v - w‖ * (g v * g w) * ψ v =
        ‖v - w‖ * (ψ (vPost v w σ.1) - ψ v) * (g v * g w)
      ring

private lemma lqd_ker_meas {ψ : Vec3 → ℝ} (ψm : Measurable ψ) :
    Measurable fun z : Vec3 × Vec3 =>
      ∫ σ : Sphere2, ‖z.1 - z.2‖ * (ψ (vPost z.1 z.2 σ.1) - ψ z.1) ∂sphereProb := by
  first
    | have m2 : Measurable fun t : (Vec3 × Vec3) × Sphere2 => ψ (vPost t.1.1 t.1.2 t.2.1) :=
        ψm.comp (measurable_fst.comp (measurable_snd.comp lqdT_meas))
      have m3 : Measurable fun t : (Vec3 × Vec3) × Sphere2 =>
          ‖t.1.1 - t.1.2‖ * (ψ (vPost t.1.1 t.1.2 t.2.1) - ψ t.1.1) :=
        (measurable_fst.fst.sub measurable_fst.snd).norm.mul
          (m2.sub (ψm.comp measurable_fst.fst))
      exact (m3.stronglyMeasurable.integral_prod_right' (ν := sphereProb)).measurable

private lemma lqd_ker_bound {ψ : Vec3 → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ v, |ψ v| ≤ b)
    (v w : Vec3) :
    |∫ σ : Sphere2, ‖v - w‖ * (ψ (vPost v w σ.1) - ψ v) ∂sphereProb| ≤
      4 * b * (ang v * ang w) := by
  first
    | have h : ‖∫ σ : Sphere2, ‖v - w‖ * (ψ (vPost v w σ.1) - ψ v) ∂sphereProb‖ ≤
          (‖v - w‖ * (2 * b)) * sphereProb.real univ := by
        refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun σ => ?_)
        rw [norm_mul, norm_norm, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 := abs_le.1 (hb (vPost v w σ.1))
        have h2 := abs_le.1 (hb v)
        exact abs_le.2 ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      have h3 := mul_le_mul_of_nonneg_right (lqd_rel v w) (mul_nonneg zero_le_two hb0)
      exact h.trans (h3.trans (le_of_eq (by ring)))

/-- The weak form of the collision term. The kernel is
`K(v, w) = ∫ |v - w| (ψ(v') - ψ(v)) dσ`. -/
private lemma lqd_weak : ∃ C ≥ (0 : ℝ), ∀ (ψ : Vec3 → ℝ) (b : ℝ), Continuous ψ → 0 ≤ b →
    (∀ v, |ψ v| ≤ b) → ∃ K : Vec3 × Vec3 → ℝ, Measurable K ∧
      (∀ z, |K z| ≤ C * b * (ang z.1 * ang z.2)) ∧
      ∀ g : Vec3 → ℝ, VelFin g →
        (∫ v, Q g v * ψ v) = ∫ v, ∫ w, K (v, w) * (g v * g w) := by
  refine ⟨4, by norm_num, fun ψ b hψ hb0 hb => ?_⟩
  exact ⟨fun z => ∫ σ : Sphere2, ‖z.1 - z.2‖ * (ψ (vPost z.1 z.2 σ.1) - ψ z.1) ∂sphereProb,
    lqd_ker_meas hψ.measurable, fun z => lqd_ker_bound hb0 hb z.1 z.2,
    fun g hg => lqd_weak_aux (lqd_meas hg) (lqd_nonneg hg) (lqd_int1 hg) hψ.measurable hb⟩

/-! ### The theorem from these facts -/

private lemma lqd_gas_moment {m B : ℝ} (hm : 0 < m) :
    ∃ A ≥ (1 : ℝ), ∀ S : State, S.InBox m B → (∫ v, ang v ^ 2 * S.gas v) ≤ A := by
  obtain ⟨A, hA, h⟩ := GasFollowsEuler.moment_le (B := B) hm
  refine ⟨A, hA, fun S hS => ?_⟩
  have h1 := (h S hS S.gas (lqd_gas_fin hm hS)).2.1
  rw [lqd_self hm hS, add_zero, mul_one] at h1
  exact h1

/-- The tested collision term is Lipschitz continuous near a Maxwellian with parameters in a box. -/
theorem lower_Q_difference {m B : ℝ} (hm : 0 < m)
    {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ L ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      |(∫ v, Q g v * ψ v) - (∫ v, Q S.gas v * ψ v)| ≤
        L * (1 + (∫ v, ang v ^ 2 * g v)) * wInt 2 (fun v => g v - S.gas v) := by
  obtain ⟨C, hC, hw⟩ := lqd_weak
  obtain ⟨b, hb⟩ := hψs.exists_bound_of_continuous hψ.continuous
  have hb0 : 0 ≤ b := (norm_nonneg (ψ 0)).trans (hb 0)
  have hb1 : ∀ v, |ψ v| ≤ b := fun v => (Real.norm_eq_abs (ψ v)).symm.le.trans (hb v)
  obtain ⟨K, hK, hKb, hKw⟩ := hw ψ b hψ.continuous hb0 hb1
  obtain ⟨A, hA, hmom⟩ := lqd_gas_moment (B := B) hm
  have hc : 0 ≤ C * b := mul_nonneg hC hb0
  have hcA : 0 ≤ C * b * A := mul_nonneg hc (zero_le_one.trans hA)
  refine ⟨C * b * A + 1, by linarith only [hcA], fun S hS g hg => ?_⟩
  have hG : VelFin S.gas := lqd_gas_fin hm hS
  have key := lqd_kernel (μ := (volume : Measure Vec3)) (a := fun v : Vec3 => ang v)
    (g := g) (h := S.gas) (K := K) hc lqd_ang (lqd_nonneg hg) (lqd_nonneg hG)
    (lqd_int1 hg) (lqd_int2 hg) (lqd_int1 hG) (lqd_int2 hG)
    (lqd_meas hg).aestronglyMeasurable (lqd_meas hG).aestronglyMeasurable hK hKb
  have ng : 0 ≤ ∫ v, ang v ^ 2 * g v :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg (ang v)) (lqd_nonneg hg v)
  have nd : 0 ≤ ∫ v, ang v ^ 2 * |g v - S.gas v| :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg (ang v)) (abs_nonneg _)
  rw [hKw g hg, hKw S.gas hG, ← lqd_wInt g S.gas]
  exact key.trans (lqd_final hc ng nd hA (hmom S hS))

end HilbertExpansion
