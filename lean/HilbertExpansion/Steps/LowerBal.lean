-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The Boltzmann equation tested with a product
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Elementary bounds -/

/-- The weight `⟨v⟩` is at least one. -/
private lemma lb_one_le_ang (v : Vec3) : 1 ≤ ang v := by
  first
    | exact one_le_ang v
    | exact ang_ge_one v
    | (unfold ang; exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))
    | (unfold ang; exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num))
    | (unfold ang; exact le_add_of_nonneg_right (by positivity))
    | exact?

private lemma lb_ang_sq {C : ℝ} (hC : 0 ≤ C) (v : Vec3) : C ≤ C * ang v ^ 2 := by
  have h := lb_one_le_ang v
  have h2 : 1 ≤ ang v ^ 2 := by nlinarith only [h]
  exact le_mul_of_one_le_right hC h2

private lemma lb_coord_cont : Continuous (fun v : Vec3 => v 0) := by
  first
    | fun_prop
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    | exact continuous_apply 0

/-- A continuous function with compact support is bounded. -/
private lemma lb_bound {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] {g : X → E}
    (hs : HasCompactSupport g) (hg : Continuous g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨|C|, abs_nonneg C, fun x => ?_⟩
  by_cases h : x ∈ tsupport g
  · exact (hC x h).trans (le_abs_self C)
  · have hz : g x = 0 := by
      by_contra h'
      exact h (subset_tsupport g (Function.mem_support.2 h'))
    rw [hz, norm_zero]
    exact abs_nonneg C

private lemma lb_dir_bound {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ) (w : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖fderiv ℝ ζ q w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := lb_bound (hζs.fderiv (𝕜 := ℝ)) (hζ.continuous_fderiv (by simp))
  refine ⟨C * ‖w‖, mul_nonneg hC0 (norm_nonneg w), fun q => ?_⟩
  exact ((fderiv ℝ ζ q).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hC q) (norm_nonneg w))

/-! ### The derivatives of the test function -/

/-- The function `freeTest`, written with the derivative of `ζ`. -/
private noncomputable def lbG (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ) (t x : ℝ) (v : Vec3) : ℝ :=
  (fderiv ℝ ζ (t, x) ((1, 0) : ℝ × ℝ) + v 0 * fderiv ℝ ζ (t, x) ((0, 1) : ℝ × ℝ)) * ψ v

private lemma lb_deriv_t {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (t x : ℝ) :
    deriv (fun r => ζ (r, x)) t = fderiv ℝ ζ (t, x) ((1, 0) : ℝ × ℝ) := by
  have h1 : HasDerivAt (fun r : ℝ => ((r, x) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h2 : HasFDerivAt ζ (fderiv ℝ ζ (t, x)) ((fun r : ℝ => ((r, x) : ℝ × ℝ)) t) :=
    ((hζ.differentiable (by simp)) (t, x)).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt t h2 h1).deriv

private lemma lb_deriv_x {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (t x : ℝ) :
    deriv (fun x' => ζ (t, x')) x = fderiv ℝ ζ (t, x) ((0, 1) : ℝ × ℝ) := by
  have h1 : HasDerivAt (fun r : ℝ => ((t, r) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have h2 : HasFDerivAt ζ (fderiv ℝ ζ (t, x)) ((fun r : ℝ => ((t, r) : ℝ × ℝ)) x) :=
    ((hζ.differentiable (by simp)) (t, x)).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt x h2 h1).deriv

private lemma lb_free_eq {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (ψ : Vec3 → ℝ) (t : ℝ) (z : Phase) :
    freeTest ζ ψ t z = lbG ζ ψ t z.1 z.2 := by
  unfold freeTest lbG
  rw [lb_deriv_t hζ, lb_deriv_x hζ]

/-- The derivative along a free path. -/
private lemma lb_path {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (t x c : ℝ) :
    HasDerivAt (fun s => ζ (s, x + (s - t) * c)) (fderiv ℝ ζ (t, x) ((1, c) : ℝ × ℝ)) t := by
  have h0 : HasDerivAt (fun s : ℝ => x + (s - t) * c) c t :=
    ((((hasDerivAt_id' t).sub_const t).mul_const c).const_add x).congr_deriv (one_mul c)
  have h1 : HasDerivAt (fun s : ℝ => ((s, x + (s - t) * c) : ℝ × ℝ)) ((1, c) : ℝ × ℝ) t :=
    (hasDerivAt_id' t).prodMk h0
  have hd : HasFDerivAt ζ (fderiv ℝ ζ (t, x)) (t, x) :=
    ((hζ.differentiable (by simp)) (t, x)).hasFDerivAt
  have e : ((t, x + (t - t) * c) : ℝ × ℝ) = (t, x) := by simp
  have h2 : HasFDerivAt ζ (fderiv ℝ ζ (t, x)) ((fun s : ℝ => ((s, x + (s - t) * c) : ℝ × ℝ)) t) := by
    show HasFDerivAt ζ (fderiv ℝ ζ (t, x)) ((t, x + (t - t) * c) : ℝ × ℝ)
    rw [e]
    exact hd
  exact HasFDerivAt.comp_hasDerivAt t h2 h1

private lemma lb_linear (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℝ) :
    L ((1, c) : ℝ × ℝ) = L ((1, 0) : ℝ × ℝ) + c * L ((0, 1) : ℝ × ℝ) := by
  have h : ((1, c) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) + c • ((0, 1) : ℝ × ℝ) :=
    Prod.ext (by simp) (by simp)
  rw [h, map_add, map_smul, smul_eq_mul]

private lemma lb_path_deriv {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (ψ : Vec3 → ℝ) (t x : ℝ) (v : Vec3) :
    deriv (fun s => ζ (s, x + (s - t) * v 0) * ψ v) t = lbG ζ ψ t x v := by
  refine ((lb_path hζ t x (v 0)).mul_const (ψ v)).deriv.trans ?_
  unfold lbG
  rw [lb_linear]

/-- The bounds of the test function and of its derivative. -/
private lemma lb_bounds {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t x : ℝ) (v : Vec3), |ζ (t, x) * ψ v| ≤ C ∧ |lbG ζ ψ t x v| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := lb_bound hζs hζ.continuous
  obtain ⟨B, hB0, hB⟩ := lb_bound hψs hψ.continuous
  obtain ⟨A1, hA10, hA1⟩ := lb_dir_bound hζ hζs ((1, 0) : ℝ × ℝ)
  obtain ⟨A2, hA20, hA2⟩ := lb_dir_bound hζ hζs ((0, 1) : ℝ × ℝ)
  have hs : HasCompactSupport (fun v : Vec3 => v 0 * ψ v) := by
    refine hψs.mono (fun v hv => ?_)
    refine Function.mem_support.2 (fun h => (Function.mem_support.1 hv) ?_)
    show v 0 * ψ v = 0
    rw [h, mul_zero]
  obtain ⟨D, hD0, hD⟩ := lb_bound hs (lb_coord_cont.mul hψ.continuous)
  have p1 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have p2 : 0 ≤ A1 * B := mul_nonneg hA10 hB0
  have p3 : 0 ≤ A2 * D := mul_nonneg hA20 hD0
  refine ⟨A * B + (A1 * B + A2 * D), by linarith only [p1, p2, p3], fun t x v => ⟨?_, ?_⟩⟩
  · have h : ‖ζ (t, x) * ψ v‖ ≤ A * B := by
      rw [norm_mul]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) hA0
    rw [Real.norm_eq_abs] at h
    linarith only [h, p2, p3]
  · have e : lbG ζ ψ t x v = fderiv ℝ ζ (t, x) ((1, 0) : ℝ × ℝ) * ψ v +
        fderiv ℝ ζ (t, x) ((0, 1) : ℝ × ℝ) * (v 0 * ψ v) := by
      unfold lbG
      ring
    have h1 : ‖fderiv ℝ ζ (t, x) ((1, 0) : ℝ × ℝ) * ψ v‖ ≤ A1 * B := by
      rw [norm_mul]
      exact mul_le_mul (hA1 _) (hB _) (norm_nonneg _) hA10
    have h2 : ‖fderiv ℝ ζ (t, x) ((0, 1) : ℝ × ℝ) * (v 0 * ψ v)‖ ≤ A2 * D := by
      rw [norm_mul]
      exact mul_le_mul (hA2 _) (hD v) (norm_nonneg _) hA20
    have h3 : ‖lbG ζ ψ t x v‖ ≤ A1 * B + A2 * D := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [Real.norm_eq_abs] at h3
    linarith only [h3, p1]

private lemma lb_G_cont {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ} (hζ : ContDiff ℝ 1 ζ) (hψ : ContDiff ℝ 1 ψ) (t : ℝ) :
    Continuous (fun z : Phase => lbG ζ ψ t z.1 z.2) := by
  have hd : ∀ w : ℝ × ℝ, Continuous (fun q : ℝ × ℝ => fderiv ℝ ζ q w) := fun w =>
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hq : Continuous (fun z : Phase => ((t, z.1) : ℝ × ℝ)) := continuous_const.prodMk continuous_fst
  have h1 : Continuous (fun z : Phase => fderiv ℝ ζ (t, z.1) ((1, 0) : ℝ × ℝ)) := (hd _).comp hq
  have h2 : Continuous (fun z : Phase => fderiv ℝ ζ (t, z.1) ((0, 1) : ℝ × ℝ)) := (hd _).comp hq
  have h3 : Continuous (fun z : Phase => z.2 0) := lb_coord_cont.comp continuous_snd
  have h4 : Continuous (fun z : Phase => ψ z.2) := hψ.continuous.comp continuous_snd
  exact (h1.add (h3.mul h2)).mul h4

/-! ### The cut-off -/

private lemma lb_bump {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ ∀ x, |x| ≤ R → χ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨(b : ℝ → ℝ), ?_, b.hasCompactSupport, fun x hx => ?_⟩
  · first
      | exact b.contDiff
      | exact b.contDiff (n := 1)
      | exact_mod_cast b.contDiff (n := 1)
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hx

private lemma lb_cutoff {ζ : ℝ × ℝ → ℝ} (hζs : HasCompactSupport ζ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      (∀ t x, χ x * ζ (t, x) = ζ (t, x)) ∧ (∀ t x, deriv χ x * ζ (t, x) = 0) ∧
      ∀ t x (w : ℝ × ℝ), χ x * fderiv ℝ ζ (t, x) w = fderiv ℝ ζ (t, x) w := by
  obtain ⟨C, hC⟩ := hζs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hin : ∀ t x : ℝ, ((t, x) : ℝ × ℝ) ∈ tsupport ζ → |x| ≤ |C| := by
    intro t x h
    have h1 := hC h
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖x‖ ≤ ‖((t, x) : ℝ × ℝ)‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (h1.trans (le_abs_self C))
  have hz : ∀ t x : ℝ, ((t, x) : ℝ × ℝ) ∉ tsupport ζ → ζ (t, x) = 0 := by
    intro t x h
    by_contra h'
    exact h (subset_tsupport ζ (Function.mem_support.2 h'))
  have hz' : ∀ t x : ℝ, ((t, x) : ℝ × ℝ) ∉ tsupport ζ → fderiv ℝ ζ (t, x) = 0 := by
    intro t x h
    by_contra h'
    exact h (support_fderiv_subset ℝ (Function.mem_support.2 h'))
  have hR : 0 < |C| + 1 := by linarith only [abs_nonneg C]
  obtain ⟨χ, hχ, hχs, hone⟩ := lb_bump hR
  refine ⟨χ, hχ, hχs, fun t x => ?_, fun t x => ?_, fun t x w => ?_⟩
  · by_cases h : ((t, x) : ℝ × ℝ) ∈ tsupport ζ
    · rw [hone x (by linarith only [hin t x h]), one_mul]
    · rw [hz t x h, mul_zero]
  · by_cases h : ((t, x) : ℝ × ℝ) ∈ tsupport ζ
    · have ho : IsOpen {y : ℝ | |y| < |C| + 1} := isOpen_lt continuous_abs continuous_const
      have hx : x ∈ {y : ℝ | |y| < |C| + 1} := by
        show |x| < |C| + 1
        linarith only [hin t x h]
      have hn : {y : ℝ | |y| < |C| + 1} ∈ 𝓝 x := ho.mem_nhds hx
      have he : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hn] with y hy
        exact hone y (le_of_lt hy)
      have hd : deriv χ x = 0 := he.deriv_eq.trans (deriv_const x (1 : ℝ))
      rw [hd, zero_mul]
    · rw [hz t x h, mul_zero]
  · by_cases h : ((t, x) : ℝ × ℝ) ∈ tsupport ζ
    · rw [hone x (by linarith only [hin t x h]), one_mul]
    · rw [hz' t x h]
      simp

/-! ### Integrability and slices -/

/-- With a cut-off in `x` the solution is integrable at every time. -/
private lemma lb_cut_integrable {p T x₀ : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Integrable (fun z : Phase => χ z.1 * f r z) volume := by
  have hb : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 ∧ |(0 : ℝ)| ≤ 1 * ang v ^ 2 ∧
      |(0 : ℝ)| ≤ 1 * ang v ^ 2 := by
    intro v
    have h1 := lb_ang_sq zero_le_one v
    have h0 : (0 : ℝ) ≤ 1 * ang v ^ 2 := le_trans zero_le_one h1
    rw [abs_one, abs_zero]
    exact ⟨h1, h0, h0⟩
  have h := (id_test_gen hp hT hf hy (s := 0) (t := T) le_rfl hT le_rfl hχ hχs
    (k := fun _ _ _ _ => (1 : ℝ)) (kt := fun _ _ _ _ => (0 : ℝ)) (ky := fun _ _ _ _ => (0 : ℝ))
    measurable_const (fun _ _ _ _ _ => contDiffAt_const) (fun _ _ _ _ _ => deriv_const _ _)
    (fun _ _ _ _ _ => deriv_const _ _) (Ck := 1) (fun _ _ _ _ v => hb v)).1 r hr
  refine h.congr (ae_of_all _ fun z => ?_)
  show χ z.1 * (f r z * 1) = χ z.1 * f r z
  ring

private lemma lb_slice {g : Phase → ℝ} (hg : Integrable g volume) :
    (∫ z : Phase, g z) = ∫ x : ℝ, ∫ v : Vec3, g (x, v) := by
  have h := MeasureTheory.integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) g hg
  exact h

/-- The integral of the collision term, as an iterated integral. -/
private lemma lb_coll {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase → ℝ} {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hQ : Integrable (fun q : ℝ × Phase =>
      Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) :
    (∫ q : ℝ × Phase, Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2)
      ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) =
      ∫ t in (0 : ℝ)..T, ∫ x : ℝ, ζ (t, x) * ∫ v, Q (fun w => f t (x, w)) v * ψ v := by
  rw [intervalIntegral.integral_of_le hT]
  refine (MeasureTheory.integral_prod _ hQ).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hQ.prod_right_ae] with t ht
  refine (lb_slice ht).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (∫ v : Vec3, Q (fun w => f t (x, w)) v * (ζ (t, x) * ψ v)) =
    ζ (t, x) * ∫ v : Vec3, Q (fun w => f t (x, w)) v * ψ v
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show Q (fun w => f t (x, w)) v * (ζ (t, x) * ψ v) = ζ (t, x) * (Q (fun w => f t (x, w)) v * ψ v)
  ring

/-- The balance over the product space, with the cut-off removed. -/
private lemma lb_raw {p T x₀ : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T) f y)
    {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (h1 : ∀ t x, χ x * ζ (t, x) = ζ (t, x)) (h2 : ∀ t x, deriv χ x * ζ (t, x) = 0)
    (h3 : ∀ t x v, χ x * lbG ζ ψ t x v = lbG ζ ψ t x v) :
    Integrable (fun q : ℝ × Phase =>
      Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) ∧
    Integrable (fun q : ℝ × Phase => f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) ∧
    (∫ z : Phase, f T z * (ζ (T, z.1) * ψ z.2)) - (∫ z : Phase, f 0 z * (ζ (0, z.1) * ψ z.2)) =
      (∫ q : ℝ × Phase, Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2)
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) +
      ∫ q : ℝ × Phase, f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) := by
  obtain ⟨C, hC0, hC⟩ := lb_bounds hζ hζs hψ hψs
  have hkm : Measurable (fun q : (ℝ × ℝ) × Phase => ζ (q.1.1, q.2.1) * ψ q.2.2) := by
    have m1 : Measurable (fun q : (ℝ × ℝ) × Phase => ((q.1.1, q.2.1) : ℝ × ℝ)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have m2 : Measurable (fun q : (ℝ × ℝ) × Phase => q.2.2) := measurable_snd.comp measurable_snd
    exact (hζ.continuous.measurable.comp m1).mul (hψ.continuous.measurable.comp m2)
  have hkd : ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (v : Vec3),
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => ζ (q.1, q.2.1) * ψ v) (t, x, y') := by
    intro t _ x y' v
    have c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have c2 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => ζ (q.1, q.2.1)) := hζ.comp c1
    exact (c2.mul contDiff_const).contDiffAt
  have hkt : ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (v : Vec3),
      deriv (fun s => ζ (s, x + (s - t) * v 0) * ψ v) t = lbG ζ ψ t x v :=
    fun t _ x _ v => lb_path_deriv hζ ψ t x v
  have hky : ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (v : Vec3),
      deriv (fun _ : ℝ => ζ (t, x) * ψ v) y' = 0 :=
    fun t _ x y' v => deriv_const y' _
  have hkb : ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (v : Vec3), |ζ (t, x) * ψ v| ≤ C * ang v ^ 2 ∧
      |lbG ζ ψ t x v| ≤ C * ang v ^ 2 ∧ |(0 : ℝ)| ≤ C * ang v ^ 2 := by
    intro t _ x y' v
    have ha := lb_ang_sq hC0 v
    refine ⟨(hC t x v).1.trans ha, (hC t x v).2.trans ha, ?_⟩
    rw [abs_zero]
    exact hC0.trans ha
  obtain ⟨-, hQ, hF, -, hE⟩ := id_test_gen hp hT hf hy (s := 0) (t := T) le_rfl hT le_rfl hχ hχs
    (k := fun t x _ v => ζ (t, x) * ψ v) (kt := fun t x _ v => lbG ζ ψ t x v)
    (ky := fun _ _ _ _ => (0 : ℝ)) hkm hkd hkt hky (Ck := C) hkb
  have e1 : ∀ (r : ℝ) (z : Phase), χ z.1 * (f r z * (ζ (r, z.1) * ψ z.2)) =
      f r z * (ζ (r, z.1) * ψ z.2) := by
    intro r z
    linear_combination (f r z * ψ z.2) * h1 r z.1
  have e2 : ∀ q : ℝ × Phase,
      χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2)) =
      Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2) := by
    intro q
    linear_combination (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * ψ q.2.2) * h1 q.1 q.2.1
  have e3 : ∀ q : ℝ × Phase,
      χ q.2.1 * (f q.1 q.2 * (lbG ζ ψ q.1 q.2.1 q.2.2 + ecV f q.1 q.2 * 0)) =
      f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2 := by
    intro q
    linear_combination (f q.1 q.2) * h3 q.1 q.2.1 q.2.2
  have e4 : ∀ q : ℝ × Phase,
      q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * (ζ (q.1, q.2.1) * ψ q.2.2)) = 0 := by
    intro q
    linear_combination (q.2.2 0 * f q.1 q.2 * ψ q.2.2) * h2 q.1 q.2.1
  have hQ' : Integrable (fun q : ℝ × Phase =>
      Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) :=
    hQ.congr (ae_of_all _ fun q => e2 q)
  have hF' : Integrable (fun q : ℝ × Phase => f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) :=
    hF.congr (ae_of_all _ fun q => e3 q)
  refine ⟨hQ', hF', ?_⟩
  have i1 : ∀ r : ℝ, (∫ z : Phase, χ z.1 * (f r z * (ζ (r, z.1) * ψ z.2))) =
      ∫ z : Phase, f r z * (ζ (r, z.1) * ψ z.2) :=
    fun r => integral_congr_ae (ae_of_all _ fun z => e1 r z)
  have i2 : (∫ q : ℝ × Phase,
      χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) =
      ∫ q : ℝ × Phase, Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2)
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) :=
    integral_congr_ae (ae_of_all _ fun q => e2 q)
  have i3 : (∫ q : ℝ × Phase,
      χ q.2.1 * (f q.1 q.2 * (lbG ζ ψ q.1 q.2.1 q.2.2 + ecV f q.1 q.2 * 0))
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) =
      ∫ q : ℝ × Phase, f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) :=
    integral_congr_ae (ae_of_all _ fun q => e3 q)
  have i4 : (∫ q : ℝ × Phase,
      q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) = 0 := by
    calc (∫ q : ℝ × Phase,
        q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
          ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)))
        = ∫ _q : ℝ × Phase, (0 : ℝ)
          ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) :=
          integral_congr_ae (ae_of_all _ fun q => e4 q)
      _ = 0 := by simp
  have hE' : (∫ z : Phase, χ z.1 * (f T z * (ζ (T, z.1) * ψ z.2))) -
      (∫ z : Phase, χ z.1 * (f 0 z * (ζ (0, z.1) * ψ z.2))) =
      (∫ q : ℝ × Phase,
        χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
          ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) +
      (∫ q : ℝ × Phase,
        χ q.2.1 * (f q.1 q.2 * (lbG ζ ψ q.1 q.2.1 q.2.2 + ecV f q.1 q.2 * 0))
          ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) +
      ∫ q : ℝ × Phase,
        q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * (ζ (q.1, q.2.1) * ψ q.2.2))
          ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase)) := hE
  rw [i1 T, i1 0, i2, i3, i4, add_zero] at hE'
  exact hE'

/-- The Boltzmann equation tested with `ζ(t, x) ψ(v)`, with the terms at both ends of the time interval. -/
theorem lower_balance {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    (∀ t ∈ Icc 0 T, Integrable (fun z : Phase => f t z * freeTest ζ ψ t z)) ∧
    IntervalIntegrable (fun t => ∫ z : Phase, f t z * freeTest ζ ψ t z) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, ∫ z : Phase, f t z * freeTest ζ ψ t z) +
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, ζ (t, x) * ∫ v, Q (fun w => f t (x, w)) v * ψ v) =
      (∫ z : Phase, f T z * (ζ (T, z.1) * ψ z.2)) -
        (∫ z : Phase, f 0 z * (ζ (0, z.1) * ψ z.2)) := by
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT hf
  obtain ⟨χ, hχ, hχs, h1, h2, h3⟩ := lb_cutoff hζs
  have h4 : ∀ t x v, χ x * lbG ζ ψ t x v = lbG ζ ψ t x v := by
    intro t x v
    unfold lbG
    linear_combination (ψ v) * h3 t x ((1, 0) : ℝ × ℝ) + (v 0 * ψ v) * h3 t x ((0, 1) : ℝ × ℝ)
  obtain ⟨hQ, hF, hE⟩ := lb_raw hp hT hf hy hζ hζs hψ hψs hχ hχs h1 h2 h4
  have hfree : ∀ t : ℝ, (fun z : Phase => f t z * freeTest ζ ψ t z) =
      fun z : Phase => f t z * lbG ζ ψ t z.1 z.2 := by
    intro t
    funext z
    rw [lb_free_eq hζ]
  have hinner : (fun t : ℝ => ∫ z : Phase, f t z * freeTest ζ ψ t z) =
      fun t : ℝ => ∫ z : Phase, f t z * lbG ζ ψ t z.1 z.2 := by
    funext t
    exact congrArg (fun g : Phase → ℝ => ∫ z : Phase, g z) (hfree t)
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [hfree t]
    obtain ⟨C, hC0, hC⟩ := lb_bounds hζ hζs hψ hψs
    have hi := lb_cut_integrable hp hT hf hy hχ hχs ht
    have e : ∀ z : Phase, (χ z.1 * f t z) * lbG ζ ψ t z.1 z.2 = f t z * lbG ζ ψ t z.1 z.2 := by
      intro z
      linear_combination (f t z) * h4 t z.1 z.2
    have hm : AEStronglyMeasurable (fun z : Phase => (χ z.1 * f t z) * lbG ζ ψ t z.1 z.2) volume :=
      hi.aestronglyMeasurable.mul (lb_G_cont hζ hψ t).aestronglyMeasurable
    have hj : Integrable (fun z : Phase => (χ z.1 * f t z) * lbG ζ ψ t z.1 z.2) volume := by
      refine Integrable.mono' (hi.norm.const_mul C) hm (ae_of_all _ fun z => ?_)
      show ‖(χ z.1 * f t z) * lbG ζ ψ t z.1 z.2‖ ≤ C * ‖χ z.1 * f t z‖
      have hb : ‖lbG ζ ψ t z.1 z.2‖ ≤ C := by
        rw [Real.norm_eq_abs]
        exact (hC t z.1 z.2).2
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    exact hj.congr (ae_of_all _ fun z => e z)
  · rw [hinner]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hF.integral_prod_left
  · have j1 : (∫ q : ℝ × Phase, f q.1 q.2 * lbG ζ ψ q.1 q.2.1 q.2.2
        ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Phase))) =
        ∫ t in (0 : ℝ)..T, ∫ z : Phase, f t z * freeTest ζ ψ t z := by
      rw [hinner, intervalIntegral.integral_of_le hT]
      exact MeasureTheory.integral_prod _ hF
    have j2 := lb_coll hT hQ
    rw [j1, j2] at hE
    rw [hE]
    exact add_comm _ _

end HilbertExpansion
