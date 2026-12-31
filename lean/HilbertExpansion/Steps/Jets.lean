-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Series

import Mathlib.Tactic

import Mathlib.Analysis.Complex.TaylorSeries

import Mathlib.Analysis.Complex.Liouville

import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Taylor's formula with a remainder from Cauchy's estimate
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The derivatives on the real axis -/

private lemma jt_diff {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (j : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv j f) (Metric.ball 0 r) := by
  induction j with
  | zero => rwa [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball

private lemma jt_mem {r x : ℝ} (hx : |x| < r) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx

private lemma jt_real {f : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) (j : ℕ) : ∀ x : ℝ, |x| < r → iteratedDeriv j f (x : ℂ) = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j with
  | zero => intro x hx; rw [iteratedDeriv_zero, iteratedDeriv_zero]; exact hg x hx
  | succ j ih =>
    intro x hx
    have h1 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact ((jt_diff hf j).differentiableAt (Metric.isOpen_ball.mem_nhds (jt_mem hx))).hasDerivAt
    have hev : ∀ᶠ y : ℝ in 𝓝 x, |y| < r := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    have h2 : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) f x).re x := by
      refine h1.real_of_complex.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      rw [ih y hy, Complex.ofReal_re]
    have h3 : HasDerivAt (fun y : ℝ => ((iteratedDeriv j g y : ℝ) : ℂ)) (iteratedDeriv (j + 1) f x) x := by
      refine h1.comp_ofReal.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      rw [ih y hy]
    have h4 := h3.unique h2.ofReal_comp
    have h5 : iteratedDeriv (j + 1) g x = (iteratedDeriv (j + 1) f x).re := by rw [iteratedDeriv_succ]; exact h2.deriv
    rw [h5]; exact h4

private lemma jt_coef {f : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) (j : ℕ) : iteratedDeriv j f 0 = ((iteratedDeriv j g 0 : ℝ) : ℂ) := by
  have h := jt_real hf hg j 0 (by rw [abs_zero]; exact hr)
  rwa [Complex.ofReal_zero] at h

private lemma jt_cauchy {f : ℂ → ℂ} {g : ℝ → ℝ} {r B : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hB : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) : |coef j g| * ρ ^ j ≤ B := by
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball hρr
  have h1 : DiffContOnCl ℂ f (Metric.ball 0 ρ) := (hf.mono hsub).diffContOnCl_ball le_rfl
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ h1 (fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz)))
  rw [jt_coef (hρ.trans hρr) hf hg j, Complex.norm_real, Real.norm_eq_abs] at h2
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hp : 0 < ρ ^ j := pow_pos hρ j
  unfold coef
  rw [abs_div, abs_of_pos hj, div_mul_eq_mul_div, div_le_iff₀ hj]
  rw [le_div_iff₀ hp] at h2
  linarith only [h2]

private lemma jt_coef_le {f : ℂ → ℂ} {g : ℝ → ℝ} {r B : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hB : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) (j : ℕ) : |coef j g| ≤ B / r ^ j := by
  rw [le_div_iff₀ (pow_pos hr j)]
  have hc : ContinuousWithinAt (fun ρ : ℝ => |coef j g| * ρ ^ j) (Iio r) r := by fun_prop
  haveI : (𝓝[<] r).NeBot := inferInstance
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
  exact jt_cauchy hf hB hg j hρ.1 hρ.2

private lemma jt_sum {f : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) {x : ℝ} (hx : |x| < r) : HasSum (fun j => x ^ j * coef j g) (g x) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (jt_mem hx)
  rw [hg x hx] at h
  have e : (fun j : ℕ => ((j.factorial : ℂ))⁻¹ • ((x : ℂ) - 0) ^ j • iteratedDeriv j f 0) = fun j => ((x ^ j * coef j g : ℝ) : ℂ) := by
    funext j
    rw [jt_coef hr hf hg j, sub_zero, smul_eq_mul, smul_eq_mul]
    unfold coef
    push_cast
    ring
  rw [e] at h
  exact Complex.hasSum_ofReal.1 h

private lemma jt_near {f : ℂ → ℂ} {g : ℝ → ℝ} {r B : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hB : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hg : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ r / 2) :
    |g x - ∑ j ∈ Finset.range n, x ^ j * coef j g| ≤ 2 * B * (x / r) ^ n := by
  have hxr : |x| < r := by rw [abs_of_nonneg hx0]; linarith only [hx, hr]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_ball_self hr))
  obtain ⟨s, hs⟩ : ∃ s, s = x / r := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hx0 hr.le
  have hs2 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ hr]; linarith only [hx]
  have h1 := (hasSum_nat_add_iff' n).2 (jt_sum hr hf hg hxr)
  have h2 : HasSum (fun j : ℕ => B * s ^ n * s ^ j) (B * s ^ n * (1 - s)⁻¹) :=
    (hasSum_geometric_of_lt_one hs0 (by linarith only [hs2])).mul_left _
  have h3 : ∀ j : ℕ, ‖x ^ (j + n) * coef (j + n) g‖ ≤ B * s ^ n * s ^ j := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
    calc x ^ (j + n) * |coef (j + n) g| ≤ x ^ (j + n) * (B / r ^ (j + n)) := mul_le_mul_of_nonneg_left (jt_coef_le hr hf hB hg _) (pow_nonneg hx0 _)
      _ = B * s ^ n * s ^ j := by rw [hs, div_pow, div_pow, pow_add, pow_add]; field_simp
  have h4 := h1.norm_le_of_bounded h2 h3
  rw [Real.norm_eq_abs] at h4
  rw [← hs]
  refine h4.trans ?_
  have h5 : (1 - s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith only [hs2]) (by norm_num)]; linarith only [hs2]
  calc B * s ^ n * (1 - s)⁻¹ ≤ B * s ^ n * 2 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hB0 (pow_nonneg hs0 n))
    _ = 2 * B * s ^ n := by ring

private lemma jt_far {g : ℝ → ℝ} {r B : ℝ} (hr : 0 < r) (hB0 : 0 ≤ B) (hc : ∀ j, |coef j g| ≤ B / r ^ j) (n : ℕ) {x : ℝ} (hx : r / 2 ≤ x) (hgx : |g x| ≤ B) :
    |g x - ∑ j ∈ Finset.range n, x ^ j * coef j g| ≤ (n + 2) * 2 ^ n * B * (x / r) ^ n := by
  have hx0 : 0 ≤ x := by linarith only [hx, hr]
  obtain ⟨s, hs⟩ : ∃ s, s = x / r := ⟨_, rfl⟩
  have hs2 : 1 / 2 ≤ s := by rw [hs, le_div_iff₀ hr]; linarith only [hx]
  have hs0 : 0 ≤ s := by linarith only [hs2]
  have h1 : ∀ j ≤ n, s ^ j ≤ 2 ^ n * s ^ n := by
    intro j hj
    have h2 : 1 ≤ 2 * s := by linarith only [hs2]
    calc s ^ j ≤ 2 ^ j * s ^ j := le_mul_of_one_le_left (pow_nonneg hs0 j) (one_le_pow₀ (by norm_num))
      _ = (2 * s) ^ j := (mul_pow _ _ _).symm
      _ ≤ (2 * s) ^ n := pow_le_pow_right₀ h2 hj
      _ = 2 ^ n * s ^ n := mul_pow _ _ _
  have h3 : ∀ j ∈ Finset.range n, |x ^ j * coef j g| ≤ 2 ^ n * B * s ^ n := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
    calc x ^ j * |coef j g| ≤ x ^ j * (B / r ^ j) := mul_le_mul_of_nonneg_left (hc j) (pow_nonneg hx0 _)
      _ = B * s ^ j := by rw [hs, div_pow]; ring
      _ ≤ B * (2 ^ n * s ^ n) := mul_le_mul_of_nonneg_left (h1 j (Finset.mem_range.1 hj).le) hB0
      _ = _ := by ring
  have h4 : |∑ j ∈ Finset.range n, x ^ j * coef j g| ≤ n * (2 ^ n * B * s ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h3).trans (le_of_eq ?_))
    rw [Finset.card_range, nsmul_eq_mul]
  have h5 : |g x| ≤ 2 ^ n * B * s ^ n := by
    have h6 := h1 0 (Nat.zero_le n)
    rw [pow_zero] at h6
    calc |g x| ≤ B * 1 := by rw [mul_one]; exact hgx
      _ ≤ B * (2 ^ n * s ^ n) := mul_le_mul_of_nonneg_left h6 hB0
      _ = _ := by ring
  have h7 : 0 ≤ 2 ^ n * B * s ^ n := by positivity
  rw [← hs]
  calc _ ≤ |g x| + |∑ j ∈ Finset.range n, x ^ j * coef j g| := abs_sub _ _
    _ ≤ 2 ^ n * B * s ^ n + n * (2 ^ n * B * s ^ n) := add_le_add h5 h4
    _ ≤ (n + 2) * 2 ^ n * B * s ^ n := by linarith only [h7]

/-- Let `g` be the restriction to the reals of a function that is holomorphic on the disc of the radius `r` and bounded by `B` there. Then its Taylor coefficients are at most `B / r^j`,
and for every `x` with `0 ≤ x`, `|g x| ≤ B`, also for the ones outside of the disc, the remainder of the order `n` is at most `C_n B (x/r)^n`. -/
theorem jet_bound (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (r B : ℝ), 0 < r → ∀ (f : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ f (Metric.ball 0 r) → (∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B) →
    (∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) →
      (∀ j, |coef j g| ≤ B / r ^ j) ∧ ∀ x : ℝ, 0 ≤ x → |g x| ≤ B → |g x - ∑ j ∈ Finset.range n, x ^ j * coef j g| ≤ C * B * (x / r) ^ n := by
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : (2 : ℝ) ≤ (n + 2) * 2 ^ n := by nlinarith only [h2n, hn0]
  refine ⟨(n + 2) * 2 ^ n, by linarith only [hC], ?_⟩
  intro r B hr f g hf hB hg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Metric.mem_ball_self hr))
  refine ⟨fun j => jt_coef_le hr hf hB hg j, fun x hx hgx => ?_⟩
  rcases le_total x (r / 2) with h | h
  · refine (jt_near hr hf hB hg n hx h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB0) (pow_nonneg (div_nonneg hx hr.le) n)
  · exact jt_far hr hB0 (fun j => jt_coef_le hr hf hB hg j) n h hgx

/-- The Taylor coefficients of a family of such functions can be differentiated in the parameter. -/
theorem coef_deriv (j : ℕ) {r : ℝ} (hr : 0 < r) {I : Set ℝ} {t : ℝ} (hI : I ∈ 𝓝 t) (f f' : ℝ → ℂ → ℂ) (g g' : ℝ → ℝ → ℝ)
    (hf : ∀ s ∈ I, DifferentiableOn ℂ (f s) (Metric.ball 0 r)) (hf' : DifferentiableOn ℂ (f' t) (Metric.ball 0 r))
    (hd : ∀ s ∈ I, ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt (fun s => f s z) (f' s z) s) (hc : ContinuousOn (Function.uncurry f') (I ×ˢ Metric.ball (0 : ℂ) r))
    (hg : ∀ s ∈ I, ∀ x : ℝ, |x| < r → f s (x : ℂ) = (g s x : ℂ)) (hg' : ∀ x : ℝ, |x| < r → f' t (x : ℂ) = (g' t x : ℂ)) :
    HasDerivAt (fun s => coef j (g s)) (coef j (g' t)) t := by
  obtain ⟨d, hd0, hdI⟩ := Metric.mem_nhds_iff.1 hI
  have htI : t ∈ I := mem_of_mem_nhds hI
  have hρ : 0 < r / 2 := by linarith only [hr]
  have hsub : Metric.closedBall (0 : ℂ) (r / 2) ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith only [hr])
  have hIsub : Metric.closedBall t (d / 2) ⊆ I := (Metric.closedBall_subset_ball (by linarith only [hd0])).trans hdI
  have hcpt : IsCompact (Metric.closedBall t (d / 2) ×ˢ Metric.closedBall (0 : ℂ) (r / 2)) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc := hcpt.uniformContinuousOn_of_continuous (hc.mono (prod_mono hIsub hsub))
  rw [Metric.uniformContinuousOn_iff] at huc
  have hcd : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h (Metric.ball 0 r) → ContDiffAt ℂ j h 0 := fun hh =>
    ((hh.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hp : 0 < (r / 2) ^ j := pow_pos hρ j
  obtain ⟨e, he, huc⟩ := huc (η * (r / 2) ^ j) (mul_pos hη hp)
  have hball : Metric.ball t (min e (d / 2)) ∈ 𝓝 t := Metric.ball_mem_nhds t (lt_min he (by linarith only [hd0]))
  filter_upwards [hball] with s hs
  have hs1 : dist s t < e := (Metric.mem_ball.1 hs).trans_le (min_le_left _ _)
  have hs2 : dist s t < d / 2 := (Metric.mem_ball.1 hs).trans_le (min_le_right _ _)
  have hsI : s ∈ I := hIsub (Metric.mem_closedBall.2 hs2.le)
  -- the holomorphic remainder
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = (f s - f t) - ((s - t : ℝ) : ℂ) • f' t := ⟨_, rfl⟩
  have hhd : DifferentiableOn ℂ h (Metric.ball 0 r) := by
    rw [hh]; exact ((hf s hsI).sub (hf t htI)).sub (hf'.const_smul _)
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun x => g s x - g t x - (s - t) * g' t x := ⟨_, rfl⟩
  have hhk : ∀ x : ℝ, |x| < r → h (x : ℂ) = (k x : ℂ) := by
    intro x hx
    rw [hh, hk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg s hsI x hx, hg t htI x hx, hg' x hx]
    push_cast; ring
  have hbd : ∀ z ∈ Metric.ball (0 : ℂ) (r / 2), ‖h z‖ ≤ |s - t| * (η * (r / 2) ^ j) := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) (r / 2) := Metric.ball_subset_closedBall hz
    have hseg : ∀ x ∈ segment ℝ t s, dist x t ≤ dist s t := fun x hx => by
      have h5 := (convex_closedBall t (dist s t)).segment_subset (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.2 le_rfl) hx
      exact Metric.mem_closedBall.1 h5
    have hder : ∀ x ∈ segment ℝ t s, HasDerivWithinAt (fun x : ℝ => f x z - (x - t : ℝ) • f' t z) (f' x z - f' t z) (segment ℝ t s) x := by
      intro x hx
      have hxI : x ∈ I := hIsub (Metric.mem_closedBall.2 ((hseg x hx).trans hs2.le))
      have h6 : HasDerivAt (fun x : ℝ => (x - t : ℝ) • f' t z) ((1 : ℝ) • f' t z) x := ((hasDerivAt_id x).sub_const t).smul_const _
      rw [one_smul] at h6
      exact ((hd x hxI z (hsub hz')).sub h6).hasDerivWithinAt
    have hbound : ∀ x ∈ segment ℝ t s, ‖f' x z - f' t z‖ ≤ η * (r / 2) ^ j := by
      intro x hx
      have hx2 : x ∈ Metric.closedBall t (d / 2) := Metric.mem_closedBall.2 ((hseg x hx).trans hs2.le)
      have h7 := huc (x, z) ⟨hx2, hz'⟩ (t, z) ⟨Metric.mem_closedBall_self (by linarith only [hd0]), hz'⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact (hseg x hx).trans_lt hs1)
      rw [dist_eq_norm] at h7
      exact h7.le
    have h8 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_segment t s) (left_mem_segment ℝ t s) (right_mem_segment ℝ t s)
    have e8 : f s z - (s - t : ℝ) • f' t z - (f t z - (t - t : ℝ) • f' t z) = h z := by
      rw [hh]
      simp only [Pi.sub_apply, Pi.smul_apply, sub_self, zero_smul, sub_zero, Complex.real_smul, smul_eq_mul]
      ring
    rw [e8, Real.norm_eq_abs] at h8
    linarith only [h8]
  have h9 := jt_coef_le hρ (hhd.mono (Metric.ball_subset_ball (by linarith only [hr]))) hbd (fun x hx => hhk x (by linarith only [hx, hr])) j
  have h10 : |s - t| * (η * (r / 2) ^ j) / (r / 2) ^ j = η * |s - t| := by field_simp
  rw [h10] at h9
  -- the coefficients are linear
  have hlin : iteratedDeriv j h 0 = iteratedDeriv j (f s) 0 - iteratedDeriv j (f t) 0 - ((s - t : ℝ) : ℂ) * iteratedDeriv j (f' t) 0 := by
    have a1 : ContDiffAt ℂ j (f s - f t) 0 := (hcd (hf s hsI)).sub (hcd (hf t htI))
    have a2 : ContDiffAt ℂ j (((s - t : ℝ) : ℂ) • f' t) 0 := contDiffAt_const.smul (hcd hf')
    rw [hh, iteratedDeriv_sub a1 a2, iteratedDeriv_sub (hcd (hf s hsI)) (hcd (hf t htI)), iteratedDeriv_const_smul_field, smul_eq_mul]
  rw [jt_coef hr hhd hhk j, jt_coef hr (hf s hsI) (hg s hsI) j, jt_coef hr (hf t htI) (hg t htI) j, jt_coef hr hf' hg' j] at hlin
  have hlin' : iteratedDeriv j k 0 = iteratedDeriv j (g s) 0 - iteratedDeriv j (g t) 0 - (s - t) * iteratedDeriv j (g' t) 0 := by exact_mod_cast hlin
  have e11 : coef j (g s) - coef j (g t) - (s - t) • coef j (g' t) = coef j k := by
    unfold coef
    rw [hlin', smul_eq_mul]
    ring
  rw [e11, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h9

end HilbertExpansion
