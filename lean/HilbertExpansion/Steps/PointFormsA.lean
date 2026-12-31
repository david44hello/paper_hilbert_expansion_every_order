-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.ProdCorr

import Mathlib.Tactic

@[expose] public section

/-!
# The two forms of `𝖩` (Lemma 4.1) and the bounds for the reference
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The weight, the unit vector and the box -/

private lemma pa_ang (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | (simp [ang]; done)
    | (simp [ang, Real.sqrt_eq_rpow]; done)

private lemma pa_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  rw [pa_ang]
  have h0 : 0 ≤ ‖v‖ := norm_nonneg v
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith only [h0]⟩

private lemma pa_sqrt_ge (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) ∧ x ≤ Real.sqrt (1 + x ^ 2) := by
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  constructor
  · exact (le_abs_self (1 : ℝ)).trans (Real.abs_le_sqrt (by linarith))
  · exact (le_abs_self x).trans (Real.abs_le_sqrt (by linarith))

private lemma pa_one_le_ang (v : Vec3) : 1 ≤ ang v := by
  rw [pa_ang]
  exact (pa_sqrt_ge ‖v‖).1

private lemma pa_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  rw [pa_ang]
  exact (pa_sqrt_ge ‖v‖).2

private lemma pa_e1 : ‖(e1 : Vec3)‖ = 1 := by
  first
    | (simp [e1, stdBasis]; done)
    | (rw [e1]; exact stdBasis.orthonormal.1 0)
    | (rw [e1, stdBasis]; exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0)
    | (rw [e1, stdBasis, PiLp.norm_single]; simp; done)
    | (simp [e1, stdBasis, EuclideanSpace.norm_eq, Fin.sum_univ_three, Pi.single_apply]; done)
    | (norm_num [e1, stdBasis, EuclideanSpace.norm_eq, Fin.sum_univ_three]; done)

private lemma pa_coord (v : Vec3) : |v 0| ≤ ‖v‖ := by
  first
    | exact PiLp.norm_apply_le v 0
    | (simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
    | (rw [EuclideanSpace.norm_eq]
       apply Real.abs_le_sqrt
       simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
       nlinarith only [sq_nonneg (v 1), sq_nonneg (v 2)])

private lemma pa_shift (v : Vec3) {u K : ℝ} (hu : |u| ≤ K) : ‖v - u • (e1 : Vec3)‖ ≤ ‖v‖ + K := by
  have h1 : ‖v - u • (e1 : Vec3)‖ ≤ ‖v‖ + ‖u • (e1 : Vec3)‖ := norm_sub_le _ _
  have h2 : ‖u • (e1 : Vec3)‖ = |u| := by rw [norm_smul, pa_e1, mul_one, Real.norm_eq_abs]
  linarith

private lemma pa_box {m B ρ u θ : ℝ} (hm : 0 < m) (h1 : m ≤ ρ) (h2 : ρ ≤ B) (h3 : |u| ≤ B) (h4 : m ≤ θ) (h5 : θ ≤ B) :
    (⟨ρ, u, θ⟩ : State).InBox m B := by
  have h6 : -B ≤ u := (abs_le.1 h3).1
  have h7 : u ≤ B := (abs_le.1 h3).2
  have h8 : 0 < ρ := lt_of_lt_of_le hm h1
  have h9 : 0 < θ := lt_of_lt_of_le hm h4
  first
    | exact ⟨h1, h2, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩⟩
    | (repeat' (first | assumption | constructor))

private lemma pa_inv {K τ : ℝ} (hK : 0 < K) (h1 : K⁻¹ ≤ τ) (h2 : τ ≤ K) : K⁻¹ ≤ τ⁻¹ ∧ τ⁻¹ ≤ K := by
  have h0 : 0 < K⁻¹ := inv_pos.2 hK
  refine ⟨inv_anti₀ (lt_of_lt_of_le h0 h1) h2, ?_⟩
  have h3 : τ⁻¹ ≤ (K⁻¹)⁻¹ := inv_anti₀ h0 h1
  rwa [inv_inv] at h3

/-- The weight at the shifted velocity on the support of the cut-off. -/
private lemma pa_ang_cut {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) {v w : Vec3} (h1 : ‖w‖ ≤ ‖v‖ + K) (h2 : ‖w‖ ≤ 2 * R) :
    ang w ≤ (K + 2) * angCut R v := by
  have h3 : ang w ≤ 1 + ‖w‖ := pa_ang_le w
  have h4 : angCut R v = ang v ∨ angCut R v = Real.sqrt (1 + R ^ 2) := min_choice _ _
  rcases h4 with h4 | h4
  · rw [h4]
    have h5 := pa_one_le_ang v
    have h6 := pa_norm_le_ang v
    have h7 : 0 ≤ K * (ang v - 1) := mul_nonneg (by linarith) (by linarith)
    have h8 : (K + 2) * ang v = K * (ang v - 1) + K + 2 * ang v := by ring
    rw [h8]
    linarith
  · rw [h4]
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + R ^ 2) := ⟨_, rfl⟩
    have h5 : 1 ≤ s := by rw [hs]; exact (pa_sqrt_ge R).1
    have h6 : R ≤ s := by rw [hs]; exact (pa_sqrt_ge R).2
    rw [← hs]
    have h7 : 0 ≤ (K - 1) * s := mul_nonneg (by linarith) (by linarith)
    have h8 : (K + 2) * s = (K - 1) * s + 3 * s := by ring
    rw [h8]
    linarith

/-! ### Differentiability -/

private lemma pa_d1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 1 f x) :
    DifferentiableAt ℝ f x :=
  h.differentiableAt (by first | exact one_ne_zero | exact le_rfl | simp)

private lemma pa_d2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ f x := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by first | exact one_le_two | norm_num | simp)
  exact pa_d1 h1

private lemma pa_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → ℝ} {f : G → E} {x : G} {y : E} (hg : DifferentiableAt ℝ g y) (hf : DifferentiableAt ℝ f x) (hy : f x = y) :
    DifferentiableAt ℝ (fun s => g (f s)) x := by
  subst hy
  exact hg.comp x hf

private lemma pa_smooth_contDiff : ContDiff ℝ 1 Real.smoothTransition := by
  first
    | exact Real.smoothTransition.contDiff (n := 1)
    | exact_mod_cast Real.smoothTransition.contDiff (n := 1)
    | exact Real.smoothTransition.contDiff

private lemma pa_smooth_diff : Differentiable ℝ Real.smoothTransition :=
  pa_smooth_contDiff.differentiable (by first | exact one_ne_zero | exact le_rfl | simp)

/-- The derivative of the cut-off function is bounded. -/
theorem pa_smooth : ∃ L ≥ (1 : ℝ), ∀ x, |deriv Real.smoothTransition x| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    pa_smooth_contDiff.continuous_deriv (by first | exact le_rfl | exact one_ne_zero | simp)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L 1, le_max_right _ _, fun x => ?_⟩
  have hpos : (0 : ℝ) ≤ max L 1 := zero_le_one.trans (le_max_right _ _)
  by_cases h : x < 0
  · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    have h2 : deriv Real.smoothTransition x = 0 := by
      rw [h1.deriv_eq]
      simp
    rw [h2, abs_zero]
    exact hpos
  · by_cases h' : 1 < x
    · have h1 : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h'] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      have h2 : deriv Real.smoothTransition x = 0 := by
        rw [h1.deriv_eq]
        simp
      rw [h2, abs_zero]
      exact hpos
    · have h3 : ‖deriv Real.smoothTransition x‖ ≤ L := hL x ⟨not_lt.1 h, not_lt.1 h'⟩
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (le_max_left _ _)

private lemma pa_alg1 {χ a F d s n L A G : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hd : |d| ≤ L) (hs : 0 ≤ s) (hn : |n| ≤ 1)
    (hA : |F| + G ≤ A) (hG : |a| ≤ G) : |χ * a + F * (d * (-(s * n)))| ≤ (L * s + 1) * A := by
  have hL0 : 0 ≤ L := (abs_nonneg d).trans hd
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hF0 : 0 ≤ |F| := abs_nonneg F
  have k1 : |χ * a| ≤ G := by
    rw [abs_mul, abs_of_nonneg h0]
    have : χ * |a| ≤ 1 * |a| := mul_le_mul_of_nonneg_right h1 ha0
    linarith
  have k2 : |F * (d * (-(s * n)))| ≤ |F| * (L * s) := by
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ?_ hF0
    refine mul_le_mul hd ?_ (mul_nonneg hs (abs_nonneg n)) hL0
    have : s * |n| ≤ s * 1 := mul_le_mul_of_nonneg_left hn hs
    linarith
  have k3 : |F| * (L * s) ≤ A * (L * s) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL0 hs)
  have k4 : (L * s + 1) * A = A * (L * s) + A := by ring
  have b1 := abs_le.1 k1
  have b2 := abs_le.1 (k2.trans k3)
  rw [k4]
  exact abs_le.2 ⟨by linarith [b1.1, b2.1], by linarith [b1.2, b2.2]⟩

private lemma pa_span (d : ℝ) (M : Vec3 →L[ℝ] ℝ) : (ContinuousLinearMap.toSpanSingleton ℝ d).comp M = d • M := by
  apply ContinuousLinearMap.ext
  intro z
  have h1 : ((ContinuousLinearMap.toSpanSingleton ℝ d).comp M) z = M z * d := by
    first
      | rfl
      | (simp; done)
  have h2 : (d • M) z = d * M z := by
    first
      | rfl
      | (simp; done)
  exact h1.trans ((mul_comm _ _).trans h2.symm)

/-- The derivative of a function times the cut-off. -/
theorem pa_fderiv {L : ℝ} (hL1 : 1 ≤ L) (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L) {Rs : ℝ} (hRs : 0 < Rs)
    {f : Vec3 → ℝ} (hf : Differentiable ℝ f) (w e : Vec3) (he : ‖e‖ = 1) {A : ℝ} (hA : |f w| + ‖fderiv ℝ f w‖ ≤ A) :
    |fderiv ℝ (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs) * f c) w e| ≤ (L * Rs⁻¹ + 1) * A := by
  have hfe : |fderiv ℝ f w e| ≤ ‖fderiv ℝ f w‖ := by
    have h := (fderiv ℝ f w).le_opNorm e
    rw [he, mul_one, Real.norm_eq_abs] at h
    exact h
  have hs0 : 0 ≤ Rs⁻¹ := (inv_pos.2 hRs).le
  have hfw : 0 ≤ |f w| := abs_nonneg _
  have hA0 : 0 ≤ A := by linarith [norm_nonneg (fderiv ℝ f w)]
  by_cases hw : ‖w‖ < Rs
  · have hop : IsOpen {c : Vec3 | ‖c‖ < Rs} := isOpen_lt continuous_norm continuous_const
    have hmem : {c : Vec3 | ‖c‖ < Rs} ∈ 𝓝 w := hop.mem_nhds hw
    have h1 : (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs) * f c) =ᶠ[𝓝 w] f := by
      filter_upwards [hmem] with c hc
      have hc1 : ‖c‖ < Rs := hc
      have hc2 : ‖c‖ / Rs < 1 := (div_lt_one hRs).2 hc1
      show Real.smoothTransition (2 - ‖c‖ / Rs) * f c = f c
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    rw [h1.fderiv_eq]
    have h2 : 0 ≤ L * Rs⁻¹ * A := mul_nonneg (mul_nonneg (by linarith) hs0) hA0
    have h3 : (L * Rs⁻¹ + 1) * A = L * Rs⁻¹ * A + A := by ring
    rw [h3]
    linarith
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hRs (not_lt.1 hw))
    have hN : DifferentiableAt ℝ (fun c : Vec3 => ‖c‖) w := by
      first
        | exact pa_d1 (contDiffAt_norm ℝ hw0)
        | exact differentiableAt_id.norm ℝ hw0
        | exact differentiableAt_id.norm hw0
    have hNb : ‖fderiv ℝ (fun c : Vec3 => ‖c‖) w‖ ≤ 1 := by
      have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := w) (lipschitzWith_one_norm (E := Vec3))
      exact h.trans (by simp)
    obtain ⟨N, hN', hN1⟩ : ∃ N : Vec3 →L[ℝ] ℝ, HasFDerivAt (fun c : Vec3 => ‖c‖) N w ∧ ‖N‖ ≤ 1 :=
      ⟨_, hN.hasFDerivAt, hNb⟩
    have hNe : |N e| ≤ 1 := by
      have h := N.le_opNorm e
      rw [he, mul_one, Real.norm_eq_abs] at h
      exact h.trans hN1
    have h2 : HasFDerivAt (fun c : Vec3 => 2 - ‖c‖ / Rs) (-(Rs⁻¹ • N)) w := by
      have h3 : HasFDerivAt (fun c : Vec3 => ‖c‖ * Rs⁻¹) (Rs⁻¹ • N) w := hN'.mul_const Rs⁻¹
      have h4 : HasFDerivAt (fun c : Vec3 => 2 - ‖c‖ * Rs⁻¹) (-(Rs⁻¹ • N)) w := h3.const_sub (2 : ℝ)
      have h5 : (fun c : Vec3 => 2 - ‖c‖ / Rs) = fun c : Vec3 => 2 - ‖c‖ * Rs⁻¹ := by
        funext c
        rw [div_eq_mul_inv]
      rw [h5]
      exact h4
    have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖w‖ / Rs)) (2 - ‖w‖ / Rs) :=
      (pa_smooth_diff _).hasDerivAt
    have h5 : HasFDerivAt (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs))
        (deriv Real.smoothTransition (2 - ‖w‖ / Rs) • (-(Rs⁻¹ • N))) w := by
      have h6 := HasFDerivAt.comp (f := fun c : Vec3 => 2 - ‖c‖ / Rs) w hd.hasFDerivAt h2
      first
        | (rw [pa_span] at h6; exact h6)
        | exact h6.congr_fderiv (pa_span _ _)
    have h7 : HasFDerivAt (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs) * f c)
        (Real.smoothTransition (2 - ‖w‖ / Rs) • fderiv ℝ f w +
          f w • (deriv Real.smoothTransition (2 - ‖w‖ / Rs) • (-(Rs⁻¹ • N)))) w :=
      h5.mul (hf w).hasFDerivAt
    have hev : (Real.smoothTransition (2 - ‖w‖ / Rs) • fderiv ℝ f w +
          f w • (deriv Real.smoothTransition (2 - ‖w‖ / Rs) • (-(Rs⁻¹ • N)))) e =
        Real.smoothTransition (2 - ‖w‖ / Rs) * fderiv ℝ f w e +
          f w * (deriv Real.smoothTransition (2 - ‖w‖ / Rs) * (-(Rs⁻¹ * N e))) := by
      first
        | rfl
        | (simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
            smul_eq_mul]; done)
        | (simp; done)
    rw [h7.fderiv, hev]
    exact pa_alg1 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (hL _) hs0 hNe hA hfe

/-- The derivative of a product with a constant cut-off factor. -/
private lemma pa_prod {θ p : ℝ → ℝ} {χ t A B G H : ℝ} (hθ : DifferentiableAt ℝ θ t) (hp : DifferentiableAt ℝ p t)
    (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hA : |deriv θ t| ≤ A) (hB : |θ t| ≤ B) (hG : |p t| ≤ G) (hH : |deriv p t| ≤ H) :
    |deriv (fun s => θ s * (χ * p s)) t| ≤ A * G + B * H := by
  have h : HasDerivAt (fun s => θ s * (χ * p s)) (deriv θ t * (χ * p t) + θ t * (χ * deriv p t)) t :=
    hθ.hasDerivAt.mul (hp.hasDerivAt.const_mul χ)
  rw [h.deriv]
  have hχ : ∀ z Z : ℝ, |z| ≤ Z → |χ * z| ≤ Z := by
    intro z Z hz
    rw [abs_mul, abs_of_nonneg h0]
    have : χ * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg z)
    linarith
  have k1 : |deriv θ t * (χ * p t)| ≤ A * G := by
    rw [abs_mul]
    exact mul_le_mul hA (hχ _ _ hG) (abs_nonneg _) ((abs_nonneg _).trans hA)
  have k2 : |θ t * (χ * deriv p t)| ≤ B * H := by
    rw [abs_mul]
    exact mul_le_mul hB (hχ _ _ hH) (abs_nonneg _) ((abs_nonneg _).trans hB)
  have b1 := abs_le.1 k1
  have b2 := abs_le.1 k2
  exact abs_le.2 ⟨by linarith [b1.1, b2.1], by linarith [b1.2, b2.2]⟩

/-! ### The function `ψ` -/

private lemma pa_psi_zero (F : Approx) (hR : 0 < F.Rs) (t y : ℝ) {w : Vec3} (hw : 2 * F.Rs ≤ ‖w‖) : F.ψ t y w = 0 := by
  have h1 : 2 ≤ ‖w‖ / F.Rs := (le_div_iff₀ hR).2 hw
  show Real.smoothTransition (2 - ‖w‖ / F.Rs) * F.ψ₀ t y w = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma pa_psi_le (F : Approx) (t y : ℝ) (w : Vec3) : |F.ψ t y w| ≤ |F.ψ₀ t y w| := by
  show |Real.smoothTransition (2 - ‖w‖ / F.Rs) * F.ψ₀ t y w| ≤ |F.ψ₀ t y w|
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

private lemma pa_psi_meas (F : Approx) (t y : ℝ) (a : Vec3) (h : Differentiable ℝ (F.ψ₀ t y)) :
    Measurable (fun v : Vec3 => F.ψ t y (v - a)) := by
  have h1 : Continuous (F.ψ₀ t y) := h.continuous
  have h2 : Continuous (fun v : Vec3 => v - a) := continuous_id.sub continuous_const
  have h3 : Continuous (fun v : Vec3 => 2 - ‖v - a‖ / F.Rs) := continuous_const.sub (h2.norm.div_const _)
  have h4 : Continuous (fun v : Vec3 => Real.smoothTransition (2 - ‖v - a‖ / F.Rs) * F.ψ₀ t y (v - a)) :=
    (pa_smooth_diff.continuous.comp h3).mul (h1.comp h2)
  exact h4.measurable

theorem pa_psi₀_diff {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (h : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : Differentiable ℝ (F.ψ₀ t y) := by
  intro c
  have h1 := pa_d1 (h.smooth_ψ t ht y c)
  have h2 : DifferentiableAt ℝ (fun c' : Vec3 => (((t, y), c') : (ℝ × ℝ) × Vec3)) c := by fun_prop
  have h3 := pa_comp h1 h2 rfl
  exact h3

/-- The mixed reference of an approximate solution satisfies the bounds at each point. The constants do not depend on `b` and `δ`. -/
theorem hat_adm (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ m > (0 : ℝ), ∃ B K' : ℝ, ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ x y' : ℝ, (F.hat Y t x y').Adm m B K' q b δ ε := by
  refine ⟨(max K 1)⁻¹, inv_pos.2 (lt_max_of_lt_right one_pos), max K 1, K * (K + 2) ^ q, ?_⟩
  intro b δ T ε U F r Y h t ht x y'
  have hK : 1 ≤ K := h.good.one_le_K
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [max_eq_left hK]
  have hδ : 0 < δ := h.good.δ_pos
  have hδ1 : δ ≤ 1 := h.good.δ_le
  have hb : 0 < b := h.good.b_pos
  have hε : 0 < ε := h.ε_pos
  have hε1 : ε ≤ 1 := h.ε_le
  have hR : 1 ≤ ε ^ (-b) := one_le_R hb.le ⟨hε, hε1⟩
  have hR0 : 0 < ε ^ (-b) := lt_of_lt_of_le one_pos hR
  have hRs : F.Rs = δ * ε ^ (-b) := h.radius
  have hRs0 : 0 < F.Rs := by rw [hRs]; exact mul_pos hδ hR0
  have hRs1 : F.Rs ≤ ε ^ (-b) := by rw [hRs]; exact mul_le_of_le_one_left hR0.le hδ1
  have hτ : K⁻¹ ≤ F.τ t y' ∧ F.τ t y' ≤ K := h.box_τ t ht y'
  have hθ : K⁻¹ ≤ F.θ t y' ∧ F.θ t y' ≤ K := h.box_θ t ht y'
  have hu : |F.u t (Y t x)| ≤ K := h.box_u t ht (Y t x)
  have hρ := pa_inv hK0 hτ.1 hτ.2
  refine { box := ?_, meas := ?_, bound := ?_, far := ?_ }
  · exact pa_box (inv_pos.2 hK0) hρ.1 hρ.2 hu hθ.1 hθ.2
  · exact pa_psi_meas F t y' (F.u t (Y t x) • e1) (pa_psi₀_diff h ht y')
  · intro v
    show |F.ψ t y' (v - F.u t (Y t x) • e1)| ≤ K * (K + 2) ^ q * ε * angCut (ε ^ (-b)) v ^ q
    have hv := pa_shift v hu
    obtain ⟨w, hw⟩ : ∃ w : Vec3, w = v - F.u t (Y t x) • e1 := ⟨_, rfl⟩
    rw [← hw] at hv ⊢
    have hA0 : 0 ≤ angCut (ε ^ (-b)) v ^ q := pow_nonneg (angCut_nonneg _ _) _
    have hK2 : 0 ≤ (K + 2) ^ q := pow_nonneg (by linarith) _
    by_cases hw2 : 2 * F.Rs ≤ ‖w‖
    · rw [pa_psi_zero F hRs0 t y' hw2, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK0.le hK2) hε.le) hA0
    · have h2 : ‖w‖ ≤ 2 * ε ^ (-b) := by linarith [not_le.1 hw2]
      have h3 : ang w ≤ (K + 2) * angCut (ε ^ (-b)) v := pa_ang_cut hK hR hv h2
      have h4 : ang w ^ q ≤ ((K + 2) * angCut (ε ^ (-b)) v) ^ q :=
        pow_le_pow_left₀ (zero_le_one.trans (pa_one_le_ang w)) h3 q
      have h5 : |F.ψ₀ t y' w| + ‖fderiv ℝ (F.ψ₀ t y') w‖ ≤ K * ε * ang w ^ q := h.ψ_le t ht y' w
      have h6 : |F.ψ₀ t y' w| ≤ K * ε * ang w ^ q := by linarith [norm_nonneg (fderiv ℝ (F.ψ₀ t y') w)]
      have h7 : K * ε * ang w ^ q ≤ K * ε * ((K + 2) * angCut (ε ^ (-b)) v) ^ q :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg hK0.le hε.le)
      have h8 : K * ε * ((K + 2) * angCut (ε ^ (-b)) v) ^ q = K * (K + 2) ^ q * ε * angCut (ε ^ (-b)) v ^ q := by
        rw [mul_pow]
        ring
      rw [← h8]
      exact ((pa_psi_le F t y' w).trans h6).trans h7
  · intro v hv
    have hv1 : 2 * δ * ε ^ (-b) ≤ ‖v - F.u t (Y t x) • e1‖ := hv
    have hv2 : 2 * F.Rs ≤ ‖v - F.u t (Y t x) • e1‖ := by
      rw [hRs, ← mul_assoc]
      exact hv1
    exact pa_psi_zero F hRs0 t y' hv2

/-- `𝓣 φ` with `φ = θ̄ ψ` for the mixed reference. -/
noncomputable def _root_.HilbertExpansion.Approx.phiRate (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => F.θ s y' * F.ψ s y' (v - F.u t (Y t x) • e1)) t
    + (v 0 * dens g - massFlux g) * deriv (fun y => F.θ t y * F.ψ t y (v - F.u t (Y t x) • e1)) y'
    - (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) * F.θ t y' * fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • e1) e1

/-! ### The three derivatives in `𝓣 φ` -/

/-- Outside of the support of the cut-off all derivatives vanish. -/
private lemma pa_outside (F : Approx) (hR : 0 < F.Rs) (t y : ℝ) {w : Vec3} (hw : 2 * F.Rs < ‖w‖) :
    deriv (fun s => F.θ s y * F.ψ s y w) t = 0 ∧ deriv (fun z => F.θ t z * F.ψ t z w) y = 0 ∧
      fderiv ℝ (F.ψ t y) w e1 = 0 := by
  have hz : ∀ s z, F.ψ s z w = 0 := fun s z => pa_psi_zero F hR s z hw.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (fun s => F.θ s y * F.ψ s y w) = fun _ => (0 : ℝ) := by
      funext s
      rw [hz, mul_zero]
    rw [h1]
    simp
  · have h1 : (fun z => F.θ t z * F.ψ t z w) = fun _ => (0 : ℝ) := by
      funext z
      rw [hz, mul_zero]
    rw [h1]
    simp
  · have hop : IsOpen {c : Vec3 | 2 * F.Rs < ‖c‖} := isOpen_lt continuous_const continuous_norm
    have hmem : {c : Vec3 | 2 * F.Rs < ‖c‖} ∈ 𝓝 w := hop.mem_nhds hw
    have h1 : F.ψ t y =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with c hc
      have hc1 : 2 * F.Rs < ‖c‖ := hc
      exact pa_psi_zero F hR t y hc1.le
    rw [h1.fderiv_eq]
    simp

private lemma pa_alg_t {K ε E X Z : ℝ} (hK : 0 < K) (hε : 0 < ε) (hE : 0 < E) (hX : 0 ≤ X) (hXZ : X ≤ Z) :
    K * ε * (K * ε * X) + K * (K * ε * (ε + E) * X) ≤ 2 * K ^ 2 * ε * (ε + E) * Z := by
  have s1 : K * ε * (K * ε * X) + K * (K * ε * (ε + E) * X) = 2 * K ^ 2 * ε * (ε + E) * X - K ^ 2 * ε * E * X := by ring
  have s2 : 0 ≤ K ^ 2 * ε * E * X := by positivity
  have s3 : 2 * K ^ 2 * ε * (ε + E) * X ≤ 2 * K ^ 2 * ε * (ε + E) * Z :=
    mul_le_mul_of_nonneg_left hXZ (by positivity)
  rw [s1]
  linarith

private lemma pa_alg_y {K ε X Z : ℝ} (hK : 0 < K) (hε : 0 < ε) (hXZ : X ≤ Z) :
    K * ε * (K * ε * X) + K * (K * ε ^ 2 * X) ≤ 2 * K ^ 2 * ε ^ 2 * Z := by
  have s1 : K * ε * (K * ε * X) + K * (K * ε ^ 2 * X) = 2 * K ^ 2 * ε ^ 2 * X := by ring
  rw [s1]
  exact mul_le_mul_of_nonneg_left hXZ (by positivity)

private lemma pa_bounds {K c C₀ : ℝ} {q K₀ : ℕ} {b δ T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {L : ℝ}
    (hL1 : 1 ≤ L) (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L) (h : IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (w : Vec3) :
    |deriv (fun s => F.θ s y * F.ψ s y w) t| ≤ 2 * K ^ 2 * ε * (ε + Real.exp (-(c * t))) * (3 ^ q * (ε ^ (-b)) ^ q) ∧
      |deriv (fun z => F.θ t z * F.ψ t z w) y| ≤ 2 * K ^ 2 * ε ^ 2 * (3 ^ q * (ε ^ (-b)) ^ q) ∧
      |fderiv ℝ (F.ψ t y) w e1| ≤ (L * δ⁻¹ + 1) * (K * ε * (3 ^ q * (ε ^ (-b)) ^ q)) := by
  have hK : 1 ≤ K := h.good.one_le_K
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hδ : 0 < δ := h.good.δ_pos
  have hδ1 : δ ≤ 1 := h.good.δ_le
  have hb : 0 < b := h.good.b_pos
  have hε : 0 < ε := h.ε_pos
  have hε1 : ε ≤ 1 := h.ε_le
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  have hE : 0 < Real.exp (-(c * t)) := Real.exp_pos _
  have hR : 1 ≤ ε ^ (-b) := one_le_R hb.le ⟨hε, hε1⟩
  have hRs : F.Rs = δ * ε ^ (-b) := h.radius
  have hψ : |F.ψ₀ t y w| + ‖fderiv ℝ (F.ψ₀ t y) w‖ ≤ K * ε * ang w ^ q := h.ψ_le t ht y w
  have hψy : |deriv (fun z => F.ψ₀ t z w) y| ≤ K * ε ^ 2 * ang w ^ q := h.ψ_y t ht y w
  have hψt : |deriv (fun s => F.ψ₀ s y w) t| ≤ K * ε * (ε + Real.exp (-(c * t))) * ang w ^ q := h.ψ_t t ht y w
  have hθt : |deriv (fun s => F.θ s y) t| ≤ K * ε := (h.first_θ t ht y).1
  have hθy : |deriv (F.θ t) y| ≤ K * ε := (h.first_θ t ht y).2
  have hθb : K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ K := h.box_θ t ht y
  have hθ : |F.θ t y| ≤ K := abs_le.2 ⟨by linarith [inv_pos.2 hK0, hθb.1], hθb.2⟩
  obtain ⟨E, hEe⟩ : ∃ E, E = Real.exp (-(c * t)) := ⟨_, rfl⟩
  rw [← hEe] at hE hψt ⊢
  obtain ⟨R, hRe⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRe] at hR hRs ⊢
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hRs0 : 0 < F.Rs := by rw [hRs]; exact mul_pos hδ hR0
  have hRs1 : F.Rs ≤ R := by rw [hRs]; exact mul_le_of_le_one_left hR0.le hδ1
  have hRs2 : δ ≤ F.Rs := by rw [hRs]; exact le_mul_of_one_le_right hδ.le hR
  by_cases hw : 2 * F.Rs < ‖w‖
  · obtain ⟨d1, d2, d3⟩ := pa_outside F hRs0 t y hw
    rw [d1, d2, d3, abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · have hw1 : ‖w‖ ≤ 2 * F.Rs := not_lt.1 hw
    have hW : ang w ≤ 3 * R := by linarith [pa_ang_le w]
    have hang0 : 0 ≤ ang w := zero_le_one.trans (pa_one_le_ang w)
    have hW' : ang w ^ q ≤ 3 ^ q * R ^ q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hang0 hW q
    have hX0 : 0 ≤ ang w ^ q := pow_nonneg hang0 q
    obtain ⟨X, hX⟩ : ∃ X, X = ang w ^ q := ⟨_, rfl⟩
    rw [← hX] at hψ hψy hψt hW' hX0
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 3 ^ q * R ^ q := ⟨_, rfl⟩
    rw [← hZ] at hW' ⊢
    have hψ0 : |F.ψ₀ t y w| ≤ K * ε * X := by linarith [norm_nonneg (fderiv ℝ (F.ψ₀ t y) w)]
    have χ0 : 0 ≤ Real.smoothTransition (2 - ‖w‖ / F.Rs) := Real.smoothTransition.nonneg _
    have χ1 : Real.smoothTransition (2 - ‖w‖ / F.Rs) ≤ 1 := Real.smoothTransition.le_one _
    have dθ := pa_d2 (h.smooth_θ t ht y)
    have dψ := pa_d1 (h.smooth_ψ t ht y w)
    refine ⟨?_, ?_, ?_⟩
    · have a1 : DifferentiableAt ℝ (fun s : ℝ => ((s, y) : ℝ × ℝ)) t := by fun_prop
      have a2 : DifferentiableAt ℝ (fun s : ℝ => (((s, y), w) : (ℝ × ℝ) × Vec3)) t := by fun_prop
      have a3 : DifferentiableAt ℝ (fun s => F.θ s y) t := pa_comp dθ a1 rfl
      have a4 : DifferentiableAt ℝ (fun s => F.ψ₀ s y w) t := pa_comp dψ a2 rfl
      have a5 : |deriv (fun s => F.θ s y * F.ψ s y w) t| ≤ K * ε * (K * ε * X) + K * (K * ε * (ε + E) * X) :=
        pa_prod (θ := fun s => F.θ s y) (p := fun s => F.ψ₀ s y w) a3 a4 χ0 χ1 hθt hθ hψ0 hψt
      exact a5.trans (pa_alg_t hK0 hε hE hX0 hW')
    · have a1 : DifferentiableAt ℝ (fun z : ℝ => ((t, z) : ℝ × ℝ)) y := by fun_prop
      have a2 : DifferentiableAt ℝ (fun z : ℝ => (((t, z), w) : (ℝ × ℝ) × Vec3)) y := by fun_prop
      have a3 : DifferentiableAt ℝ (F.θ t) y := by
        have a0 := pa_comp (g := Function.uncurry F.θ) (f := fun z : ℝ => ((t, z) : ℝ × ℝ)) dθ a1 rfl
        exact a0
      have a4 : DifferentiableAt ℝ (fun z => F.ψ₀ t z w) y := pa_comp dψ a2 rfl
      have a5 : |deriv (fun z => F.θ t z * F.ψ t z w) y| ≤ K * ε * (K * ε * X) + K * (K * ε ^ 2 * X) :=
        pa_prod (θ := F.θ t) (p := fun z => F.ψ₀ t z w) a3 a4 χ0 χ1 hθy hθ hψ0 hψy
      exact a5.trans (pa_alg_y hK0 hε hW')
    · have a1 : |fderiv ℝ (F.ψ t y) w e1| ≤ (L * F.Rs⁻¹ + 1) * (K * ε * X) :=
        pa_fderiv hL1 hL hRs0 (pa_psi₀_diff h ht y) w e1 pa_e1 hψ
      have a2 : F.Rs⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hRs2
      have a3 : L * F.Rs⁻¹ + 1 ≤ L * δ⁻¹ + 1 := by linarith [mul_le_mul_of_nonneg_left a2 hL0.le]
      have a4 : K * ε * X ≤ K * ε * Z := mul_le_mul_of_nonneg_left hW' (mul_nonneg hK0.le hε.le)
      have a5 : 0 ≤ K * ε * X := mul_nonneg (mul_nonneg hK0.le hε.le) hX0
      exact a1.trans (mul_le_mul a3 a4 a5 (by positivity))

/-! ### The sum of the three terms -/

private lemma pa_coef {a β s K ε V : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hV : 1 ≤ V) (ha : |a| ≤ K * ε)
    (hβ : |β| ≤ K * (K * ε)) (hs : |s| ≤ V + K) : |a + s * β| ≤ 3 * (K ^ 3 * V) * ε := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have k1 : |s * β| ≤ (V + K) * (K * (K * ε)) := by
    rw [abs_mul]
    exact mul_le_mul hs hβ (abs_nonneg _) (by linarith)
  have p1 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have p2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have p3 : K ^ 3 ≤ K ^ 3 * V := le_mul_of_one_le_right (by positivity) hV
  have p4 : K ^ 2 * V ≤ K ^ 3 * V := mul_le_mul_of_nonneg_right p2 (by linarith)
  have p5 : K + K ^ 2 * V + K ^ 3 ≤ 3 * (K ^ 3 * V) := by linarith
  have p6 : (K + K ^ 2 * V + K ^ 3) * ε ≤ 3 * (K ^ 3 * V) * ε := mul_le_mul_of_nonneg_right p5 hε.le
  have p7 : K * ε + (V + K) * (K * (K * ε)) = (K + K ^ 2 * V + K ^ 3) * ε := by ring
  have b1 := abs_le.1 ha
  have b2 := abs_le.1 k1
  exact abs_le.2 ⟨by linarith [b1.1, b2.1], by linarith [b1.2, b2.2]⟩

private lemma pa_alg {D₁ D₂ D₃ J a β s θ K ε H Λ Z V : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hZ : 0 ≤ Z)
    (hV : 1 ≤ V) (h1 : |D₁| ≤ 2 * K ^ 2 * ε * H * Z) (h2 : |D₂| ≤ 2 * K ^ 2 * ε ^ 2 * Z) (h3 : |D₃| ≤ Λ * (K * ε * Z))
    (ha : |a| ≤ K * ε) (hβ : |β| ≤ K * (K * ε)) (hs : |s| ≤ V + K) (hθ : |θ| ≤ K) :
    |D₁ + J * D₂ - (a + s * β) * θ * D₃| ≤
      (2 * K ^ 2 + 3 * K ^ 5 * Λ) * Z * ε * H + (2 * K ^ 2 + 3 * K ^ 5 * Λ) * Z * ε ^ 2 * (V + |J|) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hJ0 : 0 ≤ |J| := abs_nonneg J
  have k0 := pa_coef hK hε hV ha hβ hs
  have k1 : |J * D₂| ≤ |J| * (2 * K ^ 2 * ε ^ 2 * Z) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 hJ0
  have k2 : |(a + s * β) * θ| ≤ 3 * (K ^ 3 * V) * ε * K := by
    rw [abs_mul]
    exact mul_le_mul k0 hθ (abs_nonneg _) (by positivity)
  have k3 : |(a + s * β) * θ * D₃| ≤ 3 * (K ^ 3 * V) * ε * K * (Λ * (K * ε * Z)) := by
    rw [abs_mul]
    exact mul_le_mul k2 h3 (abs_nonneg _) (by positivity)
  have r1 : 0 ≤ 3 * K ^ 5 * Λ * Z * ε * H := by positivity
  have r2 : 0 ≤ 2 * K ^ 2 * Z * ε ^ 2 * V := by positivity
  have r3 : 0 ≤ 3 * K ^ 5 * Λ * Z * ε ^ 2 * |J| := by positivity
  have r4 : (2 * K ^ 2 + 3 * K ^ 5 * Λ) * Z * ε * H + (2 * K ^ 2 + 3 * K ^ 5 * Λ) * Z * ε ^ 2 * (V + |J|) =
      2 * K ^ 2 * ε * H * Z + |J| * (2 * K ^ 2 * ε ^ 2 * Z) + 3 * (K ^ 3 * V) * ε * K * (Λ * (K * ε * Z)) +
        (3 * K ^ 5 * Λ * Z * ε * H + 2 * K ^ 2 * Z * ε ^ 2 * V + 3 * K ^ 5 * Λ * Z * ε ^ 2 * |J|) := by ring
  rw [r4]
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 k1
  have b3 := abs_le.1 k3
  exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.2], by linarith [b1.2, b2.2, b3.1]⟩

private lemma pa_final {G S P ε H V X : ℝ} (hP : 0 ≤ P) (hε : 0 < ε) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (h : X ≤ G * (S * P) * ε * H + G * (S * P) * ε ^ 2 * V) :
    X ≤ (S * G + 1) * ε * P * H + (S * G + 1) * ε ^ 2 * P * V := by
  have r1 : 0 ≤ ε * P * H := by positivity
  have r2 : 0 ≤ ε ^ 2 * P * V := by positivity
  have r3 : (S * G + 1) * ε * P * H + (S * G + 1) * ε ^ 2 * P * V =
      G * (S * P) * ε * H + G * (S * P) * ε ^ 2 * V + (ε * P * H + ε ^ 2 * P * V) := by ring
  rw [r3]
  linarith

/-- The bound for `𝓣 φ`: `|𝓣 φ| ≤ C ε R^q (ε + e^{-ct}) + C ε² R^q (⟨v⟩ + ρ |v₁ - u|)`. The constant depends on `δ`, because the derivative of
the cut-off contains the factor `1/(δ R)`. -/
theorem phiRate_le (K c C₀ : ℝ) (q K₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (1 : ℝ), ∀ (b T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ) (v : Vec3),
        |F.phiRate Y t x y' g v| ≤ C * ε * (ε ^ (-b)) ^ q * (ε + Real.exp (-(c * t))) +
          C * ε ^ 2 * (ε ^ (-b)) ^ q * (ang v + |v 0 * dens g - massFlux g|) := by
  obtain ⟨L, hL1, hL⟩ := pa_smooth
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  have hΛ : 0 ≤ L * δ⁻¹ + 1 := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = max K 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact lt_max_of_lt_right one_pos
  refine ⟨3 ^ q * (2 * M ^ 2 + 3 * M ^ 5 * (L * δ⁻¹ + 1)) + 1, ?_, ?_⟩
  · have h0 : 0 ≤ (3 : ℝ) ^ q * (2 * M ^ 2 + 3 * M ^ 5 * (L * δ⁻¹ + 1)) := by positivity
    linarith
  · intro b T ε U F r Y h t ht x y' g v
    have hK : 1 ≤ K := h.good.one_le_K
    have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
    have hMK : M = K := by rw [hM, max_eq_left hK]
    rw [hMK]
    have hε : 0 < ε := h.ε_pos
    have hP : 0 ≤ (ε ^ (-b)) ^ q := pow_nonneg (Real.rpow_nonneg hε.le _) _
    have hZ : 0 ≤ (3 : ℝ) ^ q * (ε ^ (-b)) ^ q := mul_nonneg (pow_nonneg (by norm_num) _) hP
    have hH : 0 ≤ ε + Real.exp (-(c * t)) := by linarith [Real.exp_pos (-(c * t))]
    have hV : 1 ≤ ang v := pa_one_le_ang v
    have hτ : K⁻¹ ≤ F.τ t (Y t x) ∧ F.τ t (Y t x) ≤ K := h.box_τ t ht (Y t x)
    have hρ := pa_inv hK0 hτ.1 hτ.2
    have hKi : 0 < K⁻¹ := inv_pos.2 hK0
    have hρ' : |F.ρ t (Y t x)| ≤ K := by
      show |(F.τ t (Y t x))⁻¹| ≤ K
      exact abs_le.2 ⟨by linarith [hρ.1], hρ.2⟩
    have hu : |F.u t (Y t x)| ≤ K := h.box_u t ht (Y t x)
    have hut : |F.acc t (Y t x)| ≤ K * ε := (h.first_u t ht (Y t x)).1
    have huy : |deriv (F.u t) (Y t x)| ≤ K * ε := (h.first_u t ht (Y t x)).2
    have hux : |F.ux t (Y t x)| ≤ K * (K * ε) := by
      show |F.ρ t (Y t x) * deriv (F.u t) (Y t x)| ≤ K * (K * ε)
      rw [abs_mul]
      exact mul_le_mul hρ' huy (abs_nonneg _) hK0.le
    have hθb : K⁻¹ ≤ F.θ t y' ∧ F.θ t y' ≤ K := h.box_θ t ht y'
    have hθ : |F.θ t y'| ≤ K := abs_le.2 ⟨by linarith [hθb.1], hθb.2⟩
    have hs : |v 0 - F.u t (Y t x)| ≤ ang v + K := by
      have b1 := abs_le.1 ((pa_coord v).trans (pa_norm_le_ang v))
      have b2 := abs_le.1 hu
      exact abs_le.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
    obtain ⟨d1, d2, d3⟩ := pa_bounds hL1 hL h ht y' (v - F.u t (Y t x) • e1)
    have hmain : |F.phiRate Y t x y' g v| ≤
        (2 * K ^ 2 + 3 * K ^ 5 * (L * δ⁻¹ + 1)) * (3 ^ q * (ε ^ (-b)) ^ q) * ε * (ε + Real.exp (-(c * t))) +
          (2 * K ^ 2 + 3 * K ^ 5 * (L * δ⁻¹ + 1)) * (3 ^ q * (ε ^ (-b)) ^ q) * ε ^ 2 *
            (ang v + |v 0 * dens g - massFlux g|) :=
      pa_alg (J := v 0 * dens g - massFlux g) hK hε hH hΛ hZ hV d1 d2 d3 hut hux hs hθ
    exact pa_final hP hε hH (by linarith [abs_nonneg (v 0 * dens g - massFlux g)]) hmain

end HilbertExpansion
