-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointForms

public import HilbertExpansion.Steps.DisplaceAux

public import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Formula (4.6): the derivative of the mixed reference is the collision integral with the errors `𝖱₀` and `𝖱₁`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The second derivatives -/

/-- The mixed second derivatives are equal. -/
theorem rs_mixed {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    HasDerivAt (fun z => deriv (fun s => k s z) t) (deriv (fun s => deriv (k s) y) t) y := by
  obtain ⟨f, hf⟩ : ∃ f, f = Function.uncurry k := ⟨_, rfl⟩
  rw [← hf] at h
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (t, y) := h.fderiv_right (by norm_num)
  have d1 : DifferentiableAt ℝ (fderiv ℝ f) (t, y) := h1.differentiableAt one_ne_zero
  have ev : ∀ᶠ q in 𝓝 (t, y), DifferentiableAt ℝ f q := by
    filter_upwards [h.eventually (by simp)] with q hq
    exact hq.differentiableAt two_ne_zero
  have e1 : ∀ᶠ q in 𝓝 (t, y), deriv (fun s => k s q.2) q.1 = fderiv ℝ f q (1, 0) := by
    filter_upwards [ev] with q hq
    have h4 : HasDerivAt (fun r' : ℝ => ((r', q.2) : ℝ × ℝ)) (1, 0) q.1 := (hasDerivAt_id' q.1).prodMk (hasDerivAt_const _ _)
    have h5 := (HasFDerivAt.comp_hasDerivAt (f := fun r' : ℝ => ((r', q.2) : ℝ × ℝ)) q.1 hq.hasFDerivAt h4).deriv
    rw [hf] at h5 ⊢
    exact h5
  have e2 : ∀ᶠ q in 𝓝 (t, y), deriv (k q.1) q.2 = fderiv ℝ f q (0, 1) := by
    filter_upwards [ev] with q hq
    have h4 : HasDerivAt (fun r' : ℝ => ((q.1, r') : ℝ × ℝ)) (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' q.2)
    have h5 := (HasFDerivAt.comp_hasDerivAt (f := fun r' : ℝ => ((q.1, r') : ℝ × ℝ)) q.2 hq.hasFDerivAt h4).deriv
    rw [hf] at h5 ⊢
    exact h5
  have hs : IsSymmSndFDerivAt ℝ f (t, y) := h.isSymmSndFDerivAt (by simp)
  have c1 : HasDerivAt (fun z : ℝ => ((t, z) : ℝ × ℝ)) (0, 1) y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' y)
  have c2 : HasDerivAt (fun s : ℝ => ((s, y) : ℝ × ℝ)) (1, 0) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have hA : HasDerivAt (fun z => fderiv ℝ f (t, z) (1, 0)) (fderiv ℝ (fderiv ℝ f) (t, y) (0, 1) (1, 0)) y := by
    have := (HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((t, z) : ℝ × ℝ)) y d1.hasFDerivAt c1).clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))
    simpa using this
  have hB : HasDerivAt (fun s => fderiv ℝ f (s, y) (0, 1)) (fderiv ℝ (fderiv ℝ f) (t, y) (1, 0) (0, 1)) t := by
    have := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, y) : ℝ × ℝ)) t d1.hasFDerivAt c2).clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
    simpa using this
  have g1 : (fun z => deriv (fun s => k s z) t) =ᶠ[𝓝 y] fun z => fderiv ℝ f (t, z) (1, 0) := c1.continuousAt.eventually e1
  have g2 : (fun s => deriv (k s) y) =ᶠ[𝓝 t] fun s => fderiv ℝ f (s, y) (0, 1) := c2.continuousAt.eventually e2
  rw [g2.deriv_eq, hB.deriv, hs.eq (1, 0) (0, 1)]
  exact hA.congr_of_eventuallyEq g1

section Fields

variable {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}

/-- The derivatives of the velocity are Lipschitz continuous in the mass coordinate. -/
theorem rs_u_lip (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z z' : ℝ) :
    |F.acc t z - F.acc t z'| ≤ k.K * ε ^ 2 * |z - z'| ∧ |deriv (F.u t) z - deriv (F.u t) z'| ≤ k.K * ε ^ 2 * |z - z'| := by
  have hsec : ∀ y, |deriv (fun s => deriv (F.u s) y) t| ≤ k.K * ε ^ 2 ∧ |deriv (deriv (F.u t)) y| ≤ k.K * ε ^ 2 := fun y => by
    have h1 := (hF.second t ht y).2.1
    unfold Ref.second at h1
    have h2 := abs_nonneg (deriv (fun s => deriv (fun s' => F.u s' y) s) t)
    have h3 := abs_nonneg (deriv (fun s => deriv (F.u s) y) t)
    have h4 := abs_nonneg (deriv (deriv (F.u t)) y)
    exact ⟨by linarith, by linarith⟩
  have hm : ∀ y, HasDerivAt (fun w => F.acc t w) (deriv (fun s => deriv (F.u s) y) t) y := fun y => rs_mixed (hF.smooth_u t ht y)
  have hd : ∀ y, DifferentiableAt ℝ (deriv (F.u t)) y := fun y =>
    (mix_sections (((mix_partials (n := 1) (by exact_mod_cast hF.smooth_u t ht y)).2).differentiableAt (by norm_num))).2
  constructor
  · exact Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => F.acc t w) (fun w _ => (hm w).differentiableAt)
      (fun w _ => by rw [(hm w).deriv]; exact (hsec w).1) convex_univ (mem_univ z') (mem_univ z)
  · exact Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => hd w) (fun w _ => (hsec w).2) convex_univ (mem_univ z') (mem_univ z)

private lemma rs_min {A ε d X : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (h1 : X ≤ A * ε ^ 2 * |d|) (h2 : X ≤ A * ε) : X ≤ A * ε * min 1 (ε * |d|) := by
  rcases min_choice 1 (ε * |d|) with h | h
  · rw [h, mul_one]
    exact h2
  · rw [h]
    refine h1.trans (le_of_eq ?_)
    ring

/-- The coefficients at the mass coordinate of the gas and at the one of the reference differ at most by `C ε 𝗓`. -/
theorem rs_coef (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (Y : ℝ → ℝ → ℝ) (x y' : ℝ) :
    |F.acc t (Y t x) - F.acc t y'| ≤ 2 * k.K ^ 4 * ε * Approx.z Y ε t x y' ∧
      |F.ux t (Y t x) - F.ux t y'| ≤ 2 * k.K ^ 4 * ε * Approx.z Y ε t x y' := by
  have hK := hF.good.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hK4 : k.K ≤ k.K ^ 4 := le_self_pow₀ hK (by norm_num)
  have hK2 : k.K ^ 2 ≤ k.K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  obtain ⟨l1, l2⟩ := rs_u_lip hF ht (Y t x) y'
  have l3 := (approx_lip hF ht (Y t x) y').1
  have hd : |Y t x - y'| = |y' - Y t x| := abs_sub_comm _ _
  rw [hd] at l1 l2 l3
  have hd0 := abs_nonneg (y' - Y t x)
  have a1 := (hF.first_u t ht (Y t x)).1
  have a2 := (hF.first_u t ht y').1
  have b1 := (hF.first_u t ht (Y t x)).2
  have b2 := (hF.first_u t ht y').2
  obtain ⟨r1, r2⟩ := approx_ρ_box hF ht (Y t x)
  obtain ⟨r3, r4⟩ := approx_ρ_box hF ht y'
  have r0 : 0 < F.ρ t (Y t x) := (inv_pos.2 hK0).trans_le r1
  have r0' : 0 < F.ρ t y' := (inv_pos.2 hK0).trans_le r3
  have hKε : 0 ≤ k.K * ε := by positivity
  constructor
  · refine rs_min (by positivity) hε.le ?_ ?_
    · refine l1.trans ?_
      have : 0 ≤ ε ^ 2 * |y' - Y t x| := by positivity
      have h := mul_le_mul_of_nonneg_right (by linarith : k.K ≤ 2 * k.K ^ 4) this
      linarith only [h]
    · have h := abs_sub (F.acc t (Y t x)) (F.acc t y')
      have a1' : |F.acc t (Y t x)| ≤ k.K * ε := a1
      have a2' : |F.acc t y'| ≤ k.K * ε := a2
      have h' := mul_le_mul_of_nonneg_right hK4 hε.le
      linarith only [h, a1', a2', h']
  · have e : F.ux t (Y t x) - F.ux t y' = (F.ρ t (Y t x) - F.ρ t y') * deriv (F.u t) (Y t x) +
        F.ρ t y' * (deriv (F.u t) (Y t x) - deriv (F.u t) y') := by
      unfold Approx.ux
      ring
    refine rs_min (by positivity) hε.le ?_ ?_
    · rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos r0']
      have h1 := mul_le_mul l3 b1 (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul r4 l2 (abs_nonneg _) hK0.le
      have h3 : 0 ≤ ε ^ 2 * |y' - Y t x| := by positivity
      have h4 := mul_le_mul_of_nonneg_right hK2 h3
      linarith only [h1, h2, h4]
    · have h := abs_sub (F.ux t (Y t x)) (F.ux t y')
      have c1 : |F.ux t (Y t x)| ≤ k.K * (k.K * ε) := by
        unfold Approx.ux
        rw [abs_mul, abs_of_pos r0]
        exact mul_le_mul r2 b1 (abs_nonneg _) hK0.le
      have c2 : |F.ux t y'| ≤ k.K * (k.K * ε) := by
        unfold Approx.ux
        rw [abs_mul, abs_of_pos r0']
        exact mul_le_mul r4 b2 (abs_nonneg _) hK0.le
      have h' := mul_le_mul_of_nonneg_right hK2 hε.le
      linarith only [h, c1, c2, h']

private lemma rs_num {A θ θ' n X p R x : ℝ} {K : ℝ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) (hθ : K⁻¹ ≤ θ) (h1 : |R| ≤ K * ε * K) (h2 : |θ'| ≤ K * ε)
    (hA : 1 ≤ A) (hn0 : 0 ≤ n) (hn : n ≤ A ^ 2) (hX : 1 ≤ X) (h3 : |p| ≤ K * ε * X) (hx : x = R - 3 / 2 * (θ' / θ) + n * θ' / (2 * θ ^ 2) + p) :
    |x| ≤ 10 * K ^ 3 * ε * (A ^ 2 * X) := by
  have hK0 : 0 < K := by linarith
  have hθ0 : 0 < θ := (inv_pos.2 hK0).trans_le hθ
  have hi : θ⁻¹ ≤ K := inv_le_of_inv_le₀ hK0 hθ
  have hi0 : 0 < θ⁻¹ := inv_pos.2 hθ0
  have k1 : |θ' / θ| ≤ K * ε * K := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos hi0]
    exact mul_le_mul h2 hi hi0.le (by positivity)
  have k2 : |n * θ' / (2 * θ ^ 2)| ≤ A ^ 2 * (K * ε) * K ^ 2 := by
    have e : n * θ' / (2 * θ ^ 2) = n * θ' * (1 / 2 * θ⁻¹ ^ 2) := by
      field_simp
    rw [e, abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg (by positivity : 0 ≤ 1 / 2 * θ⁻¹ ^ 2)]
    have h4 := pow_le_pow_left₀ hi0.le hi 2
    exact mul_le_mul (mul_le_mul hn h2 (abs_nonneg _) (by positivity)) (by linarith [sq_nonneg θ⁻¹]) (by positivity) (by positivity)
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hAX : 1 ≤ A ^ 2 * X := one_le_mul_of_one_le_of_one_le hA2 hX
  have hK3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hK3' : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have m1 : K ^ 2 * ε * 1 ≤ K ^ 3 * ε * (A ^ 2 * X) := mul_le_mul (mul_le_mul_of_nonneg_right hK3 hε) hAX zero_le_one (by positivity)
  have m2 : K ^ 3 * ε * A ^ 2 ≤ K ^ 3 * ε * (A ^ 2 * X) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hX) (by positivity)
  have m3 : K * ε * X ≤ K ^ 3 * ε * (A ^ 2 * X) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK3' hε) (le_mul_of_one_le_left (by linarith) hA2) (by linarith) (by positivity)
  have t1 := abs_add_le (R - 3 / 2 * (θ' / θ) + n * θ' / (2 * θ ^ 2)) p
  have t2 := abs_add_le (R - 3 / 2 * (θ' / θ)) (n * θ' / (2 * θ ^ 2))
  have t3 := abs_sub R (3 / 2 * (θ' / θ))
  have t4 : |3 / 2 * (θ' / θ)| = 3 / 2 * |θ' / θ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [t4] at t3
  have t5 : 0 ≤ K ^ 3 * ε * (A ^ 2 * X) := by positivity
  rw [hx]
  linarith only [h1, h3, k1, k2, m1, m2, m3, t1, t2, t3, t5]

/-- The logarithmic derivatives of `F` in the mass coordinate and in the first component of the velocity. -/
theorem rs_logd (hF : IsApprox k T ε U F r) {L : ℝ} (hL1 : 1 ≤ L) (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    |deriv (fun z => F.gas t z c) y / F.gas t y c| ≤ 10 * k.K ^ 3 * ε * ang c ^ (k.q + 2) ∧
      |fderiv ℝ (F.gas t y) c e1 / F.gas t y c| ≤ 2 * (L * k.δ⁻¹ + 1) * k.K * ang c ^ (k.q + 1) := by
  have hK := hF.good.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hδ := hF.good.δ_pos
  obtain ⟨C, _, hgas⟩ := pf_gasle hF
  have hG := (hgas t ht y c).1
  have hA := one_le_ang c
  have hA0 := (ang_pos c).le
  have hX : 1 ≤ ang c ^ k.q := one_le_pow₀ hA
  have hnorm : ‖c‖ ≤ ang c := norm_le_ang c
  have hψ0 := hF.ψ_le t ht y c
  constructor
  · rw [(pf_dy hF ht y c).deriv, mul_div_cancel_left₀ _ hG.ne']
    have h1 := (pf_ρ hF ht y).2.2.2
    have h2 := (hF.first_θ t ht y).2
    have h3 : |deriv (fun z => F.ψ t z c) y| ≤ k.K * ε * ang c ^ k.q := by
      rw [(pf_ψd hF ht y c).2.deriv, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have k1 := hF.ψ_y t ht y c
      have k2 : k.K * ε ^ 2 * ang c ^ k.q ≤ k.K * ε * ang c ^ k.q := by
        have := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ k.K * ε * ang c ^ k.q)
        linarith only [this]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (k1.trans k2)
    have h4 := rs_num (x := pfE (F.ρ t y) (deriv (F.ρ t) y) (F.θ t y) (deriv (F.θ t) y) (‖c‖ ^ 2) (deriv (fun z => F.ψ t z c) y))
      hK hε.le (hF.box_θ t ht y).1 h1 h2 hA (sq_nonneg ‖c‖) (pow_le_pow_left₀ (norm_nonneg c) hnorm 2) hX h3 rfl
    refine h4.trans (le_of_eq ?_)
    ring
  · rw [(pf_dc hF ht y c).2, mul_div_cancel_left₀ _ hG.ne']
    have hR1 : 1 ≤ ε ^ (-k.b) := one_le_R hF.good.b_pos.le ⟨hε, hε1⟩
    have hRs : 0 < F.Rs := pf_Rs hF
    have hRs' : F.Rs⁻¹ ≤ k.δ⁻¹ := by
      rw [hF.radius]
      exact inv_anti₀ hδ (le_mul_of_one_le_right hδ.le hR1)
    have h1 : |fderiv ℝ (F.ψ t y) c e1| ≤ (L * F.Rs⁻¹ + 1) * (k.K * ε * ang c ^ k.q) :=
      pa_fderiv hL1 hL hRs (pa_psi₀_diff hF ht y) c e1 (stdBasis_norm 0) hψ0
    have h2 : (L * F.Rs⁻¹ + 1) ≤ L * k.δ⁻¹ + 1 := by
      have := mul_le_mul_of_nonneg_left hRs' (by linarith : 0 ≤ L)
      linarith
    have hLδ : 1 ≤ L * k.δ⁻¹ + 1 := by
      have : 0 < k.δ⁻¹ := inv_pos.2 hδ
      have : 0 ≤ L * k.δ⁻¹ := by positivity
      linarith
    have h3 : k.K * ε * ang c ^ k.q ≤ k.K * ang c ^ (k.q + 1) := by
      have k1 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ k.K * ang c ^ k.q)
      have k2 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ k.K * ang c ^ k.q)
      rw [pow_succ]
      linarith only [k1, k2]
    have h4 : |c 0 / F.θ t y| ≤ k.K * ang c ^ (k.q + 1) := by
      have hθ0 : 0 < F.θ t y := (inv_pos.2 hK0).trans_le (hF.box_θ t ht y).1
      have hi : (F.θ t y)⁻¹ ≤ k.K := inv_le_of_inv_le₀ hK0 (hF.box_θ t ht y).1
      have k1 : |c 0| ≤ ang c := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le c 0)).trans hnorm
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 hθ0)]
      have k2 := mul_le_mul k1 hi (inv_pos.2 hθ0).le hA0
      have k3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hA (by omega) : ang c ≤ ang c ^ (k.q + 1)) hK0.le
      linarith only [k2, k3]
    have h5 := mul_le_mul h2 h3 (by positivity) (by linarith)
    have h6 : 0 ≤ k.K * ang c ^ (k.q + 1) := by positivity
    have h7 := mul_le_mul_of_nonneg_right hLδ h6
    have h8 := abs_add_le (-(c 0 / F.θ t y)) (fderiv ℝ (F.ψ t y) c e1)
    rw [abs_neg] at h8
    linarith only [h1, h4, h5, h7, h8]

end Fields

/-- Density and flux of two gases, by the distance with the weight `⟨v⟩²`. -/
private lemma rs_mom {g h : Vec3 → ℝ} (hg : VelFin g) (hh : VelFin h) :
    |(∫ v, g v) - ∫ v, h v| ≤ (∫ v, ang v ^ 2 * |g v - h v|) ∧ |(∫ v, v 0 * g v) - ∫ v, v 0 * h v| ≤ ∫ v, ang v ^ 2 * |g v - h v| := by
  have hφ2 : ∀ v : Vec3, |ang v ^ 2| ≤ 1 * ang v ^ 2 := fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have hco : ∀ v : Vec3, |v 0| ≤ ang v := fun v => ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le v 0)).trans (norm_le_ang v)
  have hφ1 : ∀ v : Vec3, |v 0| ≤ 1 * ang v ^ 2 := fun v => by
    rw [one_mul]
    exact (hco v).trans (le_self_pow₀ (one_le_ang v) two_ne_zero)
  have mang := ErrDenseAux.measurable_ang.pow_const 2
  have m0 : Measurable fun v : Vec3 => v 0 := by fun_prop
  have i1 := velFin_int hg (φ := fun v => ang v ^ 2) mang zero_le_one hφ2
  have i2 := velFin_int hh (φ := fun v => ang v ^ 2) mang zero_le_one hφ2
  have iM : Integrable fun v => ang v ^ 2 * |g v - h v| := by
    refine (i1.sub i2).abs.congr (Filter.Eventually.of_forall fun v => ?_)
    show |ang v ^ 2 * g v - ang v ^ 2 * h v| = ang v ^ 2 * |g v - h v|
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ang v))]
  constructor
  · rw [← integral_sub hg.integrable hh.integrable, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le iM (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_ang v))
  · rw [← integral_sub (velFin_int hg m0 zero_le_one hφ1) (velFin_int hh m0 zero_le_one hφ1), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le iM (Filter.Eventually.of_forall fun v => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hco v).trans (le_self_pow₀ (one_le_ang v) two_ne_zero)) (abs_nonneg _)

private lemma rs_split {Dt Dy Dc a b aY bY v0 uA c0 ρ m ρb Qc G : ℝ} (hG : G ≠ 0) (hc : c0 = v0 - uA) :
    (Dt + (v0 * ρ - m) * Dy - (aY + (v0 - uA) * bY) * Dc) / G - Qc / G =
      (Dt + ρb * c0 * Dy - (a + c0 * b) * Dc - Qc) / G + ((v0 * ρ - m) - ρb * c0) * (Dy / G) - ((aY - a) + c0 * (bY - b)) * (Dc / G) := by
  rw [hc]
  field_simp
  ring

/-- Formula (4.6) with (A4) and the bound for `𝖱₁`, at a velocity of the ball. -/
theorem rs_point (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ),
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            0 ≤ r t ∧ ∀ v ∈ ballB (ε ^ (-b)) g,
              |F.logRate Y t x y' g v - Q (F.hat Y t x y').gas v / (F.hat Y t x y').gas v| ≤
                C * (ε * (Real.sqrt (velEnt g (F.hat Y t x y').gas) + |Approx.z Y ε t x y'|) + r t) * ang v ^ (q + 4) +
                C * (ε * (ε ^ (-b)) ^ q) * {w : Vec3 | δ / 2 * ε ^ (-b) ≤ ‖w - (F.hat Y t x y').S.u • e1‖}.indicator ang v := by
  obtain ⟨m, hm, B, K', hAdm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨L, hL1, hL⟩ := pa_smooth
  obtain ⟨κn, hκn, δn, hδn, Kn, hKn, hloc⟩ := loc_near (B := B) hm
  refine ⟨κn, hκn, δn, hδn, 0, fun A _ => ⟨(2 * ((q : ℝ) + 1))⁻¹, by positivity, fun b hb δ hδ => ?_⟩⟩
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hbq : b * q ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hb.2 (by linarith : 0 ≤ (q : ℝ) + 1)
    have h2 : (2 * ((q : ℝ) + 1))⁻¹ * ((q : ℝ) + 1) = 1 / 2 := by field_simp
    linarith [hb.1]
  by_cases hK : 1 ≤ K
  swap
  · exact ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, fun ε _ T U F r Y hF => absurd hF.good.one_le_K hK⟩
  have hK0 : 0 < K := by linarith
  obtain ⟨ε₁, hε₁, hloc⟩ := hloc K' q b hb.1 hbq
  obtain ⟨Cm, hCm, ε₂, hε₂, hmom⟩ := loc_moments (B := B) hm K' q hb.1 hbq
  obtain ⟨ε₃, hε₃, hpsi⟩ := psi_small K' q hb.1 hbq one_pos
  obtain ⟨W, hW⟩ : ∃ W, W = K + 2 := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ Wb, Wb = 1 + 2 * Kn + K := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by linarith
  have hWb1 : 1 ≤ Wb := by linarith
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ.1
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = K * W ^ q := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = K * Wb ^ q := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = 20 * W * K ^ 3 * Cm * W ^ (q + 3) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = 8 * (L * δ⁻¹ + 1) * K ^ 5 * W ^ (q + 2) := ⟨_, rfl⟩
  have p1 : 0 ≤ c1 := by rw [hc1]; positivity
  have p2 : 0 ≤ c2 := by rw [hc2]; positivity
  have p3 : 0 ≤ c3 := by rw [hc3]; positivity
  have p4 : 0 ≤ c4 := by rw [hc4]; positivity
  refine ⟨c1 + c2 + c3 + c4 + 1, by linarith, min ε₁ (min ε₂ ε₃), ⟨lt_min hε₁.1 (lt_min hε₂.1 hε₃.1), (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g hN
  have hε0 := hε.1
  have hε1 : ε ≤ 1 := hF.ε_le
  have hr : 0 ≤ r t := (pow_nonneg hε0.le _).trans (hF.r_lower t ht)
  refine ⟨hr, fun v hv => ?_⟩
  have hR1 : 1 ≤ ε ^ (-b) := one_le_R hb.1.le ⟨hε0, hε1⟩
  have hP := hAdm b δ T ε U F r Y hF t ht x y'
  obtain ⟨-, ⟨rb1, rb2⟩, hcen, -⟩ := hloc ε ⟨hε0, hε.2.trans (min_le_left _ _)⟩ δ hδ _ hP g hN.fin hN.near
  obtain ⟨-, he0, hM, -, -, -, -⟩ := hmom ε ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ δ _ hP g hN.fin
  have hψ1 := (hpsi ε ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ m B δ _ hP).1
  have hgasfun : (F.hat Y t x y').gas = fun w => F.gas t y' (w + -(F.u t (Y t x) • e1)) := by
    funext w
    rw [pf_hat hF ht Y x y' w, sub_eq_add_neg]
  obtain ⟨uA, huA⟩ : ∃ uA, uA = F.u t (Y t x) := ⟨_, rfl⟩
  have huK : |uA| ≤ K := by rw [huA]; exact hF.box_u t ht (Y t x)
  obtain ⟨d, hd⟩ : ∃ d, d = v - uA • e1 := ⟨_, rfl⟩
  have hd0 : d 0 = v 0 - uA := by rw [hd]; exact pf_sub_zero v uA
  -- the gas
  obtain ⟨Cg, _, hgp⟩ := pf_gasle hF
  have hG := (hgp t ht y' d).1
  have hgasv : (F.hat Y t x y').gas v = F.gas t y' d := by rw [hd, huA]; exact pf_hat hF ht Y x y' v
  have hQv : Q (F.hat Y t x y').gas v = Q (F.gas t y') d := by
    rw [hgasfun, Q_comp_add_right, ← sub_eq_add_neg, hd, huA]
  -- density and flux
  have hρb : (∫ w, (F.hat Y t x y').gas w) = F.ρ t y' := by
    rw [hgasfun]
    exact (integral_add_right_eq_self (F.gas t y') (-(F.u t (Y t x) • e1))).trans (hF.dens_eq t ht y')
  have hco1 : ∀ w : Vec3, |w 0| ≤ 1 + ‖w‖ := fun w => by
    have := (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le w 0)
    linarith
  have hmb : (∫ w, w 0 * (F.hat Y t x y').gas w) = uA * F.ρ t y' := by
    have h1 : (fun w : Vec3 => w 0 * (F.hat Y t x y').gas w) =
        fun w => (fun u : Vec3 => u 0 * F.gas t y' u + uA * F.gas t y' u) (w + -(uA • e1)) := by
      funext w
      have h2 : (w + -(uA • e1)) 0 = w 0 - uA := by rw [← sub_eq_add_neg]; exact pf_sub_zero w uA
      rw [hgasfun, ← huA]
      show w 0 * F.gas t y' (w + -(uA • e1)) = (w + -(uA • e1)) 0 * F.gas t y' (w + -(uA • e1)) + uA * F.gas t y' (w + -(uA • e1))
      rw [h2]
      ring
    have i1 : Integrable fun u : Vec3 => u 0 * F.gas t y' u := pf_int0 hF ht y' (by fun_prop) hco1
    have i2 : Integrable fun u : Vec3 => uA * F.gas t y' u := by
      have := pf_int0 hF ht y' (w := fun _ => (1 : ℝ)) continuous_const (fun c => by rw [abs_one]; linarith [norm_nonneg c])
      simp only [one_mul] at this
      exact this.const_mul uA
    rw [h1, integral_add_right_eq_self (fun u : Vec3 => u 0 * F.gas t y' u + uA * F.gas t y' u) (-(uA • e1)), integral_add i1 i2,
      integral_const_mul, hF.dens_eq t ht y', hF.mom_eq t ht y' 0, zero_add]
  have hvh : VelFin (F.hat Y t x y').gas := (loc_gas_facts hm hP.box hP.meas hψ1).1
  obtain ⟨hρd, hmd⟩ := rs_mom hN.fin hvh
  rw [hρb] at hρd
  rw [hmb] at hmd
  have hdens : dens g = ∫ w, g w := pf_dens g
  have hflux : massFlux g = ∫ w, w 0 * g w := pf_flux g
  rw [← hdens] at hρd
  rw [← hflux] at hmd
  obtain ⟨M, hMd⟩ : ∃ M, M = ∫ w, ang w ^ 2 * |g w - (F.hat Y t x y').gas w| := ⟨_, rfl⟩
  rw [← hMd] at hρd hmd hM
  obtain ⟨e, hed⟩ : ∃ e, e = velEnt g (F.hat Y t x y').gas := ⟨_, rfl⟩
  have he1 : e ≤ 1 := by rw [hed]; exact hN.near.le.trans hκn.2.le
  rw [← hed] at he0 hM ⊢
  have hes : e ≤ Real.sqrt e := by
    have s1 := Real.mul_self_sqrt he0
    have s2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr he1) (Real.sqrt_nonneg e)
    linarith only [s1, s2]
  have hM' : M ≤ 2 * Cm * Real.sqrt e := by
    have := mul_le_mul_of_nonneg_left hes (by linarith : 0 ≤ Cm)
    linarith only [hM, this]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hρd
  -- the weights
  have hA := one_le_ang d
  have hA0 := (ang_pos d).le
  have hV := one_le_ang v
  have hdn : ‖d‖ ≤ ‖v‖ + K := by
    have h1 := norm_sub_le v (uA • e1)
    have h2 : ‖(e1 : Vec3)‖ = 1 := stdBasis_norm 0
    rw [norm_smul, h2, mul_one, Real.norm_eq_abs, ← hd] at h1
    linarith
  have hang : ang d ≤ 1 + ‖d‖ := by
    have h1 := ang_sq d
    have h2 := norm_nonneg d
    nlinarith only [h1, h2, hA]
  have hdV : ang d ≤ W * ang v := by
    have h1 := norm_le_ang v
    have h2 := mul_le_mul_of_nonneg_left hV (by linarith : 0 ≤ K + 1)
    rw [hW]
    linarith only [hang, hdn, h1, h2]
  have hd0A : |d 0| ≤ ang d := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le d 0)).trans (norm_le_ang d)
  have hpowV : ∀ n ≤ q + 4, ang d ^ n ≤ W ^ n * ang v ^ (q + 4) := fun n hn => by
    have h1 := pow_le_pow_left₀ hA0 hdV n
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV hn) (by positivity))
  -- the logarithmic derivatives and the coefficients
  obtain ⟨hy1, hy2⟩ := rs_logd hF hL1 hL ht y' d
  obtain ⟨hk1, hk2⟩ := rs_coef hF ht Y x y'
  have hz0 : 0 ≤ Approx.z Y ε t x y' := le_min zero_le_one (mul_nonneg hε0.le (abs_nonneg _))
  rw [abs_of_nonneg hz0]
  obtain ⟨z, hz⟩ : ∃ z, z = Approx.z Y ε t x y' := ⟨_, rfl⟩
  rw [← hz] at hk1 hk2 hz0 ⊢
  have hres := hF.error t ht y' d
  have hsplit := rs_split (Dt := deriv (fun s => F.gas s y' d) t) (Dy := deriv (fun w => F.gas t w d) y') (Dc := fderiv ℝ (F.gas t y') d e1)
    (a := F.acc t y') (b := F.ux t y') (aY := F.acc t (Y t x)) (bY := F.ux t (Y t x)) (ρ := dens g) (m := massFlux g) (ρb := F.ρ t y')
    (Qc := Q (F.gas t y') d) hG.ne' hd0
  have hlog : F.logRate Y t x y' g v = (deriv (fun s => F.gas s y' d) t + (v 0 * dens g - massFlux g) * deriv (fun w => F.gas t w d) y' -
      (F.acc t (Y t x) + (v 0 - uA) * F.ux t (Y t x)) * fderiv ℝ (F.gas t y') d e1) / F.gas t y' d := by
    rw [hd, huA]
    rfl
  have hresid : deriv (fun s => F.gas s y' d) t + F.ρ t y' * d 0 * deriv (fun w => F.gas t w d) y' -
      (F.acc t y' + d 0 * F.ux t y') * fderiv ℝ (F.gas t y') d e1 - Q (F.gas t y') d = F.residual t y' d := rfl
  rw [hlog, hQv, hgasv, hsplit, hresid]
  -- the three terms
  have hX : 0 ≤ ang v ^ (q + 4) := pow_nonneg (by linarith) _
  have t1 : |F.residual t y' d / F.gas t y' d| ≤ c1 * r t * ang v ^ (q + 4) +
      c2 * (ε * (ε ^ (-b)) ^ q) * {w : Vec3 | δ / 2 * ε ^ (-b) ≤ ‖w - (F.hat Y t x y').S.u • e1‖}.indicator ang v := by
    rw [abs_div, abs_of_pos hG, div_le_iff₀ hG]
    refine hres.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hG.le
    show K * (r t + if F.Rs / 2 ≤ ‖d‖ then ε else 0) * ang d ^ q ≤ _
    have h1 : K * r t * ang d ^ q ≤ c1 * r t * ang v ^ (q + 4) := by
      have := mul_le_mul_of_nonneg_left (hpowV q (by omega)) (by positivity : 0 ≤ K * r t)
      rw [hc1]
      linarith only [this]
    have hRs : F.Rs = δ * ε ^ (-b) := hF.radius
    have hSu : (F.hat Y t x y').S.u = uA := huA.symm
    by_cases hi : F.Rs / 2 ≤ ‖d‖
    · have hmem : v ∈ {w : Vec3 | δ / 2 * ε ^ (-b) ≤ ‖w - (F.hat Y t x y').S.u • e1‖} := by
        show δ / 2 * ε ^ (-b) ≤ ‖v - (F.hat Y t x y').S.u • e1‖
        rw [hSu, ← hd]
        rw [hRs] at hi
        linarith only [hi]
      rw [ite_eq_left hi, Set.indicator_of_mem hmem]
      have h2 : ang d ≤ Wb * ε ^ (-b) := by
        have g1 : ‖v - bulkCenter g‖ ≤ ε ^ (-b) * bulkRadius g := mem_closedBall_iff_norm.1 hv
        have g2 := norm_le_norm_sub_add v (bulkCenter g)
        have g3 := mul_le_mul_of_nonneg_left rb2 (by linarith : 0 ≤ ε ^ (-b))
        have g4 := mul_le_mul_of_nonneg_left hR1 (by linarith : 0 ≤ 1 + Kn + K)
        rw [hWb]
        linarith only [hang, hdn, g1, g2, g3, g4, hcen]
      have h3 := pow_le_pow_left₀ hA0 h2 q
      rw [mul_pow] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ K * ε)
      have h5 : 0 ≤ c2 * (ε * (ε ^ (-b)) ^ q) := mul_nonneg p2 (by positivity)
      have h6 := mul_le_mul_of_nonneg_left hV h5
      rw [hc2] at h6 ⊢
      linarith only [h1, h4, h6]
    · rw [ite_eq_right hi, add_zero]
      have h5 : 0 ≤ c2 * (ε * (ε ^ (-b)) ^ q) * {w : Vec3 | δ / 2 * ε ^ (-b) ≤ ‖w - (F.hat Y t x y').S.u • e1‖}.indicator ang v :=
        mul_nonneg (mul_nonneg p2 (by positivity)) (Set.indicator_nonneg (fun w _ => (ang_pos w).le) v)
      linarith only [h1, h5]
  have t2 : |(v 0 * dens g - massFlux g - F.ρ t y' * d 0) * (deriv (fun w => F.gas t w d) y' / F.gas t y' d)| ≤
      c3 * (ε * Real.sqrt e) * ang v ^ (q + 4) := by
    have g1 : |v 0 * dens g - massFlux g - F.ρ t y' * d 0| ≤ W * M * ang d := by
      have e0 : v 0 * dens g - massFlux g - F.ρ t y' * d 0 = (dens g - F.ρ t y') * d 0 + (-(massFlux g - uA * F.ρ t y') + uA * (dens g - F.ρ t y')) := by
        rw [hd0]
        ring
      rw [e0]
      refine (abs_add_le _ _).trans ?_
      have g2 := abs_add_le (-(massFlux g - uA * F.ρ t y')) (uA * (dens g - F.ρ t y'))
      rw [abs_neg, abs_mul uA] at g2
      have g3 := mul_le_mul huK hρd (abs_nonneg _) hK0.le
      have g4 := mul_le_mul hρd hd0A (abs_nonneg _) hM0
      have g5 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (1 + K) * M)
      rw [abs_mul, hW]
      linarith only [g2, g3, g4, g5, hmd]
    have g6 : W * M * ang d ≤ W * (2 * Cm * Real.sqrt e) * ang d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by linarith)) hA0
    rw [abs_mul]
    have g7 := mul_le_mul (g1.trans g6) hy1 (abs_nonneg _) (by have := Real.sqrt_nonneg e; positivity)
    refine g7.trans ?_
    have g8 := mul_le_mul_of_nonneg_left (hpowV (q + 3) (by omega))
      (by have := Real.sqrt_nonneg e; positivity : 0 ≤ 20 * W * K ^ 3 * Cm * (ε * Real.sqrt e))
    have g9 : W * (2 * Cm * Real.sqrt e) * ang d * (10 * K ^ 3 * ε * ang d ^ (q + 2)) = 20 * W * K ^ 3 * Cm * (ε * Real.sqrt e) * ang d ^ (q + 3) := by ring
    refine le_of_eq_of_le g9 (g8.trans (le_of_eq ?_))
    rw [hc3]
    ring
  have t3 : |(F.acc t (Y t x) - F.acc t y' + d 0 * (F.ux t (Y t x) - F.ux t y')) * (fderiv ℝ (F.gas t y') d e1 / F.gas t y' d)| ≤
      c4 * (ε * z) * ang v ^ (q + 4) := by
    have hEz : 0 ≤ 2 * K ^ 4 * ε * z := by positivity
    have g1 : |F.acc t (Y t x) - F.acc t y' + d 0 * (F.ux t (Y t x) - F.ux t y')| ≤ 2 * (2 * K ^ 4 * ε * z) * ang d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have g2 := mul_le_mul hd0A hk2 (abs_nonneg _) hA0
      have g3 := mul_le_mul_of_nonneg_left hA hEz
      linarith only [hk1, g2, g3]
    rw [abs_mul]
    have g7 := mul_le_mul g1 hy2 (abs_nonneg _) (by positivity)
    refine g7.trans ?_
    have g8 := mul_le_mul_of_nonneg_left (hpowV (q + 2) (by omega)) (by positivity : 0 ≤ 8 * (L * δ⁻¹ + 1) * K ^ 5 * (ε * z))
    have g9 : 2 * (2 * K ^ 4 * ε * z) * ang d * (2 * (L * δ⁻¹ + 1) * K * ang d ^ (q + 1)) = 8 * (L * δ⁻¹ + 1) * K ^ 5 * (ε * z) * ang d ^ (q + 2) := by ring
    refine le_of_eq_of_le g9 (g8.trans (le_of_eq ?_))
    rw [hc4]
    ring
  have s1 := abs_sub (F.residual t y' d / F.gas t y' d + (v 0 * dens g - massFlux g - F.ρ t y' * d 0) * (deriv (fun w => F.gas t w d) y' / F.gas t y' d))
    ((F.acc t (Y t x) - F.acc t y' + d 0 * (F.ux t (Y t x) - F.ux t y')) * (fderiv ℝ (F.gas t y') d e1 / F.gas t y' d))
  have s2 := abs_add_le (F.residual t y' d / F.gas t y' d) ((v 0 * dens g - massFlux g - F.ρ t y' * d 0) * (deriv (fun w => F.gas t w d) y' / F.gas t y' d))
  refine s1.trans ?_
  obtain ⟨I, hI⟩ : ∃ I, I = {w : Vec3 | δ / 2 * ε ^ (-b) ≤ ‖w - (F.hat Y t x y').S.u • e1‖}.indicator ang v := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; exact Set.indicator_nonneg (fun w _ => (ang_pos w).le) v
  rw [← hI] at t1 ⊢
  have hRq : 0 ≤ ε * (ε ^ (-b)) ^ q := by positivity
  have w1 : 0 ≤ r t * ang v ^ (q + 4) := mul_nonneg hr hX
  have w2 : 0 ≤ ε * Real.sqrt e * ang v ^ (q + 4) := mul_nonneg (mul_nonneg hε0.le (Real.sqrt_nonneg e)) hX
  have w3 : 0 ≤ ε * z * ang v ^ (q + 4) := mul_nonneg (mul_nonneg hε0.le hz0) hX
  have w4 : 0 ≤ ε * (ε ^ (-b)) ^ q * I := mul_nonneg hRq hI0
  have v1 := mul_nonneg (by linarith : 0 ≤ c2 + c3 + c4 + 1) w1
  have v2 := mul_nonneg (by linarith : 0 ≤ c1 + c2 + c4 + 1) w2
  have v3 := mul_nonneg (by linarith : 0 ≤ c1 + c2 + c3 + 1) w3
  have v4 := mul_nonneg (by linarith : 0 ≤ c1 + c3 + c4 + 1) w4
  linarith only [s2, t1, t2, t3, v1, v2, v3, v4]

end HilbertExpansion
