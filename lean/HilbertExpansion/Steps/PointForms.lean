-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointFormsA

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# The two forms of `𝖩` (Lemma 4.1) and the bounds for the reference
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

set_option maxHeartbeats 1600000

/-! ### The definitions of the first project in the form that is used here -/

theorem pf_e1_zero : (e1 : Vec3) 0 = 1 := by
  first
    | (simp [e1]; done)
    | (simp [e1, stdBasis]; done)
    | (unfold e1 stdBasis; simp; done)
    | (norm_num [e1]; done)
    | rfl
    | (unfold e1; simp; done)

theorem pf_sub_zero (v : Vec3) (a : ℝ) : (v - a • e1) 0 = v 0 - a := by
  have h := pf_e1_zero
  first
    | (simp [h]; done)
    | (rw [PiLp.sub_apply, PiLp.smul_apply, h, smul_eq_mul, mul_one]; done)
    | (simp [e1]; done)

private lemma pf_inner_e1 (c : Vec3) : inner ℝ c (e1 : Vec3) = c 0 := by
  first
    | (have a1 : (e1 : Vec3) 1 = 0 := by
         first
           | (simp [e1, stdBasis]; done)
           | (simp [e1]; done)
           | (unfold e1 stdBasis; simp; done)
           | rfl
       have a2 : (e1 : Vec3) 2 = 0 := by
         first
           | (simp [e1, stdBasis]; done)
           | (simp [e1]; done)
           | (unfold e1 stdBasis; simp; done)
           | rfl
       rw [PiLp.inner_apply, Fin.sum_univ_three, pf_e1_zero, a1, a2]
       simp
       done)
    | (show inner ℝ c (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = c 0
       rw [EuclideanSpace.inner_single_right]
       simp
       done)
    | (simp [e1]; done)
    | (unfold e1 stdBasis; rw [EuclideanSpace.inner_single_right]; simp; done)
    | (simp [e1, stdBasis]; done)
    | (simp [e1, stdBasis, PiLp.inner_apply, Fin.sum_univ_three]; done)
    | (simp [e1, stdBasis, EuclideanSpace.inner_single_right]; done)
    | (simp [e1, PiLp.inner_apply, Fin.sum_univ_three]; done)
    | (simp [e1, EuclideanSpace.inner_single_right]; done)
    | (unfold e1; simp [PiLp.inner_apply, Fin.sum_univ_succ]; done)

private lemma pf_ang (v : Vec3) : ang v ≤ 1 + ‖v‖ ∧ ‖v‖ ≤ ang v ∧ 1 ≤ ang v := by
  have h0 := norm_nonneg v
  have h1 : 1 ≤ ang v := (one_le_angCut 0 v).trans (angCut_le_ang 0 v)
  first
    | (refine ⟨?_, ?_, h1⟩
       · unfold ang
         exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [h0]⟩
       · unfold ang
         exact Real.le_sqrt_of_sq_le (by nlinarith only [h0]))
    | (have e : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
         first
           | rfl
           | (simp [ang]; done)
           | (simp [ang, Real.sqrt_eq_rpow]; done)
           | (simp [ang, add_comm]; done)
           | (simp [ang, Real.sqrt_eq_rpow, add_comm]; done)
       rw [e] at h1 ⊢
       exact ⟨Real.sqrt_le_iff.2 ⟨by linarith only [h0], by nlinarith only [h0]⟩,
         Real.le_sqrt_of_sq_le (by linarith only), h1⟩)

theorem pf_dens (g : Vec3 → ℝ) : dens g = ∫ v, g v := by
  first
    | rfl
    | (simp [dens]; done)

theorem pf_flux (g : Vec3 → ℝ) : massFlux g = ∫ v, v 0 * g v := by
  first
    | rfl
    | (simp only [massFlux, mul_comm]; done)
    | (unfold massFlux; refine integral_congr_ae (Eventually.of_forall fun v => ?_); simp only []; ring)

private lemma pf_state (S : State) (v : Vec3) : S.gas v = maxwellian S.ρ (S.u • e1) S.θ v := by
  first
    | rfl
    | (simp [State.gas]; done)

private lemma pf_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    maxwellian ρ U θ v = Real.exp (Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ)) := by
  have h2 : 0 < 2 * Real.pi * θ := by positivity
  have p1 : (2 * Real.pi * θ) ^ (3 / 2 : ℝ) = Real.exp (3 / 2 * Real.log (2 * Real.pi * θ)) := by
    rw [Real.rpow_def_of_pos h2, mul_comm (Real.log _)]
  have p2 : (2 * Real.pi * θ) ^ (-(3 / 2) : ℝ) = (Real.exp (3 / 2 * Real.log (2 * Real.pi * θ)))⁻¹ := by
    rw [Real.rpow_neg h2.le, p1]
  have key : Real.exp (Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ)) =
      ρ * (Real.exp (3 / 2 * Real.log (2 * Real.pi * θ)))⁻¹ * Real.exp (-(‖v - U‖ ^ 2 / (2 * θ))) := by
    rw [show Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ) =
      Real.log ρ + -(3 / 2 * Real.log (2 * Real.pi * θ)) + -(‖v - U‖ ^ 2 / (2 * θ)) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hρ, Real.exp_neg (3 / 2 * Real.log (2 * Real.pi * θ))]
  rw [key]
  first
    | (simp only [maxwellian, neg_div, p1, p2, div_eq_mul_inv ρ]; done)
    | (simp only [maxwellian, neg_div, p1, p2]; ring)
    | (simp only [maxwellian, neg_div, neg_mul, p1, p2, one_div]; ring_nf; done)
    | (unfold maxwellian; rw [p1]; field_simp; done)
    | (unfold maxwellian; rw [p1]; ring_nf; done)
    | (unfold maxwellian; rw [p2]; ring_nf; done)
    | (have p3 : Real.sqrt (2 * Real.pi * θ) ^ 3 = Real.exp (3 / 2 * Real.log (2 * Real.pi * θ)) := by
         rw [← p1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
         norm_num
       simp only [maxwellian, neg_div, p3]
       ring)

private lemma pf_rel {a : ℝ} (ha : 0 ≤ a) (l : ℝ) :
    relDensity a (Real.exp l) = a * Real.log a - a * l - a + Real.exp l := by
  first
    | (rcases ha.eq_or_lt with h | h
       · subst h
         simp [relDensity]
       · simp only [relDensity]
         rw [Real.log_div h.ne' (Real.exp_pos l).ne', Real.log_exp]
         ring)
    | (simp only [relDensity, Real.log_exp]; ring; done)
    | (rcases ha.eq_or_lt with h | h
       · rw [← h]
         simp [relDensity]
       · have e : Real.log (a / Real.exp l) = Real.log a - l := by
           rw [Real.log_div h.ne' (Real.exp_pos l).ne', Real.log_exp]
         simp [relDensity, e, h.ne']
         ring)

private lemma pf_abs_add (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith only [neg_abs_le a, neg_abs_le b], by linarith only [le_abs_self a, le_abs_self b]⟩

private lemma pf_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith only [neg_abs_le a, le_abs_self b], by linarith only [le_abs_self a, neg_abs_le b]⟩

/-! ### Integrable functions with their integrals -/

private abbrev HI (f : Vec3 → ℝ) (I : ℝ) : Prop := Integrable f volume ∧ ∫ v, f v = I

private lemma HI_add {f g : Vec3 → ℝ} {I J : ℝ} (hf : HI f I) (hg : HI g J) : HI (fun v => f v + g v) (I + J) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1, hf.2, hg.2]

private lemma HI_sub {f g : Vec3 → ℝ} {I J : ℝ} (hf : HI f I) (hg : HI g J) : HI (fun v => f v - g v) (I - J) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2]

private lemma HI_mul {f : Vec3 → ℝ} {I : ℝ} (hf : HI f I) (a : ℝ) : HI (fun v => a * f v) (a * I) := by
  refine ⟨hf.1.const_mul a, ?_⟩
  rw [integral_const_mul, hf.2]

private lemma HI_congr {f g : Vec3 → ℝ} {I J : ℝ} (hf : HI f I) (h : ∀ v, f v = g v) (hI : I = J) : HI g J := by
  have e : f = g := funext h
  rw [← e, ← hI]
  exact hf

private lemma HI_shift {f : Vec3 → ℝ} {I : ℝ} (hf : HI f I) (a : Vec3) : HI (fun v => f (v - a)) I := by
  refine ⟨hf.1.comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self f a, hf.2]

/-! ### Differentiation under the integral, also at the end of an interval -/

private lemma pf_param {S : Set ℝ} (hS : Convex ℝ S) {t : ℝ} (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t)
    {f D : ℝ → Vec3 → ℝ} {b : Vec3 → ℝ} {r : ℝ → ℝ} {r' : ℝ}
    (hd : ∀ s ∈ S, ∀ c, HasDerivAt (fun s => f s c) (D s c) s) (hb : ∀ s ∈ S, ∀ c, |D s c| ≤ b c)
    (ib : Integrable b volume) (hf : ∀ s ∈ S, Integrable (f s) volume) (hD : AEStronglyMeasurable (D t) volume)
    (hr : ∀ s ∈ S, ∫ c, f s c = r s) (hr' : HasDerivAt r r' t) : HI (D t) r' := by
  first
    | (refine ⟨ib.mono' hD (Eventually.of_forall fun c => (Real.norm_eq_abs _).le.trans (hb t ht c)), ?_⟩
       have lip : ∀ s ∈ S, ∀ c, |f s c - f t c| ≤ b c * |s - t| := by
         intro s hs c
         have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => f s c) (f' := fun s => D s c)
           (C := b c) (fun z hz => (hd z hz c).hasDerivWithinAt)
           (fun z hz => (Real.norm_eq_abs _).le.trans (hb z hz c)) hS ht hs
         simpa only [Real.norm_eq_abs] using h
       have h1 : HasDerivWithinAt r (∫ c, D t c) S t := by
         rw [hasDerivWithinAt_iff_tendsto_slope]
         have e : (fun s => ∫ c, (s - t)⁻¹ * (f s c - f t c)) =ᶠ[𝓝[S \ {t}] t] slope r t := by
           filter_upwards [self_mem_nhdsWithin] with s hs
           rw [integral_const_mul, integral_sub (hf s hs.1) (hf t ht), hr s hs.1, hr t ht]
           simp [slope]
         refine Tendsto.congr' e ?_
         refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ ib ?_
         · filter_upwards [self_mem_nhdsWithin] with s hs
           exact (((hf s hs.1).sub (hf t ht)).const_mul _).aestronglyMeasurable
         · filter_upwards [self_mem_nhdsWithin] with s hs
           refine Eventually.of_forall fun c => ?_
           have hne : s - t ≠ 0 := sub_ne_zero.2 fun h => hs.2 (mem_singleton_iff.2 h)
           have hpos : 0 < |s - t| := abs_pos.2 hne
           rw [Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_le_iff₀ hpos, mul_comm]
           exact lip s hs.1 c
         · refine Eventually.of_forall fun c => ?_
           have h2 := (hasDerivAt_iff_tendsto_slope.1 (hd t ht c)).mono_left
             (nhdsWithin_mono t (show S \ {t} ⊆ {t}ᶜ by
               first
                 | exact fun z hz => hz.2
                 | simp))
           refine h2.congr fun s => ?_
           simp [slope]
       exact hu.eq_deriv S h1 hr'.hasDerivWithinAt)

/-! ### Slices of smooth functions -/

private lemma pf_slice {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    DifferentiableAt ℝ (fun s => f s y) t ∧ DifferentiableAt ℝ (f t) y := by
  first
    | (have hd : DifferentiableAt ℝ (Function.uncurry f) (t, y) := h.differentiableAt two_ne_zero
       constructor
       · have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
         have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hd.hasFDerivAt h1
         exact h2.differentiableAt
       · have h1 : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
         have h2 := HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (t, z)) y hd.hasFDerivAt h1
         exact h2.differentiableAt)

/-- The slices of `ψ⁰` with their derivatives. -/
private lemma pf_slice3 {f : ℝ → ℝ → Vec3 → ℝ} {t y : ℝ}
    (h : ∀ c, ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 q.1.2 q.2) ((t, y), c)) :
    (∀ c, DifferentiableAt ℝ (fun s => f s y c) t) ∧ (∀ c, DifferentiableAt ℝ (fun z => f t z c) y) ∧
    Continuous (fun c => deriv (fun s => f s y c) t) ∧ Continuous (fun c => deriv (fun z => f t z c) y) ∧
    ContDiff ℝ 1 (f t y) := by
  first
    | (obtain ⟨φ, hφ⟩ : ∃ φ : (ℝ × ℝ) × Vec3 → ℝ, φ = fun q => f q.1.1 q.1.2 q.2 := ⟨_, rfl⟩
       rw [← hφ] at h
       have hd : ∀ c, HasFDerivAt φ (fderiv ℝ φ ((t, y), c)) ((t, y), c) := fun c =>
         ((h c).differentiableAt one_ne_zero).hasFDerivAt
       have a1 : ∀ c, HasDerivAt (fun s => f s y c) (fderiv ℝ φ ((t, y), c) (((1 : ℝ), (0 : ℝ)), (0 : Vec3))) t := by
         intro c
         have h1 : HasDerivAt (fun s : ℝ => ((s, y), c)) (((1 : ℝ), (0 : ℝ)), (0 : Vec3)) t :=
           ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).prodMk (hasDerivAt_const t c)
         have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, y), c)) t (hd c) h1
         rw [hφ] at h2 ⊢
         exact h2
       have a2 : ∀ c, HasDerivAt (fun z => f t z c) (fderiv ℝ φ ((t, y), c) (((0 : ℝ), (1 : ℝ)), (0 : Vec3))) y := by
         intro c
         have h1 : HasDerivAt (fun z : ℝ => ((t, z), c)) (((0 : ℝ), (1 : ℝ)), (0 : Vec3)) y :=
           ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y c)
         have h2 := HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((t, z), c)) y (hd c) h1
         rw [hφ] at h2 ⊢
         exact h2
       have hc : Continuous fun c : Vec3 => fderiv ℝ φ ((t, y), c) := by
         refine continuous_iff_continuousAt.2 fun c => ?_
         have h3 : ContinuousAt (fderiv ℝ φ) ((t, y), c) :=
           ((h c).fderiv_right (m := 0) (by norm_num)).continuousAt
         exact ContinuousAt.comp (f := fun c : Vec3 => ((t, y), c)) h3 (Continuous.continuousAt (by fun_prop))
       refine ⟨fun c => (a1 c).differentiableAt, fun c => (a2 c).differentiableAt, ?_, ?_, ?_⟩
       · have e : (fun c => deriv (fun s => f s y c) t) =
             fun c => fderiv ℝ φ ((t, y), c) (((1 : ℝ), (0 : ℝ)), (0 : Vec3)) := funext fun c => (a1 c).deriv
         rw [e]
         exact hc.clm_apply continuous_const
       · have e : (fun c => deriv (fun z => f t z c) y) =
             fun c => fderiv ℝ φ ((t, y), c) (((0 : ℝ), (1 : ℝ)), (0 : Vec3)) := funext fun c => (a2 c).deriv
         rw [e]
         exact hc.clm_apply continuous_const
       · refine contDiff_iff_contDiffAt.2 fun c => ?_
         have h4 : ContDiffAt ℝ 1 (fun c : Vec3 => ((t, y), c)) c := contDiffAt_const.prodMk contDiffAt_id
         have h5 := ContDiffAt.comp (f := fun c : Vec3 => ((t, y), c)) c (h c) h4
         rw [hφ] at h5
         exact h5)

/-! ### The cut-off -/

private lemma pf_cut {Rs : ℝ} (hR : 0 < Rs) : ContDiff ℝ 1 fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs) := by
  first
    | (refine contDiff_iff_contDiffAt.2 fun c => ?_
       by_cases hc : c = 0
       · have e : (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs)) =ᶠ[𝓝 c] fun _ => (1 : ℝ) := by
           rw [hc]
           filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hR] with x hx
           refine Real.smoothTransition.one_of_one_le ?_
           have h1 : ‖x‖ < Rs := by simpa using hx
           have h2 : ‖x‖ / Rs ≤ 1 := (div_le_one hR).2 h1.le
           linarith only [h2]
         exact contDiffAt_const.congr_of_eventuallyEq e
       · have h1 : ContDiffAt ℝ 1 (fun c : Vec3 => 2 - ‖c‖ / Rs) c :=
           contDiffAt_const.sub ((contDiffAt_norm ℝ hc).div_const Rs)
         have h2 : ContDiffAt ℝ 1 Real.smoothTransition (2 - ‖c‖ / Rs) :=
           by
             first
               | exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt
               | exact_mod_cast (Real.smoothTransition.contDiff (n := 1)).contDiffAt
               | simpa using (Real.smoothTransition.contDiffAt (x := 2 - ‖c‖ / Rs) (n := 1))
               | fun_prop
         exact ContDiffAt.comp (f := fun c : Vec3 => 2 - ‖c‖ / Rs) c h2 h1)

private lemma pf_cut_abs (Rs : ℝ) (c : Vec3) : |Real.smoothTransition (2 - ‖c‖ / Rs)| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma pf_cut_zero {Rs : ℝ} (hR : 0 < Rs) {c : Vec3} (hc : 2 * Rs ≤ ‖c‖) : Real.smoothTransition (2 - ‖c‖ / Rs) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 2 ≤ ‖c‖ / Rs := (le_div_iff₀ hR).2 hc
  linarith only [h]

/-! ### The fields -/

section Fields

variable {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}

theorem pf_Rs (hF : IsApprox k T ε U F r) : 0 < F.Rs := by
  rw [hF.radius]
  exact mul_pos hF.good.δ_pos (Real.rpow_pos_of_pos hF.ε_pos _)

theorem pf_K (hF : IsApprox k T ε U F r) : 0 < k.K := lt_of_lt_of_le one_pos hF.good.one_le_K

theorem pf_pos (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    0 < F.τ t y ∧ 0 < F.ρ t y ∧ 0 < F.θ t y := by
  have hi : 0 < k.K⁻¹ := inv_pos.2 (pf_K hF)
  have h1 : 0 < F.τ t y := hi.trans_le (hF.box_τ t ht y).1
  refine ⟨h1, ?_, hi.trans_le (hF.box_θ t ht y).1⟩
  unfold Approx.ρ
  exact inv_pos.2 h1

theorem pf_ρ (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    HasDerivAt (fun s => F.ρ s y) (deriv (fun s => F.ρ s y) t) t ∧ HasDerivAt (F.ρ t) (deriv (F.ρ t) y) y ∧
    |deriv (fun s => F.ρ s y) t / F.ρ t y| ≤ k.K * ε * k.K ∧ |deriv (F.ρ t) y / F.ρ t y| ≤ k.K * ε * k.K := by
  first
    | (obtain ⟨h1, h2⟩ := pf_slice (hF.smooth_τ t ht y)
       have hp := (pf_pos hF ht y).1
       have a1 : HasDerivAt (fun s => F.ρ s y) (-(deriv (fun s => F.τ s y) t) / F.τ t y ^ 2) t := h1.hasDerivAt.inv hp.ne'
       have a2 : HasDerivAt (F.ρ t) (-(deriv (F.τ t) y) / F.τ t y ^ 2) y := h2.hasDerivAt.inv hp.ne'
       have hi : (F.τ t y)⁻¹ ≤ k.K := inv_le_of_inv_le₀ (pf_K hF) (hF.box_τ t ht y).1
       have hKε : 0 ≤ k.K * ε := (mul_pos (pf_K hF) hF.ε_pos).le
       have key : ∀ d : ℝ, |d| ≤ k.K * ε → |-d / F.τ t y ^ 2 / F.ρ t y| ≤ k.K * ε * k.K := by
         intro d hd
         have e : -d / F.τ t y ^ 2 / F.ρ t y = -(d * (F.τ t y)⁻¹) := by
           unfold Approx.ρ
           have h0 := hp.ne'
           first
             | (field_simp; done)
             | (field_simp; ring)
             | (rw [div_inv_eq_mul, div_eq_mul_inv, ← inv_pow]
                linear_combination (-(d * (F.τ t y)⁻¹)) * mul_inv_cancel₀ h0)
         rw [e, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hp)]
         exact mul_le_mul hd hi (inv_pos.2 hp).le hKε
       refine ⟨a1.differentiableAt.hasDerivAt, a2.differentiableAt.hasDerivAt, ?_, ?_⟩
       · rw [a1.deriv]
         exact key _ (hF.first_τ t ht y).1
       · rw [a2.deriv]
         exact key _ (hF.first_τ t ht y).2)

theorem pf_θ (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    HasDerivAt (fun s => F.θ s y) (deriv (fun s => F.θ s y) t) t ∧ HasDerivAt (F.θ t) (deriv (F.θ t) y) y :=
  ⟨(pf_slice (hF.smooth_θ t ht y)).1.hasDerivAt, (pf_slice (hF.smooth_θ t ht y)).2.hasDerivAt⟩

/-- The derivatives of `ψ` in the parameters. -/
theorem pf_ψd (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    HasDerivAt (fun s => F.ψ s y c) (Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun s => F.ψ₀ s y c) t) t ∧
    HasDerivAt (fun z => F.ψ t z c) (Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun z => F.ψ₀ t z c) y) y := by
  obtain ⟨h1, h2, -, -, -⟩ := pf_slice3 (f := F.ψ₀) (hF.smooth_ψ t ht y)
  unfold Approx.ψ
  exact ⟨(h1 c).hasDerivAt.const_mul _, (h2 c).hasDerivAt.const_mul _⟩

/-- `ψ` and its derivatives are continuous and bounded functions of `c`. -/
private lemma pf_ψc (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    ContDiff ℝ 1 (F.ψ t y) ∧ Continuous (fun c => deriv (fun s => F.ψ s y c) t) ∧
    Continuous (fun c => deriv (fun z => F.ψ t z c) y) ∧ Continuous (fun c => fderiv ℝ (F.ψ t y) c e1) ∧
    ∃ P : ℝ, ∀ c, |fderiv ℝ (F.ψ t y) c e1| ≤ P := by
  first
    | (obtain ⟨-, -, h3, h4, h5⟩ := pf_slice3 (f := F.ψ₀) (hF.smooth_ψ t ht y)
       have hR := pf_Rs hF
       have hχ := pf_cut hR
       have b1 : ContDiff ℝ 1 (F.ψ t y) := by
         have h := hχ.mul h5
         exact h
       have b2 : Continuous (fun c => deriv (fun s => F.ψ s y c) t) := by
         have e : (fun c => deriv (fun s => F.ψ s y c) t) =
             fun c => Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun s => F.ψ₀ s y c) t :=
           funext fun c => (pf_ψd hF ht y c).1.deriv
         rw [e]
         exact hχ.continuous.mul h3
       have b3 : Continuous (fun c => deriv (fun z => F.ψ t z c) y) := by
         have e : (fun c => deriv (fun z => F.ψ t z c) y) =
             fun c => Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun z => F.ψ₀ t z c) y :=
           funext fun c => (pf_ψd hF ht y c).2.deriv
         rw [e]
         exact hχ.continuous.mul h4
       have b4 : Continuous (fun c => fderiv ℝ (F.ψ t y) c e1) :=
         (b1.continuous_fderiv one_ne_zero).clm_apply continuous_const
       have hs : HasCompactSupport (F.ψ t y) := by
         refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * F.Rs)) fun c hc => ?_
         have h6 : 2 * F.Rs < ‖c‖ := by simpa using hc
         unfold Approx.ψ
         rw [pf_cut_zero hR h6.le, zero_mul]
       have hs' : HasCompactSupport (fun c => fderiv ℝ (F.ψ t y) c e1) := hs.fderiv_apply (𝕜 := ℝ) e1
       obtain ⟨P, hP⟩ := b4.bounded_above_of_compact_support hs'
       exact ⟨b1, b2, b3, b4, P, fun c => (Real.norm_eq_abs _).ge.trans (hP c)⟩)

/-- The bounds (A2) for `ψ`, uniformly in the parameters. -/
private lemma pf_ψb (hF : IsApprox k T ε U F r) : ∃ P ≥ (0 : ℝ), ∀ t ∈ Icc 0 (T / ε), ∀ (y : ℝ) (c : Vec3),
    |F.ψ t y c| ≤ P ∧ |deriv (fun s => F.ψ s y c) t| ≤ P * (1 + ‖c‖) ^ k.q ∧
      |deriv (fun z => F.ψ t z c) y| ≤ P * (1 + ‖c‖) ^ k.q := by
  first
    | (have hR := pf_Rs hF
       have hK := pf_K hF
       have hε := hF.ε_pos
       refine ⟨k.K * ε * (1 + 2 * F.Rs) ^ k.q + k.K * ε * (ε + 1) + k.K * ε ^ 2, by positivity, fun t ht y c => ?_⟩
       have hχ := pf_cut_abs F.Rs c
       have ha := (pf_ang c).1
       have ha0 : 0 ≤ ang c := zero_le_one.trans (pf_ang c).2.2
       have hpq : ang c ^ k.q ≤ (1 + ‖c‖) ^ k.q := pow_le_pow_left₀ ha0 ha _
       have hp0 : 0 ≤ (1 + ‖c‖) ^ k.q := by positivity
       have q1 : 0 ≤ k.K * ε * (1 + 2 * F.Rs) ^ k.q := by positivity
       have q2 : 0 ≤ k.K * ε * (ε + 1) := by positivity
       have q3 : 0 ≤ k.K * ε ^ 2 := by positivity
       refine ⟨?_, ?_, ?_⟩
       · by_cases hc : 2 * F.Rs ≤ ‖c‖
         · unfold Approx.ψ
           rw [pf_cut_zero hR hc, zero_mul, abs_zero]
           linarith only [q1, q2, q3]
         · have hc' : ‖c‖ ≤ 2 * F.Rs := (not_le.1 hc).le
           have h1 : |F.ψ₀ t y c| ≤ k.K * ε * ang c ^ k.q :=
             (le_add_of_nonneg_right (norm_nonneg _)).trans (hF.ψ_le t ht y c)
           have h2 : ang c ^ k.q ≤ (1 + 2 * F.Rs) ^ k.q :=
             pow_le_pow_left₀ ha0 (ha.trans (by linarith only [hc'])) _
           have h3 : |F.ψ t y c| ≤ |F.ψ₀ t y c| := by
             unfold Approx.ψ
             rw [abs_mul]
             exact mul_le_of_le_one_left (abs_nonneg _) hχ
           have h4 : k.K * ε * ang c ^ k.q ≤ k.K * ε * (1 + 2 * F.Rs) ^ k.q :=
             mul_le_mul_of_nonneg_left h2 (by positivity)
           linarith only [h1, h3, h4, q2, q3]
       · rw [(pf_ψd hF ht y c).1.deriv, abs_mul]
         have h1 := hF.ψ_t t ht y c
         have h2 : Real.exp (-(k.c * t)) ≤ 1 :=
           Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hF.good.c_pos.le ht.1))
         have h3 : k.K * ε * (ε + Real.exp (-(k.c * t))) ≤ k.K * ε * (ε + 1) :=
           mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity)
         have h4 : k.K * ε * (ε + Real.exp (-(k.c * t))) * ang c ^ k.q ≤ k.K * ε * (ε + 1) * (1 + ‖c‖) ^ k.q :=
           mul_le_mul h3 hpq (by positivity) q2
         have h5 := mul_le_of_le_one_left (abs_nonneg (deriv (fun s => F.ψ₀ s y c) t)) hχ
         have h6 : k.K * ε * (ε + 1) * (1 + ‖c‖) ^ k.q ≤
             (k.K * ε * (1 + 2 * F.Rs) ^ k.q + k.K * ε * (ε + 1) + k.K * ε ^ 2) * (1 + ‖c‖) ^ k.q :=
           mul_le_mul_of_nonneg_right (by linarith only [q1, q3]) hp0
         linarith only [h1, h4, h5, h6]
       · rw [(pf_ψd hF ht y c).2.deriv, abs_mul]
         have h1 := hF.ψ_y t ht y c
         have h4 : k.K * ε ^ 2 * ang c ^ k.q ≤ k.K * ε ^ 2 * (1 + ‖c‖) ^ k.q := mul_le_mul_of_nonneg_left hpq q3
         have h5 := mul_le_of_le_one_left (abs_nonneg (deriv (fun z => F.ψ₀ t z c) y)) hχ
         have h6 : k.K * ε ^ 2 * (1 + ‖c‖) ^ k.q ≤
             (k.K * ε * (1 + 2 * F.Rs) ^ k.q + k.K * ε * (ε + 1) + k.K * ε ^ 2) * (1 + ‖c‖) ^ k.q :=
           mul_le_mul_of_nonneg_right (by linarith only [q1, q2]) hp0
         linarith only [h1, h4, h5, h6])

/-! ### The logarithm of the reference -/

/-- `F = e^ℓ`. -/
private lemma pf_gas {s y : ℝ} (h1 : 0 < F.ρ s y) (h2 : 0 < F.θ s y) (c : Vec3) :
    F.gas s y c = Real.exp (Real.log (F.ρ s y) - 3 / 2 * Real.log (2 * Real.pi * F.θ s y) - ‖c‖ ^ 2 / (2 * F.θ s y)
      + F.ψ s y c) := by
  unfold Approx.gas Approx.maxw
  rw [pf_maxw h1 h2, sub_zero, ← Real.exp_add]

theorem pf_hat (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (Y : ℝ → ℝ → ℝ) (x y' : ℝ) (v : Vec3) :
    (F.hat Y t x y').gas v = F.gas t y' (v - F.u t (Y t x) • e1) := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y'
  unfold Loc.gas
  rw [pf_state]
  show maxwellian (F.ρ t y') (F.u t (Y t x) • e1) (F.θ t y') v * Real.exp (F.ψ t y' (v - F.u t (Y t x) • e1)) = _
  rw [pf_gas h1 h2, pf_maxw h1 h2, ← Real.exp_add]

/-- The derivative of `ℓ` in a parameter. -/
noncomputable def pfE (ρ ρ' θ θ' n ψ' : ℝ) : ℝ := ρ' / ρ - 3 / 2 * (θ' / θ) + n * θ' / (2 * θ ^ 2) + ψ'

private lemma pf_logd {ρ θ ψ : ℝ → ℝ} {t ρ' θ' ψ' : ℝ} (n : ℝ) (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t)
    (hψ : HasDerivAt ψ ψ' t) (h1 : 0 < ρ t) (h2 : 0 < θ t) :
    HasDerivAt (fun s => Real.log (ρ s) - 3 / 2 * Real.log (2 * Real.pi * θ s) - n / (2 * θ s) + ψ s)
      (pfE (ρ t) ρ' (θ t) θ' n ψ') t := by
  first
    | (have hπ := Real.pi_pos
       have a1 := hρ.log h1.ne'
       have a2 := ((hθ.const_mul (2 * Real.pi)).log (by positivity)).const_mul (3 / 2 : ℝ)
       have a3 := (hasDerivAt_const t n).fun_div (hθ.const_mul 2) (by positivity)
       refine (((a1.sub a2).sub a3).add hψ).congr_deriv ?_
       unfold pfE
       have hθ0 := h2.ne'
       have hρ0 := h1.ne'
       have hπ0 := hπ.ne'
       have e2 : 2 * Real.pi * θ' / (2 * Real.pi * θ t) = θ' / θ t :=
         mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hπ0)
       have e3 : (0 * (2 * θ t) - n * (2 * θ')) / (2 * θ t) ^ 2 = -(n * θ' / (2 * θ t ^ 2)) := by
         first
           | (ring; done)
           | (field_simp; done)
           | (field_simp; ring)
       rw [e2, e3]
       ring)

private lemma pf_gasd {ρ θ ψ G : ℝ → ℝ} {t ρ' θ' ψ' : ℝ} (n : ℝ) (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t)
    (hψ : HasDerivAt ψ ψ' t) (h1 : 0 < ρ t) (h2 : 0 < θ t)
    (hG : ∀ s, 0 < ρ s → 0 < θ s →
      G s = Real.exp (Real.log (ρ s) - 3 / 2 * Real.log (2 * Real.pi * θ s) - n / (2 * θ s) + ψ s)) :
    HasDerivAt G (G t * pfE (ρ t) ρ' (θ t) θ' n ψ') t := by
  have e : G =ᶠ[𝓝 t] fun s => Real.exp (Real.log (ρ s) - 3 / 2 * Real.log (2 * Real.pi * θ s) - n / (2 * θ s) + ψ s) := by
    filter_upwards [hρ.continuousAt.eventually (lt_mem_nhds h1), hθ.continuousAt.eventually (lt_mem_nhds h2)] with s a b
    exact hG s a b
  have h := (pf_logd n hρ hθ hψ h1 h2).exp.congr_of_eventuallyEq e
  rw [hG t h1 h2]
  exact h

theorem pf_dt (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    HasDerivAt (fun s => F.gas s y c) (F.gas t y c * pfE (F.ρ t y) (deriv (fun s => F.ρ s y) t) (F.θ t y)
      (deriv (fun s => F.θ s y) t) (‖c‖ ^ 2) (deriv (fun s => F.ψ s y c) t)) t := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y
  have hψ : HasDerivAt (fun s => F.ψ s y c) (deriv (fun s => F.ψ s y c) t) t :=
    (pf_ψd hF ht y c).1.differentiableAt.hasDerivAt
  exact pf_gasd (ρ := fun s => F.ρ s y) (θ := fun s => F.θ s y) (ψ := fun s => F.ψ s y c) (G := fun s => F.gas s y c)
    (‖c‖ ^ 2) (pf_ρ hF ht y).1 (pf_θ hF ht y).1 hψ h1 h2 fun s a b => pf_gas a b c

theorem pf_dy (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    HasDerivAt (fun z => F.gas t z c) (F.gas t y c * pfE (F.ρ t y) (deriv (F.ρ t) y) (F.θ t y)
      (deriv (F.θ t) y) (‖c‖ ^ 2) (deriv (fun z => F.ψ t z c) y)) y := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y
  have hψ : HasDerivAt (fun z => F.ψ t z c) (deriv (fun z => F.ψ t z c) y) y :=
    (pf_ψd hF ht y c).2.differentiableAt.hasDerivAt
  exact pf_gasd (ρ := F.ρ t) (θ := F.θ t) (ψ := fun z => F.ψ t z c) (G := fun z => F.gas t z c)
    (‖c‖ ^ 2) (pf_ρ hF ht y).2.1 (pf_θ hF ht y).2 hψ h1 h2 fun s a b => pf_gas a b c

/-- The derivative in the first component of the velocity. -/
theorem pf_dc (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    DifferentiableAt ℝ (F.gas t y) c ∧
    fderiv ℝ (F.gas t y) c e1 = F.gas t y c * (-(c 0 / F.θ t y) + fderiv ℝ (F.ψ t y) c e1) := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y
  have hψ : HasFDerivAt (F.ψ t y) (fderiv ℝ (F.ψ t y) c) c :=
    ((pf_ψc hF ht y).1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  first
    | (obtain ⟨C, hC⟩ : ∃ C, C = Real.log (F.ρ t y) - 3 / 2 * Real.log (2 * Real.pi * F.θ t y) := ⟨_, rfl⟩
       have e : F.gas t y = fun c => Real.exp (C - (2 * F.θ t y)⁻¹ * ‖c‖ ^ 2 + F.ψ t y c) := by
         funext c
         rw [pf_gas h1 h2 c, ← hC, div_eq_inv_mul]
       have hn : HasFDerivAt (fun c : Vec3 => ‖c‖ ^ 2) (2 • innerSL ℝ c) c := (hasStrictFDerivAt_norm_sq c).hasFDerivAt
       have h3 : HasFDerivAt (fun c => C - (2 * F.θ t y)⁻¹ * ‖c‖ ^ 2 + F.ψ t y c)
           (-((2 * F.θ t y)⁻¹ • (2 • innerSL ℝ c)) + fderiv ℝ (F.ψ t y) c) c :=
         ((hn.const_mul (2 * F.θ t y)⁻¹).const_sub C).add hψ
       have h5 : Real.exp (C - (2 * F.θ t y)⁻¹ * ‖c‖ ^ 2 + F.ψ t y c) = F.gas t y c := (congrFun e c).symm
       have h4 : HasFDerivAt (F.gas t y)
           (F.gas t y c • (-((2 * F.θ t y)⁻¹ • (2 • innerSL ℝ c)) + fderiv ℝ (F.ψ t y) c)) c := by
         have h := h3.exp
         first
           | (rw [h5] at h
              exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => congrFun e z))
           | (rw [h5, ← e] at h
              exact h)
           | (rw [← h5, e]
              exact h)
       refine ⟨h4.differentiableAt, ?_⟩
       rw [h4.fderiv]
       have h6 : (-((2 * F.θ t y)⁻¹ • (2 • innerSL ℝ c)) + fderiv ℝ (F.ψ t y) c) e1 =
           -((2 * F.θ t y)⁻¹ * (2 * inner ℝ c (e1 : Vec3))) + fderiv ℝ (F.ψ t y) c e1 := by
         first
           | (have gen : ∀ (a : ℝ) (L M : Vec3 →L[ℝ] ℝ) (w : Vec3),
                  (-(a • (2 • L)) + M) w = -(a * (2 * L w)) + M w := by
                intro a L M w
                have k : (-(a • (L + L)) + M) w = -(a * (L w + L w)) + M w := rfl
                rw [two_nsmul, k, two_mul (L w)]
              exact gen _ (innerSL ℝ c) _ _)
           | (simp [two_smul, two_mul]; done)
           | (simp; ring)
           | (simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply,
               innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; done)
           | (rw [two_nsmul, two_mul]; rfl)
       have h8 : ∀ (a : ℝ) (L : Vec3 →L[ℝ] ℝ), (a • L) (e1 : Vec3) = a * L e1 := fun a L => rfl
       first
         | rw [h8]
         | rw [_root_.smul_apply, smul_eq_mul]
         | simp only [_root_.smul_apply, smul_eq_mul]
       rw [h6, pf_inner_e1]
       have h7 : (2 * F.θ t y)⁻¹ * (2 * c 0) = c 0 / F.θ t y := by
         have := h2.ne'
         first
           | (rw [mul_inv]; ring; done)
           | (field_simp; done)
           | (field_simp; ring)
       rw [h7])

/-! ### The first theorem: algebra -/

/-- `𝗄` along a parameter. -/
private lemma pf_kd {ρ θ : ℝ → ℝ} {t ρ' θ' : ℝ} (hρ : HasDerivAt ρ ρ' t) (hθ : HasDerivAt θ θ' t) (h1 : 0 < ρ t)
    (h2 : 0 < θ t) :
    deriv (fun s => θ s * (-Real.log (ρ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) t =
      θ' * (-Real.log (ρ t) + 3 / 2 * Real.log (2 * Real.pi * θ t) - 1) + θ t * (-(ρ' / ρ t) + 3 / 2 * (θ' / θ t)) := by
  first
    | (have hπ := Real.pi_pos
       have a1 := (hρ.log h1.ne').neg
       have a2 := ((hθ.const_mul (2 * Real.pi)).log (by positivity)).const_mul (3 / 2 : ℝ)
       have a3 : HasDerivAt (fun s => -Real.log (ρ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)
           (-(ρ' / ρ t) + 3 / 2 * (2 * Real.pi * θ' / (2 * Real.pi * θ t))) t := (a1.add a2).sub_const 1
       have a4 := (hθ.mul a3).deriv
       have hθ0 := h2.ne'
       have hπ0 := hπ.ne'
       have e2 : 2 * Real.pi * θ' / (2 * Real.pi * θ t) = θ' / θ t :=
         mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hπ0)
       rw [e2] at a4
       exact a4)

/-- `𝓣 φ` in terms of the derivatives of `θ̄` and `ψ`. -/
private lemma pf_phi (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (Y : ℝ → ℝ → ℝ) (x y' : ℝ)
    (g : Vec3 → ℝ) (v : Vec3) :
    F.phiRate Y t x y' g v =
      (deriv (fun s => F.θ s y') t * F.ψ t y' (v - F.u t (Y t x) • e1)
        + F.θ t y' * deriv (fun s => F.ψ s y' (v - F.u t (Y t x) • e1)) t)
      + (v 0 * dens g - massFlux g) * (deriv (F.θ t) y' * F.ψ t y' (v - F.u t (Y t x) • e1)
        + F.θ t y' * deriv (fun z => F.ψ t z (v - F.u t (Y t x) • e1)) y')
      - (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) * F.θ t y' *
        fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • e1) e1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = v - F.u t (Y t x) • e1 := ⟨_, rfl⟩
  have hψ1 : HasDerivAt (fun s => F.ψ s y' c) (deriv (fun s => F.ψ s y' c) t) t :=
    (pf_ψd hF ht y' c).1.differentiableAt.hasDerivAt
  have hψ2 : HasDerivAt (fun z => F.ψ t z c) (deriv (fun z => F.ψ t z c) y') y' :=
    (pf_ψd hF ht y' c).2.differentiableAt.hasDerivAt
  have a1 : deriv (fun s => F.θ s y' * F.ψ s y' c) t =
      deriv (fun s => F.θ s y') t * F.ψ t y' c + F.θ t y' * deriv (fun s => F.ψ s y' c) t :=
    ((pf_θ hF ht y').1.mul hψ1).deriv
  have a2 : deriv (fun z => F.θ t z * F.ψ t z c) y' =
      deriv (F.θ t) y' * F.ψ t y' c + F.θ t y' * deriv (fun z => F.ψ t z c) y' :=
    ((pf_θ hF ht y').2.mul hψ2).deriv
  unfold Approx.phiRate
  rw [← hc, a1, a2]

/-- `𝓣 log F̂` in terms of the derivatives of the fields. -/
private lemma pf_lograte (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (Y : ℝ → ℝ → ℝ) (x y' : ℝ)
    (g : Vec3 → ℝ) (v : Vec3) :
    F.logRate Y t x y' g v =
      pfE (F.ρ t y') (deriv (fun s => F.ρ s y') t) (F.θ t y') (deriv (fun s => F.θ s y') t)
        (‖v - F.u t (Y t x) • e1‖ ^ 2) (deriv (fun s => F.ψ s y' (v - F.u t (Y t x) • e1)) t)
      + (v 0 * dens g - massFlux g) * pfE (F.ρ t y') (deriv (F.ρ t) y') (F.θ t y') (deriv (F.θ t) y')
        (‖v - F.u t (Y t x) • e1‖ ^ 2) (deriv (fun z => F.ψ t z (v - F.u t (Y t x) • e1)) y')
      - (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) *
        (-((v 0 - F.u t (Y t x)) / F.θ t y') + fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • e1) e1) := by
  have h0 := pf_sub_zero v (F.u t (Y t x))
  obtain ⟨c, hc⟩ : ∃ c, c = v - F.u t (Y t x) • e1 := ⟨_, rfl⟩
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y'
  have hG : F.gas t y' c ≠ 0 := by
    rw [pf_gas h1 h2 c]
    exact (Real.exp_pos _).ne'
  unfold Approx.logRate
  rw [← hc] at h0 ⊢
  rw [(pf_dt hF ht y' c).deriv, (pf_dy hF ht y' c).deriv, (pf_dc hF ht y' c).2, h0, div_eq_iff hG]
  ring

private lemma pf_alg {ρ ρt ρy θ θt θy W L c0 lr lt n ψ ψt ψy ψ1 : ℝ} (hθ : θ ≠ 0) :
    -(θt + W * θy) * (lr - 3 / 2 * lt - n / (2 * θ) + ψ) - (θt + W * θy)
      - θ * (pfE ρ ρt θ θt n ψt + W * pfE ρ ρy θ θy n ψy - L * (-(c0 / θ) + ψ1)) =
    (θt * (-lr + 3 / 2 * lt - 1) + θ * (-(ρt / ρ) + 3 / 2 * (θt / θ)))
      + W * (θy * (-lr + 3 / 2 * lt - 1) + θ * (-(ρy / ρ) + 3 / 2 * (θy / θ))) - c0 * L
      - ((θt * ψ + θ * ψt) + W * (θy * ψ + θ * ψy) - L * θ * ψ1) := by
  unfold pfE
  have hi : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ
  have e1 : n / (2 * θ) = n * θ⁻¹ / 2 := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  have e2 : ∀ z : ℝ, n * z / (2 * θ ^ 2) = n * z * θ⁻¹ ^ 2 / 2 := fun z => by
    rw [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [e1, e2, e2, div_eq_mul_inv c0 θ, div_eq_mul_inv θt θ, div_eq_mul_inv θy θ]
  linear_combination (-(n * (θt + W * θy) * θ⁻¹ / 2) - L * c0) * hi

end Fields

/-- (4.3) at a velocity `v`: in this form the velocities occur beside `f` only up to the power two. Here
`𝗄 = θ̄ (-log ρ̄ + (3/2) log (2π θ̄) - 1)`. -/
theorem jRate_form {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} {v : Vec3} (hg : 0 ≤ g v) :
    F.jRate Y t x y' g v =
      (deriv (fun s => F.θ s y') t + (v 0 * dens g - massFlux g) * deriv (F.θ t) y') * (g v * Real.log (g v))
      + g v * (deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t
        + (v 0 * dens g - massFlux g) *
          deriv (fun y => F.θ t y * (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)) y'
        - (v 0 - F.u t (Y t x)) * (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x))
        - F.phiRate Y t x y' g v)
      + (F.θ t y' * (F.hat Y t x y').gas v * F.logRate Y t x y' g v
        + (deriv (fun s => F.θ s y') t + (v 0 * dens g - massFlux g) * deriv (F.θ t) y') * (F.hat Y t x y').gas v) := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y'
  have hL := pf_lograte hF ht Y x y' g v
  have hφ := pf_phi hF ht Y x y' g v
  have hk1 := pf_kd (pf_ρ hF ht y').1 (pf_θ hF ht y').1 h1 h2
  have hk2 := pf_kd (pf_ρ hF ht y').2.1 (pf_θ hF ht y').2 h1 h2
  have hrel : relDensity (g v) ((F.hat Y t x y').gas v) = g v * Real.log (g v) - g v *
      (Real.log (F.ρ t y') - 3 / 2 * Real.log (2 * Real.pi * F.θ t y') - ‖v - F.u t (Y t x) • e1‖ ^ 2 / (2 * F.θ t y')
        + F.ψ t y' (v - F.u t (Y t x) • e1)) - g v + (F.hat Y t x y').gas v := by
    rw [pf_hat hF ht, pf_gas h1 h2]
    exact pf_rel hg _
  have key := pf_alg (ρ := F.ρ t y') (ρt := deriv (fun s => F.ρ s y') t) (ρy := deriv (F.ρ t) y') (θ := F.θ t y')
    (θt := deriv (fun s => F.θ s y') t) (θy := deriv (F.θ t) y') (W := v 0 * dens g - massFlux g)
    (L := F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) (c0 := v 0 - F.u t (Y t x))
    (lr := Real.log (F.ρ t y')) (lt := Real.log (2 * Real.pi * F.θ t y')) (n := ‖v - F.u t (Y t x) • e1‖ ^ 2)
    (ψ := F.ψ t y' (v - F.u t (Y t x) • e1)) (ψt := deriv (fun s => F.ψ s y' (v - F.u t (Y t x) • e1)) t)
    (ψy := deriv (fun z => F.ψ t z (v - F.u t (Y t x) • e1)) y')
    (ψ1 := fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • e1) e1) h2.ne'
  rw [← hL, ← hφ] at key
  unfold Approx.jRate
  rw [hrel, hk1, hk2]
  linear_combination g v * key

/-! ### Bounds with Gaussians -/

private lemma pf_poly_gauss {K : ℝ} (hK : 0 < K) (n : ℕ) :
    Integrable (fun c : Vec3 => (1 + ‖c‖) ^ n * Real.exp (-(‖c‖ ^ 2 / (2 * K)))) volume := by
  first
    | (have h2K : 0 < 2 * K := by positivity
       obtain ⟨E, hE⟩ : ∃ E, E = Real.log 1 - 3 / 2 * Real.log (2 * Real.pi * (2 * K)) := ⟨_, rfl⟩
       have hm : ∀ c : Vec3, maxwellian 1 0 (2 * K) c = Real.exp (E - ‖c‖ ^ 2 / (2 * (2 * K))) := by
         intro c
         rw [pf_maxw one_pos h2K, sub_zero, hE]
       refine ((gauss_int h2K).const_mul ((n.factorial : ℝ) * Real.exp (1 + K - E))).mono'
         (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun c => ?_)
       have hr := norm_nonneg c
       have hp : 0 ≤ 1 + ‖c‖ := by positivity
       have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
       have a1 : (1 + ‖c‖) ^ n ≤ n.factorial * Real.exp (1 + ‖c‖) := by
         have h := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp (1 + ‖c‖) hp n)
         linarith only [h]
       have a2 : ‖c‖ ≤ K + ‖c‖ ^ 2 / (2 * (2 * K)) := by
         have h3 : ‖c‖ ^ 2 / (2 * (2 * K)) + K - ‖c‖ = (‖c‖ - 2 * K) ^ 2 / (2 * (2 * K)) := by
           first
             | (field_simp; ring)
             | (field_simp; done)
             | linear_combination (‖c‖ - K) * mul_inv_cancel₀ hK.ne'
         have h4 : 0 ≤ (‖c‖ - 2 * K) ^ 2 / (2 * (2 * K)) := by positivity
         linarith only [h3, h4]
       have a3 : ‖c‖ ^ 2 / (2 * K) = 2 * (‖c‖ ^ 2 / (2 * (2 * K))) := by
         ring
       rw [Real.norm_of_nonneg (by positivity), hm]
       calc (1 + ‖c‖) ^ n * Real.exp (-(‖c‖ ^ 2 / (2 * K)))
           ≤ n.factorial * Real.exp (1 + ‖c‖) * Real.exp (-(‖c‖ ^ 2 / (2 * K))) :=
             mul_le_mul_of_nonneg_right a1 (Real.exp_pos _).le
         _ = n.factorial * Real.exp (1 + ‖c‖ + -(‖c‖ ^ 2 / (2 * K))) := by rw [mul_assoc, ← Real.exp_add]
         _ ≤ n.factorial * Real.exp (1 + K - E + (E - ‖c‖ ^ 2 / (2 * (2 * K)))) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [a2, a3])) hf.le
         _ = n.factorial * Real.exp (1 + K - E) * Real.exp (E - ‖c‖ ^ 2 / (2 * (2 * K))) := by
             rw [mul_assoc, ← Real.exp_add])

private lemma pf_num {K D ρ ρ' θ θ' ψ' p n Q : ℝ} {q : ℕ} (hK : 1 ≤ K) (hD : 0 ≤ D) (h1 : |ρ' / ρ| ≤ D) (h2 : |θ'| ≤ D)
    (h3 : K⁻¹ ≤ θ) (hp : 1 ≤ p) (hn0 : 0 ≤ n) (hn : n ≤ p ^ 2) (hQ : 0 ≤ Q) (h4 : |ψ'| ≤ Q * p ^ q) :
    |pfE ρ ρ' θ θ' n ψ'| ≤ (D + 3 / 2 * (D * K) + D * K ^ 2 + Q) * p ^ (q + 2) := by
  first
    | (have hK0 : 0 < K := one_pos.trans_le hK
       have hθ : 0 < θ := (inv_pos.2 hK0).trans_le h3
       have hi0 : 0 < θ⁻¹ := inv_pos.2 hθ
       have hi : θ⁻¹ ≤ K := inv_le_of_inv_le₀ hK0 h3
       obtain ⟨X, hX⟩ : ∃ X, X = p ^ (q + 2) := ⟨_, rfl⟩
       have x1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ hp
       have x2 : p ^ 2 ≤ X := by rw [hX]; exact pow_le_pow_right₀ hp (by omega)
       have x3 : p ^ q ≤ X := by rw [hX]; exact pow_le_pow_right₀ hp (by omega)
       have x0 : 0 ≤ X := zero_le_one.trans x1
       have b2 : |θ' / θ| ≤ D * K := by
         rw [div_eq_mul_inv, abs_mul, abs_of_pos hi0]
         exact mul_le_mul h2 hi hi0.le hD
       have b3 : |n * θ' / (2 * θ ^ 2)| ≤ X * (D * K ^ 2) := by
         have e : n * θ' / (2 * θ ^ 2) = n * (θ' * (θ⁻¹ ^ 2 / 2)) := by
           rw [div_eq_mul_inv, mul_inv, inv_pow]
           ring
         have i2 : θ⁻¹ ^ 2 / 2 ≤ K ^ 2 := by
           have h := pow_le_pow_left₀ hi0.le hi 2
           have h' : 0 ≤ θ⁻¹ ^ 2 := by positivity
           linarith only [h, h']
         have i0 : 0 ≤ θ⁻¹ ^ 2 / 2 := by positivity
         rw [e, abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg i0]
         exact mul_le_mul (hn.trans x2) (mul_le_mul h2 i2 i0 hD) (mul_nonneg (abs_nonneg _) i0) x0
       have b4 : |ψ'| ≤ Q * X := h4.trans (mul_le_mul_of_nonneg_left x3 hQ)
       have c1 : D ≤ D * X := le_mul_of_one_le_right hD x1
       have c2 : D * K ≤ D * K * X := le_mul_of_one_le_right (by positivity) x1
       rw [← hX]
       unfold pfE
       obtain ⟨l1, u1⟩ := abs_le.1 h1
       obtain ⟨l2, u2⟩ := abs_le.1 b2
       obtain ⟨l3, u3⟩ := abs_le.1 b3
       obtain ⟨l4, u4⟩ := abs_le.1 b4
       have e : (D + 3 / 2 * (D * K) + D * K ^ 2 + Q) * X = D * X + 3 / 2 * (D * K * X) + X * (D * K ^ 2) + Q * X := by ring
       rw [e]
       refine abs_le.2 ⟨?_, ?_⟩
       · linarith only [l1, u2, l3, l4, c1, c2]
       · linarith only [u1, l2, u3, u4, c1, c2])

section Integrals

variable {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}

theorem pf_gasle (hF : IsApprox k T ε U F r) : ∃ C > (0 : ℝ), ∀ t ∈ Icc 0 (T / ε), ∀ (y : ℝ) (c : Vec3),
    0 < F.gas t y c ∧ F.gas t y c ≤ C * Real.exp (-(‖c‖ ^ 2 / (2 * k.K))) := by
  first
    | (have hK := pf_K hF
       obtain ⟨P, hP0, hP⟩ := pf_ψb hF
       refine ⟨Real.exp (Real.log k.K - 3 / 2 * Real.log (2 * Real.pi * k.K⁻¹) + P), Real.exp_pos _, fun t ht y c => ?_⟩
       obtain ⟨-, h1, h2⟩ := pf_pos hF ht y
       have hπ := Real.pi_pos
       rw [pf_gas h1 h2 c]
       refine ⟨Real.exp_pos _, ?_⟩
       rw [← Real.exp_add]
       refine Real.exp_le_exp.2 ?_
       have a1 : Real.log (F.ρ t y) ≤ Real.log k.K := by
         refine Real.log_le_log h1 ?_
         unfold Approx.ρ
         exact inv_le_of_inv_le₀ hK (hF.box_τ t ht y).1
       have a2 : Real.log (2 * Real.pi * k.K⁻¹) ≤ Real.log (2 * Real.pi * F.θ t y) :=
         Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (hF.box_θ t ht y).1 (by positivity))
       have a3 : ‖c‖ ^ 2 / (2 * k.K) ≤ ‖c‖ ^ 2 / (2 * F.θ t y) :=
         div_le_div_of_nonneg_left (by positivity) (by positivity)
           (mul_le_mul_of_nonneg_left (hF.box_θ t ht y).2 (by norm_num))
       have a4 := (abs_le.1 (hP t ht y c).1).2
       linarith only [a1, a2, a3, a4])

/-- The common bound for the reference and its derivatives. -/
private lemma pf_dom (hF : IsApprox k T ε U F r) : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 (T / ε), ∀ (y : ℝ) (c : Vec3) (w : ℝ),
    |w| ≤ 1 + ‖c‖ →
      |w * F.gas t y c| ≤ C * ((1 + ‖c‖) ^ (k.q + 3) * Real.exp (-(‖c‖ ^ 2 / (2 * k.K)))) ∧
      |w * deriv (fun s => F.gas s y c) t| ≤ C * ((1 + ‖c‖) ^ (k.q + 3) * Real.exp (-(‖c‖ ^ 2 / (2 * k.K)))) ∧
      |w * deriv (fun z => F.gas t z c) y| ≤ C * ((1 + ‖c‖) ^ (k.q + 3) * Real.exp (-(‖c‖ ^ 2 / (2 * k.K)))) := by
  first
    | (have hK := pf_K hF
       have hK1 := hF.good.one_le_K
       have hε := hF.ε_pos
       obtain ⟨P, hP0, hP⟩ := pf_ψb hF
       obtain ⟨A, hA0, hA⟩ := pf_gasle hF
       obtain ⟨D, hD⟩ : ∃ D, D = k.K * ε * k.K := ⟨_, rfl⟩
       have hD0 : 0 ≤ D := by rw [hD]; positivity
       have hDK : k.K * ε ≤ D := by
         rw [hD]
         exact le_mul_of_one_le_right (by positivity) hK1
       obtain ⟨M, hM⟩ : ∃ M, M = D + 3 / 2 * (D * k.K) + D * k.K ^ 2 + P := ⟨_, rfl⟩
       have hM0 : 0 ≤ M := by rw [hM]; positivity
       refine ⟨A * (M + 1), by positivity, fun t ht y c w hw => ?_⟩
       have hr := norm_nonneg c
       have hp1 : 1 ≤ 1 + ‖c‖ := by linarith only [hr]
       have hn : ‖c‖ ^ 2 ≤ (1 + ‖c‖) ^ 2 := pow_le_pow_left₀ hr (by linarith only [hr]) 2
       obtain ⟨g0, g1⟩ := hA t ht y c
       obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(‖c‖ ^ 2 / (2 * k.K))) := ⟨_, rfl⟩
       have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
       rw [← he] at g1 ⊢
       have hX1 : 1 ≤ (1 + ‖c‖) ^ (k.q + 2) := one_le_pow₀ hp1
       have gen : ∀ E : ℝ, |E| ≤ (M + 1) * (1 + ‖c‖) ^ (k.q + 2) →
           |w * (F.gas t y c * E)| ≤ A * (M + 1) * ((1 + ‖c‖) ^ (k.q + 3) * e) := by
         intro E hE
         rw [abs_mul, abs_mul, abs_of_pos g0]
         have s1 : F.gas t y c * |E| ≤ A * e * ((M + 1) * (1 + ‖c‖) ^ (k.q + 2)) :=
           mul_le_mul g1 hE (abs_nonneg _) (by positivity)
         have s2 := mul_le_mul hw s1 (mul_nonneg g0.le (abs_nonneg _)) (by positivity)
         refine s2.trans (le_of_eq ?_)
         ring
       have wk : ∀ E : ℝ, |E| ≤ M * (1 + ‖c‖) ^ (k.q + 2) → |E| ≤ (M + 1) * (1 + ‖c‖) ^ (k.q + 2) := fun E hE =>
         hE.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
       refine ⟨?_, ?_, ?_⟩
       · have h := gen 1 (by
           rw [abs_one]
           have h5 : 0 ≤ M * (1 + ‖c‖) ^ (k.q + 2) := by positivity
           linarith only [hX1, h5])
         rwa [mul_one] at h
       · rw [(pf_dt hF ht y c).deriv]
         refine gen _ (wk _ ?_)
         rw [hM]
         refine pf_num hK1 hD0 ?_ ((hF.first_θ t ht y).1.trans hDK) (hF.box_θ t ht y).1 hp1 (by positivity) hn hP0
           (hP t ht y c).2.1
         rw [hD]
         exact (pf_ρ hF ht y).2.2.1
       · rw [(pf_dy hF ht y c).deriv]
         refine gen _ (wk _ ?_)
         rw [hM]
         refine pf_num hK1 hD0 ?_ ((hF.first_θ t ht y).2.trans hDK) (hF.box_θ t ht y).1 hp1 (by positivity) hn hP0
           (hP t ht y c).2.2
         rw [hD]
         exact (pf_ρ hF ht y).2.2.2)

private lemma pf_cont (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    Continuous (F.gas t y) ∧ Continuous (fun c => deriv (fun s => F.gas s y c) t) ∧
    Continuous (fun c => deriv (fun z => F.gas t z c) y) ∧ Continuous (fun c => fderiv ℝ (F.gas t y) c e1) := by
  first
    | (obtain ⟨a1, a2, a3, a4, -⟩ := pf_ψc hF ht y
       have hE : ∀ (ρ ρ' θ θ' : ℝ) (p : Vec3 → ℝ), Continuous p → Continuous fun c : Vec3 => pfE ρ ρ' θ θ' (‖c‖ ^ 2) (p c) := by
         intro ρ ρ' θ θ' p hp
         unfold pfE
         exact (continuous_const.add (((continuous_norm.pow 2).mul continuous_const).div_const _)).add hp
       have b1 : Continuous (F.gas t y) := continuous_iff_continuousAt.2 fun c => (pf_dc hF ht y c).1.continuousAt
       have h0 : Continuous fun c : Vec3 => c 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
       refine ⟨b1, ?_, ?_, ?_⟩
       · rw [show (fun c => deriv (fun s => F.gas s y c) t) = _ from funext fun c => (pf_dt hF ht y c).deriv]
         exact b1.mul (hE _ _ _ _ _ a2)
       · rw [show (fun c => deriv (fun z => F.gas t z c) y) = _ from funext fun c => (pf_dy hF ht y c).deriv]
         exact b1.mul (hE _ _ _ _ _ a3)
       · rw [show (fun c => fderiv ℝ (F.gas t y) c e1) = _ from funext fun c => (pf_dc hF ht y c).2]
         exact b1.mul ((h0.div_const _).neg.add a4))

theorem pf_int0 (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) {w : Vec3 → ℝ}
    (hw : Continuous w) (hwb : ∀ c, |w c| ≤ 1 + ‖c‖) : Integrable (fun c => w c * F.gas t y c) volume := by
  obtain ⟨C, -, hC⟩ := pf_dom hF
  exact ((pf_poly_gauss (pf_K hF) (k.q + 3)).const_mul C).mono' (hw.mul (pf_cont hF ht y).1).aestronglyMeasurable
    (Eventually.of_forall fun c => (Real.norm_eq_abs _).le.trans (hC t ht y c (w c) (hwb c)).1)

/-- The integral of the derivative in `t`. -/
private lemma pf_It (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) {w : Vec3 → ℝ}
    (hw : Continuous w) (hwb : ∀ c, |w c| ≤ 1 + ‖c‖) {R : ℝ → ℝ} {R' : ℝ}
    (hR : ∀ s ∈ Icc 0 (T / ε), ∫ c, w c * F.gas s y c = R s) (hR' : HasDerivAt R R' t) :
    HI (fun c => w c * deriv (fun s => F.gas s y c) t) R' := by
  obtain ⟨C, -, hC⟩ := pf_dom hF
  have hT : 0 < T / ε := div_pos hF.T_pos hF.ε_pos
  refine pf_param (S := Icc 0 (T / ε)) (convex_Icc _ _) ht (uniqueDiffOn_Icc hT t ht)
    (f := fun s c => w c * F.gas s y c) (D := fun s c => w c * deriv (fun s => F.gas s y c) s)
    (b := fun c => C * ((1 + ‖c‖) ^ (k.q + 3) * Real.exp (-(‖c‖ ^ 2 / (2 * k.K)))))
    ?_ (fun s hs c => (hC s hs y c (w c) (hwb c)).2.1) ((pf_poly_gauss (pf_K hF) (k.q + 3)).const_mul C)
    (fun s hs => pf_int0 hF hs y hw hwb) (hw.mul (pf_cont hF ht y).2.1).aestronglyMeasurable hR hR'
  intro s hs c
  exact (pf_dt hF hs y c).differentiableAt.hasDerivAt.const_mul (w c)

/-- The integral of the derivative in `y`. -/
private lemma pf_Iy (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) {w : Vec3 → ℝ}
    (hw : Continuous w) (hwb : ∀ c, |w c| ≤ 1 + ‖c‖) {R : ℝ → ℝ} {R' : ℝ}
    (hR : ∀ z, ∫ c, w c * F.gas t z c = R z) (hR' : HasDerivAt R R' y) :
    HI (fun c => w c * deriv (fun z => F.gas t z c) y) R' := by
  obtain ⟨C, -, hC⟩ := pf_dom hF
  refine pf_param (S := univ) convex_univ (mem_univ y) uniqueDiffWithinAt_univ
    (f := fun z c => w c * F.gas t z c) (D := fun z c => w c * deriv (fun z => F.gas t z c) z)
    (b := fun c => C * ((1 + ‖c‖) ^ (k.q + 3) * Real.exp (-(‖c‖ ^ 2 / (2 * k.K)))))
    ?_ (fun z _ c => (hC t ht z c (w c) (hwb c)).2.2) ((pf_poly_gauss (pf_K hF) (k.q + 3)).const_mul C)
    (fun z _ => pf_int0 hF ht z hw hwb) (hw.mul (pf_cont hF ht y).2.2.1).aestronglyMeasurable (fun z _ => hR z) hR'
  intro z _ c
  exact (pf_dy hF ht z c).differentiableAt.hasDerivAt.const_mul (w c)

/-- Integration by parts in the first component of the velocity. -/
private lemma pf_Ic (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) {w : Vec3 → ℝ} {κ : ℝ}
    (hw : Differentiable ℝ w) (hwb : ∀ c, |w c| ≤ 1 + ‖c‖) (hκ : ∀ c, fderiv ℝ w c e1 = κ) :
    HI (fun c => w c * fderiv ℝ (F.gas t y) c e1) (-(κ * F.ρ t y)) := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y
  obtain ⟨-, -, -, -, P, hP⟩ := pf_ψc hF ht y
  obtain ⟨A, hA0, hA⟩ := pf_gasle hF
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have h0 : ∀ c : Vec3, |c 0| ≤ ‖c‖ := fun c => (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le c 0)
  have i1 : Integrable (fun c => w c * fderiv ℝ (F.gas t y) c e1) volume := by
    refine ((pf_poly_gauss (pf_K hF) 2).const_mul (A * ((F.θ t y)⁻¹ + P))).mono'
      (hw.continuous.mul (pf_cont hF ht y).2.2.2).aestronglyMeasurable (Eventually.of_forall fun c => ?_)
    have hr := norm_nonneg c
    obtain ⟨g0, g1⟩ := hA t ht y c
    have hi : 0 < (F.θ t y)⁻¹ := inv_pos.2 h2
    have s1 : |-(c 0 / F.θ t y) + fderiv ℝ (F.ψ t y) c e1| ≤ ((F.θ t y)⁻¹ + P) * (1 + ‖c‖) := by
      refine (pf_abs_add _ _).trans ?_
      rw [abs_neg, div_eq_mul_inv, abs_mul, abs_of_pos hi]
      have s2 := mul_le_mul_of_nonneg_right (h0 c) hi.le
      have s3 := hP c
      have s4 : 0 ≤ P * ‖c‖ := mul_nonneg hP0 hr
      have s5 : ((F.θ t y)⁻¹ + P) * (1 + ‖c‖) = (F.θ t y)⁻¹ + ‖c‖ * (F.θ t y)⁻¹ + P + P * ‖c‖ := by ring
      linarith only [s2, s3, s4, s5, hi]
    rw [(pf_dc hF ht y c).2, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos g0]
    have s6 := mul_le_mul g1 s1 (abs_nonneg _) (by positivity)
    have s7 := mul_le_mul (hwb c) s6 (mul_nonneg g0.le (abs_nonneg _)) (by positivity)
    refine s7.trans (le_of_eq ?_)
    ring
  have i2 : Integrable (fun c => w c * F.gas t y c) volume := pf_int0 hF ht y hw.continuous hwb
  have i3 : Integrable (F.gas t y) volume := by
    have h := pf_int0 hF ht y (w := fun _ => (1 : ℝ)) continuous_const
      (fun c => by rw [abs_one]; linarith only [norm_nonneg c])
    simpa only [one_mul] using h
  have i4 : Integrable (fun c => fderiv ℝ w c e1 * F.gas t y c) volume := by
    simp only [hκ]
    exact i3.const_mul κ
  refine ⟨i1, ?_⟩
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i4 i1 i2 (fun c _ => hw c) (fun c _ => (pf_dc hF ht y c).1)]
  simp only [hκ]
  rw [integral_const_mul, hF.dens_eq t ht y]

private lemma pf_c0 : Continuous (fun c : Vec3 => c 0) ∧ Differentiable ℝ (fun c : Vec3 => c 0) ∧
    (∀ c : Vec3, |c 0| ≤ 1 + ‖c‖) ∧ ∀ c : Vec3, fderiv ℝ (fun c : Vec3 => c 0) c e1 = 1 := by
  first
    | (have h : ∀ c : Vec3, HasFDerivAt (fun c : Vec3 => c 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) c := fun c =>
         (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
       refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous, fun c => (h c).differentiableAt, fun c => ?_, fun c => ?_⟩
       · have h1 : |c 0| ≤ ‖c‖ := (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le c 0)
         linarith only [h1]
       · rw [(h c).fderiv]
         exact pf_e1_zero)

/-! ### The last bracket -/

/-- The integral of `𝓣(θ̄ F̂)` as a function of `c = v - u^A e₁`: the numbers `ρ`, `m`, `a`, `A`, `B` are the density and the flux of the gas, the
velocity `u^A`, the acceleration and the derivative in `x`. -/
private lemma pf_bracket (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (d m a A B : ℝ) :
    HI (fun c => F.θ t y * (deriv (fun s => F.gas s y c) t + ((c 0 + a) * d - m) * deriv (fun z => F.gas t z c) y
        - (A + c 0 * B) * fderiv ℝ (F.gas t y) c e1)
      + (deriv (fun s => F.θ s y) t + ((c 0 + a) * d - m) * deriv (F.θ t) y) * F.gas t y c)
      (deriv (fun s => F.ρ s y * F.θ s y) t - (m - d * a) * deriv (fun z => F.ρ t z * F.θ t z) y
        + F.ρ t y * F.θ t y * B) := by
  obtain ⟨hc, hcd, hcb, hc1⟩ := pf_c0
  have hob : ∀ c : Vec3, |(1 : ℝ)| ≤ 1 + ‖c‖ := fun c => by
    rw [abs_one]
    linarith only [norm_nonneg c]
  have ho0 : ∀ c : Vec3, fderiv ℝ (fun _ : Vec3 => (1 : ℝ)) c e1 = 0 := fun c => by simp
  have d1 : ∀ s ∈ Icc 0 (T / ε), ∀ z, ∫ c, (1 : ℝ) * F.gas s z c = F.ρ s z := fun s hs z => by
    simp only [one_mul]
    exact hF.dens_eq s hs z
  have t1 := pf_It hF ht y (w := fun _ => (1 : ℝ)) continuous_const hob (R := fun s => F.ρ s y)
    (fun s hs => d1 s hs y) (pf_ρ hF ht y).1
  have y1 := pf_Iy hF ht y (w := fun _ => (1 : ℝ)) continuous_const hob (R := F.ρ t) (fun z => d1 t ht z) (pf_ρ hF ht y).2.1
  have y2 := pf_Iy hF ht y (w := fun c => c 0) hc hcb (R := fun _ => (0 : ℝ)) (fun z => hF.mom_eq t ht z 0)
    (hasDerivAt_const y (0 : ℝ))
  have c1 := pf_Ic hF ht y (w := fun _ => (1 : ℝ)) (κ := 0) (differentiable_const _) hob ho0
  have c2 := pf_Ic hF ht y (w := fun c => c 0) (κ := 1) hcd hcb hc1
  have g1 : HI (fun c => (1 : ℝ) * F.gas t y c) (F.ρ t y) := ⟨pf_int0 hF ht y continuous_const hob, d1 t ht y⟩
  have g2 : HI (fun c => c 0 * F.gas t y c) 0 := ⟨pf_int0 hF ht y hc hcb, hF.mom_eq t ht y 0⟩
  have e1 : deriv (fun s => F.ρ s y * F.θ s y) t =
      deriv (fun s => F.ρ s y) t * F.θ t y + F.ρ t y * deriv (fun s => F.θ s y) t :=
    ((pf_ρ hF ht y).1.mul (pf_θ hF ht y).1).deriv
  have e2 : deriv (fun z => F.ρ t z * F.θ t z) y = deriv (F.ρ t) y * F.θ t y + F.ρ t y * deriv (F.θ t) y :=
    ((pf_ρ hF ht y).2.1.mul (pf_θ hF ht y).2).deriv
  have s1 := HI_add (HI_mul t1 (F.θ t y)) (HI_mul y1 (F.θ t y * (a * d - m)))
  have s2 := HI_add s1 (HI_mul y2 (F.θ t y * d))
  have s3 := HI_sub s2 (HI_mul c1 (F.θ t y * A))
  have s4 := HI_sub s3 (HI_mul c2 (F.θ t y * B))
  have s5 := HI_add s4 (HI_mul g1 (deriv (fun s => F.θ s y) t + (a * d - m) * deriv (F.θ t) y))
  have s6 := HI_add s5 (HI_mul g2 (d * deriv (F.θ t) y))
  refine HI_congr s6 (fun c => ?_) ?_
  · ring
  · rw [e1, e2]
    ring

end Integrals

/-! ### Functions of the velocity beside the gas -/

private lemma pf_gint {g φ : Vec3 → ℝ} (hg : VelFin g) (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C * ang v ^ 3) :
    Integrable (fun v => φ v * g v) volume := by
  refine (hg.integrable_ang_cube.const_mul C).mono' (hφ.aestronglyMeasurable.mul hg.meas.aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  have h0 := hg.nonneg v
  have h1 := mul_le_mul_of_nonneg_right (hC v) h0
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  linarith only [h1]

private lemma pf_glog {g φ : Vec3 → ℝ} (hg : VelFin g) (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C * ang v ^ 2) :
    Integrable (fun v => φ v * (g v * Real.log (g v))) volume := by
  have hm : Measurable fun v => g v * Real.log (g v) := hg.meas.mul (Real.measurable_log.comp hg.meas)
  refine (hg.integrable_mul_log.norm.const_mul C).mono' (hφ.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun v => ?_)
  have h1 := mul_le_mul_of_nonneg_right (hC v) (abs_nonneg (g v * Real.log (g v)))
  have h2 : 0 ≤ ang v ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul (ang v ^ 2), abs_of_nonneg h2]
  linarith only [h1]

/-- Without gas the flux is zero, so `ρ (v₁ - u) = v₁ ρ - m` always holds. -/
private lemma pf_W {g : Vec3 → ℝ} (hg : VelFin g) (z : ℝ) : dens g * (z - velU g) = z * dens g - massFlux g := by
  by_cases h : dens g = 0
  · have hm : massFlux g = 0 := by
      have h1 : ∫ v, g v = 0 := (pf_dens g).symm.trans h
      have h2 : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (fun v => hg.nonneg v) hg.integrable).1 h1
      rw [pf_flux]
      have h3 : (fun v : Vec3 => v 0 * g v) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [h2] with v hv
        rw [hv, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae h3, integral_zero]
    rw [h, hm]
    ring
  · have h4 : dens g * velU g = massFlux g := by
      unfold velU
      field_simp
    rw [mul_sub, h4]
    ring

/-- The bounds for the first component of the velocity. -/
private lemma pf_poly (a : ℝ) (v : Vec3) : |v 0| ≤ 1 * ang v ^ 3 ∧ |v 0 - a| ≤ (1 + |a|) * ang v ^ 2 ∧
    |(v 0 - a) ^ 2| ≤ (1 + |a|) ^ 2 * ang v ^ 3 := by
  first
    | (obtain ⟨-, h1, h2⟩ := pf_ang v
       have h3 : |v 0| ≤ ang v := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le v 0)).trans h1
       have h4 : ang v ≤ ang v ^ 2 := le_self_pow₀ h2 two_ne_zero
       have h5 : ang v ^ 2 ≤ ang v ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
       have h6 : |v 0 - a| ≤ (1 + |a|) * ang v := by
         have s := pf_abs_sub (v 0) a
         have s' : |a| ≤ |a| * ang v := le_mul_of_one_le_right (abs_nonneg a) h2
         linarith only [s, s', h3]
       refine ⟨by linarith only [h3, h4, h5], h6.trans (mul_le_mul_of_nonneg_left h4 (by positivity)), ?_⟩
       rw [abs_pow]
       refine (pow_le_pow_left₀ (abs_nonneg _) h6 2).trans ?_
       rw [mul_pow]
       exact mul_le_mul_of_nonneg_left h5 (by positivity))

private lemma pf_phi_int {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (Y : ℝ → ℝ → ℝ)
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v => g v * F.phiRate Y t x y' g v) volume := by
  first
    | (obtain ⟨a1, a2, a3, a4, -⟩ := pf_ψc hF ht y'
       have h0 : Continuous fun v : Vec3 => v 0 := pf_c0.1
       have hs : Continuous fun v : Vec3 => v - F.u t (Y t x) • e1 := continuous_id.sub continuous_const
       have b1 := a1.continuous.comp hs
       have b2 := a2.comp hs
       have b3 := a3.comp hs
       have b4 := a4.comp hs
       have hW : Continuous fun v : Vec3 => v 0 * dens g - massFlux g := (h0.mul continuous_const).sub continuous_const
       have hL : Continuous fun v : Vec3 => (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) * F.θ t y' :=
         (continuous_const.add ((h0.sub continuous_const).mul continuous_const)).mul continuous_const
       have hc : Continuous (F.phiRate Y t x y' g) := by
         rw [show F.phiRate Y t x y' g = _ from funext fun v => pf_phi hF ht Y x y' g v]
         exact (((continuous_const.mul b1).add (continuous_const.mul b2)).add
           (hW.mul ((continuous_const.mul b1).add (continuous_const.mul b3)))).sub (hL.mul b4)
       obtain ⟨C, hC1, hC⟩ := phiRate_le k.K k.c k.C₀ k.q k.K₀ hF.good.δ_pos
       have hb := hC k.b T ε U F r Y hF t ht x y' g
       obtain ⟨X, hX⟩ : ∃ X, X = C * ε * (ε ^ (-k.b)) ^ k.q * (ε + Real.exp (-(k.c * t))) := ⟨_, rfl⟩
       obtain ⟨Z, hZ⟩ : ∃ Z, Z = C * ε ^ 2 * (ε ^ (-k.b)) ^ k.q := ⟨_, rfl⟩
       have hε := hF.ε_pos
       have hR0 : 0 < ε ^ (-k.b) := Real.rpow_pos_of_pos hε _
       have hC0 : 0 < C := one_pos.trans_le hC1
       have hX0 : 0 ≤ X := by rw [hX]; positivity
       have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
       have h := pf_gint hg hc (C := X + Z * (1 + |dens g| + |massFlux g|)) (fun v => by
         have q := hb v
         rw [← hX, ← hZ] at q
         obtain ⟨-, h1, h2⟩ := pf_ang v
         have h3 : |v 0| ≤ ang v := ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le v 0)).trans h1
         have h5 : ang v ≤ ang v ^ 3 := le_self_pow₀ h2 (by norm_num)
         have h6 : |v 0 * dens g - massFlux g| ≤ ang v * |dens g| + |massFlux g| * ang v := by
           have s := pf_abs_sub (v 0 * dens g) (massFlux g)
           rw [abs_mul] at s
           have s1 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (dens g))
           have s2 : |massFlux g| ≤ |massFlux g| * ang v := le_mul_of_one_le_right (abs_nonneg _) h2
           linarith only [s, s1, s2]
         have h7 : Z * (ang v + |v 0 * dens g - massFlux g|) ≤ Z * ((1 + |dens g| + |massFlux g|) * ang v) :=
           mul_le_mul_of_nonneg_left (by linarith only [h6]) hZ0
         have h8 : X ≤ X * ang v := le_mul_of_one_le_right hX0 h2
         have h9 : (X + Z * (1 + |dens g| + |massFlux g|)) * ang v ≤ (X + Z * (1 + |dens g| + |massFlux g|)) * ang v ^ 3 :=
           mul_le_mul_of_nonneg_left h5 (by positivity)
         linarith only [q, h7, h8, h9])
       refine h.congr (Eventually.of_forall fun v => ?_)
       exact mul_comm _ _)

/-- `𝖩` as a sum of functions with known integrals. -/
private lemma pf_point {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} (hg : VelFin g) (v : Vec3) {kt ky : ℝ}
    (hkt : deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t = kt)
    (hky : deriv (fun y => F.θ t y * (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)) y' = ky) :
    F.jRate Y t x y' g v =
      deriv (fun s => F.θ s y') t * (1 * (g v * Real.log (g v)))
      + dens g * deriv (F.θ t) y' * ((v 0 - velU g) * (g v * Real.log (g v)))
      + (kt - ky * massFlux g + F.u t (Y t x) * F.acc t (Y t x)) * g v
      + (ky * dens g - F.acc t (Y t x)) * (v 0 * g v)
      - F.ux t (Y t x) * ((v 0 - F.u t (Y t x)) ^ 2 * g v)
      - g v * F.phiRate Y t x y' g v
      + (F.θ t y' * (deriv (fun s => F.gas s y' (v - F.u t (Y t x) • e1)) t
          + (((v - F.u t (Y t x) • e1) 0 + F.u t (Y t x)) * dens g - massFlux g) *
            deriv (fun z => F.gas t z (v - F.u t (Y t x) • e1)) y'
          - (F.acc t (Y t x) + (v - F.u t (Y t x) • e1) 0 * F.ux t (Y t x)) *
            fderiv ℝ (F.gas t y') (v - F.u t (Y t x) • e1) e1)
        + (deriv (fun s => F.θ s y') t + (((v - F.u t (Y t x) • e1) 0 + F.u t (Y t x)) * dens g - massFlux g) *
            deriv (F.θ t) y') * F.gas t y' (v - F.u t (Y t x) • e1)) := by
  obtain ⟨-, h1, h2⟩ := pf_pos hF ht y'
  have hG : F.gas t y' (v - F.u t (Y t x) • e1) ≠ 0 := by
    rw [pf_gas h1 h2]
    exact (Real.exp_pos _).ne'
  have hN : F.gas t y' (v - F.u t (Y t x) • e1) * F.logRate Y t x y' g v =
      deriv (fun s => F.gas s y' (v - F.u t (Y t x) • e1)) t
        + (v 0 * dens g - massFlux g) * deriv (fun y => F.gas t y (v - F.u t (Y t x) • e1)) y'
        - (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) *
          fderiv ℝ (F.gas t y') (v - F.u t (Y t x) • e1) e1 := by
    unfold Approx.logRate
    first
      | exact (mul_comm _ _).trans (div_mul_cancel₀ _ hG)
      | (field_simp; done)
      | exact mul_div_cancel₀ _ hG
      | exact mul_div_cancel_left₀ _ hG
  have hW := pf_W hg (v 0)
  rw [jRate_form hF ht x y' (hg.nonneg v), hkt, hky, pf_hat hF ht, pf_sub_zero]
  linear_combination F.θ t y' * hN - deriv (F.θ t) y' * (g v * Real.log (g v)) * hW

/-- (4.4): the integral of `𝖩`. -/
theorem jRate_integral {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (F.jRate Y t x y' g) ∧ Integrable (fun v => g v * F.phiRate Y t x y' g v) ∧
    (∫ v, F.jRate Y t x y' g v) =
      dens g * deriv (F.θ t) y' * entFlux g + deriv (fun s => F.θ s y') t * (∫ v, g v * Real.log (g v))
      + dens g * deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t
      - (massFlux g - dens g * F.u t (Y t x)) * F.acc t (Y t x)
      - F.ux t (Y t x) * (∫ v, (v 0 - F.u t (Y t x)) ^ 2 * g v)
      - (∫ v, g v * F.phiRate Y t x y' g v)
      + deriv (fun s => F.ρ s y' * F.θ s y') t
      - (massFlux g - dens g * F.u t (Y t x)) * deriv (fun y => F.ρ t y * F.θ t y) y'
      + F.ρ t y' * F.θ t y' * F.ux t (Y t x) := by
  obtain ⟨kt, hkt⟩ : ∃ z, deriv (fun s => F.θ s y' *
    (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t = z := ⟨_, rfl⟩
  obtain ⟨ky, hky⟩ : ∃ z, deriv (fun y => F.θ t y *
    (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)) y' = z := ⟨_, rfl⟩
  have hφ := pf_phi_int Y hF ht x y' hg
  have hc := pf_c0.1
  have i1 : HI (fun v => 1 * (g v * Real.log (g v))) (∫ v, g v * Real.log (g v)) := by
    refine ⟨pf_glog hg (φ := fun _ => (1 : ℝ)) continuous_const (C := 1) (fun v => ?_), by simp only [one_mul]⟩
    show |(1 : ℝ)| ≤ 1 * ang v ^ 2
    rw [abs_one, one_mul]
    exact one_le_pow₀ (pf_ang v).2.2
  have i2 : HI (fun v => (v 0 - velU g) * (g v * Real.log (g v))) (entFlux g) :=
    ⟨pf_glog hg (φ := fun v => v 0 - velU g) (hc.sub continuous_const) (fun v => (pf_poly (velU g) v).2.1), rfl⟩
  have i3 : HI g (dens g) := ⟨hg.integrable, (pf_dens g).symm⟩
  have i4 : HI (fun v => v 0 * g v) (massFlux g) := ⟨pf_gint hg hc (fun v => (pf_poly 0 v).1), (pf_flux g).symm⟩
  have i5 : HI (fun v => (v 0 - F.u t (Y t x)) ^ 2 * g v) (∫ v, (v 0 - F.u t (Y t x)) ^ 2 * g v) :=
    ⟨pf_gint hg (φ := fun v => (v 0 - F.u t (Y t x)) ^ 2) ((hc.sub continuous_const).pow 2)
      (fun v => (pf_poly (F.u t (Y t x)) v).2.2), rfl⟩
  have i6 : HI (fun v => g v * F.phiRate Y t x y' g v) (∫ v, g v * F.phiRate Y t x y' g v) := ⟨hφ, rfl⟩
  have i7 := HI_shift (pf_bracket hF ht y' (dens g) (massFlux g) (F.u t (Y t x)) (F.acc t (Y t x)) (F.ux t (Y t x)))
    (F.u t (Y t x) • e1)
  have s1 := HI_add (HI_mul i1 (deriv (fun s => F.θ s y') t)) (HI_mul i2 (dens g * deriv (F.θ t) y'))
  have s2 := HI_add s1 (HI_mul i3 (kt - ky * massFlux g + F.u t (Y t x) * F.acc t (Y t x)))
  have s3 := HI_add s2 (HI_mul i4 (ky * dens g - F.acc t (Y t x)))
  have s4 := HI_sub s3 (HI_mul i5 (F.ux t (Y t x)))
  have s5 := HI_sub s4 i6
  have s6 := HI_add s5 i7
  have fin := HI_congr s6 (g := F.jRate Y t x y' g) (fun v => (pf_point hF ht x y' hg v hkt hky).symm) rfl
  refine ⟨fin.1, hφ, ?_⟩
  rw [fin.2, hkt]
  ring

end HilbertExpansion
