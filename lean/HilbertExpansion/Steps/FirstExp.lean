-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Raw

public import GasFollowsEuler.Steps.FlowRefAux

public import GasFollowsEuler.Steps.TwoCorr

public import GasFollowsEuler.Steps.TwoNearAuxA

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-!
# The first term of the series: bounds
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Elementary facts -/

private lemma fe_abs_mul {a b A B : ℝ} (h₁ : |a| ≤ A) (h₂ : |b| ≤ B) : |a * b| ≤ A * B := by
  first
  | (rw [abs_mul]
     exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁))

private lemma fe_ang (v : Vec3) : 1 ≤ ang v ∧ ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
  | (have h0 : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
     have h1 : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
     first
     | (have e : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
          first
          | rfl
          | simp [ang]
          | (rw [Real.sqrt_eq_rpow]; rfl)
          | (rw [Real.sqrt_eq_rpow]; simp [ang])
        rw [e]
        refine ⟨?_, Real.sq_sqrt h0⟩
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at h2))

/-- `⟨r c⟩³ ≤ N³ ⟨c⟩³` for `|r| ≤ N`. -/
private lemma fe_ang_smul {r N : ℝ} (hN : 1 ≤ N) (hr : |r| ≤ N) (c : Vec3) : ang (r • c) ^ 3 ≤ N ^ 3 * ang c ^ 3 := by
  first
  | (obtain ⟨h1, h2⟩ := fe_ang (r • c)
     obtain ⟨h3, h4⟩ := fe_ang c
     have hn : ‖r • c‖ ^ 2 = r ^ 2 * ‖c‖ ^ 2 := by
       rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
     have hr2 : r ^ 2 ≤ N ^ 2 := by
       rw [← sq_abs r]
       exact pow_le_pow_left₀ (abs_nonneg r) hr 2
     have hsq : ang (r • c) ^ 2 ≤ (N * ang c) ^ 2 := by
       rw [h2, hn, mul_pow, h4]
       have hm := mul_le_mul_of_nonneg_right hr2 (sq_nonneg ‖c‖)
       nlinarith only [hm, hN]
     have hle : ang (r • c) ≤ N * ang c := by
       have hp : 0 ≤ N * ang c := by nlinarith only [hN, h3]
       exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hp)
     calc ang (r • c) ^ 3 ≤ (N * ang c) ^ 3 := pow_le_pow_left₀ (by linarith only [h1]) hle 3
       _ = N ^ 3 * ang c ^ 3 := by ring)

/-- What we use of a solution of the linear equation. -/
private lemma fe_chi {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ) :
    ContDiff ℝ 1 χ ∧ (∀ v, linL stdGas χ v = ζ v) ∧ OrthInv stdGas χ := by
  first
  | (refine ⟨?_, ?_, ?_⟩
     · first
       | exact h.contDiff
       | exact h.smooth
       | (cases h; assumption)
     · first
       | exact h.eq
       | exact h.eqn
       | (cases h; assumption)
       | (cases h; intro v; apply_assumption)
     · first
       | exact h.orth
       | (cases h; assumption))

/-- The growth of a solution of the linear equation, with real exponent. -/
private lemma fe_growth_rpow {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ) :
    ∃ C : ℝ, ∀ v, |χ v| ≤ C * ang v ^ (3 : ℝ) ∧ ‖fderiv ℝ χ v‖ ≤ C * ang v ^ (3 : ℝ) ∧
      |fderiv ℝ χ v v| ≤ C * ang v ^ (3 : ℝ) := by
  first
  | exact h.bound
  | exact h.growth
  | (cases h; assumption)
  | (cases h
     casesm* _ ∧ _, ∃ _, _
     rename_i C hC
     refine ⟨C, fun v => ?_⟩
     have h0 := hC v
     have a1 := abs_nonneg (χ v)
     have a2 := norm_nonneg (fderiv ℝ χ v)
     have a3 := abs_nonneg (fderiv ℝ χ v v)
     first
     | exact ⟨by linarith only [h0, a1, a2, a3], by linarith only [h0, a1, a2, a3], by linarith only [h0, a1, a2, a3]⟩
     | exact ⟨h0.1, h0.2.1, h0.2.2⟩
     | exact ⟨h0.1, h0.2.2, h0.2.1⟩
     | (obtain ⟨b1, b2⟩ := h0
        exact ⟨by linarith only [b1, b2, a1, a2, a3], by linarith only [b1, b2, a1, a2, a3],
          by linarith only [b1, b2, a1, a2, a3]⟩))
  | (cases h
     casesm* _ ∧ _, ∃ _, _
     rename_i C₁ h₁ C₂ h₂ C₃ h₃
     refine ⟨|C₁| + |C₂| + |C₃|, fun v => ?_⟩
     have hp : 0 ≤ ang v ^ (3 : ℝ) := Real.rpow_nonneg (by linarith only [(fe_ang v).1]) _
     have k : ∀ c : ℝ, c ≤ |C₁| + |C₂| + |C₃| → c * ang v ^ (3 : ℝ) ≤ (|C₁| + |C₂| + |C₃|) * ang v ^ (3 : ℝ) :=
       fun c hc => mul_le_mul_of_nonneg_right hc hp
     have e1 := le_abs_self C₁
     have e2 := le_abs_self C₂
     have e3 := le_abs_self C₃
     have f1 := abs_nonneg C₁
     have f2 := abs_nonneg C₂
     have f3 := abs_nonneg C₃
     exact ⟨(h₁ v).trans (k _ (by linarith only [e1, f2, f3])), (h₂ v).trans (k _ (by linarith only [e2, f1, f3])),
       (h₃ v).trans (k _ (by linarith only [e3, f1, f2]))⟩)

/-- The growth of a solution with a natural exponent and any larger constant. -/
private def FeGrow (C : ℝ) (χ : Vec3 → ℝ) : Prop :=
  ∀ v, |χ v| ≤ C * ang v ^ 3 ∧ ‖fderiv ℝ χ v‖ ≤ C * ang v ^ 3 ∧ |fderiv ℝ χ v v| ≤ C * ang v ^ 3

private lemma fe_growth {ζ χ : Vec3 → ℝ} (h : IsLinSolution 3 ζ χ) : ∃ C : ℝ, ∀ C' ≥ C, FeGrow C' χ := by
  first
  | (obtain ⟨C, hC⟩ := fe_growth_rpow h
     refine ⟨C, fun C' hC' v => ?_⟩
     have e : ang v ^ (3 : ℝ) = ang v ^ 3 := by exact_mod_cast Real.rpow_natCast (ang v) 3
     have hp : 0 ≤ ang v ^ 3 := pow_nonneg (by linarith only [(fe_ang v).1]) 3
     have k : C * ang v ^ 3 ≤ C' * ang v ^ 3 := mul_le_mul_of_nonneg_right hC' hp
     obtain ⟨a, b, c⟩ := hC v
     rw [e] at a b c
     exact ⟨a.trans k, b.trans k, c.trans k⟩)

/-! ### Functions of `(t, y)` that vary on the scale `1/ε` -/

/-- `f` is `C¹` at `q`, at most `N`, and its two partial derivatives are at most `N ε`. -/
private def FeSlow (ε N : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ 1 f q ∧ |f q| ≤ N ∧
    ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f D q ∧ |D (1, 0)| ≤ N * ε ∧ |D (0, 1)| ≤ N * ε

private lemma FeSlow.mono {ε N N' : ℝ} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (h : FeSlow ε N f q) (hε : 0 ≤ ε) (hN : N ≤ N') :
    FeSlow ε N' f q := by
  first
  | (obtain ⟨h1, h2, D, h3, h4, h5⟩ := h
     have k : N * ε ≤ N' * ε := mul_le_mul_of_nonneg_right hN hε
     exact ⟨h1, h2.trans hN, D, h3, h4.trans k, h5.trans k⟩)

private lemma FeSlow.mul {ε N₁ N₂ : ℝ} {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : FeSlow ε N₁ f q) (hg : FeSlow ε N₂ g q) :
    FeSlow ε (2 * N₁ * N₂) (fun x => f x * g x) q := by
  first
  | (obtain ⟨f1, f2, D, f3, f4, f5⟩ := hf
     obtain ⟨g1, g2, E, g3, g4, g5⟩ := hg
     have hN₁ : 0 ≤ N₁ := (abs_nonneg _).trans f2
     have hN₂ : 0 ≤ N₂ := (abs_nonneg _).trans g2
     have hd : HasFDerivAt (fun x => f x * g x) (f q • E + g q • D) q := f3.mul g3
     have ha : ∀ v, (f q • E + g q • D) v = f q * E v + g q * D v := fun v => by
       first
       | rfl
       | simp
     have key : ∀ v, |D v| ≤ N₁ * ε → |E v| ≤ N₂ * ε → |(f q • E + g q • D) v| ≤ 2 * N₁ * N₂ * ε := by
       intro v hD hE
       rw [ha]
       have a1 := fe_abs_mul f2 hE
       have a2 := fe_abs_mul g2 hD
       have a3 := abs_add_le (f q * E v) (g q * D v)
       calc |f q * E v + g q * D v| ≤ N₁ * (N₂ * ε) + N₂ * (N₁ * ε) := by linarith only [a1, a2, a3]
         _ = 2 * N₁ * N₂ * ε := by ring
     refine ⟨f1.mul g1, ?_, _, hd, key _ f4 g4, key _ f5 g5⟩
     have a1 := fe_abs_mul f2 g2
     have a2 : 0 ≤ N₁ * N₂ := mul_nonneg hN₁ hN₂
     calc |f q * g q| ≤ N₁ * N₂ := a1
       _ ≤ 2 * N₁ * N₂ := by linarith only [a2])

/-- The composition with a function of one variable. -/
private lemma FeSlow.comp {ε N : ℝ} (hε : 0 ≤ ε) (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : FeSlow ε N f q) {h : ℝ → ℝ} {h' : ℝ}
    (hd : HasDerivAt h h' (f q)) (hc : ContDiffAt ℝ 1 h (f q)) (h0 : |h (f q)| ≤ N ^ 3) (h1 : |h'| ≤ N ^ 3) :
    FeSlow ε (N ^ 4) (fun x => h (f x)) q := by
  first
  | (obtain ⟨f1, f2, D, f3, f4, f5⟩ := hf
     have hd' : HasFDerivAt (fun x => h (f x)) (h' • D) q := hd.comp_hasFDerivAt q f3
     have key : ∀ v, |D v| ≤ N * ε → |(h' • D) v| ≤ N ^ 4 * ε := by
       intro v hv
       have e : (h' • D) v = h' * D v := by
         first
         | rfl
         | simp
       rw [e]
       calc |h' * D v| ≤ N ^ 3 * (N * ε) := fe_abs_mul h1 hv
         _ = N ^ 4 * ε := by ring
     refine ⟨ContDiffAt.comp (x := q) (g := h) (f := f) hc f1, h0.trans ?_, _, hd', key _ f4, key _ f5⟩
     exact pow_le_pow_right₀ hN (by norm_num))

private lemma fe_sqrt_bounds {N x : ℝ} (hN : 1 ≤ N) (h1 : N⁻¹ ≤ x) (h2 : x ≤ N) :
    0 < x ∧ 0 < Real.sqrt x ∧ (Real.sqrt x)⁻¹ ≤ N ∧ N⁻¹ ≤ (Real.sqrt x)⁻¹ ∧ x⁻¹ ≤ N := by
  first
  | (have hN0 : 0 < N := by linarith only [hN]
     have hi : 0 < N⁻¹ := inv_pos.2 hN0
     have hi1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
     have hx : 0 < x := hi.trans_le h1
     have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
     have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
     have h3 : N⁻¹ ≤ Real.sqrt x := by
       by_contra hcon
       push_neg at hcon
       nlinarith only [hcon, hsq, h1, hi1, hs, hi]
     have h4 : Real.sqrt x ≤ N := by
       by_contra hcon
       push_neg at hcon
       nlinarith only [hcon, hsq, h2, hN]
     exact ⟨hx, hs, (inv_le_comm₀ hN0 hs).1 h3, inv_anti₀ hs h4, (inv_le_comm₀ hN0 hx).1 h1⟩)

private lemma FeSlow.inv_sqrt {ε N : ℝ} (hε : 0 ≤ ε) (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : FeSlow ε N f q) (hl : N⁻¹ ≤ f q) :
    FeSlow ε (N ^ 4) (fun x => (Real.sqrt (f x))⁻¹) q := by
  first
  | (obtain ⟨hx, hs, h3, -, -⟩ := fe_sqrt_bounds hN hl ((le_abs_self _).trans hf.2.1)
     have hw : 0 < (Real.sqrt (f q))⁻¹ := inv_pos.2 hs
     have hd : HasDerivAt (fun x => (Real.sqrt x)⁻¹) (-(1 / (2 * Real.sqrt (f q))) / Real.sqrt (f q) ^ 2) (f q) :=
       (Real.hasDerivAt_sqrt hx.ne').inv hs.ne'
     have hc : ContDiffAt ℝ 1 (fun x => (Real.sqrt x)⁻¹) (f q) := (Real.contDiffAt_sqrt hx.ne').inv hs.ne'
     have hp : (Real.sqrt (f q))⁻¹ ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hw.le h3 3
     have hp0 : 0 ≤ (Real.sqrt (f q))⁻¹ ^ 3 := pow_nonneg hw.le 3
     refine FeSlow.comp hε hN hf hd hc ?_ ?_
     · rw [abs_of_pos hw]
       calc (Real.sqrt (f q))⁻¹ ≤ N := h3
         _ = N ^ 1 := (pow_one N).symm
         _ ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num)
     · have e : -(1 / (2 * Real.sqrt (f q))) / Real.sqrt (f q) ^ 2 = -((Real.sqrt (f q))⁻¹ ^ 3 / 2) := by ring
       rw [e, abs_neg, abs_of_nonneg (by linarith only [hp0])]
       linarith only [hp, hp0])

private lemma FeSlow.inv {ε N : ℝ} (hε : 0 ≤ ε) (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : FeSlow ε N f q) (hl : N⁻¹ ≤ f q) :
    FeSlow ε (N ^ 4) (fun x => (f x)⁻¹) q := by
  first
  | (obtain ⟨hx, -, -, -, h5⟩ := fe_sqrt_bounds hN hl ((le_abs_self _).trans hf.2.1)
     have hw : 0 < (f q)⁻¹ := inv_pos.2 hx
     have hd : HasDerivAt (fun x : ℝ => x⁻¹) (-(f q ^ 2)⁻¹) (f q) := hasDerivAt_inv hx.ne'
     have hc : ContDiffAt ℝ 1 (fun x : ℝ => x⁻¹) (f q) := contDiffAt_inv ℝ hx.ne'
     refine FeSlow.comp hε hN hf hd hc ?_ ?_
     · rw [abs_of_pos hw]
       calc (f q)⁻¹ ≤ N := h5
         _ = N ^ 1 := (pow_one N).symm
         _ ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num)
     · have e : -(f q ^ 2)⁻¹ = -((f q)⁻¹ ^ 2) := by rw [inv_pow]
       rw [e, abs_neg, abs_of_nonneg (sq_nonneg _)]
       calc (f q)⁻¹ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hw.le h5 2
         _ ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num))

/-- A `C¹` function in the units of the flow, read in the units of the mean free path. -/
private lemma fe_scaled {k : ℝ × ℝ → ℝ} {ε N : ℝ} (hε : 0 < ε) {t y : ℝ} (hk : ContDiffAt ℝ 1 k (ε * t, ε * y))
    (h0 : |k (ε * t, ε * y)| ≤ N) (h1 : |fderiv ℝ k (ε * t, ε * y) (1, 0)| ≤ N) (h2 : |fderiv ℝ k (ε * t, ε * y) (0, 1)| ≤ N) :
    ∀ᶠ q in 𝓝 ((t, y) : ℝ × ℝ), FeSlow ε (N + 1) (fun q => k (ε * q.1, ε * q.2)) q := by
  first
  | (have hcD : ContinuousAt (fderiv ℝ k) (ε * t, ε * y) :=
       (hk.fderiv_right (m := 0) (by norm_num)).continuousAt
     have c1 : ContinuousAt (fun z => fderiv ℝ k z ((1, 0) : ℝ × ℝ)) (ε * t, ε * y) := hcD.clm_apply continuousAt_const
     have c2 : ContinuousAt (fun z => fderiv ℝ k z ((0, 1) : ℝ × ℝ)) (ε * t, ε * y) := hcD.clm_apply continuousAt_const
     have e0 : ∀ᶠ z in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), ContDiffAt ℝ 1 k z := hk.eventually (by first | simp | norm_num)
     have e1 : ∀ᶠ z in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), |k z| < N + 1 :=
       hk.continuousAt.abs.eventually_lt continuousAt_const (by linarith only [h0])
     have e2 : ∀ᶠ z in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), |fderiv ℝ k z ((1, 0) : ℝ × ℝ)| < N + 1 :=
       c1.abs.eventually_lt continuousAt_const (by linarith only [h1])
     have e3 : ∀ᶠ z in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), |fderiv ℝ k z ((0, 1) : ℝ × ℝ)| < N + 1 :=
       c2.abs.eventually_lt continuousAt_const (by linarith only [h2])
     have hS : ContDiff ℝ 1 (fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) :=
       (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
     have hT : Tendsto (fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) (𝓝 (t, y)) (𝓝 (ε * t, ε * y)) :=
       hS.continuous.continuousAt
     filter_upwards [hT.eventually e0, hT.eventually e1, hT.eventually e2, hT.eventually e3] with q g0 g1 g2 g3
     have hSd : HasFDerivAt (fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
       (hasFDerivAt_id q).const_smul ε
     have hkd : HasFDerivAt k (fderiv ℝ k (ε * q.1, ε * q.2)) (ε * q.1, ε * q.2) :=
       (g0.differentiableAt one_ne_zero).hasFDerivAt
     have hd : HasFDerivAt (fun q : ℝ × ℝ => k (ε * q.1, ε * q.2))
         ((fderiv ℝ k (ε * q.1, ε * q.2)).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
       HasFDerivAt.comp (x := q) (g := k) (f := fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) hkd hSd
     have key : ∀ v : ℝ × ℝ, |fderiv ℝ k (ε * q.1, ε * q.2) v| < N + 1 →
         |((fderiv ℝ k (ε * q.1, ε * q.2)).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) v| ≤ (N + 1) * ε := by
       intro v hv
       have e : ((fderiv ℝ k (ε * q.1, ε * q.2)).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) v =
           fderiv ℝ k (ε * q.1, ε * q.2) v * ε := by
         change fderiv ℝ k (ε * q.1, ε * q.2) (ε • v) = _
         rw [map_smul, smul_eq_mul, mul_comm]
       rw [e, abs_mul, abs_of_pos hε]
       exact mul_le_mul_of_nonneg_right hv.le hε.le
     exact ⟨ContDiffAt.comp (x := q) (g := k) (f := fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) g0 hS.contDiffAt, g1.le, _, hd,
       key _ g2, key _ g3⟩)

/-! ### Partial derivatives -/

private lemma fe_partials {f : ℝ × ℝ → ℝ} {s z : ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivAt f D (s, z)) :
    HasDerivAt (fun r => f (r, z)) (D (1, 0)) s ∧ HasDerivAt (fun r => f (s, r)) (D (0, 1)) z := by
  first
  | (exact ⟨HasFDerivAt.comp_hasDerivAt (x := s) (f := fun r : ℝ => ((r, z) : ℝ × ℝ)) h ((hasDerivAt_id s).prodMk (hasDerivAt_const s z)),
         HasFDerivAt.comp_hasDerivAt (x := z) (f := fun r : ℝ => ((s, r) : ℝ × ℝ)) h ((hasDerivAt_const z s).prodMk (hasDerivAt_id z))⟩)

/-- The derivative in the second variable of a `C²` function is `C¹`, and its partial derivatives are second derivatives. -/
private lemma fe_slope {k : ℝ → ℝ → ℝ} {s z : ℝ} (hk : ContDiffAt ℝ 2 (Function.uncurry k) (s, z)) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => deriv (k q.1) q.2) (s, z) ∧
      |fderiv ℝ (fun q : ℝ × ℝ => deriv (k q.1) q.2) (s, z) (1, 0)| ≤ Ref.second k s z ∧
      |fderiv ℝ (fun q : ℝ × ℝ => deriv (k q.1) q.2) (s, z) (0, 1)| ≤ Ref.second k s z := by
  first
  | (have hD : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry k)) (s, z) := hk.fderiv_right (by first | norm_num | exact one_add_one_eq_two.le)
     have hev : (fun q : ℝ × ℝ => deriv (k q.1) q.2) =ᶠ[𝓝 (s, z)] fun q => fderiv ℝ (Function.uncurry k) q (0, 1) := by
       have h2 : ∀ᶠ q in 𝓝 ((s, z) : ℝ × ℝ), ContDiffAt ℝ 2 (Function.uncurry k) q := hk.eventually (by first | simp | norm_num)
       filter_upwards [h2] with q hq
       obtain ⟨a, b⟩ := q
       exact (fe_partials (hq.differentiableAt (by first | exact two_ne_zero | norm_num)).hasFDerivAt).2.deriv
     have hDd : HasFDerivAt (fderiv ℝ (Function.uncurry k)) (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z)) (s, z) :=
       (hD.differentiableAt one_ne_zero).hasFDerivAt
     have hd : HasFDerivAt (fun q => fderiv ℝ (Function.uncurry k) q ((0, 1) : ℝ × ℝ))
         ((fderiv ℝ (Function.uncurry k) (s, z)).comp (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) +
           (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z)).flip (0, 1)) (s, z) :=
       hDd.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) ((s, z) : ℝ × ℝ))
     have hv : ∀ v : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => deriv (k q.1) q.2) (s, z) v =
         fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) v (0, 1) := by
       intro v
       rw [hev.fderiv_eq, hd.fderiv]
       simp
     have hs : Ref.second k s z = |fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (1, 0) (1, 0)| +
         |fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (1, 0) (0, 1)| +
         |fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (0, 1) (0, 1)| := flowAux_second_eq hk
     have p1 := abs_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (1, 0) (1, 0))
     have p2 := abs_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (1, 0) (0, 1))
     have p3 := abs_nonneg (fderiv ℝ (fderiv ℝ (Function.uncurry k)) (s, z) (0, 1) (0, 1))
     refine ⟨(hD.clm_apply contDiffAt_const).congr_of_eventuallyEq hev, ?_, ?_⟩
     · rw [hv, hs]
       linarith only [p1, p3]
     · rw [hv, hs]
       linarith only [p1, p2])

private lemma fe_ref_a (G : Ref) (s z : ℝ) : G.a s z = deriv (G.u s) z := by
  first
  | rfl
  | simp [Ref.a]

private lemma fe_ref_b (G : Ref) (s z : ℝ) : G.b s z = deriv (G.θ s) z := by
  first
  | rfl
  | simp [Ref.b]

private lemma fe_ref_pres (G : Ref) (s z : ℝ) : G.pres s z = G.θ s z / G.τ s z := by
  first
  | rfl
  | (simp [Ref.pres]; done)
  | (simp [Ref.pres, div_eq_mul_inv]; done)
  | (simp [Ref.pres, div_eq_mul_inv, mul_comm]; done)
  | (unfold Ref.pres; ring)

/-! ### One term of the function -/

private lemma fe_path {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {p r : ℝ → ℝ} {p' r' s : ℝ} (hp : HasDerivAt p p' s) (hr : HasDerivAt r r' s)
    (c : Vec3) : HasDerivAt (fun x => p x * χ (r x • c)) (p' * χ (r s • c) + p s * (r' * fderiv ℝ χ (r s • c) c)) s := by
  first
  | (have h1 : HasFDerivAt χ (fderiv ℝ χ (r s • c)) (r s • c) := (hχ.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
     have h2 : HasDerivAt (fun x => χ (r x • c)) (fderiv ℝ χ (r s • c) (r' • c)) s :=
       HasFDerivAt.comp_hasDerivAt (x := s) (f := fun x => r x • c) h1 (hr.smul_const c)
     rw [map_smul, smul_eq_mul] at h2
     exact hp.mul h2)

/-- The bounds for one term `P χ(r c)` at a point. -/
private lemma fe_term {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {C M ε : ℝ} (hg : FeGrow C χ) (hC : 1 ≤ C) (hM : 1 ≤ M) (hε : 0 < ε)
    {P r : ℝ × ℝ → ℝ} {s z : ℝ} (hP : FeSlow ε M P (s, z)) (hr : FeSlow ε M r (s, z)) (hr0 : M⁻¹ ≤ r (s, z)) (c : Vec3) :
    ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × Vec3 => P x.1 * χ (r x.1 • x.2)) ((s, z), c) ∧
      |P (s, z) * χ (r (s, z) • c)| ≤ C * M ^ 6 * ang c ^ 3 ∧
      (∃ L : Vec3 →L[ℝ] ℝ, HasFDerivAt (fun c => P (s, z) * χ (r (s, z) • c)) L c ∧ ‖L‖ ≤ C * M ^ 6 * ang c ^ 3) ∧
      (∃ d : ℝ, HasDerivAt (fun x => P (x, z) * χ (r (x, z) • c)) d s ∧ |d| ≤ 2 * C * M ^ 6 * ε * ang c ^ 3) ∧
      ∃ d : ℝ, HasDerivAt (fun x => P (s, x) * χ (r (s, x) • c)) d z ∧ |d| ≤ 2 * C * M ^ 6 * ε * ang c ^ 3 := by
  first
  | (obtain ⟨P1, P2, D, P3, P4, P5⟩ := hP
     obtain ⟨r1, r2, E, r3, r4, r5⟩ := hr
     have hM0 : 0 < M := by linarith only [hM]
     have hrp : 0 < r (s, z) := (inv_pos.2 hM0).trans_le hr0
     have hri : |(r (s, z))⁻¹| ≤ M := by
       rw [abs_of_pos (inv_pos.2 hrp)]
       exact (inv_le_comm₀ hM0 hrp).1 hr0
     obtain ⟨A, hA⟩ : ∃ A, A = ang c ^ 3 := ⟨_, rfl⟩
     have hA0 : 0 ≤ A := by
       rw [hA]
       exact pow_nonneg (by linarith only [(fe_ang c).1]) 3
     have hang : C * ang (r (s, z) • c) ^ 3 ≤ C * (M ^ 3 * A) := by
       rw [hA]
       exact mul_le_mul_of_nonneg_left (fe_ang_smul hM r2 c) (by linarith only [hC])
     obtain ⟨g1, g2, g3⟩ := hg (r (s, z) • c)
     have b1 := g1.trans hang
     have b2 := g2.trans hang
     have b3 := g3.trans hang
     have hCA : 0 ≤ C * A := mul_nonneg (by linarith only [hC]) hA0
     have pw : ∀ n : ℕ, n ≤ 6 → C * A * M ^ n ≤ C * A * M ^ 6 := fun n hn =>
       mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hn) hCA
     -- the derivative in the direction `c`
     have b4 : |fderiv ℝ χ (r (s, z) • c) c| ≤ M * (C * (M ^ 3 * A)) := by
       have e : fderiv ℝ χ (r (s, z) • c) c = (r (s, z))⁻¹ * fderiv ℝ χ (r (s, z) • c) (r (s, z) • c) := by
         rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hrp.ne', one_mul]
       rw [e]
       exact fe_abs_mul hri b3
     have dle : ∀ p' r' : ℝ, |p'| ≤ M * ε → |r'| ≤ M * ε →
         |p' * χ (r (s, z) • c) + P (s, z) * (r' * fderiv ℝ χ (r (s, z) • c) c)| ≤ 2 * C * M ^ 6 * ε * ang c ^ 3 := by
       intro p' r' hp' hr'
       have a1 := fe_abs_mul hp' b1
       have a2 := fe_abs_mul P2 (fe_abs_mul hr' b4)
       have a3 := abs_add_le (p' * χ (r (s, z) • c)) (P (s, z) * (r' * fderiv ℝ χ (r (s, z) • c) c))
       have a4 := mul_le_mul_of_nonneg_right (pw 4 (by norm_num)) hε.le
       have e1 : M * ε * (C * (M ^ 3 * A)) = C * A * M ^ 4 * ε := by ring
       have e2 : M * (M * ε * (M * (C * (M ^ 3 * A)))) = C * A * M ^ 6 * ε := by ring
       rw [← hA]
       have e3 : 2 * C * M ^ 6 * ε * A = C * A * M ^ 6 * ε + C * A * M ^ 6 * ε := by ring
       rw [e3]
       linarith only [a1, a2, a3, a4, e1, e2]
     have hPd := fe_partials P3
     have hrd := fe_partials r3
     refine ⟨?_, ?_, ?_, ⟨_, fe_path hχ hPd.1 hrd.1 c, dle _ _ P4 r4⟩, ⟨_, fe_path hχ hPd.2 hrd.2 c, dle _ _ P5 r5⟩⟩
     · have q1 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × Vec3 => P x.1) ((s, z), c) :=
         ContDiffAt.comp (x := ((s, z), c)) (g := P) (f := fun x : (ℝ × ℝ) × Vec3 => x.1) P1 contDiffAt_fst
       have q2 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × Vec3 => r x.1) ((s, z), c) :=
         ContDiffAt.comp (x := ((s, z), c)) (g := r) (f := fun x : (ℝ × ℝ) × Vec3 => x.1) r1 contDiffAt_fst
       have q3 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × Vec3 => r x.1 • x.2) ((s, z), c) := q2.smul contDiffAt_snd
       have q4 : ContDiffAt ℝ 1 (fun x : (ℝ × ℝ) × Vec3 => χ (r x.1 • x.2)) ((s, z), c) :=
         ContDiffAt.comp (x := ((s, z), c)) (g := χ) (f := fun x : (ℝ × ℝ) × Vec3 => r x.1 • x.2) hχ.contDiffAt q3
       exact q1.mul q4
     · have a1 := fe_abs_mul P2 b1
       have e1 : M * (C * (M ^ 3 * A)) = C * A * M ^ 4 := by ring
       have e2 : C * M ^ 6 * ang c ^ 3 = C * A * M ^ 6 := by rw [hA]; ring
       rw [e2]
       linarith only [a1, e1, pw 4 (by norm_num)]
     · have h1 : HasFDerivAt χ (fderiv ℝ χ (r (s, z) • c)) (r (s, z) • c) :=
         (hχ.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
       have h2 : HasFDerivAt (fun c : Vec3 => r (s, z) • c) (r (s, z) • ContinuousLinearMap.id ℝ Vec3) c :=
         (hasFDerivAt_id c).const_smul (r (s, z))
       have h3 : HasFDerivAt (fun c : Vec3 => χ (r (s, z) • c))
           ((fderiv ℝ χ (r (s, z) • c)).comp (r (s, z) • ContinuousLinearMap.id ℝ Vec3)) c :=
         HasFDerivAt.comp (x := c) (g := χ) (f := fun c : Vec3 => r (s, z) • c) h1 h2
       have e : (fderiv ℝ χ (r (s, z) • c)).comp (r (s, z) • ContinuousLinearMap.id ℝ Vec3) =
           r (s, z) • fderiv ℝ χ (r (s, z) • c) := by
         ext v
         change fderiv ℝ χ (r (s, z) • c) (r (s, z) • v) = r (s, z) • fderiv ℝ χ (r (s, z) • c) v
         rw [map_smul]
       rw [e] at h3
       refine ⟨_, h3.const_mul (P (s, z)), ?_⟩
       rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
       have a1 : |r (s, z)| * ‖fderiv ℝ χ (r (s, z) • c)‖ ≤ M * (C * (M ^ 3 * A)) :=
         mul_le_mul r2 b2 (norm_nonneg _) hM0.le
       have a2 : |P (s, z)| * (|r (s, z)| * ‖fderiv ℝ χ (r (s, z) • c)‖) ≤ M * (M * (C * (M ^ 3 * A))) :=
         mul_le_mul P2 a1 (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hM0.le
       have e1 : M * (M * (C * (M ^ 3 * A))) = C * A * M ^ 5 := by ring
       have e2 : C * M ^ 6 * ang c ^ 3 = C * A * M ^ 6 := by rw [hA]; ring
       rw [e2]
       linarith only [a2, e1, pw 5 (by norm_num)])

/-- The bounds for the sum of two terms. -/
private lemma fe_sum {χ₁ χ₄ : Vec3 → ℝ} (hχ₁ : ContDiff ℝ 1 χ₁) (hχ₄ : ContDiff ℝ 1 χ₄) {C M ε : ℝ} (hg₁ : FeGrow C χ₁) (hg₄ : FeGrow C χ₄)
    (hC : 1 ≤ C) (hM : 1 ≤ M) (hε : 0 < ε) {P R r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hP : FeSlow ε M P p) (hR : FeSlow ε M R p)
    (hr : FeSlow ε M r p) (hr0 : M⁻¹ ≤ r p) {F : Approx}
    (hF : F.ψ₀ = fun s z c => -(ε * (P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)))) :
    ExpBound (4 * C * M ^ 6) ε 3 F p := by
  first
  | (obtain ⟨s, z⟩ := p
     intro c
     obtain ⟨a1, a2, ⟨L, a3, a4⟩, ⟨d, a5, a6⟩, ⟨d', a7, a8⟩⟩ := fe_term hχ₁ hg₁ hC hM hε hP hr hr0 c
     obtain ⟨b1, b2, ⟨L', b3, b4⟩, ⟨e, b5, b6⟩, ⟨e', b7, b8⟩⟩ := fe_term hχ₄ hg₄ hC hM hε hR hr hr0 c
     rw [hF]
     have k3 : HasFDerivAt (fun c => -(ε * (P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)))) (-(ε • (L + L'))) c :=
       ((a3.add b3).const_mul ε).neg
     have k5 : HasDerivAt (fun x => -(ε * (P (x, z) * χ₁ (r (x, z) • c) + R (x, z) * χ₄ (r (x, z) • c)))) (-(ε * (d + e))) s :=
       ((a5.add b5).const_mul ε).neg
     have k7 : HasDerivAt (fun x => -(ε * (P (s, x) * χ₁ (r (s, x) • c) + R (s, x) * χ₄ (r (s, x) • c)))) (-(ε * (d' + e'))) z :=
       ((a7.add b7).const_mul ε).neg
     have db : ∀ x x' : ℝ, |x| ≤ 2 * C * M ^ 6 * ε * ang c ^ 3 → |x'| ≤ 2 * C * M ^ 6 * ε * ang c ^ 3 →
         |-(ε * (x + x'))| ≤ 4 * C * M ^ 6 * ε ^ 2 * ang c ^ 3 := by
       intro x x' hx hx'
       rw [abs_neg, abs_mul, abs_of_pos hε]
       have h1 : |x + x'| ≤ 4 * C * M ^ 6 * ε * ang c ^ 3 := by linarith only [abs_add_le x x', hx, hx']
       calc ε * |x + x'| ≤ ε * (4 * C * M ^ 6 * ε * ang c ^ 3) := mul_le_mul_of_nonneg_left h1 hε.le
         _ = 4 * C * M ^ 6 * ε ^ 2 * ang c ^ 3 := by ring
     refine ⟨?_, ?_, ?_, ?_⟩
     · exact ((contDiffAt_const (c := ε)).mul (a1.add b1)).neg
     · change |-(ε * (P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)))| +
         ‖fderiv ℝ (fun c => -(ε * (P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)))) c‖ ≤ _
       rw [k3.fderiv, norm_neg, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hε, ← mul_add]
       have h1 := abs_add_le (P (s, z) * χ₁ (r (s, z) • c)) (R (s, z) * χ₄ (r (s, z) • c))
       have h2 := norm_add_le L L'
       have h3 : |P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)| + ‖L + L'‖ ≤ 4 * C * M ^ 6 * ang c ^ 3 := by
         linarith only [h1, h2, a2, a4, b2, b4]
       calc ε * (|P (s, z) * χ₁ (r (s, z) • c) + R (s, z) * χ₄ (r (s, z) • c)| + ‖L + L'‖)
           ≤ ε * (4 * C * M ^ 6 * ang c ^ 3) := mul_le_mul_of_nonneg_left h3 hε.le
         _ = 4 * C * M ^ 6 * ε * ang c ^ 3 := by ring
     · change |deriv (fun x => -(ε * (P (x, z) * χ₁ (r (x, z) • c) + R (x, z) * χ₄ (r (x, z) • c)))) s| ≤ _
       rw [k5.deriv]
       exact db _ _ a6 b6
     · change |deriv (fun x => -(ε * (P (s, x) * χ₁ (r (s, x) • c) + R (s, x) * χ₄ (r (s, x) • c)))) z| ≤ _
       rw [k7.deriv]
       exact db _ _ a8 b8)

/-- The bounds for the first term of the series at a point, from the bounds for `a`, `b` and `θ`. -/
private lemma fe_point {χ₁ χ₄ : Vec3 → ℝ} (hχ₁ : ContDiff ℝ 1 χ₁) (hχ₄ : ContDiff ℝ 1 χ₄) {C N ε : ℝ} (hg₁ : FeGrow C χ₁) (hg₄ : FeGrow C χ₄)
    (hC : 1 ≤ C) (hN : 1 ≤ N) (hε : 0 < ε) {A B Θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hA : FeSlow ε N A p) (hB : FeSlow ε N B p)
    (hΘ : FeSlow ε N Θ p) (hl : N⁻¹ ≤ Θ p) {F : Approx}
    (hF : F.ψ₀ = fun s z c => ε * firstExp χ₁ χ₄ (A (s, z)) (B (s, z)) (Θ (s, z)) c) :
    ExpBound (4 * C * (2 * N ^ 5) ^ 6) ε 3 F p := by
  first
  | (have hr := FeSlow.inv_sqrt hε.le hN hΘ hl
     have hi := FeSlow.inv hε.le hN hΘ hl
     obtain ⟨-, -, -, hr1, -⟩ := fe_sqrt_bounds hN hl ((le_abs_self _).trans hΘ.2.1)
     have n4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
     have e5 : N ^ 5 = N ^ 4 * N := by ring
     have n5 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
     have n1 : N ≤ N ^ 5 := by
       calc N = N ^ 1 := (pow_one N).symm
         _ ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
     have hM : 1 ≤ 2 * N ^ 5 := by linarith only [n4, n5]
     have eM : 2 * N ^ 4 * N = 2 * N ^ 5 := by ring
     have hP := hr.mul hA
     have hR := hi.mul hB
     rw [eM] at hP hR
     have hr0 : (2 * N ^ 5)⁻¹ ≤ (Real.sqrt (Θ p))⁻¹ :=
       (inv_anti₀ (by linarith only [hN]) (by linarith only [n1, hN])).trans hr1
     refine fe_sum hχ₁ hχ₄ hg₁ hg₄ hC hM hε hP hR (hr.mono hε.le (by linarith only [n4, n5])) hr0 ?_
     rw [hF]
     funext s z c
     unfold firstExp
     try beta_reduce
     ring)

/-- The bounds near a point of the strip. -/
private lemma fe_near {χ₁ χ₄ : Vec3 → ℝ} (hχ₁ : ContDiff ℝ 1 χ₁) (hχ₄ : ContDiff ℝ 1 χ₄) {C N ε : ℝ} (hg₁ : FeGrow C χ₁) (hg₄ : FeGrow C χ₄)
    (hC : 1 ≤ C) (hN : 1 ≤ N) (hε : 0 < ε) {G : Ref} {t y : ℝ} (Rs : ℝ)
    (su : ContDiffAt ℝ 2 (Function.uncurry G.u) (ε * t, ε * y)) (sθ : ContDiffAt ℝ 2 (Function.uncurry G.θ) (ε * t, ε * y))
    (ha : |G.a (ε * t) (ε * y)| ≤ N) (hb : |G.b (ε * t) (ε * y)| ≤ N) (hθ : |G.θ (ε * t) (ε * y)| ≤ N) (hθ0 : N⁻¹ ≤ G.θ (ε * t) (ε * y))
    (hu2 : Ref.second G.u (ε * t) (ε * y) ≤ N) (hθ2 : Ref.second G.θ (ε * t) (ε * y) ≤ N)
    (hθt : |deriv (fun s => G.θ s (ε * y)) (ε * t)| ≤ N) :
    ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound (4 * C * (2 * (N + 1) ^ 5) ^ 6) ε 3 (firstApprox G χ₁ χ₄ ε Rs) p := by
  first
  | (have ea : (fun q : ℝ × ℝ => deriv (G.u q.1) q.2) = fun q => G.a q.1 q.2 := funext fun q => (fe_ref_a G q.1 q.2).symm
     have eb : (fun q : ℝ × ℝ => deriv (G.θ q.1) q.2) = fun q => G.b q.1 q.2 := funext fun q => (fe_ref_b G q.1 q.2).symm
     obtain ⟨a1, a2, a3⟩ := fe_slope su
     obtain ⟨b1, b2, b3⟩ := fe_slope sθ
     rw [ea] at a1 a2 a3
     rw [eb] at b1 b2 b3
     have hd := fe_partials (sθ.differentiableAt (by first | exact two_ne_zero | norm_num)).hasFDerivAt
     have t1 : |fderiv ℝ (Function.uncurry G.θ) (ε * t, ε * y) (1, 0)| ≤ N := by
       rw [← hd.1.deriv]
       exact hθt
     have t2 : |fderiv ℝ (Function.uncurry G.θ) (ε * t, ε * y) (0, 1)| ≤ N := by
       rw [← hd.2.deriv]
       rw [fe_ref_b] at hb
       exact hb
     have hA := fe_scaled (k := fun q : ℝ × ℝ => G.a q.1 q.2) hε a1 ha (a2.trans hu2) (a3.trans hu2)
     have hB := fe_scaled (k := fun q : ℝ × ℝ => G.b q.1 q.2) hε b1 hb (b2.trans hθ2) (b3.trans hθ2)
     have hΘ := fe_scaled (k := Function.uncurry G.θ) hε (sθ.of_le (by norm_num)) hθ t1 t2
     have hN0 : 0 < N := by linarith only [hN]
     have hlt : (N + 1)⁻¹ < Function.uncurry G.θ (ε * t, ε * y) :=
       (inv_strictAnti₀ hN0 (by linarith only [])).trans_le hθ0
     have hT : Tendsto (fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) (𝓝 (t, y)) (𝓝 (ε * t, ε * y)) :=
       ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)).continuousAt
     have hc : Tendsto (fun q : ℝ × ℝ => Function.uncurry G.θ (ε * q.1, ε * q.2)) (𝓝 (t, y))
         (𝓝 (Function.uncurry G.θ (ε * t, ε * y))) := sθ.continuousAt.tendsto.comp hT
     filter_upwards [hA, hB, hΘ, hc.eventually (eventually_gt_nhds hlt)] with p k1 k2 k3 k4
     exact fe_point hχ₁ hχ₄ hg₁ hg₄ hC (by linarith only [hN]) hε k1 k2 k3 k4.le rfl)

private lemma fe_time {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (T / ε)) : ε * t ∈ Icc 0 T := by
  first
  | (refine ⟨mul_nonneg hε.le ht.1, ?_⟩
     have h := (le_div_iff₀ hε).1 ht.2
     linarith only [h, mul_comm t ε])

/-- (A2) for the first term of the series, with the power three. -/
theorem first_exp {T m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hG : FlowUnit T m B K U G X) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution 3 zeta₁ χ₁) (h₄ : IsLinSolution 3 zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Rs, ∀ t ∈ Icc 0 (T / ε), ∀ y,
      (∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound C ε 3 (firstApprox G χ₁ χ₄ ε Rs) p) ∧
        ((K + 1) / ε ≤ |y| → ∀ c, (firstApprox G χ₁ χ₄ ε Rs).ψ₀ t y c = 0) := by
  first
  | (obtain ⟨C₁, hC₁⟩ := fe_growth h₁
     obtain ⟨C₄, hC₄⟩ := fe_growth h₄
     obtain ⟨C, hC⟩ : ∃ C, C = |C₁| + |C₄| + 1 := ⟨_, rfl⟩
     have x1 := abs_nonneg C₁
     have x2 := abs_nonneg C₄
     have x3 := le_abs_self C₁
     have x4 := le_abs_self C₄
     have hC1 : 1 ≤ C := by linarith only [hC, x1, x2]
     have hm := hG.m_pos
     have hB := hG.one_le_B
     have hK := hG.one_le_K
     have hmi : 0 < m⁻¹ := inv_pos.2 hm
     have hBm : 0 ≤ B / m * K := mul_nonneg (div_nonneg (by linarith only [hB]) hm.le) (by linarith only [hK])
     obtain ⟨N, hN⟩ : ∃ N, N = 1 + B + K + m⁻¹ + B / m * K := ⟨_, rfl⟩
     have hN1 : 1 ≤ N := by linarith only [hN, hB, hK, hmi, hBm]
     have hNm : N⁻¹ ≤ m := (inv_le_comm₀ hm (by linarith only [hN1])).1 (by linarith only [hN, hB, hK, hBm])
     have hfin : (1 : ℝ) ≤ 4 * C * (2 * (N + 1) ^ 5) ^ 6 := by
       have p1 : (1 : ℝ) ≤ (N + 1) ^ 5 := one_le_pow₀ (by linarith only [hN1])
       have p2 : (1 : ℝ) ≤ (2 * (N + 1) ^ 5) ^ 6 := one_le_pow₀ (by linarith only [p1])
       nlinarith only [p2, hC1]
     refine ⟨_, hfin, ?_⟩
     intro ε hε Rs t ht y
     have hε0 : 0 < ε := hε.1
     have hs := fe_time hε0 ht
     have sl := hG.slopes _ hs (ε * y)
     have q1 := abs_nonneg (G.a (ε * t) (ε * y))
     have q2 := abs_nonneg (deriv (G.τ (ε * t)) (ε * y))
     have q3 := abs_nonneg (G.b (ε * t) (ε * y))
     constructor
     · have se := hG.second _ hs (ε * y)
       have r1 := Ref.second_nonneg' G.τ (ε * t) (ε * y)
       have r2 := Ref.second_nonneg' G.u (ε * t) (ε * y)
       have r3 := Ref.second_nonneg' G.θ (ε * t) (ε * y)
       obtain ⟨t1, t2⟩ := hG.box_θ _ hs (ε * y)
       obtain ⟨t3, t4⟩ := hG.box_τ _ hs (ε * y)
       have ha : |G.a (ε * t) (ε * y)| ≤ K := by linarith only [sl, q2, q3]
       have hθt : |deriv (fun s => G.θ s (ε * y)) (ε * t)| ≤ N := by
         rw [hG.energy _ hs (ε * y), fe_ref_pres]
         have hτ : 0 < G.τ (ε * t) (ε * y) := hm.trans_le t3
         have u1 : |G.θ (ε * t) (ε * y) / G.τ (ε * t) (ε * y)| ≤ B / m := by
           rw [abs_of_nonneg (div_nonneg (hm.le.trans t1) hτ.le)]
           exact div_le_div₀ (by linarith only [hB]) t2 hm t3
         have u2 : |(-(2 / 3) : ℝ)| ≤ 1 := by
           rw [abs_neg, abs_of_nonneg (by norm_num)]
           norm_num
         have u3 := fe_abs_mul (fe_abs_mul u2 u1) ha
         calc |-(2 / 3) * (G.θ (ε * t) (ε * y) / G.τ (ε * t) (ε * y)) * G.a (ε * t) (ε * y)| ≤ 1 * (B / m) * K := u3
           _ = B / m * K := by ring
           _ ≤ N := by linarith only [hN, hB, hK, hmi]
       refine fe_near (fe_chi h₁).1 (fe_chi h₄).1 (hC₁ C (by linarith only [hC, x2, x3])) (hC₄ C (by linarith only [hC, x1, x4]))
         hC1 hN1 hε0 Rs (hG.smooth_u _ hs _) (hG.smooth_θ _ hs _) ?_ ?_ ?_ (hNm.trans t1) ?_ ?_ hθt
       · linarith only [ha, hN, hB, hmi, hBm]
       · linarith only [sl, q1, q2, hN, hB, hmi, hBm]
       · rw [abs_of_nonneg (hm.le.trans t1)]
         linarith only [t2, hN, hK, hmi, hBm]
       · linarith only [se, r1, r3, hN, hB, hmi, hBm]
       · linarith only [se, r1, r2, hN, hB, hmi, hBm]
     · intro hy c
       have h1 : K + 1 ≤ |y| * ε := (div_le_iff₀ hε0).1 hy
       have h2 : K < |ε * y| := by
         rw [abs_mul, abs_of_pos hε0]
         linarith only [h1, mul_comm |y| ε]
       have h3 := hG.far₁ _ hs _ h2
       have ha : G.a (ε * t) (ε * y) = 0 := abs_eq_zero.1 (by linarith only [h3, q1, q2, q3])
       have hb : G.b (ε * t) (ε * y) = 0 := abs_eq_zero.1 (by linarith only [h3, q1, q2, q3])
       change ε * firstExp χ₁ χ₄ (G.a (ε * t) (ε * y)) (G.b (ε * t) (ε * y)) (G.θ (ε * t) (ε * y)) c = 0
       rw [ha, hb]
       unfold firstExp
       ring)

/-! ### The linear equation -/

private lemma fe_zeta₁ (w : Vec3) : zeta₁ w = w 0 ^ 2 - ‖w‖ ^ 2 / 3 := by
  first
  | rfl
  | (simp [zeta₁]; done)
  | (unfold zeta₁; ring)

private lemma fe_zeta₄ (w : Vec3) : zeta₄ w = w 0 * (‖w‖ ^ 2 / 2 - 5 / 2) := by
  first
  | rfl
  | (simp [zeta₄]; done)
  | (unfold zeta₄; ring)

/-- The scaling of the linear operator. -/
private lemma fe_linL_scale {α l : ℝ} (hα : 0 < α) (hl : 0 < l) {k : Vec3 → ℝ} (hk : Continuous k) (z : Vec3) :
    linL (maxwellian α 0 (l ^ 2)) k (l • z) = α * l * linL stdGas (fun w => k (l • w)) z := by
  first
  | (have h : linL (maxwellian α 0 (l ^ 2)) k (l • z + 0) = α * l * linL stdGas (fun w => k (l • w + 0)) z := by
       first
       | (apply NearDual.linL_std <;> first | assumption | exact hk.measurable | exact hl.ne' | exact hl.le | exact hα.le)
       | (rw [NearDual.linL_std] <;> first | rfl | assumption | exact hk.measurable | exact hl.ne' | exact hl.le | exact hα.le)
     simpa only [add_zero] using h)

/-- The linear operator is linear. The functions grow at most like `⟨v⟩³`, so that all integrals exist. -/
private lemma fe_linL_comb {χ₁ χ₄ : Vec3 → ℝ} (c₁ : ContDiff ℝ 1 χ₁) (c₄ : ContDiff ℝ 1 χ₄) {C : ℝ} (g₁ : FeGrow C χ₁) (g₄ : FeGrow C χ₄)
    (p q : ℝ) (v : Vec3) :
    linL stdGas (fun w => p * χ₁ w + q * χ₄ w) v = p * linL stdGas χ₁ v + q * linL stdGas χ₄ v := by
  have e : ∀ w : Vec3, ang w ^ (3 : ℝ) = ang w ^ 3 := fun w => by exact_mod_cast Real.rpow_natCast (ang w) 3
  exact CorrAux.linL_comb (m := 3) (by norm_num) c₁.continuous.measurable c₄.continuous.measurable (fun w => by rw [e]; exact (g₁ w).1) (fun w => by rw [e]; exact (g₄ w).1) p q v

private lemma fe_algebra {ρ l θ ε a b x n : ℝ} (hl : 0 < l) (hθ : l ^ 2 = θ) :
    ρ * l * (-(ε * l⁻¹ * a) * ((l⁻¹ * x) ^ 2 - (l⁻¹ ^ 2 * n) / 3) + -(ε * θ⁻¹ * b) * ((l⁻¹ * x) * ((l⁻¹ ^ 2 * n) / 2 - 5 / 2))) =
      -(ρ * (ε * a) * (x ^ 2 - n / 3) / θ + ρ * (ε * b) / θ ^ 2 * (x * (n / 2 - 5 / 2 * θ))) := by
  first
  | (subst hθ
     have hl' : l ≠ 0 := hl.ne'
     field_simp
     ring)

/-! ### The orthogonality -/

private lemma fe_std_eq : stdGas = maxwellian 1 0 1 := by
  first
  | rfl
  | (funext v; simp [stdGas, maxwellian]; done)
  | (funext v; simp [stdGas, maxwellian]; ring_nf; done)

private lemma fe_maxw_form (a θ : ℝ) (v : Vec3) :
    maxwellian a 0 θ v = maxwellian a 0 θ 0 * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by
  first
  | (simp [maxwellian, neg_div]; done)
  | (simp [maxwellian, neg_div]; ring_nf; done)
  | (unfold maxwellian; simp only [sub_zero, norm_zero]; ring_nf; simp; done)

private lemma fe_std_pos : 0 < stdGas 0 := by
  first
  | (rw [fe_std_eq]
     first
     | (unfold maxwellian; positivity)
     | (simp [maxwellian]; positivity))

private lemma fe_std_form (v : Vec3) : stdGas v = stdGas 0 * Real.exp (-(‖v‖ ^ 2 / 2)) := by
  first
  | (have h := fe_maxw_form 1 1 v
     rw [← fe_std_eq, mul_one] at h
     exact h)

/-- In the scaled variable the Maxwellian is a multiple of the standard one. -/
private lemma fe_maxw_scale (α : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ κ : ℝ, ∀ w : Vec3, maxwellian α 0 (l ^ 2) (l • w) = κ * stdGas w := by
  first
  | (refine ⟨maxwellian α 0 (l ^ 2) 0 / stdGas 0, fun w => ?_⟩
     have h0 := fe_std_pos.ne'
     have e : ‖l • w‖ ^ 2 / (2 * l ^ 2) = ‖w‖ ^ 2 / 2 := by
       rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
       have hl' : l ≠ 0 := hl.ne'
       field_simp
     rw [fe_maxw_form α (l ^ 2) (l • w), fe_std_form w, e, ← mul_assoc, div_mul_cancel₀ _ h0])

/-- One orthogonality relation after the substitution. -/
private lemma fe_orth_key (α : ℝ) {l : ℝ} (hl : 0 < l) (k P : Vec3 → ℝ) (c : ℝ) (hP : ∀ w, P (l • w) = c * P w)
    (h : ∫ w, stdGas w * k (l • w) * P w = 0) : ∫ v, maxwellian α 0 (l ^ 2) v * k v * P v = 0 := by
  first
  | (obtain ⟨κ, hκ⟩ := fe_maxw_scale α hl
     have e := Measure.integral_comp_smul (volume : Measure Vec3) (fun v => maxwellian α 0 (l ^ 2) v * k v * P v) l
     have e2 : ∫ w : Vec3, maxwellian α 0 (l ^ 2) (l • w) * k (l • w) * P (l • w) = 0 := by
       have e3 : (fun w : Vec3 => maxwellian α 0 (l ^ 2) (l • w) * k (l • w) * P (l • w)) =
           fun w => (κ * c) * (stdGas w * k (l • w) * P w) := by
         funext w
         rw [hκ, hP]
         ring
       rw [e3, integral_const_mul, h, mul_zero]
     have e4 := e.symm.trans e2
     rcases smul_eq_zero.1 e4 with h5 | h5
     · exact absurd h5 (abs_pos.2 (inv_ne_zero (pow_ne_zero _ hl.ne'))).ne'
     · exact h5)

private lemma fe_orth_scale (α : ℝ) {l : ℝ} (hl : 0 < l) (k : Vec3 → ℝ) (h : OrthInv stdGas (fun w => k (l • w))) :
    OrthInv (maxwellian α 0 (l ^ 2)) k := by
  first
  | (have k0 := fe_orth_key α hl k (fun _ => 1) 1 (fun w => by simp)
     have k1 : ∀ i : Fin 3, _ := fun i => fe_orth_key α hl k (fun w => w i) l (fun w => by simp)
     have k2 := fe_orth_key α hl k (fun w => ‖w‖ ^ 2) (l ^ 2)
       (fun w => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
     first
     | (try unfold OrthInv at h
        try unfold OrthInv
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨?_, fun i => ?_, ?_⟩
        · first
          | (simpa only [mul_one] using k0 (by simpa only [mul_one] using h0))
          | (simpa only [mul_comm, mul_left_comm, mul_assoc, mul_one, one_mul] using
              k0 (by simpa only [mul_comm, mul_left_comm, mul_assoc, mul_one, one_mul] using h0))
        · first
          | exact k1 i (h1 i)
          | (simpa only [mul_comm, mul_left_comm, mul_assoc] using
              k1 i (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1 i))
        · first
          | exact k2 h2
          | (simpa only [mul_comm, mul_left_comm, mul_assoc] using
              k2 (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2))))

/-- `⟨v⟩⁶ ≤ 1728 e^{|v|²/4}`. -/
private lemma fe_ang_six (v : Vec3) : ang v ^ 6 ≤ 1728 * Real.exp (‖v‖ ^ 2 / 4) := by
  first
  | (have h1 : ang v ^ 2 ≤ 12 * Real.exp (‖v‖ ^ 2 / 12) := by
       rw [(fe_ang v).2]
       have h := Real.add_one_le_exp (‖v‖ ^ 2 / 12)
       linarith only [h]
     have h2 : Real.exp (‖v‖ ^ 2 / 12) ^ 3 = Real.exp (‖v‖ ^ 2 / 4) := by
       rw [← Real.exp_nat_mul]
       congr 1
       push_cast
       ring
     calc ang v ^ 6 = (ang v ^ 2) ^ 3 := by ring
       _ ≤ (12 * Real.exp (‖v‖ ^ 2 / 12)) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
       _ = 1728 * Real.exp (‖v‖ ^ 2 / 12) ^ 3 := by ring
       _ = 1728 * Real.exp (‖v‖ ^ 2 / 4) := by rw [h2])

private lemma fe_gauss_int : Integrable (fun v : Vec3 => Real.exp (-(‖v‖ ^ 2 / 4))) := by
  first
  | (have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec3) (b := ((1 / 4 : ℝ) : ℂ))
       (by rw [Complex.ofReal_re]; norm_num) 0 0).norm
     refine h.congr (Eventually.of_forall fun v => ?_)
     simp only [zero_mul, add_zero, Complex.norm_exp]
     congr 1
     have e : (-((1 / 4 : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) = ((-(1 / 4 * ‖v‖ ^ 2) : ℝ) : ℂ) := by
       push_cast
       ring
     rw [e, Complex.ofReal_re]
     ring)

/-- A function that grows at most like `⟨v⟩³`, times a polynomial of the order two, is integrable. -/
private lemma fe_int {χ P : Vec3 → ℝ} (c₁ : ContDiff ℝ 1 χ) {C : ℝ} (g₁ : FeGrow C χ) (hP : Continuous P)
    (hb : ∀ v, |P v| ≤ ang v ^ 2) : Integrable (fun v => stdGas v * χ v * P v) := by
  first
  | (have hc : Continuous (fun v => stdGas v * χ v * P v) := by
       have e : (fun v => stdGas v * χ v * P v) = fun v => stdGas 0 * Real.exp (-(‖v‖ ^ 2 / 2)) * χ v * P v := by
         funext v
         rw [← fe_std_form v]
       rw [e]
       have h1 : Continuous fun v : Vec3 => Real.exp (-(‖v‖ ^ 2 / 2)) :=
         Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 2).neg
       exact ((continuous_const.mul h1).mul c₁.continuous).mul hP
     refine (fe_gauss_int.const_mul (stdGas 0 * (|C| * 1728))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
     have ha := (fe_ang v).1
     have ha0 : 0 ≤ ang v := by linarith only [ha]
     have s0 := fe_std_pos
     have x1 : |χ v| ≤ |C| * ang v ^ 3 :=
       (g₁ v).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ha0 3))
     have x2 : |χ v * P v| ≤ |C| * ang v ^ 3 * ang v ^ 2 := fe_abs_mul x1 (hb v)
     have x3 : ang v ^ 5 ≤ 1728 * Real.exp (‖v‖ ^ 2 / 4) := (pow_le_pow_right₀ ha (by norm_num)).trans (fe_ang_six v)
     have x4 : |χ v * P v| ≤ |C| * (1728 * Real.exp (‖v‖ ^ 2 / 4)) := by
       calc |χ v * P v| ≤ |C| * ang v ^ 3 * ang v ^ 2 := x2
         _ = |C| * ang v ^ 5 := by ring
         _ ≤ |C| * (1728 * Real.exp (‖v‖ ^ 2 / 4)) := mul_le_mul_of_nonneg_left x3 (abs_nonneg C)
     have e1 : Real.exp (-(‖v‖ ^ 2 / 2)) * Real.exp (‖v‖ ^ 2 / 4) = Real.exp (-(‖v‖ ^ 2 / 4)) := by
       rw [← Real.exp_add]
       congr 1
       ring
     have x5 : |stdGas v| ≤ stdGas 0 * Real.exp (-(‖v‖ ^ 2 / 2)) := by
       rw [fe_std_form v, abs_of_pos (mul_pos s0 (Real.exp_pos _))]
     rw [Real.norm_eq_abs, mul_assoc]
     calc |stdGas v * (χ v * P v)| ≤ stdGas 0 * Real.exp (-(‖v‖ ^ 2 / 2)) * (|C| * (1728 * Real.exp (‖v‖ ^ 2 / 4))) :=
           fe_abs_mul x5 x4
       _ = stdGas 0 * (|C| * 1728) * (Real.exp (-(‖v‖ ^ 2 / 2)) * Real.exp (‖v‖ ^ 2 / 4)) := by ring
       _ = stdGas 0 * (|C| * 1728) * Real.exp (-(‖v‖ ^ 2 / 4)) := by rw [e1])

private lemma fe_comb_key {χ₁ χ₄ P : Vec3 → ℝ} (c₁ : ContDiff ℝ 1 χ₁) (c₄ : ContDiff ℝ 1 χ₄) {C : ℝ} (g₁ : FeGrow C χ₁) (g₄ : FeGrow C χ₄)
    (hP : Continuous P) (hb : ∀ v, |P v| ≤ ang v ^ 2) (p q : ℝ) (h₁ : ∫ v, stdGas v * χ₁ v * P v = 0)
    (h₄ : ∫ v, stdGas v * χ₄ v * P v = 0) : ∫ v, stdGas v * (p * χ₁ v + q * χ₄ v) * P v = 0 := by
  first
  | (have e : (fun v => stdGas v * (p * χ₁ v + q * χ₄ v) * P v) =
         fun v => p * (stdGas v * χ₁ v * P v) + q * (stdGas v * χ₄ v * P v) := by
       funext v
       ring
     rw [e, integral_add ((fe_int c₁ g₁ hP hb).const_mul p) ((fe_int c₄ g₄ hP hb).const_mul q), integral_const_mul, integral_const_mul,
       h₁, h₄, mul_zero, mul_zero, add_zero])

private lemma fe_coord (v : Vec3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  first
  | (have h := PiLp.norm_apply_le v i
     rwa [Real.norm_eq_abs] at h)
  | (have h := EuclideanSpace.norm_sq_eq v
     have h1 : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
     rw [← h, Real.norm_eq_abs, sq_abs] at h1
     exact abs_le_of_sq_le_sq h1 (norm_nonneg v))

private lemma fe_orth_comb {χ₁ χ₄ : Vec3 → ℝ} (c₁ : ContDiff ℝ 1 χ₁) (c₄ : ContDiff ℝ 1 χ₄) {C : ℝ} (g₁ : FeGrow C χ₁) (g₄ : FeGrow C χ₄)
    (o₁ : OrthInv stdGas χ₁) (o₄ : OrthInv stdGas χ₄) (p q : ℝ) : OrthInv stdGas (fun w => p * χ₁ w + q * χ₄ w) := by
  first
  | (have a1 : ∀ v : Vec3, (1 : ℝ) ≤ ang v ^ 2 := fun v => one_le_pow₀ (fe_ang v).1
     have k0 := fe_comb_key c₁ c₄ g₁ g₄ (P := fun _ => 1) continuous_const (fun v => by rw [abs_one]; exact a1 v) p q
     have hci : ∀ i : Fin 3, Continuous fun v : Vec3 => v i := fun i => by
       first
       | exact tb_coord_cont i
       | fun_prop
     have k1 : ∀ i : Fin 3, _ := fun i => fe_comb_key c₁ c₄ g₁ g₄ (P := fun v => v i) (hci i)
       (fun v => by
         have h := fe_coord v i
         have h2 := (fe_ang v).2
         nlinarith only [h, h2, sq_nonneg (‖v‖ - 1), norm_nonneg v]) p q
     have k2 := fe_comb_key c₁ c₄ g₁ g₄ (P := fun v => ‖v‖ ^ 2) (continuous_norm.pow 2)
       (fun v => by
         rw [abs_of_nonneg (sq_nonneg _), (fe_ang v).2]
         linarith only []) p q
     first
     | (try unfold OrthInv at o₁ o₄
        try unfold OrthInv
        obtain ⟨h0, h1, h2⟩ := o₁
        obtain ⟨j0, j1, j2⟩ := o₄
        refine ⟨?_, fun i => ?_, ?_⟩
        · first
          | (simpa only [mul_one] using k0 (by simpa only [mul_one] using h0) (by simpa only [mul_one] using j0))
          | (simpa only [mul_comm, mul_left_comm, mul_assoc, mul_one, one_mul] using
              k0 (by simpa only [mul_comm, mul_left_comm, mul_assoc, mul_one, one_mul] using h0)
                (by simpa only [mul_comm, mul_left_comm, mul_assoc, mul_one, one_mul] using j0))
        · first
          | exact k1 i (h1 i) (j1 i)
          | (simpa only [mul_comm, mul_left_comm, mul_assoc] using
              k1 i (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1 i)
                (by simpa only [mul_comm, mul_left_comm, mul_assoc] using j1 i))
        · first
          | exact k2 h2 j2
          | (simpa only [mul_comm, mul_left_comm, mul_assoc] using
              k2 (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2)
                (by simpa only [mul_comm, mul_left_comm, mul_assoc] using j2))))

private lemma fe_deriv_scale (f : ℝ → ℝ) (ε y : ℝ) : deriv (fun x => f (ε * x)) y = ε * deriv f (ε * y) := by
  first
  | (have h := deriv_comp_mul_left ε f y
     rw [smul_eq_mul] at h
     exact h)

/-- The first term solves the linear equation, and it is orthogonal to the null space. -/
theorem first_lin {T m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hG : FlowUnit T m B K U G X) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution 3 zeta₁ χ₁) (h₄ : IsLinSolution 3 zeta₄ χ₄) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (Rs : ℝ) {F : Approx}
    (hF : F = firstApprox G χ₁ χ₄ ε Rs) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    (∀ c, linL (F.maxw t y) (F.ψ₀ t y) c = -(F.ρ t y * deriv (F.u t) y * (c 0 ^ 2 - ‖c‖ ^ 2 / 3) / F.θ t y +
        F.ρ t y * deriv (F.θ t) y / F.θ t y ^ 2 * (c 0 * (‖c‖ ^ 2 / 2 - 5 / 2 * F.θ t y)))) ∧ OrthInv (F.maxw t y) (F.ψ₀ t y) := by
  first
  | (subst hF
     obtain ⟨C₁, hC₁⟩ := fe_growth h₁
     obtain ⟨C₄, hC₄⟩ := fe_growth h₄
     have g₁ := hC₁ (max C₁ C₄) (le_max_left _ _)
     have g₄ := hC₄ (max C₁ C₄) (le_max_right _ _)
     obtain ⟨c₁, e₁, o₁⟩ := fe_chi h₁
     obtain ⟨c₄, e₄, o₄⟩ := fe_chi h₄
     have hs := fe_time hε.1 ht
     have hθ : 0 < G.θ (ε * t) (ε * y) := hG.m_pos.trans_le (hG.box_θ _ hs _).1
     have hτ : 0 < (G.τ (ε * t) (ε * y))⁻¹ := inv_pos.2 (hG.m_pos.trans_le (hG.box_τ _ hs _).1)
     obtain ⟨l, hl⟩ : ∃ l, l = Real.sqrt (G.θ (ε * t) (ε * y)) := ⟨_, rfl⟩
     have hl0 : 0 < l := by
       rw [hl]
       exact Real.sqrt_pos.2 hθ
     have hl2 : l ^ 2 = G.θ (ε * t) (ε * y) := by
       rw [hl]
       exact Real.sq_sqrt hθ.le
     have hM : (firstApprox G χ₁ χ₄ ε Rs).maxw t y = maxwellian (G.τ (ε * t) (ε * y))⁻¹ 0 (l ^ 2) := by
       rw [hl2]
       rfl
     obtain ⟨k, hk⟩ : ∃ k : Vec3 → ℝ, k = (firstApprox G χ₁ χ₄ ε Rs).ψ₀ t y := ⟨_, rfl⟩
     have hk' : k = fun c => ε * -(l⁻¹ * G.a (ε * t) (ε * y) * χ₁ (l⁻¹ • c) +
         (G.θ (ε * t) (ε * y))⁻¹ * G.b (ε * t) (ε * y) * χ₄ (l⁻¹ • c)) := by
       rw [hk, hl]
       rfl
     have hcont : Continuous k := by
       rw [hk']
       exact continuous_const.mul ((continuous_const.mul (c₁.continuous.comp (continuous_const_smul l⁻¹))).add
         (continuous_const.mul (c₄.continuous.comp (continuous_const_smul l⁻¹)))).neg
     have hcomp : (fun w => k (l • w)) = fun w => -(ε * l⁻¹ * G.a (ε * t) (ε * y)) * χ₁ w +
         -(ε * (G.θ (ε * t) (ε * y))⁻¹ * G.b (ε * t) (ε * y)) * χ₄ w := by
       funext w
       rw [hk']
       have e : l⁻¹ • l • w = w := by rw [smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
       simp only [e]
       ring
     have hdu : deriv ((firstApprox G χ₁ χ₄ ε Rs).u t) y = ε * G.a (ε * t) (ε * y) := by
       rw [fe_ref_a]
       exact fe_deriv_scale (G.u (ε * t)) ε y
     have hdθ : deriv ((firstApprox G χ₁ χ₄ ε Rs).θ t) y = ε * G.b (ε * t) (ε * y) := by
       rw [fe_ref_b]
       exact fe_deriv_scale (G.θ (ε * t)) ε y
     constructor
     · intro c
       rw [hdu, hdθ, hM, ← hk]
       change _ = -((G.τ (ε * t) (ε * y))⁻¹ * (ε * G.a (ε * t) (ε * y)) * (c 0 ^ 2 - ‖c‖ ^ 2 / 3) / G.θ (ε * t) (ε * y) +
           (G.τ (ε * t) (ε * y))⁻¹ * (ε * G.b (ε * t) (ε * y)) / G.θ (ε * t) (ε * y) ^ 2 *
             (c 0 * (‖c‖ ^ 2 / 2 - 5 / 2 * G.θ (ε * t) (ε * y))))
       have hc : l • (l⁻¹ • c) = c := by rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
       have h := fe_linL_scale hτ hl0 hcont (l⁻¹ • c)
       rw [hc, hcomp, fe_linL_comb c₁ c₄ g₁ g₄, e₁, e₄, fe_zeta₁, fe_zeta₄] at h
       have h0 : (l⁻¹ • c) 0 = l⁻¹ * c 0 := by
         first
         | rfl
         | simp
       have hn : ‖l⁻¹ • c‖ ^ 2 = l⁻¹ ^ 2 * ‖c‖ ^ 2 := by
         rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
       rw [h0, hn] at h
       rw [h]
       exact fe_algebra hl0 hl2
     · rw [hM, ← hk]
       apply fe_orth_scale _ hl0
       rw [hcomp]
       exact fe_orth_comb c₁ c₄ g₁ g₄ o₁ o₄ _ _)

end HilbertExpansion
