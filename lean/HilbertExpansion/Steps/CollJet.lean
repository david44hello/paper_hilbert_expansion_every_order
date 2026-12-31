-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Jets

public import HilbertExpansion.Steps.FirstFields

import Mathlib.Analysis.Analytic.IsolatedZeros

import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.Analysis.Calculus.FDeriv.Analytic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic

@[expose] public section

/-!
# Taylor's formula for the collision term of a truncated series
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The definitions written out -/

private lemma cj_raw (ρ θ : ℝ) (w : Vec3) :
    maxwellian ρ 0 θ w = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * θ)) := by
  first
    | (have h : maxwellian ρ 0 θ w = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w - 0‖ ^ 2 / (2 * θ)) := rfl
       rw [h, sub_zero])
    | (unfold maxwellian; rw [sub_zero])
    | (simp [maxwellian]; done)
    | (simp only [maxwellian, sub_zero]; ring_nf; done)

private lemma cj_maxw {ρ θ : ℝ} (hθ : 0 < θ) (w : Vec3) :
    maxwellian ρ 0 θ w = ρ * Real.exp (-(3 / 2) * Real.log (2 * Real.pi * θ)) * Real.exp (-(‖w‖ ^ 2 / (2 * θ))) := by
  have h0 : 0 < 2 * Real.pi * θ := by positivity
  have h1 : Real.log (2 * Real.pi * θ) * (-(3 : ℝ) / 2) = -(3 / 2) * Real.log (2 * Real.pi * θ) := by ring
  rw [cj_raw, Real.rpow_def_of_pos h0, h1, neg_div]

private lemma cj_cd (φ : Vec3 → ℝ) (v w s : Vec3) :
    collDiff φ v w s = φ (vPost v w s) + φ (wPost v w s) - φ v - φ w := by
  first
    | rfl
    | (unfold collDiff; ring)
    | (simp only [collDiff]; ring)

private lemma cj_cd_sum (X : Series) (n : ℕ) (e t y : ℝ) (v w s : Vec3) :
    collDiff (X.ψs n e t y) v w s = ∑ j ∈ Finset.range n, e ^ (j + 1) * collDiff (X.ψ (j + 1) t y) v w s := by
  simp only [cj_cd, Series.ψs, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma cj_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 0 v).trans (angCut_le_ang 0 v)

/-- For a large radius the cut-off does nothing at `v`. -/
private lemma cj_angCut (v : Vec3) : angCut (ang v) v = ang v := by
  have h1 := cj_ang v
  have h : ang v ≤ Real.sqrt (1 + ang v ^ 2) := Real.le_sqrt_of_sq_le (by linarith only)
  exact min_eq_left h

/-- The powers of the velocities after a collision. -/
private lemma cj_post (q : ℕ) (v w : Vec3) (σ : Sphere2) :
    ang (vPost v w σ.1) ^ q ≤ 2 * 2 ^ q * (ang v * ang w) ^ q ∧ ang (wPost v w σ.1) ^ q ≤ 2 * 2 ^ q * (ang v * ang w) ^ q := by
  have hv := cj_ang v
  have hw := cj_ang w
  have pv : 1 ≤ ang v ^ q := one_le_pow₀ hv
  have pw : 1 ≤ ang w ^ q := one_le_pow₀ hw
  have hs : ∀ R : ℝ, 2 ^ q * (angCut R v ^ q + angCut R w ^ q) ≤ 2 * 2 ^ q * (ang v * ang w) ^ q := by
    intro R
    have a1 : angCut R v ^ q ≤ ang v ^ q := pow_le_pow_left₀ (angCut_nonneg R v) (angCut_le_ang R v) q
    have a2 : angCut R w ^ q ≤ ang w ^ q := pow_le_pow_left₀ (angCut_nonneg R w) (angCut_le_ang R w) q
    have a3 : ang v ^ q ≤ ang v ^ q * ang w ^ q := le_mul_of_one_le_right (by linarith only [pv]) pw
    have a4 : ang w ^ q ≤ ang v ^ q * ang w ^ q := le_mul_of_one_le_left (by linarith only [pw]) pv
    have a5 : (0 : ℝ) ≤ 2 ^ q := by positivity
    rw [mul_pow]
    calc 2 ^ q * (angCut R v ^ q + angCut R w ^ q) ≤ 2 ^ q * (2 * (ang v ^ q * ang w ^ q)) :=
          mul_le_mul_of_nonneg_left (by linarith only [a1, a2, a3, a4]) a5
      _ = 2 * 2 ^ q * (ang v ^ q * ang w ^ q) := by ring
  constructor
  · have h := (angCut_post (ang (vPost v w σ.1)) q v w σ).1
    rw [cj_angCut] at h
    exact h.trans (hs _)
  · have h := (angCut_post (ang (wPost v w σ.1)) q v w σ).2
    rw [cj_angCut] at h
    exact h.trans (hs _)

/-- The bounds for a function that grows like a power, at `w` and for its difference in a collision. -/
private lemma cj_growth {A₀ : ℝ} {q : ℕ} (hA : 0 ≤ A₀) {φ : Vec3 → ℝ} (h : ∀ c, |φ c| ≤ A₀ * ang c ^ q) (v w : Vec3) (σ : Sphere2) :
    |φ w| ≤ 6 * 2 ^ q * A₀ * (ang v * ang w) ^ q ∧ |collDiff φ v w σ.1| ≤ 6 * 2 ^ q * A₀ * (ang v * ang w) ^ q := by
  have pv : 1 ≤ ang v ^ q := one_le_pow₀ (cj_ang v)
  have pw : 1 ≤ ang w ^ q := one_le_pow₀ (cj_ang w)
  have p2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
  obtain ⟨H, hH⟩ : ∃ H, H = (ang v * ang w) ^ q := ⟨_, rfl⟩
  obtain ⟨a5, a6⟩ := cj_post q v w σ
  have a3 : ang v ^ q ≤ H := by rw [hH, mul_pow]; exact le_mul_of_one_le_right (by linarith only [pv]) pw
  have a4 : ang w ^ q ≤ H := by rw [hH, mul_pow]; exact le_mul_of_one_le_left (by linarith only [pw]) pv
  rw [← hH] at a5 a6 ⊢
  have hH0 : 0 ≤ A₀ * H := mul_nonneg hA (by linarith only [a3, pv])
  have b0 : A₀ * H ≤ 2 ^ q * (A₀ * H) := le_mul_of_one_le_left hH0 p2
  have b1 : |φ v| ≤ A₀ * H := (h v).trans (mul_le_mul_of_nonneg_left a3 hA)
  have b2 : |φ w| ≤ A₀ * H := (h w).trans (mul_le_mul_of_nonneg_left a4 hA)
  have b3 : |φ (vPost v w σ.1)| ≤ A₀ * (2 * 2 ^ q * H) := (h _).trans (mul_le_mul_of_nonneg_left a5 hA)
  have b4 : |φ (wPost v w σ.1)| ≤ A₀ * (2 * 2 ^ q * H) := (h _).trans (mul_le_mul_of_nonneg_left a6 hA)
  have e1 : A₀ * (2 * 2 ^ q * H) = 2 * (2 ^ q * (A₀ * H)) := by ring
  have e2 : 6 * 2 ^ q * A₀ * H = 6 * (2 ^ q * (A₀ * H)) := by ring
  rw [e1] at b3 b4
  rw [e2]
  refine ⟨by linarith only [b0, b2, hH0], ?_⟩
  rw [cj_cd]
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have c3 := abs_le.mp b3
  have c4 := abs_le.mp b4
  exact abs_le.mpr ⟨by linarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, b0],
    by linarith only [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, b0]⟩

/-! ### The function of a complex variable -/

private noncomputable def cjF (α w P D : ℂ) (s : ℝ) : ℂ :=
  α⁻¹ * Complex.exp (-(3 / 2) * Complex.log (2 * (Real.pi : ℂ) * w)) * Complex.exp (-((s : ℂ) / (2 * w))) * Complex.exp P * (Complex.exp D - 1)

private noncomputable def cjG (α θ P D s : ℝ) : ℝ :=
  α⁻¹ * Real.exp (-(3 / 2) * Real.log (2 * Real.pi * θ)) * Real.exp (-(s / (2 * θ))) * Real.exp P * (Real.exp D - 1)

private noncomputable def cjB (m E : ℝ) : ℝ := (m / 2)⁻¹ * Real.exp (-(3 / 2) * Real.log m) * Real.exp E * (Real.exp E + 1)

private lemma cjB_nonneg {m : ℝ} (hm : 0 < m) (E : ℝ) : 0 ≤ cjB m E := by
  unfold cjB; positivity

private lemma cj_two_pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma cj_half : (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]

private lemma cj_cast {θ : ℝ} (hθ : 0 < θ) (α P D s : ℝ) : cjF (α : ℂ) (θ : ℂ) (P : ℂ) (D : ℂ) s = ((cjG α θ P D s : ℝ) : ℂ) := by
  have h0 : 0 ≤ 2 * Real.pi * θ := by positivity
  have h : Complex.log (2 * (Real.pi : ℂ) * (θ : ℂ)) = ((Real.log (2 * Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log h0, cj_two_pi, ← Complex.ofReal_mul]
  unfold cjF cjG
  rw [h]
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (2 * Real.pi * θ) := ⟨_, rfl⟩
  rw [← hl, cj_half]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma cj_re_le (z : ℂ) : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)

private lemma cj_gauss {m K s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {w : ℂ} (h2 : m / 2 ≤ w.re) (h3 : ‖w‖ ≤ 2 * K) :
    m / (16 * K ^ 2) * s ≤ ((s : ℂ) / (2 * w)).re := by
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by linarith only [hm, h2]) (cj_re_le w)
  have hK : 0 < 2 * K := lt_of_lt_of_le hw h3
  have e1 : (s : ℂ) / (2 * w) = ((s / 2 : ℝ) : ℂ) * w⁻¹ := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← div_div]
    exact div_eq_mul_inv _ _
  have e2 : ((s : ℂ) / (2 * w)).re = s / 2 * (w.re / ‖w‖ ^ 2) := by
    rw [e1, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have h4 : ‖w‖ ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ hw.le h3 2
  have h5 : m / 2 / (2 * K) ^ 2 ≤ w.re / ‖w‖ ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hK 2) (pow_pos hw 2)]
    exact mul_le_mul h2 h4 (sq_nonneg _) (by linarith only [hm, h2])
  have h6 : s / 2 * (m / 2 / (2 * K) ^ 2) ≤ s / 2 * (w.re / ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left h5 (by linarith only [hs])
  have e3 : m / (16 * K ^ 2) * s = s / 2 * (m / 2 / (2 * K) ^ 2) := by
    have hK' : K ≠ 0 := by
      intro h
      rw [h] at hK
      norm_num at hK
    first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
  rw [e2, e3]
  exact h6

private lemma cj_norm {m K E s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {α w P D : ℂ} (h1 : m / 2 ≤ α.re) (h2 : m / 2 ≤ w.re)
    (h3 : ‖w‖ ≤ 2 * K) (h4 : P.re ≤ E) (h5 : D.re ≤ E) :
    ‖cjF α w P D s‖ ≤ cjB m E * Real.exp (-(m / (16 * K ^ 2) * s)) := by
  have hπ := Real.pi_gt_three
  have e1 : ‖α⁻¹‖ ≤ (m / 2)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (by linarith only [hm]) (h1.trans (cj_re_le α))
  have hv : ‖2 * (Real.pi : ℂ) * w‖ = 2 * Real.pi * ‖w‖ := by
    rw [norm_mul, cj_two_pi, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hv2 : m ≤ 2 * Real.pi * ‖w‖ := by
    have a1 : m / 2 ≤ ‖w‖ := h2.trans (cj_re_le w)
    have a2 : 3 * ‖w‖ ≤ Real.pi * ‖w‖ := mul_le_mul_of_nonneg_right hπ.le (norm_nonneg w)
    have a3 : 2 * Real.pi * ‖w‖ = 2 * (Real.pi * ‖w‖) := by ring
    rw [a3]
    linarith only [a1, a2, hm]
  have e2 : ‖Complex.exp (-(3 / 2) * Complex.log (2 * (Real.pi : ℂ) * w))‖ ≤ Real.exp (-(3 / 2) * Real.log m) := by
    rw [Complex.norm_exp, cj_half, Complex.re_ofReal_mul, Complex.log_re, hv]
    have a1 := Real.log_le_log hm hv2
    exact Real.exp_le_exp.mpr (by linarith only [a1])
  have e3 : ‖Complex.exp (-((s : ℂ) / (2 * w)))‖ ≤ Real.exp (-(m / (16 * K ^ 2) * s)) := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg (cj_gauss hm hs h2 h3))
  have e4 : ‖Complex.exp P‖ ≤ Real.exp E := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr h4
  have e5 : ‖Complex.exp D - 1‖ ≤ Real.exp E + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have := Real.exp_le_exp.mpr h5
    linarith only [this]
  have p2 : 0 ≤ Real.exp (-(3 / 2) * Real.log m) := (Real.exp_pos _).le
  have p3 : 0 ≤ Real.exp (-(m / (16 * K ^ 2) * s)) := (Real.exp_pos _).le
  have p4 : 0 ≤ Real.exp E := (Real.exp_pos _).le
  have p1 : 0 ≤ (m / 2)⁻¹ := inv_nonneg.mpr (by linarith only [hm])
  unfold cjF
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have f1 := mul_le_mul e1 e2 (norm_nonneg _) p1
  have f2 := mul_le_mul f1 e3 (norm_nonneg _) (mul_nonneg p1 p2)
  have f3 := mul_le_mul f2 e4 (norm_nonneg _) (mul_nonneg (mul_nonneg p1 p2) p3)
  have f4 := mul_le_mul f3 e5 (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4)
  refine f4.trans (le_of_eq ?_)
  unfold cjB
  ring

/-! ### The polynomials -/

private noncomputable def cjS (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range n, z ^ j * (a j : ℂ)

private noncomputable def cjT (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range n, z ^ (j + 1) * (a j : ℂ)

private lemma cjS_cast (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : cjS n a (x : ℂ) = ((∑ j ∈ Finset.range n, x ^ j * a j : ℝ) : ℂ) := by
  simp only [cjS, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma cjT_cast (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : cjT n a (x : ℂ) = ((∑ j ∈ Finset.range n, x ^ (j + 1) * a j : ℝ) : ℂ) := by
  simp only [cjT, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma cjS_diff (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : DifferentiableAt ℂ (cjS n a) z := by
  have h : Differentiable ℂ fun z : ℂ => ∑ j ∈ Finset.range n, z ^ j * (a j : ℂ) := by
    first
      | exact Differentiable.fun_sum fun j _ => (differentiable_id.pow j).mul_const _
      | fun_prop
  exact h z

private lemma cjT_diff (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : DifferentiableAt ℂ (cjT n a) z := by
  have h : Differentiable ℂ fun z : ℂ => ∑ j ∈ Finset.range n, z ^ (j + 1) * (a j : ℂ) := by
    first
      | exact Differentiable.fun_sum fun j _ => (differentiable_id.pow (j + 1)).mul_const _
      | fun_prop
  exact h z

private lemma cj_term {z : ℂ} (hz : ‖z‖ ≤ 1) {x K : ℝ} (hx : |x| ≤ K) (i : ℕ) : ‖z ^ (i + 1) * (x : ℂ)‖ ≤ K * ‖z‖ := by
  have h1 : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have h2 : ‖z‖ ^ (i + 1) ≤ ‖z‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg z) h1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm K]
  exact mul_le_mul h2 hx (abs_nonneg x) (norm_nonneg z)

private lemma cj_sum_le (n : ℕ) (f : ℕ → ℂ) {b : ℝ} (h : ∀ i < n, ‖f i‖ ≤ b) : ‖∑ i ∈ Finset.range n, f i‖ ≤ n * b := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma cjT_le {n : ℕ} {a : ℕ → ℝ} {K : ℝ} (ha : ∀ j < n, |a j| ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cjT n a z‖ ≤ n * (K * ‖z‖) :=
  cj_sum_le n _ fun i hi => cj_term hz (ha i hi) i

private lemma cjS_le {n : ℕ} {a : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (ha : ∀ j < n + 1, |a j| ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖cjS (n + 1) a z - (a 0 : ℂ)‖ ≤ (n + 1) * (K * ‖z‖) := by
  have e : cjS (n + 1) a z - (a 0 : ℂ) = ∑ i ∈ Finset.range n, z ^ (i + 1) * (a (i + 1) : ℂ) := by
    unfold cjS
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_sub_cancel_right]
  rw [e]
  have h := cj_sum_le n (fun i => z ^ (i + 1) * (a (i + 1) : ℂ)) fun i hi => cj_term hz (ha (i + 1) (Nat.succ_lt_succ hi)) i
  have h0 : 0 ≤ K * ‖z‖ := mul_nonneg hK (norm_nonneg z)
  refine h.trans ?_
  rw [add_mul, one_mul]
  exact le_add_of_nonneg_right h0

/-- The fields for small complex numbers. -/
private lemma cj_field {n : ℕ} {a : ℕ → ℝ} {m K r₁ : ℝ} (hK : 0 ≤ K) (hmK : m ≤ K) (ha0 : m ≤ a 0) (ha : ∀ j < n + 1, |a j| ≤ K) (hr1 : r₁ ≤ 1)
    (hr : ((n : ℝ) + 1) * (K * r₁) ≤ m / 2) {z : ℂ} (hz : ‖z‖ ≤ r₁) : m / 2 ≤ (cjS (n + 1) a z).re ∧ ‖cjS (n + 1) a z‖ ≤ 2 * K := by
  have h1 := cjS_le hK ha (hz.trans hr1)
  have h2 : ((n : ℝ) + 1) * (K * ‖z‖) ≤ ((n : ℝ) + 1) * (K * r₁) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hK) (by positivity)
  have h3 : ‖cjS (n + 1) a z - (a 0 : ℂ)‖ ≤ m / 2 := h1.trans (h2.trans hr)
  have h4 := (Complex.abs_re_le_norm (cjS (n + 1) a z - (a 0 : ℂ))).trans h3
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  have h5 := (abs_le.mp h4).1
  refine ⟨by linarith only [h5, ha0], ?_⟩
  have h6 : cjS (n + 1) a z = (cjS (n + 1) a z - (a 0 : ℂ)) + (a 0 : ℂ) := by ring
  have h7 : ‖((a 0 : ℝ) : ℂ)‖ ≤ K := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ha 0 (Nat.succ_pos n)
  have h8 : 0 ≤ m / 2 := (norm_nonneg _).trans h3
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  linarith only [h3, h7, h8, hmK]

private lemma cj_diffAt {n : ℕ} {a b p d : ℕ → ℝ} {m s : ℝ} (hm : 0 < m) {z : ℂ} (h1 : m / 2 ≤ (cjS n a z).re) (h2 : m / 2 ≤ (cjS n b z).re) :
    DifferentiableAt ℂ (fun z => cjF (cjS n a z) (cjS n b z) (cjT n p z) (cjT n d z) s) z := by
  have n1 : cjS n a z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h1
    linarith only [h1, hm]
  have n2 : 2 * cjS n b z ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    intro h
    rw [h, Complex.zero_re] at h2
    linarith only [h2, hm]
  have n3 : 2 * (Real.pi : ℂ) * cjS n b z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [cj_two_pi, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) (by linarith only [h2, hm])
  have hb := cjS_diff n b z
  have d1 : DifferentiableAt ℂ (fun z => (cjS n a z)⁻¹) z := (cjS_diff n a z).fun_inv n1
  have d2 : DifferentiableAt ℂ (fun z => Complex.exp (-(3 / 2) * Complex.log (2 * (Real.pi : ℂ) * cjS n b z))) z :=
    (((hb.const_mul (2 * (Real.pi : ℂ))).clog n3).const_mul (-(3 / 2))).cexp
  have d3 : DifferentiableAt ℂ (fun z => Complex.exp (-((s : ℂ) / (2 * cjS n b z)))) z :=
    ((differentiableAt_const (s : ℂ)).fun_div (hb.const_mul 2) n2).fun_neg.cexp
  have d4 : DifferentiableAt ℂ (fun z => Complex.exp (cjT n p z)) z := (cjT_diff n p z).cexp
  have d5 : DifferentiableAt ℂ (fun z => Complex.exp (cjT n d z) - 1) z := (cjT_diff n d z).cexp.sub_const 1
  exact (((d1.fun_mul d2).fun_mul d3).fun_mul d4).fun_mul d5

/-! ### Taylor's formula at one point -/

private lemma cj_jet {N : ℕ} {CJ : ℝ}
    (hJ : ∀ (r B : ℝ), 0 < r → ∀ (f : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ f (Metric.ball 0 r) → (∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B) →
      (∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) →
        (∀ j, |coef j g| ≤ B / r ^ j) ∧ ∀ x : ℝ, 0 ≤ x → |g x| ≤ B → |g x - ∑ j ∈ Finset.range N, x ^ j * coef j g| ≤ CJ * B * (x / r) ^ N)
    {n : ℕ} {a b p d : ℕ → ℝ} {m K r₁ Λ E s : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hmK : m ≤ K) (hr0 : 0 < r₁) (hr1 : r₁ ≤ 1)
    (hr : ((n : ℝ) + 1) * (K * r₁) ≤ m / 2) (hr' : ((n : ℝ) + 1) * r₁ ≤ 1) (hΛ : 1 ≤ Λ) (hE : 1 ≤ E) (hs : 0 ≤ s)
    (ha0 : m ≤ a 0) (hb0 : m ≤ b 0) (ha : ∀ j < n + 1, |a j| ≤ K) (hb : ∀ j < n + 1, |b j| ≤ K) (hp : ∀ j < n + 1, |p j| ≤ Λ) (hd : ∀ j < n + 1, |d j| ≤ Λ)
    {g : ℝ → ℝ} (hg : ∀ x : ℝ, |x| ≤ r₁ → g x = cjG (∑ j ∈ Finset.range (n + 1), x ^ j * a j) (∑ j ∈ Finset.range (n + 1), x ^ j * b j)
      (∑ j ∈ Finset.range (n + 1), x ^ (j + 1) * p j) (∑ j ∈ Finset.range (n + 1), x ^ (j + 1) * d j) s) :
    coef 0 g = 0 ∧ (∀ j, |coef j g| ≤ cjB m E * Real.exp (-(m / (16 * K ^ 2) * s)) / (r₁ / Λ) ^ j) ∧
      ∀ x : ℝ, 0 < x → x ≤ r₁ → (∑ j ∈ Finset.range (n + 1), x ^ (j + 1) * p j) ≤ E → (∑ j ∈ Finset.range (n + 1), x ^ (j + 1) * d j) ≤ E →
        |g x - ∑ j ∈ Finset.range N, x ^ j * coef j g| ≤ CJ * (cjB m E * Real.exp (-(m / (16 * K ^ 2) * s))) * (x / (r₁ / Λ)) ^ N := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hrr : r₁ / Λ ≤ r₁ := div_le_self hr0.le hΛ
  have fa : ∀ z : ℂ, ‖z‖ ≤ r₁ → m / 2 ≤ (cjS (n + 1) a z).re := fun z hz => (cj_field hK hmK ha0 ha hr1 hr hz).1
  have fb : ∀ z : ℂ, ‖z‖ ≤ r₁ → m / 2 ≤ (cjS (n + 1) b z).re ∧ ‖cjS (n + 1) b z‖ ≤ 2 * K := fun z hz => cj_field hK hmK hb0 hb hr1 hr hz
  -- the exponents on the small disc
  have ft : ∀ c : ℕ → ℝ, (∀ j < n + 1, |c j| ≤ Λ) → ∀ z : ℂ, ‖z‖ < r₁ / Λ → (cjT (n + 1) c z).re ≤ E := by
    intro c hc z hz
    have h1 := cjT_le hc ((hz.le.trans hrr).trans hr1)
    have h2 : Λ * ‖z‖ ≤ r₁ := by
      have h3 := (le_div_iff₀ hΛ0).mp hz.le
      linarith only [h3]
    have h4 : ((n + 1 : ℕ) : ℝ) * (Λ * ‖z‖) ≤ ((n + 1 : ℕ) : ℝ) * r₁ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    rw [Nat.cast_add, Nat.cast_one] at h1 h4
    exact (cj_re_le _).trans (h1.trans (h4.trans (hr'.trans hE)))
  have hreal : ∀ x : ℝ, |x| ≤ r₁ → cjF (cjS (n + 1) a (x : ℂ)) (cjS (n + 1) b (x : ℂ)) (cjT (n + 1) p (x : ℂ)) (cjT (n + 1) d (x : ℂ)) s = (g x : ℂ) := by
    intro x hx
    have hz : ‖(x : ℂ)‖ ≤ r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
    have h1 := (fb _ hz).1
    rw [cjS_cast, Complex.ofReal_re] at h1
    have hpos : 0 < ∑ j ∈ Finset.range (n + 1), x ^ j * b j := by linarith only [h1, hm]
    rw [cjS_cast, cjS_cast, cjT_cast, cjT_cast, cj_cast hpos, hg x hx]
  have hdisc := hJ (r₁ / Λ) (cjB m E * Real.exp (-(m / (16 * K ^ 2) * s))) (div_pos hr0 hΛ0)
    (fun z => cjF (cjS (n + 1) a z) (cjS (n + 1) b z) (cjT (n + 1) p z) (cjT (n + 1) d z) s) g
    (fun z hz => by
      have hz' : ‖z‖ < r₁ / Λ := mem_ball_zero_iff.mp hz
      have hz1 : ‖z‖ ≤ r₁ := hz'.le.trans hrr
      exact (cj_diffAt hm (fa z hz1) (fb z hz1).1).differentiableWithinAt)
    (fun z hz => by
      have hz' : ‖z‖ < r₁ / Λ := mem_ball_zero_iff.mp hz
      have hz1 : ‖z‖ ≤ r₁ := hz'.le.trans hrr
      exact cj_norm hm hs (fa z hz1) (fb z hz1).1 (fb z hz1).2 (ft p hp z hz') (ft d hd z hz'))
    (fun x hx => hreal x (hx.le.trans hrr))
  refine ⟨?_, hdisc.1, fun x hx0 hx hP hD => hdisc.2 x hx0.le ?_⟩
  · have h0 : g 0 = 0 := by
      rw [hg 0 (by rw [abs_zero]; exact hr0.le)]
      have h1 : ∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ (j + 1) * d j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), zero_mul]
      rw [h1, cjG, Real.exp_zero, sub_self, mul_zero]
    unfold coef
    rw [iteratedDeriv_zero, h0, zero_div]
  · have hx' : |x| ≤ r₁ := by rw [abs_of_pos hx0]; exact hx
    have hz : ‖(x : ℂ)‖ ≤ r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx'
    have h1 : |g x| = ‖((g x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, ← hreal x hx']
    refine cj_norm hm hs (fa _ hz) (fb _ hz).1 (fb _ hz).2 ?_ ?_
    · rw [cjT_cast, Complex.ofReal_re]; exact hP
    · rw [cjT_cast, Complex.ofReal_re]; exact hD

/-! ### The bounds for the coefficients on the strip -/

private lemma cj_onto {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∀ t ∈ Icc 0 T, ∀ y, ∃ x, (X.τ 0 t y)⁻¹ = (U t x).ρ ∧ X.θ 0 t y = (U t x).θ := by
  obtain ⟨m, B, K, G, Xm, hG⟩ := flowUnit_exists hU
  intro t ht y
  have h1 := (first_mass hU hG t ht (Xm t y)).1
  have hmono : StrictMono (Xm t) := by
    refine strictMono_of_deriv_pos fun z => ?_
    rw [(hG.space t ht z).deriv]
    exact lt_of_lt_of_le hG.m_pos (hG.box_τ t ht z).1
  have h2 := hmono.injective h1
  have h3 := hX.flow t ht (Xm t y)
  rw [h2] at h3
  exact ⟨Xm t y, congrArg (fun S : State => S.ρ) h3, congrArg (fun S : State => S.θ) h3⟩

private lemma cj_box {T L₀ : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Icc 0 T ×ˢ univ)) (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < f t x)
    (hl : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≤ -L₀, f t x = c) (hr : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≥ L₀, f t x = c) :
    ∃ m : ℝ, 0 < m ∧ ∃ M ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, m ≤ f t x ∧ f t x ≤ M := by
  obtain ⟨m, hm, -, h1⟩ := flowAux_low (f := fun q : ℝ × ℝ => f q.1 q.2) hf hl hr hpos
  obtain ⟨M, hM, h2⟩ := flowAux_bdd (f := fun q : ℝ × ℝ => f q.1 q.2) hf hl hr
  exact ⟨m, hm, M, hM, fun t ht x => ⟨h1 t ht x, (le_abs_self _).trans (h2 t ht x)⟩⟩

private lemma cj_base {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∃ K ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τ 0 t y ∧ m ≤ X.θ 0 t y ∧ ∀ j < k + 1, |X.τ j t y| ≤ K ∧ |X.θ j t y| ≤ K := by
  have honto := cj_onto hU hX
  obtain ⟨m₁, hm₁, M₁, hM₁, h1⟩ := cj_box (L₀ := L₀) (f := fun t x => (U t x).ρ) hU.smooth_ρ.continuousOn (fun t ht x => (hU.pos t ht x).1)
    (by obtain ⟨S, hS⟩ := hU.left; exact ⟨S.ρ, fun t ht x hx => congrArg (fun S : State => S.ρ) (hS t ht x hx)⟩)
    (by obtain ⟨S, hS⟩ := hU.right; exact ⟨S.ρ, fun t ht x hx => congrArg (fun S : State => S.ρ) (hS t ht x hx)⟩)
  obtain ⟨m₂, hm₂, M₂, hM₂, h2⟩ := cj_box (L₀ := L₀) (f := fun t x => (U t x).θ) hU.smooth_θ.continuousOn (fun t ht x => (hU.pos t ht x).2)
    (by obtain ⟨S, hS⟩ := hU.left; exact ⟨S.θ, fun t ht x hx => congrArg (fun S : State => S.θ) (hS t ht x hx)⟩)
    (by obtain ⟨S, hS⟩ := hU.right; exact ⟨S.θ, fun t ht x hx => congrArg (fun S : State => S.θ) (hS t ht x hx)⟩)
  have hM₁0 : 0 < M₁ := by linarith only [hM₁]
  have hτ0 : ∀ t ∈ Icc 0 T, ∀ y, M₁⁻¹ ≤ X.τ 0 t y ∧ X.τ 0 t y ≤ m₁⁻¹ := by
    intro t ht y
    obtain ⟨x, hx, -⟩ := honto t ht y
    have e : X.τ 0 t y = ((U t x).ρ)⁻¹ := by rw [← hx, inv_inv]
    obtain ⟨a1, a2⟩ := h1 t ht x
    rw [e]
    exact ⟨inv_anti₀ (lt_of_lt_of_le hm₁ a1) a2, inv_anti₀ hm₁ a1⟩
  have hθ0 : ∀ t ∈ Icc 0 T, ∀ y, m₂ ≤ X.θ 0 t y ∧ X.θ 0 t y ≤ M₂ := by
    intro t ht y
    obtain ⟨x, -, hx⟩ := honto t ht y
    rw [hx]
    exact h2 t ht x
  have hinv : 0 < M₁⁻¹ := inv_pos.mpr hM₁0
  have hinv' : 0 < m₁⁻¹ := inv_pos.mpr hm₁
  have hK : ∀ j : ℕ, ∃ K ≥ (1 : ℝ), j < k + 1 → ∀ t ∈ Icc 0 T, ∀ y, |X.τ j t y| ≤ K ∧ |X.θ j t y| ≤ K := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      refine ⟨m₁⁻¹ + M₂, by linarith only [hinv', hM₂], fun _ t ht y => ?_⟩
      obtain ⟨a1, a2⟩ := hτ0 t ht y
      obtain ⟨b1, b2⟩ := hθ0 t ht y
      exact ⟨abs_le.mpr ⟨by linarith only [a1, hinv, hinv', hM₂], by linarith only [a2, hM₂]⟩,
        abs_le.mpr ⟨by linarith only [b1, hm₂, hinv', hM₂], by linarith only [b2, hinv']⟩⟩
    · by_cases hjk : j < k + 1
      · obtain ⟨Lf, hf, -⟩ := hX.far
        have hjk' : j ≤ k := Nat.lt_succ_iff.mp hjk
        obtain ⟨K₁, hK₁, g1⟩ := mix_bounded (k := X.τ j) (fun t ht y => (hX.smooth_τ j hjk' t ht y).continuousAt)
          (fun t ht y hy => (hf j hj hjk' t ht y hy).1)
        obtain ⟨K₂, hK₂, g2⟩ := mix_bounded (k := X.θ j) (fun t ht y => (hX.smooth_θ j hjk' t ht y).continuousAt)
          (fun t ht y hy => (hf j hj hjk' t ht y hy).2.2)
        refine ⟨K₁ + K₂, by linarith only [hK₁, hK₂], fun _ t ht y => ⟨(g1 t ht y).trans ?_, (g2 t ht y).trans ?_⟩⟩
        · linarith only [hK₂]
        · linarith only [hK₁]
      · exact ⟨1, le_rfl, fun h => absurd h hjk⟩
  choose Kf hKf1 hKf2 using hK
  have hle : ∀ j < k + 1, Kf j ≤ ∑ i ∈ Finset.range (k + 1), Kf i := fun j hj =>
    Finset.single_le_sum (f := Kf) (fun i _ => zero_le_one.trans (hKf1 i)) (Finset.mem_range.mpr hj)
  refine ⟨min M₁⁻¹ m₂, lt_min hinv hm₂, (min_le_left _ _).trans (inv_le_one_of_one_le₀ hM₁), ∑ i ∈ Finset.range (k + 1), Kf i,
    (hKf1 0).trans (hle 0 (Nat.succ_pos k)), fun t ht y => ⟨(min_le_left _ _).trans (hτ0 t ht y).1, (min_le_right _ _).trans (hθ0 t ht y).1, fun j hj => ?_⟩⟩
  obtain ⟨a1, a2⟩ := hKf2 j hj t ht y
  exact ⟨a1.trans (hle j hj), a2.trans (hle j hj)⟩

private lemma cj_psi {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ A₀ ≥ (1 : ℝ), ∃ q : ℕ, ∀ j < k + 1, ∀ t ∈ Icc 0 T, ∀ y, Continuous (X.ψ (j + 1) t y) ∧ ∀ c, |X.ψ (j + 1) t y c| ≤ A₀ * ang c ^ q := by
  obtain ⟨A, q, h⟩ := hX.growth
  refine ⟨|A| + 1, by linarith only [abs_nonneg A], q, fun j hj t ht y => ?_⟩
  have h1 := (h (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hj) t ht y).self_of_nhds
  refine ⟨continuous_iff_continuousAt.mpr fun c => ?_, fun c => ?_⟩
  · have h2 : ContinuousAt (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (((t, y) : ℝ × ℝ), c) := (h1 c).1.continuousAt
    have h3 : ContinuousAt (fun c : Vec3 => (((t, y) : ℝ × ℝ), c)) c := (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (f := fun c : Vec3 => (((t, y) : ℝ × ℝ), c)) h2 h3
  · have h2 : |X.ψ (j + 1) t y c| + ‖fderiv ℝ (X.ψ (j + 1) t y) c‖ + |deriv (fun s => X.ψ (j + 1) s y c) t| +
        |deriv (fun z => X.ψ (j + 1) t z c) y| ≤ A * ang c ^ q := (h1 c).2
    have h3 : 0 ≤ ang c ^ q := by
      have := cj_ang c
      exact pow_nonneg (by linarith only [this]) q
    have h4 : A * ang c ^ q ≤ (|A| + 1) * ang c ^ q := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self A]) h3
    have p1 := norm_nonneg (fderiv ℝ (X.ψ (j + 1) t y) c)
    have p2 := abs_nonneg (deriv (fun s => X.ψ (j + 1) s y c) t)
    have p3 := abs_nonneg (deriv (fun z => X.ψ (j + 1) t z c) y)
    linarith only [h2, h4, p1, p2, p3]

/-! ### The constants -/

private lemma cj_pow {L H r₁ : ℝ} (hr0 : 0 < r₁) (hr1 : r₁ ≤ 1) (hL : 1 ≤ L) (hH : 1 ≤ H) : 1 ≤ L / r₁ * H ∧ (r₁ / (L * H))⁻¹ = L / r₁ * H := by
  have h1 : 1 ≤ L / r₁ := (one_le_div hr0).mpr (hr1.trans hL)
  refine ⟨h1.trans (le_mul_of_one_le_right (by linarith only [h1]) hH), ?_⟩
  rw [inv_div, mul_div_right_comm]

private lemma cj_ar1 {CJ b x L H r₁ : ℝ} {n j : ℕ} (hC : 1 ≤ CJ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hr0 : 0 < r₁) (hr1 : r₁ ≤ 1) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hj : j ≤ n) : b * x / (r₁ / (L * H)) ^ j ≤ CJ * (b + 1) * (L / r₁) ^ n * H ^ n * x := by
  obtain ⟨h1, h2⟩ := cj_pow hr0 hr1 hL hH
  have h3 : (L / r₁ * H) ^ j ≤ (L / r₁ * H) ^ n := pow_le_pow_right₀ h1 hj
  have h4 : b + 1 ≤ CJ * (b + 1) := le_mul_of_one_le_left (by linarith only [hb]) hC
  have h5 : b * x ≤ CJ * (b + 1) * x := mul_le_mul_of_nonneg_right (by linarith only [h4]) hx
  have h6 : 0 ≤ (L / r₁ * H) ^ n := pow_nonneg (by linarith only [h1]) n
  rw [div_eq_mul_inv (b * x), ← inv_pow, h2]
  calc b * x * (L / r₁ * H) ^ j ≤ b * x * (L / r₁ * H) ^ n := mul_le_mul_of_nonneg_left h3 (mul_nonneg hb hx)
    _ ≤ CJ * (b + 1) * x * (L / r₁ * H) ^ n := mul_le_mul_of_nonneg_right h5 h6
    _ = CJ * (b + 1) * (L / r₁) ^ n * H ^ n * x := by rw [mul_pow (L / r₁) H]; ring

private lemma cj_ar2 {CJ b x L H r₁ e : ℝ} {n : ℕ} (hC : 1 ≤ CJ) (hx : 0 ≤ x) (he : 0 ≤ e) (hr0 : 0 < r₁) (hr1 : r₁ ≤ 1) (hL : 1 ≤ L)
    (hH : 1 ≤ H) : CJ * (b * x) * (e / (r₁ / (L * H))) ^ n ≤ CJ * (b + 1) * (L / r₁) ^ n * e ^ n * H ^ n * x := by
  obtain ⟨h1, h2⟩ := cj_pow hr0 hr1 hL hH
  have h6 : 0 ≤ (e * (L / r₁ * H)) ^ n := pow_nonneg (mul_nonneg he (by linarith only [h1])) n
  have h7 : CJ * (b * x) ≤ CJ * ((b + 1) * x) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only) hx) (by linarith only [hC])
  rw [div_eq_mul_inv e, h2]
  calc CJ * (b * x) * (e * (L / r₁ * H)) ^ n ≤ CJ * ((b + 1) * x) * (e * (L / r₁ * H)) ^ n := mul_le_mul_of_nonneg_right h7 h6
    _ = CJ * (b + 1) * (L / r₁) ^ n * e ^ n * H ^ n * x := by rw [mul_pow e, mul_pow (L / r₁) H]; ring

private lemma cj_radius {m K : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hK : 1 ≤ K) (k : ℕ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ ((k : ℝ) + 1) * (K * r₁) ≤ m / 2 ∧ ((k : ℝ) + 1) * r₁ ≤ 1 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [this]
  have hkK : 1 ≤ ((k : ℝ) + 1) * K := one_le_mul_of_one_le_of_one_le hk hK
  have hr0 : 0 < m / 2 / (((k : ℝ) + 1) * K) := div_pos (by linarith only [hm]) (by linarith only [hkK])
  have e : ((k : ℝ) + 1) * (K * (m / 2 / (((k : ℝ) + 1) * K))) = m / 2 := by
    rw [← mul_assoc]
    have hne : 0 < ((k : ℝ) + 1) * K := by linarith only [hkK]
    exact mul_div_cancel₀ _ hne.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = m / 2 / (((k : ℝ) + 1) * K) := ⟨_, rfl⟩
  rw [← hr] at hr0 e
  have h1 : r ≤ K * r := le_mul_of_one_le_left hr0.le hK
  have h2 : ((k : ℝ) + 1) * r ≤ ((k : ℝ) + 1) * (K * r) := mul_le_mul_of_nonneg_left h1 (by linarith only [hk])
  have h3 : r ≤ ((k : ℝ) + 1) * r := le_mul_of_one_le_left hr0.le hk
  exact ⟨r, hr0, by linarith only [h2, h3, e, hm1], e.le, by linarith only [h2, e, hm1]⟩

/-- The right side: `F(w) (e^{Δψ} - 1)` and its Taylor coefficients up to the order `k + 1`. The bound for the remainder holds where the exponents are bounded by `A`. -/
theorem coll_jet {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ q : ℕ, ∃ β > (0 : ℝ), ∃ e ∈ Ioc (0 : ℝ) 1, ∀ A : ℝ, ∃ C ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, ∀ (c w : Vec3) (σ : Sphere2), coef 0 (fun e => X.coll k e t y c w σ) = 0 ∧
      (∀ j ≤ k + 1, |coef j (fun e => X.coll k e t y c w σ)| ≤ C * (ang c * ang w) ^ q * Real.exp (-(β * ‖w‖ ^ 2))) ∧
      ∀ ε ∈ Ioc (0 : ℝ) e, |X.ψs (k + 1) ε t y w| ≤ A → |collDiff (X.ψs (k + 1) ε t y) c w σ.1| ≤ A →
        |X.coll k ε t y c w σ - ∑ j ∈ Finset.range (k + 2), ε ^ j * coef j (fun e => X.coll k e t y c w σ)| ≤
          C * ε ^ (k + 2) * (ang c * ang w) ^ q * Real.exp (-(β * ‖w‖ ^ 2)) := by
  obtain ⟨m, hm, hm1, K, hK, hbase⟩ := cj_base hU hX
  obtain ⟨A₀, hA₀, q, hψ⟩ := cj_psi hX
  obtain ⟨r₁, hr0, hr1, hr, hr'⟩ := cj_radius hm hm1 hK k
  obtain ⟨CJ, hCJ, hJ⟩ := jet_bound (k + 2)
  have hK0 : 0 < K := by linarith only [hK]
  have hL : 1 ≤ 6 * 2 ^ q * A₀ := by
    have p2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
    have p3 : 1 ≤ 2 ^ q * A₀ := one_le_mul_of_one_le_of_one_le p2 hA₀
    have e : 6 * 2 ^ q * A₀ = 6 * (2 ^ q * A₀) := by ring
    rw [e]
    linarith only [p3]
  obtain ⟨L, hLe⟩ : ∃ L, L = 6 * 2 ^ q * A₀ := ⟨_, rfl⟩
  rw [← hLe] at hL
  refine ⟨q * (k + 2), m / (16 * K ^ 2), by positivity, r₁, ⟨hr0, hr1⟩, fun A => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = max A 1 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact le_max_right _ _
  have hEA : A ≤ E := by rw [hE]; exact le_max_left _ _
  have hB := cjB_nonneg hm E
  have hC1 : 1 ≤ CJ * (cjB m E + 1) * (L / r₁) ^ (k + 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCJ (by linarith only [hB]))
      (one_le_pow₀ ((one_le_div hr0).mpr (hr1.trans hL)))
  refine ⟨CJ * (cjB m E + 1) * (L / r₁) ^ (k + 2), hC1, fun t ht y c w σ => ?_⟩
  obtain ⟨hτ, hθ, hf⟩ := hbase t ht y
  have hH : 1 ≤ (ang c * ang w) ^ q := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (cj_ang c) (cj_ang w))
  obtain ⟨H, hHe⟩ : ∃ H, H = (ang c * ang w) ^ q := ⟨_, rfl⟩
  have hgr : ∀ j < k + 1, |X.ψ (j + 1) t y w| ≤ L * H ∧ |collDiff (X.ψ (j + 1) t y) c w σ.1| ≤ L * H := by
    intro j hj
    rw [hLe, hHe]
    exact cj_growth (by linarith only [hA₀]) (hψ j hj t ht y).2 c w σ
  have hg : ∀ x : ℝ, |x| ≤ r₁ → (fun e => X.coll k e t y c w σ) x =
      cjG (∑ j ∈ Finset.range (k + 1), x ^ j * X.τ j t y) (∑ j ∈ Finset.range (k + 1), x ^ j * X.θ j t y)
        (∑ j ∈ Finset.range (k + 1), x ^ (j + 1) * X.ψ (j + 1) t y w)
        (∑ j ∈ Finset.range (k + 1), x ^ (j + 1) * collDiff (X.ψ (j + 1) t y) c w σ.1) (‖w‖ ^ 2) := by
    intro x hx
    have hz : ‖(x : ℂ)‖ ≤ r₁ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
    have h1 := (cj_field (a := fun j => X.θ j t y) hK0.le (hm1.trans hK) hθ (fun j hj => (hf j hj).2) hr1 hr hz).1
    rw [cjS_cast, Complex.ofReal_re] at h1
    have h2 : 0 < X.θs k x t y := lt_of_lt_of_le (by linarith only [hm]) h1
    show maxwellian (X.τs k x t y)⁻¹ 0 (X.θs k x t y) w * Real.exp (X.ψs (k + 1) x t y w) *
      (Real.exp (collDiff (X.ψs (k + 1) x t y) c w σ.1) - 1) = _
    rw [cj_maxw h2, cj_cd_sum]
    rfl
  have hH1 : 1 ≤ H := by rw [hHe]; exact hH
  have hmain := cj_jet hJ (a := fun j => X.τ j t y) (b := fun j => X.θ j t y) (p := fun j => X.ψ (j + 1) t y w)
    (d := fun j => collDiff (X.ψ (j + 1) t y) c w σ.1) (s := ‖w‖ ^ 2) (E := E) hm hK0.le (hm1.trans hK) hr0 hr1 hr hr'
    (one_le_mul_of_one_le_of_one_le hL hH1) hE1 (by positivity) hτ hθ (fun j hj => (hf j hj).1) (fun j hj => (hf j hj).2)
    (fun j hj => (hgr j hj).1) (fun j hj => (hgr j hj).2) hg
  obtain ⟨m0, m1, m2⟩ := hmain
  have hx0 : 0 ≤ Real.exp (-(m / (16 * K ^ 2) * ‖w‖ ^ 2)) := (Real.exp_pos _).le
  have hHq : (ang c * ang w) ^ (q * (k + 2)) = H ^ (k + 2) := by rw [hHe, pow_mul]
  rw [hHq]
  refine ⟨m0, fun j hj => ?_, fun ε hε h1 h2 => ?_⟩
  · exact (m1 j).trans (cj_ar1 hCJ hB hx0 hr0 hr1 hL hH1 (hj.trans (Nat.le_succ _)))
  · have h3 : (∑ j ∈ Finset.range (k + 1), ε ^ (j + 1) * X.ψ (j + 1) t y w) ≤ E := ((le_abs_self _).trans h1).trans hEA
    have h4 : (∑ j ∈ Finset.range (k + 1), ε ^ (j + 1) * collDiff (X.ψ (j + 1) t y) c w σ.1) ≤ E := by
      rw [← cj_cd_sum]
      exact ((le_abs_self _).trans h2).trans hEA
    exact (m2 ε hε.1 hε.2 h3 h4).trans (cj_ar2 hCJ hx0 hε.1.le hr0 hr1 hL hH1)

/-! ### Derivatives of a family of functions that are analytic outside of zero -/

private noncomputable def cjQ (f : ℝ → ℝ) (e h : ℝ) : ℝ := h⁻¹ * (f (e + h) - f e)

/-- A function that is continuous outside of zero has the limit that it has along the rational numbers. -/
private lemma cj_rat {g : ℝ → ℝ} {η c : ℝ} (hη : 0 < η) (hg : ∀ x, 0 < |x| → |x| < η → ContinuousAt g x)
    (h : Tendsto (fun r : ℚ => if |(r : ℝ)| < η then g (r : ℝ) else 0) (comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] 0)) (𝓝 c)) :
    Tendsto g (𝓝[≠] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  have h1 := h (ε / 2) (half_pos hε)
  rw [eventually_comap, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ η, lt_min hδ hη, fun x hx hx0 => ?_⟩
  have hx0' : x ≠ 0 := hx0
  have hx' : |x| < min δ η := by rwa [Real.dist_eq, sub_zero] at hx
  have a1 : ∀ᶠ z in 𝓝 x, dist (g z) (g x) < ε / 2 :=
    Metric.tendsto_nhds.mp (hg x (abs_pos.mpr hx0') (lt_of_lt_of_le hx' (min_le_right _ _))) (ε / 2) (half_pos hε)
  have a2 : ∀ᶠ z in 𝓝 x, |z| < min δ η := (continuous_abs.tendsto x).eventually_lt_const hx'
  have a3 : ∀ᶠ z in 𝓝 x, z ≠ 0 := eventually_ne_nhds hx0'
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (a1.and (a2.and a3))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ρ by linarith only [hρ])
  have hr3 : dist (r : ℝ) x < ρ := by
    rw [Real.dist_eq, abs_of_pos (by linarith only [hr1])]
    linarith only [hr2]
  obtain ⟨b1, b2, b3⟩ := hb hr3
  have b4 : dist (if |(r : ℝ)| < η then g (r : ℝ) else 0) c < ε / 2 := h1 (show dist (r : ℝ) 0 < δ by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le b2 (min_le_left _ _)) b3 r rfl
  rw [if_pos (lt_of_lt_of_le b2 (min_le_right _ _))] at b4
  have b5 := dist_triangle (g x) (g (r : ℝ)) c
  have b6 := dist_comm (g x) (g (r : ℝ))
  linarith only [b1, b4, b5, b6]

private lemma cj_deriv_meas {P : Type*} [MeasurableSpace P] {F : P → ℝ → ℝ} {e η : ℝ} (hη : 0 < η)
    (hc : ∀ p x, 0 < |x - e| → |x - e| < η → ContinuousAt (F p) x) (hm : ∀ x, |x - e| < η → Measurable fun p => F p x) :
    Measurable fun p => deriv (F p) e := by
  have gm : ∀ h : ℝ, |h| < η → Measurable fun p => cjQ (F p) e h := by
    intro h hh
    have h1 : Measurable fun p => F p (e + h) := hm (e + h) (by rwa [add_sub_cancel_left])
    have h2 : Measurable fun p => F p e := hm e (by rwa [sub_self, abs_zero])
    exact (h1.sub h2).const_mul h⁻¹
  have gc : ∀ p, ∀ h : ℝ, 0 < |h| → |h| < η → ContinuousAt (cjQ (F p) e) h := by
    intro p h h0 hh
    have h1 : ContinuousAt (F p) (e + h) := hc p (e + h) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])
    have h2 : ContinuousAt (fun h : ℝ => e + h) h := (continuous_const.add continuous_id).continuousAt
    have h3 : ContinuousAt (fun h : ℝ => F p (e + h)) h := ContinuousAt.comp (g := F p) (f := fun h : ℝ => e + h) h1 h2
    have h4 : ContinuousAt (fun h : ℝ => h⁻¹) h := continuousAt_inv₀ (abs_pos.mp h0)
    exact h4.mul (h3.sub continuousAt_const)
  -- the derivative as the limit of the quotients
  have hd : ∀ p c, HasDerivAt (F p) c e ↔ Tendsto (cjQ (F p) e) (𝓝[≠] 0) (𝓝 c) := by
    intro p c
    rw [hasDerivAt_iff_tendsto_slope_zero]
    exact Iff.rfl
  have gm' : ∀ r : ℚ, Measurable fun p => if |(r : ℝ)| < η then cjQ (F p) e (r : ℝ) else 0 := by
    intro r
    by_cases hr : |(r : ℝ)| < η
    · simp only [if_pos hr]
      exact gm r hr
    · simp only [if_neg hr]
      exact measurable_const
  haveI : (comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] (0 : ℝ))).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have hS : MeasurableSet {p : P | ∃ c, Tendsto (fun r : ℚ => if |(r : ℝ)| < η then cjQ (F p) e (r : ℝ) else 0)
      (comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] 0)) (𝓝 c)} :=
    MeasureTheory.measurableSet_exists_tendsto (f := fun (r : ℚ) (p : P) => if |(r : ℝ)| < η then cjQ (F p) e (r : ℝ) else 0) gm'
  obtain ⟨S, hSe⟩ : ∃ S : Set P, S = {p : P | ∃ c, Tendsto (fun r : ℚ => if |(r : ℝ)| < η then cjQ (F p) e (r : ℝ) else 0)
      (comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] 0)) (𝓝 c)} := ⟨_, rfl⟩
  rw [← hSe] at hS
  have s1 : ∀ p ∈ S, ∃ c, HasDerivAt (F p) c e := by
    intro p hp
    rw [hSe] at hp
    obtain ⟨c, hc'⟩ := hp
    exact ⟨c, (hd p c).mpr (cj_rat hη (gc p) hc')⟩
  have s2 : ∀ p c, HasDerivAt (F p) c e → p ∈ S := by
    intro p c hp
    rw [hSe]
    refine ⟨c, ?_⟩
    have h1 : Tendsto (fun r : ℚ => cjQ (F p) e (r : ℝ)) (comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] 0)) (𝓝 c) :=
      ((hd p c).mp hp).comp tendsto_comap
    refine h1.congr' ?_
    have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| < η :=
      ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by rwa [abs_zero])).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ r : ℚ in comap (fun r : ℚ => (r : ℝ)) (𝓝[≠] 0), |(r : ℝ)| < η := tendsto_comap.eventually h2
    filter_upwards [h3] with r hr
    rw [if_pos hr]
  -- a sequence of numbers that tends to zero
  have hu : ∀ n : ℕ, 0 < η / ((n : ℝ) + 2) ∧ η / ((n : ℝ) + 2) < η := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact ⟨div_pos hη (by linarith only [hn]), div_lt_self hη (by linarith only [hn])⟩
  have hu0 : Tendsto (fun n : ℕ => η / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hu n).1.ne'⟩
    exact Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => S.indicator fun p => cjQ (F p) e (η / ((n : ℝ) + 2))) (fun n => ?_) ?_
  · exact (gm _ (by rw [abs_of_pos (hu n).1]; exact (hu n).2)).indicator hS
  · refine tendsto_pi_nhds.mpr fun p => ?_
    by_cases hp : p ∈ S
    · obtain ⟨c, hc'⟩ := s1 p hp
      simp only [Set.indicator_of_mem hp]
      rw [hc'.deriv]
      exact ((hd p c).mp hc').comp hu0
    · simp only [Set.indicator_of_notMem hp]
      rw [deriv_zero_of_not_differentiableAt fun h => hp (s2 p _ h.hasDerivAt)]
      exact tendsto_const_nhds

private lemma cj_iter {P : Type*} [MeasurableSpace P] {F : P → ℝ → ℝ} {δ : ℝ} (hA : ∀ p e, 0 < |e| → |e| < δ → AnalyticAt ℝ (F p) e)
    (hM : ∀ e, |e| < δ → Measurable fun p => F p e) (j : ℕ) :
    (∀ p e, 0 < |e| → |e| < δ → AnalyticAt ℝ (iteratedDeriv j (F p)) e) ∧ ∀ e, |e| < δ → Measurable fun p => iteratedDeriv j (F p) e := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨hA, hM⟩
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    refine ⟨fun p e h0 h1 => (ih.1 p e h0 h1).deriv, fun e he => ?_⟩
    by_cases h0 : e = 0
    · subst h0
      have hδ : 0 < δ := by rwa [abs_zero] at he
      refine cj_deriv_meas (F := fun p => iteratedDeriv j (F p)) hδ (fun p x hx hx1 => ?_) fun x hx => ?_
      · rw [sub_zero] at hx hx1
        exact (ih.1 p x hx hx1).continuousAt
      · rw [sub_zero] at hx
        exact ih.2 x hx
    · have he0 : 0 < |e| := abs_pos.mpr h0
      have key : ∀ x, |x - e| < min |e| (δ - |e|) → 0 < |x| ∧ |x| < δ := by
        intro x hx
        have a1 := lt_of_lt_of_le hx (min_le_left _ _)
        have a2 := lt_of_lt_of_le hx (min_le_right _ _)
        have a3 := abs_sub_abs_le_abs_sub e x
        have a4 := abs_sub_abs_le_abs_sub x e
        rw [abs_sub_comm e x] at a3
        exact ⟨by linarith only [a1, a3], by linarith only [a2, a4]⟩
      refine cj_deriv_meas (F := fun p => iteratedDeriv j (F p)) (lt_min he0 (sub_pos.mpr he)) (fun p x _ hx => ?_) fun x hx => ?_
      · exact (ih.1 p x (key x hx).1 (key x hx).2).continuousAt
      · exact ih.2 x (key x hx).2

/-! ### The collision term is analytic in `ε` for small `ε ≠ 0` -/

private lemma cj_poly (n : ℕ) (a : ℕ → ℝ) (e : ℝ) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e : ℝ => ∑ j ∈ Finset.range n, e ^ j * a j) e :=
  ContDiffAt.sum fun j _ => (contDiffAt_id.pow j).mul contDiffAt_const

private lemma cj_poly' (n : ℕ) (a : ℕ → ℝ) (e : ℝ) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e : ℝ => ∑ j ∈ Finset.range n, e ^ (j + 1) * a j) e :=
  ContDiffAt.sum fun j _ => (contDiffAt_id.pow (j + 1)).mul contDiffAt_const

/-- A polynomial is not zero near zero, or it is zero everywhere near zero. -/
private lemma cj_dich (n : ℕ) (a : ℕ → ℝ) : ∃ δ > (0 : ℝ), ∀ e : ℝ, 0 < |e| → |e| < δ →
    (∑ j ∈ Finset.range n, e ^ j * a j) ≠ 0 ∨ ∀ᶠ z in 𝓝 e, (∑ j ∈ Finset.range n, z ^ j * a j) = 0 := by
  have hA : AnalyticAt ℝ (fun e : ℝ => ∑ j ∈ Finset.range n, e ^ j * a j) 0 := (cj_poly n a 0).analyticAt
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h | h
  · rw [Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ, hδ, fun e _ he => Or.inr ?_⟩
    have h1 : ∀ᶠ z in 𝓝 e, |z| < δ := (continuous_abs.tendsto e).eventually_lt_const he
    filter_upwards [h1] with z hz
    exact h (by rw [Real.dist_eq, sub_zero]; exact hz)
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ, hδ, fun e he0 he => Or.inl ?_⟩
    exact h (by rw [Real.dist_eq, sub_zero]; exact he) (abs_pos.mp he0)

private lemma cj_analytic (X : Series) (k : ℕ) (t y : ℝ) (c : Vec3) : ∃ δ > (0 : ℝ), ∀ (p : Vec3 × Sphere2) (e : ℝ), 0 < |e| → |e| < δ →
    AnalyticAt ℝ (fun e => X.coll k e t y c p.1 p.2) e := by
  obtain ⟨δ₁, hδ₁, h1⟩ := cj_dich (k + 1) fun j => X.τ j t y
  obtain ⟨δ₂, hδ₂, h2⟩ := cj_dich (k + 1) fun j => X.θ j t y
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p e he0 he => ?_⟩
  have hτ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => X.τs k e t y) e := cj_poly (k + 1) (fun j => X.τ j t y) e
  have hθ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => X.θs k e t y) e := cj_poly (k + 1) (fun j => X.θ j t y) e
  have d1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => (X.τs k e t y)⁻¹) e := by
    rcases h1 e he0 (lt_of_lt_of_le he (min_le_left _ _)) with h | h
    · have h' : X.τs k e t y ≠ 0 := h
      exact hτ.fun_inv h'
    · have h' : ∀ᶠ z in 𝓝 e, X.τs k z t y = 0 := h
      have hz : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ => (0 : ℝ)⁻¹) e := contDiffAt_const
      exact hz.congr_of_eventuallyEq (h'.mono fun z hz => congrArg (fun x : ℝ => x⁻¹) hz)
  have d2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => (2 * Real.pi * X.θs k e t y) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * X.θs k e t y))) e := by
    rcases h2 e he0 (lt_of_lt_of_le he (min_le_right _ _)) with h | h
    · have h' : X.θs k e t y ≠ 0 := h
      have a1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => 2 * Real.pi * X.θs k e t y) e := contDiffAt_const.mul hθ
      have a2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => 2 * X.θs k e t y) e := contDiffAt_const.mul hθ
      have a3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ => -‖p.1‖ ^ 2) e := contDiffAt_const
      have n1 : 2 * Real.pi * X.θs k e t y ≠ 0 := mul_ne_zero (by positivity) h'
      have n2 : 2 * X.θs k e t y ≠ 0 := mul_ne_zero two_ne_zero h'
      have a4 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => -‖p.1‖ ^ 2 / (2 * X.θs k e t y)) e := a3.fun_div a2 n2
      exact (a1.rpow_const_of_ne n1).mul a4.exp
    · have h' : ∀ᶠ z in 𝓝 e, X.θs k z t y = 0 := h
      have hz : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ => (2 * Real.pi * 0) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * 0))) e :=
        contDiffAt_const
      exact hz.congr_of_eventuallyEq (h'.mono fun z hz =>
        congrArg (fun x : ℝ => (2 * Real.pi * x) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * x))) hz)
  have d3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun e => Real.exp (X.ψs (k + 1) e t y p.1)) e :=
    (cj_poly' (k + 1) (fun j => X.ψ (j + 1) t y p.1) e).exp
  have d4 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun e => Real.exp (∑ j ∈ Finset.range (k + 1), e ^ (j + 1) * collDiff (X.ψ (j + 1) t y) c p.1 p.2.1) - 1) e :=
    (cj_poly' (k + 1) (fun j => collDiff (X.ψ (j + 1) t y) c p.1 p.2.1) e).exp.sub contDiffAt_const
  have heq : (fun e => X.coll k e t y c p.1 p.2) = fun e =>
      (X.τs k e t y)⁻¹ * ((2 * Real.pi * X.θs k e t y) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * X.θs k e t y))) *
        Real.exp (X.ψs (k + 1) e t y p.1) *
        (Real.exp (∑ j ∈ Finset.range (k + 1), e ^ (j + 1) * collDiff (X.ψ (j + 1) t y) c p.1 p.2.1) - 1) := by
    funext e
    show maxwellian (X.τs k e t y)⁻¹ 0 (X.θs k e t y) p.1 * Real.exp (X.ψs (k + 1) e t y p.1) *
      (Real.exp (collDiff (X.ψs (k + 1) e t y) c p.1 p.2.1) - 1) = _
    rw [cj_raw, cj_cd_sum, mul_assoc (X.τs k e t y)⁻¹]
  rw [heq]
  exact (((d1.mul d2).mul d3).mul d4).analyticAt

/-! ### Measurability in the velocities -/

private lemma cj_post_meas (c : Vec3) : (Measurable fun p : Vec3 × Sphere2 => vPost c p.1 p.2.1) ∧ Measurable fun p : Vec3 × Sphere2 => wPost c p.1 p.2.1 := by
  constructor
  · first
      | (unfold vPost; fun_prop)
      | (have h : Continuous fun p : Vec3 × Sphere2 => vPost c p.1 p.2.1 := by unfold vPost; fun_prop
         exact h.measurable)
  · first
      | (unfold wPost; fun_prop)
      | (have h : Continuous fun p : Vec3 × Sphere2 => wPost c p.1 p.2.1 := by unfold wPost; fun_prop
         exact h.measurable)

private lemma cj_maxw_meas (ρ θ : ℝ) : Measurable (maxwellian ρ 0 θ) := by
  have h : maxwellian ρ 0 θ = fun w : Vec3 => ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (2 * θ)) :=
    funext fun w => cj_raw ρ θ w
  rw [h]
  have h1 : Continuous fun w : Vec3 => -‖w‖ ^ 2 / (2 * θ) := ((continuous_norm.pow 2).neg).div_const (2 * θ)
  exact (continuous_const.mul (Real.continuous_exp.comp h1)).measurable

private lemma cj_coll_meas {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) (c : Vec3) (e : ℝ) :
    Measurable fun p : Vec3 × Sphere2 => X.coll k e t y c p.1 p.2 := by
  obtain ⟨A₀, -, q, hψ⟩ := cj_psi hX
  have h1 : Measurable (X.ψs (k + 1) e t y) := by
    have h2 : Measurable fun w : Vec3 => ∑ j ∈ Finset.range (k + 1), e ^ (j + 1) * X.ψ (j + 1) t y w :=
      Finset.measurable_fun_sum _ fun j hj => (hψ j (Finset.mem_range.mp hj) t ht y).1.measurable.const_mul (e ^ (j + 1))
    exact h2
  obtain ⟨hv, hw⟩ := cj_post_meas c
  have h3 : Measurable fun p : Vec3 × Sphere2 => collDiff (X.ψs (k + 1) e t y) c p.1 p.2.1 := by
    simp only [cj_cd]
    exact (((h1.comp hv).add (h1.comp hw)).sub measurable_const).sub (h1.comp measurable_fst)
  have h4 : Measurable fun p : Vec3 × Sphere2 => maxwellian (X.τs k e t y)⁻¹ 0 (X.θs k e t y) p.1 := (cj_maxw_meas _ _).comp measurable_fst
  have h5 : Measurable fun p : Vec3 × Sphere2 => Real.exp (X.ψs (k + 1) e t y p.1) := Real.measurable_exp.comp (h1.comp measurable_fst)
  have h6 : Measurable fun p : Vec3 × Sphere2 => Real.exp (collDiff (X.ψs (k + 1) e t y) c p.1 p.2.1) - 1 :=
    (Real.measurable_exp.comp h3).sub measurable_const
  exact (h4.mul h5).mul h6

/-- The Taylor coefficients on the right side are measurable functions of the velocities. -/
theorem coll_coef_meas {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) (c : Vec3) (j : ℕ) :
    Measurable fun p : Vec3 × Sphere2 => coef j (fun e => X.coll k e t y c p.1 p.2) := by
  obtain ⟨δ, hδ, hA⟩ := cj_analytic X k t y c
  have h := (cj_iter (F := fun (p : Vec3 × Sphere2) (e : ℝ) => X.coll k e t y c p.1 p.2) hA (fun e _ => cj_coll_meas hX ht y c e) j).2 0
    (by rwa [abs_zero])
  exact h.div_const _

end HilbertExpansion
