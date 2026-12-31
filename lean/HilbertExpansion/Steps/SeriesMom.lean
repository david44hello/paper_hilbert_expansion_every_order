-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Jets

public import HilbertExpansion.Steps.MomDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.MeasureTheory.Group.Integral

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

import Mathlib.Tactic

@[expose] public section

/-!
# The density and the mean velocity of a truncated series
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The Maxwellian and the weights -/

private lemma sm_maxw {ρ θ : ℝ} (hθ : 0 < θ) (c : Vec3) :
    maxwellian ρ 0 θ c = ρ * ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖c‖ ^ 2 / (2 * θ))) := by
  have h0 : 0 ≤ 2 * Real.pi * θ := by positivity
  have h1 : (2 * Real.pi * θ) ^ (-(3 / 2) : ℝ) = ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg h0 _
  have h2 : (2 * Real.pi * θ) ^ (-3 / 2 : ℝ) = ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← h1]; norm_num
  have h3 : -‖c‖ ^ 2 / (2 * θ) = -(‖c‖ ^ 2 / (2 * θ)) := neg_div _ _
  unfold maxwellian
  try simp only [sub_zero, h1, h2, h3]
  first
    | done
    | ring
    | (congr 1; ring)
    | (congr 1; congr 1; ring)
    | (congr 1 <;> [ring; (congr 1; ring)])
    | (ring_nf; done)

private lemma sm_ang (c : Vec3) : 1 ≤ ang c ∧ ‖c‖ ≤ ang c ∧ ang c ≤ 1 + ‖c‖ := by
  have h : ang c = Real.sqrt (1 + ‖c‖ ^ 2) := by
    first
      | rfl
      | (unfold ang; rfl)
      | (unfold ang; rw [Real.sqrt_eq_rpow])
      | (simp [ang, Real.sqrt_eq_rpow]; done)
  have h0 := norm_nonneg c
  rw [h]
  refine ⟨Real.one_le_sqrt.mpr (by nlinarith only [h0]), Real.le_sqrt_of_sq_le (by linarith only), ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [h0], by nlinarith only [h0]⟩

private lemma sm_wt (j : Option (Fin 3)) (c : Vec3) : |wt j c| ≤ 1 + ‖c‖ := by
  have h0 := norm_nonneg c
  cases j with
  | none =>
    have h : wt none c = 1 := rfl
    rw [h, abs_one]; linarith only [h0]
  | some i =>
    have h : wt (some i) c = c i := rfl
    have h1 : ‖c i‖ ≤ ‖c‖ := PiLp.norm_apply_le c i
    rw [Real.norm_eq_abs] at h1
    rw [h]; linarith only [h1]

private lemma sm_wt_cont (j : Option (Fin 3)) : Continuous (wt j) := by
  cases j with
  | none =>
    have h : wt none = fun _ => (1 : ℝ) := rfl
    rw [h]; exact continuous_const
  | some i =>
    have h : wt (some i) = fun c : Vec3 => c i := rfl
    rw [h]
    first
      | fun_prop
      | exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-! ### Powers times a Gaussian -/

private lemma sm_poly (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ A ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ), (1 + r) ^ n * Real.exp (-(b * r ^ 2)) ≤ A * Real.exp (-(b / 2 * r ^ 2)) := by
  refine ⟨(n.factorial : ℝ) * Real.exp (1 + 1 / (2 * b)), by positivity, fun r hr => ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (1 + r) ^ n ≤ n.factorial * Real.exp (1 + r) := by
    have h0 : 0 ≤ 1 + r := by linarith only [hr]
    have h : (1 + r) ^ n / (n.factorial : ℝ) ≤ Real.exp (1 + r) := by
      first
        | exact Real.pow_div_factorial_le_exp (1 + r) h0 n
        | exact Real.pow_div_factorial_le_exp h0 n
    rw [div_le_iff₀ hf] at h
    linarith only [h]
  have h2 : r ≤ 1 / (2 * b) + b / 2 * r ^ 2 := by
    have h3 : 1 / (2 * b) + b / 2 * r ^ 2 - r = (b * r - 1) ^ 2 / (2 * b) := by
      field_simp; ring
    have h4 : 0 ≤ (b * r - 1) ^ 2 / (2 * b) := by positivity
    linarith only [h3, h4]
  calc (1 + r) ^ n * Real.exp (-(b * r ^ 2))
      ≤ n.factorial * Real.exp (1 + r) * Real.exp (-(b * r ^ 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = n.factorial * Real.exp (1 + r + -(b * r ^ 2)) := by rw [Real.exp_add (1 + r)]; ring
    _ ≤ n.factorial * Real.exp (1 + 1 / (2 * b) + -(b / 2 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h2])) hf.le
    _ = n.factorial * Real.exp (1 + 1 / (2 * b)) * Real.exp (-(b / 2 * r ^ 2)) := by
        rw [Real.exp_add (1 + 1 / (2 * b))]; ring

private lemma sm_int_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun c : Vec3 => Real.exp (-(b * ‖c‖ ^ 2))) := by
  have hθ : 0 < 1 / (2 * b) := by positivity
  have h := (gauss_int hθ).const_mul ((2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ))
  refine h.congr (Eventually.of_forall fun c => ?_)
  have hX : 0 < (2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have he : ‖c‖ ^ 2 / (2 * (1 / (2 * b))) = b * ‖c‖ ^ 2 := by field_simp
  show (2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ) * maxwellian 1 0 (1 / (2 * b)) c = Real.exp (-(b * ‖c‖ ^ 2))
  rw [sm_maxw hθ, he, one_mul, ← mul_assoc, mul_inv_cancel₀ hX.ne', one_mul]

private lemma sm_int_poly (n : ℕ) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    Integrable (fun c : Vec3 => C * ((1 + ‖c‖) ^ n * Real.exp (-(b * ‖c‖ ^ 2)))) := by
  obtain ⟨A, -, hA⟩ := sm_poly n hb
  refine Integrable.const_mul ?_ C
  refine Integrable.mono' ((sm_int_gauss (half_pos hb)).const_mul A) ?_ (Eventually.of_forall fun c => ?_)
  · have hc : Continuous fun c : Vec3 => (1 + ‖c‖) ^ n * Real.exp (-(b * ‖c‖ ^ 2)) := by fun_prop
    exact hc.aestronglyMeasurable
  · have h0 := norm_nonneg c
    rw [Real.norm_of_nonneg (by positivity)]
    exact hA ‖c‖ h0

private lemma sm_partial {G : (ℝ × ℝ) × Vec3 → ℝ} {p : ℝ × ℝ} {c : Vec3} (h : ContDiffAt ℝ 1 G (p, c)) :
    HasDerivAt (fun s => G ((s, p.2), c)) (fderiv ℝ G (p, c) ((1, 0), 0)) p.1 ∧
      HasDerivAt (fun z => G ((p.1, z), c)) (fderiv ℝ G (p, c) ((0, 1), 0)) p.2 := by
  have hd : HasFDerivAt G (fderiv ℝ G (p, c)) (p, c) := (h.differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => ((s, p.2), c)) (((1 : ℝ), (0 : ℝ)), (0 : Vec3)) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk (hasDerivAt_const p.1 c)
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, p.2), c)) p.1 hd h1
  · have h1 : HasDerivAt (fun z : ℝ => ((p.1, z), c)) (((0 : ℝ), (1 : ℝ)), (0 : Vec3)) p.2 :=
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk (hasDerivAt_const p.2 c)
    exact HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((p.1, z), c)) p.2 hd h1

/-! ### The function `M (e^ψ - 1)` and its rate, for complex and for real arguments -/

private noncomputable def smL (w : ℝ) (T Θ : ℂ) : ℂ :=
  -Complex.log T - ((3 / 2 : ℝ) : ℂ) * Complex.log (((2 * Real.pi : ℝ) : ℂ) * Θ) - ((w / 2 : ℝ) : ℂ) * Θ⁻¹

private noncomputable def smE (w : ℝ) (T Θ T' Θ' : ℂ) : ℂ :=
  -(T' * T⁻¹) - ((3 / 2 : ℝ) : ℂ) * (Θ' * Θ⁻¹) + ((w / 2 : ℝ) : ℂ) * (Θ' * (Θ⁻¹ * Θ⁻¹))

private noncomputable def smG (w : ℝ) (T Θ Ψ : ℂ) : ℂ := Complex.exp (smL w T Θ) * (Complex.exp Ψ - 1)

private noncomputable def smD (w : ℝ) (T Θ Ψ T' Θ' Ψ' : ℂ) : ℂ :=
  Complex.exp (smL w T Θ) * (smE w T Θ T' Θ' * (Complex.exp Ψ - 1) + Complex.exp Ψ * Ψ')

private noncomputable def smRL (w T Θ : ℝ) : ℝ :=
  -Real.log T - (3 / 2 : ℝ) * Real.log (2 * Real.pi * Θ) - (w / 2 : ℝ) * Θ⁻¹

private noncomputable def smRE (w T Θ T' Θ' : ℝ) : ℝ :=
  -(T' * T⁻¹) - (3 / 2 : ℝ) * (Θ' * Θ⁻¹) + (w / 2 : ℝ) * (Θ' * (Θ⁻¹ * Θ⁻¹))

private noncomputable def smRG (w T Θ Ψ : ℝ) : ℝ := Real.exp (smRL w T Θ) * (Real.exp Ψ - 1)

private noncomputable def smRD (w T Θ Ψ T' Θ' Ψ' : ℝ) : ℝ :=
  Real.exp (smRL w T Θ) * (smRE w T Θ T' Θ' * (Real.exp Ψ - 1) + Real.exp Ψ * Ψ')

private lemma sm_castL (w : ℝ) {T Θ : ℝ} (hT : 0 < T) (hΘ : 0 < Θ) : smL w (T : ℂ) (Θ : ℂ) = ((smRL w T Θ : ℝ) : ℂ) := by
  have h1 : ((Real.log T : ℝ) : ℂ) = Complex.log (T : ℂ) := Complex.ofReal_log hT.le
  have h2 : ((Real.log (2 * Real.pi * Θ) : ℝ) : ℂ) = Complex.log (((2 * Real.pi : ℝ) : ℂ) * (Θ : ℂ)) := by
    rw [Complex.ofReal_log (show 0 ≤ 2 * Real.pi * Θ by positivity), Complex.ofReal_mul (2 * Real.pi) Θ]
  unfold smL smRL
  rw [← h1, ← h2]
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma sm_castE (w T Θ T' Θ' : ℝ) :
    smE w (T : ℂ) (Θ : ℂ) (T' : ℂ) (Θ' : ℂ) = ((smRE w T Θ T' Θ' : ℝ) : ℂ) := by
  unfold smE smRE
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add]

private lemma sm_castG (w : ℝ) {T Θ : ℝ} (hT : 0 < T) (hΘ : 0 < Θ) (Ψ : ℝ) :
    smG w (T : ℂ) (Θ : ℂ) (Ψ : ℂ) = ((smRG w T Θ Ψ : ℝ) : ℂ) := by
  unfold smG smRG
  rw [sm_castL w hT hΘ]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_one]

private lemma sm_castD (w : ℝ) {T Θ : ℝ} (hT : 0 < T) (hΘ : 0 < Θ) (Ψ T' Θ' Ψ' : ℝ) :
    smD w (T : ℂ) (Θ : ℂ) (Ψ : ℂ) (T' : ℂ) (Θ' : ℂ) (Ψ' : ℂ) = ((smRD w T Θ Ψ T' Θ' Ψ' : ℝ) : ℂ) := by
  unfold smD smRD
  rw [sm_castL w hT hΘ, sm_castE]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_one, Complex.ofReal_add]

/-- `F - M` as a formula. -/
private lemma sm_maxw_eq {T Θ : ℝ} (hT : 0 < T) (hΘ : 0 < Θ) (Ψ : ℝ) (c : Vec3) :
    maxwellian T⁻¹ 0 Θ c * (Real.exp Ψ - 1) = smRG (‖c‖ ^ 2) T Θ Ψ := by
  have hX : 0 < 2 * Real.pi * Θ := by positivity
  have h1 : Real.exp (-Real.log T) = T⁻¹ := by rw [Real.exp_neg, Real.exp_log hT]
  have h2 : Real.exp (-(3 / 2 * Real.log (2 * Real.pi * Θ))) = ((2 * Real.pi * Θ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_def_of_pos hX, ← Real.exp_neg]
    congr 1; ring
  have h3 : smRL (‖c‖ ^ 2) T Θ = -Real.log T + -(3 / 2 * Real.log (2 * Real.pi * Θ)) + -(‖c‖ ^ 2 / (2 * Θ)) := by
    unfold smRL
    rw [div_mul_eq_div_div, div_eq_mul_inv (‖c‖ ^ 2 / 2)]
    ring
  unfold smRG
  rw [sm_maxw hΘ, h3, Real.exp_add, Real.exp_add, h1, h2]

/-! ### Derivatives along a line -/

private lemma sm_ne {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl _ h

private lemma sm_slit {z : ℂ} (h : 0 < z.re) : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl h)

private lemma sm_slit' {z : ℂ} (h : 0 < z.re) : ((2 * Real.pi : ℝ) : ℂ) * z ∈ Complex.slitPlane := by
  refine sm_slit ?_
  rw [Complex.re_ofReal_mul]
  exact mul_pos (by positivity) h

private lemma sm_pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

private lemma sm_dL (w : ℝ) {T Θ : ℝ → ℂ} {T' Θ' : ℂ} {s : ℝ} (hT : HasDerivAt T T' s) (hΘ : HasDerivAt Θ Θ' s)
    (h1 : 0 < (T s).re) (h2 : 0 < (Θ s).re) :
    HasDerivAt (fun x => smL w (T x) (Θ x)) (smE w (T s) (Θ s) T' Θ') s := by
  have a1 : HasDerivAt (fun x => Complex.log (T x)) (T' / T s) s := hT.clog_real (sm_slit h1)
  have a2 : HasDerivAt (fun x => Complex.log (((2 * Real.pi : ℝ) : ℂ) * Θ x))
      ((((2 * Real.pi : ℝ) : ℂ) * Θ') / (((2 * Real.pi : ℝ) : ℂ) * Θ s)) s :=
    (hΘ.const_mul ((2 * Real.pi : ℝ) : ℂ)).clog_real (sm_slit' h2)
  have a3 : HasDerivAt (fun x => (Θ x)⁻¹) (-Θ' / Θ s ^ 2) s := hΘ.fun_inv (sm_ne h2)
  rw [mul_div_mul_left _ _ sm_pi_ne] at a2
  have a4 := (a1.fun_neg.fun_sub (a2.const_mul ((3 / 2 : ℝ) : ℂ))).fun_sub (a3.const_mul ((w / 2 : ℝ) : ℂ))
  refine HasDerivAt.congr_deriv a4 ?_
  unfold smE
  generalize ((3 / 2 : ℝ) : ℂ) = p
  generalize ((w / 2 : ℝ) : ℂ) = q
  ring

private lemma sm_dG (w : ℝ) {T Θ Ψ : ℝ → ℂ} {T' Θ' Ψ' : ℂ} {s : ℝ} (hT : HasDerivAt T T' s) (hΘ : HasDerivAt Θ Θ' s)
    (hΨ : HasDerivAt Ψ Ψ' s) (h1 : 0 < (T s).re) (h2 : 0 < (Θ s).re) :
    HasDerivAt (fun x => smG w (T x) (Θ x) (Ψ x)) (smD w (T s) (Θ s) (Ψ s) T' Θ' Ψ') s := by
  have a := (sm_dL w hT hΘ h1 h2).cexp.fun_mul (hΨ.cexp.sub_const 1)
  refine HasDerivAt.congr_deriv a ?_
  unfold smD
  ring

private lemma sm_dRL (w : ℝ) {T Θ : ℝ → ℝ} {T' Θ' : ℝ} {s : ℝ} (hT : HasDerivAt T T' s) (hΘ : HasDerivAt Θ Θ' s)
    (h1 : 0 < T s) (h2 : 0 < Θ s) :
    HasDerivAt (fun x => smRL w (T x) (Θ x)) (smRE w (T s) (Θ s) T' Θ') s := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have a1 : HasDerivAt (fun x => Real.log (T x)) (T' / T s) s := hT.log h1.ne'
  have a2 : HasDerivAt (fun x => Real.log (2 * Real.pi * Θ x)) ((2 * Real.pi * Θ') / (2 * Real.pi * Θ s)) s :=
    (hΘ.const_mul (2 * Real.pi)).log (by positivity)
  have a3 : HasDerivAt (fun x => (Θ x)⁻¹) (-Θ' / Θ s ^ 2) s := hΘ.fun_inv h2.ne'
  rw [mul_div_mul_left _ _ hp] at a2
  have a4 := (a1.fun_neg.fun_sub (a2.const_mul (3 / 2 : ℝ))).fun_sub (a3.const_mul (w / 2 : ℝ))
  refine HasDerivAt.congr_deriv a4 ?_
  unfold smRE
  ring

private lemma sm_dRG (w : ℝ) {T Θ Ψ : ℝ → ℝ} {T' Θ' Ψ' : ℝ} {s : ℝ} (hT : HasDerivAt T T' s) (hΘ : HasDerivAt Θ Θ' s)
    (hΨ : HasDerivAt Ψ Ψ' s) (h1 : 0 < T s) (h2 : 0 < Θ s) :
    HasDerivAt (fun x => smRG w (T x) (Θ x) (Ψ x)) (smRD w (T s) (Θ s) (Ψ s) T' Θ' Ψ') s := by
  have a := (sm_dRL w hT hΘ h1 h2).exp.fun_mul (hΨ.exp.sub_const 1)
  refine HasDerivAt.congr_deriv a ?_
  unfold smRD
  ring

/-! ### Holomorphic and continuous dependence -/

private lemma sm_hL (w : ℝ) {S : Set ℂ} {T Θ : ℂ → ℂ} (hT : DifferentiableOn ℂ T S) (hΘ : DifferentiableOn ℂ Θ S)
    (h1 : ∀ z ∈ S, 0 < (T z).re) (h2 : ∀ z ∈ S, 0 < (Θ z).re) : DifferentiableOn ℂ (fun z => smL w (T z) (Θ z)) S := by
  intro z hz
  have a1 : DifferentiableWithinAt ℂ (fun z => Complex.log (T z)) S z := (hT z hz).clog (sm_slit (h1 z hz))
  have a2 : DifferentiableWithinAt ℂ (fun z => Complex.log (((2 * Real.pi : ℝ) : ℂ) * Θ z)) S z :=
    ((hΘ z hz).const_mul ((2 * Real.pi : ℝ) : ℂ)).clog (sm_slit' (h2 z hz))
  have a3 : DifferentiableWithinAt ℂ (fun z => (Θ z)⁻¹) S z := (hΘ z hz).inv (sm_ne (h2 z hz))
  exact (a1.neg.sub (a2.const_mul ((3 / 2 : ℝ) : ℂ))).sub (a3.const_mul ((w / 2 : ℝ) : ℂ))

private lemma sm_hG (w : ℝ) {S : Set ℂ} {T Θ Ψ : ℂ → ℂ} (hT : DifferentiableOn ℂ T S) (hΘ : DifferentiableOn ℂ Θ S)
    (hΨ : DifferentiableOn ℂ Ψ S) (h1 : ∀ z ∈ S, 0 < (T z).re) (h2 : ∀ z ∈ S, 0 < (Θ z).re) :
    DifferentiableOn ℂ (fun z => smG w (T z) (Θ z) (Ψ z)) S := by
  intro z hz
  exact ((sm_hL w hT hΘ h1 h2 z hz).cexp).mul ((hΨ z hz).cexp.sub_const 1)

private lemma sm_hD (w : ℝ) {S : Set ℂ} {T Θ Ψ T' Θ' Ψ' : ℂ → ℂ} (hT : DifferentiableOn ℂ T S) (hΘ : DifferentiableOn ℂ Θ S)
    (hΨ : DifferentiableOn ℂ Ψ S) (hT' : DifferentiableOn ℂ T' S) (hΘ' : DifferentiableOn ℂ Θ' S)
    (hΨ' : DifferentiableOn ℂ Ψ' S) (h1 : ∀ z ∈ S, 0 < (T z).re) (h2 : ∀ z ∈ S, 0 < (Θ z).re) :
    DifferentiableOn ℂ (fun z => smD w (T z) (Θ z) (Ψ z) (T' z) (Θ' z) (Ψ' z)) S := by
  intro z hz
  have i1 : DifferentiableWithinAt ℂ (fun z => (T z)⁻¹) S z := (hT z hz).inv (sm_ne (h1 z hz))
  have i2 : DifferentiableWithinAt ℂ (fun z => (Θ z)⁻¹) S z := (hΘ z hz).inv (sm_ne (h2 z hz))
  have e : DifferentiableWithinAt ℂ (fun z => smE w (T z) (Θ z) (T' z) (Θ' z)) S z :=
    (((hT' z hz).mul i1).neg.sub (((hΘ' z hz).mul i2).const_mul ((3 / 2 : ℝ) : ℂ))).add
      (((hΘ' z hz).mul (i2.mul i2)).const_mul ((w / 2 : ℝ) : ℂ))
  exact ((sm_hL w hT hΘ h1 h2 z hz).cexp).mul ((e.mul ((hΨ z hz).cexp.sub_const 1)).add ((hΨ z hz).cexp.mul (hΨ' z hz)))

private lemma sm_cD (w : ℝ) {Y : Type*} [TopologicalSpace Y] {S : Set Y} {T Θ Ψ T' Θ' Ψ' : Y → ℂ} (hT : ContinuousOn T S)
    (hΘ : ContinuousOn Θ S) (hΨ : ContinuousOn Ψ S) (hT' : ContinuousOn T' S) (hΘ' : ContinuousOn Θ' S)
    (hΨ' : ContinuousOn Ψ' S) (h1 : ∀ z ∈ S, 0 < (T z).re) (h2 : ∀ z ∈ S, 0 < (Θ z).re) :
    ContinuousOn (fun z => smD w (T z) (Θ z) (Ψ z) (T' z) (Θ' z) (Ψ' z)) S := by
  intro z hz
  have k (a : ℂ) : ContinuousWithinAt (fun _ : Y => a) S z := continuousWithinAt_const
  have a1 : ContinuousWithinAt (fun z => Complex.log (T z)) S z := (hT z hz).clog (sm_slit (h1 z hz))
  have a2 : ContinuousWithinAt (fun z => Complex.log (((2 * Real.pi : ℝ) : ℂ) * Θ z)) S z :=
    ((k ((2 * Real.pi : ℝ) : ℂ)).mul (hΘ z hz)).clog (sm_slit' (h2 z hz))
  have i1 : ContinuousWithinAt (fun z => (T z)⁻¹) S z := (hT z hz).inv₀ (sm_ne (h1 z hz))
  have i2 : ContinuousWithinAt (fun z => (Θ z)⁻¹) S z := (hΘ z hz).inv₀ (sm_ne (h2 z hz))
  have l : ContinuousWithinAt (fun z => smL w (T z) (Θ z)) S z :=
    (a1.neg.sub ((k ((3 / 2 : ℝ) : ℂ)).mul a2)).sub ((k ((w / 2 : ℝ) : ℂ)).mul i2)
  have e : ContinuousWithinAt (fun z => smE w (T z) (Θ z) (T' z) (Θ' z)) S z :=
    (((hT' z hz).mul i1).neg.sub ((k ((3 / 2 : ℝ) : ℂ)).mul ((hΘ' z hz).mul i2))).add
      ((k ((w / 2 : ℝ) : ℂ)).mul ((hΘ' z hz).mul (i2.mul i2)))
  exact l.cexp.mul ((e.mul ((hΨ z hz).cexp.sub (k 1))).add ((hΨ z hz).cexp.mul (hΨ' z hz)))

/-! ### Bounds in the disc -/

private lemma sm_expL {μ A : ℝ} (hμ : 0 < μ) (w : ℝ) (hw : 0 ≤ w) {T Θ : ℂ} (h1 : μ ≤ T.re) (h2 : μ ≤ Θ.re) (h3 : ‖Θ‖ ≤ A) :
    ‖Complex.exp (smL w T Θ)‖ ≤
      Real.exp (-Real.log μ - 3 / 2 * Real.log (2 * Real.pi * μ)) * Real.exp (-(μ / (2 * A ^ 2) * w)) := by
  have hre : (smL w T Θ).re = -Real.log ‖T‖ - 3 / 2 * Real.log ‖((2 * Real.pi : ℝ) : ℂ) * Θ‖
      - w / 2 * (Θ.re / Complex.normSq Θ) := by
    unfold smL
    rw [Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.log_re,
      Complex.log_re, Complex.inv_re]
  have l1 : Real.log μ ≤ Real.log ‖T‖ := Real.log_le_log hμ (h1.trans (Complex.re_le_norm T))
  have l2 : Real.log (2 * Real.pi * μ) ≤ Real.log ‖((2 * Real.pi : ℝ) : ℂ) * Θ‖ := by
    refine Real.log_le_log (by positivity) ?_
    calc 2 * Real.pi * μ ≤ 2 * Real.pi * Θ.re := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (((2 * Real.pi : ℝ) : ℂ) * Θ).re := (Complex.re_ofReal_mul _ _).symm
      _ ≤ _ := Complex.re_le_norm _
  have hn : 0 < ‖Θ‖ := lt_of_lt_of_le hμ (h2.trans (Complex.re_le_norm Θ))
  have l3 : μ / A ^ 2 ≤ Θ.re / Complex.normSq Θ := by
    rw [Complex.normSq_eq_norm_sq]
    exact div_le_div₀ (hμ.le.trans h2) h2 (by positivity) (pow_le_pow_left₀ hn.le h3 2)
  have l4 : w / 2 * (μ / A ^ 2) ≤ w / 2 * (Θ.re / Complex.normSq Θ) := mul_le_mul_of_nonneg_left l3 (by linarith only [hw])
  have l5 : μ / (2 * A ^ 2) * w = w / 2 * (μ / A ^ 2) := by
    rw [mul_comm 2 (A ^ 2), ← div_div]; ring
  rw [Complex.norm_exp, ← Real.exp_add, hre]
  exact Real.exp_le_exp.2 (by linarith only [l1, l2, l4, l5])

private lemma sm_normE {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (w : ℝ) (hw : 0 ≤ w) {T Θ T' Θ' : ℂ} (h1 : μ ≤ T.re) (h2 : μ ≤ Θ.re)
    (h4 : ‖T'‖ ≤ A) (h5 : ‖Θ'‖ ≤ A) :
    ‖smE w T Θ T' Θ'‖ ≤ (3 * (A * μ⁻¹) + A * (μ⁻¹ * μ⁻¹)) * (1 + w) := by
  have hm : 0 < μ⁻¹ := inv_pos.2 hμ
  have i1 : ‖T⁻¹‖ ≤ μ⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hμ (h1.trans (Complex.re_le_norm T))
  have i2 : ‖Θ⁻¹‖ ≤ μ⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hμ (h2.trans (Complex.re_le_norm Θ))
  have n1 : ‖T' * T⁻¹‖ ≤ A * μ⁻¹ := (norm_mul _ _).trans_le (mul_le_mul h4 i1 (norm_nonneg _) hA)
  have n2 : ‖Θ' * Θ⁻¹‖ ≤ A * μ⁻¹ := (norm_mul _ _).trans_le (mul_le_mul h5 i2 (norm_nonneg _) hA)
  have n3 : ‖Θ⁻¹ * Θ⁻¹‖ ≤ μ⁻¹ * μ⁻¹ := (norm_mul _ _).trans_le (mul_le_mul i2 i2 (norm_nonneg _) hm.le)
  have n4 : ‖Θ' * (Θ⁻¹ * Θ⁻¹)‖ ≤ A * (μ⁻¹ * μ⁻¹) := (norm_mul _ _).trans_le (mul_le_mul h5 n3 (norm_nonneg _) hA)
  have n5 : ‖((3 / 2 : ℝ) : ℂ) * (Θ' * Θ⁻¹)‖ ≤ 3 / 2 * (A * μ⁻¹) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left n2 (by norm_num)
  have n6 : ‖((w / 2 : ℝ) : ℂ) * (Θ' * (Θ⁻¹ * Θ⁻¹))‖ ≤ w / 2 * (A * (μ⁻¹ * μ⁻¹)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hw])]
    exact mul_le_mul_of_nonneg_left n4 (by linarith only [hw])
  have t1 := norm_add_le (-(T' * T⁻¹) - ((3 / 2 : ℝ) : ℂ) * (Θ' * Θ⁻¹)) (((w / 2 : ℝ) : ℂ) * (Θ' * (Θ⁻¹ * Θ⁻¹)))
  have t2 := norm_sub_le (-(T' * T⁻¹)) (((3 / 2 : ℝ) : ℂ) * (Θ' * Θ⁻¹))
  rw [norm_neg] at t2
  have p1 : 0 ≤ A * μ⁻¹ := by positivity
  have p2 : 0 ≤ A * (μ⁻¹ * μ⁻¹) := by positivity
  have p3 : 0 ≤ A * μ⁻¹ * w := mul_nonneg p1 hw
  have p4 : 0 ≤ A * (μ⁻¹ * μ⁻¹) * w := mul_nonneg p2 hw
  have hs : (3 * (A * μ⁻¹) + A * (μ⁻¹ * μ⁻¹)) * (1 + w) =
      3 * (A * μ⁻¹) + A * (μ⁻¹ * μ⁻¹) + 3 * (A * μ⁻¹ * w) + A * (μ⁻¹ * μ⁻¹) * w := by ring
  have hs2 : w / 2 * (A * (μ⁻¹ * μ⁻¹)) = 1 / 2 * (A * (μ⁻¹ * μ⁻¹) * w) := by ring
  rw [hs2] at n6
  rw [hs]
  unfold smE
  linarith only [t1, t2, n1, n5, n6, p1, p2, p3, p4]

private lemma sm_bd {μ A : ℝ} (hμ : 0 < μ) (hA : 1 ≤ A) : ∃ C ≥ (1 : ℝ), ∃ β > (0 : ℝ), ∀ (w : ℝ) (T Θ Ψ T' Θ' Ψ' : ℂ), 0 ≤ w →
    μ ≤ T.re → μ ≤ Θ.re → ‖Θ‖ ≤ A → ‖T'‖ ≤ A → ‖Θ'‖ ≤ A → ‖Ψ‖ ≤ 1 → ‖Ψ'‖ ≤ 1 →
      ‖smG w T Θ Ψ‖ ≤ C * (1 + w) * Real.exp (-(β * w)) ∧ ‖smD w T Θ Ψ T' Θ' Ψ'‖ ≤ C * (1 + w) * Real.exp (-(β * w)) := by
  have hA1 : 0 < A := by linarith only [hA]
  have hA0 : 0 ≤ A := hA1.le
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (-Real.log μ - 3 / 2 * Real.log (2 * Real.pi * μ)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * (A * μ⁻¹) + A * (μ⁻¹ * μ⁻¹) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have := inv_pos.2 hμ
    rw [hK]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have hC2 : 0 ≤ M * (K * (e + 1) + e + 1) := by positivity
  refine ⟨1 + M * (K * (e + 1) + e + 1), by linarith only [hC2], μ / (2 * A ^ 2), by positivity, ?_⟩
  intro w T Θ Ψ T' Θ' Ψ' hw h1 h2 h3 h4 h5 h6 h7
  have hL := sm_expL (A := A) hμ w hw h1 h2 h3
  have hE := sm_normE hμ hA0 w hw h1 h2 h4 h5
  rw [← hM] at hL
  rw [← hK] at hE
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (-(μ / (2 * A ^ 2) * w)) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; exact Real.exp_pos _
  rw [← hZ] at hL ⊢
  have b1 : ‖Complex.exp Ψ‖ ≤ e := by
    rw [Complex.norm_exp, he]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm Ψ).trans h6)
  have b2 : ‖Complex.exp Ψ - 1‖ ≤ e + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith only [b1]
  have hw1 : 0 ≤ 1 + w := by linarith only [hw]
  have hMZ : 0 ≤ M * Z := by positivity
  have b3 : ‖smE w T Θ T' Θ' * (Complex.exp Ψ - 1) + Complex.exp Ψ * Ψ'‖ ≤ (K * (1 + w)) * (e + 1) + e * 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hE b2 (norm_nonneg _) (mul_nonneg hK0 hw1)
    · rw [norm_mul]; exact mul_le_mul b1 h7 (norm_nonneg _) he0.le
  constructor
  · have q : ‖smG w T Θ Ψ‖ ≤ (M * Z) * (e + 1) := by
      unfold smG
      rw [norm_mul]; exact mul_le_mul hL b2 (norm_nonneg _) hMZ
    refine q.trans ?_
    have f1 : 0 ≤ M * Z * (e + 1) * w := by positivity
    have f2 : 0 ≤ M * Z * (K * (e + 1)) * (1 + w) := by positivity
    have f3 : 0 ≤ Z * (1 + w) := by positivity
    have f4 : (1 + M * (K * (e + 1) + e + 1)) * (1 + w) * Z =
        Z * (1 + w) + M * Z * (K * (e + 1)) * (1 + w) + M * Z * (e + 1) * w + M * Z * (e + 1) := by ring
    rw [f4]; linarith only [f1, f2, f3]
  · have q : ‖smD w T Θ Ψ T' Θ' Ψ'‖ ≤ (M * Z) * ((K * (1 + w)) * (e + 1) + e * 1) := by
      unfold smD
      rw [norm_mul]; exact mul_le_mul hL b3 (norm_nonneg _) hMZ
    refine q.trans ?_
    have f1 : 0 ≤ M * Z * e * w := by positivity
    have f2 : 0 ≤ M * Z * (1 + w) := by positivity
    have f3 : 0 ≤ Z * (1 + w) := by positivity
    have f4 : (1 + M * (K * (e + 1) + e + 1)) * (1 + w) * Z =
        Z * (1 + w) + M * Z * (1 + w) + M * Z * e * w + (M * Z) * ((K * (1 + w)) * (e + 1) + e * 1) := by ring
    rw [f4]; linarith only [f1, f2, f3]

/-! ### Polynomials in `ε` -/

private noncomputable def smPT (k : ℕ) (τ : ℕ → ℝ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), x ^ j * τ j

private noncomputable def smPP (k : ℕ) (ψ : ℕ → ℝ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), x ^ (j + 1) * ψ j

private noncomputable def smCT (k : ℕ) (τ : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (k + 1), z ^ j * ((τ j : ℝ) : ℂ)

private noncomputable def smCP (k : ℕ) (ψ : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (k + 1), z ^ (j + 1) * ((ψ j : ℝ) : ℂ)

private lemma sm_castT (k : ℕ) (τ : ℕ → ℝ) (x : ℝ) : smCT k τ (x : ℂ) = ((smPT k τ x : ℝ) : ℂ) := by
  unfold smCT smPT
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma sm_castP (k : ℕ) (ψ : ℕ → ℝ) (x : ℝ) : smCP k ψ (x : ℂ) = ((smPP k ψ x : ℝ) : ℂ) := by
  unfold smCP smPP
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma sm_diffT (k : ℕ) (τ : ℕ → ℝ) (S : Set ℂ) : DifferentiableOn ℂ (smCT k τ) S := by
  have h : Differentiable ℂ (fun z : ℂ => ∑ j ∈ Finset.range (k + 1), z ^ j * ((τ j : ℝ) : ℂ)) := by fun_prop
  exact h.differentiableOn

private lemma sm_diffP (k : ℕ) (ψ : ℕ → ℝ) (S : Set ℂ) : DifferentiableOn ℂ (smCP k ψ) S := by
  have h : Differentiable ℂ (fun z : ℂ => ∑ j ∈ Finset.range (k + 1), z ^ (j + 1) * ((ψ j : ℝ) : ℂ)) := by fun_prop
  exact h.differentiableOn

private lemma sm_term {z : ℂ} {a A : ℝ} (hz : ‖z‖ ≤ 1) (ha : |a| ≤ A) (j : ℕ) : ‖z ^ (j + 1) * ((a : ℝ) : ℂ)‖ ≤ A * ‖z‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ha (pow_le_of_le_one (norm_nonneg _) hz (Nat.succ_ne_zero j)) (pow_nonneg (norm_nonneg _) _)
    ((abs_nonneg a).trans ha)

private lemma sm_tailT {k : ℕ} {τ : ℕ → ℝ} {A : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : ∀ j, 1 ≤ j → j ≤ k → |τ j| ≤ A) :
    ‖smCT k τ z - ((τ 0 : ℝ) : ℂ)‖ ≤ k * A * ‖z‖ := by
  have e : smCT k τ z - ((τ 0 : ℝ) : ℂ) = ∑ j ∈ Finset.range k, z ^ (j + 1) * ((τ (j + 1) : ℝ) : ℂ) := by
    unfold smCT
    rw [Finset.sum_range_succ', pow_zero, one_mul, add_sub_cancel_right]
  rw [e]
  calc _ ≤ ∑ _j ∈ Finset.range k, A * ‖z‖ := norm_sum_le_of_le _ fun j hj => by
        have hj' := Finset.mem_range.1 hj
        exact sm_term hz (h (j + 1) (by omega) (by omega)) j
    _ = k * A * ‖z‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma sm_tailR {k : ℕ} {τ : ℕ → ℝ} {A x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (h : ∀ j, 1 ≤ j → j ≤ k → |τ j| ≤ A) :
    |smPT k τ x - τ 0| ≤ k * A * x := by
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have h1 := sm_tailT (z := (x : ℂ)) (by rw [hn]; exact hx1) h
  rw [sm_castT, ← Complex.ofReal_sub, hn, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

private lemma sm_normP {k : ℕ} {ψ : ℕ → ℝ} {A : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : ∀ j ≤ k, |ψ j| ≤ A) :
    ‖smCP k ψ z‖ ≤ (k + 1) * A * ‖z‖ := by
  unfold smCP
  calc _ ≤ ∑ _j ∈ Finset.range (k + 1), A * ‖z‖ := norm_sum_le_of_le _ fun j hj => by
        have hj' := Finset.mem_range.1 hj
        exact sm_term hz (h j (by omega)) j
    _ = (k + 1) * A * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The bounds for the coefficients at one point. -/
private def smOK (k : ℕ) (μ A P : ℝ) (τ θ τ' θ' ψ ψ' : ℕ → ℝ) : Prop :=
  2 * μ ≤ τ 0 ∧ 2 * μ ≤ θ 0 ∧ (∀ j ≤ k, |τ j| ≤ A ∧ |θ j| ≤ A ∧ |τ' j| ≤ A ∧ |θ' j| ≤ A) ∧ ∀ j ≤ k, |ψ j| ≤ P ∧ |ψ' j| ≤ P

/-- The radius of the disc for bounded velocities. -/
private noncomputable def smR (k : ℕ) (μ A : ℝ) : ℝ := min 1 μ / (((k : ℝ) + 1) * A)

private lemma sm_R {k : ℕ} {μ A : ℝ} (hμ : 0 < μ) (hA : 1 ≤ A) : 0 < smR k μ A ∧ smR k μ A ≤ 1 ∧
    ((k : ℝ) + 1) * A * smR k μ A ≤ 1 ∧ ((k : ℝ) + 1) * A * smR k μ A ≤ μ := by
  have hA0 : 0 < A := by linarith only [hA]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hD : 0 < ((k : ℝ) + 1) * A := by positivity
  have hm : 0 < min 1 μ := lt_min one_pos hμ
  have hD1 : 1 ≤ ((k : ℝ) + 1) * A := by nlinarith only [hA, hk]
  have e : ((k : ℝ) + 1) * A * smR k μ A = min 1 μ := by
    unfold smR
    rw [mul_comm, div_mul_cancel₀ _ hD.ne']
  refine ⟨div_pos hm hD, ?_, by rw [e]; exact min_le_left _ _, by rw [e]; exact min_le_right _ _⟩
  unfold smR
  rw [div_le_one hD]
  exact (min_le_left _ _).trans hD1

private lemma sm_disc {k q : ℕ} {μ A a : ℝ} (hμ : 0 < μ) (hA : 1 ≤ A) (ha : 1 ≤ a) {τ θ τ' θ' ψ ψ' : ℕ → ℝ}
    (h : smOK k μ A (A * a ^ q) τ θ τ' θ' ψ ψ') {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (smR k μ A / a ^ q)) :
    μ ≤ (smCT k τ z).re ∧ μ ≤ (smCT k θ z).re ∧ ‖smCT k θ z‖ ≤ ((k : ℝ) + 1) * A ∧ ‖smCT k τ' z‖ ≤ ((k : ℝ) + 1) * A ∧
      ‖smCT k θ' z‖ ≤ ((k : ℝ) + 1) * A ∧ ‖smCP k ψ z‖ ≤ 1 ∧ ‖smCP k ψ' z‖ ≤ 1 := by
  obtain ⟨r0, r1, r2, r3⟩ := sm_R (k := k) hμ hA
  obtain ⟨r, hr⟩ : ∃ r, r = smR k μ A := ⟨_, rfl⟩
  rw [← hr] at r0 r1 r2 r3 hz
  have hA0 : 0 < A := by linarith only [hA]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have haq : 1 ≤ a ^ q := one_le_pow₀ ha
  have haq0 : 0 < a ^ q := by linarith only [haq]
  rw [mem_ball_zero_iff] at hz
  have hz0 := norm_nonneg z
  have hza : ‖z‖ * a ^ q ≤ r := by
    have := (lt_div_iff₀ haq0).1 hz
    exact this.le
  have hzr : ‖z‖ ≤ r := by
    calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
      _ ≤ ‖z‖ * a ^ q := mul_le_mul_of_nonneg_left haq hz0
      _ ≤ r := hza
  have hz1 : ‖z‖ ≤ 1 := hzr.trans r1
  obtain ⟨h1, h2, h3, h4⟩ := h
  have tl : (k : ℝ) * A * ‖z‖ ≤ μ := by
    calc (k : ℝ) * A * ‖z‖ ≤ ((k : ℝ) + 1) * A * r :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only) hA0.le) hzr hz0 (by positivity)
      _ ≤ μ := r3
  have re_bd : ∀ f : ℕ → ℝ, 2 * μ ≤ f 0 → (∀ j ≤ k, |f j| ≤ A) → μ ≤ (smCT k f z).re := by
    intro f hf hb
    have t := sm_tailT hz1 (fun j _ hj => hb j hj)
    have t2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans t)).1
    rw [Complex.sub_re, Complex.ofReal_re] at t2
    linarith only [t2, tl, hf]
  have nm_bd : ∀ f : ℕ → ℝ, (∀ j ≤ k, |f j| ≤ A) → ‖smCT k f z‖ ≤ ((k : ℝ) + 1) * A := by
    intro f hb
    have t := sm_tailT hz1 (fun j _ hj => hb j hj)
    have t2 := norm_le_norm_add_norm_sub' (smCT k f z) ((f 0 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at t2
    have t3 := hb 0 (Nat.zero_le k)
    have t4 : (k : ℝ) * A * ‖z‖ ≤ k * A * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
    linarith only [t, t2, t3, t4]
  have p_bd : ∀ f : ℕ → ℝ, (∀ j ≤ k, |f j| ≤ A * a ^ q) → ‖smCP k f z‖ ≤ 1 := by
    intro f hb
    refine (sm_normP hz1 hb).trans ?_
    calc ((k : ℝ) + 1) * (A * a ^ q) * ‖z‖ = ((k : ℝ) + 1) * A * (‖z‖ * a ^ q) := by ring
      _ ≤ ((k : ℝ) + 1) * A * r := mul_le_mul_of_nonneg_left hza (by positivity)
      _ ≤ 1 := r2
  exact ⟨re_bd τ h1 fun j hj => (h3 j hj).1, re_bd θ h2 fun j hj => (h3 j hj).2.1, nm_bd θ fun j hj => (h3 j hj).2.1,
    nm_bd τ' fun j hj => (h3 j hj).2.2.1, nm_bd θ' fun j hj => (h3 j hj).2.2.2, p_bd ψ fun j hj => (h4 j hj).1,
    p_bd ψ' fun j hj => (h4 j hj).2⟩

/-! ### Functions with a bounded holomorphic extension -/

private structure SmDisc (f : ℂ → ℂ) (g : ℝ → ℝ) (r B : ℝ) : Prop where
  d : DifferentiableOn ℂ f (Metric.ball 0 r)
  b : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B
  e : ∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)

private lemma sm_mem {x r : ℝ} (hx : |x| < r) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact hx

/-- The remainder for small `x`, for every order. -/
private lemma SmDisc.small {f : ℂ → ℂ} {g : ℝ → ℝ} {r B : ℝ} (h : SmDisc f g r B) (hr : 0 < r) (n : ℕ) :
    ∃ K, ∃ ρ > (0 : ℝ), ∀ x, 0 < x → x < ρ → |g x - ∑ j ∈ Finset.range n, x ^ j * coef j g| ≤ K * x ^ n := by
  obtain ⟨C, -, hC⟩ := jet_bound n
  refine ⟨C * B * (r ^ n)⁻¹, r, hr, fun x hx hxr => ?_⟩
  have hx' : |x| < r := by rw [abs_of_pos hx]; exact hxr
  have hb : |g x| ≤ B := by
    have := h.b _ (sm_mem hx')
    rw [h.e x hx', Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have := (hC r B hr f g h.d h.b h.e).2 x hx.le hb
  rw [div_pow, div_eq_mul_inv] at this
  calc _ ≤ C * B * (x ^ n * (r ^ n)⁻¹) := this
    _ = _ := by ring

private noncomputable def smGr (k : ℕ) (τ θ ψ : ℕ → ℝ) (w x : ℝ) : ℝ := smRG w (smPT k τ x) (smPT k θ x) (smPP k ψ x)

private noncomputable def smDr (k : ℕ) (τ θ τ' θ' ψ ψ' : ℕ → ℝ) (w x : ℝ) : ℝ :=
  smRD w (smPT k τ x) (smPT k θ x) (smPP k ψ x) (smPT k τ' x) (smPT k θ' x) (smPP k ψ' x)

private noncomputable def smGc (k : ℕ) (τ θ ψ : ℕ → ℝ) (w : ℝ) (z : ℂ) : ℂ := smG w (smCT k τ z) (smCT k θ z) (smCP k ψ z)

private noncomputable def smDc (k : ℕ) (τ θ τ' θ' ψ ψ' : ℕ → ℝ) (w : ℝ) (z : ℂ) : ℂ :=
  smD w (smCT k τ z) (smCT k θ z) (smCP k ψ z) (smCT k τ' z) (smCT k θ' z) (smCP k ψ' z)

private lemma sm_ext (k : ℕ) {μ A : ℝ} (hμ : 0 < μ) (hA : 1 ≤ A) : ∃ C ≥ (1 : ℝ), ∃ β > (0 : ℝ), ∀ (q : ℕ) (a w : ℝ), 1 ≤ a → 0 ≤ w →
    ∀ τ θ τ' θ' ψ ψ' : ℕ → ℝ, smOK k μ A (A * a ^ q) τ θ τ' θ' ψ ψ' →
      SmDisc (smGc k τ θ ψ w) (smGr k τ θ ψ w) (smR k μ A / a ^ q) (C * (1 + w) * Real.exp (-(β * w))) ∧
      SmDisc (smDc k τ θ τ' θ' ψ ψ' w) (smDr k τ θ τ' θ' ψ ψ' w) (smR k μ A / a ^ q) (C * (1 + w) * Real.exp (-(β * w))) := by
  have hA' : 1 ≤ ((k : ℝ) + 1) * A := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith only [hA, hk]
  obtain ⟨C, hC, β, hβ, hb⟩ := sm_bd hμ hA'
  refine ⟨C, hC, β, hβ, fun q a w ha hw τ θ τ' θ' ψ ψ' h => ?_⟩
  have hD := fun z hz => sm_disc (z := z) hμ hA ha h hz
  have p1 : ∀ z ∈ Metric.ball (0 : ℂ) (smR k μ A / a ^ q), 0 < (smCT k τ z).re := fun z hz => lt_of_lt_of_le hμ (hD z hz).1
  have p2 : ∀ z ∈ Metric.ball (0 : ℂ) (smR k μ A / a ^ q), 0 < (smCT k θ z).re := fun z hz => lt_of_lt_of_le hμ (hD z hz).2.1
  have re1 : ∀ x : ℝ, |x| < smR k μ A / a ^ q → 0 < smPT k τ x := fun x hx => by
    have := p1 _ (sm_mem hx)
    rw [sm_castT, Complex.ofReal_re] at this
    exact this
  have re2 : ∀ x : ℝ, |x| < smR k μ A / a ^ q → 0 < smPT k θ x := fun x hx => by
    have := p2 _ (sm_mem hx)
    rw [sm_castT, Complex.ofReal_re] at this
    exact this
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact sm_hG w (sm_diffT k τ _) (sm_diffT k θ _) (sm_diffP k ψ _) p1 p2
  · intro z hz
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hD z hz
    exact (hb w _ _ _ _ _ _ hw d1 d2 d3 d4 d5 d6 d7).1
  · intro x hx
    unfold smGc smGr
    rw [sm_castT, sm_castT, sm_castP, sm_castG w (re1 x hx) (re2 x hx)]
  · exact sm_hD w (sm_diffT k τ _) (sm_diffT k θ _) (sm_diffP k ψ _) (sm_diffT k τ' _) (sm_diffT k θ' _) (sm_diffP k ψ' _) p1 p2
  · intro z hz
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hD z hz
    exact (hb w _ _ _ _ _ _ hw d1 d2 d3 d4 d5 d6 d7).2
  · intro x hx
    unfold smDc smDr
    rw [sm_castT, sm_castT, sm_castP, sm_castT, sm_castT, sm_castP, sm_castD w (re1 x hx) (re2 x hx)]

/-! ### Measurability -/

private lemma sm_seq (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

private lemma sm_seq_lt {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ρ :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hρ

/-- The Taylor coefficients are limits of measurable functions. -/
private lemma sm_meas_coef {g : Vec3 → ℝ → ℝ} (hm : ∀ x, Measurable fun c => g c x)
    (h : ∀ c, ∀ n : ℕ, ∃ K, ∃ ρ > (0 : ℝ), ∀ x, 0 < x → x < ρ → |g c x - ∑ j ∈ Finset.range n, x ^ j * coef j (g c)| ≤ K * x ^ n)
    (i : ℕ) : Measurable fun c => coef i (g c) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hF : ∀ n : ℕ, Measurable fun c => ((1 / ((n : ℝ) + 1)) ^ i)⁻¹ *
        (g c (1 / ((n : ℝ) + 1)) - ∑ j ∈ Finset.range i, (1 / ((n : ℝ) + 1)) ^ j * coef j (g c)) := fun n => by
      refine Measurable.const_mul ((hm _).sub ?_) _
      exact Finset.measurable_fun_sum _ fun j hj => (ih j (Finset.mem_range.1 hj)).const_mul _
    refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun c => ?_)
    obtain ⟨K, ρ, hρ, hK⟩ := h c (i + 1)
    rw [← tendsto_sub_nhds_zero_iff]
    have hlim : Tendsto (fun n : ℕ => K * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [sm_seq_lt hρ] with n hn
    have hx := sm_seq n
    obtain ⟨x, hxe⟩ : ∃ x, x = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hxe] at hn hx ⊢
    have hxi : 0 < x ^ i := pow_pos hx i
    have hb := hK x hx hn
    rw [Finset.sum_range_succ] at hb
    have e : (x ^ i)⁻¹ * (g c x - ∑ j ∈ Finset.range i, x ^ j * coef j (g c)) - coef i (g c) =
        (x ^ i)⁻¹ * (g c x - (∑ j ∈ Finset.range i, x ^ j * coef j (g c) + x ^ i * coef i (g c))) := by
      have : (x ^ i)⁻¹ * (x ^ i * coef i (g c)) = coef i (g c) := by rw [← mul_assoc, inv_mul_cancel₀ hxi.ne', one_mul]
      rw [mul_sub, mul_sub, mul_add, this]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hxi)]
    calc (x ^ i)⁻¹ * _ ≤ (x ^ i)⁻¹ * (K * x ^ (i + 1)) := mul_le_mul_of_nonneg_left hb (inv_pos.2 hxi).le
      _ = K * x * ((x ^ i)⁻¹ * x ^ i) := by rw [pow_succ]; ring
      _ = K * x := by rw [inv_mul_cancel₀ hxi.ne', mul_one]

/-- The derivative with respect to a parameter is a limit of measurable functions. -/
private lemma sm_meas_deriv {f : ℝ → Vec3 → ℝ} {f' : Vec3 → ℝ} {s : ℝ} (hm : ∀ᶠ x in 𝓝 s, Measurable (f x))
    (hd : ∀ c, HasDerivAt (fun x => f x c) (f' c) s) : Measurable f' := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have := h0.const_add s
    rwa [add_zero] at this
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.eventually hm)
  have hms : Measurable (f s) := hm.self_of_nhds
  have hF : ∀ n : ℕ, Measurable fun c => (1 / (((n + M : ℕ) : ℝ) + 1))⁻¹ * (f (s + 1 / (((n + M : ℕ) : ℝ) + 1)) c - f s c) :=
    fun n => ((hM (n + M) (Nat.le_add_left M n)).sub hms).const_mul _
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun c => ?_)
  have h2 : Tendsto (fun n : ℕ => 1 / (((n + M : ℕ) : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0.comp (tendsto_add_atTop_nat M), Eventually.of_forall fun n => (sm_seq (n + M)).ne'⟩
  exact (hd c).tendsto_slope_zero.comp h2

/-! ### Families along a line -/

/-- The coefficients along a line in the strip, where `s` is the variable. Here `ψ j` stands for `ψ_{j+1}`. -/
private structure SmFam (k q : ℕ) (μ A : ℝ) (I : Set ℝ) (τ θ τ' θ' : ℕ → ℝ → ℝ) (ψ ψ' : ℕ → ℝ → Vec3 → ℝ) : Prop where
  ok : ∀ s ∈ I, ∀ c, smOK k μ A (A * ang c ^ q) (fun j => τ j s) (fun j => θ j s) (fun j => τ' j s) (fun j => θ' j s)
    (fun j => ψ j s c) (fun j => ψ' j s c)
  dτ : ∀ s ∈ I, ∀ j ≤ k, HasDerivAt (τ j) (τ' j s) s
  dθ : ∀ s ∈ I, ∀ j ≤ k, HasDerivAt (θ j) (θ' j s) s
  dψ : ∀ s ∈ I, ∀ j ≤ k, ∀ c, HasDerivAt (fun x => ψ j x c) (ψ' j s c) s
  cτ : ∀ j ≤ k, ContinuousOn (τ' j) I
  cθ : ∀ j ≤ k, ContinuousOn (θ' j) I
  cψ : ∀ j ≤ k, ∀ c, ContinuousOn (fun x => ψ' j x c) I
  mψ : ∀ s ∈ I, ∀ j ≤ k, Continuous (ψ j s)

private noncomputable def smg (k : ℕ) (τ θ : ℕ → ℝ → ℝ) (ψ : ℕ → ℝ → Vec3 → ℝ) (s : ℝ) (c : Vec3) (x : ℝ) : ℝ :=
  smGr k (fun j => τ j s) (fun j => θ j s) (fun j => ψ j s c) (‖c‖ ^ 2) x

private noncomputable def smd (k : ℕ) (τ θ τ' θ' : ℕ → ℝ → ℝ) (ψ ψ' : ℕ → ℝ → Vec3 → ℝ) (s : ℝ) (c : Vec3) (x : ℝ) : ℝ :=
  smDr k (fun j => τ j s) (fun j => θ j s) (fun j => τ' j s) (fun j => θ' j s) (fun j => ψ j s c) (fun j => ψ' j s c) (‖c‖ ^ 2) x

private lemma sm_mem_range {k j : ℕ} (h : j ∈ Finset.range (k + 1)) : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 h)

private lemma sm_dCT {k : ℕ} {τ : ℕ → ℝ → ℝ} {τ' : ℕ → ℝ} {s : ℝ} (h : ∀ j ≤ k, HasDerivAt (τ j) (τ' j) s) (z : ℂ) :
    HasDerivAt (fun x => smCT k (fun j => τ j x) z) (smCT k τ' z) s := by
  unfold smCT
  exact HasDerivAt.fun_sum fun j hj => (h j (sm_mem_range hj)).ofReal_comp.const_mul (z ^ j)

private lemma sm_dCP {k : ℕ} {ψ : ℕ → ℝ → ℝ} {ψ' : ℕ → ℝ} {s : ℝ} (h : ∀ j ≤ k, HasDerivAt (ψ j) (ψ' j) s) (z : ℂ) :
    HasDerivAt (fun x => smCP k (fun j => ψ j x) z) (smCP k ψ' z) s := by
  unfold smCP
  exact HasDerivAt.fun_sum fun j hj => (h j (sm_mem_range hj)).ofReal_comp.const_mul (z ^ (j + 1))

private lemma sm_dPT {k : ℕ} {τ : ℕ → ℝ → ℝ} {τ' : ℕ → ℝ} {s : ℝ} (h : ∀ j ≤ k, HasDerivAt (τ j) (τ' j) s) (z : ℝ) :
    HasDerivAt (fun x => smPT k (fun j => τ j x) z) (smPT k τ' z) s := by
  unfold smPT
  exact HasDerivAt.fun_sum fun j hj => (h j (sm_mem_range hj)).const_mul (z ^ j)

private lemma sm_dPP {k : ℕ} {ψ : ℕ → ℝ → ℝ} {ψ' : ℕ → ℝ} {s : ℝ} (h : ∀ j ≤ k, HasDerivAt (ψ j) (ψ' j) s) (z : ℝ) :
    HasDerivAt (fun x => smPP k (fun j => ψ j x) z) (smPP k ψ' z) s := by
  unfold smPP
  exact HasDerivAt.fun_sum fun j hj => (h j (sm_mem_range hj)).const_mul (z ^ (j + 1))

private lemma sm_cCT {k : ℕ} {τ : ℕ → ℝ → ℝ} {I : Set ℝ} (h : ∀ j ≤ k, ContinuousOn (τ j) I) (S : Set ℂ) :
    ContinuousOn (fun p : ℝ × ℂ => smCT k (fun j => τ j p.1) p.2) (I ×ˢ S) := by
  unfold smCT
  refine continuousOn_finsetSum _ fun j hj => ?_
  have h1 : ContinuousOn (fun p : ℝ × ℂ => τ j p.1) (I ×ˢ S) :=
    (h j (sm_mem_range hj)).comp continuousOn_fst fun p hp => (Set.mem_prod.1 hp).1
  exact (continuousOn_snd.pow j).mul (Complex.continuous_ofReal.comp_continuousOn h1)

private lemma sm_cCP {k : ℕ} {ψ : ℕ → ℝ → ℝ} {I : Set ℝ} (h : ∀ j ≤ k, ContinuousOn (ψ j) I) (S : Set ℂ) :
    ContinuousOn (fun p : ℝ × ℂ => smCP k (fun j => ψ j p.1) p.2) (I ×ˢ S) := by
  unfold smCP
  refine continuousOn_finsetSum _ fun j hj => ?_
  have h1 : ContinuousOn (fun p : ℝ × ℂ => ψ j p.1) (I ×ˢ S) :=
    (h j (sm_mem_range hj)).comp continuousOn_fst fun p hp => (Set.mem_prod.1 hp).1
  exact (continuousOn_snd.pow (j + 1)).mul (Complex.continuous_ofReal.comp_continuousOn h1)

/-- The jets of a function of `ε` and `c`, with every bound `B` that is large enough. -/
private def smJ (N : ℕ) (r₁ : ℝ) (q : ℕ) (C β CJ : ℝ) (g : Vec3 → ℝ → ℝ) : Prop :=
  ∀ c B, C * (1 + ‖c‖ ^ 2) * Real.exp (-(β * ‖c‖ ^ 2)) ≤ B → (∀ i, |coef i (g c)| ≤ B / (r₁ / ang c ^ q) ^ i) ∧
    ∀ x, 0 ≤ x → |g c x| ≤ B → |g c x - ∑ j ∈ Finset.range N, x ^ j * coef j (g c)| ≤ CJ * B * (x / (r₁ / ang c ^ q)) ^ N

private lemma sm_J {N q : ℕ} {r₁ C β CJ : ℝ} (hr : 0 < r₁)
    (hCJ : ∀ (r B : ℝ), 0 < r → ∀ (f : ℂ → ℂ) (g : ℝ → ℝ), DifferentiableOn ℂ f (Metric.ball 0 r) →
      (∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ B) → (∀ x : ℝ, |x| < r → f (x : ℂ) = (g x : ℂ)) →
      (∀ j, |coef j g| ≤ B / r ^ j) ∧ ∀ x : ℝ, 0 ≤ x → |g x| ≤ B → |g x - ∑ j ∈ Finset.range N, x ^ j * coef j g| ≤ CJ * B * (x / r) ^ N)
    {f : Vec3 → ℂ → ℂ} {g : Vec3 → ℝ → ℝ}
    (h : ∀ c, SmDisc (f c) (g c) (r₁ / ang c ^ q) (C * (1 + ‖c‖ ^ 2) * Real.exp (-(β * ‖c‖ ^ 2)))) : smJ N r₁ q C β CJ g := by
  intro c B hB
  have ha : 0 < ang c := by linarith only [(sm_ang c).1]
  exact hCJ _ B (div_pos hr (pow_pos ha q)) (f c) (g c) (h c).d (fun z hz => ((h c).b z hz).trans hB) (h c).e

/-- A bound for the weighted coefficients. -/
private lemma sm_alg {C r₁ a ρ E : ℝ} (hC : 0 ≤ C) (hr : 0 < r₁) (ha : 1 ≤ a) (hρ : 0 ≤ ρ) (haρ : a ≤ 1 + ρ) (hE : 0 ≤ E) (q i : ℕ) :
    (1 + ρ) * (C * (1 + ρ ^ 2) * E / (r₁ / a ^ q) ^ i) ≤ C * (r₁ ^ i)⁻¹ * ((1 + ρ) ^ (3 + q * i) * E) := by
  have ha0 : 0 < a := by linarith only [ha]
  have h1 : 0 ≤ 1 + ρ := by linarith only [hρ]
  have e1 : C * (1 + ρ ^ 2) * E / (r₁ / a ^ q) ^ i = C * (r₁ ^ i)⁻¹ * ((1 + ρ ^ 2) * a ^ (q * i) * E) := by
    rw [div_pow, ← pow_mul, div_div_eq_mul_div, div_eq_mul_inv]; ring
  have e2 : (1 + ρ) ^ (3 + q * i) = (1 + ρ) * ((1 + ρ) ^ 2 * (1 + ρ) ^ (q * i)) := by rw [pow_add]; ring
  have h2 : 1 + ρ ^ 2 ≤ (1 + ρ) ^ 2 := by nlinarith only [hρ]
  have h3 : a ^ (q * i) ≤ (1 + ρ) ^ (q * i) := pow_le_pow_left₀ ha0.le haρ _
  have h4 : (1 + ρ ^ 2) * a ^ (q * i) ≤ (1 + ρ) ^ 2 * (1 + ρ) ^ (q * i) := mul_le_mul h2 h3 (by positivity) (by positivity)
  have hc : 0 ≤ C * (r₁ ^ i)⁻¹ := by positivity
  rw [e1, e2]
  calc _ = C * (r₁ ^ i)⁻¹ * (((1 + ρ) * ((1 + ρ ^ 2) * a ^ (q * i))) * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 h1) hE) hc

private lemma sm_coef_int {N q : ℕ} {r₁ C β CJ : ℝ} (hr : 0 < r₁) (hC : 0 ≤ C) {g : Vec3 → ℝ → ℝ} (h : smJ N r₁ q C β CJ g)
    (l : Option (Fin 3)) (i : ℕ) (c : Vec3) :
    ‖wt l c * coef i (g c)‖ ≤ C * (r₁ ^ i)⁻¹ * ((1 + ‖c‖) ^ (3 + q * i) * Real.exp (-(β * ‖c‖ ^ 2))) := by
  have h1 := (h c _ le_rfl).1 i
  have ha := sm_ang c
  have h0 := norm_nonneg c
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (sm_wt l c) h1 (abs_nonneg _) (by linarith only [h0])).trans ?_
  exact sm_alg hC hr ha.1 h0 ha.2.2 (Real.exp_pos _).le q i

private lemma sm_family (k N q : ℕ) {μ A : ℝ} (hμ : 0 < μ) (hA : 1 ≤ A) : ∃ r₁ > (0 : ℝ), r₁ ≤ 1 ∧ ∃ C ≥ (1 : ℝ), ∃ β > (0 : ℝ),
    ∃ CJ ≥ (1 : ℝ), ∀ {I : Set ℝ} {τ θ τ' θ' : ℕ → ℝ → ℝ} {ψ ψ' : ℕ → ℝ → Vec3 → ℝ}, IsOpen I → SmFam k q μ A I τ θ τ' θ' ψ ψ' →
      ∀ s ∈ I, smJ N r₁ q C β CJ (smg k τ θ ψ s) ∧ smJ N r₁ q C β CJ (smd k τ θ τ' θ' ψ ψ' s) ∧
        (∀ i, Measurable fun c => coef i (smg k τ θ ψ s c)) ∧ (∀ i, Measurable fun c => coef i (smd k τ θ τ' θ' ψ ψ' s c)) ∧
        ∀ i l, HasDerivAt (fun x => ∫ c, wt l c * coef i (smg k τ θ ψ x c)) (∫ c, wt l c * coef i (smd k τ θ τ' θ' ψ ψ' s c)) s := by
  obtain ⟨C, hC, β, hβ, hE⟩ := sm_ext k hμ hA
  obtain ⟨CJ, hCJ, hJ⟩ := jet_bound N
  obtain ⟨r0, r1, -, -⟩ := sm_R (k := k) hμ hA
  have hC0 : 0 ≤ C := by linarith only [hC]
  refine ⟨smR k μ A, r0, r1, C, hC, β, hβ, CJ, hCJ, ?_⟩
  intro I τ θ τ' θ' ψ ψ' hI hF
  have ang0 : ∀ c : Vec3, 0 < ang c := fun c => by linarith only [(sm_ang c).1]
  have hEx := fun (x : ℝ) (hx : x ∈ I) (c : Vec3) => hE q (ang c) (‖c‖ ^ 2) (sm_ang c).1 (sq_nonneg _) _ _ _ _ _ _ (hF.ok x hx c)
  have Jg : ∀ x ∈ I, smJ N (smR k μ A) q C β CJ (smg k τ θ ψ x) := fun x hx =>
    sm_J (f := fun c => smGc k (fun j => τ j x) (fun j => θ j x) (fun j => ψ j x c) (‖c‖ ^ 2)) r0 hJ fun c => (hEx x hx c).1
  have Jd : ∀ x ∈ I, smJ N (smR k μ A) q C β CJ (smd k τ θ τ' θ' ψ ψ' x) := fun x hx =>
    sm_J (f := fun c => smDc k (fun j => τ j x) (fun j => θ j x) (fun j => τ' j x) (fun j => θ' j x) (fun j => ψ j x c)
      (fun j => ψ' j x c) (‖c‖ ^ 2)) r0 hJ fun c => (hEx x hx c).2
  -- the coefficients can be differentiated
  have hD : ∀ x ∈ I, ∀ i c, HasDerivAt (fun y => coef i (smg k τ θ ψ y c)) (coef i (smd k τ θ τ' θ' ψ ψ' x c)) x := by
    intro x hx i c
    have hρ : 0 < smR k μ A / ang c ^ q := div_pos r0 (pow_pos (ang0 c) q)
    have ps := fun y hy z hz => sm_disc (z := z) hμ hA (sm_ang c).1 (hF.ok y hy c) hz
    refine coef_deriv i hρ (hI.mem_nhds hx)
      (fun y => smGc k (fun j => τ j y) (fun j => θ j y) (fun j => ψ j y c) (‖c‖ ^ 2))
      (fun y => smDc k (fun j => τ j y) (fun j => θ j y) (fun j => τ' j y) (fun j => θ' j y) (fun j => ψ j y c)
        (fun j => ψ' j y c) (‖c‖ ^ 2))
      (fun y => smg k τ θ ψ y c) (fun y => smd k τ θ τ' θ' ψ ψ' y c)
      (fun y hy => (hEx y hy c).1.d) (hEx x hx c).2.d ?_ ?_ (fun y hy => (hEx y hy c).1.e) (hEx x hx c).2.e
    · intro y hy z hz
      have p := ps y hy z hz
      exact sm_dG (‖c‖ ^ 2) (sm_dCT (fun j hj => hF.dτ y hy j hj) z) (sm_dCT (fun j hj => hF.dθ y hy j hj) z)
        (sm_dCP (ψ := fun j y => ψ j y c) (fun j hj => hF.dψ y hy j hj c) z) (lt_of_lt_of_le hμ p.1) (lt_of_lt_of_le hμ p.2.1)
    · have hc : ContinuousOn (fun p : ℝ × ℂ => smD (‖c‖ ^ 2) (smCT k (fun j => τ j p.1) p.2) (smCT k (fun j => θ j p.1) p.2)
          (smCP k (fun j => ψ j p.1 c) p.2) (smCT k (fun j => τ' j p.1) p.2) (smCT k (fun j => θ' j p.1) p.2)
          (smCP k (fun j => ψ' j p.1 c) p.2)) (I ×ˢ Metric.ball (0 : ℂ) (smR k μ A / ang c ^ q)) := by
        refine sm_cD (‖c‖ ^ 2)
          (sm_cCT (fun j hj y hy => (hF.dτ y hy j hj).continuousAt.continuousWithinAt) _)
          (sm_cCT (fun j hj y hy => (hF.dθ y hy j hj).continuousAt.continuousWithinAt) _)
          (sm_cCP (ψ := fun j y => ψ j y c) (fun j hj y hy => (hF.dψ y hy j hj c).continuousAt.continuousWithinAt) _)
          (sm_cCT hF.cτ _) (sm_cCT hF.cθ _) (sm_cCP (ψ := fun j y => ψ' j y c) (fun j hj => hF.cψ j hj c) _) ?_ ?_
        · intro p hp
          exact lt_of_lt_of_le hμ (ps p.1 (Set.mem_prod.1 hp).1 p.2 (Set.mem_prod.1 hp).2).1
        · intro p hp
          exact lt_of_lt_of_le hμ (ps p.1 (Set.mem_prod.1 hp).1 p.2 (Set.mem_prod.1 hp).2).2.1
      exact hc
  -- measurability
  have Mg : ∀ x ∈ I, ∀ i, Measurable fun c => coef i (smg k τ θ ψ x c) := by
    intro x hx
    refine sm_meas_coef (g := smg k τ θ ψ x) (fun e => ?_)
      (fun c n => (hEx x hx c).1.small (div_pos r0 (pow_pos (ang0 c) q)) n)
    have hP : Continuous fun c => smPP k (fun j => ψ j x c) e := by
      unfold smPP
      exact continuous_finsetSum _ fun j hj => continuous_const.mul (hF.mψ x hx j (sm_mem_range hj))
    have hw : Continuous fun c : Vec3 => ‖c‖ ^ 2 := continuous_norm.pow 2
    obtain ⟨T, hT⟩ : ∃ T, T = smPT k (fun j => τ j x) e := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = smPT k (fun j => θ j x) e := ⟨_, rfl⟩
    have hL : Continuous fun c : Vec3 => smRL (‖c‖ ^ 2) T S := by
      unfold smRL
      exact continuous_const.sub ((hw.div_const 2).mul continuous_const)
    have hR : Continuous fun c => Real.exp (smRL (‖c‖ ^ 2) T S) * (Real.exp (smPP k (fun j => ψ j x c) e) - 1) :=
      (Real.continuous_exp.comp hL).mul ((Real.continuous_exp.comp hP).sub continuous_const)
    have he : (fun c => smg k τ θ ψ x c e) =
        fun c => Real.exp (smRL (‖c‖ ^ 2) T S) * (Real.exp (smPP k (fun j => ψ j x c) e) - 1) := by
      funext c
      rw [hT, hS]; rfl
    rw [he]
    exact hR.measurable
  have Md : ∀ x ∈ I, ∀ i, Measurable fun c => coef i (smd k τ θ τ' θ' ψ ψ' x c) := fun x hx i =>
    sm_meas_deriv (f := fun y c => coef i (smg k τ θ ψ y c)) ((hI.eventually_mem hx).mono fun y hy => Mg y hy i) (hD x hx i)
  intro s hs
  refine ⟨Jg s hs, Jd s hs, Mg s hs, Md s hs, fun i l => ?_⟩
  have wm : Measurable (wt l) := (sm_wt_cont l).measurable
  have hB := sm_int_poly (3 + q * i) hβ (C * (smR k μ A ^ i)⁻¹)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x c => wt l c * coef i (smg k τ θ ψ x c))
    (F' := fun x c => wt l c * coef i (smd k τ θ τ' θ' ψ ψ' x c))
    (bound := fun c => C * (smR k μ A ^ i)⁻¹ * ((1 + ‖c‖) ^ (3 + q * i) * Real.exp (-(β * ‖c‖ ^ 2)))) (hI.mem_nhds hs)
    ((hI.eventually_mem hs).mono fun x hx => (wm.mul (Mg x hx i)).aestronglyMeasurable)
    (hB.mono' (wm.mul (Mg s hs i)).aestronglyMeasurable (Eventually.of_forall fun c => sm_coef_int r0 hC0 (Jg s hs) l i c))
    (wm.mul (Md s hs i)).aestronglyMeasurable
    (Eventually.of_forall fun c x hx => sm_coef_int r0 hC0 (Jd x hx) l i c) hB
    (Eventually.of_forall fun c x hx => (hD x hx i c).const_mul (wt l c))).2

/-! ### The integral with a cut-off -/

private lemma sm_out {b δ β : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (N : ℕ) : ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∀ ρ, δ * ε ^ (-b) < ρ → Real.exp (-(β * ρ ^ 2)) ≤ ε ^ N * Real.exp (-(β / 2 * ρ ^ 2)) := by
  obtain ⟨ε₀, h0, h⟩ := R_large hb (2 * N / (b * β * δ ^ 2))
  refine ⟨ε₀, h0, fun ε hε hε0 ρ hρ => ?_⟩
  have hR := h ε (Set.mem_Ioc.2 ⟨hε, hε0⟩)
  have hR0 : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε _
  have hl : Real.log (ε ^ (-b)) = -b * Real.log ε := Real.log_rpow hε _
  have hl2 := Real.log_le_sub_one_of_pos hR0
  obtain ⟨R, hRe⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRe] at hR hR0 hl hl2 hρ
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : 2 * N ≤ R * (b * β * δ ^ 2) := (div_le_iff₀ (by positivity)).1 hR
  -- `b N (-log ε) ≤ N R ≤ b (β/2) δ² R²`
  have h2 : b * (N * -Real.log ε) ≤ b * (β / 2 * (δ * R) ^ 2) := by
    have e1 : b * (N * -Real.log ε) = N * (-b * Real.log ε) := by ring
    have e2 : N * (-b * Real.log ε) ≤ N * R := by
      rw [← hl]; exact mul_le_mul_of_nonneg_left (by linarith only [hl2]) hN
    have e3 : 2 * N * R ≤ R * (b * β * δ ^ 2) * R := mul_le_mul_of_nonneg_right h1 hR0.le
    have e4 : b * (β / 2 * (δ * R) ^ 2) = 1 / 2 * (R * (b * β * δ ^ 2) * R) := by ring
    rw [e1, e4]; linarith only [e2, e3]
  have h3 : N * -Real.log ε ≤ β / 2 * (δ * R) ^ 2 := le_of_mul_le_mul_left h2 hb
  have h4 : β / 2 * (δ * R) ^ 2 ≤ β / 2 * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ.le 2) (by positivity)
  have h5 : ε ^ N = Real.exp (N * Real.log ε) := by
    rw [mul_comm, Real.exp_mul_natCast, Real.exp_log hε]
  rw [h5, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h6 : β * ρ ^ 2 = β / 2 * ρ ^ 2 + β / 2 * ρ ^ 2 := by ring
  rw [h6]; linarith only [h3, h4]

private lemma sm_tail (N q m : ℕ) {r₁ C C₂ β₁ β CJ : ℝ} (hr0 : 0 < r₁) (hr1 : r₁ ≤ 1) (hC : 0 ≤ C) (hCC : C ≤ C₂) (hβ : 0 < β)
    (hββ : β ≤ β₁) (hCJ : 1 ≤ CJ) (hm : 2 ≤ m) : ∃ D ≥ (1 : ℝ), ∀ b > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ (l : Option (Fin 3)) (h : Vec3 → ℝ) (g : Vec3 → ℝ → ℝ), smJ N r₁ q C β₁ CJ g → (∀ i, Measurable fun c => coef i (g c)) →
        (∀ i < N, ∫ c, wt l c * coef i (g c) = 0) → Integrable (fun c => wt l c * h c) →
        (∀ c, |h c| ≤ C₂ * ((1 + ‖c‖) ^ m * Real.exp (-(β * ‖c‖ ^ 2)))) → (∀ c, ‖c‖ ≤ δ * ε ^ (-b) → h c = g c ε) →
          |∫ c, wt l c * h c| ≤ D * ε ^ N := by
  have hC2 : 0 ≤ C₂ := hC.trans hCC
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ hββ
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (CJ + 1 + N) * C₂ * (r₁ ^ N)⁻¹ := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  have hG := sm_int_poly (1 + m + q * N) (half_pos hβ) 1
  have hJ0 : 0 ≤ ∫ c : Vec3, 1 * ((1 + ‖c‖) ^ (1 + m + q * N) * Real.exp (-(β / 2 * ‖c‖ ^ 2))) :=
    integral_nonneg fun c => by
      have := norm_nonneg c
      show (0 : ℝ) ≤ 1 * ((1 + ‖c‖) ^ (1 + m + q * N) * Real.exp (-(β / 2 * ‖c‖ ^ 2)))
      positivity
  obtain ⟨J, hJe⟩ : ∃ J, J = ∫ c : Vec3, 1 * ((1 + ‖c‖) ^ (1 + m + q * N) * Real.exp (-(β / 2 * ‖c‖ ^ 2))) := ⟨_, rfl⟩
  rw [← hJe] at hJ0
  have hDJ : 0 ≤ D₀ * J := mul_nonneg hD0 hJ0
  refine ⟨1 + D₀ * J, by linarith only [hDJ], fun b hb δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hout⟩ := sm_out hb hδ hβ N
  refine ⟨ε₀, hε₀, fun ε hε hεε l h g hg hgm hg0 hi hh hin => ?_⟩
  have hε1 : ε ≤ 1 := hεε.trans hε₀.2.le
  have hεN : 0 ≤ ε ^ N := pow_nonneg hε.le N
  have hci : ∀ i, Integrable (fun c => wt l c * (ε ^ i * coef i (g c))) := fun i => by
    have h1 : Integrable (fun c => wt l c * coef i (g c)) :=
      (sm_int_poly (3 + q * i) hβ₁ (C * (r₁ ^ i)⁻¹)).mono' (((sm_wt_cont l).measurable.mul (hgm i)).aestronglyMeasurable)
        (Eventually.of_forall fun c => sm_coef_int hr0 hC hg l i c)
    refine (h1.const_mul (ε ^ i)).congr (Eventually.of_forall fun c => ?_)
    show ε ^ i * (wt l c * coef i (g c)) = wt l c * (ε ^ i * coef i (g c))
    ring
  have hsum : ∫ c, ∑ i ∈ Finset.range N, wt l c * (ε ^ i * coef i (g c)) = 0 := by
    rw [integral_finsetSum _ fun i _ => hci i]
    refine Finset.sum_eq_zero fun i hi' => ?_
    have e : (fun c => wt l c * (ε ^ i * coef i (g c))) = fun c => ε ^ i * (wt l c * coef i (g c)) := by
      funext c; ring
    rw [e, integral_const_mul, hg0 i (Finset.mem_range.1 hi'), mul_zero]
  have hsub : ∫ c, wt l c * h c = ∫ c, (wt l c * h c - ∑ i ∈ Finset.range N, wt l c * (ε ^ i * coef i (g c))) := by
    rw [integral_sub hi (integrable_finsetSum _ fun i _ => hci i), hsum, sub_zero]
  have hpt : ∀ c : Vec3, ‖wt l c * h c - ∑ i ∈ Finset.range N, wt l c * (ε ^ i * coef i (g c))‖ ≤
      D₀ * ε ^ N * (1 * ((1 + ‖c‖) ^ (1 + m + q * N) * Real.exp (-(β / 2 * ‖c‖ ^ 2)))) := by
    intro c
    obtain ⟨a1, a2, a3⟩ := sm_ang c
    have a0 : 0 < ang c := by linarith only [a1]
    have hn := norm_nonneg c
    have h1n : 1 ≤ 1 + ‖c‖ := by linarith only [hn]
    obtain ⟨B, hB⟩ : ∃ B, B = C₂ * ((1 + ‖c‖) ^ m * Real.exp (-(β * ‖c‖ ^ 2))) := ⟨_, rfl⟩
    obtain ⟨E, hEe⟩ : ∃ E, E = Real.exp (-(β / 2 * ‖c‖ ^ 2)) := ⟨_, rfl⟩
    have hE0 : 0 < E := by rw [hEe]; exact Real.exp_pos _
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hP0 : 0 ≤ C₂ * (1 + ‖c‖) ^ m := by positivity
    have hBE : B ≤ C₂ * (1 + ‖c‖) ^ m * E := by
      rw [hB, hEe, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP0
      have : 0 ≤ β * ‖c‖ ^ 2 := by positivity
      linarith only [this]
    have hCB : C * (1 + ‖c‖ ^ 2) * Real.exp (-(β₁ * ‖c‖ ^ 2)) ≤ B := by
      rw [hB, ← mul_assoc]
      refine mul_le_mul (mul_le_mul hCC ?_ (by positivity) hC2) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hP0
      · calc 1 + ‖c‖ ^ 2 ≤ (1 + ‖c‖) ^ 2 := by nlinarith only [hn]
          _ ≤ (1 + ‖c‖) ^ m := pow_le_pow_right₀ h1n hm
      · exact neg_le_neg (mul_le_mul_of_nonneg_right hββ (sq_nonneg _))
    obtain ⟨hc1, hc2⟩ := hg c B hCB
    obtain ⟨r, hr⟩ : ∃ r, r = r₁ / ang c ^ q := ⟨_, rfl⟩
    rw [← hr] at hc1 hc2
    have haq : 1 ≤ ang c ^ q := one_le_pow₀ a1
    have hrp : 0 < r := by rw [hr]; exact div_pos hr0 (pow_pos a0 q)
    have hrle : r ≤ 1 := by
      rw [hr]; exact (div_le_one (pow_pos a0 q)).2 (hr1.trans haq)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (r ^ N)⁻¹ := ⟨_, rfl⟩
    have hrN : 0 < r ^ N := pow_pos hrp N
    have hZ1 : 1 ≤ Z := by rw [hZ]; exact (one_le_inv₀ hrN).2 (pow_le_one₀ hrp.le hrle)
    have hZ2 : Z ≤ (r₁ ^ N)⁻¹ * (1 + ‖c‖) ^ (q * N) := by
      have e : Z = (r₁ ^ N)⁻¹ * ang c ^ (q * N) := by
        rw [hZ, hr, div_pow, ← pow_mul, inv_div, div_eq_mul_inv, mul_comm]
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0.le a3 _) (by positivity)
    have hSB : |∑ i ∈ Finset.range N, ε ^ i * coef i (g c)| ≤ N * (B * Z) := by
      calc _ ≤ ∑ i ∈ Finset.range N, |ε ^ i * coef i (g c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range N, B * Z := by
            refine Finset.sum_le_sum fun i hi' => ?_
            have hiN := Finset.mem_range.1 hi'
            rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le i)]
            have t1 : |coef i (g c)| ≤ B * Z := by
              refine (hc1 i).trans ?_
              rw [div_eq_mul_inv, hZ]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ hrN (pow_le_pow_of_le_one hrp.le hrle hiN.le)) hB0
            calc ε ^ i * |coef i (g c)| ≤ 1 * (B * Z) := mul_le_mul (pow_le_one₀ hε.le hε1) t1 (abs_nonneg _) zero_le_one
              _ = B * Z := one_mul _
        _ = N * (B * Z) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = C₂ * (1 + ‖c‖) ^ m * E * Z * ε ^ N := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have hZ0 : 0 ≤ Z := by linarith only [hZ1]
    have key : |h c - ∑ i ∈ Finset.range N, ε ^ i * coef i (g c)| ≤ (CJ + 1 + N) * Y := by
      by_cases hcR : ‖c‖ ≤ δ * ε ^ (-b)
      · have e := hin c hcR
        have hgB : |g c ε| ≤ B := by rw [← e, hB]; exact hh c
        have t := hc2 ε hε.le hgB
        rw [e]
        refine t.trans ?_
        have t2 : CJ * B * (ε / r) ^ N = CJ * (B * Z * ε ^ N) := by
          rw [div_pow, div_eq_mul_inv, hZ]; ring
        have t3 : B * Z * ε ^ N ≤ Y := by
          rw [hY]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBE hZ0) hεN
        have t4 : CJ * (B * Z * ε ^ N) ≤ CJ * Y := mul_le_mul_of_nonneg_left t3 (by linarith only [hCJ])
        have t5 : 0 ≤ N * Y := mul_nonneg hN0 hY0
        rw [t2]; linarith only [t4, t5, hY0]
      · have t1 := hout ε hε hεε ‖c‖ (not_le.1 hcR)
        rw [← hEe] at t1
        have t2 : B ≤ C₂ * (1 + ‖c‖) ^ m * E * ε ^ N := by
          rw [hB, ← mul_assoc]
          calc _ ≤ C₂ * (1 + ‖c‖) ^ m * (ε ^ N * E) := mul_le_mul_of_nonneg_left t1 hP0
            _ = _ := by ring
        have t3 : B * Z ≤ Y := by
          calc B * Z ≤ C₂ * (1 + ‖c‖) ^ m * E * ε ^ N * Z := mul_le_mul_of_nonneg_right t2 hZ0
            _ = Y := by rw [hY]; ring
        have t4 : B ≤ B * Z := le_mul_of_one_le_right hB0 hZ1
        have t5 : |h c| ≤ B := by rw [hB]; exact hh c
        have t6 : N * (B * Z) ≤ N * Y := mul_le_mul_of_nonneg_left t3 hN0
        have t7 : 0 ≤ CJ * Y := mul_nonneg (by linarith only [hCJ]) hY0
        have t8 := norm_sub_le (h c) (∑ i ∈ Finset.range N, ε ^ i * coef i (g c))
        simp only [Real.norm_eq_abs] at t8
        refine t8.trans ?_
        linarith only [t3, t4, t5, t6, t7, hSB]
    have e1 : wt l c * h c - ∑ i ∈ Finset.range N, wt l c * (ε ^ i * coef i (g c)) =
        wt l c * (h c - ∑ i ∈ Finset.range N, ε ^ i * coef i (g c)) := by rw [mul_sub, Finset.mul_sum]
    rw [e1, Real.norm_eq_abs, abs_mul]
    have hk0 : 0 ≤ CJ + 1 + N := by linarith only [hCJ, hN0]
    have hY2 : Y ≤ C₂ * (1 + ‖c‖) ^ m * E * ((r₁ ^ N)⁻¹ * (1 + ‖c‖) ^ (q * N)) * ε ^ N := by
      rw [hY]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ2 (by positivity)) hεN
    calc |wt l c| * _ ≤ (1 + ‖c‖) * ((CJ + 1 + N) * Y) := mul_le_mul (sm_wt l c) key (abs_nonneg _) (by linarith only [hn])
      _ ≤ (1 + ‖c‖) * ((CJ + 1 + N) * (C₂ * (1 + ‖c‖) ^ m * E * ((r₁ ^ N)⁻¹ * (1 + ‖c‖) ^ (q * N)) * ε ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2 hk0) (by linarith only [hn])
      _ = _ := by rw [hD₀, ← hEe, pow_add, pow_add]; ring
  have hfin := norm_integral_le_of_norm_le (hG.const_mul (D₀ * ε ^ N)) (Eventually.of_forall hpt)
  rw [integral_const_mul, ← hJe, ← hsub, Real.norm_eq_abs] at hfin
  refine hfin.trans ?_
  have : D₀ * ε ^ N * J = D₀ * J * ε ^ N := by ring
  rw [this]; linarith only [hεN]

/-! ### The Maxwellian part -/

/-- The same fields without `ψ⁰`. -/
private noncomputable def smZ (F : Approx) : Approx := { F with ψ₀ := fun _ _ _ => 0 }

private lemma smZ_gas (F : Approx) (t y : ℝ) (c : Vec3) : (smZ F).gas t y c = F.maxw t y c := by
  have h : (smZ F).gas t y c = F.maxw t y c * Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) * 0) := rfl
  rw [h, mul_zero, Real.exp_zero, mul_one]

private lemma smZ_pre {kk : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre kk T ε U F) : IsPre kk T ε U (smZ F) where
  smooth_τ := hF.smooth_τ
  smooth_u := hF.smooth_u
  smooth_θ := hF.smooth_θ
  mass := hF.mass
  box_τ := hF.box_τ
  box_u := hF.box_u
  box_θ := hF.box_θ
  near := hF.near
  first_τ := hF.first_τ
  first_u := hF.first_u
  first_θ := hF.first_θ
  second := hF.second
  left := hF.left
  right := hF.right
  good := hF.good
  hbq := hF.hbq
  T_pos := hF.T_pos
  ε_pos := hF.ε_pos
  ε_le := hF.ε_le
  radius := hF.radius
  ψ_near := fun t ht y => Eventually.of_forall fun p c => by
    have hK := hF.good.one_le_K
    have hε := hF.ε_pos
    have ha : 0 < ang c := by linarith only [(sm_ang c).1]
    have hK0 : 0 < kk.K := by linarith only [hK]
    have e1 : fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) c = 0 := by simp
    have e2 : ∀ x : ℝ, deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := fun x => by simp
    have b1 : 0 ≤ kk.K * ε * ang c ^ kk.q := by positivity
    have b2 : 0 ≤ kk.K * ε ^ 2 * ang c ^ kk.q := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ContDiffAt ℝ 1 (fun _ : (ℝ × ℝ) × Vec3 => (0 : ℝ)) (p, c)
      exact contDiffAt_const
    · show |(0 : ℝ)| + ‖fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) c‖ ≤ kk.K * ε * ang c ^ kk.q
      rw [e1, norm_zero, abs_zero, add_zero]; exact b1
    · show |deriv (fun _ : ℝ => (0 : ℝ)) p.1| ≤ kk.K * ε ^ 2 * ang c ^ kk.q
      rw [e2, abs_zero]; exact b2
    · show |deriv (fun _ : ℝ => (0 : ℝ)) p.2| ≤ kk.K * ε ^ 2 * ang c ^ kk.q
      rw [e2, abs_zero]; exact b2
  ψ_far := fun _ _ _ _ _ => rfl

/-- The density and the mean velocity of the Maxwellian. -/
private lemma sm_maxw_mom {ρ θ : ℝ} (hθ : 0 < θ) (j : Option (Fin 3)) :
    (∫ c, wt j c * maxwellian ρ 0 θ c) - (if j = none then ρ else 0) = 0 := by
  cases j with
  | none =>
    have e : (fun c => wt none c * maxwellian ρ 0 θ c) = fun c => ρ * maxwellian 1 0 θ c := by
      funext c
      have h : wt none c = 1 := rfl
      rw [h, sm_maxw hθ, sm_maxw hθ]; ring
    rw [if_pos rfl, e, integral_const_mul, gauss_mass hθ, mul_one, sub_self]
  | some i =>
    rw [if_neg (Option.some_ne_none i), sub_zero]
    have h1 := integral_neg_eq_self (fun c : Vec3 => wt (some i) c * maxwellian ρ 0 θ c) volume
    have e : (fun c : Vec3 => wt (some i) (-c) * maxwellian ρ 0 θ (-c)) = fun c => -(wt (some i) c * maxwellian ρ 0 θ c) := by
      funext c
      have h : wt (some i) (-c) = -wt (some i) c := by
        first
          | rfl
          | (change (-c) i = -(c i); simp)
      rw [h, sm_maxw hθ, sm_maxw hθ, norm_neg]; ring
    rw [e, integral_neg] at h1
    linarith only [h1]

private lemma smZ_defect {F : Approx} {t y : ℝ} (hθ : 0 < F.θ t y) (j : Option (Fin 3)) : (smZ F).defect j t y = 0 := by
  have h : (smZ F).defect j t y = (∫ c, wt j c * (smZ F).gas t y c) - (if j = none then F.ρ t y else 0) := rfl
  have e : (fun c => wt j c * (smZ F).gas t y c) = fun c => wt j c * maxwellian (F.ρ t y) 0 (F.θ t y) c := by
    funext c
    rw [smZ_gas]; rfl
  rw [h, e]
  exact sm_maxw_mom hθ j

/-- For velocities below the cut-off `F - M` is given by the formula. -/
private lemma sm_diff {F : Approx} (hR : 0 < F.Rs) {t y : ℝ} (hτ : 0 < F.τ t y) (hθ : 0 < F.θ t y) {c : Vec3} (hc : ‖c‖ ≤ F.Rs) :
    F.gas t y c - (smZ F).gas t y c = smRG (‖c‖ ^ 2) (F.τ t y) (F.θ t y) (F.ψ₀ t y c) := by
  have h1 : Real.smoothTransition (2 - ‖c‖ / F.Rs) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have := (div_le_one hR).2 hc
    linarith only [this]
  have h2 : F.gas t y c = maxwellian (F.τ t y)⁻¹ 0 (F.θ t y) c * Real.exp (F.ψ₀ t y c) := by
    have h : F.gas t y c = maxwellian (F.τ t y)⁻¹ 0 (F.θ t y) c *
        Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c) := rfl
    rw [h, h1, one_mul]
  have h3 : (smZ F).gas t y c = maxwellian (F.τ t y)⁻¹ 0 (F.θ t y) c := smZ_gas F t y c
  rw [h2, h3, ← sm_maxw_eq hτ hθ]; ring

/-! ### The rates of `F` -/

/-- The bounds for `F` and its rates, and the integrals of the rates. -/
private lemma sm_rates {C β : ℝ} (hC : 1 ≤ C) (hβ : 0 < β) {kk : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre kk T ε U F)
    {t y : ℝ} (h : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (p, c) ∧ 0 < F.gas p.1 p.2 c ∧ |F.ψ p.1 p.2 c| ≤ C ∧
        F.gas p.1 p.2 c ≤ C * Real.exp (-(β * ‖c‖ ^ 2)) ∧ C⁻¹ * F.maxw p.1 p.2 c ≤ F.gas p.1 p.2 c ∧ F.gas p.1 p.2 c ≤ C * F.maxw p.1 p.2 c ∧
        |deriv (fun s => F.gas s p.2 c) p.1| ≤ C * ε * ang c ^ (kk.q + 2) * F.gas p.1 p.2 c ∧
        |deriv (fun z => F.gas p.1 z c) p.2| ≤ C * ε * ang c ^ (kk.q + 2) * F.gas p.1 p.2 c) :
    (∀ c, |F.gas t y c| ≤ C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2)))) ∧
    (∀ c, DifferentiableAt ℝ (fun s => F.gas s y c) t ∧ DifferentiableAt ℝ (fun z => F.gas t z c) y) ∧
    (∀ c, |deriv (fun s => F.gas s y c) t| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2))))) ∧
    (∀ c, |deriv (fun z => F.gas t z c) y| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2))))) ∧
    ∀ j, Integrable (fun c => wt j c * deriv (fun s => F.gas s y c) t) ∧ Integrable (fun c => wt j c * deriv (fun z => F.gas t z c) y) := by
  have hε := hF.ε_pos
  have hC0 : 0 < C := by linarith only [hC]
  have h0 := h.self_of_nhds
  have hang : ∀ c : Vec3, ang c ^ (kk.q + 2) ≤ (1 + ‖c‖) ^ (kk.q + 2) := fun c =>
    pow_le_pow_left₀ (by linarith only [(sm_ang c).1]) (sm_ang c).2.2 _
  have hR : ∀ (c : Vec3) (d : ℝ), |d| ≤ C * ε * ang c ^ (kk.q + 2) * F.gas t y c →
      |d| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2)))) := by
    intro c d hd
    have hn := norm_nonneg c
    have ha : 0 < ang c := by linarith only [(sm_ang c).1]
    refine hd.trans ?_
    calc C * ε * ang c ^ (kk.q + 2) * F.gas t y c
        ≤ C * ε * (1 + ‖c‖) ^ (kk.q + 2) * (C * Real.exp (-(β * ‖c‖ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hang c) (by positivity)) (h0 c).2.2.2.1 (h0 c).2.1.le (by positivity)
      _ = _ := by ring
  have hpar : ∀ c, HasDerivAt (fun s => F.gas s y c) (deriv (fun s => F.gas s y c) t) t ∧
      HasDerivAt (fun z => F.gas t z c) (deriv (fun z => F.gas t z c) y) y := fun c => by
    have := sm_partial (h0 c).1
    exact ⟨this.1.differentiableAt.hasDerivAt, this.2.differentiableAt.hasDerivAt⟩
  have hmeas : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), Measurable (F.gas p.1 p.2) := by
    filter_upwards [h] with p hp
    have : Continuous (F.gas p.1 p.2) := continuous_iff_continuousAt.2 fun c =>
      ContinuousAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (f := fun c : Vec3 => (p, c)) (hp c).1.continuousAt
        (Continuous.prodMk_right p).continuousAt
    exact this.measurable
  have hm1 : ∀ᶠ s in 𝓝 t, Measurable (F.gas s y) := by
    have hl : Tendsto (fun s : ℝ => (s, y)) (𝓝 t) (𝓝 (t, y)) := (Continuous.prodMk_left y).tendsto t
    exact hl.eventually hmeas
  have hm2 : ∀ᶠ z in 𝓝 y, Measurable (F.gas t z) := by
    have hl : Tendsto (fun z : ℝ => (t, z)) (𝓝 y) (𝓝 (t, y)) := (Continuous.prodMk_right t).tendsto y
    exact hl.eventually hmeas
  have b1 : ∀ c, |deriv (fun s => F.gas s y c) t| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2)))) :=
    fun c => hR c _ (h0 c).2.2.2.2.2.2.1
  have b2 : ∀ c, |deriv (fun z => F.gas t z c) y| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2)))) :=
    fun c => hR c _ (h0 c).2.2.2.2.2.2.2
  have hI : ∀ (j : Option (Fin 3)) (d : Vec3 → ℝ), Measurable d →
      (∀ c, |d c| ≤ ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2))))) → Integrable (fun c => wt j c * d c) := by
    intro j d hd hb
    refine (sm_int_poly (kk.q + 2 + 1) hβ (ε * C ^ 2)).mono' (((sm_wt_cont j).measurable.mul hd).aestronglyMeasurable)
      (Eventually.of_forall fun c => ?_)
    have hn := norm_nonneg c
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (1 + ‖c‖) * (ε * (C ^ 2 * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2))))) :=
          mul_le_mul (sm_wt j c) (hb c) (abs_nonneg _) (by linarith only [hn])
      _ = _ := by rw [pow_succ (1 + ‖c‖) (kk.q + 2)]; ring
  refine ⟨fun c => ?_, fun c => ⟨(hpar c).1.differentiableAt, (hpar c).2.differentiableAt⟩, b1, b2, fun j =>
    ⟨hI j _ (sm_meas_deriv hm1 fun c => (hpar c).1) b1, hI j _ (sm_meas_deriv hm2 fun c => (hpar c).2) b2⟩⟩
  have hn := norm_nonneg c
  rw [abs_of_pos (h0 c).2.1]
  have p1 : 1 ≤ (1 + ‖c‖) ^ (kk.q + 2) := one_le_pow₀ (by linarith only [hn])
  have hE := Real.exp_pos (-(β * ‖c‖ ^ 2))
  calc F.gas t y c ≤ C * Real.exp (-(β * ‖c‖ ^ 2)) := (h0 c).2.2.2.1
    _ = C * 1 * (1 * Real.exp (-(β * ‖c‖ ^ 2))) := by ring
    _ ≤ C * C * ((1 + ‖c‖) ^ (kk.q + 2) * Real.exp (-(β * ‖c‖ ^ 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC hC0.le) (mul_le_mul_of_nonneg_right p1 hE.le) (by positivity) (by positivity)
    _ = _ := by ring

/-! ### The coefficients on the strip -/

/-- A field is bounded with its first derivatives, if it is zero for large `|y|`. -/
private lemma sm_bdd_one {T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ} (hs : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry f) (t, y))
    (h0 : ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → f t y = 0) : ∃ A ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y,
      |f t y| ≤ A ∧ |deriv (fun s => f s y) t| ≤ A ∧ |deriv (f t) y| ≤ A := by
  have hp := fun (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) =>
    mix_partials (k := f) (t := t) (y := y) (n := 1) ((hs t ht y).of_le (by first | norm_num | exact le_rfl | simp))
  obtain ⟨A₁, h1, b1⟩ := mix_bounded (fun t ht y => (hs t ht y).continuousAt) h0
  obtain ⟨A₂, h2, b2⟩ := mix_bounded (T := T) (L := L) (k := fun t y => deriv (fun s => f s y) t)
    (fun t ht y => (hp t ht y).1.continuousAt) (fun t ht y hy => by
      have hd : DifferentiableAt ℝ (fun s => f s y) t := (mix_sections (((hs t ht y).of_le one_le_two).differentiableAt one_ne_zero)).1
      exact mix_time_unique (k := fun _ => 0) hT ht hd (fun r hr => h0 r hr y hy) (hasDerivWithinAt_const _ _ _))
  obtain ⟨A₃, h3, b3⟩ := mix_bounded (T := T) (L := |L| + 1) (k := fun t y => deriv (f t) y)
    (fun t ht y => (hp t ht y).2.continuousAt) (fun t ht y hy => by
      have hlt : L < |y| := by linarith only [hy, le_abs_self L]
      have he : f t =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt hlt] with z hz
        exact h0 t ht z hz.le
      show deriv (f t) y = 0
      rw [he.deriv_eq]; simp)
  refine ⟨A₁ + A₂ + A₃, by linarith only [h1, h2, h3], fun t ht y => ⟨?_, ?_, ?_⟩⟩
  · linarith only [b1 t ht y, h2, h3]
  · linarith only [b2 t ht y, h1, h3]
  · linarith only [b3 t ht y, h1, h2]

private lemma sm_bdd {T L : ℝ} (hT : 0 < T) (k : ℕ) {f : ℕ → ℝ → ℝ → ℝ}
    (hs : ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry (f j)) (t, y))
    (h0 : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → f j t y = 0) : ∃ A ≥ (1 : ℝ), ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y,
      |f j t y| ≤ A ∧ |deriv (fun s => f j s y) t| ≤ A ∧ |deriv (f j t) y| ≤ A := by
  have h : ∀ j, ∃ A ≥ (1 : ℝ), 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y,
      |f j t y| ≤ A ∧ |deriv (fun s => f j s y) t| ≤ A ∧ |deriv (f j t) y| ≤ A := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ k
    · obtain ⟨A, hA, hb⟩ := sm_bdd_one hT (hs j hj.2) (h0 j hj.1 hj.2)
      exact ⟨A, hA, fun _ _ => hb⟩
    · exact ⟨1, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose A hA hb using h
  have hA0 : ∀ i ∈ Finset.range (k + 1), 0 ≤ A i := fun i _ => by linarith only [hA i]
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), A i, by linarith only [Finset.sum_nonneg hA0], fun j h1 h2 t ht y => ?_⟩
  have hle : A j ≤ ∑ i ∈ Finset.range (k + 1), A i :=
    Finset.single_le_sum hA0 (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
  obtain ⟨c1, c2, c3⟩ := hb j h1 h2 t ht y
  exact ⟨by linarith only [c1, hle], by linarith only [c2, hle], by linarith only [c3, hle]⟩

private lemma sm_scale {g : ℝ → ℝ} {g' ε t : ℝ} (h : HasDerivAt g g' (ε * t)) : HasDerivAt (fun s => g (ε * s)) (ε * g') t := by
  have h1 : HasDerivAt (fun s : ℝ => ε * s) (ε * 1) t := (hasDerivAt_id' t).const_mul ε
  exact (HasDerivAt.comp (h₂ := g) (h := fun s : ℝ => ε * s) t h h1).congr_deriv (by ring)

/-- The coefficient of the order zero is near the field of `F`. -/
private lemma sm_zero {k : ℕ} {K A ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : k * A * ε ≤ K⁻¹ / 4)
    {f ft fy : ℕ → ℝ} (h : ∀ j, 1 ≤ j → j ≤ k → |f j| ≤ A ∧ |ft j| ≤ A ∧ |fy j| ≤ A) (h1 : K⁻¹ ≤ smPT k f ε ∧ smPT k f ε ≤ K)
    (h2 : |ε * smPT k ft ε| ≤ K * ε) (h3 : |ε * smPT k fy ε| ≤ K * ε) :
    3 / 4 * K⁻¹ ≤ f 0 ∧ |f 0| ≤ 2 * K ∧ |ft 0| ≤ 2 * K ∧ |fy 0| ≤ 2 * K := by
  have hK0 : 0 < K := by linarith only [hK]
  have hi0 : 0 < K⁻¹ := inv_pos.2 hK0
  have hi : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have t1 := abs_le.1 (sm_tailR hε.le hε1 fun j a b => (h j a b).1)
  have t2 := abs_le.1 (sm_tailR hε.le hε1 fun j a b => (h j a b).2.1)
  have t3 := abs_le.1 (sm_tailR hε.le hε1 fun j a b => (h j a b).2.2)
  have un : ∀ x : ℝ, |ε * x| ≤ K * ε → |x| ≤ K := fun x hx => by
    rw [abs_mul, abs_of_pos hε, mul_comm] at hx
    exact le_of_mul_le_mul_right hx hε
  have u2 := abs_le.1 (un _ h2)
  have u3 := abs_le.1 (un _ h3)
  refine ⟨by linarith only [t1.2, h1.1, hsm], abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [t1.2, h1.1, hsm, hK, hi0]
  · linarith only [t1.1, h1.2, hsm, hK, hi]
  · linarith only [t2.2, u2.1, hsm, hK, hi]
  · linarith only [t2.1, u2.2, hsm, hK, hi]
  · linarith only [t3.2, u3.1, hsm, hK, hi]
  · linarith only [t3.1, u3.2, hsm, hK, hi]

/-- The bounds in a neighbourhood of a point. -/
private lemma sm_fld {f : ℝ → ℝ → ℝ} {t y M A : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) (hMA : M < A)
    (hb : |f t y| ≤ M ∧ |deriv (fun s => f s y) t| ≤ M ∧ |deriv (f t) y| ≤ M) :
    ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ContDiffAt ℝ 2 (Function.uncurry f) p ∧ |f p.1 p.2| ≤ A ∧ |deriv (fun s => f s p.2) p.1| ≤ A ∧
      |deriv (f p.1) p.2| ≤ A := by
  obtain ⟨d1, d2⟩ := mix_partials (k := f) (t := t) (y := y) (n := 1) (h.of_le (by first | norm_num | exact le_rfl | simp))
  have c1' : ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => f s p.2) p.1) (t, y) := d1.continuousAt
  have c2' : ContinuousAt (fun p : ℝ × ℝ => deriv (f p.1) p.2) (t, y) := d2.continuousAt
  have c0' : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (t, y) := h.continuousAt
  have c0 : Tendsto (fun p : ℝ × ℝ => |f p.1 p.2|) (𝓝 (t, y)) (𝓝 |f t y|) := (continuous_abs.continuousAt.comp c0').tendsto
  have c1 : Tendsto (fun p : ℝ × ℝ => |deriv (fun s => f s p.2) p.1|) (𝓝 (t, y)) (𝓝 |deriv (fun s => f s y) t|) :=
    (continuous_abs.continuousAt.comp c1').tendsto
  have c2 : Tendsto (fun p : ℝ × ℝ => |deriv (f p.1) p.2|) (𝓝 (t, y)) (𝓝 |deriv (f t) y|) :=
    (continuous_abs.continuousAt.comp c2').tendsto
  filter_upwards [h.eventually (by simp), c0.eventually_lt_const (lt_of_le_of_lt hb.1 hMA),
    c1.eventually_lt_const (lt_of_le_of_lt hb.2.1 hMA), c2.eventually_lt_const (lt_of_le_of_lt hb.2.2 hMA)] with p p0 p1 p2 p3
  exact ⟨p0, p1.le, p2.le, p3.le⟩

/-- The point `p` has the bounds for all coefficients. -/
private def smGood (X : Series) (k q : ℕ) (μ A : ℝ) (p : ℝ × ℝ) : Prop :=
  2 * μ ≤ X.τ 0 p.1 p.2 ∧ 2 * μ ≤ X.θ 0 p.1 p.2 ∧
  (∀ j ≤ k, (ContDiffAt ℝ 2 (Function.uncurry (X.τ j)) p ∧ |X.τ j p.1 p.2| ≤ A ∧ |deriv (fun s => X.τ j s p.2) p.1| ≤ A ∧
      |deriv (X.τ j p.1) p.2| ≤ A) ∧
    (ContDiffAt ℝ 2 (Function.uncurry (X.θ j)) p ∧ |X.θ j p.1 p.2| ≤ A ∧ |deriv (fun s => X.θ j s p.2) p.1| ≤ A ∧
      |deriv (X.θ j p.1) p.2| ≤ A)) ∧
  ∀ j ≤ k, ∀ c : Vec3, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (p, c) ∧
    |X.ψ (j + 1) p.1 p.2 c| ≤ A * ang c ^ q ∧ |deriv (fun s => X.ψ (j + 1) s p.2 c) p.1| ≤ A * ang c ^ q ∧
      |deriv (fun z => X.ψ (j + 1) p.1 z c) p.2| ≤ A * ang c ^ q

private lemma sm_cont1 {f : ℝ → ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) p) :
    (DifferentiableAt ℝ (fun s => f s p.2) p.1 ∧ DifferentiableAt ℝ (f p.1) p.2) ∧
      ContinuousAt (fun s => deriv (fun r => f r p.2) s) p.1 ∧ ContinuousAt (fun z => deriv (f p.1) z) p.2 := by
  obtain ⟨d1, d2⟩ := mix_partials (k := f) (t := p.1) (y := p.2) (n := 1) (h.of_le (by first | norm_num | exact le_rfl | simp))
  refine ⟨mix_sections (k := f) (t := p.1) (y := p.2) ((h.of_le one_le_two).differentiableAt one_ne_zero), ?_, ?_⟩
  · exact ContinuousAt.comp (g := fun z : ℝ × ℝ => deriv (fun r => f r z.2) z.1) (f := fun s : ℝ => (s, p.2)) (x := p.1)
      d1.continuousAt (Continuous.prodMk_left p.2).continuousAt
  · exact ContinuousAt.comp (g := fun z : ℝ × ℝ => deriv (f z.1) z.2) (f := fun s : ℝ => (p.1, s)) (x := p.2)
      d2.continuousAt (Continuous.prodMk_right p.1).continuousAt

private lemma sm_contc {G : (ℝ × ℝ) × Vec3 → ℝ} {p : ℝ × ℝ} {c : Vec3} (h : ContDiffAt ℝ 1 G (p, c)) (a : (ℝ × ℝ) × Vec3) :
    ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ G (z, c) a) p := by
  have h1 : ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ G (z, c)) p :=
    ContinuousAt.comp (g := fderiv ℝ G) (f := fun z : ℝ × ℝ => (z, c)) (h.continuousAt_fderiv one_ne_zero)
      (Continuous.prodMk_left c).continuousAt
  exact h1.clm_apply continuousAt_const

private lemma sm_famT {X : Series} {k q : ℕ} {μ A : ℝ} {u : Set (ℝ × ℝ)} (hu : ∀ p ∈ u, smGood X k q μ A p) (y : ℝ) :
    SmFam k q μ A {s | (s, y) ∈ u} (fun j s => X.τ j s y) (fun j s => X.θ j s y) (fun j s => deriv (fun r => X.τ j r y) s)
      (fun j s => deriv (fun r => X.θ j r y) s) (fun j s c => X.ψ (j + 1) s y c) (fun j s c => deriv (fun r => X.ψ (j + 1) r y c) s) where
  ok := fun s hs c => by
    obtain ⟨g1, g2, g3, g4⟩ := hu (s, y) hs
    exact ⟨g1, g2, fun j hj => ⟨(g3 j hj).1.2.1, (g3 j hj).2.2.1, (g3 j hj).1.2.2.1, (g3 j hj).2.2.2.1⟩,
      fun j hj => ⟨(g4 j hj c).2.1, (g4 j hj c).2.2.1⟩⟩
  dτ := fun s hs j hj => (sm_cont1 ((hu (s, y) hs).2.2.1 j hj).1.1).1.1.hasDerivAt
  dθ := fun s hs j hj => (sm_cont1 ((hu (s, y) hs).2.2.1 j hj).2.1).1.1.hasDerivAt
  dψ := fun s hs j hj c => (sm_partial ((hu (s, y) hs).2.2.2 j hj c).1).1.differentiableAt.hasDerivAt
  cτ := fun j hj s hs => (sm_cont1 ((hu (s, y) hs).2.2.1 j hj).1.1).2.1.continuousWithinAt
  cθ := fun j hj s hs => (sm_cont1 ((hu (s, y) hs).2.2.1 j hj).2.1).2.1.continuousWithinAt
  cψ := fun j hj c s hs => by
    have e : ∀ x ∈ {s | (s, y) ∈ u}, deriv (fun r => X.ψ (j + 1) r y c) x =
        fderiv ℝ (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((x, y), c) ((1, 0), 0) := fun x hx =>
      (sm_partial ((hu (x, y) hx).2.2.2 j hj c).1).1.deriv
    refine ContinuousWithinAt.congr ?_ e (e s hs)
    exact (ContinuousAt.comp (f := fun x : ℝ => (x, y)) (x := s) (sm_contc ((hu (s, y) hs).2.2.2 j hj c).1 ((1, 0), 0))
      (Continuous.prodMk_left y).continuousAt).continuousWithinAt
  mψ := fun s hs j hj => continuous_iff_continuousAt.2 fun c =>
    ContinuousAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (f := fun c : Vec3 => ((s, y), c))
      ((hu (s, y) hs).2.2.2 j hj c).1.continuousAt (Continuous.prodMk_right (s, y)).continuousAt

private lemma sm_famY {X : Series} {k q : ℕ} {μ A : ℝ} {u : Set (ℝ × ℝ)} (hu : ∀ p ∈ u, smGood X k q μ A p) (t : ℝ) :
    SmFam k q μ A {z | (t, z) ∈ u} (fun j z => X.τ j t z) (fun j z => X.θ j t z) (fun j z => deriv (X.τ j t) z)
      (fun j z => deriv (X.θ j t) z) (fun j z c => X.ψ (j + 1) t z c) (fun j z c => deriv (fun r => X.ψ (j + 1) t r c) z) where
  ok := fun s hs c => by
    obtain ⟨g1, g2, g3, g4⟩ := hu (t, s) hs
    exact ⟨g1, g2, fun j hj => ⟨(g3 j hj).1.2.1, (g3 j hj).2.2.1, (g3 j hj).1.2.2.2, (g3 j hj).2.2.2.2⟩,
      fun j hj => ⟨(g4 j hj c).2.1, (g4 j hj c).2.2.2⟩⟩
  dτ := fun s hs j hj => (sm_cont1 ((hu (t, s) hs).2.2.1 j hj).1.1).1.2.hasDerivAt
  dθ := fun s hs j hj => (sm_cont1 ((hu (t, s) hs).2.2.1 j hj).2.1).1.2.hasDerivAt
  dψ := fun s hs j hj c => (sm_partial ((hu (t, s) hs).2.2.2 j hj c).1).2.differentiableAt.hasDerivAt
  cτ := fun j hj s hs => (sm_cont1 ((hu (t, s) hs).2.2.1 j hj).1.1).2.2.continuousWithinAt
  cθ := fun j hj s hs => (sm_cont1 ((hu (t, s) hs).2.2.1 j hj).2.1).2.2.continuousWithinAt
  cψ := fun j hj c s hs => by
    have e : ∀ x ∈ {z | (t, z) ∈ u}, deriv (fun r => X.ψ (j + 1) t r c) x =
        fderiv ℝ (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((t, x), c) ((0, 1), 0) := fun x hx =>
      (sm_partial ((hu (t, x) hx).2.2.2 j hj c).1).2.deriv
    refine ContinuousWithinAt.congr ?_ e (e s hs)
    exact (ContinuousAt.comp (f := fun x : ℝ => (t, x)) (x := s) (sm_contc ((hu (t, s) hs).2.2.2 j hj c).1 ((0, 1), 0))
      (Continuous.prodMk_right t).continuousAt).continuousWithinAt
  mψ := fun s hs j hj => continuous_iff_continuousAt.2 fun c =>
    ContinuousAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (f := fun c : Vec3 => ((t, s), c))
      ((hu (t, s) hs).2.2.2 j hj c).1.continuousAt (Continuous.prodMk_right (t, s)).continuousAt

/-- `F - M` in the form of the series. -/
private noncomputable def smX (X : Series) (k : ℕ) (t y : ℝ) (c : Vec3) (e : ℝ) : ℝ :=
  smg k (fun j s => X.τ j s y) (fun j s => X.θ j s y) (fun j s c => X.ψ (j + 1) s y c) t c e

private lemma sm_smPT_zero (k : ℕ) (τ : ℕ → ℝ) : smPT k τ 0 = τ 0 := by
  unfold smPT
  rw [Finset.sum_range_succ', pow_zero, one_mul]
  have : ∑ j ∈ Finset.range k, (0 : ℝ) ^ (j + 1) * τ (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), zero_mul]
  rw [this, zero_add]

private lemma sm_smPT_near (k : ℕ) (τ : ℕ → ℝ) (h : 0 < τ 0) : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < smPT k τ e := by
  have hc : Continuous (smPT k τ) := by
    have : Continuous fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j * τ j :=
      continuous_finsetSum _ fun j _ => (continuous_pow j).mul continuous_const
    exact this
  exact (hc.tendsto 0).eventually_const_lt (by rw [sm_smPT_zero]; exact h)

private lemma sm_coef_X {X : Series} {k : ℕ} {t y : ℝ} (h1 : 0 < X.τ 0 t y) (h2 : 0 < X.θ 0 t y) (c : Vec3) (i : ℕ) :
    coef i (smX X k t y c) = coef i (fun e => X.pert k e t y c) := by
  have he : smX X k t y c =ᶠ[𝓝 0] fun e => X.pert k e t y c := by
    filter_upwards [sm_smPT_near k (fun j => X.τ j t y) h1, sm_smPT_near k (fun j => X.θ j t y) h2] with e e1 e2
    exact (sm_maxw_eq (T := smPT k (fun j => X.τ j t y) e) (Θ := smPT k (fun j => X.θ j t y) e) e1 e2
      (smPP k (fun j => X.ψ (j + 1) t y c) e) c).symm
  unfold coef
  rw [he.iteratedDeriv_eq i]

/-- The conditions on the fields at every order below `k + 2`. -/
private lemma sm_fields {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) {t y : ℝ} (ht : t ∈ Icc 0 T)
    (h1 : 0 < X.τ 0 t y) (h2 : 0 < X.θ 0 t y) (l : Option (Fin 3)) {i : ℕ} (hi : i < k + 2) :
    ∫ c, wt l c * coef i (smX X k t y c) = 0 := by
  have e : (fun c => wt l c * coef i (smX X k t y c)) = fun c => wt l c * coef i (fun e => X.pert k e t y c) := by
    funext c
    rw [sm_coef_X h1 h2]
  rw [e]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    have e2 : (fun c => wt l c * coef 0 (fun e => X.pert k e t y c)) = fun _ => 0 := by
      funext c
      have h3 : smPP k (fun j => X.ψ (j + 1) t y c) 0 = 0 := by
        unfold smPP
        exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), zero_mul]
      have h4 : X.pert k 0 t y c = maxwellian (X.τs k 0 t y)⁻¹ 0 (X.θs k 0 t y) c *
          (Real.exp (smPP k (fun j => X.ψ (j + 1) t y c) 0) - 1) := rfl
      have h5 : coef 0 (fun e => X.pert k e t y c) = 0 := by
        unfold coef
        rw [iteratedDeriv_zero]
        show X.pert k 0 t y c / _ = 0
        rw [h4, h3, Real.exp_zero, sub_self, mul_zero, zero_div]
      rw [h5, mul_zero]
    rw [e2, integral_zero]
  · exact (hX.fields i h0 (by omega) t ht y).1 l

/-! ### The final step -/

/-- The rate of `F - M` along a line, below the cut-off. -/
private lemma sm_line_rate {k q : ℕ} {μ A : ℝ} {I : Set ℝ} {τ θ τ' θ' : ℕ → ℝ → ℝ} {ψ ψ' : ℕ → ℝ → Vec3 → ℝ}
    (hF : SmFam k q μ A I τ θ τ' θ' ψ ψ') {ε x R : ℝ} (hx : ε * x ∈ I) (hε : 0 < ε) {P P₀ : ℝ → Vec3 → ℝ}
    (hP : ∀ᶠ s in 𝓝 x, ∀ c, ‖c‖ ≤ R → P s c - P₀ s c = smg k τ θ ψ (ε * s) c ε)
    (h1 : 0 < smPT k (fun j => τ j (ε * x)) ε) (h2 : 0 < smPT k (fun j => θ j (ε * x)) ε)
    (d1 : ∀ c, DifferentiableAt ℝ (fun s => P s c) x) (d2 : ∀ c, DifferentiableAt ℝ (fun s => P₀ s c) x) (c : Vec3) (hc : ‖c‖ ≤ R) :
    ε⁻¹ * (deriv (fun s => P s c) x - deriv (fun s => P₀ s c) x) = smd k τ θ τ' θ' ψ ψ' (ε * x) c ε := by
  have a1 : HasDerivAt (fun s => smg k τ θ ψ s c ε) (smd k τ θ τ' θ' ψ ψ' (ε * x) c ε) (ε * x) :=
    sm_dRG (‖c‖ ^ 2) (sm_dPT (fun j hj => hF.dτ _ hx j hj) ε) (sm_dPT (fun j hj => hF.dθ _ hx j hj) ε)
      (sm_dPP (ψ := fun j y => ψ j y c) (fun j hj => hF.dψ _ hx j hj c) ε) h1 h2
  have a2 : HasDerivAt (fun s => P s c - P₀ s c) (ε * smd k τ θ τ' θ' ψ ψ' (ε * x) c ε) x :=
    (sm_scale a1).congr_of_eventuallyEq (hP.mono fun s hs => hs c hc)
  have a3 := ((d1 c).hasDerivAt.fun_sub (d2 c).hasDerivAt).unique a2
  rw [a3, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

private lemma sm_two {a b ε X : ℝ} (hε : 0 < ε) (ha : |a| ≤ ε * X) (hb : |b| ≤ ε * X) : |ε⁻¹ * (a - b)| ≤ 2 * X := by
  have hi := inv_pos.2 hε
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  have h3 : |a - b| ≤ 2 * (ε * X) := abs_le.2 ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
  rw [abs_mul, abs_of_pos hi]
  calc ε⁻¹ * |a - b| ≤ ε⁻¹ * (2 * (ε * X)) := mul_le_mul_of_nonneg_left h3 hi.le
    _ = 2 * X * (ε⁻¹ * ε) := by ring
    _ = 2 * X := by rw [inv_mul_cancel₀ hε.ne', mul_one]

/-- From the bound for `ε⁻¹ (d - d₀)` to the one for the difference of the integrals. -/
private lemma sm_unscale {D ε : ℝ} {N : ℕ} (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) {w d d₀ : Vec3 → ℝ} (i1 : Integrable (fun c => w c * d c))
    (i2 : Integrable (fun c => w c * d₀ c)) (h : Integrable (fun c => w c * (ε⁻¹ * (d c - d₀ c))) → |∫ c, w c * (ε⁻¹ * (d c - d₀ c))| ≤ D * ε ^ N) :
    |(∫ c, w c * d c) - ∫ c, w c * d₀ c| ≤ D * ε ^ N := by
  have e : (fun c => w c * (ε⁻¹ * (d c - d₀ c))) = fun c => ε⁻¹ * (w c * d c - w c * d₀ c) := by
    funext c; ring
  have h1 := h (by rw [e]; exact (i1.sub i2).const_mul _)
  rw [e, integral_const_mul, integral_sub i1 i2] at h1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (∫ c, w c * d c) - ∫ c, w c * d₀ c := ⟨_, rfl⟩
  rw [← hZ] at h1 ⊢
  have h2 : |Z| = ε * |ε⁻¹ * Z| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hε), ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have h3 : 0 ≤ D * ε ^ N := mul_nonneg hD (pow_nonneg hε.le N)
  rw [h2]
  calc ε * |ε⁻¹ * Z| ≤ 1 * (D * ε ^ N) := mul_le_mul hε1 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The bounds for the coefficients near each point of the strip follow from the ones for `F`. -/
private lemma sm_near {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k q : ℕ} (hX : IsExpansion T U X k) {K A₁ A₂ : ℝ} (hK : 1 ≤ K) (hA₁ : 1 ≤ A₁)
    (hτ : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, |X.τ j t y| ≤ A₁ ∧ |deriv (fun s => X.τ j s y) t| ≤ A₁ ∧ |deriv (X.τ j t) y| ≤ A₁)
    (hθ : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, |X.θ j t y| ≤ A₁ ∧ |deriv (fun s => X.θ j s y) t| ≤ A₁ ∧ |deriv (X.θ j t) y| ≤ A₁)
    (hψ : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc 0 T, ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ j z.1.1 z.1.2 z.2) (p, c) ∧
        |X.ψ j p.1 p.2 c| + ‖fderiv ℝ (X.ψ j p.1 p.2) c‖ + |deriv (fun s => X.ψ j s p.2 c) p.1| + |deriv (fun z => X.ψ j p.1 z c) p.2| ≤ A₂ * ang c ^ q)
    {kk : Consts} (hkK : kk.K = K) {ε Rs : ℝ} (hsm : k * A₁ * ε ≤ K⁻¹ / 4) (hF : IsPre kk T ε U (X.approx k (k + 1) ε Rs)) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : ε * t ∈ Icc 0 T ∧
      ∀ᶠ p in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), smGood X k q (K⁻¹ / 4) (2 * K + A₁ + |A₂| + 1) p := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hK0 : 0 < K := by linarith only [hK]
  have hi0 : 0 < K⁻¹ := inv_pos.2 hK0
  have hA2 := abs_nonneg A₂
  have ht' : ε * t ∈ Icc 0 T := by
    obtain ⟨h1, h2⟩ := Set.mem_Icc.1 ht
    refine Set.mem_Icc.2 ⟨mul_nonneg hε.le h1, ?_⟩
    have := (le_div_iff₀ hε).1 h2
    linarith only [this]
  refine ⟨ht', ?_⟩
  -- the order zero
  have z : ∀ f : ℕ → ℝ → ℝ → ℝ, (∀ j ≤ k, ContDiffAt ℝ 2 (Function.uncurry (f j)) (ε * t, ε * y)) →
      (∀ j, 1 ≤ j → j ≤ k → |f j (ε * t) (ε * y)| ≤ A₁ ∧ |deriv (fun s => f j s (ε * y)) (ε * t)| ≤ A₁ ∧ |deriv (f j (ε * t)) (ε * y)| ≤ A₁) →
      (K⁻¹ ≤ smPT k (fun j => f j (ε * t) (ε * y)) ε ∧ smPT k (fun j => f j (ε * t) (ε * y)) ε ≤ K) →
      |deriv (fun s => smPT k (fun j => f j (ε * s) (ε * y)) ε) t| ≤ K * ε → |deriv (fun s => smPT k (fun j => f j (ε * t) (ε * s)) ε) y| ≤ K * ε →
      3 / 4 * K⁻¹ ≤ f 0 (ε * t) (ε * y) ∧ |f 0 (ε * t) (ε * y)| ≤ 2 * K ∧ |deriv (fun s => f 0 s (ε * y)) (ε * t)| ≤ 2 * K ∧
        |deriv (f 0 (ε * t)) (ε * y)| ≤ 2 * K := by
    intro f hs hb h1 h2 h3
    have d1 : HasDerivAt (fun s => smPT k (fun j => f j s (ε * y)) ε) (smPT k (fun j => deriv (fun s => f j s (ε * y)) (ε * t)) ε) (ε * t) :=
      sm_dPT (τ := fun j s => f j s (ε * y)) (fun j hj => (sm_cont1 (hs j hj)).1.1.hasDerivAt) ε
    have d2 : HasDerivAt (fun s => smPT k (fun j => f j (ε * t) s) ε) (smPT k (fun j => deriv (f j (ε * t)) (ε * y)) ε) (ε * y) :=
      sm_dPT (τ := fun j s => f j (ε * t) s) (fun j hj => (sm_cont1 (hs j hj)).1.2.hasDerivAt) ε
    have e1 := (sm_scale d1).deriv
    have e2 := (sm_scale d2).deriv
    rw [e1] at h2
    rw [e2] at h3
    exact sm_zero hK hε hε1 hsm (f := fun j => f j (ε * t) (ε * y)) (ft := fun j => deriv (fun s => f j s (ε * y)) (ε * t))
      (fy := fun j => deriv (f j (ε * t)) (ε * y)) hb h1 h2 h3
  have sτ := fun j (hj : j ≤ k) => hX.smooth_τ j hj (ε * t) ht' (ε * y)
  have sθ := fun j (hj : j ≤ k) => hX.smooth_θ j hj (ε * t) ht' (ε * y)
  have bτ := hF.box_τ t ht y
  have bθ := hF.box_θ t ht y
  have fτ := hF.first_τ t ht y
  have fθ := hF.first_θ t ht y
  rw [hkK] at bτ bθ fτ fθ
  have zτ := z X.τ sτ (fun j h1 h2 => hτ j h1 h2 _ ht' _) bτ fτ.1 fτ.2
  have zθ := z X.θ sθ (fun j h1 h2 => hθ j h1 h2 _ ht' _) bθ fθ.1 fθ.2
  have hMA : 2 * K + A₁ < 2 * K + A₁ + |A₂| + 1 := by linarith only [hA2]
  have up : ∀ x : ℝ, |x| ≤ 2 * K → |x| ≤ 2 * K + A₁ := fun x hx => by linarith only [hx, hA₁]
  have up' : ∀ x : ℝ, |x| ≤ A₁ → |x| ≤ 2 * K + A₁ := fun x hx => by linarith only [hx, hK]
  have bdτ : ∀ j ≤ k, |X.τ j (ε * t) (ε * y)| ≤ 2 * K + A₁ ∧ |deriv (fun s => X.τ j s (ε * y)) (ε * t)| ≤ 2 * K + A₁ ∧
      |deriv (X.τ j (ε * t)) (ε * y)| ≤ 2 * K + A₁ := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact ⟨up _ zτ.2.1, up _ zτ.2.2.1, up _ zτ.2.2.2⟩
    · have := hτ j h0 hj _ ht' (ε * y); exact ⟨up' _ this.1, up' _ this.2.1, up' _ this.2.2⟩
  have bdθ : ∀ j ≤ k, |X.θ j (ε * t) (ε * y)| ≤ 2 * K + A₁ ∧ |deriv (fun s => X.θ j s (ε * y)) (ε * t)| ≤ 2 * K + A₁ ∧
      |deriv (X.θ j (ε * t)) (ε * y)| ≤ 2 * K + A₁ := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact ⟨up _ zθ.2.1, up _ zθ.2.2.1, up _ zθ.2.2.2⟩
    · have := hθ j h0 hj _ ht' (ε * y); exact ⟨up' _ this.1, up' _ this.2.1, up' _ this.2.2⟩
  have low : ∀ f : ℝ → ℝ → ℝ, ContDiffAt ℝ 2 (Function.uncurry f) (ε * t, ε * y) → 3 / 4 * K⁻¹ ≤ f (ε * t) (ε * y) →
      ∀ᶠ p in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), 2 * (K⁻¹ / 4) ≤ f p.1 p.2 := by
    intro f hs hl
    have c0 : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝 (ε * t, ε * y)) (𝓝 (f (ε * t) (ε * y))) := hs.continuousAt.tendsto
    exact (c0.eventually_const_lt (show 2 * (K⁻¹ / 4) < f (ε * t) (ε * y) by linarith only [hl, hi0])).mono fun p hp => hp.le
  have ev : ∀ᶠ p in 𝓝 ((ε * t, ε * y) : ℝ × ℝ), ∀ j ∈ Finset.range (k + 1),
      ((ContDiffAt ℝ 2 (Function.uncurry (X.τ j)) p ∧ |X.τ j p.1 p.2| ≤ 2 * K + A₁ + |A₂| + 1 ∧
        |deriv (fun s => X.τ j s p.2) p.1| ≤ 2 * K + A₁ + |A₂| + 1 ∧ |deriv (X.τ j p.1) p.2| ≤ 2 * K + A₁ + |A₂| + 1) ∧
      (ContDiffAt ℝ 2 (Function.uncurry (X.θ j)) p ∧ |X.θ j p.1 p.2| ≤ 2 * K + A₁ + |A₂| + 1 ∧
        |deriv (fun s => X.θ j s p.2) p.1| ≤ 2 * K + A₁ + |A₂| + 1 ∧ |deriv (X.θ j p.1) p.2| ≤ 2 * K + A₁ + |A₂| + 1)) ∧
      ∀ c : Vec3, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) (p, c) ∧
        |X.ψ (j + 1) p.1 p.2 c| + ‖fderiv ℝ (X.ψ (j + 1) p.1 p.2) c‖ + |deriv (fun s => X.ψ (j + 1) s p.2 c) p.1| +
          |deriv (fun z => X.ψ (j + 1) p.1 z c) p.2| ≤ A₂ * ang c ^ q := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    have hj' := sm_mem_range hj
    exact ((sm_fld (sτ j hj') hMA (bdτ j hj')).and (sm_fld (sθ j hj') hMA (bdθ j hj'))).and
      (hψ (j + 1) (by omega) (by omega) _ ht' _)
  filter_upwards [low (X.τ 0) (sτ 0 (Nat.zero_le k)) zτ.1, low (X.θ 0) (sθ 0 (Nat.zero_le k)) zθ.1, ev] with p l1 l2 hp
  refine ⟨l1, l2, fun j hj => (hp j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).1, fun j hj c => ?_⟩
  obtain ⟨g1, g2⟩ := (hp j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).2 c
  have ha : 0 < ang c ^ q := pow_pos (by linarith only [(sm_ang c).1]) q
  have hle : A₂ * ang c ^ q ≤ (2 * K + A₁ + |A₂| + 1) * ang c ^ q :=
    mul_le_mul_of_nonneg_right (by linarith only [le_abs_self A₂, hK0, hA₁]) ha.le
  have n1 := abs_nonneg (X.ψ (j + 1) p.1 p.2 c)
  have n2 := norm_nonneg (fderiv ℝ (X.ψ (j + 1) p.1 p.2) c)
  have n3 := abs_nonneg (deriv (fun s => X.ψ (j + 1) s p.2 c) p.1)
  have n4 := abs_nonneg (deriv (fun z => X.ψ (j + 1) p.1 z c) p.2)
  exact ⟨g1, by linarith only [g2, hle, n2, n3, n4], by linarith only [g2, hle, n1, n2, n4], by linarith only [g2, hle, n1, n2, n3]⟩

/-- (A3) holds for the truncated series up to `C ε^{k+2}`, with the derivatives in the units of the mean free path. -/
theorem exp_defect {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) (K C₀ : ℝ) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ kk : Consts, kk.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (ε : ℝ) (F : Approx), ε ≤ ε₀ → F = X.approx k (k + 1) ε (kk.δ * kk.R ε) → IsPre kk T ε U F →
      ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ j, |F.defect j t y| ≤ C * ε ^ (k + 2) ∧ |deriv (fun s => F.defect j s y) t| ≤ C * ε ^ (k + 2) ∧
        |deriv (F.defect j t) y| ≤ C * ε ^ (k + 2) := by
  have hT := hU.T_pos
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := Set.mem_Ioo.2 ⟨by norm_num, by norm_num⟩
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, le_rfl, fun kk hk => ⟨1 / 2, half, fun ε F _ _ hF => ?_⟩⟩
    have h := hF.good.one_le_K
    rw [hk.1] at h
    exact absurd h hK
  have hK0 : 0 < K := by linarith only [hK]
  have hi0 : 0 < K⁻¹ := inv_pos.2 hK0
  -- the constants
  obtain ⟨L, hL, -⟩ := hX.far
  obtain ⟨Aτ, hAτ, bτ⟩ := sm_bdd hT k hX.smooth_τ (fun j h1 h2 t ht y hy => (hL j h1 h2 t ht y hy).1)
  obtain ⟨Aθ, hAθ, bθ⟩ := sm_bdd hT k hX.smooth_θ (fun j h1 h2 t ht y hy => (hL j h1 h2 t ht y hy).2.2)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = Aτ + Aθ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A₁ := by linarith only [hA₁, hAτ, hAθ]
  have bτ' : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, |X.τ j t y| ≤ A₁ ∧ |deriv (fun s => X.τ j s y) t| ≤ A₁ ∧ |deriv (X.τ j t) y| ≤ A₁ := by
    intro j h1 h2 t ht y
    obtain ⟨a, b, c⟩ := bτ j h1 h2 t ht y
    exact ⟨by linarith only [a, hA₁, hAθ], by linarith only [b, hA₁, hAθ], by linarith only [c, hA₁, hAθ]⟩
  have bθ' : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, |X.θ j t y| ≤ A₁ ∧ |deriv (fun s => X.θ j s y) t| ≤ A₁ ∧ |deriv (X.θ j t) y| ≤ A₁ := by
    intro j h1 h2 t ht y
    obtain ⟨a, b, c⟩ := bθ j h1 h2 t ht y
    exact ⟨by linarith only [a, hA₁, hAτ], by linarith only [b, hA₁, hAτ], by linarith only [c, hA₁, hAτ]⟩
  obtain ⟨A₂, q₂, hψ⟩ := hX.growth
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = K⁻¹ / 4 := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμe]; positivity
  obtain ⟨A, hAe⟩ : ∃ A, A = 2 * K + A₁ + |A₂| + 1 := ⟨_, rfl⟩
  have hA : 1 ≤ A := by linarith only [hAe, hK0, hA1, abs_nonneg A₂]
  obtain ⟨r₁, hr0, hr1, Cf, hCf, βf, hβf, CJ, hCJ, hfam⟩ := sm_family k (k + 2) q₂ hμ hA
  obtain ⟨Cp, hCp, βp, hβp, hgas⟩ := pre_gas K C₀ q
  have hCf0 : 0 ≤ Cf := by linarith only [hCf]
  have hβ : 0 < min βf βp := lt_min hβf hβp
  obtain ⟨D, hD, htail⟩ := sm_tail (k + 2) q₂ (q + 2) (C := Cf) (C₂ := Cf + 2 * Cp ^ 2) hr0 hr1 hCf0
    (by linarith only [sq_nonneg Cp]) hβ (min_le_left βf βp) hCJ (Nat.le_add_left 2 q)
  have hD0 : 0 ≤ D := by linarith only [hD]
  refine ⟨D, hD, fun kk hk => ?_⟩
  by_cases hbδ : 0 < kk.b ∧ 0 < kk.δ
  swap
  · refine ⟨1 / 2, half, fun ε F _ _ hF => ?_⟩
    exact absurd ⟨hF.good.b_pos, hF.good.δ_pos⟩ hbδ
  obtain ⟨ε₁, hε₁, ht1⟩ := htail kk.b hbδ.1 kk.δ hbδ.2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkA : 0 < (k : ℝ) * A₁ + 1 := by
    have : 0 ≤ (k : ℝ) * A₁ := mul_nonneg hk0 (by linarith only [hA1])
    linarith only [this]
  have hε₂ : 0 < K⁻¹ / 4 / ((k : ℝ) * A₁ + 1) := by positivity
  refine ⟨min ε₁ (K⁻¹ / 4 / ((k : ℝ) * A₁ + 1)), Set.mem_Ioo.2 ⟨lt_min hε₁.1 hε₂, lt_of_le_of_lt (min_le_left _ _) hε₁.2⟩, ?_⟩
  intro ε F hεm hFe hF t ht y j
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hεa : ε ≤ ε₁ := hεm.trans (min_le_left _ _)
  have hsm : (k : ℝ) * A₁ * ε ≤ K⁻¹ / 4 := by
    have h1 := (le_div_iff₀ hkA).1 (hεm.trans (min_le_right _ _))
    have h2 : ε * ((k : ℝ) * A₁ + 1) = (k : ℝ) * A₁ * ε + ε := by ring
    rw [h2] at h1
    linarith only [h1, hε]
  have hRe : F.Rs = kk.δ * ε ^ (-kk.b) := hF.radius
  have hR : 0 < F.Rs := by rw [hRe]; exact mul_pos hbδ.2 (Real.rpow_pos_of_pos hε _)
  have hZ := smZ_pre hF
  have hkq := hk.2.2
  -- the bounds for `F` and for the Maxwellian
  obtain ⟨g1, g2, g3, g4, g5⟩ := sm_rates hCp hβp hF (hgas kk hk T ε U F hF t ht y)
  obtain ⟨m1, m2, m3, m4, m5⟩ := sm_rates hCp hβp hZ (hgas kk hk T ε U (smZ F) hZ t ht y)
  rw [hkq] at g1 g3 g4 m1 m3 m4
  have hbig : ∀ (c : Vec3) (a : ℝ), |a| ≤ 2 * (Cp ^ 2 * ((1 + ‖c‖) ^ (q + 2) * Real.exp (-(βp * ‖c‖ ^ 2)))) →
      |a| ≤ (Cf + 2 * Cp ^ 2) * ((1 + ‖c‖) ^ (q + 2) * Real.exp (-(min βf βp * ‖c‖ ^ 2))) := by
    intro c a ha
    have hn := norm_nonneg c
    refine ha.trans ?_
    have e : 2 * (Cp ^ 2 * ((1 + ‖c‖) ^ (q + 2) * Real.exp (-(βp * ‖c‖ ^ 2)))) =
        2 * Cp ^ 2 * ((1 + ‖c‖) ^ (q + 2) * Real.exp (-(βp * ‖c‖ ^ 2))) := by ring
    rw [e]
    have h1 : Real.exp (-(βp * ‖c‖ ^ 2)) ≤ Real.exp (-(min βf βp * ‖c‖ ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    exact mul_le_mul (by linarith only [hCf0]) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)
  -- the fields of `F` are positive
  have hpos : ∀ s ∈ Icc 0 (T / ε), ∀ z, 0 < F.τ s z ∧ 0 < F.θ s z := fun s hs z =>
    have hi : 0 < kk.K⁻¹ := inv_pos.2 (by linarith only [hF.good.one_le_K])
    ⟨lt_of_lt_of_le hi (hF.box_τ s hs z).1, lt_of_lt_of_le hi (hF.box_θ s hs z).1⟩
  have posev : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), 0 < F.τ p.1 p.2 ∧ 0 < F.θ p.1 p.2 := by
    have c1 : Tendsto (fun p : ℝ × ℝ => F.τ p.1 p.2) (𝓝 (t, y)) (𝓝 (F.τ t y)) := (hF.smooth_τ t ht y).continuousAt.tendsto
    have c2 : Tendsto (fun p : ℝ × ℝ => F.θ p.1 p.2) (𝓝 (t, y)) (𝓝 (F.θ t y)) := (hF.smooth_θ t ht y).continuousAt.tendsto
    exact (c1.eventually_const_lt (hpos t ht y).1).and (c2.eventually_const_lt (hpos t ht y).2)
  have lt1 : Tendsto (fun s : ℝ => (s, y)) (𝓝 t) (𝓝 (t, y)) := (Continuous.prodMk_left y).tendsto t
  have lt2 : Tendsto (fun z : ℝ => (t, z)) (𝓝 y) (𝓝 (t, y)) := (Continuous.prodMk_right t).tendsto y
  have pt := lt1.eventually posev
  have py := lt2.eventually posev
  -- the coefficients near the point
  have hF' : IsPre kk T ε U (X.approx k (k + 1) ε (kk.δ * kk.R ε)) := by rw [← hFe]; exact hF
  have strip := fun s hs z => sm_near hX hK hA1 bτ' bθ' hψ hk.1 hsm hF' (t := s) hs z
  obtain ⟨ht', hgood⟩ := strip t ht y
  rw [← hμe, ← hAe] at hgood
  obtain ⟨u, hu, huo, hpu⟩ := eventually_nhds_iff.1 hgood
  -- the order zero is positive at every point of the strip
  have hpos0 : ∀ s ∈ Icc 0 T, ∀ z, 0 < X.τ 0 s z ∧ 0 < X.θ 0 s z := by
    intro s hs z
    have hs' : s / ε ∈ Icc 0 (T / ε) := by
      obtain ⟨h1, h2⟩ := Set.mem_Icc.1 hs
      exact Set.mem_Icc.2 ⟨div_nonneg h1 hε.le, div_le_div_of_nonneg_right h2 hε.le⟩
    have h := (strip (s / ε) hs' (z / ε)).2.self_of_nhds
    rw [mul_div_cancel₀ s hε.ne', mul_div_cancel₀ z hε.ne'] at h
    have h1 : 2 * (K⁻¹ / 4) ≤ X.τ 0 s z := h.1
    have h2 : 2 * (K⁻¹ / 4) ≤ X.θ 0 s z := h.2.1
    exact ⟨by linarith only [h1, hi0], by linarith only [h2, hi0]⟩
  have hflds := fun s hs z l i (hi : i < k + 2) => sm_fields hX (t := s) (y := z) hs (hpos0 s hs z).1 (hpos0 s hs z).2 l hi
  -- the two families
  have fT := sm_famT hu (ε * y)
  have fY := sm_famY hu (ε * t)
  have oT : IsOpen {s | (s, ε * y) ∈ u} := huo.preimage (Continuous.prodMk_left (ε * y))
  have oY : IsOpen {z | (ε * t, z) ∈ u} := huo.preimage (Continuous.prodMk_right (ε * t))
  obtain ⟨a1, a2, a3, a4, a5⟩ := hfam oT fT (ε * t) hpu
  obtain ⟨b1, b2, b3, b4, b5⟩ := hfam oY fY (ε * y) hpu
  -- `F - M` near the point
  have form : ∀ s z c, 0 < F.τ s z → 0 < F.θ s z → ‖c‖ ≤ kk.δ * ε ^ (-kk.b) →
      F.gas s z c - (smZ F).gas s z c = smX X k (ε * s) (ε * z) c ε := by
    intro s z c h1 h2 hc
    rw [sm_diff hR h1 h2 (by rw [hRe]; exact hc), hFe]
    rfl
  have p1 : 0 < smPT k (fun j => X.τ j (ε * t) (ε * y)) ε := by
    have h := (hpos t ht y).1
    rw [hFe] at h
    exact h
  have p2 : 0 < smPT k (fun j => X.θ j (ε * t) (ε * y)) ε := by
    have h := (hpos t ht y).2
    rw [hFe] at h
    exact h
  obtain ⟨c1, -, c3, c4⟩ := pre_defect hF ht y j
  obtain ⟨d1, -, d3, d4⟩ := pre_defect hZ ht y j
  have z0 : (smZ F).defect j t y = 0 := smZ_defect (hpos t ht y).2 j
  have z1 : deriv (fun s => (smZ F).defect j s y) t = 0 := by
    have he : (fun s => (smZ F).defect j s y) =ᶠ[𝓝 t] fun _ => 0 := pt.mono fun s hs => smZ_defect hs.2 j
    rw [he.deriv_eq]; simp
  have z2 : deriv ((smZ F).defect j t) y = 0 := by
    have he : (smZ F).defect j t =ᶠ[𝓝 y] fun _ => 0 := py.mono fun s hs => smZ_defect hs.2 j
    rw [he.deriv_eq]; simp
  have hcut : ∀ c : Vec3, |F.gas t y c - (smZ F).gas t y c| ≤ 2 * (Cp ^ 2 * ((1 + ‖c‖) ^ (q + 2) * Real.exp (-(βp * ‖c‖ ^ 2)))) := fun c => by
    have h1 := abs_le.1 (g1 c)
    have h2 := abs_le.1 (m1 c)
    exact abs_le.2 ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the value
    have e : F.defect j t y = ∫ c, wt j c * (F.gas t y c - (smZ F).gas t y c) := by
      have e1 : F.defect j t y = (∫ c, wt j c * F.gas t y c) - (if j = none then F.ρ t y else 0) := rfl
      have e2 : (∫ c, wt j c * (smZ F).gas t y c) - (if j = none then F.ρ t y else 0) = 0 := z0
      have e3 : (fun c => wt j c * (F.gas t y c - (smZ F).gas t y c)) = fun c => wt j c * F.gas t y c - wt j c * (smZ F).gas t y c := by
        funext c; ring
      rw [e3, integral_sub c1 d1, e1]
      linarith only [e2]
    have hint : Integrable (fun c => wt j c * (F.gas t y c - (smZ F).gas t y c)) := by
      have e3 : (fun c => wt j c * (F.gas t y c - (smZ F).gas t y c)) = fun c => wt j c * F.gas t y c - wt j c * (smZ F).gas t y c := by
        funext c; ring
      rw [e3]; exact c1.sub d1
    rw [e]
    exact ht1 ε hε hεa j (fun c => F.gas t y c - (smZ F).gas t y c) _ a1 a3 (fun i hi => hflds _ ht' _ j i hi) hint
      (fun c => hbig c _ (hcut c)) (fun c hc => form t y c (hpos t ht y).1 (hpos t ht y).2 hc)
  · -- the rate in the time
    have e : deriv (fun s => F.defect j s y) t =
        (∫ c, wt j c * deriv (fun s => F.gas s y c) t) - ∫ c, wt j c * deriv (fun s => (smZ F).gas s y c) t := by
      have e2 : (0 : ℝ) = (∫ c, wt j c * deriv (fun s => (smZ F).gas s y c) t) - (if j = none then deriv (fun s => F.ρ s y) t else 0) := z1.symm.trans d3
      rw [c3]; linarith only [e2]
    have zero : ∀ i < k + 2, ∫ c, wt j c * coef i (smd k (fun j s => X.τ j s (ε * y)) (fun j s => X.θ j s (ε * y))
        (fun j s => deriv (fun r => X.τ j r (ε * y)) s) (fun j s => deriv (fun r => X.θ j r (ε * y)) s)
        (fun j s c => X.ψ (j + 1) s (ε * y) c) (fun j s c => deriv (fun r => X.ψ (j + 1) r (ε * y) c) s) (ε * t) c) = 0 := by
      intro i hi
      have h5 := a5 i j
      rw [← h5.deriv]
      exact mix_time_unique (k := fun _ => 0) hT ht' h5.differentiableAt (fun r hr => hflds r hr _ j i hi) (hasDerivWithinAt_const _ _ _)
    have rate := sm_line_rate (R := kk.δ * ε ^ (-kk.b)) (P := fun s c => F.gas s y c) (P₀ := fun s c => (smZ F).gas s y c) fT hpu hε
      (pt.mono fun s hs c hc => form s y c hs.1 hs.2 hc) p1 p2 (fun c => (g2 c).1) (fun c => (m2 c).1)
    rw [e]
    exact sm_unscale hD0 hε hε1 (g5 j).1 (m5 j).1 fun hint =>
      ht1 ε hε hεa j (fun c => ε⁻¹ * (deriv (fun s => F.gas s y c) t - deriv (fun s => (smZ F).gas s y c) t)) _ a2 a4 zero hint
        (fun c => hbig c _ (sm_two hε (g3 c) (m3 c))) rate
  · -- the rate in `y`
    have e : deriv (F.defect j t) y =
        (∫ c, wt j c * deriv (fun z => F.gas t z c) y) - ∫ c, wt j c * deriv (fun z => (smZ F).gas t z c) y := by
      have e2 : (0 : ℝ) = (∫ c, wt j c * deriv (fun z => (smZ F).gas t z c) y) - (if j = none then deriv (F.ρ t) y else 0) := z2.symm.trans d4
      rw [c4]; linarith only [e2]
    have zero : ∀ i < k + 2, ∫ c, wt j c * coef i (smd k (fun j z => X.τ j (ε * t) z) (fun j z => X.θ j (ε * t) z)
        (fun j z => deriv (X.τ j (ε * t)) z) (fun j z => deriv (X.θ j (ε * t)) z)
        (fun j z c => X.ψ (j + 1) (ε * t) z c) (fun j z c => deriv (fun r => X.ψ (j + 1) (ε * t) r c) z) (ε * y) c) = 0 := by
      intro i hi
      have h5 := b5 i j
      have he : (fun x => ∫ c, wt j c * coef i (smg k (fun j z => X.τ j (ε * t) z) (fun j z => X.θ j (ε * t) z)
          (fun j z c => X.ψ (j + 1) (ε * t) z c) x c)) = fun _ => 0 := funext fun x => hflds _ ht' x j i hi
      rw [he] at h5
      exact h5.unique (hasDerivAt_const _ _)
    have rate := sm_line_rate (R := kk.δ * ε ^ (-kk.b)) (P := fun z c => F.gas t z c) (P₀ := fun z c => (smZ F).gas t z c) fY hpu hε
      (py.mono fun z hz c hc => form t z c hz.1 hz.2 hc) p1 p2 (fun c => (g2 c).2) (fun c => (m2 c).2)
    rw [e]
    exact sm_unscale hD0 hε hε1 (g5 j).2 (m5 j).2 fun hint =>
      ht1 ε hε hεa j (fun c => ε⁻¹ * (deriv (fun z => F.gas t z c) y - deriv (fun z => (smZ F).gas t z c) y)) _ b2 b4 zero hint
        (fun c => hbig c _ (sm_two hε (g4 c) (m4 c))) rate

end HilbertExpansion
