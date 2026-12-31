-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomDeriv

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Tactic

@[expose] public section

/-!
# The first term of the series: density and mean velocity
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Leaves -/

private lemma fm_one_le (c : Vec3) : 1 ≤ ang c := by
  have h : ang c = Real.sqrt (1 + ‖c‖ ^ 2) := rfl
  rw [h, Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖c‖]

private lemma fm_ang_sq (c : Vec3) : ang c ^ 2 = 1 + ‖c‖ ^ 2 := by
  have h : ang c = Real.sqrt (1 + ‖c‖ ^ 2) := rfl
  rw [h, Real.sq_sqrt (by positivity)]

private lemma fm_norm_le (c : Vec3) : ‖c‖ ≤ ang c := by
  have h : ang c = Real.sqrt (1 + ‖c‖ ^ 2) := rfl
  rw [h]
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma fm_wt_le (j : Option (Fin 3)) (c : Vec3) : |wt j c| ≤ ang c := by
  cases j with
  | none =>
    have h : wt none c = 1 := rfl
    rw [h, abs_one]
    exact fm_one_le c
  | some i =>
    have h : |c i| ≤ ‖c‖ := by
      have h1 := PiLp.norm_apply_le c i
      rwa [Real.norm_eq_abs] at h1
    exact h.trans (fm_norm_le c)

private lemma fm_wt_cont (j : Option (Fin 3)) : Continuous (wt j) := by
  cases j with
  | none =>
    have h : Continuous (fun _ : Vec3 => (1 : ℝ)) := continuous_const
    exact h
  | some i =>
    have h : Continuous (fun c : Vec3 => c i) := by fun_prop
    exact h

private lemma fm_exp_one (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 1, (x : ℂ) ^ m / (m.factorial : ℂ) = ((Real.exp x - 1 : ℝ) : ℂ) := by
    simp
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one] at h
  exact h

private lemma fm_exp_two (x : ℝ) : |Real.exp x - 1 - x| ≤ |x| ^ 2 * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
    (simp [Finset.sum_range_succ]) <;> ring
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

/-! ### Gaussian moments -/

private lemma fm_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun c : Vec3 => Real.exp (-(b * ‖c‖ ^ 2))) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec3) hb
  have h1 : Integrable (fun c : Vec3 => Real.exp (-b * ‖c‖ ^ 2)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'
  refine h1.congr (Eventually.of_forall fun c => ?_)
  show Real.exp (-b * ‖c‖ ^ 2) = Real.exp (-(b * ‖c‖ ^ 2))
  rw [neg_mul]

private lemma fm_ang_pow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ D > (0 : ℝ), ∀ c : Vec3, ang c ^ n * Real.exp (-(b * ‖c‖ ^ 2)) ≤ D * Real.exp (-(b / 2 * ‖c‖ ^ 2)) := by
  have hb2 : 0 < b / 2 := by linarith
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hbn : 0 < (b / 2) ^ n := pow_pos hb2 n
  refine ⟨n.factorial / (b / 2) ^ n * Real.exp (b / 2), mul_pos (div_pos hf hbn) (Real.exp_pos _), fun c => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (b / 2 * ang c ^ 2) (mul_nonneg hb2.le (sq_nonneg _)) n
  have ha := fm_one_le c
  have h2 : ang c ^ n ≤ (ang c ^ 2) ^ n := pow_le_pow_left₀ (by linarith) (by nlinarith only [ha]) n
  have h3 : ang c ^ n ≤ n.factorial / (b / 2) ^ n * Real.exp (b / 2 * ang c ^ 2) := by
    refine h2.trans ?_
    rw [div_le_iff₀ hf, mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hbn]
    linarith only [h1]
  have h4 : Real.exp (b / 2 * ang c ^ 2) * Real.exp (-(b * ‖c‖ ^ 2)) = Real.exp (b / 2) * Real.exp (-(b / 2 * ‖c‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, fm_ang_sq]
    congr 1
    ring
  calc ang c ^ n * Real.exp (-(b * ‖c‖ ^ 2))
      ≤ n.factorial / (b / 2) ^ n * Real.exp (b / 2 * ang c ^ 2) * Real.exp (-(b * ‖c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = n.factorial / (b / 2) ^ n * (Real.exp (b / 2 * ang c ^ 2) * Real.exp (-(b * ‖c‖ ^ 2))) := by ring
    _ = _ := by rw [h4]; ring

/-- A function that is at most `B ⟨c⟩^n e^{-b|c|²}` is integrable, and its integral is at most `B A`. -/
private lemma fm_moment {b : ℝ} (hb : 0 < b) (n : ℕ) : ∃ A > (0 : ℝ), ∀ (f : Vec3 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
    (∀ c, |f c| ≤ B * (ang c ^ n * Real.exp (-(b * ‖c‖ ^ 2)))) → Integrable f ∧ |∫ c, f c| ≤ B * A := by
  obtain ⟨D, hD, h⟩ := fm_ang_pow hb n
  have hi := fm_gauss (b := b / 2) (by linarith)
  have hI : 0 ≤ ∫ c : Vec3, Real.exp (-(b / 2 * ‖c‖ ^ 2)) := integral_nonneg fun c => (Real.exp_pos _).le
  refine ⟨D * (∫ c : Vec3, Real.exp (-(b / 2 * ‖c‖ ^ 2))) + 1, by positivity, fun f B hB hf hfb => ?_⟩
  have hg : Integrable (fun c : Vec3 => B * D * Real.exp (-(b / 2 * ‖c‖ ^ 2))) := hi.const_mul (B * D)
  have hle : ∀ᵐ c : Vec3 ∂volume, ‖f c‖ ≤ B * D * Real.exp (-(b / 2 * ‖c‖ ^ 2)) := by
    refine Eventually.of_forall fun c => ?_
    rw [Real.norm_eq_abs, mul_assoc]
    exact (hfb c).trans (mul_le_mul_of_nonneg_left (h c) hB)
  refine ⟨hg.mono' hf.aestronglyMeasurable hle, ?_⟩
  have h1 := norm_integral_le_of_norm_le hg hle
  rw [Real.norm_eq_abs, integral_const_mul] at h1
  refine h1.trans ?_
  nlinarith only [hB]

/-! ### Partial derivatives of a function that is smooth in all variables -/

private lemma fm_partial {g : (ℝ × ℝ) × Vec3 → ℝ} {t y : ℝ} (h : ∀ c, ContDiffAt ℝ 1 g ((t, y), c)) :
    Continuous (fun c => g ((t, y), c)) ∧ (∀ c, DifferentiableAt ℝ (fun s => g ((s, y), c)) t) ∧
      (∀ c, DifferentiableAt ℝ (fun z => g ((t, z), c)) y) ∧ Continuous (fun c => deriv (fun s => g ((s, y), c)) t) ∧
      Continuous (fun c => deriv (fun z => g ((t, z), c)) y) := by
  have hc : Continuous (fun c : Vec3 => (((t, y), c) : (ℝ × ℝ) × Vec3)) := continuous_const.prodMk continuous_id
  have h1 : ∀ c, HasDerivAt (fun s => g ((s, y), c)) (fderiv ℝ g ((t, y), c) ((1, 0), 0)) t := fun c => by
    have e : HasDerivAt (fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) ((1, 0), 0) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).prodMk (hasDerivAt_const t c)
    exact HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) t
      ((h c).differentiableAt one_ne_zero).hasFDerivAt e
  have h2 : ∀ c, HasDerivAt (fun z => g ((t, z), c)) (fderiv ℝ g ((t, y), c) ((0, 1), 0)) y := fun c => by
    have e : HasDerivAt (fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) ((0, 1), 0) y :=
      ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y c)
    exact HasFDerivAt.comp_hasDerivAt (l := g) (f := fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) y
      ((h c).differentiableAt one_ne_zero).hasFDerivAt e
  have h3 : ∀ v : (ℝ × ℝ) × Vec3, Continuous (fun c => fderiv ℝ g ((t, y), c) v) := fun v => by
    rw [continuous_iff_continuousAt]
    intro c
    have h4 : ContinuousAt (fun c : Vec3 => fderiv ℝ g ((t, y), c)) c :=
      ContinuousAt.comp (f := fun c : Vec3 => (((t, y), c) : (ℝ × ℝ) × Vec3)) (g := fderiv ℝ g)
        ((h c).continuousAt_fderiv one_ne_zero) hc.continuousAt
    exact h4.clm_apply continuousAt_const
  refine ⟨?_, fun c => (h1 c).differentiableAt, fun c => (h2 c).differentiableAt, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro c
    exact ContinuousAt.comp (f := fun c : Vec3 => (((t, y), c) : (ℝ × ℝ) × Vec3)) (g := g) (h c).continuousAt hc.continuousAt
  · rw [show (fun c => deriv (fun s => g ((s, y), c)) t) = fun c => fderiv ℝ g ((t, y), c) ((1, 0), 0) from
      funext fun c => (h1 c).deriv]
    exact h3 _
  · rw [show (fun c => deriv (fun z => g ((t, z), c)) y) = fun c => fderiv ℝ g ((t, y), c) ((0, 1), 0) from
      funext fun c => (h2 c).deriv]
    exact h3 _

/-! ### The Maxwellian -/

private lemma fm_maxw_mul (r θ : ℝ) (c : Vec3) : maxwellian r 0 θ c = r * maxwellian 1 0 θ c := by
  unfold maxwellian
  ring

private lemma fm_maxw_even (r θ : ℝ) (c : Vec3) : maxwellian r 0 θ (-c) = maxwellian r 0 θ c := by
  unfold maxwellian
  simp only [sub_zero, norm_neg]

private lemma fm_maxw_mom (j : Option (Fin 3)) (r : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ c, wt j c * maxwellian r 0 θ c = if j = none then r else 0 := by
  cases j with
  | none =>
    have h : ∀ c, wt none c * maxwellian r 0 θ c = r * maxwellian 1 0 θ c := fun c => by
      rw [show wt none c = 1 from rfl, one_mul, fm_maxw_mul]
    rw [if_pos rfl]
    simp only [h]
    rw [integral_const_mul, gauss_mass hθ, mul_one]
  | some i =>
    have h := integral_neg_eq_self (fun c : Vec3 => wt (some i) c * maxwellian r 0 θ c) volume
    have h1 : ∀ c : Vec3, wt (some i) (-c) * maxwellian r 0 θ (-c) = -(wt (some i) c * maxwellian r 0 θ c) := fun c => by
      rw [fm_maxw_even]
      have e : wt (some i) (-c) = -wt (some i) c := by
        show (-c) i = -c i
        simp
      rw [e, neg_mul]
    simp only [h1, integral_neg] at h
    rw [if_neg (Option.some_ne_none i)]
    linarith only [h]

/-- The same fields with `ψ⁰ = 0`. -/
private noncomputable def fmZero (F : Approx) : Approx := ⟨F.τ, F.u, F.θ, fun _ _ _ => 0, F.Rs⟩

private lemma fm_zero_gas (F : Approx) (t y : ℝ) (c : Vec3) : (fmZero F).gas t y c = F.maxw t y c := by
  show F.maxw t y c * Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) * 0) = F.maxw t y c
  rw [mul_zero, Real.exp_zero, mul_one]

private lemma fm_zero_pre {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) :
    IsPre k T ε U (fmZero F) where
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
  ψ_near := by
    intro t _ y
    refine Eventually.of_forall fun p c => ?_
    have hK : 0 ≤ k.K := zero_le_one.trans hF.good.one_le_K
    have hε := hF.ε_pos.le
    have ha : 0 ≤ ang c ^ k.q := pow_nonneg (zero_le_one.trans (fm_one_le c)) _
    refine ⟨contDiffAt_const, ?_, ?_, ?_⟩
    · show |(0 : ℝ)| + ‖fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) c‖ ≤ _
      rw [fderiv_const_apply, abs_zero, norm_zero, add_zero]
      exact mul_nonneg (mul_nonneg hK hε) ha
    · show |deriv (fun _ : ℝ => (0 : ℝ)) p.1| ≤ _
      rw [deriv_const, abs_zero]
      exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) ha
    · show |deriv (fun _ : ℝ => (0 : ℝ)) p.2| ≤ _
      rw [deriv_const, abs_zero]
      exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) ha
  ψ_far := fun _ _ _ _ _ => rfl

private lemma fm_zero_defect (F : Approx) (j : Option (Fin 3)) {t y : ℝ} (hθ : 0 < F.θ t y) : (fmZero F).defect j t y = 0 := by
  have h : (fmZero F).defect j t y = (∫ c, wt j c * (fmZero F).gas t y c) - (if j = none then F.ρ t y else 0) := rfl
  rw [h]
  simp only [fm_zero_gas]
  have h1 : ∫ c, wt j c * F.maxw t y c = if j = none then F.ρ t y else 0 := fm_maxw_mom j (F.ρ t y) hθ
  rw [h1, sub_self]

/-- The moments of the derivatives of the Maxwellian. -/
private lemma fm_zero_deriv {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε))
    (y : ℝ) (j : Option (Fin 3)) :
    (∫ c, wt j c * deriv (fun s => (fmZero F).gas s y c) t) = (if j = none then deriv (fun s => F.ρ s y) t else 0) ∧
      (∫ c, wt j c * deriv (fun z => (fmZero F).gas t z c) y) = (if j = none then deriv (F.ρ t) y else 0) := by
  obtain ⟨-, -, h1, h2⟩ := pre_defect (fm_zero_pre hF) ht y j
  have hpos : 0 < F.θ t y := lt_of_lt_of_le (inv_pos.2 (zero_lt_one.trans_le hF.good.one_le_K)) (hF.box_θ t ht y).1
  have hc : ContinuousAt (Function.uncurry F.θ) (t, y) := (hF.smooth_θ t ht y).continuousAt
  have hev : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), 0 < Function.uncurry F.θ p := hc.eventually (lt_mem_nhds hpos)
  have c1 : ContinuousAt (fun s : ℝ => ((s, y) : ℝ × ℝ)) t := (continuous_id.prodMk continuous_const).continuousAt
  have c2 : ContinuousAt (fun z : ℝ => ((t, z) : ℝ × ℝ)) y := (continuous_const.prodMk continuous_id).continuousAt
  have e1 : (fun s => (fmZero F).defect j s y) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [c1.eventually hev] with s hs
    exact fm_zero_defect F j hs
  have e2 : (fmZero F).defect j t =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [c2.eventually hev] with z hz
    exact fm_zero_defect F j hz
  have d1 : deriv (fun s => (fmZero F).defect j s y) t = 0 := by rw [e1.deriv_eq, deriv_const]
  have d2 : deriv ((fmZero F).defect j t) y = 0 := by rw [e2.deriv_eq, deriv_const]
  rw [d1] at h1
  rw [d2] at h2
  constructor
  · exact (sub_eq_zero.1 h1.symm)
  · exact (sub_eq_zero.1 h2.symm)

/-- `OrthInv` contains the conditions with `1`, `c₁`, `c₂` and `c₃`. -/
private lemma fm_orth {M φ : Vec3 → ℝ} (h : OrthInv M φ) (j : Option (Fin 3)) : ∫ c, wt j c * (M c * φ c) = 0 := by
  first
  | (cases j with
      | none =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) h.1
        simp only [wt]
        ring
      | some i =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) (h.2.1 i)
        simp only [wt]
        ring)
  | (cases j with
      | none =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) h.1
        simp only [wt]
        ring
      | some i =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) (h.2 i)
        simp only [wt]
        ring)
  | (cases j with
      | none =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) (h 1 0 0)
        simp [wt]
        try ring
      | some i =>
        refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) (h 0 (EuclideanSpace.single i 1) 0)
        simp [wt, EuclideanSpace.inner_single_left]
        try ring)

/-! ### The bounds at one velocity -/

private lemma fm_psi_le {K ε a χ f : ℝ} {q : ℕ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hf : |f| ≤ K * ε * a ^ q) : |χ * f| ≤ K * ε * a ^ q := by
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg f) h1).trans hf

private lemma fm_alg1 {D K P ε a m m' f' χ x : ℝ} {q : ℕ} (ha : 1 ≤ a) (hm : 0 ≤ m) (hD : 0 ≤ D) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hm' : |m'| ≤ D * ε * a ^ (q + 2) * m) (hx : |x| ≤ P) (hx' : |x| ≤ K * ε * a ^ q)
    (hf' : |f'| ≤ K * ε ^ 2 * a ^ q) :
    |m' * (Real.exp x - 1) + m * (Real.exp x * (χ * f'))| ≤ (D + 1) * K * Real.exp P * ε ^ 2 * (a ^ (2 * q + 2) * m) := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hp : Real.exp |x| ≤ Real.exp P := Real.exp_le_exp.2 hx
  have hp' : Real.exp x ≤ Real.exp P := Real.exp_le_exp.2 ((le_abs_self x).trans hx)
  have e1 : |Real.exp x - 1| ≤ K * ε * a ^ q * Real.exp P :=
    (fm_exp_one x).trans (mul_le_mul hx' hp (Real.exp_pos _).le (by positivity))
  have t1 : |m' * (Real.exp x - 1)| ≤ D * ε * a ^ (q + 2) * m * (K * ε * a ^ q * Real.exp P) := by
    rw [abs_mul]
    exact mul_le_mul hm' e1 (abs_nonneg _) (by positivity)
  have e2 : |χ * f'| ≤ K * ε ^ 2 * a ^ q := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg f') h1).trans hf'
  have t2 : |m * (Real.exp x * (χ * f'))| ≤ m * (Real.exp P * (K * ε ^ 2 * a ^ q)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_pos (Real.exp_pos x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp' e2 (abs_nonneg _) (Real.exp_pos _).le) hm
  have hpow : a ^ q ≤ a ^ (2 * q + 2) := pow_le_pow_right₀ ha (by omega)
  have t3 : m * (Real.exp P * (K * ε ^ 2 * a ^ q)) ≤ m * (Real.exp P * (K * ε ^ 2 * a ^ (2 * q + 2))) := by gcongr
  have e3 : a ^ (q + 2) * a ^ q = a ^ (2 * q + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have htri : ∀ u v : ℝ, |u + v| ≤ |u| + |v| := fun u v => norm_add_le u v
  refine (htri _ _).trans ?_
  calc _ ≤ D * ε * a ^ (q + 2) * m * (K * ε * a ^ q * Real.exp P) + m * (Real.exp P * (K * ε ^ 2 * a ^ (2 * q + 2))) :=
      add_le_add t1 (t2.trans t3)
    _ = D * K * Real.exp P * ε ^ 2 * m * (a ^ (q + 2) * a ^ q) + K * Real.exp P * ε ^ 2 * m * a ^ (2 * q + 2) := by ring
    _ = _ := by rw [e3]; ring

/-- The derivatives of `m e^{χ f}` and of `m` in one variable. -/
private lemma fm_diff {m f g : ℝ → ℝ} {s χ D K P ε a : ℝ} {q : ℕ} (hg : ∀ r, g r = m r * Real.exp (χ * f r))
    (hmd : DifferentiableAt ℝ m s) (hfd : DifferentiableAt ℝ f s) (ha : 1 ≤ a) (hm : 0 ≤ m s) (hD : 0 ≤ D) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hm' : |deriv m s| ≤ D * ε * a ^ (q + 2) * m s) (hx : |χ * f s| ≤ P) (hx' : |f s| ≤ K * ε * a ^ q)
    (hf' : |deriv f s| ≤ K * ε ^ 2 * a ^ q) :
    |deriv g s - deriv m s| ≤ (D + 1) * K * Real.exp P * ε ^ 2 * (a ^ (2 * q + 2) * m s) := by
  have hd : HasDerivAt g (deriv m s * Real.exp (χ * f s) + m s * (Real.exp (χ * f s) * (χ * deriv f s))) s := by
    rw [show g = fun r => m r * Real.exp (χ * f r) from funext hg]
    exact hmd.hasDerivAt.mul ((hfd.hasDerivAt.const_mul χ).exp)
  rw [hd.deriv, show deriv m s * Real.exp (χ * f s) + m s * (Real.exp (χ * f s) * (χ * deriv f s)) - deriv m s =
    deriv m s * (Real.exp (χ * f s) - 1) + m s * (Real.exp (χ * f s) * (χ * deriv f s)) by ring]
  exact fm_alg1 ha hm hD hK hε h0 h1 hm' hx (fm_psi_le h0 h1 hx') hf'

/-- The step from the bound at one velocity to the integral with the weight. -/
private lemma fm_weight {f : Vec3 → ℝ} {B C₁ b : ℝ} {N : ℕ} {G : Vec3 → ℝ} (hB : 0 ≤ B) (hG0 : ∀ c, 0 ≤ G c)
    (hG : ∀ c, G c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2))) {n : ℕ} (hn : n + 1 ≤ N) (hf : ∀ c, |f c| ≤ B * (ang c ^ n * G c)) (j : Option (Fin 3))
    (c : Vec3) : |wt j c * f c| ≤ B * C₁ * (ang c ^ N * Real.exp (-(b * ‖c‖ ^ 2))) := by
  have ha := fm_one_le c
  have ha0 : 0 ≤ ang c := zero_le_one.trans ha
  have h1 : ang c * ang c ^ n ≤ ang c ^ N := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ha hn
  rw [abs_mul]
  calc |wt j c| * |f c| ≤ ang c * (B * (ang c ^ n * G c)) := mul_le_mul (fm_wt_le j c) (hf c) (abs_nonneg _) ha0
    _ = B * ((ang c * ang c ^ n) * G c) := by ring
    _ ≤ B * (ang c ^ N * (C₁ * Real.exp (-(b * ‖c‖ ^ 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 (hG c) (hG0 c) (pow_nonneg ha0 _)) hB
    _ = _ := by ring

/-- The moments of two functions that are near each other. -/
private lemma fm_compare {f g : Vec3 → ℝ} {B B' C₁ b A : ℝ} {n n' N : ℕ} {G : Vec3 → ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC₁ : 0 ≤ C₁)
    (hA : ∀ (f : Vec3 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ c, |f c| ≤ B * (ang c ^ N * Real.exp (-(b * ‖c‖ ^ 2)))) → Integrable f ∧ |∫ c, f c| ≤ B * A)
    (hG0 : ∀ c, 0 ≤ G c) (hG : ∀ c, G c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2))) (hn : n + 1 ≤ N) (hn' : n' + 1 ≤ N)
    (hfc : Continuous f) (hgc : Continuous g) (hf : ∀ c, |f c| ≤ B' * (ang c ^ n' * G c)) (hg : ∀ c, |g c| ≤ B' * (ang c ^ n' * G c))
    (hfg : ∀ c, |f c - g c| ≤ B * (ang c ^ n * G c)) (j : Option (Fin 3)) :
    |(∫ c, wt j c * f c) - ∫ c, wt j c * g c| ≤ B * C₁ * A := by
  have w := fm_wt_cont j
  have i1 := (hA (fun c => wt j c * f c) (B' * C₁) (mul_nonneg hB' hC₁) (w.mul hfc) (fm_weight hB' hG0 hG hn' hf j)).1
  have i2 := (hA (fun c => wt j c * g c) (B' * C₁) (mul_nonneg hB' hC₁) (w.mul hgc) (fm_weight hB' hG0 hG hn' hg j)).1
  have h := (hA (fun c => wt j c * (f c - g c)) (B * C₁) (mul_nonneg hB hC₁) (w.mul (hfc.sub hgc))
    (fm_weight (f := fun c => f c - g c) hB hG0 hG hn hfg j)).2
  rw [← integral_sub i1 i2]
  simpa only [mul_sub] using h

/-! ### The gas at one point of the strip -/

private lemma fm_cut_cont (Rs : ℝ) : Continuous (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / Rs)) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.div_const Rs))

/-- The two derivatives. -/
private lemma fm_derivs {k : Consts} {T ε C₁ b A : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) (hC₁ : 1 ≤ C₁)
    (hg : ∀ F : Approx, IsPre k T ε U F → ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (p, c) ∧ 0 < F.gas p.1 p.2 c ∧ |F.ψ p.1 p.2 c| ≤ C₁ ∧
        F.gas p.1 p.2 c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2)) ∧ C₁⁻¹ * F.maxw p.1 p.2 c ≤ F.gas p.1 p.2 c ∧
        F.gas p.1 p.2 c ≤ C₁ * F.maxw p.1 p.2 c ∧
        |deriv (fun s => F.gas s p.2 c) p.1| ≤ C₁ * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c ∧
        |deriv (fun z => F.gas p.1 z c) p.2| ≤ C₁ * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c)
    (hA : ∀ (f : Vec3 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ c, |f c| ≤ B * (ang c ^ (2 * k.q + 3) * Real.exp (-(b * ‖c‖ ^ 2)))) → Integrable f ∧ |∫ c, f c| ≤ B * A)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (j : Option (Fin 3)) :
    |deriv (fun s => F.defect j s y) t| ≤ (C₁ + 1) * k.K * Real.exp C₁ * ε ^ 2 * C₁ * A ∧
      |deriv (F.defect j t) y| ≤ (C₁ + 1) * k.K * Real.exp C₁ * ε ^ 2 * C₁ * A := by
  have hK : 0 ≤ k.K := zero_le_one.trans hF.good.one_le_K
  have hε := hF.ε_pos.le
  have hC0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have p1 := (hg F hF t ht y).self_of_nhds
  have p2 := (hg (fmZero F) (fm_zero_pre hF) t ht y).self_of_nhds
  have p3 : ExpBound k.K ε k.q F (t, y) := (hF.ψ_near t ht y).self_of_nhds
  obtain ⟨-, -, -, c1, c2⟩ := fm_partial (g := fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (t := t) (y := y) fun c => (p1 c).1
  obtain ⟨-, d3, d4, c3, c4⟩ :=
    fm_partial (g := fun z : (ℝ × ℝ) × Vec3 => (fmZero F).gas z.1.1 z.1.2 z.2) (t := t) (y := y) fun c => (p2 c).1
  obtain ⟨-, d5, d6, -, -⟩ :=
    fm_partial (g := fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) (t := t) (y := y) fun c => (p3 c).1
  dsimp only at p1 p2 c1 c2 c3 c4 d3 d4 d5 d6
  have hG0 : ∀ c, 0 ≤ (fmZero F).gas t y c := fun c => (p2 c).2.1.le
  have hG : ∀ c, (fmZero F).gas t y c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2)) := fun c => (p2 c).2.2.2.1
  have hgm : ∀ c, F.gas t y c ≤ C₁ * (fmZero F).gas t y c := fun c => by
    rw [fm_zero_gas]
    exact (p1 c).2.2.2.2.2.1
  have hB : 0 ≤ (C₁ + 1) * k.K * Real.exp C₁ * ε ^ 2 := by positivity
  have hB' : 0 ≤ C₁ * ε * C₁ := by positivity
  have hform : ∀ s z c, F.gas s z c = (fmZero F).gas s z c * Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ s z c) :=
    fun s z c => by
      rw [fm_zero_gas]
      rfl
  have hψ₀ : ∀ c, |F.ψ₀ t y c| ≤ k.K * ε * ang c ^ k.q := fun c =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (p3 c).2.1
  have big : ∀ c (x : ℝ), |x| ≤ C₁ * ε * ang c ^ (k.q + 2) * F.gas t y c →
      |x| ≤ C₁ * ε * C₁ * (ang c ^ (k.q + 2) * (fmZero F).gas t y c) := fun c x hx => by
    have ha : 0 ≤ C₁ * ε * ang c ^ (k.q + 2) :=
      mul_nonneg (mul_nonneg hC0 hε) (pow_nonneg (zero_le_one.trans (fm_one_le c)) _)
    refine hx.trans ((mul_le_mul_of_nonneg_left (hgm c) ha).trans (le_of_eq ?_))
    ring
  have big' : ∀ c (x : ℝ), |x| ≤ C₁ * ε * ang c ^ (k.q + 2) * (fmZero F).gas t y c →
      |x| ≤ C₁ * ε * C₁ * (ang c ^ (k.q + 2) * (fmZero F).gas t y c) := fun c x hx => by
    have ha : 0 ≤ C₁ * ε * (ang c ^ (k.q + 2) * (fmZero F).gas t y c) :=
      mul_nonneg (mul_nonneg hC0 hε) (mul_nonneg (pow_nonneg (zero_le_one.trans (fm_one_le c)) _) (hG0 c))
    refine hx.trans ?_
    nlinarith only [ha, hC₁]
  obtain ⟨-, -, e1, e2⟩ := pre_defect hF ht y j
  obtain ⟨z1, z2⟩ := fm_zero_deriv hF ht y j
  rw [e1, e2, ← z1, ← z2]
  constructor
  · refine fm_compare (n := 2 * k.q + 2) (n' := k.q + 2) hB hB' hC0 hA hG0 hG (by omega) (by omega) c1 c3
      (fun c => big c _ (p1 c).2.2.2.2.2.2.1) (fun c => big' c _ (p2 c).2.2.2.2.2.2.1) (fun c => ?_) j
    exact fm_diff (g := fun s => F.gas s y c) (m := fun s => (fmZero F).gas s y c) (f := fun s => F.ψ₀ s y c)
      (χ := Real.smoothTransition (2 - ‖c‖ / F.Rs)) (fun s => hform s y c) (d3 c) (d5 c) (fm_one_le c) (hG0 c) hC0 hK hε
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (p2 c).2.2.2.2.2.2.1 (p1 c).2.2.1 (hψ₀ c) (p3 c).2.2.1
  · refine fm_compare (n := 2 * k.q + 2) (n' := k.q + 2) hB hB' hC0 hA hG0 hG (by omega) (by omega) c2 c4
      (fun c => big c _ (p1 c).2.2.2.2.2.2.2) (fun c => big' c _ (p2 c).2.2.2.2.2.2.2) (fun c => ?_) j
    exact fm_diff (g := fun z => F.gas t z c) (m := fun z => (fmZero F).gas t z c) (f := fun z => F.ψ₀ t z c)
      (χ := Real.smoothTransition (2 - ‖c‖ / F.Rs)) (fun z => hform t z c) (d4 c) (d6 c) (fm_one_le c) (hG0 c) hC0 hK hε
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (p2 c).2.2.2.2.2.2.2 (p1 c).2.2.1 (hψ₀ c) (p3 c).2.2.2

private lemma fm_alg2 {K P ε a m x : ℝ} {q : ℕ} (hm : 0 ≤ m) (hx : |x| ≤ P) (hx' : |x| ≤ K * ε * a ^ q) :
    |m * (Real.exp x - 1 - x)| ≤ K ^ 2 * Real.exp P * ε ^ 2 * (a ^ (2 * q) * m) := by
  have h1 : |x| ^ 2 ≤ (K * ε * a ^ q) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx' 2
  have h2 : |Real.exp x - 1 - x| ≤ (K * ε * a ^ q) ^ 2 * Real.exp P :=
    (fm_exp_two x).trans (mul_le_mul h1 (Real.exp_le_exp.2 hx) (Real.exp_pos _).le (sq_nonneg _))
  rw [abs_mul, abs_of_nonneg hm]
  refine (mul_le_mul_of_nonneg_left h2 hm).trans (le_of_eq ?_)
  ring

/-- The part outside of the cut-off. -/
private lemma fm_tail {K ε Rs m f : ℝ} {q n : ℕ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hRs : 0 < Rs) (hm : 0 ≤ m) (c : Vec3)
    (hf : |f| ≤ K * ε * ang c ^ q) :
    |m * ((1 - Real.smoothTransition (2 - ‖c‖ / Rs)) * f)| ≤ K * ε * (Rs⁻¹) ^ n * (ang c ^ (q + n) * m) := by
  have ha0 : 0 ≤ ang c := zero_le_one.trans (fm_one_le c)
  have hr0 : 0 ≤ Rs⁻¹ := (inv_pos.2 hRs).le
  have h1 := Real.smoothTransition.nonneg (2 - ‖c‖ / Rs)
  have h2 := Real.smoothTransition.le_one (2 - ‖c‖ / Rs)
  rcases le_total ‖c‖ Rs with h | h
  · have h3 : Real.smoothTransition (2 - ‖c‖ / Rs) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h4 : ‖c‖ / Rs ≤ 1 := (div_le_one hRs).2 h
      linarith only [h4]
    rw [h3, sub_self, zero_mul, mul_zero, abs_zero]
    positivity
  · have h3 : 1 ≤ Rs⁻¹ * ang c := by
      rw [inv_mul_eq_div, one_le_div hRs]
      exact h.trans (fm_norm_le c)
    have h4 : 1 ≤ (Rs⁻¹ * ang c) ^ n := one_le_pow₀ h3
    have h5 : |(1 - Real.smoothTransition (2 - ‖c‖ / Rs)) * f| ≤ K * ε * ang c ^ q :=
      fm_psi_le (sub_nonneg.2 h2) (by linarith only [h1]) hf
    rw [abs_mul, abs_of_nonneg hm]
    calc m * |(1 - Real.smoothTransition (2 - ‖c‖ / Rs)) * f| ≤ m * (K * ε * ang c ^ q) := mul_le_mul_of_nonneg_left h5 hm
      _ ≤ m * (K * ε * ang c ^ q) * (Rs⁻¹ * ang c) ^ n := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by rw [mul_pow, pow_add]; ring

/-- The defect itself, with a free power `n` for the part outside of the cut-off. -/
private lemma fm_value {k : Consts} {T ε C₁ b A A' : ℝ} {n : ℕ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) (hC₁ : 1 ≤ C₁)
    (hg : ∀ F : Approx, IsPre k T ε U F → ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (p, c) ∧ 0 < F.gas p.1 p.2 c ∧ |F.ψ p.1 p.2 c| ≤ C₁ ∧
        F.gas p.1 p.2 c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2)) ∧ C₁⁻¹ * F.maxw p.1 p.2 c ≤ F.gas p.1 p.2 c ∧
        F.gas p.1 p.2 c ≤ C₁ * F.maxw p.1 p.2 c ∧
        |deriv (fun s => F.gas s p.2 c) p.1| ≤ C₁ * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c ∧
        |deriv (fun z => F.gas p.1 z c) p.2| ≤ C₁ * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c)
    (hA : ∀ (f : Vec3 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ c, |f c| ≤ B * (ang c ^ (2 * k.q + 3) * Real.exp (-(b * ‖c‖ ^ 2)))) → Integrable f ∧ |∫ c, f c| ≤ B * A)
    (hA' : ∀ (f : Vec3 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ c, |f c| ≤ B * (ang c ^ (k.q + n + 1) * Real.exp (-(b * ‖c‖ ^ 2)))) → Integrable f ∧ |∫ c, f c| ≤ B * A')
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (ho : OrthInv (F.maxw t y) (F.ψ₀ t y)) (hRs : 0 < F.Rs) (j : Option (Fin 3)) :
    |F.defect j t y| ≤ k.K ^ 2 * Real.exp C₁ * ε ^ 2 * C₁ * A + k.K * ε * (F.Rs⁻¹) ^ n * C₁ * A' := by
  have hK : 0 ≤ k.K := zero_le_one.trans hF.good.one_le_K
  have hε := hF.ε_pos.le
  have hC0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have p1 := (hg F hF t ht y).self_of_nhds
  have p2 := (hg (fmZero F) (fm_zero_pre hF) t ht y).self_of_nhds
  have p3 : ExpBound k.K ε k.q F (t, y) := (hF.ψ_near t ht y).self_of_nhds
  obtain ⟨c2, -⟩ :=
    fm_partial (g := fun z : (ℝ × ℝ) × Vec3 => (fmZero F).gas z.1.1 z.1.2 z.2) (t := t) (y := y) fun c => (p2 c).1
  obtain ⟨c3, -⟩ := fm_partial (g := fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) (t := t) (y := y) fun c => (p3 c).1
  dsimp only at p1 p2 c2 c3
  simp only [fm_zero_gas] at p2 c2
  have hG0 : ∀ c, 0 ≤ F.maxw t y c := fun c => (p2 c).2.1.le
  have hG : ∀ c, F.maxw t y c ≤ C₁ * Real.exp (-(b * ‖c‖ ^ 2)) := fun c => (p2 c).2.2.2.1
  have hψ₀ : ∀ c, |F.ψ₀ t y c| ≤ k.K * ε * ang c ^ k.q := fun c =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (p3 c).2.1
  have hψ : ∀ c, |F.ψ t y c| ≤ k.K * ε * ang c ^ k.q := fun c =>
    fm_psi_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) (hψ₀ c)
  have hψc : Continuous (F.ψ t y) := (fm_cut_cont F.Rs).mul c3
  have w := fm_wt_cont j
  have hθ : 0 < F.θ t y := lt_of_lt_of_le (inv_pos.2 (zero_lt_one.trans_le hF.good.one_le_K)) (hF.box_θ t ht y).1
  -- the four functions
  have b1 : ∀ c, |wt j c * F.maxw t y c| ≤ 1 * C₁ * (ang c ^ (2 * k.q + 3) * Real.exp (-(b * ‖c‖ ^ 2))) :=
    fm_weight (n := 0) zero_le_one hG0 hG (by omega) (fun c => by
      rw [abs_of_nonneg (hG0 c), pow_zero, one_mul, one_mul]) j
  have i1 := (hA (fun c => wt j c * F.maxw t y c) (1 * C₁) (by positivity) (w.mul c2) b1).1
  have b2 : ∀ c, |wt j c * (F.maxw t y c * F.ψ₀ t y c)| ≤ k.K * ε * C₁ * (ang c ^ (2 * k.q + 3) * Real.exp (-(b * ‖c‖ ^ 2))) :=
    fm_weight (f := fun c => F.maxw t y c * F.ψ₀ t y c) (n := k.q) (by positivity) hG0 hG (by omega) (fun c => by
      rw [abs_mul, abs_of_nonneg (hG0 c)]
      refine (mul_le_mul_of_nonneg_left (hψ₀ c) (hG0 c)).trans (le_of_eq ?_)
      ring) j
  have i2 := (hA (fun c => wt j c * (F.maxw t y c * F.ψ₀ t y c)) (k.K * ε * C₁) (by positivity) (w.mul (c2.mul c3)) b2).1
  obtain ⟨i3, l3⟩ := hA (fun c => wt j c * (F.maxw t y c * (Real.exp (F.ψ t y c) - 1 - F.ψ t y c)))
    (k.K ^ 2 * Real.exp C₁ * ε ^ 2 * C₁) (by positivity)
    (w.mul (c2.mul (((Real.continuous_exp.comp hψc).sub continuous_const).sub hψc)))
    (fm_weight (f := fun c => F.maxw t y c * (Real.exp (F.ψ t y c) - 1 - F.ψ t y c)) (n := 2 * k.q) (by positivity) hG0 hG (by omega)
      (fun c => fm_alg2 (hG0 c) (p1 c).2.2.1 (hψ c)) j)
  have hr0 : 0 ≤ F.Rs⁻¹ := (inv_pos.2 hRs).le
  obtain ⟨i4, l4⟩ := hA' (fun c => wt j c * (F.maxw t y c * ((1 - Real.smoothTransition (2 - ‖c‖ / F.Rs)) * F.ψ₀ t y c)))
    (k.K * ε * (F.Rs⁻¹) ^ n * C₁) (by positivity)
    (w.mul (c2.mul ((continuous_const.sub (fm_cut_cont F.Rs)).mul c3)))
    (fm_weight (f := fun c => F.maxw t y c * ((1 - Real.smoothTransition (2 - ‖c‖ / F.Rs)) * F.ψ₀ t y c)) (n := k.q + n)
      (by positivity) hG0 hG le_rfl (fun c => fm_tail hK hε hRs (hG0 c) c (hψ₀ c)) j)
  have hsum : ∀ c, wt j c * F.gas t y c = wt j c * F.maxw t y c + wt j c * (F.maxw t y c * F.ψ₀ t y c) +
      wt j c * (F.maxw t y c * (Real.exp (F.ψ t y c) - 1 - F.ψ t y c)) -
      wt j c * (F.maxw t y c * ((1 - Real.smoothTransition (2 - ‖c‖ / F.Rs)) * F.ψ₀ t y c)) := fun c => by
    have e1 : F.gas t y c = F.maxw t y c * Real.exp (F.ψ t y c) := rfl
    have e2 : F.ψ t y c = Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c := rfl
    rw [e1]
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (F.ψ t y c) := ⟨_, rfl⟩
    rw [← hX, e2]
    ring
  have hI : ∫ c, wt j c * F.gas t y c = (∫ c, wt j c * F.maxw t y c) + (∫ c, wt j c * (F.maxw t y c * F.ψ₀ t y c)) +
      (∫ c, wt j c * (F.maxw t y c * (Real.exp (F.ψ t y c) - 1 - F.ψ t y c))) -
      ∫ c, wt j c * (F.maxw t y c * ((1 - Real.smoothTransition (2 - ‖c‖ / F.Rs)) * F.ψ₀ t y c)) := by
    have i12 : Integrable (fun c => wt j c * F.maxw t y c + wt j c * (F.maxw t y c * F.ψ₀ t y c)) := i1.add i2
    have i123 : Integrable (fun c => wt j c * F.maxw t y c + wt j c * (F.maxw t y c * F.ψ₀ t y c) +
        wt j c * (F.maxw t y c * (Real.exp (F.ψ t y c) - 1 - F.ψ t y c))) := i12.add i3
    rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_sub i123 i4]
    exact integral_congr_ae (Eventually.of_forall hsum)
  have hM : ∫ c, wt j c * F.maxw t y c = if j = none then F.ρ t y else 0 := fm_maxw_mom j (F.ρ t y) hθ
  have hd : F.defect j t y = (∫ c, wt j c * F.gas t y c) - (if j = none then F.ρ t y else 0) := rfl
  rw [hd, hI, hM, fm_orth ho j, add_zero]
  rw [show ∀ a u v : ℝ, a + u - v - a = u - v from fun a u v => by ring]
  have htri : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v => norm_sub_le u v
  exact (htri _ _).trans (add_le_add l3 l4)

/-- The power of the radius of the cut-off: `(1/R_*)^n ≤ δ^{-n} ε²` for `n b ≥ 2`. -/
private lemma fm_radius {b δ ε : ℝ} {n : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 2 ≤ b * n) :
    ((δ * ε ^ (-b))⁻¹) ^ n ≤ |δ⁻¹| ^ n * ε ^ 2 := by
  have h1 : (δ * ε ^ (-b))⁻¹ = δ⁻¹ * ε ^ b := by
    rw [mul_inv, Real.rpow_neg hε.le, inv_inv]
  have h2 : (ε ^ b) ^ n ≤ ε ^ 2 := by
    rw [← Real.rpow_natCast (ε ^ b) n, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by exact_mod_cast hn)
  rw [h1, mul_pow]
  have h3 : δ⁻¹ ^ n ≤ |δ⁻¹| ^ n := by
    rw [← abs_pow]
    exact le_abs_self _
  exact mul_le_mul h3 h2 (pow_nonneg (Real.rpow_nonneg hε.le _) _) (pow_nonneg (abs_nonneg _) _)

/-- If `ψ⁰` is orthogonal to the null space with the weight `M`, then (A3) holds up to `C ε²`. -/
theorem first_defect (K C₀ : ℝ) (q : ℕ) : ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (T ε : ℝ) (U : ℝ → ℝ → State)
    (F : Approx), ε ≤ ε₀ → IsPre k T ε U F →
    (∀ t ∈ Icc 0 (T / ε), ∀ y, OrthInv (F.maxw t y) (F.ψ₀ t y)) → ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ j,
      |F.defect j t y| ≤ C * ε ^ 2 ∧ |deriv (fun s => F.defect j s y) t| ≤ C * ε ^ 2 ∧ |deriv (F.defect j t) y| ≤ C * ε ^ 2 := by
  obtain ⟨C₁, hC₁, b, hb, hg⟩ := pre_gas K C₀ q
  obtain ⟨A, hA0, hA⟩ := fm_moment hb (2 * q + 3)
  have hC0 : 0 ≤ C₁ := zero_le_one.trans hC₁
  obtain ⟨X, hX⟩ : ∃ X, X = |K| ^ 2 * Real.exp C₁ * C₁ * A := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (C₁ + 1) * |K| * Real.exp C₁ * C₁ * A := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  refine ⟨X + Y + 1, by linarith only [hX0, hY0], fun k hk => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 / k.b ≤ n := exists_nat_ge _
  obtain ⟨A', hA'0, hA'⟩ := fm_moment hb (q + n + 1)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |K| * |k.δ⁻¹| ^ n * C₁ * A' := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  refine ⟨min (1 / 2) (1 / (Z + 1)), ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro T ε U F hε hF ho t ht y j
  have hs := hk
  obtain ⟨h1, h2, h3⟩ := hk
  subst h1 h2 h3
  have hKa : |k.K| = k.K := abs_of_nonneg (zero_le_one.trans hF.good.one_le_K)
  rw [hKa] at hX hY hZ
  have hε0 := hF.ε_pos
  have hR : F.Rs = k.δ * ε ^ (-k.b) := hF.radius
  have hRs : 0 < F.Rs := by
    rw [hR]
    exact mul_pos hF.good.δ_pos (Real.rpow_pos_of_pos hε0 _)
  have hnb : 2 ≤ k.b * n := by
    have h := (div_le_iff₀ hF.good.b_pos).1 hn
    linarith only [h]
  have hrad := fm_radius (δ := k.δ) hε0 hF.ε_le hnb
  rw [← hR] at hrad
  have hv := fm_value (n := n) hF hC₁ (fun F' hF' => hg k hs T ε U F' hF') hA hA' ht y (ho t ht y) hRs j
  obtain ⟨hd1, hd2⟩ := fm_derivs hF hC₁ (fun F' hF' => hg k hs T ε U F' hF') hA ht y j
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hZε : Z * ε ≤ 1 := by
    have h := (le_div_iff₀ (by linarith only [hZ0] : 0 < Z + 1)).1 (hε.trans (min_le_right _ _))
    nlinarith only [h, hε0]
  have hK0 : 0 ≤ k.K := zero_le_one.trans hF.good.one_le_K
  have htail : k.K * ε * (F.Rs⁻¹) ^ n * C₁ * A' ≤ ε ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ k.K * ε * C₁ * A')
    calc k.K * ε * (F.Rs⁻¹) ^ n * C₁ * A' = k.K * ε * C₁ * A' * (F.Rs⁻¹) ^ n := by ring
      _ ≤ _ := h
      _ = Z * ε * ε ^ 2 := by rw [hZ]; ring
      _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hZε hsq
      _ = ε ^ 2 := one_mul _
  have x1 : 0 ≤ X * ε ^ 2 := mul_nonneg hX0 hsq
  have y1 : 0 ≤ Y * ε ^ 2 := mul_nonneg hY0 hsq
  have ex : k.K ^ 2 * Real.exp C₁ * ε ^ 2 * C₁ * A = X * ε ^ 2 := by rw [hX]; ring
  have ey : (C₁ + 1) * k.K * Real.exp C₁ * ε ^ 2 * C₁ * A = Y * ε ^ 2 := by rw [hY]; ring
  rw [ex] at hv
  rw [ey] at hd1 hd2
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hv, htail, x1, y1]
  · linarith only [hd1, hsq, x1, y1]
  · linarith only [hd2, hsq, x1, y1]

end HilbertExpansion
