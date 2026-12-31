-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomDeriv

public import HilbertExpansion.Steps.FirstExp

public import HilbertExpansion.Steps.QuadRes

import Mathlib.Tactic

@[expose] public section

/-!
# The first term of the series: the error in the equation
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Scalar calculus -/

/-- The derivative of `T⁻¹ exp (-(3/2) log (2πΘ) - N/(2Θ) + P)` along a line. -/
private lemma fr_scalar {Tt Θ N P : ℝ → ℝ} {T' Θ' N' P' x : ℝ} (hT : HasDerivAt Tt T' x) (hΘ : HasDerivAt Θ Θ' x)
    (hN : HasDerivAt N N' x) (hP : HasDerivAt P P' x) (hT0 : 0 < Tt x) (hΘ0 : 0 < Θ x) :
    HasDerivAt (fun s => (Tt s)⁻¹ * Real.exp (-(3 / 2 * Real.log (2 * Real.pi * Θ s)) - N s / (2 * Θ s) + P s))
      ((Tt x)⁻¹ * Real.exp (-(3 / 2 * Real.log (2 * Real.pi * Θ x)) - N x / (2 * Θ x) + P x) *
        (-(T' / Tt x) - 3 / 2 * (Θ' / Θ x) + N x * Θ' / (2 * Θ x ^ 2) - N' / (2 * Θ x) + P')) x := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hT1 : Tt x ≠ 0 := hT0.ne'
  have hΘ1 : Θ x ≠ 0 := hΘ0.ne'
  have hπ1 : Real.pi ≠ 0 := hπ.ne'
  have h1 : HasDerivAt (fun s => (Tt s)⁻¹) (-T' / Tt x ^ 2) x := hT.fun_inv hT1
  have h2 : HasDerivAt (fun s => Real.log (2 * Real.pi * Θ s)) (2 * Real.pi * Θ' / (2 * Real.pi * Θ x)) x :=
    (hΘ.const_mul (2 * Real.pi)).log (mul_pos (mul_pos two_pos hπ) hΘ0).ne'
  have h3 : HasDerivAt (fun s => N s / (2 * Θ s)) ((N' * (2 * Θ x) - N x * (2 * Θ')) / (2 * Θ x) ^ 2) x :=
    hN.fun_div (hΘ.const_mul 2) (mul_pos two_pos hΘ0).ne'
  have h4 : HasDerivAt (fun s => -(3 / 2 * Real.log (2 * Real.pi * Θ s)) - N s / (2 * Θ s) + P s)
      (-(3 / 2 * (2 * Real.pi * Θ' / (2 * Real.pi * Θ x))) - (N' * (2 * Θ x) - N x * (2 * Θ')) / (2 * Θ x) ^ 2 + P') x :=
    ((h2.const_mul (3 / 2)).fun_neg.fun_sub h3).fun_add hP
  have h5 := h1.fun_mul h4.exp
  refine h5.congr_deriv ?_
  generalize Real.exp (-(3 / 2 * Real.log (2 * Real.pi * Θ x)) - N x / (2 * Θ x) + P x) = e
  field_simp
  ring

/-- The two partial derivatives of a function of class `C²`. -/
private lemma fr_partial {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    HasDerivAt (fun s => f s y) (deriv (fun s => f s y) t) t ∧ HasDerivAt (f t) (deriv (f t) y) y := by
  have hd : DifferentiableAt ℝ (Function.uncurry f) (t, y) := h.differentiableAt two_ne_zero
  have e1 : DifferentiableAt ℝ (fun s : ℝ => ((s, y) : ℝ × ℝ)) t := differentiableAt_fun_id.prodMk (differentiableAt_const y)
  have e2 : DifferentiableAt ℝ (fun z : ℝ => ((t, z) : ℝ × ℝ)) y := (differentiableAt_const t).prodMk differentiableAt_fun_id
  have h1 : DifferentiableAt ℝ (fun s => f s y) t := DifferentiableAt.comp t (g := Function.uncurry f) hd e1
  have h2 : DifferentiableAt ℝ (f t) y := DifferentiableAt.comp y (g := Function.uncurry f) hd e2
  exact ⟨h1.hasDerivAt, h2.hasDerivAt⟩

/-- The partial derivatives of a function of `((t, y), c)`. -/
private lemma fr_partial₃ {f : ℝ → ℝ → Vec3 → ℝ} {t y : ℝ} {c : Vec3}
    (h : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) ((t, y), c)) :
    HasDerivAt (fun s => f s y c) (deriv (fun s => f s y c) t) t ∧ HasDerivAt (fun z => f t z c) (deriv (fun z => f t z c) y) y ∧
      DifferentiableAt ℝ (f t y) c := by
  have hd : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) ((t, y), c) := h.differentiableAt one_ne_zero
  have e1 : DifferentiableAt ℝ (fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) t :=
    (differentiableAt_fun_id.prodMk (differentiableAt_const y)).prodMk (differentiableAt_const c)
  have e2 : DifferentiableAt ℝ (fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) y :=
    ((differentiableAt_const t).prodMk differentiableAt_fun_id).prodMk (differentiableAt_const c)
  have e3 : DifferentiableAt ℝ (fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) c :=
    (differentiableAt_const ((t, y) : ℝ × ℝ)).prodMk differentiableAt_fun_id
  have h1 : DifferentiableAt ℝ (fun s => f s y c) t :=
    DifferentiableAt.comp t (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) hd e1
  have h2 : DifferentiableAt ℝ (fun z => f t z c) y :=
    DifferentiableAt.comp y (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) hd e2
  have h3 : DifferentiableAt ℝ (f t y) c :=
    DifferentiableAt.comp c (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) hd e3
  exact ⟨h1.hasDerivAt, h2.hasDerivAt, h3⟩

private lemma fr_line (c e : Vec3) : HasDerivAt (fun s : ℝ => c + s • e) e 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add c
  rw [one_smul] at h
  exact h

private lemma fr_line_zero (c e : Vec3) : c + (0 : ℝ) • e = c := by rw [zero_smul, add_zero]

/-- The derivative of a function of the velocity along a line. -/
private lemma fr_dir {g : Vec3 → ℝ} {c : Vec3} (hg : DifferentiableAt ℝ g c) (e : Vec3) :
    HasDerivAt (fun s : ℝ => g (c + s • e)) (fderiv ℝ g c e) 0 :=
  hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (fr_line c e) (fr_line_zero c e).symm

private lemma fr_inner (c : Vec3) : inner ℝ c e1 = c 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e1, stdBasis]

private lemma fr_norm_sq (c : Vec3) : HasDerivAt (fun s : ℝ => ‖c + s • e1‖ ^ 2) (2 * c 0) 0 := by
  have h : HasDerivAt (fun s : ℝ => ‖c + s • e1‖ ^ 2) (2 * inner ℝ (c + (0 : ℝ) • e1) e1) 0 := (fr_line c e1).norm_sq
  rw [fr_line_zero, fr_inner] at h
  exact h

/-! ### The weight -/

private lemma fr_coord_le (c : Vec3) : |c 0| ≤ ang c := by
  have h1 : |c 0| ≤ ‖c‖ := by
    have h := PiLp.norm_apply_le c 0
    rwa [Real.norm_eq_abs] at h
  have h2 : ‖c‖ ≤ ang c := by
    have h : |‖c‖| ≤ Real.sqrt (1 + ‖c‖ ^ 2) := Real.abs_le_sqrt (by linarith)
    rw [abs_of_nonneg (norm_nonneg c)] at h
    exact h
  exact h1.trans h2

private lemma fr_one_le_ang (c : Vec3) : 1 ≤ ang c := by
  have h : |(1 : ℝ)| ≤ Real.sqrt (1 + ‖c‖ ^ 2) := Real.abs_le_sqrt (by nlinarith only [sq_nonneg ‖c‖])
  rw [abs_one] at h
  exact h

/-! ### The cut-off -/

private lemma fr_st_contDiff : ContDiff ℝ 1 Real.smoothTransition := by
  first
    | exact Real.smoothTransition.contDiff (n := 1)
    | exact_mod_cast Real.smoothTransition.contDiff (n := 1)
    | fun_prop

private lemma fr_st_deriv : ∃ D ≥ (0 : ℝ), ∀ x, |deriv Real.smoothTransition x| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) := fr_st_contDiff.continuous_deriv_one
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    rw [h.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · rcases lt_or_ge 1 x with h1 | h1
    · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [eventually_gt_nhds h1] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      rw [h.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · have h := hD x (Set.mem_Icc.2 ⟨hx, h1⟩)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)

/-- The derivative of the cut-off along a line, for a radius of at least one. -/
private lemma fr_cut {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x, |deriv Real.smoothTransition x| ≤ D) {Rs : ℝ} (hR : 1 ≤ Rs) (c e : Vec3) :
    ∃ d : ℝ, |d| ≤ D * ‖e‖ ∧ HasDerivAt (fun s : ℝ => Real.smoothTransition (2 - ‖c + s • e‖ / Rs)) d 0 := by
  have hR0 : 0 < Rs := by linarith
  have hl := fr_line c e
  by_cases hc : ‖c‖ < Rs
  · refine ⟨0, by rw [abs_zero]; exact mul_nonneg hD0 (norm_nonneg e), ?_⟩
    have hcont : ContinuousAt (fun s : ℝ => ‖c + s • e‖) 0 := hl.continuousAt.norm
    have hlt : ‖c + (0 : ℝ) • e‖ < Rs := by rw [fr_line_zero]; exact hc
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖c + s • e‖ < Rs := hcont.eventually (eventually_lt_nhds hlt)
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    refine Real.smoothTransition.one_of_one_le ?_
    have h := (div_lt_one hR0).2 hs
    linarith
  · have hne : c + (0 : ℝ) • e ≠ 0 := by
      intro h
      rw [fr_line_zero] at h
      apply hc
      rw [h, norm_zero]
      exact hR0
    have hn := (hl.differentiableAt.norm ℝ hne).hasDerivAt
    obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = deriv (fun s : ℝ => ‖c + s • e‖) 0 := ⟨_, rfl⟩
    rw [← hN'] at hn
    have hlip : ∀ s : ℝ, ‖‖c + s • e‖ - ‖c + (0 : ℝ) • e‖‖ ≤ ‖e‖ * ‖s - 0‖ := by
      intro s
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [fr_line_zero, add_sub_cancel_left, norm_smul, sub_zero, mul_comm]
    have hNb : |N'| ≤ ‖e‖ := by
      have h := hn.le_of_lip' (norm_nonneg e) (Eventually.of_forall hlip)
      rwa [Real.norm_eq_abs] at h
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖c + (0 : ℝ) • e‖ / Rs))
        (2 - ‖c + (0 : ℝ) • e‖ / Rs) := (fr_st_contDiff.differentiable one_ne_zero _).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (2 - ‖c + s • e‖ / Rs))
        (deriv Real.smoothTransition (2 - ‖c + (0 : ℝ) • e‖ / Rs) * -(N' / Rs)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := Real.smoothTransition) (h := fun s : ℝ => 2 - ‖c + s • e‖ / Rs) hst
        ((hn.div_const Rs).const_sub 2)
    refine ⟨_, ?_, h2⟩
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hR0]
    exact mul_le_mul (hD _) ((div_le_self (abs_nonneg _) hR).trans hNb) (div_nonneg (abs_nonneg _) hR0.le) hD0

/-! ### The function `F` as one exponential -/

private lemma fr_gas (F : Approx) (t y : ℝ) (c : Vec3) (hθ : 0 < F.θ t y) :
    F.gas t y c = (F.τ t y)⁻¹ * Real.exp (-(3 / 2 * Real.log (2 * Real.pi * F.θ t y)) - ‖c‖ ^ 2 / (2 * F.θ t y) + F.ψ t y c) := by
  have hpos : 0 < 2 * Real.pi * F.θ t y := mul_pos (mul_pos two_pos Real.pi_pos) hθ
  have e : -(3 / 2 * Real.log (2 * Real.pi * F.θ t y)) - ‖c‖ ^ 2 / (2 * F.θ t y) + F.ψ t y c =
      Real.log (2 * Real.pi * F.θ t y) * (-(3 : ℝ) / 2) + -‖c‖ ^ 2 / (2 * F.θ t y) + F.ψ t y c := by ring
  rw [e, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hpos]
  unfold Approx.gas Approx.maxw Approx.ρ maxwellian
  rw [sub_zero]
  ring

/-! ### The equations of Euler -/

private lemma fr_euler {T m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hG : FlowUnit T m B K U G X) {χ₁ χ₄ : Vec3 → ℝ}
    {ε : ℝ} (hε : 0 < ε) (Rs : ℝ) {F : Approx} (hF : F = firstApprox G χ₁ χ₄ ε Rs) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    deriv (fun s => F.θ s y) t = -(2 / 3) * (F.θ t y / F.τ t y) * deriv (F.u t) y ∧
      F.acc t y = -((deriv (F.θ t) y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2) := by
  subst hF
  obtain ⟨ht0, ht1⟩ := Set.mem_Icc.1 ht
  have ht' : ε * t ∈ Icc 0 T := by
    refine Set.mem_Icc.2 ⟨mul_nonneg hε.le ht0, ?_⟩
    have h := (le_div_iff₀ hε).1 ht1
    linarith only [h, mul_comm t ε]
  have hut : deriv (fun s => G.u (ε * s) (ε * y)) t = ε * deriv (fun s => G.u s (ε * y)) (ε * t) :=
    deriv_comp_mul_left ε (fun s => G.u s (ε * y)) t
  have hθt : deriv (fun s => G.θ (ε * s) (ε * y)) t = ε * deriv (fun s => G.θ s (ε * y)) (ε * t) :=
    deriv_comp_mul_left ε (fun s => G.θ s (ε * y)) t
  have huy : deriv (fun z => G.u (ε * t) (ε * z)) y = ε * deriv (G.u (ε * t)) (ε * y) :=
    deriv_comp_mul_left ε (G.u (ε * t)) y
  have hθy : deriv (fun z => G.θ (ε * t) (ε * z)) y = ε * deriv (G.θ (ε * t)) (ε * y) :=
    deriv_comp_mul_left ε (G.θ (ε * t)) y
  have hτy : deriv (fun z => G.τ (ε * t) (ε * z)) y = ε * deriv (G.τ (ε * t)) (ε * y) :=
    deriv_comp_mul_left ε (G.τ (ε * t)) y
  have hτ0 : G.τ (ε * t) (ε * y) ≠ 0 := (lt_of_lt_of_le hG.m_pos (hG.box_τ _ ht' (ε * y)).1).ne'
  have hen : deriv (fun s => G.θ s (ε * y)) (ε * t) =
      -(2 / 3) * (G.θ (ε * t) (ε * y) / G.τ (ε * t) (ε * y)) * deriv (G.u (ε * t)) (ε * y) := by
    have h := hG.energy _ ht' (ε * y)
    first
      | exact h
      | (simp only [Ref.pres, Ref.a] at h; rw [h]; ring)
  have hquot : deriv (fun z => G.θ (ε * t) z / G.τ (ε * t) z) (ε * y) =
      (deriv (G.θ (ε * t)) (ε * y) * G.τ (ε * t) (ε * y) - G.θ (ε * t) (ε * y) * deriv (G.τ (ε * t)) (ε * y)) /
        G.τ (ε * t) (ε * y) ^ 2 :=
    ((fr_partial (hG.smooth_θ _ ht' (ε * y))).2.fun_div (fr_partial (hG.smooth_τ _ ht' (ε * y))).2 hτ0).deriv
  have hmo : deriv (fun s => G.u s (ε * y)) (ε * t) + deriv (fun z => G.θ (ε * t) z / G.τ (ε * t) z) (ε * y) = 0 := by
    have h := hG.momentum _ ht' (ε * y)
    first
      | exact h
      | (simp only [Ref.r₀, Ref.pres] at h; linarith only [h])
      | (unfold Ref.r₀ Ref.pres at h; linarith only [h])
  rw [hquot] at hmo
  constructor
  · change deriv (fun s => G.θ (ε * s) (ε * y)) t = -(2 / 3) * (G.θ (ε * t) (ε * y) / G.τ (ε * t) (ε * y)) *
      deriv (fun z => G.u (ε * t) (ε * z)) y
    rw [hθt, huy, hen]
    ring
  · change deriv (fun s => G.u (ε * s) (ε * y)) t = -((deriv (fun z => G.θ (ε * t) (ε * z)) y * G.τ (ε * t) (ε * y) -
      G.θ (ε * t) (ε * y) * deriv (fun z => G.τ (ε * t) (ε * z)) y) / G.τ (ε * t) (ε * y) ^ 2)
    rw [hut, hθy, hτy]
    linear_combination ε * hmo

/-- `D log M` by the equations of Euler. -/
private lemma fr_alg {τ θ r a τy θy θt ut c0 n : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) (hr : r = τ⁻¹) (hen : θt = -(2 / 3) * (θ / τ) * a)
    (hmo : ut = -((θy * τ - θ * τy) / τ ^ 2)) :
    (-(a / τ) - 3 / 2 * (θt / θ) + n * θt / (2 * θ ^ 2)) + r * c0 * (-(τy / τ) - 3 / 2 * (θy / θ) + n * θy / (2 * θ ^ 2)) -
        (ut + c0 * (r * a)) * (-(2 * c0 / (2 * θ))) =
      r * a * (c0 ^ 2 - n / 3) / θ + r * θy / θ ^ 2 * (c0 * (n / 2 - 5 / 2 * θ)) := by
  subst hr hen hmo
  have h1 := hτ.ne'
  have h2 := hθ.ne'
  field_simp
  ring

/-! ### The residual -/

/-- The residual without the collision term, divided by `F`. -/
private lemma fr_split {F : Approx} {t y D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x, |deriv Real.smoothTransition x| ≤ D) (hR : 1 ≤ F.Rs)
    (c : Vec3) (hτ : ContDiffAt ℝ 2 (Function.uncurry F.τ) (t, y)) (hθ : ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, y))
    (hτ0 : 0 < F.τ t y) (hθ0 : 0 < F.θ t y) (hmass : deriv (fun s => F.τ s y) t = deriv (F.u t) y)
    (hen : deriv (fun s => F.θ s y) t = -(2 / 3) * (F.θ t y / F.τ t y) * deriv (F.u t) y)
    (hmo : F.acc t y = -((deriv (F.θ t) y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2))
    (hψ : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) ((t, y), c))
    (hg : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c)) :
    ∃ η d : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ |d| ≤ D * ‖e1‖ ∧ F.residual t y c =
      F.gas t y c * (η * deriv (fun s => F.ψ₀ s y c) t + F.ρ t y * c 0 * (η * deriv (fun z => F.ψ₀ t z c) y) -
        (F.acc t y + c 0 * (F.ρ t y * deriv (F.u t) y)) * (d * F.ψ₀ t y c + η * fderiv ℝ (F.ψ₀ t y) c e1)) +
      F.gas t y c * (F.ρ t y * deriv (F.u t) y * (c 0 ^ 2 - ‖c‖ ^ 2 / 3) / F.θ t y +
        F.ρ t y * deriv (F.θ t) y / F.θ t y ^ 2 * (c 0 * (‖c‖ ^ 2 / 2 - 5 / 2 * F.θ t y))) - Q (F.gas t y) c := by
  obtain ⟨d, hd, hcut⟩ := fr_cut hD0 hD hR c e1
  obtain ⟨hτt, hτy⟩ := fr_partial hτ
  obtain ⟨hθt, hθy⟩ := fr_partial hθ
  obtain ⟨hψt, hψy, hψc⟩ := fr_partial₃ hψ
  obtain ⟨-, -, hgc⟩ := fr_partial₃ hg
  refine ⟨Real.smoothTransition (2 - ‖c‖ / F.Rs), d, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, hd, ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.smoothTransition (2 - ‖c‖ / F.Rs) := ⟨_, rfl⟩
  rw [← hη]
  -- the derivative in the time
  have kt : HasDerivAt (fun s => F.gas s y c) (F.gas t y c * (-(deriv (fun s => F.τ s y) t / F.τ t y) -
      3 / 2 * (deriv (fun s => F.θ s y) t / F.θ t y) + ‖c‖ ^ 2 * deriv (fun s => F.θ s y) t / (2 * F.θ t y ^ 2) - 0 / (2 * F.θ t y) +
      η * deriv (fun s => F.ψ₀ s y c) t)) t := by
    have hP : HasDerivAt (fun s => F.ψ s y c) (η * deriv (fun s => F.ψ₀ s y c) t) t := by
      rw [hη]
      exact hψt.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))
    have h := fr_scalar hτt hθt (hasDerivAt_const t (‖c‖ ^ 2)) hP hτ0 hθ0
    rw [← fr_gas F t y c hθ0] at h
    refine h.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ s in 𝓝 t, 0 < F.θ s y := hθt.continuousAt.eventually (eventually_gt_nhds hθ0)
    filter_upwards [hev] with s hs
    exact fr_gas F s y c hs
  -- the derivative in the mass coordinate
  have ky : HasDerivAt (fun z => F.gas t z c) (F.gas t y c * (-(deriv (F.τ t) y / F.τ t y) -
      3 / 2 * (deriv (F.θ t) y / F.θ t y) + ‖c‖ ^ 2 * deriv (F.θ t) y / (2 * F.θ t y ^ 2) - 0 / (2 * F.θ t y) +
      η * deriv (fun z => F.ψ₀ t z c) y)) y := by
    have hP : HasDerivAt (fun z => F.ψ t z c) (η * deriv (fun z => F.ψ₀ t z c) y) y := by
      rw [hη]
      exact hψy.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))
    have h := fr_scalar hτy hθy (hasDerivAt_const y (‖c‖ ^ 2)) hP hτ0 hθ0
    rw [← fr_gas F t y c hθ0] at h
    refine h.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ z in 𝓝 y, 0 < F.θ t z := hθy.continuousAt.eventually (eventually_gt_nhds hθ0)
    filter_upwards [hev] with z hz
    exact fr_gas F t z c hz
  -- the derivative in the velocity
  have kc : fderiv ℝ (F.gas t y) c e1 = F.gas t y c * (-(0 / F.τ t y) - 3 / 2 * (0 / F.θ t y) + ‖c‖ ^ 2 * 0 / (2 * F.θ t y ^ 2) -
      2 * c 0 / (2 * F.θ t y) + (d * F.ψ₀ t y c + η * fderiv ℝ (F.ψ₀ t y) c e1)) := by
    have hP : HasDerivAt (fun s : ℝ => F.ψ t y (c + s • e1)) (d * F.ψ₀ t y c + η * fderiv ℝ (F.ψ₀ t y) c e1) 0 := by
      have h : HasDerivAt (fun s : ℝ => Real.smoothTransition (2 - ‖c + s • e1‖ / F.Rs) * F.ψ₀ t y (c + s • e1))
          (d * F.ψ₀ t y (c + (0 : ℝ) • e1) +
            Real.smoothTransition (2 - ‖c + (0 : ℝ) • e1‖ / F.Rs) * fderiv ℝ (F.ψ₀ t y) c e1) 0 :=
        hcut.fun_mul (fr_dir hψc e1)
      rw [fr_line_zero, ← hη] at h
      exact h
    have h := fr_scalar (hasDerivAt_const (0 : ℝ) (F.τ t y)) (hasDerivAt_const (0 : ℝ) (F.θ t y)) (fr_norm_sq c) hP hτ0 hθ0
    have hfun : (fun s : ℝ => F.gas t y (c + s • e1)) = fun s : ℝ => (F.τ t y)⁻¹ *
        Real.exp (-(3 / 2 * Real.log (2 * Real.pi * F.θ t y)) - ‖c + s • e1‖ ^ 2 / (2 * F.θ t y) + F.ψ t y (c + s • e1)) := by
      funext s
      exact fr_gas F t y (c + s • e1) hθ0
    have h' := fr_dir hgc e1
    rw [hfun] at h'
    have hu := h'.unique h
    simp only [fr_line_zero] at hu
    rw [← fr_gas F t y c hθ0] at hu
    exact hu
  have halg := fr_alg (c0 := c 0) (n := ‖c‖ ^ 2) hτ0 hθ0 (rfl : F.ρ t y = (F.τ t y)⁻¹) hen hmo
  have hres : F.residual t y c = deriv (fun s => F.gas s y c) t + F.ρ t y * c 0 * deriv (fun z => F.gas t z c) y -
      (F.acc t y + c 0 * (F.ρ t y * deriv (F.u t) y)) * fderiv ℝ (F.gas t y) c e1 - Q (F.gas t y) c := rfl
  rw [hres, kt.deriv, ky.deriv, kc, hmass]
  linear_combination (F.gas t y c) * halg

/-- The terms with `ψ`. -/
private lemma fr_small {ε A K C₁ D N η d r c0 ac uy p pe pt py : ℝ} (hε : 0 ≤ ε) (hA : 1 ≤ A) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hd : |d| ≤ D) (hr : |r| ≤ K) (hc : |c0| ≤ A) (hac : |ac| ≤ K * ε)
    (huy : |uy| ≤ K * ε) (hp : |p| ≤ C₁ * ε * A ^ 3) (hpe : |pe| ≤ C₁ * ε * A ^ 3 * N) (hpt : |pt| ≤ C₁ * ε ^ 2 * A ^ 3)
    (hpy : |py| ≤ C₁ * ε ^ 2 * A ^ 3) :
    |η * pt + r * c0 * (η * py) - (ac + c0 * (r * uy)) * (d * p + η * pe)| ≤
      (C₁ + K * C₁ + (K + K * K) * ((D + N) * C₁)) * ε ^ 2 * A ^ 8 := by
  have hA0 : 0 ≤ A := by linarith
  have h3 : A ^ 3 ≤ A ^ 8 := pow_le_pow_right₀ hA (by norm_num)
  have h4 : A ^ 4 ≤ A ^ 8 := pow_le_pow_right₀ hA (by norm_num)
  have hη : |η| ≤ 1 := by rw [abs_of_nonneg hη0]; exact hη1
  have hP : 0 ≤ C₁ * ε ^ 2 * A ^ 3 := by positivity
  have hP' : 0 ≤ C₁ * ε * A ^ 3 := by positivity
  have b1 : |η * pt| ≤ C₁ * ε ^ 2 * A ^ 3 := by
    rw [abs_mul]
    calc |η| * |pt| ≤ 1 * (C₁ * ε ^ 2 * A ^ 3) := mul_le_mul hη hpt (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b1' : |η * py| ≤ C₁ * ε ^ 2 * A ^ 3 := by
    rw [abs_mul]
    calc |η| * |py| ≤ 1 * (C₁ * ε ^ 2 * A ^ 3) := mul_le_mul hη hpy (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have b2 : |r * c0 * (η * py)| ≤ K * A * (C₁ * ε ^ 2 * A ^ 3) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hr hc (abs_nonneg _) hK) b1' (abs_nonneg _) (mul_nonneg hK hA0)
  have b3 : |c0 * (r * uy)| ≤ A * (K * (K * ε)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hc (mul_le_mul hr huy (abs_nonneg _) hK) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA0
  have b4 : |ac + c0 * (r * uy)| ≤ (K + K * K) * ε * A := by
    have h := abs_add_le ac (c0 * (r * uy))
    have h' : K * ε * 1 ≤ K * ε * A := mul_le_mul_of_nonneg_left hA (mul_nonneg hK hε)
    calc |ac + c0 * (r * uy)| ≤ K * ε * A + A * (K * (K * ε)) := by linarith only [h, h', hac, b3]
      _ = _ := by ring
  have b5 : |d * p + η * pe| ≤ (D + N) * C₁ * ε * A ^ 3 := by
    have h := abs_add_le (d * p) (η * pe)
    have h1 : |d * p| ≤ D * (C₁ * ε * A ^ 3) := by
      rw [abs_mul]
      exact mul_le_mul hd hp (abs_nonneg _) hD
    have h2 : |η * pe| ≤ 1 * (C₁ * ε * A ^ 3 * N) := by
      rw [abs_mul]
      exact mul_le_mul hη hpe (abs_nonneg _) zero_le_one
    calc |d * p + η * pe| ≤ D * (C₁ * ε * A ^ 3) + 1 * (C₁ * ε * A ^ 3 * N) := by linarith only [h, h1, h2]
      _ = _ := by ring
  have b6 : |(ac + c0 * (r * uy)) * (d * p + η * pe)| ≤ (K + K * K) * ((D + N) * C₁) * ε ^ 2 * A ^ 4 := by
    rw [abs_mul]
    calc |ac + c0 * (r * uy)| * |d * p + η * pe| ≤ ((K + K * K) * ε * A) * ((D + N) * C₁ * ε * A ^ 3) :=
          mul_le_mul b4 b5 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t1 : C₁ * ε ^ 2 * A ^ 3 ≤ C₁ * ε ^ 2 * A ^ 8 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have t2 : K * C₁ * ε ^ 2 * A ^ 4 ≤ K * C₁ * ε ^ 2 * A ^ 8 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have t3 : (K + K * K) * ((D + N) * C₁) * ε ^ 2 * A ^ 4 ≤ (K + K * K) * ((D + N) * C₁) * ε ^ 2 * A ^ 8 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have b2' : |r * c0 * (η * py)| ≤ K * C₁ * ε ^ 2 * A ^ 4 := by
    calc |r * c0 * (η * py)| ≤ K * A * (C₁ * ε ^ 2 * A ^ 3) := b2
      _ = _ := by ring
  have s1 := abs_sub (η * pt + r * c0 * (η * py)) ((ac + c0 * (r * uy)) * (d * p + η * pe))
  have s2 := abs_add_le (η * pt) (r * c0 * (η * py))
  calc |η * pt + r * c0 * (η * py) - (ac + c0 * (r * uy)) * (d * p + η * pe)|
      ≤ C₁ * ε ^ 2 * A ^ 8 + K * C₁ * ε ^ 2 * A ^ 8 + (K + K * K) * ((D + N) * C₁) * ε ^ 2 * A ^ 8 := by
        linarith only [s1, s2, b1, b2', b6, t1, t2, t3]
    _ = _ := by ring

/-- The last step: the two errors together. -/
private lemma fr_final {R g E S L q C₂ C₃ ε I W : ℝ} (hg : 0 ≤ g) (hW : 0 ≤ W) (hI : 0 ≤ I) (hR : R = g * E + g * S - q) (hL : L = -S)
    (hE : |E| ≤ C₃ * ε ^ 2 * W) (hq : |q + g * L| ≤ C₂ * (ε ^ 2 + I) * W * g) :
    |R| ≤ (C₂ + |C₃|) * (ε ^ 2 + I) * W * g := by
  have e : R = g * E - (q + g * L) := by rw [hR, hL]; ring
  have h1 : |g * E| ≤ g * (|C₃| * (ε ^ 2 + I) * W) := by
    rw [abs_mul, abs_of_nonneg hg]
    refine mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right ?_ hW)) hg
    exact mul_le_mul (le_abs_self C₃) (by linarith only [hI]) (sq_nonneg ε) (abs_nonneg C₃)
  have h2 := abs_sub (g * E) (q + g * L)
  rw [e]
  calc |g * E - (q + g * L)| ≤ g * (|C₃| * (ε ^ 2 + I) * W) + C₂ * (ε ^ 2 + I) * W * g := by linarith only [h1, h2, hq]
    _ = _ := by ring

/-- The radius of the cut-off is at least one for small `ε`. -/
private lemma fr_radius (k : Consts) : ∃ e ∈ Ioo (0 : ℝ) 1, k.Good → ∀ ε : ℝ, 0 < ε → ε ≤ e → 1 ≤ k.δ * k.R ε := by
  by_cases hk : k.Good
  · have hb := hk.b_pos
    have hδ := hk.δ_pos
    refine ⟨min (1 / 2) (k.δ ^ (1 / k.b)), Set.mem_Ioo.2 ⟨lt_min (by norm_num) (Real.rpow_pos_of_pos hδ _),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, fun _ ε hε hle => ?_⟩
    have h1 : ε ^ k.b ≤ (k.δ ^ (1 / k.b)) ^ k.b := Real.rpow_le_rpow hε.le (hle.trans (min_le_right _ _)) hb.le
    rw [← Real.rpow_mul hδ.le, one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one] at h1
    have h2 : k.R ε = (ε ^ k.b)⁻¹ := Real.rpow_neg hε.le k.b
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε _), one_mul]
    exact h1
  · exact ⟨1 / 2, Set.mem_Ioo.2 ⟨by norm_num, by norm_num⟩, fun h => absurd h hk⟩

/-- The series up to the first order solves the equation up to `C ε²` for `|c| < R_*/2`, and up to `C ε` for all `c`. -/
theorem first_res {T m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hG : FlowUnit T m B K U G X) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution 3 zeta₁ χ₁) (h₄ : IsLinSolution 3 zeta₄ χ₄) (K' C₀ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K' C₀ 8 → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, IsPre k T ε U (firstApprox G χ₁ χ₄ ε (k.δ * k.R ε)) → ∀ t ∈ Icc 0 (T / ε), ∀ y c,
      |(firstApprox G χ₁ χ₄ ε (k.δ * k.R ε)).residual t y c| ≤ C * (ε ^ 2 + (if k.δ * k.R ε / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ k.q *
        (firstApprox G χ₁ χ₄ ε (k.δ * k.R ε)).gas t y c := by
  obtain ⟨C₁, hC₁, hexp⟩ := first_exp hG h₁ h₄
  obtain ⟨C₂, hC₂, hquad⟩ := quad_res K' C₀ (q := 8) 3 (by norm_num) C₁
  obtain ⟨Cg, -, β, -, hpg⟩ := pre_gas K' C₀ 8
  obtain ⟨D, hD0, hD⟩ := fr_st_deriv
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = C₁ + K' * C₁ + (K' + K' * K') * ((D * ‖e1‖ + ‖e1‖) * C₁) := ⟨_, rfl⟩
  refine ⟨C₂ + |C₃|, by linarith only [hC₂, abs_nonneg C₃], fun k hk => ?_⟩
  obtain ⟨ea, hea, hquad'⟩ := hquad k hk
  obtain ⟨eb, heb, hrad⟩ := fr_radius k
  obtain ⟨hea0, hea1⟩ := Set.mem_Ioo.1 hea
  obtain ⟨heb0, heb1⟩ := Set.mem_Ioo.1 heb
  refine ⟨min ea eb, Set.mem_Ioo.2 ⟨lt_min hea0 heb0, lt_of_le_of_lt (min_le_left _ _) hea1⟩, fun ε hε hpre t ht y c => ?_⟩
  obtain ⟨hε0, hεle⟩ := Set.mem_Ioc.1 hε
  have hε1 : ε ≤ 1 := hpre.ε_le
  have hεI : ε ∈ Ioc (0 : ℝ) 1 := Set.mem_Ioc.2 ⟨hε0, hε1⟩
  have hkK : k.K = K' := hk.1
  have hkq : k.q = 8 := hk.2.2
  have hK1 : 1 ≤ K' := by rw [← hkK]; exact hpre.good.one_le_K
  have hK0 : 0 < K' := by linarith only [hK1]
  have hRs : 1 ≤ k.δ * k.R ε := hrad hpre.good ε hε0 (hεle.trans (min_le_right _ _))
  obtain ⟨F, hF⟩ : ∃ F : Approx, F = firstApprox G χ₁ χ₄ ε (k.δ * k.R ε) := ⟨_, rfl⟩
  have hFR : F.Rs = k.δ * k.R ε := by rw [hF]; rfl
  -- the bounds for the first term of the series
  have hbd : ExpBound C₁ ε 3 F (t, y) := by
    rw [hF]
    exact (hexp ε hεI (k.δ * k.R ε) t ht y).1.self_of_nhds
  obtain ⟨heu1, heu2⟩ := fr_euler hG hε0 (k.δ * k.R ε) hF ht y
  have hlin := (first_lin hG h₁ h₄ hεI (k.δ * k.R ε) hF ht y).1 c
  rw [← hF] at hpre ⊢
  have hψ0 : ∀ w, |F.ψ₀ t y w| ≤ C₁ * ε * ang w ^ 3 := fun w =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd w).2.1
  have hq := hquad' T ε U F (hεle.trans (min_le_left _ _)) hpre t ht y hψ0 c
  rw [hFR] at hq
  obtain ⟨hgd, hg0, -⟩ := (hpg k hk T ε U F hpre t ht y).self_of_nhds c
  -- the fields
  have hτb := hpre.box_τ t ht y
  have hθb := hpre.box_θ t ht y
  have hub := hpre.first_u t ht y
  rw [hkK] at hτb hθb hub
  have hKi : 0 < K'⁻¹ := inv_pos.2 hK0
  have hτ0 : 0 < F.τ t y := lt_of_lt_of_le hKi hτb.1
  have hθ0 : 0 < F.θ t y := lt_of_lt_of_le hKi hθb.1
  have hρ : |F.ρ t y| ≤ K' := by
    have h : (F.τ t y)⁻¹ ≤ K' := by
      have h' := inv_anti₀ hKi hτb.1
      rwa [inv_inv] at h'
    have h'' : |(F.τ t y)⁻¹| ≤ K' := by rw [abs_of_pos (inv_pos.2 hτ0)]; exact h
    exact h''
  obtain ⟨hψs, hψ1, hψt, hψy⟩ := hbd c
  obtain ⟨η, d, hη0, hη1, hd, hres⟩ := fr_split hD0 hD (by rw [hFR]; exact hRs) c (hpre.smooth_τ t ht y) (hpre.smooth_θ t ht y)
    hτ0 hθ0 (hpre.mass t ht y) heu1 heu2 hψs hgd
  have hA := fr_one_le_ang c
  have hpe : |fderiv ℝ (F.ψ₀ t y) c e1| ≤ C₁ * ε * ang c ^ 3 * ‖e1‖ := by
    have h := (fderiv ℝ (F.ψ₀ t y) c).le_opNorm e1
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hψ1
  have hE := fr_small hε0.le hA hK0.le (by linarith only [hC₁]) (mul_nonneg hD0 (norm_nonneg e1)) (norm_nonneg e1) hη0 hη1 hd hρ
    (fr_coord_le c) hub.1 hub.2 (hψ0 c) hpe hψt hψy
  rw [← hC₃] at hE
  rw [hkq] at hq ⊢
  have hI : 0 ≤ (if k.δ * k.R ε / 2 ≤ ‖c‖ then ε else 0) := by
    split_ifs
    · exact hε0.le
    · exact le_rfl
  exact fr_final hg0.le (pow_nonneg (by linarith only [hA]) 8) hI hres hlin hE hq

end HilbertExpansion
