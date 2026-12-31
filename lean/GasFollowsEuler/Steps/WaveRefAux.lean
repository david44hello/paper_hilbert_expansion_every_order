-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface


public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-! Auxiliary lemmas for `WaveRef`: calculus of functions of `(t, y)` and one smooth wave. -/

namespace GasFollowsEuler.WaveAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Derivatives of functions of `(t, y)` for `t > s₀` -/

/-- The first and second derivatives of `f` for the times `t > s₀`. -/
structure D2 (s₀ : ℝ) (f ft fy ftt fty fyy : ℝ → ℝ → ℝ) : Prop where
  ht : ∀ t > s₀, ∀ y, HasDerivAt (fun s => f s y) (ft t y) t
  hy : ∀ t > s₀, ∀ y, HasDerivAt (f t) (fy t y) y
  htt : ∀ t > s₀, ∀ y, HasDerivAt (fun s => ft s y) (ftt t y) t
  hty : ∀ t > s₀, ∀ y, HasDerivAt (fun s => fy s y) (fty t y) t
  hyy : ∀ t > s₀, ∀ y, HasDerivAt (fy t) (fyy t y) y

theorem D2.mono {s₀ s₁ : ℝ} {f ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy) (hs : s₀ ≤ s₁) :
    D2 s₁ f ft fy ftt fty fyy :=
  ⟨fun t ht => h.ht t (lt_of_le_of_lt hs ht), fun t ht => h.hy t (lt_of_le_of_lt hs ht),
    fun t ht => h.htt t (lt_of_le_of_lt hs ht), fun t ht => h.hty t (lt_of_le_of_lt hs ht),
    fun t ht => h.hyy t (lt_of_le_of_lt hs ht)⟩

theorem D2.congr {s₀ : ℝ} {f g ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy)
    (hg : ∀ t > s₀, ∀ y, g t y = f t y) : D2 s₀ g ft fy ftt fty fyy := by
  refine ⟨fun t ht y => ?_, fun t ht y => ?_, h.htt, h.hty, h.hyy⟩
  · refine (h.ht t ht y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using hg s hs y
  · have : g t = f t := funext (hg t ht)
    rw [this]; exact h.hy t ht y

theorem D2.comp {s₀ : ℝ} {f ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t > s₀, ∀ y, HasDerivAt g (g' (f t y)) (f t y))
    (hg' : ∀ t > s₀, ∀ y, HasDerivAt g' (g'' (f t y)) (f t y)) :
    D2 s₀ (fun t y => g (f t y)) (fun t y => g' (f t y) * ft t y) (fun t y => g' (f t y) * fy t y)
      (fun t y => g'' (f t y) * ft t y * ft t y + g' (f t y) * ftt t y)
      (fun t y => g'' (f t y) * ft t y * fy t y + g' (f t y) * fty t y)
      (fun t y => g'' (f t y) * fy t y * fy t y + g' (f t y) * fyy t y) := by
  refine ⟨fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · exact (hg t ht y).comp t (h.ht t ht y)
  · exact (hg t ht y).comp y (h.hy t ht y)
  · exact ((hg' t ht y).comp t (h.ht t ht y)).mul (h.htt t ht y)
  · exact ((hg' t ht y).comp t (h.ht t ht y)).mul (h.hty t ht y)
  · exact ((hg' t ht y).comp y (h.hy t ht y)).mul (h.hyy t ht y)

/-! ### The derivatives of a solution of Burgers' equation -/

/-! ### The datum and the characteristics -/

section datum

variable {wm wp ε : ℝ}

/-- The clamp of the centered wave. -/
noncomputable def clamp (wm wp η : ℝ) : ℝ := max wm (min wp η)

theorem clamp_mem (h : wm ≤ wp) (η : ℝ) : wm ≤ clamp wm wp η ∧ clamp wm wp η ≤ wp :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

end datum

/-! ### One smooth wave -/

/-- All that is used of one smooth wave `w` with the slopes `p = ∂_y w` and `q = ∂_y² w`. -/
structure Wv (C : ℝ → ℝ) (M ε wm wp : ℝ) (w p q : ℝ → ℝ → ℝ) : Prop where
  cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ioi 0 ×ˢ univ)
  d2 : D2 0 w (fun t y => -(w t y * p t y)) p (fun t y => 2 * w t y * p t y ^ 2 + w t y ^ 2 * q t y)
    (fun t y => -(p t y ^ 2 + w t y * q t y)) q
  cp : ContinuousOn (Function.uncurry p) (Ioi 0 ×ˢ univ)
  cq : ContinuousOn (Function.uncurry q) (Ioi 0 ×ˢ univ)
  lo : ∀ t > 0, ∀ y, wm ≤ w t y
  hi : ∀ t > 0, ∀ y, w t y ≤ wp
  p0 : ∀ t > 0, ∀ y, 0 ≤ p t y
  p1 : ∀ t > 0, ∀ y, p t y ≤ 1 / t
  qp : ∀ t > 0, ∀ y, |q t y| ≤ ε * p t y
  ip : ∀ l ≥ 1, ∀ t > 0, (∫⁻ y, ENNReal.ofReal (p t y ^ l)) ≤ ENNReal.ofReal (C l * t ^ (1 - l))
  iq : ∀ l > 1, (∫⁻ t in Ioi (0 : ℝ), (∫⁻ y, ENNReal.ofReal (|q t y| ^ l)) ^ (1 / l)) ≤
    ENNReal.ofReal (C l * ε ^ (1 - 1 / l))
  sq : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t > 0, ∀ y, |q t y| ≤ g t) ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (C 0 * ε)
  fan : ∀ t > 0, ∀ y, |w t y - clamp wm wp (y / t)| ^ 2 ≤ M / (ε * t)
  fan2 : ∀ t > 0, (∫⁻ y, ENNReal.ofReal (|w t y - clamp wm wp (y / t)| ^ 2)) ≤
    ENNReal.ofReal (M * (Real.sqrt (t / ε) / (ε * t)))
  sideR : 0 < wm → ∀ t > 0, ∀ y ≤ 0, w t y - wm ≤ M / (ε * (-y + wm * t)) ∧ p t y ≤ M / (ε * (-y + wm * t) ^ 2)
  sideL : wp < 0 → ∀ t > 0, ∀ y ≥ 0, wp - w t y ≤ M / (ε * (y + -wp * t)) ∧ p t y ≤ M / (ε * (y + -wp * t) ^ 2)

section one

variable {wm wp ε : ℝ} {w : ℝ → ℝ → ℝ}

theorem lintegral_lorentz {Z : ℝ} (hZ : 0 < Z) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ z : ℝ, ENNReal.ofReal (c * (1 + (z / Z) ^ 2)⁻¹)) = ENNReal.ofReal (c * (Z * Real.pi)) := by
  have h1 : Integrable fun z : ℝ => c * (1 + (z / Z) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div hZ.ne').const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun z => by positivity)]
  congr 1
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) Z, integral_univ_inv_one_add_sq,
    abs_of_pos hZ, smul_eq_mul]

end one

/-! ### Powers -/

/-- `c₀ k^{e₁} x^{e₂}`. -/
noncomputable def pk (c₀ e₁ e₂ k x : ℝ) : ℝ := c₀ * k ^ e₁ * x ^ e₂

/-- The speed of sound as a function of the mass speed of sound. -/
noncomputable def fS (k x : ℝ) : ℝ := pk 1 (-(1 / 4)) (1 / 4) k x

noncomputable def fS1 (k x : ℝ) : ℝ := pk (1 * (1 / 4)) (-(1 / 4)) (1 / 4 - 1) k x

noncomputable def fS2 (k x : ℝ) : ℝ := pk (1 * (1 / 4) * (1 / 4 - 1)) (-(1 / 4)) (1 / 4 - 1 - 1) k x

/-- The specific volume as a function of the mass speed of sound. -/
noncomputable def fT (k x : ℝ) : ℝ := pk 1 (-(1 / 4)) (-(3 / 4)) k x

noncomputable def fT1 (k x : ℝ) : ℝ := pk (1 * -(3 / 4)) (-(1 / 4)) (-(3 / 4) - 1) k x

noncomputable def fT2 (k x : ℝ) : ℝ := pk (1 * -(3 / 4) * (-(3 / 4) - 1)) (-(1 / 4)) (-(3 / 4) - 1 - 1) k x

/-- The temperature as a function of the specific volume. -/
noncomputable def fH (k x : ℝ) : ℝ := pk (3 / 5) (-(2 / 3)) (-(2 / 3)) k x

noncomputable def fH1 (k x : ℝ) : ℝ := pk (3 / 5 * -(2 / 3)) (-(2 / 3)) (-(2 / 3) - 1) k x

noncomputable def fH2 (k x : ℝ) : ℝ := pk (3 / 5 * -(2 / 3) * (-(2 / 3) - 1)) (-(2 / 3)) (-(2 / 3) - 1 - 1) k x

noncomputable def fP2 (k x : ℝ) : ℝ := pk (3 / 5 * -(5 / 3) * (-(5 / 3) - 1)) (-(2 / 3)) (-(5 / 3) - 1 - 1) k x

/-- The bounds for the functions of one state on compact intervals. -/
structure FB (a b a' b' N k : ℝ) : Prop where
  T_lo : ∀ x ∈ Icc a b, 2 * a' ≤ fT k x
  T_hi : ∀ x ∈ Icc a b, fT k x ≤ b' / 2
  S_hi : ∀ x ∈ Icc a b, |fS k x| ≤ N
  S1_lo : ∀ x ∈ Icc a b, N⁻¹ ≤ fS1 k x
  S1_hi : ∀ x ∈ Icc a b, |fS1 k x| ≤ N
  S2_hi : ∀ x ∈ Icc a b, |fS2 k x| ≤ N
  T1_hi : ∀ x ∈ Icc a b, |fT1 k x| ≤ N
  T2_hi : ∀ x ∈ Icc a b, |fT2 k x| ≤ N
  H_lo : ∀ x ∈ Icc a' b', N⁻¹ ≤ fH k x
  H_hi : ∀ x ∈ Icc a' b', |fH k x| ≤ N
  H1_hi : ∀ x ∈ Icc a' b', |fH1 k x| ≤ N
  H2_hi : ∀ x ∈ Icc a' b', |fH2 k x| ≤ N
  P2_hi : ∀ x ∈ Icc a' b', |fP2 k x| ≤ N

/-! ### Functions of one wave -/

/-! ### The sum of the two waves -/

section defs

variable (k xm u0 : ℝ) (w₁ p₁ w₃ p₃ : ℝ → ℝ → ℝ) (t y : ℝ)

noncomputable def tb : ℝ := 1 * fT k (-w₁ t y) + 1 * fT k (w₃ t y) + -fT k xm

end defs

/-- The data of the two waves. -/
structure Par (C : ℝ → ℝ) (M ε a b a' b' N k xL xm xR s₀ : ℝ) (w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  hb : 1 ≤ b
  hM : 1 ≤ M
  hε : 0 < ε
  ha' : 0 < a'
  hb' : 1 ≤ b'
  hN : 1 ≤ N
  hk : k ∈ Icc a b
  hL : xL ≤ b
  hR : xR ≤ b
  hm : a ≤ xm
  mL : xm ≤ xL
  mR : xm ≤ xR
  fb : FB a b a' b' N k
  W1 : Wv C M ε (-xL) (-xm) w₁ p₁ q₁
  W3 : Wv C M ε xm xR w₃ p₃ q₃
  hs : 0 < s₀
  box : ∀ t > s₀, ∀ y, tb k xm w₁ w₃ t y ∈ Icc a' b'

namespace Par

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}
  (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃)
include H

theorem m1 {t : ℝ} (ht : 0 < t) (y : ℝ) : -w₁ t y ∈ Icc a b :=
  ⟨by linarith [H.W1.hi t ht y, H.hm], by linarith [H.W1.lo t ht y, H.hL]⟩

theorem m3 {t : ℝ} (ht : 0 < t) (y : ℝ) : w₃ t y ∈ Icc a b :=
  ⟨by linarith [H.W3.lo t ht y, H.hm], by linarith [H.W3.hi t ht y, H.hR]⟩

theorem mm : xm ∈ Icc a b := ⟨H.hm, H.mL.trans H.hL⟩

theorem pos1 {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < -w₁ t y := lt_of_lt_of_le H.ha (H.m1 ht y).1

theorem b0 : 0 < b := by linarith [H.hb]

theorem N0 : 0 < N := by linarith [H.hN]

end Par

/-! ### Measurability of functions that are cut off at a time -/

/-- `f` for `t > s₀` and zero before. -/
noncomputable def cut (s₀ : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := if s₀ < t then f t y else 0

theorem cut_of {s₀ t : ℝ} (ht : s₀ < t) (f : ℝ → ℝ → ℝ) (y : ℝ) : cut s₀ f t y = f t y := if_pos ht

theorem cut_meas {s₀ : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Ioi s₀ ×ˢ univ)) :
    Measurable (Function.uncurry (cut s₀ f)) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)
  convert h using 1
  funext ⟨t, y⟩
  by_cases ht : s₀ < t
  · simp [Function.uncurry, cut, ht, Set.piecewise]
  · simp [Function.uncurry, cut, ht, Set.piecewise]

/-! ### Integrals -/

theorem time_pow {e t₀ T : ℝ} (he : e < -1) (ht₀ : 0 < t₀) :
    (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t ^ e)) ≤ ENNReal.ofReal (t₀ ^ (e + 1) / (-(e + 1))) := by
  have h1 := integrableOn_Ioi_rpow_of_lt he ht₀
  have h2 := integral_Ioi_rpow_of_lt he ht₀
  calc (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t ^ e)) ≤ ∫⁻ t in Ici t₀, ENNReal.ofReal (t ^ e) :=
        lintegral_mono_set Icc_subset_Ici_self
    _ = ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ e) := setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ t in Ioi t₀, t ^ e) := by
        rw [ofReal_integral_eq_lintegral_ofReal h1]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (ht₀.trans ht).le _
    _ = _ := by rw [h2]; congr 1; rw [div_neg, neg_div]

theorem mink2 {l : ℝ} (hl : 1 ≤ l) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, (f y + g y) ^ l) ^ (1 / l) ≤ (∫⁻ y, f y ^ l) ^ (1 / l) + (∫⁻ y, g y ^ l) ^ (1 / l) :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hl

theorem norm_const_mul {l : ℝ} (hl : 1 ≤ l) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, (c * f y) ^ l) ^ (1 / l) = c * (∫⁻ y, f y ^ l) ^ (1 / l) := by
  have hl0 : 0 < l := by linarith
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hl0.le hc), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne', ENNReal.rpow_one]

theorem lor_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (y : ℝ) :
    1 / (ε * (t ^ 2 + y ^ 2)) = 1 / (ε * t ^ 2) * (1 + (y / t) ^ 2)⁻¹ := by
  have : 0 < t ^ 2 + y ^ 2 := by positivity
  have : 0 < 1 + (y / t) ^ 2 := by positivity
  field_simp

theorem lor_norm {l ε t : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) (ht : 0 < t) :
    (∫⁻ y : ℝ, ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) ^ l) ^ (1 / l) ≤
      ENNReal.ofReal (Real.pi ^ (1 / l) / ε * t ^ (1 / l - 2)) := by
  have hl0 : 0 < l := by linarith
  have h1 : ∀ y : ℝ, ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) =
      ENNReal.ofReal (1 / (ε * t ^ 2)) * ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) := fun y => by
    rw [lor_eq hε ht, ENNReal.ofReal_mul (by positivity)]
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have h2 : ∀ y : ℝ, ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) ^ l ≤ ENNReal.ofReal (1 * (1 + (y / t) ^ 2)⁻¹) := by
    intro y
    have h3 : (1 + (y / t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y / t)])
    have h0 : 0 < (1 + (y / t) ^ 2)⁻¹ := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg h0.le hl0.le, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ((1 + (y / t) ^ 2)⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h3 hl
      _ = _ := Real.rpow_one _
  have h4 : (∫⁻ y : ℝ, ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) ^ l) ≤ ENNReal.ofReal (t * Real.pi) := by
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_lorentz ht zero_le_one, one_mul]
  have hpi := Real.pi_pos
  calc _ ≤ ENNReal.ofReal (1 / (ε * t ^ 2)) * (ENNReal.ofReal (t * Real.pi)) ^ (1 / l) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow ht.le hpi.le, Real.rpow_sub ht, Real.rpow_two]
      field_simp

/-- The size of the errors. -/
noncomputable def rr (ε : ℝ) (p₁ q₁ p₃ q₃ : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (p₁ t y + p₃ t y) / (ε * t) + (|q₁ t y| + |q₃ t y|) + 1 / (ε * (t ^ 2 + y ^ 2))

namespace Wv

variable {C : ℝ → ℝ} {M ε wm wp : ℝ} {w p q : ℝ → ℝ → ℝ} (h : Wv C M ε wm wp w p q)
include h

theorem p_meas {t : ℝ} (ht : 0 < t) : Measurable (p t) :=
  (continuous_iff_continuousAt.2 fun y => (h.d2.hyy t ht y).continuousAt).measurable

theorem q_meas {t : ℝ} (ht : 0 < t) : Measurable (q t) := by
  have h1 : Measurable (cut 0 q t) := (cut_meas h.cq).comp measurable_prodMk_left
  have h2 : cut 0 q t = q t := funext fun y => cut_of ht q y
  rwa [h2] at h1

theorem p_norm (hC : ∀ l, 0 ≤ C l) {l : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) {t : ℝ} (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (p t y / (ε * t)) ^ l) ^ (1 / l) ≤
      ENNReal.ofReal (C l ^ (1 / l) / ε * t ^ (1 / l - 2)) := by
  have hl0 : 0 < l := by linarith
  have h1 : ∀ y, ENNReal.ofReal (p t y / (ε * t)) = ENNReal.ofReal (1 / (ε * t)) * ENNReal.ofReal (p t y) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have h2 : (∫⁻ y, ENNReal.ofReal (p t y) ^ l) ≤ ENNReal.ofReal (C l * t ^ (1 - l)) := by
    refine le_trans (le_of_eq ?_) (h.ip l hl t ht)
    exact lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (h.p0 t ht y) hl0.le
  have hCl := hC l
  calc _ ≤ ENNReal.ofReal (1 / (ε * t)) * (ENNReal.ofReal (C l * t ^ (1 - l))) ^ (1 / l) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hCl (by positivity), ← Real.rpow_mul ht.le]
      have e1 : (1 - l) * (1 / l) = 1 / l - 1 := by field_simp
      have e2 : t ^ (1 / l - 2) = t ^ (1 / l - 1) / t := by
        rw [show (1 / l - 2 : ℝ) = (1 / l - 1) - 1 by ring, Real.rpow_sub_one ht.ne']
      rw [e1, e2]
      field_simp

/-- The norm of `q` as a function of the time. -/
theorem q_norm_ae {l : ℝ} {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    AEMeasurable (fun t => (∫⁻ y, ENNReal.ofReal |q t y| ^ l) ^ (1 / l)) (volume.restrict (Icc t₀ T)) := by
  have h1 : Measurable fun t => (∫⁻ y, ENNReal.ofReal |cut 0 q t y| ^ l) ^ (1 / l) := by
    refine Measurable.pow_const ?_ _
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ => ENNReal.ofReal |cut 0 q z.1 z.2| ^ l) ?_
    exact ((_root_.continuous_abs.measurable.comp (cut_meas h.cq)).ennreal_ofReal).pow_const _
  refine h1.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht.1
  simp_rw [cut_of ht0]

theorem q_norm_int {l : ℝ} (hl : 1 < l) {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal |q t y| ^ l) ^ (1 / l)) ≤ ENNReal.ofReal (C l * ε ^ (1 - 1 / l)) := by
  have hs : Icc t₀ T ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le ht₀ ht.1
  refine (lintegral_mono_set hs).trans (le_trans (le_of_eq ?_) (h.iq l hl))
  refine lintegral_congr fun t => ?_
  congr 1
  exact lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)

end Wv

/-- The exponents. -/
structure Expo (a0 l₀ α ε t₀ : ℝ) : Prop where
  a0_pos : 0 < a0
  a0_le : a0 ≤ 1 / 3
  hl₀ : 1 < l₀
  a0_le' : a0 ≤ (1 - 1 / l₀) / 2
  hα : α = a0 * (1 - 1 / l₀)
  hε : ε = t₀ ^ (-a0)
  ht₀ : 1 ≤ t₀

namespace Expo

variable {a0 l₀ α ε t₀ : ℝ} (X : Expo a0 l₀ α ε t₀)
include X

theorem t0 : 0 < t₀ := by linarith [X.ht₀]

theorem ε0 : 0 < ε := by rw [X.hε]; exact Real.rpow_pos_of_pos X.t0 _

theorem ε1 : ε ≤ 1 := by
  rw [X.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos X.ht₀ (by linarith [X.a0_pos])

theorem inv_ε : 1 / ε = t₀ ^ a0 := by rw [X.hε, Real.rpow_neg X.t0.le]; simp

theorem inv_ε_le : 1 / ε ≤ t₀ ^ (1 / 3 : ℝ) := by
  rw [X.inv_ε]; exact Real.rpow_le_rpow_of_exponent_le X.ht₀ X.a0_le

theorem cube {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ ε ^ 3 * t := by
  have h1 := X.inv_ε_le
  have hε := X.ε0
  have h2 : (1 / ε) ^ 3 ≤ (t₀ ^ (1 / 3 : ℝ)) ^ 3 := by gcongr
  have h3 : (t₀ ^ (1 / 3 : ℝ)) ^ 3 = t₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul X.t0.le]; norm_num
  rw [h3] at h2
  have h4 : (1 / ε) ^ 3 ≤ t := h2.trans ht
  have h5 : ε ^ 3 * (1 / ε) ^ 3 = 1 := by field_simp
  calc 1 = ε ^ 3 * (1 / ε) ^ 3 := h5.symm
    _ ≤ _ := by gcongr

theorem one_le_εt {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ ε * t := by
  have h1 := X.cube ht
  have h0 := X.ε0
  have h2 : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε * ε ^ 2 := by ring
      _ ≤ ε * 1 := by gcongr; exact pow_le_one₀ h0.le X.ε1
      _ = ε := mul_one _
  have : 0 < t := lt_of_lt_of_le X.t0 ht
  nlinarith

theorem inv_l₀ : 0 < 1 - 1 / l₀ := by
  have := X.hl₀
  have : 1 / l₀ < 1 := by rw [div_lt_one (by linarith)]; exact this
  linarith

theorem inv_l₀' : 1 - 1 / l₀ < 1 := by
  have := X.hl₀
  have : 0 < 1 / l₀ := by positivity
  linarith

theorem α_pos : 0 < α := by rw [X.hα]; exact mul_pos X.a0_pos X.inv_l₀

theorem α_le : α ≤ a0 := by
  rw [X.hα]; exact mul_le_of_le_one_right X.a0_pos.le X.inv_l₀'.le

theorem e1 {l : ℝ} (hl : l₀ ≤ l) : 1 / ε * t₀ ^ (1 / l - 1) ≤ t₀ ^ (-α) := by
  rw [X.inv_ε, ← Real.rpow_add X.t0]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  have h1 : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le (by linarith [X.hl₀]) hl
  linarith [X.α_le, X.a0_le']

theorem e2 {l : ℝ} (hl : l₀ ≤ l) : ε ^ (1 - 1 / l) ≤ t₀ ^ (-α) := by
  rw [X.hε, ← Real.rpow_mul X.t0.le]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  have h1 : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le (by linarith [X.hl₀]) hl
  rw [X.hα]
  nlinarith [X.a0_pos]

theorem e3 : 1 / ε * t₀ ^ (-1 : ℝ) ≤ t₀ ^ (-α) := by
  rw [X.inv_ε, ← Real.rpow_add X.t0]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  linarith [X.α_le, X.a0_le]

theorem e4 : ε ≤ t₀ ^ (-α) := by
  rw [X.hε]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  linarith [X.α_le]

end Expo

section two

variable {C : ℝ → ℝ} {M ε l₀ a0 α t₀ wm wp wm' wp' : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

theorem rr_norm (hC : ∀ l, 0 ≤ C l) (W1 : Wv C M ε wm wp w₁ p₁ q₁) (W3 : Wv C M ε wm' wp' w₃ p₃ q₃)
    (hε : 0 < ε) {l : ℝ} (hl : 1 ≤ l) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l) ≤
      ENNReal.ofReal G * (ENNReal.ofReal ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / ε * t ^ (1 / l - 2)) +
        ((∫⁻ y, ENNReal.ofReal |q₁ t y| ^ l) ^ (1 / l) + (∫⁻ y, ENNReal.ofReal |q₃ t y| ^ l) ^ (1 / l))) := by
  have hl0 : 0 < l := by linarith
  have h0 : ∀ y, 0 ≤ p₁ t y / (ε * t) := fun y => div_nonneg (W1.p0 t ht y) (by positivity)
  have h0' : ∀ y, 0 ≤ p₃ t y / (ε * t) := fun y => div_nonneg (W3.p0 t ht y) (by positivity)
  have h1 : ∀ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l) =
      (ENNReal.ofReal G * ((ENNReal.ofReal (p₁ t y / (ε * t)) + ENNReal.ofReal (p₃ t y / (ε * t)) +
        ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2)))) + (ENNReal.ofReal |q₁ t y| + ENNReal.ofReal |q₃ t y|))) ^ l := by
    intro y
    have h2 : 0 ≤ 1 / (ε * (t ^ 2 + y ^ 2)) := by positivity
    have h3 : rr ε p₁ q₁ p₃ q₃ t y = (p₁ t y / (ε * t) + p₃ t y / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2))) +
        (|q₁ t y| + |q₃ t y|) := by unfold rr; ring
    have h4 : 0 ≤ rr ε p₁ q₁ p₃ q₃ t y := by
      rw [h3]; have := h0 y; have := h0' y; positivity
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hG h4) hl0.le, ENNReal.ofReal_mul hG, h3,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (h0 y) (h0' y)) h2) (by positivity),
      ENNReal.ofReal_add (add_nonneg (h0 y) (h0' y)) h2, ENNReal.ofReal_add (h0 y) (h0' y),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have mA1 : Measurable fun y => ENNReal.ofReal (p₁ t y / (ε * t)) := ((W1.p_meas ht).div_const _).ennreal_ofReal
  have mA3 : Measurable fun y => ENNReal.ofReal (p₃ t y / (ε * t)) := ((W3.p_meas ht).div_const _).ennreal_ofReal
  have mE : Measurable fun y : ℝ => ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) := by fun_prop
  have mB1 : Measurable fun y => ENNReal.ofReal |q₁ t y| :=
    (_root_.continuous_abs.measurable.comp (W1.q_meas ht)).ennreal_ofReal
  have mB3 : Measurable fun y => ENNReal.ofReal |q₃ t y| :=
    (_root_.continuous_abs.measurable.comp (W3.q_meas ht)).ennreal_ofReal
  refine mul_le_mul_right ?_ _
  refine (mink2 hl ((mA1.add mA3).add mE) (mB1.add mB3)).trans (add_le_add ?_ (mink2 hl mB1 mB3))
  refine (mink2 hl (mA1.add mA3) mE).trans ?_
  refine (add_le_add (mink2 hl mA1 mA3) le_rfl).trans ?_
  refine (add_le_add (add_le_add (W1.p_norm hC hl hε ht) (W3.p_norm hC hl hε ht)) (lor_norm hl hε ht)).trans ?_
  have hCl := hC l
  have hpi := Real.pi_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem rr_int (hC : ∀ l, 0 ≤ C l) (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {l : ℝ} (hl : l₀ ≤ l) {G T : ℝ} (hG : 0 ≤ G) :
    (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l)) ≤
      ENNReal.ofReal (G * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l) * t₀ ^ (-α)) := by
  have hl1 : 1 < l := lt_of_lt_of_le X.hl₀ hl
  have hε := X.ε0
  have ht₀ := X.t0
  have hCl := hC l
  have hpi := Real.pi_pos
  have hd : 0 < 1 - 1 / l := by
    have : 1 / l < 1 := by rw [div_lt_one (by linarith)]; exact hl1
    linarith
  set K := 2 * C l ^ (1 / l) + Real.pi ^ (1 / l) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l)) ≤
      ∫⁻ t in Icc t₀ T, ENNReal.ofReal G * (ENNReal.ofReal (K / ε * t ^ (1 / l - 2)) +
        ((∫⁻ y, ENNReal.ofReal |q₁ t y| ^ l) ^ (1 / l) + (∫⁻ y, ENNReal.ofReal |q₃ t y| ^ l) ^ (1 / l))) :=
    setLIntegral_mono' measurableSet_Icc fun t ht => rr_norm hC W1 W3 hε hl1.le hG (lt_of_lt_of_le ht₀ ht.1)
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    lintegral_add_left' (W1.q_norm_ae ht₀)]
  have h2 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (K / ε * t ^ (1 / l - 2))) ≤
      ENNReal.ofReal (K / ε * (t₀ ^ (1 / l - 1) / (1 - 1 / l))) := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ K / ε by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have h3 := time_pow (e := 1 / l - 2) (t₀ := t₀) (T := T) (by linarith) ht₀
    have e1 : 1 / l - 2 + 1 = 1 / l - 1 := by ring
    have e2 : -(1 / l - 1) = 1 - 1 / l := by ring
    rwa [e1, e2] at h3
  refine (mul_le_mul_right (add_le_add h2 (add_le_add (W1.q_norm_int hl1 ht₀) (W3.q_norm_int hl1 ht₀))) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hG]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hG
  rw [abs_of_pos hd, add_mul]
  have g1 := X.e1 hl
  have g2 := X.e2 hl
  refine add_le_add ?_ ?_
  · calc K / ε * (t₀ ^ (1 / l - 1) / (1 - 1 / l)) = K / (1 - 1 / l) * (1 / ε * t₀ ^ (1 / l - 1)) := by ring
      _ ≤ _ := by gcongr
  · calc C l * ε ^ (1 - 1 / l) + C l * ε ^ (1 - 1 / l) = 2 * C l * ε ^ (1 - 1 / l) := by ring
      _ ≤ _ := by gcongr

theorem rr_le (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {t : ℝ} (ht : t₀ ≤ t) (y : ℝ) :
    rr ε p₁ q₁ p₃ q₃ t y ≤ 2 * (p₁ t y + p₃ t y) + 1 / (ε * (t ^ 2 + y ^ 2)) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have h1 := X.one_le_εt ht
  have e1 := W1.p0 t ht0 y
  have e3 := W3.p0 t ht0 y
  have q1 := (W1.qp t ht0 y).trans (mul_le_of_le_one_left e1 X.ε1)
  have q3 := (W3.qp t ht0 y).trans (mul_le_of_le_one_left e3 X.ε1)
  have h2 : (p₁ t y + p₃ t y) / (ε * t) ≤ p₁ t y + p₃ t y := div_le_self (by linarith) h1
  unfold rr
  linarith

end two

/-! ### The reference -/

/-- The factor in the bound for all errors. -/
noncomputable def GG (a b M N : ℝ) : ℝ := 18 * N ^ 2 + N ^ 3 * (b * M / a ^ 2) + 69 * N ^ 3 * (1 + b) ^ 2

section main

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ u0 U a0 l₀ α t₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

end main

/-! ### The states -/

/-- The centered wave in the mass coordinate (the same formula as `massWave`). -/
noncomputable def mW (L R : State) (η : ℝ) : State :=
  let k := L.ρ / L.sound ^ 3
  let c₁ := max (midSound L R) (min L.sound ((max 0 (-η) / k) ^ (1 / 4 : ℝ)))
  let c₃ := max (midSound L R) (min R.sound ((max 0 η / k) ^ (1 / 4 : ℝ)))
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

/-! ### The distance to the centered wave -/

/-- The factor in the bound for the distance. -/
noncomputable def KK (a' N : ℝ) : ℝ := N / a' ^ 2 + 3 * N + N ^ 2

/-- The bound for the distance. -/
noncomputable def dd (a' N xL xm xR : ℝ) (w₁ w₃ : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  KK a' N * (|w₁ t y - clamp (-xL) (-xm) (y / t)| + |w₃ t y - clamp xm xR (y / t)|)

section main

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ u0 U a0 l₀ α t₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

theorem Par.c1 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (η : ℝ) :
    -clamp (-xL) (-xm) η ∈ Icc a b := by
  have h := clamp_mem (wm := -xL) (wp := -xm) (by linarith [H.mL]) η
  exact ⟨by linarith [h.2, H.hm], by linarith [h.1, H.hL]⟩

theorem Par.c3 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (η : ℝ) :
    clamp xm xR η ∈ Icc a b := by
  have h := clamp_mem H.mR η
  exact ⟨by linarith [h.1, H.hm], by linarith [h.2, H.hR]⟩

end main

end GasFollowsEuler.WaveAux
