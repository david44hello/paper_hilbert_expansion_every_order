-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Tail

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.TwoPointNearAuxA

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The local family: existence (Lemma 3.2)

At each point of `𝒢` the gas is compared with `F_b = M_b e^ψ`, where `M_b` is a Maxwellian and `ψ` the same function as in the reference.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The function `G = f - F_b` is orthogonal to `1`, `v` and `|v|²` on the ball `𝖡₀`. -/
def BallOrth (R : ℝ) (g Fb : Vec3 → ℝ) : Prop :=
  (∫ v in ballB R g, (g v - Fb v)) = 0 ∧ (∫ v in ballB R g, (g v - Fb v) • v) = 0 ∧
    (∫ v in ballB R g, (g v - Fb v) * ‖v‖ ^ 2) = 0

/-! ### Real numbers -/

private lemma le_exp_low {L t : ℝ} (hL : 1 ≤ L) (ht : |t| ≤ 4 * L) : t ^ 2 / (8 * L) ≤ Real.exp t - 1 - t := by
  have hL0 : (0 : ℝ) < 8 * L := by linarith
  have h1 := neg_abs_le t
  rw [div_le_iff₀ hL0]
  rcases le_total (-2) t with h | h
  · have h2 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h3 : (1 + t / 2) ^ 2 ≤ Real.exp (t / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 : Real.exp (t / 2) ^ 2 = Real.exp t := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h5 : t ^ 2 / 4 ≤ Real.exp t - 1 - t := by
      rw [h4] at h3
      have h6 : (1 + t / 2) ^ 2 = 1 + t + t ^ 2 / 4 := by ring
      linarith
    have h7 : t ^ 2 / 4 * (8 * L) ≤ (Real.exp t - 1 - t) * (8 * L) := mul_le_mul_of_nonneg_right h5 hL0.le
    have h8 : 0 ≤ t ^ 2 * (2 * L - 1) := mul_nonneg (sq_nonneg t) (by linarith)
    have h9 : t ^ 2 / 4 * (8 * L) = t ^ 2 + t ^ 2 * (2 * L - 1) := by ring
    linarith
  · have h5 : -t / 2 ≤ Real.exp t - 1 - t := by linarith [Real.exp_pos t]
    have h7 : -t / 2 * (8 * L) ≤ (Real.exp t - 1 - t) * (8 * L) := mul_le_mul_of_nonneg_right h5 hL0.le
    have h8 : 0 ≤ (-t) * (4 * L + t) := mul_nonneg (by linarith) (by linarith)
    have h9 : -t / 2 * (8 * L) = t ^ 2 + (-t) * (4 * L + t) := by ring
    linarith

private lemma le_half {S X τ : ℝ} (hX : 0 ≤ X) (hτ : 0 < τ) (h : ∀ t : ℝ, 0 ≤ t → t ≤ τ → t * S ≤ t ^ 2 * X) : S ≤ 0 := by
  by_contra hS
  have hS' : 0 < S := lt_of_not_ge hS
  have hX1 : (0 : ℝ) < 2 * (X + 1) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = min τ (S / (2 * (X + 1))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min hτ (div_pos hS' hX1)
  have ht1 : t ≤ τ := by
    rw [ht]
    exact min_le_left _ _
  have ht2 : t ≤ S / (2 * (X + 1)) := by
    rw [ht]
    exact min_le_right _ _
  have ht3 : t * (2 * (X + 1)) ≤ S := (le_div_iff₀ hX1).1 ht2
  have h1 := h t ht0.le ht1
  have h2 : t * S ≤ t * (t * X) := by
    have h3 : t ^ 2 * X = t * (t * X) := by ring
    linarith
  have h4 : S ≤ t * X := le_of_mul_le_mul_left h2 ht0
  have h5 : t * (2 * (X + 1)) = 2 * (t * X) + 2 * t := by ring
  linarith

private lemma le_zero {S X τ : ℝ} (hX : 0 ≤ X) (hτ : 0 < τ) (h : ∀ t : ℝ, |t| ≤ τ → t * S ≤ t ^ 2 * X) : S = 0 := by
  apply le_antisymm
  · exact le_half hX hτ fun t h0 h1 => h t (by rwa [abs_of_nonneg h0])
  · have h2 : -S ≤ 0 := le_half hX hτ fun t h0 h1 => by
      have h3 := h (-t) (by rwa [abs_neg, abs_of_nonneg h0])
      have h4 : -t * S = t * -S := by ring
      have h5 : (-t) ^ 2 * X = t ^ 2 * X := by ring
      linarith
    linarith

private lemma le_exp_diff (x y : ℝ) : |Real.exp x - Real.exp y| ≤ (Real.exp x + Real.exp y) * |x - y| := by
  have key : ∀ a b : ℝ, Real.exp a - Real.exp b ≤ (Real.exp a + Real.exp b) * |a - b| := by
    intro a b
    have h1 : b - a + 1 ≤ Real.exp (b - a) := Real.add_one_le_exp _
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp a * (b - a + 1) ≤ Real.exp a * Real.exp (b - a) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    have h4 : Real.exp a * (a - b) ≤ Real.exp a * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos a).le
    have h5 : 0 ≤ Real.exp b * |a - b| := mul_nonneg (Real.exp_pos b).le (abs_nonneg _)
    have h6 : Real.exp a * (b - a + 1) = Real.exp a - Real.exp a * (a - b) := by ring
    have h7 : (Real.exp a + Real.exp b) * |a - b| = Real.exp a * |a - b| + Real.exp b * |a - b| := by ring
    linarith
  apply abs_le.2
  constructor
  · have h := key y x
    rw [abs_sub_comm y x, add_comm (Real.exp y)] at h
    linarith
  · exact key x y

private lemma le_log {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h2
  have h3 := inv_pos.2 hx
  apply abs_le.2
  constructor <;> linarith

private lemma le_log_diff {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) : |Real.log x - Real.log y| ≤ c⁻¹ * |x - y| := by
  have key : ∀ a b : ℝ, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ c⁻¹ * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hc ha
    have hb0 : 0 < b := lt_of_lt_of_le hc hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 = b⁻¹ * (a - b) := by
      field_simp
    have h3 : b⁻¹ * (a - b) ≤ b⁻¹ * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 hb0).le
    have h4 : b⁻¹ * |a - b| ≤ c⁻¹ * |a - b| := mul_le_mul_of_nonneg_right (inv_anti₀ hc hb) (abs_nonneg _)
    linarith
  apply abs_le.2
  constructor
  · have h := key y x hy hx
    rw [abs_sub_comm y x] at h
    linarith
  · exact key x y hx hy

/-- The powers of `R = ε^{-b}` are large, for small `ε`. -/
private lemma le_big {b : ℝ} (hb : 0 < b) (X : ℝ) : ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, X ≤ ε ^ (-b) :=
  R_large hb X

private lemma le_absorb {b ε : ℝ} (n : ℕ) (hbn : b * n ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : ε * (ε ^ (-b)) ^ n ≤ 1 := by
  have h0 : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  have h1 : (ε ^ (-b)) ^ n = Real.exp (n * (Real.log ε * -b)) := by
    rw [Real.rpow_def_of_pos hε0, ← Real.exp_nat_mul]
  have h2 : ε * (ε ^ (-b)) ^ n = Real.exp (Real.log ε + n * (Real.log ε * -b)) := by
    rw [Real.exp_add, Real.exp_log hε0, h1]
  rw [h2]
  apply Real.exp_le_one_iff.2
  have h3 : Real.log ε + n * (Real.log ε * -b) = Real.log ε * (1 - b * n) := by ring
  rw [h3]
  exact mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)

private lemma le_sqrt_half {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : e + Real.sqrt e ≤ 2 * Real.sqrt e := by
  have h2 : Real.sqrt e ≤ 1 := Real.sqrt_le_one.2 h1
  have h3 : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt h0
  have h4 : Real.sqrt e * Real.sqrt e ≤ Real.sqrt e * 1 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg e)
  linarith

/-- The number `ε^{b/b₁}` in place of `ε` allows the fixed exponent `b₁` in place of `b`. -/
private lemma le_swap {b b₁ E : ℝ} (hb : 0 < b) (hb₁ : b ≤ b₁) (hE : E ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ ε' ∈ Ioc (0 : ℝ) E, ε ≤ ε' ∧ ε' ^ (-b₁) = ε ^ (-b) := by
  have hb₁0 : 0 < b₁ := lt_of_lt_of_le hb hb₁
  refine ⟨E ^ (b₁ / b), ⟨Real.rpow_pos_of_pos hE.1 _, Real.rpow_lt_one hE.1.le hE.2 (div_pos hb₁0 hb)⟩, fun ε hε => ?_⟩
  have hε1 : ε ≤ 1 := hε.2.trans (Real.rpow_lt_one hE.1.le hE.2 (div_pos hb₁0 hb)).le
  refine ⟨ε ^ (b / b₁), ⟨Real.rpow_pos_of_pos hε.1 _, ?_⟩, ?_, ?_⟩
  · have h1 : ε ^ (b / b₁) ≤ (E ^ (b₁ / b)) ^ (b / b₁) := Real.rpow_le_rpow hε.1.le hε.2 (div_pos hb hb₁0).le
    rw [← Real.rpow_mul hE.1.le] at h1
    have h2 : b₁ / b * (b / b₁) = 1 := by
      field_simp
    rwa [h2, Real.rpow_one] at h1
  · have h1 : ε ^ (1 : ℝ) ≤ ε ^ (b / b₁) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε1 ((div_le_one hb₁0).2 hb₁)
    rwa [Real.rpow_one] at h1
  · rw [← Real.rpow_mul hε.1.le]
    congr 1
    field_simp

/-! ### Exponential families on a ball -/

private abbrev LEp := ℝ × Vec3 × ℝ

private noncomputable def leT (d : LEp) (v : Vec3) : ℝ := d.1 + inner ℝ d.2.1 v + d.2.2 * ‖v‖ ^ 2

private noncomputable def leF (w : Vec3 → ℝ) (p : LEp) (v : Vec3) : ℝ := w v * Real.exp (leT p v)

private lemma leT_add (p h : LEp) (v : Vec3) : leT (p + h) v = leT p v + leT h v := by
  have h1 : (p + h).1 = p.1 + h.1 := rfl
  have h2 : (p + h).2.1 = p.2.1 + h.2.1 := rfl
  have h3 : (p + h).2.2 = p.2.2 + h.2.2 := rfl
  unfold leT
  rw [h1, h2, h3, inner_add_left]
  ring

private lemma leT_smul (t : ℝ) (p : LEp) (v : Vec3) : leT (t • p) v = t * leT p v := by
  have h1 : (t • p).1 = t * p.1 := rfl
  have h2 : (t • p).2.1 = t • p.2.1 := rfl
  have h3 : (t • p).2.2 = t * p.2.2 := rfl
  unfold leT
  rw [h1, h2, h3, real_inner_smul_left]
  ring

private lemma leT_cont₂ : Continuous fun x : LEp × Vec3 => leT x.1 x.2 := by
  unfold leT
  have h1 : Continuous fun x : LEp × Vec3 => x.1.1 := continuous_fst.comp continuous_fst
  have h2 : Continuous fun x : LEp × Vec3 => x.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have h3 : Continuous fun x : LEp × Vec3 => x.1.2.2 := continuous_snd.comp (continuous_snd.comp continuous_fst)
  have h4 : Continuous fun x : LEp × Vec3 => x.2 := continuous_snd
  exact (h1.add (h2.inner h4)).add (h3.mul (h4.norm.pow 2))

private lemma leT_cont (p : LEp) : Continuous (leT p) :=
  leT_cont₂.comp (continuous_const.prodMk continuous_id)

private lemma leT_cont' (v : Vec3) : Continuous fun p : LEp => leT p v :=
  leT_cont₂.comp (continuous_id.prodMk continuous_const)

private lemma leT_bd (d : LEp) (v : Vec3) : |leT d v| ≤ 2 * ‖d‖ * (1 + ‖v‖ ^ 2) := by
  have h1 : |d.1| ≤ ‖d‖ := norm_fst_le d
  have h2 : ‖d.2.1‖ ≤ ‖d‖ := (norm_fst_le d.2).trans (norm_snd_le d)
  have h3 : |d.2.2| ≤ ‖d‖ := (norm_snd_le d.2).trans (norm_snd_le d)
  have h4 : |inner ℝ d.2.1 v| ≤ ‖d.2.1‖ * ‖v‖ := abs_real_inner_le_norm _ _
  have h5 : ‖d.2.1‖ * ‖v‖ ≤ ‖d‖ * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  have h6 : |d.2.2 * ‖v‖ ^ 2| ≤ ‖d‖ * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h7 : ‖d‖ * ‖v‖ ≤ ‖d‖ * (1 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖v‖ - 1)]) (norm_nonneg d)
  have h8 : |leT d v| ≤ |d.1| + |inner ℝ d.2.1 v| + |d.2.2 * ‖v‖ ^ 2| := by
    unfold leT
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h9 : 2 * ‖d‖ * (1 + ‖v‖ ^ 2) = ‖d‖ + ‖d‖ * (1 + ‖v‖ ^ 2) + ‖d‖ * ‖v‖ ^ 2 := by ring
  linarith

private lemma leT_poly {d : LEp} (h : ∀ v : Vec3, ‖v‖ < 1 → leT d v = 0) : d = 0 := by
  have h0 : d.1 = 0 := by
    have h1 := h 0 (by rw [norm_zero]; norm_num)
    unfold leT at h1
    rw [inner_zero_right, norm_zero] at h1
    linarith
  have h2 : ∀ u : Vec3, ‖u‖ < 1 → inner ℝ d.2.1 u = 0 ∧ d.2.2 * ‖u‖ ^ 2 = 0 := by
    intro u hu
    have h3 := h u hu
    have h4 := h (-u) (by rwa [norm_neg])
    unfold leT at h3 h4
    rw [inner_neg_right, norm_neg] at h4
    constructor <;> linarith
  have h5 : d.2.1 = 0 := by
    have hn : (0 : ℝ) < 1 + ‖d.2.1‖ := by linarith [norm_nonneg d.2.1]
    have h6 := (h2 ((1 + ‖d.2.1‖)⁻¹ • d.2.1) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hn).le, inv_mul_lt_iff₀ hn]
      linarith)).1
    rw [real_inner_smul_right, mul_eq_zero] at h6
    rcases h6 with h6 | h6
    · exact absurd h6 (inv_pos.2 hn).ne'
    · exact inner_self_eq_zero.1 h6
  have h7 : d.2.2 = 0 := by
    obtain ⟨u, hu⟩ : ∃ u : Vec3, ‖u‖ = 1 / 2 := by
      first
        | exact exists_norm_eq Vec3 (by norm_num)
        | exact ⟨EuclideanSpace.single (0 : Fin 3) (1 / 2 : ℝ), by simp⟩
    have h8 := (h2 u (by rw [hu]; norm_num)).2
    rw [hu] at h8
    linarith
  exact Prod.ext h0 (Prod.ext h5 h7)

/-- The quadratic form of the moments on the unit ball is positive. -/
private lemma le_sq_low : ∃ c > (0 : ℝ), ∀ d : LEp, c * ‖d‖ ^ 2 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2 := by
  have hc : Continuous fun d : LEp => ∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2 :=
    continuous_parametric_integral_of_continuous (f := fun (d : LEp) (v : Vec3) => leT d v ^ 2)
      (show Continuous fun x : LEp × Vec3 => leT x.1 x.2 ^ 2 from leT_cont₂.pow 2) (isCompact_closedBall _ _)
  have hne : (Metric.sphere (0 : LEp) 1).Nonempty :=
    ⟨((1 : ℝ), (0 : Vec3), (0 : ℝ)), by simp [Prod.norm_def]⟩
  obtain ⟨d₀, hd₀, hmin⟩ := (isCompact_sphere (0 : LEp) 1).exists_isMinOn hne hc.continuousOn
  have hd₀' : ‖d₀‖ = 1 := mem_sphere_zero_iff_norm.1 hd₀
  have hpos : 0 < ∫ v in Metric.closedBall (0 : Vec3) 1, leT d₀ v ^ 2 := by
    have hcont : Continuous fun v => leT d₀ v ^ 2 := (leT_cont d₀).pow 2
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => sq_nonneg _)
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
    have hex : ∃ v : Vec3, ‖v‖ < 1 ∧ leT d₀ v ≠ 0 := by
      by_contra hno
      have h0 : d₀ = 0 := leT_poly fun v hv => by
        by_contra hv'
        exact hno ⟨v, hv, hv'⟩
      rw [h0, norm_zero] at hd₀'
      exact zero_ne_one hd₀'
    obtain ⟨v, hv, hv'⟩ := hex
    have hopen : IsOpen ({x : Vec3 | leT d₀ x ^ 2 ≠ 0} ∩ Metric.ball (0 : Vec3) 1) :=
      (isOpen_ne_fun hcont continuous_const).inter Metric.isOpen_ball
    have hmem : v ∈ {x : Vec3 | leT d₀ x ^ 2 ≠ 0} ∩ Metric.ball (0 : Vec3) 1 :=
      ⟨pow_ne_zero 2 hv', mem_ball_zero_iff.2 hv⟩
    refine lt_of_lt_of_le (hopen.measure_pos volume ⟨v, hmem⟩) (measure_mono ?_)
    exact fun x hx => ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  refine ⟨_, hpos, fun d => ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · rw [norm_zero]
    have h : 0 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, leT 0 v ^ 2 := integral_nonneg fun v => sq_nonneg _
    simpa using h
  · have hn : 0 < ‖d‖ := norm_pos_iff.2 hd
    have h1 : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : LEp) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h2 : (∫ v in Metric.closedBall (0 : Vec3) 1, leT d₀ v ^ 2) ≤
        ∫ v in Metric.closedBall (0 : Vec3) 1, leT (‖d‖⁻¹ • d) v ^ 2 := hmin h1
    have h3 : (∫ v in Metric.closedBall (0 : Vec3) 1, leT (‖d‖⁻¹ • d) v ^ 2) =
        (‖d‖⁻¹) ^ 2 * ∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show leT (‖d‖⁻¹ • d) v ^ 2 = (‖d‖⁻¹) ^ 2 * leT d v ^ 2
      rw [leT_smul]
      ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖d‖)
    have h5 : (‖d‖⁻¹) ^ 2 * (∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2) * ‖d‖ ^ 2 =
        ∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2 := by
      have h6 : ‖d‖⁻¹ * ‖d‖ = 1 := inv_mul_cancel₀ hn.ne'
      have h7 : (‖d‖⁻¹) ^ 2 * (∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2) * ‖d‖ ^ 2 =
        (‖d‖⁻¹ * ‖d‖) ^ 2 * ∫ v in Metric.closedBall (0 : Vec3) 1, leT d v ^ 2 := by ring
      rw [h7, h6]
      ring
    linarith

/-- A bounded measurable weight. -/
private structure LEw (w : Vec3 → ℝ) : Prop where
  meas : Measurable w
  low : ∀ v, 1 / 3 ≤ w v
  up : ∀ v, w v ≤ 3

private lemma LEw.pos {w : Vec3 → ℝ} (hw : LEw w) (v : Vec3) : 0 < w v := by linarith [hw.low v]

private lemma le_wint {w f : Vec3 → ℝ} (hw : LEw w) (hf : Continuous f) (c : Vec3) (ρ : ℝ) :
    IntegrableOn (fun v => w v * f v) (Metric.closedBall c ρ) := by
  have h : IntegrableOn f (Metric.closedBall c ρ) := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact Integrable.bdd_mul (c := 3) h hw.meas.aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hw.pos v).le]; exact hw.up v)

private lemma le_gint {g f : Vec3 → ℝ} {c : Vec3} {ρ : ℝ} (hg : IntegrableOn g (Metric.closedBall c ρ)) (hf : Continuous f) :
    IntegrableOn (fun v => g v * f v) (Metric.closedBall c ρ) :=
  hg.mul_continuousOn hf.continuousOn (isCompact_closedBall _ _)

private lemma leF_int {w : Vec3 → ℝ} (hw : LEw w) (p : LEp) (c : Vec3) (ρ : ℝ) :
    IntegrableOn (leF w p) (Metric.closedBall c ρ) :=
  le_wint hw (Real.continuous_exp.comp (leT_cont p)) c ρ

private noncomputable def leGap (w : Vec3 → ℝ) (p h : LEp) (v : Vec3) : ℝ :=
  w v * (Real.exp (leT p v) * (Real.exp (leT h v) - 1 - leT h v))

private lemma leGap_int {w : Vec3 → ℝ} (hw : LEw w) (p h : LEp) (c : Vec3) (ρ : ℝ) :
    IntegrableOn (leGap w p h) (Metric.closedBall c ρ) :=
  le_wint hw ((Real.continuous_exp.comp (leT_cont p)).mul
    (((Real.continuous_exp.comp (leT_cont h)).sub continuous_const).sub (leT_cont h))) c ρ

private lemma leGap_nonneg {w : Vec3 → ℝ} (hw : LEw w) (p h : LEp) (v : Vec3) : 0 ≤ leGap w p h v := by
  have h1 := Real.add_one_le_exp (leT h v)
  exact mul_nonneg (hw.pos v).le (mul_nonneg (Real.exp_pos _).le (by linarith))

/-- Strict convexity with a constant that depends only on the size of the parameters. -/
private lemma le_gap {L : ℝ} (hL : 1 ≤ L) :
    ∃ lam > (0 : ℝ), ∀ w : Vec3 → ℝ, LEw w → ∀ p h : LEp, ‖p‖ ≤ L → ‖h‖ ≤ L → ∀ (c : Vec3) (ρ : ℝ),
      Metric.closedBall (0 : Vec3) 1 ⊆ Metric.closedBall c ρ →
        lam * ‖h‖ ^ 2 ≤ ∫ v in Metric.closedBall c ρ, leGap w p h v := by
  obtain ⟨c₀, hc₀, hlow⟩ := le_sq_low
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / 3 * (Real.exp (-(4 * L)) * (8 * L)⁻¹) := ⟨_, rfl⟩
  have hL8 : (0 : ℝ) < (8 * L)⁻¹ := inv_pos.2 (by linarith)
  have hk0 : 0 < k := by
    rw [hk]
    exact mul_pos (by norm_num) (mul_pos (Real.exp_pos _) hL8)
  refine ⟨k * c₀, mul_pos hk0 hc₀, fun w hw p h hp hh c ρ hsub => ?_⟩
  have hsize : ∀ d : LEp, ‖d‖ ≤ L → ∀ v ∈ Metric.closedBall (0 : Vec3) 1, |leT d v| ≤ 4 * L := by
    intro d hd v hv
    have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    have h2 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) h1
    have h3 := leT_bd d v
    have h4 : 2 * ‖d‖ * (1 + ‖v‖ ^ 2) ≤ 2 * L * 2 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  have hc : Continuous fun v => leT h v ^ 2 := (leT_cont h).pow 2
  have h1 : k * (∫ v in Metric.closedBall (0 : Vec3) 1, leT h v ^ 2) ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, leGap w p h v := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul k)
      (leGap_int hw p h _ _) measurableSet_closedBall fun v hv => ?_
    have h2 := le_exp_low hL (hsize h hh v hv)
    have h3 : Real.exp (-(4 * L)) ≤ Real.exp (leT p v) := Real.exp_le_exp.2 (by linarith [neg_abs_le (leT p v), hsize p hp v hv])
    have h4 : leT h v ^ 2 / (8 * L) = (8 * L)⁻¹ * leT h v ^ 2 := by rw [div_eq_mul_inv, mul_comm]
    rw [h4] at h2
    have h5 : 0 ≤ (8 * L)⁻¹ * leT h v ^ 2 := mul_nonneg hL8.le (sq_nonneg _)
    have h6 : Real.exp (-(4 * L)) * ((8 * L)⁻¹ * leT h v ^ 2) ≤ Real.exp (leT p v) * (Real.exp (leT h v) - 1 - leT h v) :=
      mul_le_mul h3 h2 h5 (Real.exp_pos _).le
    have h7 : 1 / 3 * (Real.exp (-(4 * L)) * ((8 * L)⁻¹ * leT h v ^ 2)) ≤ leGap w p h v :=
      mul_le_mul (hw.low v) h6 (mul_nonneg (Real.exp_pos _).le h5) (hw.pos v).le
    have h8 : k * leT h v ^ 2 = 1 / 3 * (Real.exp (-(4 * L)) * ((8 * L)⁻¹ * leT h v ^ 2)) := by
      rw [hk]
      ring
    show k * leT h v ^ 2 ≤ leGap w p h v
    rw [h8]
    exact h7
  have h2 : (∫ v in Metric.closedBall (0 : Vec3) 1, leGap w p h v) ≤ ∫ v in Metric.closedBall c ρ, leGap w p h v :=
    setIntegral_mono_set (leGap_int hw p h c ρ) (ae_of_all _ fun v => leGap_nonneg hw p h v)
      (by first | exact hsub.eventuallySubset | exact hsub.eventuallyLE)
  have h3 := mul_le_mul_of_nonneg_left (hlow h) hk0.le
  have h4 : k * (c₀ * ‖h‖ ^ 2) = k * c₀ * ‖h‖ ^ 2 := by ring
  linarith

private noncomputable def leLoss (w g : Vec3 → ℝ) (c : Vec3) (ρ : ℝ) (q : LEp) : ℝ :=
  ∫ v in Metric.closedBall c ρ, (leF w q v - g v * leT q v)

private noncomputable def leScore (w g : Vec3 → ℝ) (c : Vec3) (ρ : ℝ) (q d : LEp) : ℝ :=
  ∫ v in Metric.closedBall c ρ, (g v - leF w q v) * leT d v

private lemma leLoss_diff {w g : Vec3 → ℝ} (hw : LEw w) {c : Vec3} {ρ : ℝ} (hg : IntegrableOn g (Metric.closedBall c ρ)) (q h : LEp) :
    leLoss w g c ρ (q + h) = leLoss w g c ρ q + (∫ v in Metric.closedBall c ρ, leGap w q h v) - leScore w g c ρ q h := by
  have h1 : IntegrableOn (fun v => leF w q v - g v * leT q v) (Metric.closedBall c ρ) := (leF_int hw q c ρ).sub (le_gint hg (leT_cont q))
  have h2 := leGap_int hw q h c ρ
  have h3 : IntegrableOn (fun v => (g v - leF w q v) * leT h v) (Metric.closedBall c ρ) :=
    le_gint (hg.sub (leF_int hw q c ρ)) (leT_cont h)
  have h12 : IntegrableOn (fun v => (leF w q v - g v * leT q v) + leGap w q h v) (Metric.closedBall c ρ) := h1.add h2
  have e : (fun v => leF w (q + h) v - g v * leT (q + h) v) =
      fun v => ((leF w q v - g v * leT q v) + leGap w q h v) - (g v - leF w q v) * leT h v := by
    funext v
    unfold leGap leF
    rw [leT_add, Real.exp_add]
    ring
  unfold leLoss leScore
  rw [e, integral_sub h12 h3, integral_add h1 h2]

private lemma le_ball_norm {c v : Vec3} {ρ : ℝ} (hv : v ∈ Metric.closedBall c ρ) : ‖v‖ ^ 2 ≤ (‖c‖ + |ρ|) ^ 2 := by
  have h1 : ‖v - c‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact hv
  have h2 : ‖v‖ ≤ ‖v - c‖ + ‖c‖ := by
    have h := norm_add_le (v - c) c
    rwa [sub_add_cancel] at h
  exact pow_le_pow_left₀ (norm_nonneg v) (by linarith [le_abs_self ρ]) 2

private lemma leLoss_cont {w g : Vec3 → ℝ} (hw : LEw w) {c : Vec3} {ρ : ℝ} (hg : IntegrableOn g (Metric.closedBall c ρ)) (M : ℝ) :
    ContinuousOn (leLoss w g c ρ) {q | ‖q‖ ≤ M} := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * |M| * (1 + (‖c‖ + |ρ|) ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have hT : ∀ q : LEp, ‖q‖ ≤ M → ∀ v ∈ Metric.closedBall c ρ, |leT q v| ≤ K := by
    intro q hq v hv
    refine (leT_bd q v).trans ?_
    rw [hK]
    have h1 := le_ball_norm hv
    exact mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by positivity) (by positivity)
  have hb : IntegrableOn (fun v => 3 * Real.exp K + |g v| * K) (Metric.closedBall c ρ) :=
    ((continuous_const (y := 3 * Real.exp K)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).add (hg.abs.mul_const K)
  refine continuousOn_of_dominated (bound := fun v => 3 * Real.exp K + |g v| * K) ?_ ?_ hb ?_
  · intro q _
    exact ((leF_int hw q c ρ).sub (le_gint hg (leT_cont q))).aestronglyMeasurable
  · intro q hq
    refine ae_restrict_of_forall_mem measurableSet_closedBall fun v hv => ?_
    have h1 := hT q hq v hv
    have h2 : |leF w q v| ≤ 3 * Real.exp K := by
      unfold leF
      rw [abs_mul, abs_of_pos (hw.pos v), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hw.up v) (Real.exp_le_exp.2 ((le_abs_self _).trans h1)) (Real.exp_pos _).le (by norm_num)
    have h3 : |g v * leT q v| ≤ |g v| * K := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add h2 h3)
  · refine ae_of_all _ fun v => Continuous.continuousOn ?_
    unfold leF
    exact (continuous_const.mul (Real.continuous_exp.comp (leT_cont' v))).sub (continuous_const.mul (leT_cont' v))

private lemma leGap_up {w : Vec3 → ℝ} (hw : LEw w) (q d : LEp) (c : Vec3) (ρ : ℝ) :
    ∃ X ≥ (0 : ℝ), ∃ τ > (0 : ℝ), ∀ t : ℝ, |t| ≤ τ → (∫ v in Metric.closedBall c ρ, leGap w q (t • d) v) ≤ t ^ 2 * X := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * ‖d‖ * (1 + (‖c‖ + |ρ|) ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have hK1 : 0 < K + 1 := by linarith
  have hint : IntegrableOn (fun v => w v * (Real.exp (leT q v) * leT d v ^ 2)) (Metric.closedBall c ρ) :=
    le_wint hw ((Real.continuous_exp.comp (leT_cont q)).mul ((leT_cont d).pow 2)) c ρ
  refine ⟨∫ v in Metric.closedBall c ρ, w v * (Real.exp (leT q v) * leT d v ^ 2),
    integral_nonneg fun v => mul_nonneg (hw.pos v).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    (K + 1)⁻¹, inv_pos.2 hK1, fun t ht => ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_mono_on (leGap_int hw q _ c ρ) (hint.const_mul _) measurableSet_closedBall fun v hv => ?_
  have h1 : |leT d v| ≤ K := by
    refine (leT_bd d v).trans ?_
    rw [hK]
    exact mul_le_mul_of_nonneg_left (by linarith [le_ball_norm hv]) (by positivity)
  have h2 : |leT (t • d) v| ≤ 1 := by
    rw [leT_smul, abs_mul]
    have h3 : |t| * |leT d v| ≤ (K + 1)⁻¹ * (K + 1) := mul_le_mul ht (by linarith) (abs_nonneg _) (inv_pos.2 hK1).le
    rwa [inv_mul_cancel₀ hK1.ne'] at h3
  have h4 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h2)
  have h5 : leGap w q (t • d) v ≤ w v * (Real.exp (leT q v) * leT (t • d) v ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le) (hw.pos v).le
  have h6 : w v * (Real.exp (leT q v) * leT (t • d) v ^ 2) = t ^ 2 * (w v * (Real.exp (leT q v) * leT d v ^ 2)) := by
    rw [leT_smul]
    ring
  show leGap w q (t • d) v ≤ t ^ 2 * (w v * (Real.exp (leT q v) * leT d v ^ 2))
  rw [← h6]
  exact h5

private lemma leScore_smul (w g : Vec3 → ℝ) (c : Vec3) (ρ t : ℝ) (q d : LEp) : leScore w g c ρ q (t • d) = t * leScore w g c ρ q d := by
  unfold leScore
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  show (g v - leF w q v) * leT (t • d) v = t * ((g v - leF w q v) * leT d v)
  rw [leT_smul]
  ring

/-- The existence of the parameters with the right moments, by the minimum of a convex function, with the distance to the first guess. -/
private lemma le_solve {w g : Vec3 → ℝ} (hw : LEw w) {c : Vec3} {ρ : ℝ} (hg : IntegrableOn g (Metric.closedBall c ρ)) {p : LEp} {lam r s : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s < lam * r)
    (hgap : ∀ h : LEp, ‖h‖ ≤ r → lam * ‖h‖ ^ 2 ≤ ∫ v in Metric.closedBall c ρ, leGap w p h v)
    (hscore : ∀ d, |leScore w g c ρ p d| ≤ s * ‖d‖) :
    ∃ q : LEp, ‖q - p‖ ≤ r ∧ lam * ‖q - p‖ ≤ s ∧ ∀ d, leScore w g c ρ q d = 0 := by
  have hcont : ContinuousOn (leLoss w g c ρ) (Metric.closedBall p r) := by
    refine (leLoss_cont hw hg (‖p‖ + r)).mono fun q hq => ?_
    have h1 : ‖q - p‖ ≤ r := by
      rw [← dist_eq_norm]
      exact hq
    have h2 := norm_add_le (q - p) p
    rw [sub_add_cancel] at h2
    show ‖q‖ ≤ ‖p‖ + r
    linarith
  obtain ⟨q, hq, hmin⟩ := (isCompact_closedBall p r).exists_isMinOn ⟨p, Metric.mem_closedBall_self hr.le⟩ hcont
  have hmin' : ∀ y ∈ Metric.closedBall p r, leLoss w g c ρ q ≤ leLoss w g c ρ y := fun y hy => hmin hy
  have hqp : ‖q - p‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hq
  have hdist : lam * ‖q - p‖ ≤ s := by
    have h1 := hmin' p (Metric.mem_closedBall_self hr.le)
    have h2 := leLoss_diff hw hg p (q - p)
    rw [add_sub_cancel] at h2
    have h3 := hgap (q - p) hqp
    have h4 := (le_abs_self _).trans (hscore (q - p))
    have h5 : lam * ‖q - p‖ ^ 2 ≤ s * ‖q - p‖ := by linarith
    rcases (norm_nonneg (q - p)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact hs
    · have h6 : lam * ‖q - p‖ * ‖q - p‖ ≤ s * ‖q - p‖ := by
        have h7 : lam * ‖q - p‖ * ‖q - p‖ = lam * ‖q - p‖ ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h6 h0
  have hlt : ‖q - p‖ < r := by
    by_contra hge
    have h1 : lam * r ≤ lam * ‖q - p‖ := mul_le_mul_of_nonneg_left (not_lt.1 hge) hlam.le
    linarith
  refine ⟨q, hqp, hdist, fun d => ?_⟩
  obtain ⟨X, hX, τ, hτ, hup⟩ := leGap_up hw q d c ρ
  have hd1 : (0 : ℝ) < ‖d‖ + 1 := by linarith [norm_nonneg d]
  have hroom : 0 < r - ‖q - p‖ := by linarith
  refine le_zero hX (lt_min hτ (div_pos hroom hd1)) fun t ht => ?_
  have ht1 : |t| ≤ τ := ht.trans (min_le_left _ _)
  have ht2 : |t| * (‖d‖ + 1) ≤ r - ‖q - p‖ := (le_div_iff₀ hd1).1 (ht.trans (min_le_right _ _))
  have hmem : q + t • d ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : q + t • d - p = (q - p) + t • d := by abel
    have h2 : ‖t • d‖ = |t| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h3 := norm_add_le (q - p) (t • d)
    have h4 : |t| * (‖d‖ + 1) = |t| * ‖d‖ + |t| := by ring
    rw [h1]
    linarith [abs_nonneg t]
  have h1 := hmin' _ hmem
  rw [leLoss_diff hw hg, leScore_smul] at h1
  linarith [hup t ht1]

/-- The distance of the solution from other parameters. -/
private lemma le_compare {w g : Vec3 → ℝ} (hw : LEw w) {c : Vec3} {ρ : ℝ} (hg : IntegrableOn g (Metric.closedBall c ρ)) {p q : LEp} {lam s : ℝ}
    (hs : 0 ≤ s) (hgap : lam * ‖q - p‖ ^ 2 ≤ ∫ v in Metric.closedBall c ρ, leGap w p (q - p) v)
    (hq : ∀ d, leScore w g c ρ q d = 0) (hscore : |leScore w g c ρ p (q - p)| ≤ s * ‖q - p‖) : lam * ‖q - p‖ ≤ s := by
  have h1 := leLoss_diff hw hg p (q - p)
  have h2 := leLoss_diff hw hg q (p - q)
  rw [add_sub_cancel] at h1 h2
  rw [hq] at h2
  have h3 : 0 ≤ ∫ v in Metric.closedBall c ρ, leGap w q (p - q) v := integral_nonneg fun v => leGap_nonneg hw _ _ v
  have h4 := (le_abs_self _).trans hscore
  have h5 : lam * ‖q - p‖ * ‖q - p‖ ≤ s * ‖q - p‖ := by
    have h7 : lam * ‖q - p‖ * ‖q - p‖ = lam * ‖q - p‖ ^ 2 := by ring
    linarith
  rcases (norm_nonneg (q - p)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hs
  · exact le_of_mul_le_mul_right h5 h0

/-- The integral of `f T_d` by the three moments of `f`. -/
private lemma le_moments {f : Vec3 → ℝ} {c : Vec3} {ρ : ℝ} (hf : IntegrableOn f (Metric.closedBall c ρ)) (d : LEp) :
    (∫ v in Metric.closedBall c ρ, f v * leT d v) = d.1 * (∫ v in Metric.closedBall c ρ, f v) +
      inner ℝ d.2.1 (∫ v in Metric.closedBall c ρ, f v • v) + d.2.2 * ∫ v in Metric.closedBall c ρ, f v * ‖v‖ ^ 2 := by
  have hv : IntegrableOn (fun v => f v • v) (Metric.closedBall c ρ) :=
    IntegrableOn.smul_continuousOn hf continuous_id.continuousOn (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun v => f v * ‖v‖ ^ 2) (Metric.closedBall c ρ) := le_gint hf (continuous_norm.pow 2)
  have hi : IntegrableOn (fun v => inner ℝ d.2.1 (f v • v)) (Metric.closedBall c ρ) := by
    have h3 := le_gint hf (continuous_const.inner continuous_id : Continuous fun v : Vec3 => (inner ℝ d.2.1 v : ℝ))
    refine h3.congr (ae_of_all _ fun v => ?_)
    show f v * inner ℝ d.2.1 v = inner ℝ d.2.1 (f v • v)
    rw [real_inner_smul_right]
  have e : (fun v => f v * leT d v) = fun v => (d.1 * f v + inner ℝ d.2.1 (f v • v)) + d.2.2 * (f v * ‖v‖ ^ 2) := by
    funext v
    unfold leT
    rw [real_inner_smul_right]
    ring
  have h1 : IntegrableOn (fun v => d.1 * f v) (Metric.closedBall c ρ) := hf.const_mul _
  have h12 : IntegrableOn (fun v => d.1 * f v + inner ℝ d.2.1 (f v • v)) (Metric.closedBall c ρ) := h1.add hi
  have h22 : IntegrableOn (fun v => d.2.2 * (f v * ‖v‖ ^ 2)) (Metric.closedBall c ρ) := h2.const_mul _
  rw [e, integral_add h12 h22, integral_add h1 hi, integral_const_mul, integral_const_mul, integral_inner hv]

private lemma le_orth_of {f : Vec3 → ℝ} {c : Vec3} {ρ : ℝ} (hf : IntegrableOn f (Metric.closedBall c ρ))
    (h : ∀ d : LEp, (∫ v in Metric.closedBall c ρ, f v * leT d v) = 0) :
    (∫ v in Metric.closedBall c ρ, f v) = 0 ∧ (∫ v in Metric.closedBall c ρ, f v • v) = 0 ∧ (∫ v in Metric.closedBall c ρ, f v * ‖v‖ ^ 2) = 0 := by
  have h' : ∀ d : LEp, d.1 * (∫ v in Metric.closedBall c ρ, f v) +
      inner ℝ d.2.1 (∫ v in Metric.closedBall c ρ, f v • v) + d.2.2 * (∫ v in Metric.closedBall c ρ, f v * ‖v‖ ^ 2) = 0 := by
    intro d
    rw [← le_moments hf d]
    exact h d
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h' ((1 : ℝ), (0 : Vec3), (0 : ℝ))
    simpa using h1
  · have h1 := h' ((0 : ℝ), (∫ v in Metric.closedBall c ρ, f v • v), (0 : ℝ))
    rw [zero_mul, zero_mul, zero_add, add_zero] at h1
    exact inner_self_eq_zero.1 h1
  · have h1 := h' ((0 : ℝ), (0 : Vec3), (1 : ℝ))
    simpa using h1

private lemma le_orth_to {f : Vec3 → ℝ} {c : Vec3} {ρ : ℝ} (hf : IntegrableOn f (Metric.closedBall c ρ))
    (h1 : (∫ v in Metric.closedBall c ρ, f v) = 0) (h2 : (∫ v in Metric.closedBall c ρ, f v • v) = 0)
    (h3 : (∫ v in Metric.closedBall c ρ, f v * ‖v‖ ^ 2) = 0) (d : LEp) : (∫ v in Metric.closedBall c ρ, f v * leT d v) = 0 := by
  rw [le_moments hf d, h1, h2, h3, inner_zero_right]
  ring

/-! ### The decay of the Maxwellians, uniform in the parameters -/

private lemma le_decay {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ x s : ℝ, 0 ≤ s → x ≤ L + L * s - c * s ^ 2 → (1 + s) ^ k * Real.exp x ≤ C := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 k.factorial_pos
  have hE := Real.exp_pos (L + 1 + (L + 1) ^ 2 / (4 * c))
  refine ⟨k.factorial * Real.exp (L + 1 + (L + 1) ^ 2 / (4 * c)) + 1, by linarith [mul_pos hf hE], fun x s hs hx => ?_⟩
  have h1 : (1 + s) ^ k ≤ k.factorial * Real.exp (1 + s) := by
    have h := Real.pow_div_factorial_le_exp (1 + s) (by linarith) k
    rw [div_le_iff₀ hf] at h
    linarith
  have h2 : (L + 1) * s - c * s ^ 2 ≤ (L + 1) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by linarith)]
    have h := sq_nonneg (L + 1 - 2 * c * s)
    have h' : (L + 1 - 2 * c * s) ^ 2 = (L + 1) ^ 2 - ((L + 1) * s - c * s ^ 2) * (4 * c) := by ring
    linarith
  have h3 : Real.exp (1 + s) * Real.exp x ≤ Real.exp (L + 1 + (L + 1) ^ 2 / (4 * c)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h' : (L + 1) * s = L * s + s := by ring
    linarith
  have h4 : (1 + s) ^ k * Real.exp x ≤ k.factorial * Real.exp (1 + s) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  have h5 : (k.factorial : ℝ) * Real.exp (1 + s) * Real.exp x = k.factorial * (Real.exp (1 + s) * Real.exp x) := by ring
  have h6 := mul_le_mul_of_nonneg_left h3 hf.le
  linarith

/-- The difference of two exponentials with a weight, only numbers. -/
private lemma le_diff_num {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ x y s ψ η h : ℝ, 0 ≤ s → 0 ≤ h → |ψ| ≤ η → η ≤ 1 → x ≤ L + L * s - c * s ^ 2 → y ≤ L + L * s - c * s ^ 2 →
      |y - x| ≤ 2 * h * (1 + s ^ 2) → (1 + s) ^ n * |Real.exp x - Real.exp ψ * Real.exp y| ≤ C * (η + h) * ((1 + s) ^ 4)⁻¹ := by
  obtain ⟨C, hC1, hC⟩ := le_decay hL hc (n + 6)
  refine ⟨8 * C, by linarith, fun x y s ψ η h hs hh hψ hη hx hy hxy => ?_⟩
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hη0 : 0 ≤ η := (abs_nonneg ψ).trans hψ
  have h1 : |Real.exp x - Real.exp ψ * Real.exp y| ≤ (Real.exp x + 3 * Real.exp y) * (2 * (η + h) * (1 + s) ^ 2) := by
    rw [← Real.exp_add]
    refine (le_exp_diff x (ψ + y)).trans ?_
    have h2 : Real.exp (ψ + y) ≤ 3 * Real.exp y := by
      rw [Real.exp_add]
      have h3 : Real.exp ψ ≤ Real.exp 1 := Real.exp_le_exp.2 (((le_abs_self ψ).trans hψ).trans hη)
      exact mul_le_mul_of_nonneg_right (h3.trans Real.exp_one_lt_three.le) (Real.exp_pos y).le
    have h4 : |x - (ψ + y)| ≤ 2 * (η + h) * (1 + s) ^ 2 := by
      have h5 : x - (ψ + y) = -(ψ + (y - x)) := by ring
      rw [h5, abs_neg]
      have h6 := abs_add_le ψ (y - x)
      have h7 : 0 ≤ h * s := mul_nonneg hh hs
      have h8 : 0 ≤ η * s := mul_nonneg hη0 hs
      have h9 : 0 ≤ η * s ^ 2 := mul_nonneg hη0 (sq_nonneg s)
      have h10 : 2 * (η + h) * (1 + s) ^ 2 = 2 * h * (1 + s ^ 2) + 4 * (h * s) + 2 * η + 4 * (η * s) + 2 * (η * s ^ 2) := by ring
      linarith
    exact mul_le_mul (by linarith) h4 (abs_nonneg _) (by linarith [Real.exp_pos x, Real.exp_pos y])
  have hx' := hC x s hs hx
  have hy' := hC y s hs hy
  have h2 : (1 + s) ^ n * |Real.exp x - Real.exp ψ * Real.exp y| * (1 + s) ^ 4 ≤ 8 * C * (η + h) := by
    have h3 : (1 + s) ^ n * |Real.exp x - Real.exp ψ * Real.exp y| * (1 + s) ^ 4 ≤
        (1 + s) ^ n * ((Real.exp x + 3 * Real.exp y) * (2 * (η + h) * (1 + s) ^ 2)) * (1 + s) ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_pos hs1 n).le) (pow_pos hs1 4).le
    have h4 : (1 + s) ^ n * ((Real.exp x + 3 * Real.exp y) * (2 * (η + h) * (1 + s) ^ 2)) * (1 + s) ^ 4 =
        2 * (η + h) * ((1 + s) ^ (n + 6) * Real.exp x + 3 * ((1 + s) ^ (n + 6) * Real.exp y)) := by ring
    have h5 : 2 * (η + h) * ((1 + s) ^ (n + 6) * Real.exp x + 3 * ((1 + s) ^ (n + 6) * Real.exp y)) ≤ 2 * (η + h) * (C + 3 * C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 2 * (η + h) * (C + 3 * C) = 8 * C * (η + h) := by ring
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hs1 4)]
  exact h2

/-! ### The parameters -/

private noncomputable def leTh (γ : ℝ) : ℝ := (-(2 * γ))⁻¹

private lemma leTh_bounds {L c γ : ℝ} (hc : 0 < c) (h1 : |γ| ≤ L) (h2 : γ ≤ -c) :
    0 < leTh γ ∧ (2 * L)⁻¹ ≤ leTh γ ∧ leTh γ ≤ (2 * c)⁻¹ := by
  have h3 : 0 < -(2 * γ) := by linarith
  have h4 : -(2 * γ) ≤ 2 * L := by linarith [neg_abs_le γ]
  exact ⟨inv_pos.2 h3, inv_anti₀ h3 h4, inv_anti₀ (by linarith) (by linarith)⟩

private lemma leTh_diff {c γ γ' : ℝ} (hc : 0 < c) (h : γ ≤ -c) (h' : γ' ≤ -c) :
    |leTh γ - leTh γ'| ≤ (2 * c ^ 2)⁻¹ * |γ - γ'| := by
  have h1 : γ ≠ 0 := by linarith
  have h2 : γ' ≠ 0 := by linarith
  have h3 : leTh γ - leTh γ' = (2 * (-γ * -γ'))⁻¹ * (γ - γ') := by
    unfold leTh
    field_simp
    ring
  have h4 : c ^ 2 ≤ -γ * -γ' := by
    have h5 : c * c ≤ -γ * -γ' := mul_le_mul (by linarith) (by linarith) hc.le (by linarith)
    rwa [← pow_two] at h5
  have h6 : 0 < c ^ 2 := pow_pos hc 2
  have h7 : 0 < 2 * (-γ * -γ') := by linarith
  rw [h3, abs_mul, abs_of_pos (inv_pos.2 h7)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (abs_nonneg _)

/-- The logarithm of the density, where `n = ‖β‖²`. -/
private noncomputable def leLa (α n γ : ℝ) : ℝ := α + leTh γ * n / 2 + 3 / 2 * Real.log (2 * Real.pi * leTh γ)

private lemma leLa_log {γ : ℝ} (h : γ < 0) : Real.log (2 * Real.pi * leTh γ) = Real.log Real.pi - Real.log (-γ) := by
  rw [← Real.log_div Real.pi_pos.ne' (by linarith : -γ ≠ 0)]
  congr 1
  unfold leTh
  have h1 : γ ≠ 0 := h.ne
  field_simp

private lemma leLa_bound {L c α n γ : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hα : |α| ≤ L) (hn0 : 0 ≤ n) (hn : n ≤ L ^ 2) (hγ : |γ| ≤ L) (hγ' : γ ≤ -c) :
    |leLa α n γ| ≤ L + c⁻¹ * L ^ 2 + 3 / 2 * (4 + 1 + L + c⁻¹) := by
  obtain ⟨h1, -, h2⟩ := leTh_bounds hc hγ hγ'
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have h3 : (2 * c)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
  have h4 : 0 ≤ leTh γ * n := mul_nonneg h1.le hn0
  have h5 : leTh γ * n ≤ c⁻¹ * L ^ 2 := mul_le_mul (h2.trans h3) hn hn0 hci.le
  have h6 : |Real.log Real.pi| ≤ 4 + 1 := by
    have h7 := le_log Real.pi_pos
    have h8 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    linarith [Real.pi_le_four]
  have h9 : |Real.log (-γ)| ≤ L + c⁻¹ := by
    have h10 := le_log (by linarith : 0 < -γ)
    have h11 : (-γ)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
    linarith [neg_abs_le γ]
  have h12 := abs_le.1 h6
  have h13 := abs_le.1 h9
  have h14 := abs_le.1 hα
  unfold leLa
  rw [leLa_log (by linarith)]
  apply abs_le.2
  constructor <;> linarith [h12.1, h12.2, h13.1, h13.2, h14.1, h14.2]

private lemma leLa_diff {L c α α' n n' γ γ' : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hn0 : 0 ≤ n') (hn : n' ≤ L ^ 2) (hγL : |γ| ≤ L)
    (hγ : γ ≤ -c) (hγ' : γ' ≤ -c) :
    |leLa α n γ - leLa α' n' γ'| ≤ |α - α'| + c⁻¹ * |n - n'| + ((2 * c ^ 2)⁻¹ * L ^ 2 + 3 / 2 * c⁻¹) * |γ - γ'| := by
  obtain ⟨h1, -, h2⟩ := leTh_bounds hc hγL hγ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have h3 : (2 * c)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
  have h4 : |leTh γ * (n - n')| ≤ c⁻¹ * |n - n'| := by
    rw [abs_mul, abs_of_pos h1]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) (abs_nonneg _)
  have h5 : |(leTh γ - leTh γ') * n'| ≤ (2 * c ^ 2)⁻¹ * |γ - γ'| * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg hn0]
    exact mul_le_mul (leTh_diff hc hγ hγ') hn hn0 (mul_nonneg (inv_pos.2 (by positivity)).le (abs_nonneg _))
  have h6 : |Real.log (-γ) - Real.log (-γ')| ≤ c⁻¹ * |γ - γ'| := by
    have h7 := le_log_diff hc (by linarith : c ≤ -γ) (by linarith : c ≤ -γ')
    have h8 : -γ - -γ' = -(γ - γ') := by ring
    rwa [h8, abs_neg] at h7
  have h9 : leLa α n γ - leLa α' n' γ' = (α - α') + (leTh γ * (n - n')) / 2 + ((leTh γ - leTh γ') * n') / 2 -
      3 / 2 * (Real.log (-γ) - Real.log (-γ')) := by
    unfold leLa
    rw [leLa_log (by linarith), leLa_log (by linarith)]
    ring
  have h10 : ((2 * c ^ 2)⁻¹ * L ^ 2 + 3 / 2 * c⁻¹) * |γ - γ'| = (2 * c ^ 2)⁻¹ * |γ - γ'| * L ^ 2 + 3 / 2 * (c⁻¹ * |γ - γ'|) := by ring
  have k1 := abs_le.1 h4
  have k2 := abs_le.1 h5
  have k3 := abs_le.1 h6
  have k4 := abs_nonneg (leTh γ * (n - n'))
  have k5 := abs_nonneg ((leTh γ - leTh γ') * n')
  rw [h9, h10]
  apply abs_le.2
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, le_abs_self (α - α'), neg_abs_le (α - α')]

private lemma le_num_enc {θ : ℝ} (hθ : 0 < θ) (la l u2 i v2 : ℝ) :
    la - 3 / 2 * l - u2 / (2 * θ) + θ⁻¹ * i + -(2 * θ)⁻¹ * v2 = la + (-(3 / 2) * l - (v2 - 2 * i + u2) / (2 * θ)) := by
  field_simp
  ring

private lemma le_num_dec {γ : ℝ} (hγ : γ < 0) (α l n i v2 : ℝ) :
    α + leTh γ * n / 2 + 3 / 2 * l + (-(3 / 2) * l - (v2 - 2 * (leTh γ * i) + leTh γ ^ 2 * n) / (2 * leTh γ)) = α + i + γ * v2 := by
  have hT : 0 < leTh γ := inv_pos.2 (by linarith)
  have h1 : γ = -(2 * leTh γ)⁻¹ := by
    unfold leTh
    have h : γ ≠ 0 := hγ.ne
    field_simp
  obtain ⟨T, hTT⟩ : ∃ T, T = leTh γ := ⟨_, rfl⟩
  rw [← hTT] at h1 hT ⊢
  rw [h1]
  field_simp
  ring

private lemma leTh_enc {θ : ℝ} (hθ : 0 < θ) : leTh (-(2 * θ)⁻¹) = θ := by
  unfold leTh
  field_simp

private lemma le_enc_num {P a θ u : ℝ} (hP : 1 ≤ P) (ha : P⁻¹ ≤ a) (ha' : a ≤ P) (hu0 : 0 ≤ u) (hu : u ≤ P) (hθ : P⁻¹ ≤ θ) (hθ' : θ ≤ P) :
    |Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - u ^ 2 / (2 * θ)| ≤ 17 * P ^ 3 ∧ θ⁻¹ * u ≤ 17 * P ^ 3 ∧
      (2 * θ)⁻¹ ≤ 17 * P ^ 3 ∧ (2 * P)⁻¹ ≤ (2 * θ)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hPi : 0 < P⁻¹ := inv_pos.2 hP0
  have ha0 : 0 < a := lt_of_lt_of_le hPi ha
  have hθ0 : 0 < θ := lt_of_lt_of_le hPi hθ
  have ha1 : a⁻¹ ≤ P := by
    have h := inv_anti₀ hPi ha
    rwa [inv_inv] at h
  have hθ1 : θ⁻¹ ≤ P := by
    have h := inv_anti₀ hPi hθ
    rwa [inv_inv] at h
  have hP2 : P ≤ P ^ 2 := by nlinarith only [hP]
  have hP3 : P ^ 2 ≤ P ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hP (sq_nonneg P)
    have h' : P ^ 2 * P = P ^ 3 := by ring
    linarith
  have h1 : |Real.log a| ≤ 2 * P := by linarith [le_log ha0]
  have hx : 0 < 2 * Real.pi * θ := mul_pos (by linarith [Real.pi_pos]) hθ0
  have h2 : 2 * Real.pi * θ ≤ 8 * P := mul_le_mul (by linarith [Real.pi_le_four]) hθ' hθ0.le (by norm_num)
  have h3 : (2 * Real.pi * θ)⁻¹ ≤ P := by
    refine (inv_anti₀ hθ0 ?_).trans hθ1
    have h := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi) hθ0.le
    linarith
  have h4 : |Real.log (2 * Real.pi * θ)| ≤ 9 * P := by linarith [le_log hx]
  have h5 : (2 * θ)⁻¹ ≤ P := (inv_anti₀ hθ0 (by linarith)).trans hθ1
  have h6 : u ^ 2 / (2 * θ) ≤ P ^ 3 := by
    rw [div_eq_mul_inv]
    have h7 : u ^ 2 * (2 * θ)⁻¹ ≤ P ^ 2 * P := mul_le_mul (pow_le_pow_left₀ hu0 hu 2) h5 (inv_pos.2 (by linarith)).le (sq_nonneg P)
    have h' : P ^ 2 * P = P ^ 3 := by ring
    linarith
  have h7 : 0 ≤ u ^ 2 / (2 * θ) := div_nonneg (sq_nonneg u) (by linarith)
  have k1 := abs_le.1 h1
  have k2 := abs_le.1 h4
  refine ⟨?_, ?_, by linarith, inv_anti₀ (by linarith) (by linarith)⟩
  · apply abs_le.2
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · have h8 : θ⁻¹ * u ≤ P * P := mul_le_mul hθ1 hu hu0 hP0.le
    have h' : P * P = P ^ 2 := by ring
    linarith

/-- The choice of the bound for the entropy. -/
private lemma le_kappa {lam r C₁ : ℝ} (hl : 0 < lam) (hr : 0 < r) (hC : 1 ≤ C₁) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ e : ℝ, 0 ≤ e → e < κ → 4 * C₁ * Real.sqrt e < lam * r := by
  have h8 : (0 : ℝ) < 8 * C₁ := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = min (1 / 2) (lam * r / (8 * C₁)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact lt_min (by norm_num) (div_pos (mul_pos hl hr) h8)
  have hy1 : y ≤ 1 / 2 := by
    rw [hy]
    exact min_le_left _ _
  have hy2 : y * (8 * C₁) ≤ lam * r := by
    refine (le_div_iff₀ h8).1 ?_
    rw [hy]
    exact min_le_right _ _
  refine ⟨y * y, ⟨mul_pos hy0 hy0, by nlinarith only [hy0, hy1]⟩, fun e he0 he => ?_⟩
  have h1 : Real.sqrt e ≤ y := by
    by_contra hlt
    have h2 : y < Real.sqrt e := not_le.1 hlt
    have h3 : y * y ≤ Real.sqrt e * Real.sqrt e := mul_self_le_mul_self hy0.le h2.le
    rw [Real.mul_self_sqrt he0] at h3
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * C₁)
  have h3 : y * (8 * C₁) = 2 * (4 * C₁ * y) := by ring
  have h4 : 0 < 4 * C₁ * y := mul_pos (by linarith) hy0
  linarith

/-- The size of the last error in powers of `R`. -/
private lemma le_final_num {R x C₂ C₃ Kq D : ℝ} (q : ℕ) (hR : 1 ≤ R) (hx : x * R ^ (3 * q + 8) ≤ 1) (hD : 0 ≤ D) (hC₃ : 0 ≤ C₃) :
    Kq ^ q * R ^ q * (C₂ * (R ^ (3 * q + 8))⁻¹) + D * (C₃ * (x * R ^ q)) ≤ (Kq ^ q * C₂ + D * C₃) * (R ^ (2 * q + 8))⁻¹ := by
  have hR0 : 0 < R := by linarith
  have h1 : R ^ (3 * q + 8) = R ^ q * R ^ (2 * q + 8) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : 0 < R ^ q := pow_pos hR0 q
  have h3 : 0 < R ^ (2 * q + 8) := pow_pos hR0 _
  have h4 : R ^ q * (R ^ (3 * q + 8))⁻¹ = (R ^ (2 * q + 8))⁻¹ := by
    rw [h1]
    field_simp
  have h5 : x * R ^ q ≤ (R ^ (2 * q + 8))⁻¹ := by
    rw [← one_div, le_div_iff₀ h3]
    have h6 : x * R ^ q * R ^ (2 * q + 8) = x * R ^ (3 * q + 8) := by
      rw [h1]
      ring
    linarith
  have h7 : D * (C₃ * (x * R ^ q)) ≤ D * (C₃ * (R ^ (2 * q + 8))⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hC₃) hD
  have h8 : Kq ^ q * R ^ q * (C₂ * (R ^ (3 * q + 8))⁻¹) = Kq ^ q * C₂ * (R ^ q * (R ^ (3 * q + 8))⁻¹) := by ring
  rw [h8, h4]
  linarith

/-! ### Maxwellians and exponential families -/

/-- The Maxwellian with an exponential in place of the power of the temperature. -/
private noncomputable def leMx (a : ℝ) (U : Vec3) (θ : ℝ) (v : Vec3) : ℝ :=
  a * Real.exp (-(3 / 2) * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ))

private noncomputable def leEnc (a : ℝ) (U : Vec3) (θ : ℝ) : LEp :=
  (Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖U‖ ^ 2 / (2 * θ), θ⁻¹ • U, -(2 * θ)⁻¹)

private noncomputable def leV (q : LEp) : Vec3 := leTh q.2.2 • q.2.1

private noncomputable def leA (q : LEp) : ℝ := Real.exp (leLa q.1 (‖q.2.1‖ ^ 2) q.2.2)

private lemma leEnc_exp {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U v : Vec3) : Real.exp (leT (leEnc a U θ) v) = leMx a U θ v := by
  have h1 : leT (leEnc a U θ) v = Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖U‖ ^ 2 / (2 * θ) + θ⁻¹ * inner ℝ U v +
      -(2 * θ)⁻¹ * ‖v‖ ^ 2 := by
    unfold leT leEnc
    show Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖U‖ ^ 2 / (2 * θ) + inner ℝ (θ⁻¹ • U) v + -(2 * θ)⁻¹ * ‖v‖ ^ 2 = _
    rw [real_inner_smul_left]
  unfold leMx
  rw [h1, le_num_enc hθ, Real.exp_add, Real.exp_log ha, norm_sub_sq_real, real_inner_comm v U]

private lemma leDec_exp {q : LEp} (hq : q.2.2 < 0) (v : Vec3) : leMx (leA q) (leV q) (leTh q.2.2) v = Real.exp (leT q v) := by
  have h1 : ‖v - leV q‖ ^ 2 = ‖v‖ ^ 2 - 2 * (leTh q.2.2 * inner ℝ q.2.1 v) + leTh q.2.2 ^ 2 * ‖q.2.1‖ ^ 2 := by
    unfold leV
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm q.2.1 v]
  unfold leMx leA
  rw [← Real.exp_add, h1]
  congr 1
  unfold leLa leT
  exact le_num_dec hq q.1 _ _ _ _

private lemma leTh_leEnc {a θ : ℝ} (hθ : 0 < θ) (U : Vec3) : leTh (leEnc a U θ).2.2 = θ := leTh_enc hθ

private lemma leV_leEnc {a θ : ℝ} (hθ : 0 < θ) (U : Vec3) : leV (leEnc a U θ) = U := by
  unfold leV
  rw [leTh_leEnc hθ]
  show θ • (θ⁻¹ • U) = U
  rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]

private lemma leA_leEnc {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) : leA (leEnc a U θ) = a := by
  have h1 : (leEnc a U θ).2.2 < 0 := by
    show -(2 * θ)⁻¹ < 0
    have h := inv_pos.2 (by linarith : 0 < 2 * θ)
    linarith
  have h2 := leDec_exp h1 U
  rw [leEnc_exp ha hθ U U, leV_leEnc hθ, leTh_leEnc hθ] at h2
  unfold leMx at h2
  exact mul_right_cancel₀ (Real.exp_pos _).ne' h2

/-- The parameters in a box. -/
private structure LEbox (P a : ℝ) (U : Vec3) (θ : ℝ) : Prop where
  a₁ : P⁻¹ ≤ a
  a₂ : a ≤ P
  U₁ : ‖U‖ ≤ P
  θ₁ : P⁻¹ ≤ θ
  θ₂ : θ ≤ P

private lemma LEbox.posa {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : LEbox P a U θ) : 0 < a :=
  lt_of_lt_of_le (inv_pos.2 (by linarith)) h.a₁

private lemma LEbox.posθ {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : LEbox P a U θ) : 0 < θ :=
  lt_of_lt_of_le (inv_pos.2 (by linarith)) h.θ₁

private lemma leEnc_box {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : LEbox P a U θ) :
    ‖leEnc a U θ‖ ≤ 17 * P ^ 3 ∧ (leEnc a U θ).2.2 ≤ -(2 * P)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := le_enc_num hP h.a₁ h.a₂ (norm_nonneg U) h.U₁ h.θ₁ h.θ₂
  have hθ := h.posθ hP
  refine ⟨?_, by show -(2 * θ)⁻¹ ≤ -(2 * P)⁻¹; linarith⟩
  refine norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · show ‖θ⁻¹ • U‖ ≤ 17 * P ^ 3
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hθ).le]
    exact h2
  · show ‖-(2 * θ)⁻¹‖ ≤ 17 * P ^ 3
    rw [norm_neg, Real.norm_of_nonneg (inv_pos.2 (by linarith)).le]
    exact h3

private lemma leT_up {L c : ℝ} {p : LEp} (hp : ‖p‖ ≤ L) (hc : p.2.2 ≤ -c) (v : Vec3) : leT p v ≤ L + L * ‖v‖ - c * ‖v‖ ^ 2 := by
  have h1 : p.1 ≤ L := (le_abs_self _).trans ((norm_fst_le p).trans hp)
  have h2 : ‖p.2.1‖ ≤ L := ((norm_fst_le p.2).trans (norm_snd_le p)).trans hp
  have h3 : inner ℝ p.2.1 v ≤ ‖p.2.1‖ * ‖v‖ := real_inner_le_norm _ _
  have h4 : ‖p.2.1‖ * ‖v‖ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  have h5 : p.2.2 * ‖v‖ ^ 2 ≤ -c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  unfold leT
  linarith

/-- The parameters depend on the exponent in a Lipschitz way. -/
private lemma le_dec {L c : ℝ} (hL : 1 ≤ L) (hc : 0 < c) : ∃ C ≥ (1 : ℝ),
    (∀ q : LEp, ‖q‖ ≤ L → q.2.2 ≤ -c → LEbox C (leA q) (leV q) (leTh q.2.2)) ∧
    ∀ q q' : LEp, ‖q‖ ≤ L → q.2.2 ≤ -c → ‖q'‖ ≤ L → q'.2.2 ≤ -c →
      |leA q - leA q'| + ‖leV q - leV q'‖ + |leTh q.2.2 - leTh q'.2.2| ≤ C * ‖q - q'‖ := by
  obtain ⟨E, hE⟩ : ∃ E, E = L + c⁻¹ * L ^ 2 + 3 / 2 * (4 + 1 + L + c⁻¹) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + c⁻¹ * (2 * L) + ((2 * c ^ 2)⁻¹ * L ^ 2 + 3 / 2 * c⁻¹) := ⟨_, rfl⟩
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hcc : 0 < (2 * c ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hL0 : 0 < L := by linarith
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have hexp := Real.exp_pos E
  have t1 : 0 < 2 * Real.exp E * D := by positivity
  have t2 : 0 < c⁻¹ * L := by positivity
  have t3 : 0 < (2 * c ^ 2)⁻¹ * L := by positivity
  have hprop : ∀ q : LEp, ‖q‖ ≤ L → |q.1| ≤ L ∧ ‖q.2.1‖ ≤ L ∧ |q.2.2| ≤ L := fun q hq =>
    ⟨(norm_fst_le q).trans hq, ((norm_fst_le q.2).trans (norm_snd_le q)).trans hq, ((norm_snd_le q.2).trans (norm_snd_le q)).trans hq⟩
  have hla : ∀ q : LEp, ‖q‖ ≤ L → q.2.2 ≤ -c → |leLa q.1 (‖q.2.1‖ ^ 2) q.2.2| ≤ E := by
    intro q hq hqc
    obtain ⟨h1, h2, h3⟩ := hprop q hq
    rw [hE]
    exact leLa_bound hL hc h1 (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h2 2) h3 hqc
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp E + c⁻¹ * L + 2 * L + c⁻¹ + 2 * Real.exp E * D + (2 * c ^ 2)⁻¹ * L + (2 * c ^ 2)⁻¹ := ⟨_, rfl⟩
  have hthc : (2 * c)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (by linarith)
  refine ⟨C, by rw [hC]; linarith, fun q hq hqc => ?_, fun q q' hq hqc hq' hqc' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hprop q hq
    obtain ⟨k1, k2, k3⟩ := leTh_bounds hc h3 hqc
    have h4 := abs_le.1 (hla q hq hqc)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h5 : (Real.exp E)⁻¹ ≤ leA q := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.2 h4.1
      exact (inv_anti₀ hexp (by rw [hC]; linarith)).trans h5
    · have h5 : leA q ≤ Real.exp E := Real.exp_le_exp.2 h4.2
      rw [hC]
      linarith
    · have h5 : ‖leV q‖ ≤ c⁻¹ * L := by
        unfold leV
        rw [norm_smul, Real.norm_of_nonneg k1.le]
        exact mul_le_mul (k3.trans hthc) h2 (norm_nonneg _) hci.le
      rw [hC]
      linarith
    · exact (inv_anti₀ (by linarith) (by rw [hC]; linarith)).trans k2
    · rw [hC]
      linarith
  · obtain ⟨h1, h2, h3⟩ := hprop q hq
    obtain ⟨h1', h2', h3'⟩ := hprop q' hq'
    obtain ⟨k1, -, k3⟩ := leTh_bounds hc h3 hqc
    have hh : 0 ≤ ‖q - q'‖ := norm_nonneg _
    have d1 : |q.1 - q'.1| ≤ ‖q - q'‖ := norm_fst_le (q - q')
    have d2 : ‖q.2.1 - q'.2.1‖ ≤ ‖q - q'‖ := (norm_fst_le (q - q').2).trans (norm_snd_le (q - q'))
    have d3 : |q.2.2 - q'.2.2| ≤ ‖q - q'‖ := (norm_snd_le (q - q').2).trans (norm_snd_le (q - q'))
    have dn : |‖q.2.1‖ ^ 2 - ‖q'.2.1‖ ^ 2| ≤ 2 * L * ‖q - q'‖ := by
      have e : ‖q.2.1‖ ^ 2 - ‖q'.2.1‖ ^ 2 = (‖q.2.1‖ + ‖q'.2.1‖) * (‖q.2.1‖ - ‖q'.2.1‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le _ _).trans d2) (abs_nonneg _) (by linarith)
    have dth : |leTh q.2.2 - leTh q'.2.2| ≤ (2 * c ^ 2)⁻¹ * ‖q - q'‖ :=
      (leTh_diff hc hqc hqc').trans (mul_le_mul_of_nonneg_left d3 hcc.le)
    have dV : ‖leV q - leV q'‖ ≤ c⁻¹ * ‖q - q'‖ + (2 * c ^ 2)⁻¹ * L * ‖q - q'‖ := by
      have e : leV q - leV q' = leTh q.2.2 • (q.2.1 - q'.2.1) + (leTh q.2.2 - leTh q'.2.2) • q'.2.1 := by
        unfold leV
        rw [smul_sub, sub_smul]
        abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg k1.le]
        exact mul_le_mul (k3.trans hthc) d2 (norm_nonneg _) hci.le
      · rw [norm_smul, Real.norm_eq_abs]
        have h := mul_le_mul dth h2' (norm_nonneg _) (mul_nonneg hcc.le hh)
        have e2 : (2 * c ^ 2)⁻¹ * ‖q - q'‖ * L = (2 * c ^ 2)⁻¹ * L * ‖q - q'‖ := by ring
        linarith
    have dA : |leA q - leA q'| ≤ 2 * Real.exp E * D * ‖q - q'‖ := by
      have h5 := le_exp_diff (leLa q.1 (‖q.2.1‖ ^ 2) q.2.2) (leLa q'.1 (‖q'.2.1‖ ^ 2) q'.2.2)
      have h6 : Real.exp (leLa q.1 (‖q.2.1‖ ^ 2) q.2.2) ≤ Real.exp E := Real.exp_le_exp.2 (abs_le.1 (hla q hq hqc)).2
      have h7 : Real.exp (leLa q'.1 (‖q'.2.1‖ ^ 2) q'.2.2) ≤ Real.exp E := Real.exp_le_exp.2 (abs_le.1 (hla q' hq' hqc')).2
      have h8 : |leLa q.1 (‖q.2.1‖ ^ 2) q.2.2 - leLa q'.1 (‖q'.2.1‖ ^ 2) q'.2.2| ≤ D * ‖q - q'‖ := by
        have h9 := leLa_diff (α := q.1) (α' := q'.1) (n := ‖q.2.1‖ ^ 2) hc hL (sq_nonneg ‖q'.2.1‖)
          (pow_le_pow_left₀ (norm_nonneg _) h2' 2) h3 hqc hqc'
        have h10 := mul_le_mul_of_nonneg_left dn hci.le
        have h11 := mul_le_mul_of_nonneg_left d3 (by positivity : 0 ≤ (2 * c ^ 2)⁻¹ * L ^ 2 + 3 / 2 * c⁻¹)
        have e : D * ‖q - q'‖ = ‖q - q'‖ + c⁻¹ * (2 * L * ‖q - q'‖) + ((2 * c ^ 2)⁻¹ * L ^ 2 + 3 / 2 * c⁻¹) * ‖q - q'‖ := by
          rw [hD]
          ring
        linarith
      have h12 := mul_le_mul (add_le_add h6 h7) h8 (abs_nonneg _) (by linarith)
      have e : (Real.exp E + Real.exp E) * (D * ‖q - q'‖) = 2 * Real.exp E * D * ‖q - q'‖ := by ring
      have h13 : |leA q - leA q'| ≤ (Real.exp E + Real.exp E) * (D * ‖q - q'‖) := h5.trans h12
      linarith
    have e : C * ‖q - q'‖ = Real.exp E * ‖q - q'‖ + c⁻¹ * L * ‖q - q'‖ + 2 * L * ‖q - q'‖ + c⁻¹ * ‖q - q'‖ + 2 * Real.exp E * D * ‖q - q'‖ +
        (2 * c ^ 2)⁻¹ * L * ‖q - q'‖ + (2 * c ^ 2)⁻¹ * ‖q - q'‖ := by
      rw [hC]
      ring
    have p1 := mul_nonneg hexp.le hh
    have p2 := mul_nonneg t2.le hh
    have p3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * L) hh
    linarith

/-! ### Integrals over the ball -/

private lemma le_test {f : Vec3 → ℝ} {c : Vec3} {ρ : ℝ} (hf : IntegrableOn f (Metric.closedBall c ρ)) (d : LEp) :
    |∫ v in Metric.closedBall c ρ, f v * leT d v| ≤ 2 * ‖d‖ * ∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |f v| := by
  have h1 : IntegrableOn (fun v => |f v| * (1 + ‖v‖ ^ 2)) (Metric.closedBall c ρ) :=
    le_gint hf.abs (continuous_const.add (continuous_norm.pow 2))
  have h2 : IntegrableOn (fun v => (1 + ‖v‖ ^ 2) * |f v|) (Metric.closedBall c ρ) :=
    h1.congr (ae_of_all _ fun v => mul_comm _ _)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h2.const_mul _) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h3 := mul_le_mul_of_nonneg_left (leT_bd d v) (abs_nonneg (f v))
  have h4 : |f v| * (2 * ‖d‖ * (1 + ‖v‖ ^ 2)) = 2 * ‖d‖ * ((1 + ‖v‖ ^ 2) * |f v|) := by ring
  linarith

/-- Functions that decay like `(1 + |v|)^{-4}` have a uniform bound for the integral over every ball. -/
private lemma le_int_decay : ∃ J ≥ (0 : ℝ), ∀ (f : Vec3 → ℝ) (D : ℝ), 0 ≤ D → (∀ v, 0 ≤ f v) → (∀ v, f v ≤ D * ((1 + ‖v‖) ^ 4)⁻¹) →
    ∀ (c : Vec3) (ρ : ℝ), (∫ v in Metric.closedBall c ρ, f v) ≤ D * J := by
  have hi : Integrable fun v : Vec3 => ((1 + ‖v‖) ^ 4)⁻¹ := by
    have h3 : (Module.finrank ℝ Vec3 : ℝ) < 4 := by
      have h : Module.finrank ℝ Vec3 = 3 := by first | exact finrank_euclideanSpace_fin | simp
      rw [h]
      norm_num
    have h := integrable_one_add_norm (E := Vec3) (μ := volume) h3
    refine h.congr (ae_of_all _ fun v => ?_)
    show (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ 4)⁻¹
    have h0 : (0 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [Real.rpow_neg h0, h4, Real.rpow_natCast]
  have hn : ∀ v : Vec3, 0 ≤ ((1 + ‖v‖) ^ 4)⁻¹ := fun v => by positivity
  refine ⟨∫ v : Vec3, ((1 + ‖v‖) ^ 4)⁻¹, integral_nonneg hn, fun f D hD hf0 hf c ρ => ?_⟩
  rw [← integral_const_mul]
  have h1 : (∫ v in Metric.closedBall c ρ, f v) ≤ ∫ v in Metric.closedBall c ρ, D * ((1 + ‖v‖) ^ 4)⁻¹ :=
    integral_mono_of_nonneg (ae_of_all _ hf0) (hi.const_mul D).integrableOn (ae_of_all _ hf)
  exact h1.trans (setIntegral_le_integral (hi.const_mul D) (ae_of_all _ fun v => mul_nonneg hD (hn v)))

/-- The difference of a Maxwellian and another one with the factor `e^ψ`. -/
private lemma le_diff {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (ψ : Vec3 → ℝ) (η : ℝ), (∀ v, |ψ v| ≤ η) → η ≤ 1 → ∀ p q : LEp, ‖p‖ ≤ L → p.2.2 ≤ -c → ‖q‖ ≤ L → q.2.2 ≤ -c →
      ∀ (c₀ : Vec3) (ρ : ℝ), (∫ v in Metric.closedBall c₀ ρ, (1 + ‖v‖) ^ n * |Real.exp (leT p v) - Real.exp (ψ v) * Real.exp (leT q v)|) ≤
        C * (η + ‖q - p‖) := by
  obtain ⟨C, hC1, hC⟩ := le_diff_num hL hc n
  obtain ⟨J, hJ, hJ'⟩ := le_int_decay
  refine ⟨C * J, mul_nonneg (by linarith) hJ, fun ψ η hψ hη p q hp hpc hq hqc c₀ ρ => ?_⟩
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hψ 0)
  have h := hJ' (fun v => (1 + ‖v‖) ^ n * |Real.exp (leT p v) - Real.exp (ψ v) * Real.exp (leT q v)|) (C * (η + ‖q - p‖))
    (mul_nonneg (by linarith) (add_nonneg hη0 (norm_nonneg _))) (fun v => by positivity) (fun v => ?_) c₀ ρ
  · have e : C * (η + ‖q - p‖) * J = C * J * (η + ‖q - p‖) := by ring
    linarith
  · refine hC (leT p v) (leT q v) ‖v‖ (ψ v) η ‖q - p‖ (norm_nonneg v) (norm_nonneg _) (hψ v) hη (leT_up hp hpc v) (leT_up hq hqc v) ?_
    have e : leT q v - leT p v = leT (q - p) v := by
      have h1 := leT_add p (q - p) v
      rw [add_sub_cancel] at h1
      linarith
    rw [e]
    exact leT_bd _ _

/-! ### The local family without the constants of the flow -/

private lemma le_weight {ψ : Vec3 → ℝ} (hm : Measurable ψ) (h : ∀ v, |ψ v| ≤ 1) : LEw fun v => Real.exp (ψ v) where
  meas := Real.measurable_exp.comp hm
  low := fun v => by
    have h1 : Real.exp (-1) ≤ Real.exp (ψ v) := Real.exp_le_exp.2 (abs_le.1 (h v)).1
    have h2 : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    rw [← Real.exp_neg] at h2
    show 1 / 3 ≤ Real.exp (ψ v)
    linarith
  up := fun v => (Real.exp_le_exp.2 (abs_le.1 (h v)).2).trans Real.exp_one_lt_three.le

/-- The solution near `M̂`, its distance to `M̂` and its distance to a Maxwellian with the same moments as the gas. -/
private lemma le_core {P C₁ : ℝ} (hP : 1 ≤ P) (hC₁ : 1 ≤ C₁) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (ψ : Vec3 → ℝ) (η : ℝ), Measurable ψ → (∀ v, |ψ v| ≤ η) → η ≤ 1 →
      ∀ (g : Vec3 → ℝ) (c : Vec3) (ρ : ℝ), IntegrableOn g (Metric.closedBall c ρ) →
      Metric.closedBall (0 : Vec3) 1 ⊆ Metric.closedBall c ρ →
      ∀ (a₀ : ℝ) (U₀ : Vec3) (θ₀ : ℝ), LEbox P a₀ U₀ θ₀ → ∀ (a₁ : ℝ) (U₁ : Vec3) (θ₁ : ℝ), LEbox P a₁ U₁ θ₁ →
      ∀ e : ℝ, 0 ≤ e → e < κ →
      (∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |g v - Real.exp (ψ v) * leMx a₀ U₀ θ₀ v|) ≤ C₁ * (2 * Real.sqrt e) →
      (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v)) = 0 → (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) • v) = 0 →
      (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) * ‖v‖ ^ 2) = 0 →
      ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), LEbox C a V ϑ ∧ |a - a₀| + ‖V - U₀‖ + |ϑ - θ₀| ≤ C * Real.sqrt e ∧
        ((∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v)) = 0 ∧
          (∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v) • v) = 0 ∧
          (∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v) * ‖v‖ ^ 2) = 0) ∧
        IntegrableOn (leMx a₁ U₁ θ₁) (Metric.closedBall c ρ) ∧
        IntegrableOn (fun v => Real.exp (ψ v) * leMx a V ϑ v) (Metric.closedBall c ρ) ∧
        (∫ v in Metric.closedBall c ρ, (1 + ‖v‖) ^ n * |leMx a₁ U₁ θ₁ v - Real.exp (ψ v) * leMx a V ϑ v|) ≤ C * η := by
  have hP0 : 0 < P := by linarith
  have hP3 : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = 17 * P ^ 3 := ⟨_, rfl⟩
  have hL₀1 : 1 ≤ L₀ := by linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (2 * P)⁻¹ := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact inv_pos.2 (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * L₀ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by linarith
  have hc2 : 0 < c₀ / 2 := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (c₀ / 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min one_pos hc2
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact min_le_left _ _
  have hr2 : r ≤ c₀ / 2 := by
    rw [hr]
    exact min_le_right _ _
  obtain ⟨lam, hlam, hgap⟩ := le_gap hL1
  obtain ⟨Cd, hCd1, hbox, hlip⟩ := le_dec hL1 hc2
  obtain ⟨D₂, hD₂, hdiff₂⟩ := le_diff (by linarith : 0 ≤ L) hc2 2
  obtain ⟨Dn, hDn, hdiffn⟩ := le_diff (by linarith : 0 ≤ L) hc2 n
  obtain ⟨κ, hκ, hκ'⟩ := le_kappa hlam hr0 hC₁
  have q1 : 0 ≤ Cd * (4 * C₁ / lam) := by positivity
  have q2 : 0 ≤ Dn * (1 + 2 * D₂ / lam) := by positivity
  refine ⟨Cd + Cd * (4 * C₁ / lam) + Dn * (1 + 2 * D₂ / lam), by linarith, κ, hκ, ?_⟩
  intro ψ η hψm hψ hη g c ρ hg hsub a₀ U₀ θ₀ hb₀ a₁ U₁ θ₁ hb₁ e he0 heκ hM hO₁ hO₂ hO₃
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hψ 0)
  have hw : LEw fun v => Real.exp (ψ v) := le_weight hψm fun v => (hψ v).trans hη
  obtain ⟨p, hp⟩ : ∃ p, p = leEnc a₀ U₀ θ₀ := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = leEnc a₁ U₁ θ₁ := ⟨_, rfl⟩
  have hpb : ‖p‖ ≤ L₀ ∧ p.2.2 ≤ -c₀ := by
    rw [hp, hL₀, hc₀]
    exact leEnc_box hP hb₀
  have hpb' : ‖p'‖ ≤ L₀ ∧ p'.2.2 ≤ -c₀ := by
    rw [hp', hL₀, hc₀]
    exact leEnc_box hP hb₁
  have hpe : ∀ v, Real.exp (leT p v) = leMx a₀ U₀ θ₀ v := fun v => by
    rw [hp]
    exact leEnc_exp (hb₀.posa hP) (hb₀.posθ hP) U₀ v
  have hpe' : ∀ v, Real.exp (leT p' v) = leMx a₁ U₁ θ₁ v := fun v => by
    rw [hp']
    exact leEnc_exp (hb₁.posa hP) (hb₁.posθ hP) U₁ v
  have hs0 : 0 ≤ 4 * C₁ * Real.sqrt e := mul_nonneg (by linarith) (Real.sqrt_nonneg e)
  -- the first guess
  have hscore : ∀ d, |leScore (fun v => Real.exp (ψ v)) g c ρ p d| ≤ 4 * C₁ * Real.sqrt e * ‖d‖ := by
    intro d
    have h1 := le_test (hg.sub (leF_int hw p c ρ)) d
    have h2 : (∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |(g - leF (fun v => Real.exp (ψ v)) p) v|) ≤ C₁ * (2 * Real.sqrt e) := by
      refine le_trans (le_of_eq ?_) hM
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show (1 + ‖v‖ ^ 2) * |g v - Real.exp (ψ v) * Real.exp (leT p v)| = _
      rw [hpe]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ‖d‖)
    have h4 : 2 * ‖d‖ * (C₁ * (2 * Real.sqrt e)) = 4 * C₁ * Real.sqrt e * ‖d‖ := by ring
    have h5 : |leScore (fun v => Real.exp (ψ v)) g c ρ p d| ≤
        2 * ‖d‖ * ∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |(g - leF (fun v => Real.exp (ψ v)) p) v| := h1
    linarith
  obtain ⟨q, hqr, hqd, hq0⟩ := le_solve hw hg hlam hr0 hs0 (hκ' e he0 heκ)
    (fun h hh => hgap _ hw p h (by linarith [hpb.1]) (by linarith) c ρ hsub) hscore
  have hqn : ‖q‖ ≤ L₀ + 1 := by
    have h1 := norm_add_le (q - p) p
    rw [sub_add_cancel] at h1
    linarith [hpb.1]
  have hqc : q.2.2 ≤ -(c₀ / 2) := by
    have h1 : |q.2.2 - p.2.2| ≤ ‖q - p‖ := (norm_snd_le (q - p).2).trans (norm_snd_le (q - p))
    linarith [le_abs_self (q.2.2 - p.2.2), hpb.2]
  have hqc0 : q.2.2 < 0 := by linarith
  have hqL : ‖q‖ ≤ L := by linarith
  have hpL : ‖p‖ ≤ L := by linarith [hpb.1]
  have hpL' : ‖p'‖ ≤ L := by linarith [hpb'.1]
  have hpc : p.2.2 ≤ -(c₀ / 2) := by linarith [hpb.2]
  have hpc' : p'.2.2 ≤ -(c₀ / 2) := by linarith [hpb'.2]
  have hqe : ∀ v, leMx (leA q) (leV q) (leTh q.2.2) v = Real.exp (leT q v) := leDec_exp hqc0
  have hFq : (fun v => Real.exp (ψ v) * leMx (leA q) (leV q) (leTh q.2.2) v) = leF (fun v => Real.exp (ψ v)) q := by
    funext v
    rw [hqe]
    rfl
  have hM₁ : IntegrableOn (leMx a₁ U₁ θ₁) (Metric.closedBall c ρ) := by
    have h1 : leMx a₁ U₁ θ₁ = fun v => Real.exp (leT p' v) := funext fun v => (hpe' v).symm
    rw [h1]
    exact (Real.continuous_exp.comp (leT_cont p')).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hFi := leF_int hw q c ρ
  -- the distance to the Maxwellian with the same moments
  have hcmp : lam * ‖q - p'‖ ≤ 2 * D₂ * η := by
    refine le_compare hw hg (by positivity) (hgap _ hw p' (q - p') hpL' ?_ c ρ hsub) hq0 ?_
    · linarith [norm_sub_le q p', hpb'.1]
    · have h1 : leScore (fun v => Real.exp (ψ v)) g c ρ p' (q - p') =
          (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) * leT (q - p') v) +
            ∫ v in Metric.closedBall c ρ, (leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v) * leT (q - p') v := by
        have i1 : IntegrableOn (fun v => (g v - leMx a₁ U₁ θ₁ v) * leT (q - p') v) (Metric.closedBall c ρ) :=
          le_gint (hg.sub hM₁) (leT_cont _)
        have i2 : IntegrableOn (fun v => (leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v) * leT (q - p') v) (Metric.closedBall c ρ) :=
          le_gint (hM₁.sub (leF_int hw p' c ρ)) (leT_cont _)
        rw [← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        show (g v - leF (fun v => Real.exp (ψ v)) p' v) * leT (q - p') v = (g v - leMx a₁ U₁ θ₁ v) * leT (q - p') v +
          (leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v) * leT (q - p') v
        ring
      have h2 : (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) * leT (q - p') v) = 0 :=
        le_orth_to (hg.sub hM₁) hO₁ hO₂ hO₃ (q - p')
      rw [h1, h2, zero_add]
      have h3 : |∫ v in Metric.closedBall c ρ, (leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v) * leT (q - p') v| ≤
          2 * ‖q - p'‖ * ∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v| :=
        le_test (hM₁.sub (leF_int hw p' c ρ)) (q - p')
      have h4 := hdiff₂ ψ η hψ hη p' p' hpL' hpc' hpL' hpc' c ρ
      rw [sub_self, norm_zero, add_zero] at h4
      have i3 : IntegrableOn (fun v => (1 + ‖v‖) ^ 2 * |Real.exp (leT p' v) - Real.exp (ψ v) * Real.exp (leT p' v)|) (Metric.closedBall c ρ) := by
        have i4 : IntegrableOn (fun v => Real.exp (leT p' v) - Real.exp (ψ v) * Real.exp (leT p' v)) (Metric.closedBall c ρ) :=
          ((Real.continuous_exp.comp (leT_cont p')).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).sub (leF_int hw p' c ρ)
        exact (le_gint i4.abs ((continuous_const.add continuous_norm).pow 2)).congr (ae_of_all _ fun v => mul_comm _ _)
      have h5 : (∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |leMx a₁ U₁ θ₁ v - leF (fun v => Real.exp (ψ v)) p' v|) ≤
          ∫ v in Metric.closedBall c ρ, (1 + ‖v‖) ^ 2 * |Real.exp (leT p' v) - Real.exp (ψ v) * Real.exp (leT p' v)| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (by positivity) (abs_nonneg _)) i3 (ae_of_all _ fun v => ?_)
        show (1 + ‖v‖ ^ 2) * |leMx a₁ U₁ θ₁ v - Real.exp (ψ v) * Real.exp (leT p' v)| ≤
          (1 + ‖v‖) ^ 2 * |Real.exp (leT p' v) - Real.exp (ψ v) * Real.exp (leT p' v)|
        rw [← hpe' v]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h6 : (1 + ‖v‖) ^ 2 = 1 + ‖v‖ ^ 2 + 2 * ‖v‖ := by ring
        linarith [norm_nonneg v]
      have h7 := mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity : 0 ≤ 2 * ‖q - p'‖)
      have h8 : 2 * ‖q - p'‖ * (D₂ * η) = 2 * D₂ * η * ‖q - p'‖ := by ring
      linarith
  have hqp' : ‖q - p'‖ ≤ 2 * D₂ / lam * η := by
    have h1 : ‖q - p'‖ ≤ 2 * D₂ * η / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    have h2 : 2 * D₂ * η / lam = 2 * D₂ / lam * η := by ring
    linarith
  have hqp : ‖q - p‖ ≤ 4 * C₁ / lam * Real.sqrt e := by
    have h1 : ‖q - p‖ ≤ 4 * C₁ * Real.sqrt e / lam := by
      rw [le_div_iff₀ hlam]
      linarith
    have h2 : 4 * C₁ * Real.sqrt e / lam = 4 * C₁ / lam * Real.sqrt e := by ring
    linarith
  have hb := hbox q hqL hqc
  refine ⟨leA q, leV q, leTh q.2.2, ?_, ?_, ?_, hM₁, ?_, ?_⟩
  · have h1 : Cd ≤ Cd + Cd * (4 * C₁ / lam) + Dn * (1 + 2 * D₂ / lam) := by linarith
    have h2 := inv_anti₀ (by linarith : 0 < Cd) h1
    exact ⟨h2.trans hb.a₁, hb.a₂.trans h1, hb.U₁.trans h1, h2.trans hb.θ₁, hb.θ₂.trans h1⟩
  · have h1 := hlip q p hqL hqc hpL hpc
    rw [hp, leA_leEnc (hb₀.posa hP) (hb₀.posθ hP), leV_leEnc (hb₀.posθ hP), leTh_leEnc (hb₀.posθ hP), ← hp] at h1
    have h2 := mul_le_mul_of_nonneg_left hqp (by linarith : 0 ≤ Cd)
    have h3 := mul_nonneg (by linarith : 0 ≤ Cd) (Real.sqrt_nonneg e)
    have h4 := mul_nonneg q2 (Real.sqrt_nonneg e)
    have h5 : (Cd + Cd * (4 * C₁ / lam) + Dn * (1 + 2 * D₂ / lam)) * Real.sqrt e =
      Cd * Real.sqrt e + Cd * (4 * C₁ / lam * Real.sqrt e) + Dn * (1 + 2 * D₂ / lam) * Real.sqrt e := by ring
    linarith
  · have h1 := le_orth_of (hg.sub hFi) fun d => hq0 d
    have h2 : ∀ v, Real.exp (ψ v) * leMx (leA q) (leV q) (leTh q.2.2) v = leF (fun v => Real.exp (ψ v)) q v := fun v => congrFun hFq v
    simp only [h2]
    exact h1
  · rw [hFq]
    exact hFi
  · have h1 := hdiffn ψ η hψ hη p' q hpL' hpc' hqL hqc c ρ
    simp only [hpe', ← hqe] at h1
    have h2' := mul_le_mul_of_nonneg_left hqp' hDn
    have h3 := mul_nonneg (by linarith : 0 ≤ Cd) hη0
    have h4 := mul_nonneg q1 hη0
    have h5 : (Cd + Cd * (4 * C₁ / lam) + Dn * (1 + 2 * D₂ / lam)) * η =
      Cd * η + Cd * (4 * C₁ / lam) * η + (Dn * η + Dn * (2 * D₂ / lam * η)) := by ring
    have h6 : Dn * (η + ‖q - p'‖) = Dn * η + Dn * ‖q - p'‖ := by ring
    linarith

/-! ### The interface with the definitions of the project -/

private lemma i_ang (v : Vec3) : 0 ≤ ang v ∧ ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
    | exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))⟩
    | (unfold ang; exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))⟩)

private lemma i_max {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (U v : Vec3) : maxwellian a U θ v = leMx a U θ v := by
  have h : 0 < 2 * Real.pi * θ := mul_pos (by linarith [Real.pi_pos]) hθ
  first
    | (unfold maxwellian leMx
       rw [Real.rpow_def_of_pos h, mul_assoc, ← Real.exp_add]
       congr 2
       ring
       done)
    | (unfold maxwellian leMx
       rw [Real.rpow_def_of_pos h, div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]
       congr 2
       ring
       done)

private lemma i_ball (R : ℝ) (g : Vec3 → ℝ) : ballB R g = Metric.closedBall (bulkCenter g) (R * bulkRadius g) := by
  first
    | rfl
    | (ext v
       rw [Metric.mem_closedBall, dist_eq_norm]
       exact Iff.rfl)

private lemma i_gas (P : Loc) (v : Vec3) : P.gas v = Real.exp (P.ψ v) * maxwellian P.S.ρ (P.S.u • e1) P.S.θ v := by
  first
    | exact mul_comm _ _
    | rfl

private lemma i_loc (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) : P.locGas a V ϑ v = Real.exp (P.ψ v) * maxwellian a V ϑ v := by
  first
    | exact mul_comm _ _
    | rfl

private lemma i_e1 : ‖(e1 : Vec3)‖ = 1 := stdBasis_norm 0

private lemma i_adm {m B K b δ ε : ℝ} {q : ℕ} {P : Loc} (h : P.Adm m B K q b δ ε) : P.S.InBox m B ∧ Measurable P.ψ := ⟨h.box, h.meas⟩

private lemma i_box {m B : ℝ} {P : Loc} (h : P.S.InBox m B) : m ≤ P.S.ρ ∧ P.S.ρ ≤ B ∧ |P.S.u| ≤ B ∧ m ≤ P.S.θ ∧ P.S.θ ≤ B := by
  first
    | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | exact ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
    | exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
    | exact ⟨h.1.1, h.1.2, h.2.2, h.2.1.1, h.2.1.2⟩
    | exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma i_near {κ R : ℝ} {A : ℕ} {P : Loc} {g : Vec3 → ℝ} (h : P.Near κ A R g) : VelFin g ∧ velEnt g P.gas < κ :=
  ⟨h.fin, h.near⟩

private lemma i_near_mono {κ κ' R : ℝ} {A : ℕ} {P : Loc} {g : Vec3 → ℝ} (hκ : κ ≤ κ') (h : P.Near κ A R g) : P.Near κ' A R g :=
  ⟨h.fin, lt_of_lt_of_le h.near hκ, h.small⟩

/-- The bound for `ψ`. This is `mo_bound` of `Moments.lean`, which is private there. -/
private lemma i_psi {K b ε m B δ : ℝ} {q : ℕ} (hb : 0 ≤ b) (hε : ε ∈ Ioc (0 : ℝ) 1) {P : Loc} (hP : P.Adm m B K q b δ ε) (v : Vec3) :
    |P.ψ v| ≤ |K| * 2 ^ q * (ε * (ε ^ (-b)) ^ q) := by
  have hR := one_le_R hb hε
  refine (hP.bound v).trans ?_
  calc K * ε * angCut (ε ^ (-b)) v ^ q ≤ |K| * ε * (2 * ε ^ (-b)) ^ q :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε.1.le) (pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_R hR v) q)
          (pow_nonneg (angCut_nonneg _ _) _) (mul_nonneg (abs_nonneg _) hε.1.le)
    _ = _ := by rw [mul_pow]; ring

/-- The conditions for `ψ` hold also with a larger `ε'` and a larger `b₁` that give the same `R`. -/
private lemma i_mono {K b b₁ ε ε' m B δ : ℝ} {q : ℕ} (hb : 0 < b) (hb₁ : b ≤ b₁) (hε : 0 < ε) (hεε : ε ≤ ε') (hε' : ε' < 1)
    (hR : ε' ^ (-b₁) = ε ^ (-b)) {P : Loc} (hP : P.Adm m B K q b δ ε) : P.Adm m B K q b₁ δ ε' := by
  refine ⟨hP.box, hP.meas, fun v => ?_, fun v hv => hP.far v ?_⟩
  · rw [hR]
    have h1 := hP.bound v
    have h2 : 0 < angCut (ε ^ (-b)) v ^ q := pow_pos (one_pos.trans_le (one_le_angCut _ v)) q
    have hK : 0 ≤ K := by
      by_contra hK
      have h3 := mul_pos (mul_pos (neg_pos.2 (not_le.1 hK)) hε) h2
      linarith [abs_nonneg (P.ψ v)]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεε hK) h2.le)
  · rwa [hR] at hv

private lemma i_vint {g : Vec3 → ℝ} (h : VelFin g) : Integrable g ∧ Integrable fun v => ang v ^ 2 * g v :=
  ⟨h.integrable, velFin_int h (φ := fun v => ang v ^ 2) (ErrDenseAux.measurable_ang.pow_const 2) zero_le_one fun v => by
    rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]⟩

/-- The Maxwellian with the same moments on the ball as the gas: `near_equilibrium` for `bulkScale g`, scaled back. -/
private lemma i_gasnear (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
        ∃ (a : ℝ) (U : Vec3) (θ : ℝ), LEbox C a U θ ∧ BallOrth (ε ^ (-b)) g (maxwellian a U θ) ∧
          (∫ v in ballB (ε ^ (-b)) g, ang v ^ 4 * |g v - maxwellian a U θ v|) ≤ C * ((ε ^ (-b)) ^ (3 * q + 8))⁻¹ := by
  obtain ⟨κn, hκn, δn, hδn, Kn, hKn, hloc⟩ := loc_near (B := B) hm
  obtain ⟨η₀, hη₀, hhalf, htemp, ⟨R₀, hR₀, C, hC, hnear⟩, -⟩ := near_equilibrium H
  obtain ⟨CN, hCN, hnear⟩ := hnear (3 * q + 8)
  have hT : 0 < natTemp := by linarith
  have hKn0 : 0 < Kn := by linarith
  have w1 : 0 ≤ Kn ^ 2 * (2 / natTemp) := by positivity
  have w2 : 0 ≤ Kn ^ 2 * (2 * natTemp) := by positivity
  have w3 : 0 ≤ (3 * Kn) ^ 4 * Kn * (C + CN) := by positivity
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 2 * Kn + Kn ^ 2 * (2 / natTemp) + Kn ^ 2 * (2 * natTemp) + (3 * Kn) ^ 4 * Kn * (C + CN) := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨C0, by rw [hC0]; linarith, κn, hκn, δn, hδn, 16 + 2 * (3 * q + 11), fun A hA => ⟨(2 * ((q : ℝ) + 1))⁻¹, by positivity, fun b hb => ?_⟩⟩
  have hbq : b * q ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hb.2 (by linarith : 0 ≤ (q : ℝ) + 1)
    have h2 : (2 * ((q : ℝ) + 1))⁻¹ * ((q : ℝ) + 1) = 1 / 2 := by field_simp
    linarith [hb.1]
  obtain ⟨ε₁, hε₁, hloc⟩ := hloc K q b hb.1 hbq
  obtain ⟨ε₂, hε₂, hlarge⟩ := R_large hb.1 R₀
  refine ⟨min ε₁ ε₂, ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, fun ε hε δ hδ P hP g hg => ?_⟩
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, -⟩ := hloc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ P hP g hg.fin hg.near
  have hR := hlarge ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hsmall := hg.small
  rw [i_ball]
  obtain ⟨R, hRd⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRd] at hR hsmall ⊢
  clear hRd
  have hρ : 0 < dens g := (inv_pos.2 hKn0).trans_le r1
  have hr : 0 < bulkRadius g := (inv_pos.2 hKn0).trans_le r3
  have hR2 : 2 ≤ R := hR₀.trans hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hnorm := isNormal_bulkScale hg.fin hρ
  have hD : entProd (bulkScale g) ≤ ENNReal.ofReal (R ^ 16)⁻¹ :=
    hsmall.trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hR0 _) (pow_le_pow_right₀ hR1 (by omega))))
  have hD' : (entProd (bulkScale g)).toReal ≤ ((R ^ (3 * q + 11))⁻¹) ^ 2 := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hsmall).trans ?_
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos hR0 _) (pow_le_pow_right₀ hR1 (by omega))
  obtain ⟨α, U, θ, hd, hs, -, hnb⟩ := hnear R hR (bulkScale g) hnorm hD
  have hdist := hnb.dist
  unfold natDist at hd
  have n1 := abs_nonneg (α - 1)
  have n2 := norm_nonneg U
  have n3 := abs_nonneg (θ - natTemp)
  have a1 := abs_le.1 (by linarith : |α - 1| ≤ 1 / 2)
  have a2 : ‖U‖ ≤ 1 / 2 := by linarith
  have a3 := abs_le.1 (by linarith : |θ - natTemp| ≤ natTemp / 2)
  have hα0 : 0 < α := by linarith [a1.1]
  have hθ0 : 0 < θ := by linarith [a3.1]
  have hsq : Real.sqrt (entProd (bulkScale g)).toReal ≤ (R ^ (3 * q + 11))⁻¹ :=
    Real.sqrt_le_iff.2 ⟨by positivity, hD'⟩
  have hdist' : (∫ v in Metric.closedBall (0 : Vec3) R, ang v ^ 4 * |bulkScale g v - maxwellian α U θ v|) ≤ (C + CN) * (R ^ (3 * q + 8))⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C * R ^ 3)
    have h2 : C * R ^ 3 * (R ^ (3 * q + 11))⁻¹ = C * (R ^ (3 * q + 8))⁻¹ := by
      rw [show 3 * q + 11 = 3 * q + 8 + 3 by ring, pow_add R (3 * q + 8) 3, mul_inv]
      field_simp
    linarith only [hdist, h1, h2]
  have hϑ0 : 0 < bulkRadius g ^ 2 * θ := by positivity
  have ha0 : 0 < dens g * α := by positivity
  have maxint : ∀ {a ϑ : ℝ} (V : Vec3), 0 < a → 0 < ϑ → Integrable (maxwellian a V ϑ) := fun V ha hϑ =>
    (CorrAux.maxwellian_moment 0 le_rfl ha hϑ V).congr (ae_of_all _ fun v => by simp only [Real.rpow_zero, one_mul])
  have iB : IntegrableOn (fun v => g v - maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) v)
      (Metric.closedBall (bulkCenter g) (R * bulkRadius g)) := (hg.fin.integrable.sub (maxint _ ha0 hϑ0)).integrableOn
  have iS : IntegrableOn (fun v => bulkScale g v - maxwellian α U θ v) (Metric.closedBall (0 : Vec3) R) :=
    (hnorm.fin.integrable.sub (maxint _ hα0 hθ0)).integrableOn
  -- the scaling
  have key : ∀ z, bulkRadius g ^ 3 * (g (bulkCenter g + bulkRadius g • z) -
      maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) (bulkCenter g + bulkRadius g • z)) =
      dens g * (bulkScale g z - maxwellian α U θ z) := by
    intro z
    have h1 := NearAux.maxwellian_scaled (ρ := dens g) (α := α) hr hθ0 (bulkCenter g) U z
    have h2 : bulkScale g z = (dens g)⁻¹ * bulkRadius g ^ 3 * g (bulkCenter g + bulkRadius g • z) := rfl
    have h3 : dens g * bulkScale g z = bulkRadius g ^ 3 * g (bulkCenter g + bulkRadius g • z) := by
      rw [h2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    rw [mul_sub, mul_sub, h1, h3]
  refine ⟨dens g * α, bulkCenter g + bulkRadius g • U, bulkRadius g ^ 2 * θ, ?_, ?_, ?_⟩
  · -- the box
    have hC2 : 2 * Kn ≤ C0 := by rw [hC0]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc C0⁻¹ ≤ (2 * Kn)⁻¹ := inv_anti₀ (by positivity) hC2
        _ = Kn⁻¹ * (1 / 2) := by rw [mul_inv]; ring
        _ ≤ dens g * α := mul_le_mul r1 (by linarith [a1.1]) (by norm_num) hρ.le
    · have := mul_le_mul r2 (by linarith [a1.2] : α ≤ 3 / 2) hα0.le hKn0.le
      linarith
    · have h1 := norm_add_le (bulkCenter g) (bulkRadius g • U)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h1
      have h2 := mul_le_mul r4 a2 n2 hKn0.le
      linarith
    · have h1 : Kn ^ 2 * (2 / natTemp) ≤ C0 := by rw [hC0]; linarith
      calc C0⁻¹ ≤ (Kn ^ 2 * (2 / natTemp))⁻¹ := inv_anti₀ (by positivity) h1
        _ = Kn⁻¹ ^ 2 * (natTemp / 2) := by rw [mul_inv, inv_pow, inv_div]
        _ ≤ bulkRadius g ^ 2 * θ := mul_le_mul (pow_le_pow_left₀ (by positivity) r3 2) (by linarith [a3.1]) (by positivity) (by positivity)
    · have h1 := mul_le_mul (pow_le_pow_left₀ hr.le r4 2) (by linarith [a3.2] : θ ≤ 2 * natTemp) hθ0.le (by positivity)
      have h2 : Kn ^ 2 * (2 * natTemp) ≤ C0 := by rw [hC0]; linarith
      exact h1.trans h2
  · -- the moments
    show (∫ v in ballB R g, _) = 0 ∧ (∫ v in ballB R g, _) = 0 ∧ (∫ v in ballB R g, _) = 0
    rw [i_ball]
    refine le_orth_of iB fun d => ?_
    have h1 : ∀ z, leT d (bulkCenter g + bulkRadius g • z) =
        leT (leT d (bulkCenter g), bulkRadius g • (d.2.1 + (2 * d.2.2) • bulkCenter g), d.2.2 * bulkRadius g ^ 2) z := by
      intro z
      unfold leT
      rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      ring
    have h2 := NearAux.affine_set (bulkCenter g) hr R
      (fun v => (g v - maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) v) * leT d v)
    refine h2.trans ?_
    rw [← integral_const_mul]
    have h3 := le_orth_to iS hs.1 hs.2.1 hs.2.2
      (leT d (bulkCenter g), bulkRadius g • (d.2.1 + (2 * d.2.2) • bulkCenter g), d.2.2 * bulkRadius g ^ 2)
    calc _ = ∫ z in Metric.closedBall (0 : Vec3) R, dens g * ((bulkScale g z - maxwellian α U θ z) *
          leT (leT d (bulkCenter g), bulkRadius g • (d.2.1 + (2 * d.2.2) • bulkCenter g), d.2.2 * bulkRadius g ^ 2) z) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          show bulkRadius g ^ 3 * ((g (bulkCenter g + bulkRadius g • z) - maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U)
            (bulkRadius g ^ 2 * θ) (bulkCenter g + bulkRadius g • z)) * leT d (bulkCenter g + bulkRadius g • z)) = _
          rw [← mul_assoc, key z, h1 z, mul_assoc]
      _ = 0 := by rw [integral_const_mul, h3, mul_zero]
  · -- the distance
    have h2 := NearAux.affine_set (bulkCenter g) hr R
      (fun v => ang v ^ 4 * |g v - maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) v|)
    refine le_of_eq_of_le h2 ?_
    rw [← integral_const_mul]
    have i1 : IntegrableOn (fun z => ang z ^ 4 * |bulkScale g z - maxwellian α U θ z|) (Metric.closedBall (0 : Vec3) R) :=
      (le_gint (Integrable.abs iS) (ErrDenseAux.continuous_ang.pow 4)).congr (ae_of_all _ fun z => mul_comm _ _)
    have hpt : ∀ z, bulkRadius g ^ 3 * (ang (bulkCenter g + bulkRadius g • z) ^ 4 * |g (bulkCenter g + bulkRadius g • z) -
        maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) (bulkCenter g + bulkRadius g • z)|) ≤
        (3 * Kn) ^ 4 * Kn * (ang z ^ 4 * |bulkScale g z - maxwellian α U θ z|) := by
      intro z
      have h3 := NearAux.ang_affine hKn r5 hr.le r4 z
      have h4 := pow_le_pow_left₀ (i_ang _).1 h3 4
      have h5 := congrArg abs (key z)
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr 3), abs_of_pos hρ] at h5
      have h6 : bulkRadius g ^ 3 * (ang (bulkCenter g + bulkRadius g • z) ^ 4 * |g (bulkCenter g + bulkRadius g • z) -
          maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ) (bulkCenter g + bulkRadius g • z)|) =
          ang (bulkCenter g + bulkRadius g • z) ^ 4 * (dens g * |bulkScale g z - maxwellian α U θ z|) := by
        rw [← h5]
        ring
      rw [h6]
      refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right r2 (abs_nonneg _)) (mul_nonneg hρ.le (abs_nonneg _))
        (pow_nonneg (mul_nonneg (by linarith) (i_ang z).1) 4)).trans (le_of_eq ?_)
      ring
    have h7 : (∫ z in Metric.closedBall (0 : Vec3) R, bulkRadius g ^ 3 * (ang (bulkCenter g + bulkRadius g • z) ^ 4 *
        |g (bulkCenter g + bulkRadius g • z) - maxwellian (dens g * α) (bulkCenter g + bulkRadius g • U) (bulkRadius g ^ 2 * θ)
          (bulkCenter g + bulkRadius g • z)|)) ≤ ∫ z in Metric.closedBall (0 : Vec3) R, (3 * Kn) ^ 4 * Kn *
            (ang z ^ 4 * |bulkScale g z - maxwellian α U θ z|) :=
      integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (pow_nonneg hr.le 3) (mul_nonneg (pow_nonneg (i_ang _).1 4) (abs_nonneg _)))
        (i1.const_mul _) (ae_of_all _ hpt)
    refine h7.trans ?_
    rw [integral_const_mul]
    have h8 := mul_le_mul_of_nonneg_left hdist' (by positivity : 0 ≤ (3 * Kn) ^ 4 * Kn)
    have h9 : 0 ≤ (R ^ (3 * q + 8))⁻¹ := by positivity
    have h10 := mul_le_mul_of_nonneg_right (by rw [hC0]; linarith : (3 * Kn) ^ 4 * Kn * (C + CN) ≤ C0) h9
    linarith only [h8, h10]

/-! ### The proof of the theorem -/

private lemma LEbox.mono {P P' a θ : ℝ} {U : Vec3} (hP : 0 < P) (h : P ≤ P') (hb : LEbox P a U θ) : LEbox P' a U θ :=
  ⟨(inv_anti₀ hP h).trans hb.a₁, hb.a₂.trans h, hb.U₁.trans h, (inv_anti₀ hP h).trans hb.θ₁, hb.θ₂.trans h⟩

private lemma le_ang_cont : Continuous (ang : Vec3 → ℝ) := by
  have h : (ang : Vec3 → ℝ) = fun v => Real.sqrt (1 + ‖v‖ ^ 2) := by
    funext v
    rw [← (i_ang v).2, Real.sqrt_sq (i_ang v).1]
  rw [h]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

private lemma le_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  refine le_of_not_gt fun h => ?_
  have h1 := norm_nonneg v
  have h2 : (1 + ‖v‖) ^ 2 < ang v ^ 2 := by nlinarith only [h, h1]
  rw [(i_ang v).2] at h2
  have h3 : (1 + ‖v‖) ^ 2 = 1 + 2 * ‖v‖ + ‖v‖ ^ 2 := by ring
  linarith

/-- The hypothesis of `le_core` on the moments, from an integral over the whole space. -/
private lemma le_ball_mom {P : Loc} {g : Vec3 → ℝ} (hg : VelFin g) (hP : VelFin P.gas) (hθ : 0 < P.S.θ) (c : Vec3) (ρ : ℝ) :
    (∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |g v - Real.exp (P.ψ v) * leMx P.S.ρ (P.S.u • e1) P.S.θ v|) ≤
      ∫ v, ang v ^ 2 * |g v - P.gas v| := by
  have e : (fun v => (1 + ‖v‖ ^ 2) * |g v - Real.exp (P.ψ v) * leMx P.S.ρ (P.S.u • e1) P.S.θ v|) = fun v => ang v ^ 2 * |g v - P.gas v| := by
    funext v
    rw [i_gas, i_max hθ, (i_ang v).2]
  rw [e]
  have h1 : Integrable fun v => ang v ^ 2 * g v - ang v ^ 2 * P.gas v := (i_vint hg).2.sub (i_vint hP).2
  have h2 : Integrable fun v => ang v ^ 2 * |g v - P.gas v| := by
    refine h1.abs.congr (ae_of_all _ fun v => ?_)
    show |ang v ^ 2 * g v - ang v ^ 2 * P.gas v| = ang v ^ 2 * |g v - P.gas v|
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (ang v))]
  exact setIntegral_le_integral h2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- The last integral, from the two parts `g - M'` and `M' - F`. -/
private lemma le_last {g M F : Vec3 → ℝ} {c : Vec3} {ρ X : ℝ} (q : ℕ) (hg : IntegrableOn g (Metric.closedBall c ρ))
    (hM : IntegrableOn M (Metric.closedBall c ρ)) (hF : IntegrableOn F (Metric.closedBall c ρ))
    (hX : ∀ v ∈ Metric.closedBall c ρ, 1 + ‖v‖ ≤ X) :
    (∫ v in Metric.closedBall c ρ, ang v ^ (q + 4) * |g v - F v|) ≤
      X ^ q * (∫ v in Metric.closedBall c ρ, ang v ^ 4 * |g v - M v|) + ∫ v in Metric.closedBall c ρ, (1 + ‖v‖) ^ (q + 4) * |M v - F v| := by
  have h1 : IntegrableOn (fun v => ang v ^ 4 * |g v - M v|) (Metric.closedBall c ρ) := by
    have h : IntegrableOn (fun v => g v - M v) (Metric.closedBall c ρ) := hg.sub hM
    exact (le_gint h.abs (le_ang_cont.pow 4)).congr (ae_of_all _ fun v => mul_comm _ _)
  have h2 : IntegrableOn (fun v => (1 + ‖v‖) ^ (q + 4) * |M v - F v|) (Metric.closedBall c ρ) := by
    have h : IntegrableOn (fun v => M v - F v) (Metric.closedBall c ρ) := hM.sub hF
    exact (le_gint h.abs ((continuous_const.add continuous_norm).pow (q + 4))).congr (ae_of_all _ fun v => mul_comm _ _)
  have h3 : IntegrableOn (fun v => X ^ q * (ang v ^ 4 * |g v - M v|)) (Metric.closedBall c ρ) := h1.const_mul _
  rw [← integral_const_mul, ← integral_add h3 h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (pow_nonneg (i_ang v).1 _) (abs_nonneg _)) (h3.add h2)
    (ae_restrict_of_forall_mem measurableSet_closedBall fun v hv => ?_)
  show ang v ^ (q + 4) * |g v - F v| ≤ X ^ q * (ang v ^ 4 * |g v - M v|) + (1 + ‖v‖) ^ (q + 4) * |M v - F v|
  have h4 : |g v - F v| ≤ |g v - M v| + |M v - F v| := by
    have h := abs_add_le (g v - M v) (M v - F v)
    rwa [sub_add_sub_cancel] at h
  have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (i_ang v).1 (q + 4))
  have h6 : ang v ^ q ≤ X ^ q := pow_le_pow_left₀ (i_ang v).1 ((le_ang_le v).trans (hX v hv)) q
  have h7 : ang v ^ (q + 4) ≤ (1 + ‖v‖) ^ (q + 4) := pow_le_pow_left₀ (i_ang v).1 (le_ang_le v) _
  have h8 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (pow_nonneg (i_ang v).1 4) (abs_nonneg (g v - M v)))
  have h9 := mul_le_mul_of_nonneg_right h7 (abs_nonneg (M v - F v))
  have h10 : ang v ^ (q + 4) * (|g v - M v| + |M v - F v|) = ang v ^ q * (ang v ^ 4 * |g v - M v|) + ang v ^ (q + 4) * |M v - F v| := by
    rw [pow_add]
    ring
  linarith

/-- The ball contains the unit ball, and its velocities are at most a multiple of `R`. -/
private lemma le_geom {Kn R r : ℝ} {c : Vec3} (hK : 1 ≤ Kn) (hr : Kn⁻¹ ≤ r) (hr' : r ≤ Kn) (hc : ‖c‖ ≤ Kn) (hR : Kn * (1 + Kn) ≤ R) :
    Metric.closedBall (0 : Vec3) 1 ⊆ Metric.closedBall c (R * r) ∧ ∀ v ∈ Metric.closedBall c (R * r), 1 + ‖v‖ ≤ 3 * Kn * R := by
  have hK0 : 0 < Kn := by linarith
  have hR1 : 1 ≤ R := by nlinarith only [hK, hR]
  have hKR : Kn ≤ Kn * R := by nlinarith only [hK, hR1]
  constructor
  · intro v hv
    have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    have h2 : R * Kn⁻¹ ≤ R * r := mul_le_mul_of_nonneg_left hr (by linarith)
    have h3 : 1 + Kn ≤ R * Kn⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hK0]
      linarith
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le v c]
  · intro v hv
    have h1 : ‖v - c‖ ≤ R * r := by
      rw [← dist_eq_norm]
      exact hv
    have h2 : R * r ≤ R * Kn := mul_le_mul_of_nonneg_left hr' (by linarith)
    have h3 := norm_add_le (v - c) c
    rw [sub_add_cancel] at h3
    have h4 : 3 * Kn * R = 3 * (Kn * R) := by ring
    have h5 : R * Kn = Kn * R := mul_comm _ _
    linarith

/-- The parameters of the reference are in a box. -/
private lemma le_ref_box {m B C : ℝ} (hm : 0 < m) (hC : 1 ≤ C) {P : Loc} (h : P.S.InBox m B) :
    LEbox (C + |B| + m⁻¹) P.S.ρ (P.S.u • e1) P.S.θ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := i_box h
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have hB := le_abs_self B
  have hB0 := abs_nonneg B
  have hlow : (C + |B| + m⁻¹)⁻¹ ≤ m := by
    have h6 := inv_anti₀ hmi (by linarith : m⁻¹ ≤ C + |B| + m⁻¹)
    rwa [inv_inv] at h6
  refine ⟨hlow.trans h1, by linarith, ?_, hlow.trans h4, by linarith⟩
  rw [norm_smul, i_e1, mul_one, Real.norm_eq_abs]
  linarith

/-- The statement at one point, when all the constants are chosen. -/
private lemma le_point {Kn C₀ C₂ C₃ Cm P₀ κ R ε : ℝ} (q : ℕ) (hKn : 1 ≤ Kn) (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃) (hP₀ : 1 ≤ P₀)
    (hC₀ : 1 ≤ C₀)
    (hcore : ∀ (ψ : Vec3 → ℝ) (η : ℝ), Measurable ψ → (∀ v, |ψ v| ≤ η) → η ≤ 1 →
      ∀ (g : Vec3 → ℝ) (c : Vec3) (ρ : ℝ), IntegrableOn g (Metric.closedBall c ρ) →
      Metric.closedBall (0 : Vec3) 1 ⊆ Metric.closedBall c ρ →
      ∀ (a₀ : ℝ) (U₀ : Vec3) (θ₀ : ℝ), LEbox P₀ a₀ U₀ θ₀ → ∀ (a₁ : ℝ) (U₁ : Vec3) (θ₁ : ℝ), LEbox P₀ a₁ U₁ θ₁ →
      ∀ e : ℝ, 0 ≤ e → e < κ →
      (∫ v in Metric.closedBall c ρ, (1 + ‖v‖ ^ 2) * |g v - Real.exp (ψ v) * leMx a₀ U₀ θ₀ v|) ≤ Cm * (2 * Real.sqrt e) →
      (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v)) = 0 → (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) • v) = 0 →
      (∫ v in Metric.closedBall c ρ, (g v - leMx a₁ U₁ θ₁ v) * ‖v‖ ^ 2) = 0 →
      ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), LEbox C₀ a V ϑ ∧ |a - a₀| + ‖V - U₀‖ + |ϑ - θ₀| ≤ C₀ * Real.sqrt e ∧
        ((∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v)) = 0 ∧
          (∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v) • v) = 0 ∧
          (∫ v in Metric.closedBall c ρ, (g v - Real.exp (ψ v) * leMx a V ϑ v) * ‖v‖ ^ 2) = 0) ∧
        IntegrableOn (leMx a₁ U₁ θ₁) (Metric.closedBall c ρ) ∧
        IntegrableOn (fun v => Real.exp (ψ v) * leMx a V ϑ v) (Metric.closedBall c ρ) ∧
        (∫ v in Metric.closedBall c ρ, (1 + ‖v‖) ^ (q + 4) * |leMx a₁ U₁ θ₁ v - Real.exp (ψ v) * leMx a V ϑ v|) ≤ C₀ * η)
    {P : Loc} {g : Vec3 → ℝ} (hg : VelFin g) (hgas : VelFin P.gas) (hψm : Measurable P.ψ) (hψ : ∀ v, |P.ψ v| ≤ C₃ * (ε * R ^ q))
    (hε : 0 < ε) (hεR : ε * R ^ (3 * q + 8) ≤ 1) (hR : Kn * (1 + Kn) ≤ R) (hRC : C₃ ≤ R)
    (hr : Kn⁻¹ ≤ bulkRadius g) (hr' : bulkRadius g ≤ Kn) (hc : ‖bulkCenter g‖ ≤ Kn)
    (hbox : LEbox P₀ P.S.ρ (P.S.u • e1) P.S.θ) (he0 : 0 ≤ velEnt g P.gas) (he1 : velEnt g P.gas < κ) (hκ1 : κ < 1) (hCm : 0 ≤ Cm)
    (hmom : (∫ v, ang v ^ 2 * |g v - P.gas v|) ≤ Cm * (velEnt g P.gas + Real.sqrt (velEnt g P.gas)))
    {a₁ θ₁ : ℝ} {U₁ : Vec3} (hbox₁ : LEbox P₀ a₁ U₁ θ₁) (horth : BallOrth R g (maxwellian a₁ U₁ θ₁))
    (hnear : (∫ v in ballB R g, ang v ^ 4 * |g v - maxwellian a₁ U₁ θ₁ v|) ≤ C₂ * (R ^ (3 * q + 8))⁻¹) :
    ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), LEbox C₀ a V ϑ ∧
      |a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ| ≤ C₀ * Real.sqrt (velEnt g P.gas) ∧ BallOrth R g (P.locGas a V ϑ) ∧
      (∫ v in ballB R g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ ((3 * Kn) ^ q * C₂ + C₀ * C₃) * (R ^ (2 * q + 8))⁻¹ := by
  obtain ⟨hsub, hX⟩ := le_geom hKn hr hr' hc hR
  have hR1 : 1 ≤ R := hC₃.trans hRC
  have hR0 : 0 < R := by linarith
  have hη : C₃ * (ε * R ^ q) ≤ 1 := by
    have h1 : R ^ (3 * q + 8) = R ^ q * R ^ (2 * q + 7) * R := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have h2 : (1 : ℝ) ≤ R ^ (2 * q + 7) := one_le_pow₀ hR1
    have h3 : 0 ≤ ε * R ^ q := mul_nonneg hε.le (pow_nonneg hR0.le q)
    have h4 : ε * R ^ q * R ≤ ε * R ^ q * R * R ^ (2 * q + 7) := le_mul_of_one_le_right (mul_nonneg h3 hR0.le) h2
    have h5 : ε * R ^ q * R * R ^ (2 * q + 7) = ε * R ^ (3 * q + 8) := by
      rw [h1]
      ring
    have h6 : C₃ * (ε * R ^ q) ≤ R * (ε * R ^ q) := mul_le_mul_of_nonneg_right hRC h3
    have h7 : R * (ε * R ^ q) = ε * R ^ q * R := mul_comm _ _
    linarith
  have hθ₁ := hbox₁.posθ hP₀
  have hMx : maxwellian a₁ U₁ θ₁ = leMx a₁ U₁ θ₁ := funext fun v => i_max hθ₁ a₁ U₁ v
  have hgi : IntegrableOn g (Metric.closedBall (bulkCenter g) (R * bulkRadius g)) := (i_vint hg).1.integrableOn
  unfold BallOrth at horth
  rw [i_ball, hMx] at horth
  rw [i_ball, hMx] at hnear
  have hM : (∫ v in Metric.closedBall (bulkCenter g) (R * bulkRadius g),
      (1 + ‖v‖ ^ 2) * |g v - Real.exp (P.ψ v) * leMx P.S.ρ (P.S.u • e1) P.S.θ v|) ≤ Cm * (2 * Real.sqrt (velEnt g P.gas)) :=
    (le_ball_mom hg hgas (hbox.posθ hP₀) _ _).trans
      (hmom.trans (mul_le_mul_of_nonneg_left (le_sqrt_half he0 (by linarith)) hCm))
  obtain ⟨a, V, ϑ, hb, hd, ho, hMi, hFi, hlast⟩ := hcore P.ψ _ hψm hψ hη g _ _ hgi hsub _ _ _ hbox _ _ _ hbox₁ _ he0 he1 hM
    horth.1 horth.2.1 horth.2.2
  have hF : P.locGas a V ϑ = fun v => Real.exp (P.ψ v) * leMx a V ϑ v := by
    funext v
    rw [i_loc, i_max (hb.posθ hC₀)]
  refine ⟨a, V, ϑ, hb, hd, ?_, ?_⟩
  · unfold BallOrth
    rw [i_ball, hF]
    exact ho
  · rw [i_ball, hF]
    have h1 := le_last q hgi hMi hFi hX
    have h2 : (3 * Kn * R) ^ q * (∫ v in Metric.closedBall (bulkCenter g) (R * bulkRadius g), ang v ^ 4 * |g v - leMx a₁ U₁ θ₁ v|) ≤
        (3 * Kn) ^ q * R ^ q * (C₂ * (R ^ (3 * q + 8))⁻¹) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hnear (mul_nonneg (pow_nonneg (by linarith) q) (pow_nonneg hR0.le q))
    have h3 := le_final_num (C₂ := C₂) (Kq := 3 * Kn) q hR1 hεR (by linarith : 0 ≤ C₀) (by linarith : 0 ≤ C₃)
    exact h1.trans ((add_le_add h2 hlast).trans h3)

/-- The first claim of **Lemma 3.2**: the Maxwellian `M_b` exists, and its parameters differ from the ones of `M̂` at most by `C 𝖾^{1/2}`.
The constant `C` does not depend on `A` and `b`. -/
theorem local_exists (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
        ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), C⁻¹ ≤ a ∧ a ≤ C ∧ ‖V‖ ≤ C ∧ C⁻¹ ≤ ϑ ∧ ϑ ≤ C ∧
          |a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ| ≤ C * Real.sqrt (velEnt g P.gas) ∧
          BallOrth (ε ^ (-b)) g (P.locGas a V ϑ) ∧
          (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ C * ((ε ^ (-b)) ^ (2 * q + 8))⁻¹ := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- the constants
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = (2 * ((q : ℝ) + 1))⁻¹ := ⟨_, rfl⟩
  have hb₁0 : 0 < b₁ := by
    rw [hb₁]
    exact inv_pos.2 (by linarith)
  have hb₁q : b₁ * q ≤ 1 / 2 := by
    rw [hb₁, inv_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨κn, hκn, δn, hδn, Kn, hKn, hloc⟩ := loc_near (B := B) hm
  obtain ⟨C₂, hC₂, κg, hκg, δg, hδg, A₀, hgn⟩ := i_gasnear H (B := B) hm K q
  obtain ⟨Cm, hCm, Em, hEm, hmom⟩ := loc_moments (B := B) hm K q hb₁0 hb₁q
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have hB0 := abs_nonneg B
  have hP₀ : 1 ≤ C₂ + |B| + m⁻¹ := by linarith
  obtain ⟨C₀, hC₀, κc, hκc, hcore⟩ := le_core hP₀ hCm (q + 4)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = |K| * 2 ^ q + 1 := ⟨_, rfl⟩
  have hK2 : 0 ≤ |K| * 2 ^ q := mul_nonneg (abs_nonneg K) (pow_nonneg (by norm_num) q)
  have hC₃1 : 1 ≤ C₃ := by linarith
  have hKq : 0 ≤ (3 * Kn) ^ q * C₂ := mul_nonneg (pow_nonneg (by linarith) q) (by linarith)
  have hCC : 0 ≤ C₀ * C₃ := mul_nonneg (by linarith) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ + ((3 * Kn) ^ q * C₂ + C₀ * C₃) := ⟨_, rfl⟩
  have hCC₀ : C₀ ≤ C := by linarith
  have hκpos : 0 < min κn (min κg κc) := lt_min hκn.1 (lt_min hκg.1 hκc.1)
  have hκ1 : min κn (min κg κc) ≤ κn := min_le_left _ _
  have hκ2 : min κn (min κg κc) ≤ κg := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : min κn (min κg κc) ≤ κc := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, hC₀.trans hCC₀, min κn (min κg κc), ⟨hκpos, lt_of_le_of_lt hκ1 hκn.2⟩, min δn δg,
    ⟨lt_min hδn.1 hδg.1, lt_of_le_of_lt (min_le_left _ _) hδn.2⟩, A₀, fun A hA => ?_⟩
  obtain ⟨bg, hbg, hgn'⟩ := hgn A hA
  have h3q : (0 : ℝ) < 3 * q + 8 := by linarith
  refine ⟨min bg (min b₁ (3 * (q : ℝ) + 8)⁻¹), lt_min hbg (lt_min hb₁0 (inv_pos.2 h3q)), fun b hb => ?_⟩
  have hb0 : 0 < b := hb.1
  have hbbg : b ≤ bg := hb.2.trans (min_le_left _ _)
  have hbb₁ : b ≤ b₁ := hb.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbb₂ : b ≤ (3 * (q : ℝ) + 8)⁻¹ := hb.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbq : b * q ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hbb₁ hq0).trans hb₁q
  have hbn : b * ((3 * q + 8 : ℕ) : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hbb₂ h3q.le
    rw [inv_mul_cancel₀ h3q.ne'] at h1
    push_cast
    exact h1
  obtain ⟨ε₁, hε₁, h1⟩ := hgn' b ⟨hb0, hbbg⟩
  obtain ⟨ε₂, hε₂, h2⟩ := hloc K q b hb0 hbq
  obtain ⟨ε₃, hε₃, h3⟩ := le_big hb0 (Kn * (1 + Kn) + C₃)
  obtain ⟨ε₄, hε₄, h4⟩ := le_swap hb0 hbb₁ hEm
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 hε₄.1),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hε₁.2⟩, fun ε hε δ hδ P hP g hg => ?_⟩
  have hε0 : 0 < ε := hε.1
  have e1' : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2' : ε ≤ ε₂ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3' : ε ≤ ε₃ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4' : ε ≤ ε₄ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := e1'.trans hε₁.2.le
  obtain ⟨hfin, hent⟩ := i_near hg
  obtain ⟨hInBox, hψm⟩ := i_adm hP
  have hR := h3 ε ⟨hε0, e3'⟩
  have hK1 : 0 ≤ Kn * (1 + Kn) := mul_nonneg (by linarith) (by linarith)
  have habs := le_absorb (3 * q + 8) hbn hε0 hε1
  -- the smallness of `ψ`
  have hψ : ∀ v, |P.ψ v| ≤ C₃ * (ε * (ε ^ (-b)) ^ q) := fun v => by
    have h5 := i_psi hb0.le ⟨hε0, hε1⟩ hP v
    have h6 : 0 ≤ ε * (ε ^ (-b)) ^ q := mul_nonneg hε0.le (pow_nonneg (by linarith) q)
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) h6)
  have hψ1 : ∀ v, |P.ψ v| ≤ 1 := by
    intro v
    refine (hψ v).trans ?_
    have hR1 : 1 ≤ ε ^ (-b) := by linarith
    obtain ⟨R, hRR⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
    rw [← hRR] at hR1 hR habs ⊢
    have h5 : ε * R ^ q ≤ (R ^ (2 * q + 8))⁻¹ := by
      rw [← one_div, le_div_iff₀ (pow_pos (by linarith) _)]
      have h6 : ε * R ^ q * R ^ (2 * q + 8) = ε * R ^ (3 * q + 8) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      linarith
    have h7 : (R ^ (2 * q + 8))⁻¹ ≤ R⁻¹ := inv_anti₀ (by linarith) (le_self_pow₀ hR1 (by omega))
    have h8 : C₃ * (ε * R ^ q) ≤ R * R⁻¹ :=
      mul_le_mul (by linarith) (h5.trans h7) (mul_nonneg hε0.le (pow_nonneg (by linarith) q)) (by linarith)
    rwa [mul_inv_cancel₀ (by linarith : (0 : ℝ) < R).ne'] at h8
  have hgas := (loc_gas_facts hm hInBox hψm hψ1).1
  -- the moments with another `ε` for the same radius
  obtain ⟨ε', hε', hle, heq⟩ := h4 ε ⟨hε0, e4'⟩
  have hP' := i_mono hb0 hbb₁ hε0 hle (lt_of_le_of_lt hε'.2 hEm.2) heq hP
  obtain ⟨-, he0, hm3, -⟩ := hmom ε' hε' δ P hP' g hfin
  obtain ⟨-, hrad, hcen, -⟩ := h2 ε ⟨hε0, e2'⟩ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ P hP g hfin (lt_of_lt_of_le hent hκ1)
  obtain ⟨a₁, U₁, θ₁, hb₁', horth, hnear⟩ := h1 ε ⟨hε0, e1'⟩ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ P hP g (i_near_mono hκ2 hg)
  obtain ⟨a, V, ϑ, hbox, hd, ho, hl⟩ := le_point q hKn hC₂ hC₃1 hP₀ hC₀ hcore hfin hgas hψm hψ hε0 habs (by linarith) (by linarith)
    hrad.1 hrad.2 hcen (le_ref_box hm hC₂ hInBox) he0 (lt_of_lt_of_le hent hκ3) hκc.2 (by linarith) hm3
    (hb₁'.mono (by linarith) (by linarith)) horth hnear
  have hbox' := hbox.mono (by linarith) hCC₀
  refine ⟨a, V, ϑ, hbox'.a₁, hbox'.a₂, hbox'.U₁, hbox'.θ₁, hbox'.θ₂, ?_, ho, ?_⟩
  · exact hd.trans (mul_le_mul_of_nonneg_right hCC₀ (Real.sqrt_nonneg _))
  · refine hl.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (pow_nonneg (by linarith) _)))

end HilbertExpansion
