-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.GoodTimesAuxBase

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The reference changes slowly

All derivatives of the parameters of the reference in `(t, x)` are at most `K / t₀`.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The hypotheses of Lemma 5.3 on one solution with its reference. -/
structure Cfg (c : RefConst) (p m B H₁ κ₁ W t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  one : 1 ≤ t₀
  le : t₀ ≤ T
  ref : IsRef c t₀ T F A r
  sol : IsSolution 1 p t₀ (Icc t₀ T) f f₀
  norm : ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  mc : IsMassCoord t₀ x₀ (Icc t₀ T) f y
  ent : EntropyHyp m B H₁ κ₁ t₀ T f (fun t x => F.state t (y t x))

private lemma section_t {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    DifferentiableAt ℝ (fun s => k s y) t := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (t, y) := h.differentiableAt (by norm_num)
  exact h1.comp t ((differentiableAt_id).prodMk (differentiableAt_const y))

private lemma section_y {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    DifferentiableAt ℝ (k t) y := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (t, y) := h.differentiableAt (by norm_num)
  exact h1.comp y ((differentiableAt_const t).prodMk differentiableAt_id)

private lemma two_step {k : ℝ → ℝ → ℝ} {t₀ T L : ℝ}
    (hk : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y))
    (ht : ∀ t ∈ Icc t₀ T, ∀ y, |deriv (fun s => k s y) t| ≤ L)
    (hy : ∀ t ∈ Icc t₀ T, ∀ y, |deriv (k t) y| ≤ L) {s r : ℝ} (hs : s ∈ Icc t₀ T) (hr : r ∈ Icc t₀ T) (a b : ℝ) :
    |k s a - k r b| ≤ L * (|s - r| + |a - b|) := by
  have h1 : ‖k s a - k r a‖ ≤ L * ‖s - r‖ :=
    (convex_Icc t₀ T).norm_image_sub_le_of_norm_deriv_le (f := fun s => k s a)
      (fun t h => section_t (hk t h a)) (fun t h => ht t h a) hr hs
  have h2 : ‖k r a - k r b‖ ≤ L * ‖a - b‖ :=
    (convex_univ).norm_image_sub_le_of_norm_deriv_le (f := k r)
      (fun y _ => section_y (hk r hr y)) (fun y _ => hy r hr y) (mem_univ b) (mem_univ a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1 h2
  calc |k s a - k r b| ≤ |k s a - k r a| + |k r a - k r b| := abs_sub_le _ _ _
    _ ≤ L * (|s - r| + |a - b|) := by rw [mul_add]; exact add_le_add h1 h2

/-- The parameters of a reference are Lipschitz continuous with a constant of the order `1 / t₀`. -/
lemma ref_slow {c : RefConst} (hc : c.Good) : ∃ L ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 1 ≤ t₀ →
    IsRef c t₀ T F A r → ∀ s ∈ Icc t₀ T, ∀ s' ∈ Icc t₀ T, ∀ a b,
      stateDist (F.state s a) (F.state s' b) ≤ L / t₀ * (|s - s'| + |a - b|) := by
  obtain ⟨hm, hm1, hB, hC, -, -, -⟩ := hc
  let D : ℝ := c.C * c.C
  have hD : 0 < D := by positivity
  have hB0 : 0 < c.B := by linarith
  let L : ℝ := D * (1 + c.B / c.m + 2 * c.B / c.m ^ 2)
  have hL : 0 < L := by positivity
  refine ⟨L / c.m ^ 2 + 2 * L, by positivity, fun t₀ T F A r ht₀ hF s hs s' hs' a b => ?_⟩
  have ht₀' : 0 < t₀ := by linarith
  have hA : ∀ t ∈ Icc t₀ T, ∀ y, c.C * A t y ≤ D / t₀ := by
    intro t ht y
    have h1 := hF.A_le t ht y
    have h2 : c.C / t ≤ c.C / t₀ := div_le_div_of_nonneg_left (by linarith) ht₀' ht.1
    calc c.C * A t y ≤ c.C * (c.C / t₀) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = D / t₀ := by unfold D; ring
  have hsl : ∀ t ∈ Icc t₀ T, ∀ y, |F.a t y| ≤ D / t₀ ∧ |deriv (F.τ t) y| ≤ D / t₀ ∧ |F.b t y| ≤ D / t₀ := by
    intro t ht y
    have h1 := (hF.slopes t ht y).trans (hA t ht y)
    have h2 := abs_nonneg (F.a t y)
    have h3 := abs_nonneg (deriv (F.τ t) y)
    have h4 := abs_nonneg (F.b t y)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hDt : 0 < D / t₀ := by positivity
  have e1 : D / t₀ ≤ L / t₀ := by
    apply div_le_div_of_nonneg_right _ ht₀'.le
    exact le_mul_of_one_le_right hD.le (by
      have : 0 < c.B / c.m := by positivity
      have : 0 < 2 * c.B / c.m ^ 2 := by positivity
      linarith)
  have hpres : ∀ t ∈ Icc t₀ T, ∀ y, |F.pres t y| ≤ c.B / c.m := by
    intro t ht y
    obtain ⟨h1, h2⟩ := hF.box_τ t ht y
    obtain ⟨h3, h4⟩ := hF.box_θ t ht y
    unfold Ref.pres
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    exact div_le_div₀ hB0.le h4 hm h1
  have hdp : ∀ t ∈ Icc t₀ T, ∀ y, |deriv (F.pres t) y| ≤ 2 * c.B / c.m ^ 2 * (D / t₀) := by
    intro t ht y
    obtain ⟨h1, h2⟩ := hF.box_τ t ht y
    obtain ⟨h3, h4⟩ := hF.box_θ t ht y
    obtain ⟨h5, h6, h7⟩ := hsl t ht y
    have hτ0 : 0 < F.τ t y := by linarith
    have hθ0 : 0 < F.θ t y := by linarith
    have h8 : deriv (F.pres t) y = (F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2 := by
      change deriv (fun y => F.θ t y / F.τ t y) y = _
      exact deriv_div (section_y (hF.smooth_θ t ht y)) (section_y (hF.smooth_τ t ht y)) hτ0.ne'
    rw [h8, abs_div, abs_of_pos (pow_pos hτ0 2)]
    have h9 : |F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y| ≤ 2 * c.B * (D / t₀) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hτ0, abs_of_pos hθ0]
      have h10 : |F.b t y| * F.τ t y ≤ D / t₀ * c.B := mul_le_mul h7 h2 hτ0.le hDt.le
      have h11 : F.θ t y * |deriv (F.τ t) y| ≤ c.B * (D / t₀) := mul_le_mul h4 h6 (abs_nonneg _) hB0.le
      linarith
    calc _ ≤ 2 * c.B * (D / t₀) / c.m ^ 2 :=
          div_le_div₀ (by positivity) h9 (pow_pos hm 2) (pow_le_pow_left₀ hm.le h1 2)
      _ = _ := by ring
  have e2 : D / t₀ + 2 * c.B / c.m ^ 2 * (D / t₀) ≤ L / t₀ := by
    have : 0 < c.B / c.m * (D / t₀) := by positivity
    have h : L / t₀ = D / t₀ + c.B / c.m * (D / t₀) + 2 * c.B / c.m ^ 2 * (D / t₀) := by unfold L; ring
    linarith
  have e3 : c.B / c.m * (D / t₀) ≤ L / t₀ := by
    have : 0 < 2 * c.B / c.m ^ 2 * (D / t₀) := by positivity
    have h : L / t₀ = D / t₀ + c.B / c.m * (D / t₀) + 2 * c.B / c.m ^ 2 * (D / t₀) := by unfold L; ring
    linarith
  have hτ := two_step (L := L / t₀) hF.smooth_τ
    (fun t ht y => by rw [hF.mass t ht y]; exact (hsl t ht y).1.trans e1)
    (fun t ht y => (hsl t ht y).2.1.trans e1) hs hs' a b
  have hθ := two_step (L := L / t₀) hF.smooth_θ
    (fun t ht y => by
      rw [hF.energy t ht y, abs_mul, abs_mul]
      have h1 : |(-(2 / 3) : ℝ)| = 2 / 3 := by rw [abs_neg, abs_of_pos (by norm_num)]
      rw [h1]
      have h2 : |F.pres t y| * |F.a t y| ≤ c.B / c.m * (D / t₀) :=
        mul_le_mul (hpres t ht y) (hsl t ht y).1 (abs_nonneg _) (by positivity)
      have h3 : 0 ≤ |F.pres t y| * |F.a t y| := by positivity
      calc 2 / 3 * |F.pres t y| * |F.a t y| = 2 / 3 * (|F.pres t y| * |F.a t y|) := by ring
        _ ≤ |F.pres t y| * |F.a t y| := by linarith
        _ ≤ _ := h2.trans e3)
    (fun t ht y => (hsl t ht y).2.2.trans e1) hs hs' a b
  have hu := two_step (L := L / t₀) hF.smooth_u
    (fun t ht y => by
      have h1 : deriv (fun s => F.u s y) t = F.r₀ t y - deriv (F.pres t) y := by unfold Ref.r₀; ring
      rw [h1]
      exact (abs_sub _ _).trans ((add_le_add ((hF.r₀_le t ht y).trans (hA t ht y)) (hdp t ht y)).trans e2))
    (fun t ht y => (hsl t ht y).1.trans e1) hs hs' a b
  have hρ : |(F.τ s a)⁻¹ - (F.τ s' b)⁻¹| ≤ |F.τ s a - F.τ s' b| / c.m ^ 2 := by
    have h1 := (hF.box_τ s hs a).1
    have h2 := (hF.box_τ s' hs' b).1
    have h3 : 0 < F.τ s a := by linarith
    have h4 : 0 < F.τ s' b := by linarith
    rw [inv_sub_inv h3.ne' h4.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos h3 h4)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm 2) (by nlinarith)
  unfold stateDist Ref.state
  simp only
  have hX : 0 ≤ |s - s'| + |a - b| := by positivity
  have h5 : |F.τ s a - F.τ s' b| / c.m ^ 2 ≤ L / t₀ * (|s - s'| + |a - b|) / c.m ^ 2 :=
    div_le_div_of_nonneg_right hτ (by positivity)
  calc _ ≤ L / t₀ * (|s - s'| + |a - b|) / c.m ^ 2 + L / t₀ * (|s - s'| + |a - b|) + L / t₀ * (|s - s'| + |a - b|) := by
        linarith
    _ = _ := by ring

/-- The state of the reference at the points `(t, x)` changes slowly. -/
lemma cfg_slow {c : RefConst} (hc : c.Good) {p m B H₁ κ₁ W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ L ≥ (0 : ℝ), ∀ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      Cfg c p m B H₁ κ₁ W t₀ T x₀ F A r f f₀ y → ∀ s ∈ Icc t₀ T, ∀ s' ∈ Icc t₀ T, ∀ x x',
        stateDist (F.state s (y s x)) (F.state s' (y s' x')) ≤ L / t₀ * (|s - s'| + |x - x'|) := by
  obtain ⟨L, hL, h⟩ := ref_slow hc
  obtain ⟨K, hK⟩ := massCoord_lipschitz hp W (by linarith)
  refine ⟨L * (1 + K), by positivity, fun t₀ T x₀ F A r f f₀ y hcfg s hs s' hs' x x' => ?_⟩
  have h1 := hK t₀ T x₀ f f₀ y hcfg.le hcfg.sol hcfg.norm hcfg.mc
  have h2 := h1.dist_le_mul (s, x) ⟨hs, mem_univ x⟩ (s', x') ⟨hs', mem_univ x'⟩
  have ht₀ : 0 < t₀ := by linarith [hcfg.one]
  have h3 : |y s x - y s' x'| ≤ K * (|s - s'| + |x - x'|) := by
    refine (h2 : |y s x - y s' x'| ≤ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  refine (h t₀ T F A r hcfg.one hcfg.ref s hs s' hs' (y s x) (y s' x')).trans ?_
  have h4 : 0 ≤ L / t₀ := by positivity
  calc L / t₀ * (|s - s'| + |y s x - y s' x'|) ≤ L / t₀ * ((|s - s'| + |x - x'|) + K * (|s - s'| + |x - x'|)) := by
        apply mul_le_mul_of_nonneg_left _ h4
        linarith [abs_nonneg (x - x')]
    _ = _ := by ring

end GasFollowsEuler.GoodTimesAux
