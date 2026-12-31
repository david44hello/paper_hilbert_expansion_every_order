-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ChangeRef

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# The two mass coordinates at an initial time `t₀ ≥ 0`

The lemmas of Start.lean and StartAux.lean without the condition `t₀ ≥ h + 1`, and for a density `ρR` of the wave that may jump.
-/

namespace GasFollowsEuler.AgeStart

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

lemma stateDist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist; rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

lemma stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

lemma inBox_mono_two {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

lemma gas_meas {S : ℝ → State} (h1 : Measurable fun x => (S x).ρ) (h2 : Measurable fun x => (S x).u)
    (h3 : Measurable fun x => (S x).θ) : Measurable (fun z : Phase => (S z.1).gas z.2) := by
  unfold State.gas maxwellian
  have h1' : Measurable (fun z : Phase => (S z.1).ρ) := h1.comp measurable_fst
  have h2' : Measurable (fun z : Phase => (S z.1).u) := h2.comp measurable_fst
  have h3' : Measurable (fun z : Phase => (S z.1).θ) := h3.comp measurable_fst
  have h4 : Measurable (fun z : Phase => ‖z.2 - (S z.1).u • e1‖) :=
    (measurable_snd.sub (h2'.smul_const e1)).norm
  fun_prop

/-! ### The centered wave as a function of the mass coordinate -/

lemma continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) :
    Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x x' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact h x x'

/-- The data on the line. -/
structure AgeDat (C r₀ h x₀ : ℝ) (ρ ρR : ℝ → ℝ) (E : ℝ → ℝ≥0∞) (y : ℝ → ℝ) : Prop where
  C1 : 1 ≤ C
  r0 : 0 < r₀
  r1 : r₀ ≤ 1
  h0 : 0 ≤ h
  ρm : Measurable ρ
  ρ0 : ∀ x, 0 ≤ ρ x
  mR : Measurable ρR
  iR : ∀ a b, IntervalIntegrable ρR volume a b
  Rge : ∀ x, r₀ ≤ ρR x
  Em : Measurable E
  Eint : (∫⁻ x, E x) ≤ ENNReal.ofReal h
  young : ∀ x, ∀ s ∈ Icc (0 : ℝ) C⁻¹, ENNReal.ofReal (s * |ρ x - ρR x|) ≤ E x + ENNReal.ofReal (C * s ^ 2)
  y0 : y x₀ = 0
  ysp : ∀ x x', y x' - y x = ∫ r in x..x', ρ r

namespace AgeDat

variable {C r₀ h x₀ : ℝ} {ρ ρR : ℝ → ℝ} {E : ℝ → ℝ≥0∞} {y : ℝ → ℝ}

lemma lint_le (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|)) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
  have hC := H.C1
  have h0 := H.h0
  calc (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|))
      ≤ ∫⁻ x in uIoc a b, (E x + ENNReal.ofReal (C * s ^ 2)) := lintegral_mono fun x => H.young x s hs
    _ = (∫⁻ x in uIoc a b, E x) + ENNReal.ofReal (C * s ^ 2) * volume (uIoc a b) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal |b - a| := by
        refine add_le_add ((setLIntegral_le_lintegral _ _).trans H.Eint) ?_
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h0 (by positivity)]

lemma intervalIntegrable_sub (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x - ρR x) volume a b := by
  have hC : 0 < C := by linarith [H.C1]
  have hs : C⁻¹ ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, le_rfl⟩
  have hm : Measurable (fun x => ρ x - ρR x) := H.ρm.sub H.mR
  rw [intervalIntegrable_iff]
  have h1 : IntegrableOn (fun x => C⁻¹ * (ρ x - ρR x)) (uIoc a b) volume := by
    refine ⟨(hm.const_mul _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := h + C * C⁻¹ ^ 2 * |b - a|))
    refine le_trans (le_of_eq ?_) (H.lint_le a b hs)
    refine lintegral_congr fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C⁻¹)]
  have h2 := h1.const_mul C
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp

lemma intervalIntegrable_ρ (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) : IntervalIntegrable ρ volume a b := by
  have := (H.intervalIntegrable_sub a b).add (H.iR a b)
  refine this.congr (fun x _ => ?_)
  simp

lemma abs_int_le (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    s * |∫ x in a..b, (ρ x - ρR x)| ≤ h + C * s ^ 2 * |b - a| := by
  have hC : 0 < C := by linarith [H.C1]
  have h0 := H.h0
  have hs0 := hs.1
  have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun x => ρ x - ρR x) (a := a) (b := b) (μ := volume)
  have h2 := intervalIntegrable_iff.mp (H.intervalIntegrable_sub a b)
  simp only [Real.norm_eq_abs] at h1
  have h3 : s * (∫ x in uIoc a b, |ρ x - ρR x|) = ∫ x in uIoc a b, s * |ρ x - ρR x| := by
    rw [integral_const_mul]
  have h4 : ENNReal.ofReal (∫ x in uIoc a b, s * |ρ x - ρR x|) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (h2.abs.const_mul s) (Eventually.of_forall fun x => by positivity)]
    exact H.lint_le a b hs
  calc s * |∫ x in a..b, (ρ x - ρR x)| ≤ s * (∫ x in uIoc a b, |ρ x - ρR x|) := by gcongr
    _ = ∫ x in uIoc a b, s * |ρ x - ρR x| := h3
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

lemma y_mono (H : AgeDat C r₀ h x₀ ρ ρR E y) : Monotone y := by
  intro a b hab
  have h1 := H.ysp a b
  have h2 : 0 ≤ ∫ r in a..b, ρ r := intervalIntegral.integral_nonneg hab fun x _ => H.ρ0 x
  linarith

lemma y_eq (H : AgeDat C r₀ h x₀ ρ ρR E y) (x : ℝ) :
    y x = (∫ r in x₀..x, ρR r) + ∫ r in x₀..x, (ρ r - ρR r) := by
  have h1 := H.ysp x₀ x
  rw [H.y0, sub_zero] at h1
  rw [h1, intervalIntegral.integral_sub (H.intervalIntegrable_ρ _ _) (H.iR _ _)]
  ring

lemma R_ge (H : AgeDat C r₀ h x₀ ρ ρR E y) {a b : ℝ} (hab : a ≤ b) : r₀ * (b - a) ≤ ∫ r in a..b, ρR r := by
  have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := r₀) (μ := volume))
    (H.iR a b) (fun x _ => H.Rge x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

lemma abs_fixed (H : AgeDat C r₀ h x₀ ρ ρR E y) (x : ℝ) :
    |∫ r in x₀..x, (ρ r - ρR r)| ≤ 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have hr := H.r0
  have hr1 := H.r1
  have hs : r₀ / (2 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h1 := H.abs_int_le x₀ x hs
  set I := ∫ r in x₀..x, (ρ r - ρR r)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C / r₀)
  have e1 : 2 * C / r₀ * (r₀ / (2 * C) * |I|) = |I| := by field_simp
  have e2 : 2 * C / r₀ * (h + C * (r₀ / (2 * C)) ^ 2 * |x - x₀|) = 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
    field_simp
  rwa [e1, e2] at h2

/-- For `|x - x₀| ≥ A (h + 1)` both coordinates are at least `K (h + 1)` on the right side, and at most `-K (h + 1)` on the left side. -/
lemma far (H : AgeDat C r₀ h x₀ ρ ρR E y) {K A : ℝ} (hK : 0 < K) (hA : A = 2 / r₀ * (K + 2 * C / r₀)) (x : ℝ) :
    (x₀ + A * (h + 1) ≤ x → K * (h + 1) ≤ (∫ r in x₀..x, ρR r) ∧ K * (h + 1) ≤ y x) ∧
      (x ≤ x₀ - A * (h + 1) → (∫ r in x₀..x, ρR r) ≤ -(K * (h + 1)) ∧ y x ≤ -(K * (h + 1))) := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have hr := H.r0
  have hp : 0 ≤ 2 * C / r₀ := by positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAt : 0 ≤ A * (h + 1) := by positivity
  have e : r₀ * A = 2 * K + 2 * (2 * C / r₀) := by rw [hA]; field_simp
  have h3 : r₀ * (A * (h + 1)) = (2 * K + 2 * (2 * C / r₀)) * (h + 1) := by rw [← e]; ring
  have q1 : 0 ≤ K * (h + 1) := by positivity
  have q2 : 2 * C / r₀ * h ≤ 2 * C / r₀ * (h + 1) := by gcongr; linarith
  have q3 : 0 ≤ 2 * C / r₀ * (h + 1) := by positivity
  have h2 := H.abs_fixed x
  constructor
  · intro hx
    have h1 := H.R_ge (by linarith : x₀ ≤ x)
    have h4 : r₀ * (A * (h + 1)) ≤ r₀ * (x - x₀) := by gcongr; linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x - x₀)] at h2
    have h5 := (abs_le.mp h2).1
    refine ⟨by nlinarith, ?_⟩
    rw [H.y_eq]; nlinarith
  · intro hx
    have h1 := H.R_ge (by linarith : x ≤ x₀)
    have h4 : r₀ * (A * (h + 1)) ≤ r₀ * (x₀ - x) := by gcongr; linarith
    rw [abs_of_nonpos (by linarith : x - x₀ ≤ 0)] at h2
    have h5 := (abs_le.mp h2).2
    refine ⟨by rw [intervalIntegral.integral_symm]; nlinarith, ?_⟩
    rw [H.y_eq, intervalIntegral.integral_symm]; nlinarith

end AgeDat

end GasFollowsEuler.AgeStart
