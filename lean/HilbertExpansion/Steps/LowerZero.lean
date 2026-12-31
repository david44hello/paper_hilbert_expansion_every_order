-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerFree

public import HilbertExpansion.Steps.LowerLeft

public import HilbertExpansion.Steps.LowerBal

public import HilbertExpansion.Steps.LowerQdiff

public import HilbertExpansion.Steps.LowerQbulk

public import HilbertExpansion.Steps.LowerSlices

public import HilbertExpansion.Steps.LowerDil

public import HilbertExpansion.Steps.LowerSet

import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.1, the lower bound for `k = 0`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma lower_test_zero {T : ℝ} {ζ : ℝ × ℝ → ℝ} (hζ : IsTimeTest T ζ)
    {t : ℝ} (ht : t ∉ Ioo 0 T) (x : ℝ) : ζ (t, x) = 0 := by
  by_contra hn
  have hs : (t, x) ∈ tsupport ζ :=
    subset_closure (show (t, x) ∈ Function.support ζ from hn)
  exact ht (hζ.inside hs).1

private lemma lower_constant_of_free {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U)
    (hfree : ∀ t ∈ Icc 0 T, ∀ (x : ℝ) (v : Vec3),
      (U t x).gas v = (U 0 (x - t * v 0)).gas v) :
    ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x, U t x = S := by
  obtain ⟨S, L, hleft, hinj⟩ := lower_flow_left hU
  have hpos : ∀ t ∈ Icc 0 T, 0 < t → ∀ x, U t x = S := by
    intro t ht ht0 x
    apply hinj t ht x ((x + L) / t)
    intro v hv
    have hxl := (div_le_iff₀ ht0).mp hv
    have hx : x - t * v 0 ≤ -L := by
      nlinarith
    rw [hfree t ht x v, hleft _ hx]
  refine ⟨S, fun t ht x => ?_⟩
  rcases eq_or_lt_of_le ht.1 with he | he
  · subst t
    have hT : T ∈ Icc 0 T := ⟨hU.T_pos.le, le_rfl⟩
    apply hinj 0 ht x 0
    intro v _
    have hv := hfree T hT (x + T * v 0) v
    rw [hpos T hT hU.T_pos, add_sub_cancel_right] at hv
    exact hv.symm
  · exact hpos t ht he x

/-- **The flow does not solve the free equation**, if it is not constant. The number `ℓ` in the paper is `-∫∫∫ M^E (∂_t + v₁ ∂_x)(ζ ψ)`, where no derivative of
`M^E` occurs. -/
theorem flow_not_free {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    (hne : ¬ ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x, U t x = S) :
    ∃ (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ), IsTimeTest T ζ ∧ ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z ≠ 0 := by
  by_contra hn
  apply hne
  apply lower_constant_of_free hU
  apply lower_free_paths hU
  intro ζ ψ hζ hψ hψs
  by_contra h
  exact hn ⟨ζ, ψ, hζ, hψ, hψs, h⟩

/-- The equation tested with `ζ ψ`: `∫∫∫ f (∂_t + v₁ ∂_x)(ζ ψ) = -∫∫ ζ ∫ Q(f, f) ψ dv dx dt`. -/
theorem solution_tested {p T : ℝ} (hp : 6 < p) (hT : 0 ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ} (hζ : IsTimeTest T ζ) (hψ : ContDiff ℝ 1 ψ)
    (hψs : HasCompactSupport ψ) :
    (∫ t in (0 : ℝ)..T, ∫ z : Phase, f t z * freeTest ζ ψ t z) =
      -∫ t in (0 : ℝ)..T, ∫ x : ℝ, ζ (t, x) * ∫ v, Q (fun w => f t (x, w)) v * ψ v := by
  have h := (lower_balance hp hT hf hζ.smooth hζ.compact hψ hψs).2.2
  have hz := lower_test_zero hζ (t := 0) (by simp)
  have hTz := lower_test_zero hζ (t := T) (by simp)
  simp only [hz, hTz, zero_mul, mul_zero, integral_zero, sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma lower_sqrt_le {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    e ≤ Real.sqrt e := by
  have hs := Real.sq_sqrt he
  have hs0 := Real.sqrt_nonneg e
  nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]

private lemma lower_Q_near {m B : ℝ} (hm : 0 < m)
    {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ L ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      velEnt g S.gas ≤ 1 →
        |∫ v, Q g v * ψ v| ≤ L * Real.sqrt (velEnt g S.gas) := by
  obtain ⟨A, hA, hdiff⟩ := lower_Q_difference (B := B) hm hψ hψs
  obtain ⟨K, hK, hmom⟩ := moment_le (B := B) hm
  have hA0 : 0 ≤ A := by linarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨max 1 (A * (1 + 2 * K) * (2 * K)), le_max_left _ _, ?_⟩
  intro S hS g hg he
  have he0 := (integrable_velEnt hm hS hg).2.1
  have hs := lower_sqrt_le he0 he
  have hQ : ∀ v, Q S.gas v = 0 := by
    intro v
    exact Q_maxwellian_eq_zero S.ρ S.θ (S.u • e1) v
  have hd := hdiff S hS g hg
  simp only [hQ, zero_mul, integral_zero, sub_zero] at hd
  have hw := (hmom S hS g hg).1
  have hm2 := (hmom S hS g hg).2.1
  have hw0 : 0 ≤ wInt 2 (fun v => g v - S.gas v) := by
    unfold wInt
    apply integral_nonneg
    intro v
    exact mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
  have hw' : wInt 2 (fun v => g v - S.gas v) ≤
      2 * K * Real.sqrt (velEnt g S.gas) := by
    refine hw.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hK0]
  have hm2' : (∫ v, ang v ^ 2 * g v) ≤ 2 * K := by
    refine hm2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left he hK0]
  calc
    _ ≤ A * (1 + (∫ v, ang v ^ 2 * g v)) * wInt 2 (fun v => g v - S.gas v) := hd
    _ ≤ A * (1 + 2 * K) * wInt 2 (fun v => g v - S.gas v) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hm2' 1) hA0) hw0
    _ ≤ A * (1 + 2 * K) * (2 * K * Real.sqrt (velEnt g S.gas)) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = A * (1 + 2 * K) * (2 * K) * Real.sqrt (velEnt g S.gas) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- The collisions tested with `ψ` near and far from a Maxwellian with parameters in a box: `C 𝖾^{1/2}` for `𝖾 ≤ 1`, and `C (ρ² r_b + 𝔇)` for every gas. -/
theorem coll_tested_le {m B : ℝ} (hm : 0 < m) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      (velEnt g S.gas ≤ 1 → |∫ v, Q g v * ψ v| ≤ K * Real.sqrt (velEnt g S.gas)) ∧
      ENNReal.ofReal |∫ v, Q g v * ψ v| ≤ ENNReal.ofReal K * (ENNReal.ofReal (dens g ^ 2 * bulkRadius g) + entProd g) := by
  obtain ⟨A, hA, ha⟩ := lower_Q_near (B := B) hm hψ hψs
  obtain ⟨D, hD, hd⟩ := lower_Q_bulk hψ hψs
  refine ⟨max A D, hA.trans (le_max_left _ _), fun S hS g hg => ⟨?_, ?_⟩⟩
  · intro he
    exact (ha S hS g hg he).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · refine (hd g hg).trans ?_
    gcongr
    exact le_max_right _ _

private lemma lower_abs_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : X → ℝ) :
    ENNReal.ofReal |∫ x, F x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |F x| ∂μ := by
  by_cases h : Integrable F μ
  · rw [← ofReal_integral_eq_lintegral_ofReal h.abs
      (Eventually.of_forall fun x => abs_nonneg (F x))]
    exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
  · rw [integral_undef h, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

private lemma lower_time_abs {T : ℝ} (hT : 0 ≤ T) (F : ℝ → ℝ)
    (G : ℝ → ℝ≥0∞) (a : ℝ)
    (h : ∀ t ∈ Icc 0 T, ENNReal.ofReal |F t| ≤ ENNReal.ofReal a * G t) :
    ENNReal.ofReal |∫ t in (0 : ℝ)..T, F t| ≤
      ENNReal.ofReal a * ∫⁻ t in Icc 0 T, G t := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine (lower_abs_integral F).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h t ht

private lemma lower_space_abs (F : ℝ → ℝ) (G : ℝ → ℝ≥0∞) (a r : ℝ)
    (hs : ∀ x, x ∉ Icc (-r) r → F x = 0)
    (h : ∀ x, ENNReal.ofReal |F x| ≤ ENNReal.ofReal a * G x) :
    ENNReal.ofReal |∫ x, F x| ≤
      ENNReal.ofReal a * ∫⁻ x in Icc (-r) r, G x := by
  refine (lower_abs_integral F).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Icc (-r) r
  · rw [indicator_of_mem hx]
    exact h x
  · show ENNReal.ofReal |F x| ≤ _
    rw [hs x hx, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

private lemma lower_time_const {T a : ℝ} (hT : 0 ≤ T)
    (F : ℝ → ℝ≥0∞) (h : ∀ t ∈ Icc 0 T, F t ≤ ENNReal.ofReal a) :
    (∫⁻ t in Icc 0 T, F t) ≤ ENNReal.ofReal (T * a) := by
  calc
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) T, ENNReal.ofReal a := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact h t ht
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_mul hT, mul_comm]

private lemma lower_young {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) :
    Real.sqrt e ≤ a + a⁻¹ * e := by
  rw [← div_eq_inv_mul, add_div' _ _ _ ha.ne']
  apply (le_div_iff₀ ha).mpr
  nlinarith [sq_nonneg (a - Real.sqrt e), Real.sq_sqrt he,
    mul_nonneg ha.le (Real.sqrt_nonneg e)]

private lemma lower_point {m B K a : ℝ} (hm : 0 < m) (hK : 1 ≤ K) (ha : 0 < a)
    {ψ : Vec3 → ℝ}
    (hQ : ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      (velEnt g S.gas ≤ 1 → |∫ v, Q g v * ψ v| ≤ K * Real.sqrt (velEnt g S.gas)) ∧
      ENNReal.ofReal |∫ v, Q g v * ψ v| ≤
        ENNReal.ofReal K * (ENNReal.ofReal (dens g ^ 2 * bulkRadius g) + entProd g))
    (S : ℝ → State) (g : Phase → ℝ) (x : ℝ) (hS : (S x).InBox m B)
    (hg : VelFin (fun v => g (x, v))) :
    ENNReal.ofReal |∫ v, Q (fun w => g (x, w)) v * ψ v| ≤
      ENNReal.ofReal K *
        ((ENNReal.ofReal a + ENNReal.ofReal a⁻¹ * ENNReal.ofReal (lowerEnt S g x)) +
          ({y : ℝ | 1 ≤ lowerEnt S g y}.indicator (lowerWeight g) x +
            entProd (fun v => g (x, v)))) := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨hn, hf⟩ := hQ (S x) hS _ hg
  by_cases he : 1 ≤ lowerEnt S g x
  · rw [indicator_of_mem (show x ∈ {y : ℝ | 1 ≤ lowerEnt S g y} from he)]
    refine hf.trans ?_
    apply mul_le_mul_right
    exact le_add_self
  · have he0 : 0 ≤ lowerEnt S g x := (integrable_velEnt hm hS hg).2.1
    have h1 := hn (le_of_not_ge he)
    have h2 := lower_young ha he0
    have h3 := ENNReal.ofReal_le_ofReal
      (h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_add ha.le (by positivity),
      ENNReal.ofReal_mul (by positivity)] at h3
    refine h3.trans ?_
    apply mul_le_mul_right
    exact le_self_add

private lemma lower_mass_at {m B R ε d A : ℝ} (hm : 0 < m)
    (hR : 1 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hA : 1 ≤ A)
    (hM : ∀ (S : ℝ → State) (g : Phase → ℝ),
      Measurable (fun z : Phase => (S z.1).gas z.2) →
      (∀ x, (S x).InBox m B) → Measurable g → (∀ z, 0 ≤ g z) →
      ∀ e ≥ (0 : ℝ), relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e →
      ∀ a b : ℝ, a ≤ b →
        (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)) ≤
          ENNReal.ofReal (A * (e + Real.sqrt (e * (b - a)))))
    (S : ℝ → State) (g : Phase → ℝ)
    (hSm : Measurable (fun z : Phase => (S z.1).gas z.2))
    (hSb : ∀ x, (S x).InBox m B) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (he : relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal (d ^ 2 * ε)) :
    lowerMass (R / ε) S g ≤ ENNReal.ofReal (A * (1 + Real.sqrt (2 * R))) := by
  have hR0 : 0 ≤ R := by linarith
  have hr : 0 ≤ R / ε := by positivity
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have he' : relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal ε := by
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_right hd2 hε.le]
  have h := hM S g hSm hSb hg hg0 ε hε.le he' (-(R / ε)) (R / ε) (by linarith)
  have hx : ε * (R / ε - -(R / ε)) = 2 * R := by
    field_simp
    <;> ring
  rw [hx] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hA0 : 0 ≤ A := by linarith
  exact mul_le_mul_of_nonneg_left (by linarith) hA0

private lemma lower_near_integral {R ε d : ℝ} (hR : 1 ≤ R)
    (hε : 0 < ε) (hd : 0 < d)
    (e : ℝ → ℝ) (he : (∫⁻ x, ENNReal.ofReal (e x)) ≤ ENNReal.ofReal (d ^ 2 * ε)) :
    (∫⁻ x in Icc (-(R / ε)) (R / ε),
      ENNReal.ofReal (d * ε) + ENNReal.ofReal (d * ε)⁻¹ * ENNReal.ofReal (e x)) ≤
        ENNReal.ofReal (d * (2 * R + 1)) := by
  have hR0 : 0 ≤ R := by linarith
  have hr : 0 ≤ R / ε := by positivity
  have he' : (∫⁻ x in Icc (-(R / ε)) (R / ε), ENNReal.ofReal (e x)) ≤
      ENNReal.ofReal (d ^ 2 * ε) := by
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans he
  rw [lintegral_add_left measurable_const, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add le_rfl (mul_le_mul_right he' _)).trans ?_
  have hx : d * ε * (R / ε - -(R / ε)) + (d * ε)⁻¹ * (d ^ 2 * ε) =
      d * (2 * R + 1) := by
    field_simp
    <;> ring
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by
      apply mul_nonneg (by positivity)
      linarith) (by positivity), hx]

private lemma lower_coll_at {m B R ε d K : ℝ} (hm : 0 < m) (hR : 1 ≤ R)
    (hε : 0 < ε) (hd : 0 < d) (hK : 1 ≤ K) {ψ : Vec3 → ℝ}
    (hQ : ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      (velEnt g S.gas ≤ 1 → |∫ v, Q g v * ψ v| ≤ K * Real.sqrt (velEnt g S.gas)) ∧
      ENNReal.ofReal |∫ v, Q g v * ψ v| ≤
        ENNReal.ofReal K * (ENNReal.ofReal (dens g ^ 2 * bulkRadius g) + entProd g))
    (S : ℝ → State) (g : Phase → ℝ) (hS : ∀ x, (S x).InBox m B)
    (hg : ∀ᵐ x : ℝ, VelFin (fun v => g (x, v)))
    (hem : Measurable (lowerEnt S g)) (hwm : Measurable (lowerWeight g))
    (he : (∫⁻ x, ENNReal.ofReal (lowerEnt S g x)) ≤ ENNReal.ofReal (d ^ 2 * ε)) :
    lowerColl (R / ε) ψ g ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (d * (2 * R + 1)) + (lowerFar S g + lowerProd g)) := by
  let J := Icc (-(R / ε)) (R / ε)
  let A := {x : ℝ | 1 ≤ lowerEnt S g x}
  let N : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (d * ε) + ENNReal.ofReal (d * ε)⁻¹ * ENNReal.ofReal (lowerEnt S g x)
  let W : ℝ → ℝ≥0∞ := A.indicator (lowerWeight g)
  let P : ℝ → ℝ≥0∞ := fun x => entProd (fun v => g (x, v))
  have hA : MeasurableSet A := measurableSet_le measurable_const hem
  have hN : Measurable N :=
    measurable_const.add (measurable_const.mul hem.ennreal_ofReal)
  have hW : Measurable W := hwm.indicator hA
  have hn : (∫⁻ x in J, N x) ≤ ENNReal.ofReal (d * (2 * R + 1)) :=
    lower_near_integral hR hε hd _ he
  have hw : (∫⁻ x in J, W x) ≤ lowerFar S g := by
    calc
      _ ≤ ∫⁻ x, W x := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        unfold W
        rw [lintegral_indicator hA]
        rfl
  have hp : (∫⁻ x in J, P x) ≤ lowerProd g :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  calc
    _ ≤ ∫⁻ x in J, ENNReal.ofReal K * (N x + (W x + P x)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hg] with x hx
      exact lower_point hm hK (show 0 < d * ε by positivity) hQ S g x (hS x) hx
    _ = ENNReal.ofReal K *
        ((∫⁻ x in J, N x) + ((∫⁻ x in J, W x) + ∫⁻ x in J, P x)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left hN, lintegral_add_left hW]
    _ ≤ _ := mul_le_mul_right (add_le_add hn (add_le_add hw hp)) _

private lemma lower_coll_time {T R d K F D : ℝ} (hT : 0 ≤ T)
    (S : ℝ → ℝ → State) (f : ℝ → Phase → ℝ) (ψ : Vec3 → ℝ) (r : ℝ)
    (hfm : Measurable (fun t => lowerFar (S t) (f t)))
    (hfar : (∫⁻ t in Icc 0 T, lowerFar (S t) (f t)) ≤ ENNReal.ofReal F)
    (hprod : totalProd f 0 T ≤ ENNReal.ofReal D)
    (hq : ∀ t ∈ Icc 0 T, lowerColl r ψ (f t) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (d * (2 * R + 1)) + (lowerFar (S t) (f t) + lowerProd (f t)))) :
    (∫⁻ t in Icc 0 T, lowerColl r ψ (f t)) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (T * (d * (2 * R + 1))) + (ENNReal.ofReal F + ENNReal.ofReal D)) := by
  calc
    _ ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal K *
        (ENNReal.ofReal (d * (2 * R + 1)) + (lowerFar (S t) (f t) + lowerProd (f t))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hq t ht
    _ = ENNReal.ofReal K *
        ((∫⁻ _t in Icc (0 : ℝ) T, ENNReal.ofReal (d * (2 * R + 1))) +
          ((∫⁻ t in Icc 0 T, lowerFar (S t) (f t)) + totalProd f 0 T)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, lintegral_add_left hfm]
      rfl
    _ ≤ _ := by
      apply mul_le_mul_right
      exact add_le_add (lower_time_const hT _ (fun _ _ => le_rfl)) (add_le_add hfar hprod)

private lemma lower_far_bound {m B T D : ℝ} (hm : 0 < m) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    ∃ F ≥ (0 : ℝ), ∀ (ε d p : ℝ) (S : ℝ → ℝ → State)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      0 < ε → ε ≤ 1 → 0 < d → d ≤ 1 → 6 < p →
      IsSolution 1 p 0 (Icc 0 (T / ε)) f f₀ →
      Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) →
      (∀ t ∈ Icc 0 (T / ε), ∀ x, (S t x).InBox m B) →
      (∀ t ∈ Icc 0 (T / ε), relEnt (f t) (fun z => (S t z.1).gas z.2) ≤
        ENNReal.ofReal (d ^ 2 * ε)) →
      totalProd f 0 (T / ε) ≤ ENNReal.ofReal D →
      (∫⁻ t in Icc 0 (T / ε), lowerFar (S t) (f t)) ≤ ENNReal.ofReal F := by
  obtain ⟨K, hK, Λ, hΛ, hfar⟩ := far_dense (B := B) hm (show (0 : ℝ) < 1 by norm_num)
  have hK0 : 0 ≤ K := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨K * Λ * T + K * ((1 / Real.log Λ) ^ 2 +
    (1 + 1 / Real.log Λ) ^ 2 * D), by positivity, ?_⟩
  intro ε d p S f f₀ hε hε1 hd hd1 hp hf hSm hSb he hprod
  have ht : 0 ≤ T / ε := by positivity
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have he' : ∀ t ∈ Icc 0 (T / ε), relEnt (f t) (fun z => (S t z.1).gas z.2) ≤
      ENNReal.ofReal ε := by
    intro t h
    refine (he t h).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_right hd2 hε.le]
  have he1 : ∀ t ∈ Icc 0 (T / ε), relEnt (f t) (fun z => (S t z.1).gas z.2) ≤
      ENNReal.ofReal 1 := fun t h => (he' t h).trans (ENNReal.ofReal_le_ofReal hε1)
  have hi := lower_time_const ht
    (fun t => relEnt (f t) (fun z => (S t z.1).gas z.2)) he'
  rw [div_mul_cancel₀ _ hε.ne'] at hi
  have h := hfar Λ le_rfl p 0 (T / ε) f f₀ S hp hf hSm hSb 1 (by norm_num) he1
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (K * Λ) * ENNReal.ofReal T +
        ENNReal.ofReal K * (ENNReal.ofReal ((1 / Real.log Λ) ^ 2) +
          ENNReal.ofReal ((1 + 1 / Real.log Λ) ^ 2) * ENNReal.ofReal D) := by
      exact add_le_add (mul_le_mul_right hi _)
        (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hprod _)) _)
    _ = _ := by
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]

private lemma lower_phase_difference {a r : ℝ} (ha : 0 ≤ a)
    (S : ℝ → State) (g : Phase → ℝ) (k : Phase → ℝ)
    (hS : Integrable (fun z : Phase => (S z.1).gas z.2 * k z))
    (hg : Integrable (fun z => g z * k z))
    (hk : ∀ z, |k z| ≤ a * ang z.2)
    (hs : ∀ x, x ∉ Icc (-r) r → ∀ v, k (x, v) = 0) :
    ENNReal.ofReal |(∫ z : Phase, (S z.1).gas z.2 * k z) -
      (∫ z : Phase, g z * k z)| ≤ ENNReal.ofReal a * lowerMass r S g := by
  let F : Phase → ℝ := fun z => (S z.1).gas z.2 * k z - g z * k z
  have hF : Integrable F := hS.sub hg
  rw [← integral_sub hS hg]
  change ENNReal.ofReal |∫ z, F z| ≤ _
  have hprod : ∫ z : Phase, F z = ∫ x, ∫ v, F (x, v) := integral_prod F hF
  rw [hprod]
  apply lower_space_abs (fun x => ∫ v, F (x, v))
    (fun x => ∫⁻ v, ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)) a r
  · intro x hx
    simp [F, hs x hx]
  · intro x
    refine (lower_abs_integral (fun v => F (x, v))).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro v
    show ENNReal.ofReal |F (x, v)| ≤ ENNReal.ofReal a * ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)
    rw [← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    dsimp [F]
    rw [← sub_mul, abs_mul, abs_sub_comm]
    calc
      _ ≤ |g (x, v) - (S x).gas v| * (a * ang v) :=
        mul_le_mul_of_nonneg_left (hk (x, v)) (abs_nonneg _)
      _ = _ := by ring

private lemma lower_compare {p T a b r : ℝ} (hp : 6 < p) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    (S : ℝ → ℝ → State) {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : IsTimeTest T ζ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    (hz : ∀ t x, |ζ (t, x)| ≤ b)
    (hk : ∀ t z, |freeTest ζ ψ t z| ≤ a * ang z.2)
    (hs : ∀ t x, x ∉ Icc (-r) r → ζ (t, x) = 0 ∧ ∀ v, freeTest ζ ψ t (x, v) = 0)
    (hS : ∀ t ∈ Icc 0 T,
      Integrable (fun z : Phase => flowGas S t z * freeTest ζ ψ t z))
    (hSi : IntervalIntegrable (fun t => ∫ z : Phase,
      flowGas S t z * freeTest ζ ψ t z) volume 0 T) :
    ENNReal.ofReal |∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas S t z * freeTest ζ ψ t z| ≤
      ENNReal.ofReal a * (∫⁻ t in Icc 0 T, lowerMass r (S t) (f t)) +
      ENNReal.ofReal b * (∫⁻ t in Icc 0 T, lowerColl r ψ (f t)) := by
  obtain ⟨hfi, hft, _⟩ := lower_balance hp hT hf hζ.smooth hζ.compact hψ hψs
  let A : ℝ := ∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas S t z * freeTest ζ ψ t z
  let B : ℝ := ∫ t in (0 : ℝ)..T, ∫ z : Phase, f t z * freeTest ζ ψ t z
  have hAB : ENNReal.ofReal |A - B| ≤
      ENNReal.ofReal a * (∫⁻ t in Icc 0 T, lowerMass r (S t) (f t)) := by
    unfold A B
    rw [← intervalIntegral.integral_sub hSi hft]
    apply lower_time_abs hT
    intro t ht
    exact lower_phase_difference ha (S t) (f t) (freeTest ζ ψ t)
      (hS t ht) (hfi t ht) (hk t) (fun x hx => (hs t x hx).2)
  have hB : ENNReal.ofReal |B| ≤
      ENNReal.ofReal b * (∫⁻ t in Icc 0 T, lowerColl r ψ (f t)) := by
    unfold B
    rw [solution_tested hp hT hf hζ hψ hψs, abs_neg]
    apply lower_time_abs hT
    intro t _
    apply lower_space_abs
      (fun x => ζ (t, x) * ∫ v, Q (fun w => f t (x, w)) v * ψ v)
      (fun x => ENNReal.ofReal |∫ v, Q (fun w => f t (x, w)) v * ψ v|) b r
    · intro x hx
      rw [(hs t x hx).1, zero_mul]
    · intro x
      rw [abs_mul, ← ENNReal.ofReal_mul hb]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hz t x) (abs_nonneg _))
  have htri : |A| ≤ |A - B| + |B| := by
    simpa only [sub_add_cancel] using abs_add_le (A - B) B
  refine (ENNReal.ofReal_le_ofReal htri).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add hAB hB

private lemma lower_scaled_entropy {T ε d : ℝ} (hε : 0 < ε)
    {U : ℝ → ℝ → State} {f : ℝ → Phase → ℝ}
    (he : (⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t)) ≤ ENNReal.ofReal (d ^ 2 * ε ^ 2)) :
    ∀ t ∈ Icc 0 (T / ε),
      relEnt (mfp ε f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (d ^ 2 * ε) := by
  intro t ht
  have ht' : ε * t ∈ Icc 0 T := by
    refine ⟨mul_nonneg hε.le ht.1, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hε).mp ht.2
  have h1 : relEnt (f (ε * t)) (flowGas U (ε * t)) ≤
      ENNReal.ofReal (d ^ 2 * ε ^ 2) :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 T) => relEnt (f s) (flowGas U s))
      (ε * t) ht').trans he
  rw [← mfp_flowGas, mfp_eq, mfp_eq]
  rw [← relEnt_mfpAt hε] at h1
  have hx : d ^ 2 * ε ^ 2 = ε * (d ^ 2 * ε) := by ring
  rw [hx, ENNReal.ofReal_mul hε.le] at h1
  have hz : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have h2 := mul_le_mul_right h1 (ENNReal.ofReal ε)⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top,
    one_mul, one_mul] at h2

private lemma lower_production {C C₀ T K ε d p : ℝ} {U : ℝ → ℝ → State}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {M : MixRef} {y : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : FlowSetting C C₀ ε T p (T / ε) U M f f₀ y)
    (hap : ∀ h ≥ (0 : ℝ),
      relEnt f₀ (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
      ε * h ≤ 1 → ∀ t ∈ Icc 0 (T / ε),
        M.ent y f t + totalProd f 0 t ≤ ENNReal.ofReal (K * (h + 1)))
    (he : ∀ t ∈ Icc 0 (T / ε),
      relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (d ^ 2 * ε)) :
    totalProd f 0 (T / ε) ≤ ENNReal.ofReal (2 * K) := by
  have ht : 0 ≤ T / ε := by positivity
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hi : relEnt f₀ (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal ε := by
    rw [← SFlow.relEnt_congr hs.sol.init]
    refine (he 0 ⟨le_rfl, ht⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_right hd2 hε.le]
  have h := hap ε hε.le hi (by nlinarith) (T / ε) ⟨ht, le_rfl⟩
  refine le_trans le_add_self (h.trans (ENNReal.ofReal_le_ofReal ?_))
  nlinarith [mul_le_mul_of_nonneg_left hε1 (show 0 ≤ K by linarith)]

private lemma lower_arithmetic {ε d T R A K F D : ℝ}
    (hε : 0 < ε) (hed : ε ≤ d) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D) :
    ε * (ε * R * (T / ε * A) +
      R * (K * (T / ε * (d * (2 * R + 1)) + (F + D)))) ≤
      (1 + R * T * A + R * K * (T * (2 * R + 1) + (F + D))) * d := by
  have hd : 0 ≤ d := hε.le.trans hed
  have hx : ε * (ε * R * (T / ε * A) +
      R * (K * (T / ε * (d * (2 * R + 1)) + (F + D)))) =
      ε * (R * T * A + R * K * (F + D)) + d * (R * K * (T * (2 * R + 1))) := by
    field_simp
    <;> ring
  rw [hx]
  have h := mul_le_mul_of_nonneg_right hed
    (show 0 ≤ R * T * A + R * K * (F + D) by positivity)
  linarith

private lemma lower_weak_bound {m B D T L₀ : ℝ} (hm : 0 < m) (hD : 0 ≤ D)
    {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ} (hζ : IsTimeTest T ζ)
    (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ K > (0 : ℝ), ∀ (ε d p : ℝ) (S : ℝ → ℝ → State)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      0 < ε → ε ≤ d → 0 < d → d ≤ 1 → 6 < p →
      IsSolution 1 p 0 (Icc 0 (T / ε)) f f₀ →
      Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) →
      (∀ t ∈ Icc 0 (T / ε), S t = scaleFlow ε U t) →
      (∀ t ∈ Icc 0 (T / ε), ∀ x, (S t x).InBox m B) →
      (∀ t ∈ Icc 0 (T / ε),
        relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (d ^ 2 * ε)) →
      totalProd f 0 (T / ε) ≤ ENNReal.ofReal D →
      |∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z| ≤ K * d := by
  have hT := hU.T_pos.le
  obtain ⟨R, hR, hdil⟩ := lower_dilation hU hζ hψ hψs
  obtain ⟨A₀, hA₀, hmass⟩ := interval_mass (B := B) hm
  obtain ⟨K, hK, hQ⟩ := coll_tested_le (B := B) hm hψ hψs
  obtain ⟨F, hF, hfar⟩ := lower_far_bound (B := B) hm hT hD
  let A := A₀ * (1 + Real.sqrt (2 * R))
  have hR0 : 0 ≤ R := by linarith
  have hA₀0 : 0 ≤ A₀ := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hK0 : 0 ≤ K := by linarith
  let C := 1 + R * T * A + R * K * (T * (2 * R + 1) + (F + D))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro ε d p S f f₀ hε hed hd hd1 hp hf hSm hSeq hSb he hprod
  have hε1 := hed.trans hd1
  have ht : 0 ≤ T / ε := by positivity
  have heS : ∀ t ∈ Icc 0 (T / ε),
      relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal (d ^ 2 * ε) := by
    intro t h
    rw [hSeq t h]
    exact he t h
  obtain ⟨hfm, hslice⟩ := lower_slices hm hp hf hSm hSb
  have hF' := hfar ε d p S f f₀ hε hε1 hd hd1 hp hf hSm hSb heS hprod
  have hm' : (∫⁻ t in Icc 0 (T / ε), lowerMass (R / ε) (scaleFlow ε U t) (f t)) ≤
      ENNReal.ofReal (T / ε * A) := by
    apply lower_time_const ht
    intro t h
    rw [← hSeq t h]
    obtain ⟨hgm, hg0, _⟩ := hslice t h
    have hstm : Measurable (fun z : Phase => (S t z.1).gas z.2) := by
      exact hSm.comp (show Measurable (fun z : Phase => (t, z)) from
        measurable_const.prodMk measurable_id)
    exact lower_mass_at hm hR hε hε1 hd hd1 hA₀ hmass (S t) (f t)
      hstm (hSb t h) hgm hg0 (heS t h)
  have hq' : (∫⁻ t in Icc 0 (T / ε), lowerColl (R / ε) ψ (f t)) ≤
      ENNReal.ofReal K * (ENNReal.ofReal (T / ε * (d * (2 * R + 1))) +
        (ENNReal.ofReal F + ENNReal.ofReal D)) := by
    apply lower_coll_time ht S f ψ (R / ε) hfm hF' hprod
    intro t h
    obtain ⟨_, _, hg, hem, hwm, hei⟩ := hslice t h
    exact lower_coll_at hm hR hε hd hK hQ (S t) (f t) (hSb t h) hg hem hwm
      (hei.trans (heS t h))
  obtain ⟨η, hη, hηb, hk, hs, hsi, hst, hx⟩ := hdil ε hε
  have hc := lower_compare hp ht (show 0 ≤ ε * R by positivity) hR0 hf
    (scaleFlow ε U) hη hψ hψs hηb hk hs hsi hst
  have hc' := hc.trans (add_le_add (mul_le_mul_right hm' _) (mul_le_mul_right hq' _))
  rw [hx, abs_mul, abs_of_pos hε]
  have hreal : ε * |∫ t in (0 : ℝ)..(T / ε), ∫ z : Phase,
      flowGas (scaleFlow ε U) t z * freeTest η ψ t z| ≤
      ε * (ε * R * (T / ε * A) +
        R * (K * (T / ε * (d * (2 * R + 1)) + (F + D)))) := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    have hnn : 0 ≤ ε * R * (T / ε * A) +
        R * (K * (T / ε * (d * (2 * R + 1)) + (F + D))) := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hnn).mp
    simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add] using hc'
  exact hreal.trans (lower_arithmetic hε hed hT hR0 hA hK0 hF hD)

/-- **Proposition 13.5.** If the smooth flow is not constant, no solution stays closer to it than `c ε²`. The numbers `c` and `ε₀` depend only on the
flow. -/
theorem rate_lower (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    (hne : ¬ ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x, U t x = S) :
    ∃ c > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ →
        IsSolution ε p 0 (Icc 0 T) f f₀ →
          ENNReal.ofReal (c * ε ^ 2) ≤ ⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) := by
  obtain ⟨ζ, ψ, hζ, hψ, hψs, hne0⟩ := flow_not_free hU hne
  obtain ⟨C, hC, C₀, hC₀, m, hm, B, hsetting⟩ := lower_setting hU
  obtain ⟨K₀, hK₀, hap⟩ := flow_apriori H hC hC₀ T
  obtain ⟨ε₁, hε₁, hap'⟩ := hap 1
  have hD : 0 ≤ 2 * K₀ := by linarith
  obtain ⟨K, hK, hw⟩ := lower_weak_bound (B := B) hm hD hU hζ hψ hψs
  let L := |∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z|
  have hL : 0 < L := abs_pos.mpr hne0
  let d := min 1 (L / (2 * K))
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hsmall : K * d < L := by
    have h := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp
      (show d ≤ L / (2 * K) from min_le_right _ _)
    nlinarith
  refine ⟨d ^ 2, by positivity, min ε₁ d,
    ⟨lt_min hε₁.1 hd, (min_le_left _ _).trans hε₁.2.le⟩, ?_⟩
  intro p hp ε hε f f₀ hm₀ h0 hn _ hf
  have hε0 : 0 < ε := hε.1
  have hεa : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hed : ε ≤ d := hε.2.trans (min_le_right _ _)
  have hε1 := hed.trans hd1
  by_contra hbad
  have he := lower_scaled_entropy (U := U) (f := f) (d := d) hε0 (le_of_not_ge hbad)
  have hfs := (isSolution_mfp hε0).mp hf
  have hn' : phaseNorm p (mfpAt ε f₀) < ⊤ := by
    rw [phaseNorm_mfpAt hε0]
    exact hn
  obtain ⟨⟨M, y, hs⟩, S, hSm, hSeq, hSb⟩ :=
    hsetting ε ⟨hε0, hε1⟩ p hp (mfp ε f) (mfpAt ε f₀)
      (measurable_mfpAt hm₀) (fun z => h0 (ε * z.1, z.2)) hn' hfs
  have hprod := lower_production hU.T_pos.le hK₀ hε0 hε1 hd hd1 hs
    (hap' ε ⟨hε0, hεa⟩ p (T / ε) U M (mfp ε f) (mfpAt ε f₀) y hs) he
  have hle : L ≤ K * d :=
    hw ε d p S (mfp ε f) (mfpAt ε f₀) hε0 hed hd hd1 hp hfs hSm hSeq hSb he hprod
  exact (not_le_of_gt hsmall) hle

/-- The second part of **Theorem 1.7**. The supremum is also at least the entropy of the datum. -/
theorem rate_lower_sum (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    (hne : ¬ ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x, U t x = S) :
    ∃ c > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ →
        IsSolution ε p 0 (Icc 0 T) f f₀ →
          ENNReal.ofReal c * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) ≤
            ⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) := by
  obtain ⟨c, hc, ε₀, hε₀, h⟩ := rate_lower H hU hne
  refine ⟨min (1 / 2) (c / 2), by positivity, ε₀, hε₀, fun p hp ε hε f f₀ hm h0 hn he hf => ?_⟩
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hU.T_pos.le⟩
  have h1 := h p hp ε hε f f₀ hm h0 hn he hf
  have h2 : relEnt f₀ (flowGas U 0) ≤ ⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) := by
    rw [← SFlow.relEnt_congr hf.init]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) => relEnt (f t) (flowGas U t)) 0 hT
  generalize (⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t)) = X at h1 h2 ⊢
  rw [mul_add, ← ENNReal.ofReal_mul (by positivity)]
  have h3 : ENNReal.ofReal (min (1 / 2) (c / 2) * ε ^ 2) ≤ ENNReal.ofReal (1 / 2) * X := by
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [min_le_right (1 / 2) (c / 2), sq_nonneg ε]
  have h4 : ENNReal.ofReal (min (1 / 2) (c / 2)) * relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (1 / 2) * X := by
    gcongr
    exact min_le_left _ _
  refine (add_le_add h4 h3).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end HilbertExpansion
