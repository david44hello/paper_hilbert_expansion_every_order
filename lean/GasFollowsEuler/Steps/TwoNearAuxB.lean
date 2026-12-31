-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.ErrDenseAux

public import GasFollowsEuler.Steps.ErrSmallAux

public import GasFollowsEuler.Steps.CorrLinearAux

import GasFollowsEuler.Steps.Square

import Mathlib.Tactic

@[expose] public section

/-!
# Near equilibrium: the collisions with a bounded test function

The Cauchy-Schwarz inequality for `∫ Q(g, g) φ dv` with the entropy production, and bounds for the quadratic form and for the bilinear
collision integral.
-/

namespace GasFollowsEuler.NearDual

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma collDiff_smul (s : ℝ) (φ : Vec3 → ℝ) (v w σ : Vec3) : collDiff (fun v => s * φ v) v w σ = s * collDiff φ v w σ := by
  unfold collDiff; ring

lemma quadForm_smul (s : ℝ) (φ g : Vec3 → ℝ) : quadForm 1 (fun v => s * φ v) g = s ^ 2 * quadForm 1 φ g := by
  unfold quadForm
  rw [mul_left_comm (s ^ 2), ← integral_const_mul (s ^ 2)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  rw [collDiff_smul]
  ring

/-- **The Cauchy-Schwarz inequality with the entropy production.** -/
lemma coll_cauchy {g φ : Vec3 → ℝ} (hg : VelFin g) (hφ : Measurable φ) {K : ℝ} (hK : ∀ v, |φ v| ≤ K) (hD : entProd g ≠ ⊤) :
    (∫ v, Q g v * φ v) ^ 2 ≤ (entProd g).toReal * quadForm 1 φ g := by
  obtain ⟨p, hp, W, hW⟩ := hg
  have h1 : ∀ s : ℝ, 0 ≤ quadForm 1 φ g * (s * s) + 2 * (∫ v, Q g v * φ v) * s + (entProd g).toReal := fun s => by
    obtain ⟨-, h2, -⟩ := complete_square hp one_pos hW (φ := fun v => s * φ v) (hφ.const_mul s) (K := |s| * K)
      (fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK v) (abs_nonneg s)) hD
    rw [quadForm_smul] at h2
    have h3 : (∫ v, Q g v * (s * φ v)) = s * ∫ v, Q g v * φ v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      ring
    rw [h3] at h2
    have h4 : 0 ≤ (entProdCorr 1 (fun v => s * φ v) g).toReal := ENNReal.toReal_nonneg
    nlinarith
  have h5 := discrim_le_zero h1
  unfold discrim at h5
  nlinarith

/-- The integral over the collisions of two functions of the velocities before the collision times a bounded square. -/
lemma pair_sq {a b φ : Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b) (ia : Integrable fun v => ang v * |a v|)
    (ib : Integrable fun v => ang v * |b v|) (hφ : Measurable φ) {S : ℝ} (hS : ∀ v, |φ v| ≤ S) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2) collMeasure ∧
      (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure) ≤
        32 * S ^ 2 * ((∫ v, ang v * |a v|) * ∫ v, ang v * |b v|) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hd : ∀ v w σ, collDiff φ v w σ ^ 2 ≤ 16 * S ^ 2 := fun v w σ => by
    have h1 : |collDiff φ v w σ| ≤ 4 * S := by
      have a1 := hS (vPost v w σ)
      have a2 := hS (wPost v w σ)
      have a3 := hS v
      have a4 := hS w
      unfold collDiff
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    calc collDiff φ v w σ ^ 2 = |collDiff φ v w σ| ^ 2 := (sq_abs _).symm
      _ ≤ (4 * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by ring
  obtain ⟨h1, h2⟩ := ErrAux.bilin_bound (μ := fun _ => 1) (Ψ := fun q => collDiff φ q.1.1 q.1.2 q.2.1 ^ 2) (S := 8 * S ^ 2) (by positivity)
    ha hb ((ErrAux.measurable_collDiff hφ).pow_const 2) (fun _ => zero_le_one) (fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (hd _ _ _).trans (le_of_eq (by ring))) ia (by simpa only [mul_one] using ia) ib (by simpa only [mul_one] using ib)
  refine ⟨h1, (le_abs_self _).trans (h2.trans (le_of_eq ?_))⟩
  simp only [mul_one]
  ring

/-- For a function with `M' M'_* = M M_*` the square of the difference costs only the energy of `φ`. -/
lemma max_sq {M φ : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 ≤ M v) (iM : Integrable fun v => ang v * |M v|)
    (hpost : ∀ v w : Vec3, ∀ σ : Sphere2, M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w)
    (hφ : Measurable φ) {S : ℝ} (hS : ∀ v, |φ v| ≤ S) :
    (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure) ≤
      32 * ((∫ v, ang v * (M v * φ v ^ 2)) * ∫ v, ang v * |M v|) := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hφ2 : Measurable fun v => φ v ^ 2 := hφ.pow_const 2
  have hb2 : ∀ v, |φ v ^ 2| ≤ S ^ 2 := fun v => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS v) 2
  obtain ⟨p1, -, -, -⟩ := CorrAux.meas4_comp hφ2
  obtain ⟨m1, i1⟩ := CorrAux.coll_base hM hM iM iM p1 (K := S ^ 2) (fun v w v' w' => hb2 v)
  obtain ⟨i2, e2⟩ := CorrAux.coll_swap m1 i1
  obtain ⟨i3, e3⟩ := CorrAux.coll_exchange m1 i1
  have m2 : CorrAux.Meas4 (fun v w v' w' => M w * M v * φ w ^ 2) :=
    m1.comp (by fun_prop : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ((p.1.2, p.1.1), (p.2.2, p.2.1))))
  obtain ⟨i4, e4⟩ := CorrAux.coll_exchange m2 i2
  set I := ∫ q, CorrAux.collI (fun v w _ _ => M v * M w * φ v ^ 2) q ∂collMeasure with hI
  rw [e2] at e4
  have h1 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure) ≤
      4 * I + 4 * I + 4 * I + 4 * I := by
    have h2 : (∫ q, (4 * CorrAux.collI (fun v w _ _ => M v * M w * φ v ^ 2) q + 4 * CorrAux.collI (fun v w _ _ => M w * M v * φ w ^ 2) q +
        4 * CorrAux.collI (fun _ _ v' w' => M v' * M w' * φ v' ^ 2) q + 4 * CorrAux.collI (fun _ _ v' w' => M w' * M v' * φ w' ^ 2) q)
          ∂collMeasure) = 4 * I + 4 * I + 4 * I + 4 * I := by
      have j12 := (i1.const_mul 4).add (i2.const_mul 4)
      have j123 := j12.add (i3.const_mul 4)
      have k1 := integral_add j123 (i4.const_mul 4)
      have k2 := integral_add j12 (i3.const_mul 4)
      have k3 := integral_add (i1.const_mul 4) (i2.const_mul 4)
      simp only [Pi.add_apply] at k1 k2 k3
      rw [k1, k2, k3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e2, e3, e4]
    rw [← h2]
    refine integral_mono_of_nonneg (Eventually.of_forall fun q => ?_)
      ((((i1.const_mul 4).add (i2.const_mul 4)).add (i3.const_mul 4)).add (i4.const_mul 4)) (Eventually.of_forall fun q => ?_)
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hM0 _) (hM0 _))) (sq_nonneg _)
    · change ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ≤
        4 * (‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2 * φ q.1.1 ^ 2)) + 4 * (‖q.1.1 - q.1.2‖ * (M q.1.2 * M q.1.1 * φ q.1.2 ^ 2)) +
          4 * (‖q.1.1 - q.1.2‖ * (M (vPost q.1.1 q.1.2 q.2.1) * M (wPost q.1.1 q.1.2 q.2.1) * φ (vPost q.1.1 q.1.2 q.2.1) ^ 2)) +
          4 * (‖q.1.1 - q.1.2‖ * (M (wPost q.1.1 q.1.2 q.2.1) * M (vPost q.1.1 q.1.2 q.2.1) * φ (wPost q.1.1 q.1.2 q.2.1) ^ 2))
      rw [mul_comm (M (wPost q.1.1 q.1.2 q.2.1)), hpost q.1.1 q.1.2 q.2, mul_comm (M q.1.2)]
      have h0 : 0 ≤ ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) := mul_nonneg (norm_nonneg _) (mul_nonneg (hM0 _) (hM0 _))
      unfold collDiff
      have hsq : ∀ x₁ x₂ x₃ x₄ : ℝ, (x₁ + x₂ - x₃ - x₄) ^ 2 ≤ 4 * x₃ ^ 2 + 4 * x₄ ^ 2 + 4 * x₁ ^ 2 + 4 * x₂ ^ 2 := fun x₁ x₂ x₃ x₄ => by
        nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ + x₃), sq_nonneg (x₁ + x₄), sq_nonneg (x₂ + x₃), sq_nonneg (x₂ + x₄), sq_nonneg (x₃ - x₄)]
      have h5 := mul_le_mul_of_nonneg_left (hsq (φ (vPost q.1.1 q.1.2 q.2.1)) (φ (wPost q.1.1 q.1.2 q.2.1)) (φ q.1.1) (φ q.1.2)) h0
      refine h5.trans (le_of_eq ?_)
      ring
  have h3 : I ≤ 2 * ((∫ v, ang v * (M v * φ v ^ 2)) * ∫ v, ang v * |M v|) := by
    have ha : Measurable fun v => M v * φ v ^ 2 := hM.mul hφ2
    have ia : Integrable fun v => ang v * |M v * φ v ^ 2| := by
      refine (iM.const_mul (S ^ 2)).mono' ((CorrAux.continuous_ang.measurable.mul (continuous_abs.measurable.comp ha))).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul, abs_of_pos (ang_pos v)]
      calc _ ≤ ang v * (|M v| * S ^ 2) := by
            have := ang_pos v
            gcongr
            exact hb2 v
        _ = _ := by ring
    obtain ⟨-, h4⟩ := ErrAux.bilin_bound (μ := fun _ => 1) (Ψ := fun _ => 1) (S := 1 / 2) (by norm_num) ha hM measurable_const
      (fun _ => zero_le_one) (fun q => by norm_num) ia (by simpa only [mul_one] using ia) iM (by simpa only [mul_one] using iM)
    simp only [mul_one] at h4
    have e5 : (∫ v, ang v * |M v * φ v ^ 2|) = ∫ v, ang v * (M v * φ v ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun v => by simp only; rw [abs_of_nonneg (mul_nonneg (hM0 v) (sq_nonneg _))])
    rw [e5] at h4
    have e6 : I = ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * φ q.1.1 ^ 2 * M q.1.2) ∂collMeasure := by
      rw [hI]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2 * φ q.1.1 ^ 2) = _
      ring
    rw [e6]
    refine (le_abs_self _).trans (h4.trans (le_of_eq ?_))
    ring
  linarith

/-- The quadratic form for `g ≤ 2 (M + H)`: the energy of `φ`, and the bound of `φ` only with the part `H`. -/
lemma quad_split {g M H φ : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hM : Measurable M) (hM0 : ∀ v, 0 ≤ M v)
    (hH : Measurable H) (hH0 : ∀ v, 0 ≤ H v) (h : ∀ v, g v ≤ 2 * (M v + H v)) (iM : Integrable fun v => ang v * |M v|)
    (iH : Integrable fun v => ang v * |H v|)
    (hpost : ∀ v w : Vec3, ∀ σ : Sphere2, M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w)
    (hφ : Measurable φ) {S : ℝ} (hS : ∀ v, |φ v| ≤ S) :
    quadForm 1 φ g ≤ 32 * ((∫ v, ang v * (M v * φ v ^ 2)) * ∫ v, ang v * |M v|) +
      32 * S ^ 2 * ((2 * (∫ v, ang v * |M v|) + ∫ v, ang v * |H v|) * ∫ v, ang v * |H v|) := by
  obtain ⟨j1, -⟩ := pair_sq hM hM iM iM hφ hS
  have b1 := max_sq hM hM0 iM hpost hφ hS
  obtain ⟨j2, b2⟩ := pair_sq hM hH iM iH hφ hS
  obtain ⟨j3, b3⟩ := pair_sq hH hM iH iM hφ hS
  obtain ⟨j4, b4⟩ := pair_sq hH hH iH iH hφ hS
  have j12 := j1.add j2
  have j123 := j12.add j3
  have k1 := integral_add j123 j4
  have k2 := integral_add j12 j3
  have k3 := integral_add j1 j2
  simp only [Pi.add_apply] at k1 k2 k3
  have h1 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure) ≤
      4 * ∫ q : (Vec3 × Vec3) × Sphere2, (‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 +
        ‖q.1.1 - q.1.2‖ * (M q.1.1 * H q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 +
        ‖q.1.1 - q.1.2‖ * (H q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 +
        ‖q.1.1 - q.1.2‖ * (H q.1.1 * H q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2) ∂collMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun q => ?_) ((j123.add j4).const_mul 4) (Eventually.of_forall fun q => ?_)
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hg0 _) (hg0 _))) (sq_nonneg _)
    · simp only
      have h2 := mul_le_mul (h q.1.1) (h q.1.2) (hg0 _) (mul_nonneg zero_le_two (add_nonneg (hM0 _) (hH0 _)))
      have h3 : 0 ≤ ‖q.1.1 - q.1.2‖ * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      calc _ = ‖q.1.1 - q.1.2‖ * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 * (g q.1.1 * g q.1.2) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
  rw [k1, k2, k3] at h1
  unfold quadForm
  rw [mul_one]
  rw [inv_mul_le_iff₀ (by norm_num)]
  refine h1.trans ?_
  linarith

/-- The crude bound for the quadratic form. -/
lemma quad_crude {g φ : Vec3 → ℝ} (hg : Measurable g) (ig : Integrable fun v => ang v * |g v|)
    (hφ : Measurable φ) {S : ℝ} (hS : ∀ v, |φ v| ≤ S) : quadForm 1 φ g ≤ 8 * S ^ 2 * (∫ v, ang v * |g v|) ^ 2 := by
  obtain ⟨-, h1⟩ := pair_sq hg hg ig ig hφ hS
  unfold quadForm
  rw [mul_one, inv_mul_le_iff₀ (by norm_num)]
  refine h1.trans (le_of_eq ?_)
  ring

/-- The bilinear collision integral of `G` with itself: one factor carries the weight of `φ`, the other one only `⟨v⟩`. -/
lemma bilin_self {G φ : Vec3 → ℝ} {L Rc : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ Rc) (hG : Measurable G) (iG : Integrable fun v => ang v * |G v|)
    (iG3 : Integrable fun v => ang v * min (ang v) Rc ^ 3 * |G v|) (hφ : Measurable φ) (hφb : ∀ v, |φ v| ≤ L * min (ang v) Rc ^ 3) :
    |∫ v, Qbilin G G v * φ v| ≤ 258 * L * ((∫ v, ang v * |G v|) * ∫ v, ang v * min (ang v) Rc ^ 3 * |G v|) := by
  have hmin0 : ∀ v : Vec3, 0 ≤ min (ang v) Rc := fun v => le_min (ang_pos v).le (by linarith)
  have hK : ∀ v, |φ v| ≤ L * Rc ^ 3 := fun v =>
    (hφb v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hmin0 v) (min_le_right _ _) 3) hL)
  have h1 := CorrAux.weak_linear hG iG hG iG hφ hK
  have e3 : ∀ v : Vec3, min (ang v) Rc ^ (3 : ℝ) = min (ang v) Rc ^ 3 := fun v => by exact_mod_cast Real.rpow_natCast (min (ang v) Rc) 3
  have hd : ∀ v w (σ : Sphere2), |collDiff φ v w σ.1| ≤ 129 * L * (min (ang v) Rc ^ 3 + min (ang w) Rc ^ 3) := fun v w σ => by
    have := ErrAux.collDiff_abs_le (m := 3) hL hR (by norm_num) (by norm_num) (fun v => by rw [e3]; exact hφb v) v w σ
    rwa [e3, e3] at this
  set κ := ∫ v, ang v * |G v| with hκ
  set Y := ∫ v, ang v * min (ang v) Rc ^ 3 * |G v| with hY
  have hκ0 : 0 ≤ κ := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have hY0 : 0 ≤ Y := integral_nonneg fun v => mul_nonneg (mul_nonneg (ang_pos v).le (pow_nonneg (hmin0 v) 3)) (abs_nonneg _)
  -- the linear operator with the weight `G`
  have h2 : ∀ v, |linL G φ v| ≤ 258 * L * ang v * (min (ang v) Rc ^ 3 * κ + Y) := fun v => by
    unfold linL
    rw [abs_neg]
    have e4 : 258 * L * ang v * (min (ang v) Rc ^ 3 * κ + Y) = ∫ w, (258 * L * ang v * min (ang v) Rc ^ 3 * (ang w * |G w|) +
        258 * L * ang v * (ang w * min (ang w) Rc ^ 3 * |G w|)) := by
      rw [integral_add (iG.const_mul _) (iG3.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [e4, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iG.const_mul _).add (iG3.const_mul _)) (Eventually.of_forall fun w => ?_)
    have h3 : ∀ σ : Sphere2, ‖‖v - w‖ * G w * collDiff φ v w σ.1‖ ≤
        2 * (ang v * ang w) * |G w| * (129 * L * (min (ang v) Rc ^ 3 + min (ang w) Rc ^ 3)) := fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      have a1 := ang_pos v
      have a2 := ang_pos w
      have a3 := pow_nonneg (hmin0 v) 3
      have a4 := pow_nonneg (hmin0 w) 3
      exact mul_le_mul (mul_le_mul_of_nonneg_right (CorrAux.norm_sub_le_ang v w) (abs_nonneg _)) (hd v w σ) (abs_nonneg _) (by positivity)
    have h4 := norm_integral_le_of_norm_le_const (μ := sphereProb) (Eventually.of_forall h3)
    rw [probReal_univ, mul_one] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  have h3 : |∫ v, G v * linL G φ v| ≤ 516 * L * (κ * Y) := by
    have e4 : 516 * L * (κ * Y) = ∫ v, (258 * L * κ * (ang v * min (ang v) Rc ^ 3 * |G v|) + 258 * L * Y * (ang v * |G v|)) := by
      rw [integral_add (iG3.const_mul _) (iG.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [e4, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iG3.const_mul _).add (iG.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |G v| * |linL G φ v| ≤ |G v| * (258 * L * ang v * (min (ang v) Rc ^ 3 * κ + Y)) := mul_le_mul_of_nonneg_left (h2 v) (abs_nonneg _)
      _ = _ := by ring
  have h4 : |2 * ∫ v, Qbilin G G v * φ v| ≤ 516 * L * (κ * Y) := by rw [h1, abs_neg]; exact h3
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
  linarith

/-- The expansion of the collisions around `M` with `Q(M, M) = 0`, tested with a bounded function. -/
lemma coll_expand {p K₁ K₂ : ℝ} {M G g φ : Vec3 → ℝ} (hp : 6 < p) (hM : ErrDenseAux.PBd p K₁ M) (hG : ErrDenseAux.PBd p K₂ G)
    (hg : ∀ v, g v = M v + G v) (hQ : ∀ v, Q M v = 0) (hφ : Measurable φ) {S : ℝ} (hS : ∀ v, |φ v| ≤ S) :
    (∫ v, G v * linL M φ v) = (∫ v, Qbilin G G v * φ v) - ∫ v, Q g v * φ v := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hS' : ∀ v, |φ v| ≤ S * ang v ^ (0 : ℝ) := fun v => by rw [Real.rpow_zero, mul_one]; exact hS v
  have h1 := ErrDenseAux.collision_expansion hM hM hG hQ (m := 0) le_rfl (by linarith) hS0 hφ hS'
  have e1 : (fun v => M v + G v) = g := funext fun v => (hg v).symm
  rw [e1] at h1
  have h2 : ErrDenseAux.collB φ (fun v => M v - M v) G = 0 := by
    have h3 := ErrDenseAux.abs_collB_le (hM.sub hM) hG (m := 0) le_rfl (by linarith) hS0 hφ hS'
    have h4 : wInt (0 + 1) (fun v => M v - M v) = 0 := by unfold wInt; simp
    rw [h4, zero_mul, mul_zero] at h3
    exact abs_nonpos_iff.1 h3
  rw [h2] at h1
  have i1 : ∀ {K : ℝ} {h : Vec3 → ℝ}, ErrDenseAux.PBd p K h → Integrable fun v => ang v * |h v| := fun hh => by
    have := hh.integrable (k := 1) (by linarith)
    simpa only [Real.rpow_one] using this
  have h5 := CorrAux.weak_linear hM.meas (i1 hM) hG.meas (i1 hG) hφ hS
  unfold ErrDenseAux.collB at h1
  linarith

end GasFollowsEuler.NearDual
