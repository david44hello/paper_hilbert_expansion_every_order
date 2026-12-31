-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalAux

public import HilbertExpansion.Steps.CancelProd

public import GasFollowsEuler.Steps.CorrLinearAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.2: the split of the collisions, (3.7)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Functions of the four velocities -/

/-- The velocities after the collision. -/
private noncomputable def lsPost (p : (Vec3 × Vec3) × Sphere2) : Vec3 × Vec3 :=
  (vPost p.1.1 p.1.2 p.2.1, wPost p.1.1 p.1.2 p.2.1)

/-- `Δφ` as a function of the velocities before and after the collision. -/
private noncomputable def lsDd (φ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ := φ y.1 + φ y.2 - φ x.1 - φ x.2

private noncomputable def lsT (H : Vec3 × Vec3 → Vec3 × Vec3 → ℝ) (p : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖p.1.1 - p.1.2‖ * H p.1 (lsPost p)

private noncomputable def lsH (a b : Vec3 → ℝ) (K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ :=
  a x.1 * b x.2 * K x y

private noncomputable def lsSq (ζ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ := lsDd ζ x y ^ 2

private noncomputable def lsAb (ζ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ := |lsDd ζ x y|

private noncomputable def lsQ (ψ ζ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ := |lsDd ψ x y| * |lsDd ζ x y|

private noncomputable def lsN (g F ζ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ :=
  (g x.1 * g x.2 - F x.1 * F x.2) * lsDd ζ x y

private noncomputable def lsY (g F ψ ζ : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ :=
  |g x.1 * g x.2 - F x.1 * F x.2| * (|lsDd ψ x y| * |lsDd ζ x y|)

private noncomputable def lsS (ψ g : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ≥0∞ :=
  sqTerm (g x.1 * g x.2) (g y.1 * g y.2) (lsDd ψ x y)

private noncomputable def lsW (ψ g : Vec3 → ℝ) (x y : Vec3 × Vec3) : ℝ := (lsS ψ g x y).toReal

/-- The statement of `logMean_lipschitz` for a fixed constant. -/
private def LsLip (C : ℝ) : Prop := ∀ x x' x₀ d : ℝ, 0 ≤ x → 0 ≤ x' → 0 < x₀ → |d| ≤ 1 / 2 →
  |logMean x x' - logMean x₀ (Real.exp d * x₀)| ≤ C * (|x - x₀| + |x' - Real.exp d * x₀|)

/-! ### The exchange, the swap, and the modified entropy production -/

/-- The exchange of the velocities before and after the collision (`collision_exchange_integral`). -/
private lemma ls_exch {H : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (hH : Measurable (Function.uncurry H))
    (hi : Integrable (lsT H) collMeasure) :
    Integrable (lsT fun x y => H y x) collMeasure ∧
      (∫ p, lsT (fun x y => H y x) p ∂collMeasure) = ∫ p, lsT H p ∂collMeasure :=
  CorrAux.coll_exchange (H := fun v w v' w' => H (v, w) (v', w')) hH hi

/-- The swap of the two particles (`CorrAux.coll_swap`). -/
private lemma ls_swap {H : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (hH : Measurable (Function.uncurry H))
    (hi : Integrable (lsT H) collMeasure) :
    Integrable (lsT fun x y => H x.swap y.swap) collMeasure ∧
      (∫ p, lsT (fun x y => H x.swap y.swap) p ∂collMeasure) = ∫ p, lsT H p ∂collMeasure :=
  CorrAux.coll_swap (H := fun v w v' w' => H (v, w) (v', w')) hH hi

/-- The modified entropy production as one integral (`sq_fubini`, `sq_meas_sqTerm` in Square.lean). -/
private lemma ls_prod_eq {ψ g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (hψ : Measurable ψ) :
    Measurable (fun p : (Vec3 × Vec3) × Sphere2 => lsS ψ g p.1 (lsPost p)) ∧
      (∫⁻ p : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖p.1.1 - p.1.2‖ * lsS ψ g p.1 (lsPost p) ∂collMeasure) ≤
        4 * prodψ ψ g := by
  have m1 : Measurable fun q => sqTerm (cnX g q) (cnY g q) (cnD ψ q) :=
    cp_meas_sq (cn_meas_X hg) ((hg.comp measurable_vPost_triple).mul (hg.comp measurable_wPost_triple)) (ErrAux.measurable_collDiff hψ)
  have m2 : Measurable fun q => ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) := cn_meas_R.ennreal_ofReal.mul m1
  have hcorr : prodψ ψ g = (1 / 4 : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) ∂collMeasure := by
    rw [cp_fubini _ m2]
    unfold prodψ entProdCorr
    simp only [div_one]
    rfl
  have h4 : (4 : ℝ≥0∞) * (1 / 4) = 1 := by
    rw [mul_one_div]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  refine ⟨m1, le_of_eq ?_⟩
  rw [hcorr, ← mul_assoc, h4, one_mul]
  rfl

/-- If the square term is finite, both products are positive or both are zero. -/
private lemma ls_sq {y z d : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : sqTerm y z d ≠ ⊤) :
    (0 < y ∧ 0 < z) ∨ (y = 0 ∧ z = 0) := by
  rcases hy.eq_or_lt with h1 | h1
  · rcases hz.eq_or_lt with h2 | h2
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exfalso
      subst h1
      first
        | exact h (by simp [sqTerm, logMean_zero_left, h2.ne'])
        | exact h (by simp [sqTerm, logMean_zero_left, h2.ne', h2, ENNReal.div_zero])
  · rcases hz.eq_or_lt with h2 | h2
    · exfalso
      subst h2
      first
        | exact h (by simp [sqTerm, logMean_zero_right, h1.ne'])
        | exact h (by simp [sqTerm, logMean_zero_right, h1.ne', h1, ENNReal.div_zero])
    · exact Or.inl ⟨h1, h2⟩

private lemma ls_post_meas : Measurable lsPost := by
  first
    | (unfold lsPost vPost wPost; fun_prop)
    | (unfold lsPost vPost wPost; measurability)
    | exact measurable_vPost.prodMk measurable_wPost

private lemma ls_D (φ : Vec3 → ℝ) (p : (Vec3 × Vec3) × Sphere2) : lbD φ p = lsDd φ p.1 (lsPost p) := by
  first
    | rfl
    | (unfold lbD collDiff lsDd lsPost; ring)
    | (simp only [lbD, collDiff, lsDd, lsPost]; ring)

/-- The Maxwellian and the conservation laws. -/
private lemma ls_max_post {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (V : Vec3) (p : (Vec3 × Vec3) × Sphere2) :
    maxwellian a V ϑ (lsPost p).1 * maxwellian a V ϑ (lsPost p).2 =
      maxwellian a V ϑ p.1.1 * maxwellian a V ϑ p.1.2 := by
  first
    | exact maxwellian_mul_post ..
    | exact (maxwellian_mul_post ..).symm
    | (apply maxwellian_mul_post <;> assumption)

/-! ### Only numbers -/

private lemma ls_young {Λ r D c u X Y : ℝ} (hΛ : 0 ≤ Λ) (hu : 0 < u) (hcu : 4 * c * u = 1) (hY : Λ ≤ X + Y) :
    Λ * |r| * |D| ≤ c * (Λ * r ^ 2) + u * (X * D ^ 2 + Y * D ^ 2) := by
  have h1 : |r| * |D| ≤ c * r ^ 2 + u * D ^ 2 := by
    have e : c * |r| ^ 2 + u * |D| ^ 2 - |r| * |D| = u * (2 * c * |r| - |D|) ^ 2 := by
      linear_combination (|r| * |D| - c * |r| ^ 2) * hcu
    have h2 : 0 ≤ u * (2 * c * |r| - |D|) ^ 2 := mul_nonneg hu.le (sq_nonneg _)
    rw [sq_abs, sq_abs] at e
    linarith only [e, h2]
  have h2 := mul_le_mul_of_nonneg_left h1 hΛ
  have h3 := mul_le_mul_of_nonneg_right hY (mul_nonneg hu.le (sq_nonneg D))
  linarith only [h2, h3]

private lemma ls_opt {x a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ c u : ℝ, 0 < c → 0 < u → 4 * c * u = 1 → x ≤ c * a + u * b / 2 + K) :
    x ≤ Real.sqrt a * Real.sqrt b + K := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨α, hα⟩ : ∃ α, α = Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.sqrt b := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; exact Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := by rw [hβ]; exact Real.sqrt_nonneg _
  have ea : a = α ^ 2 := by rw [hα, Real.sq_sqrt ha]
  have eb : b = β ^ 2 := by rw [hβ, Real.sq_sqrt hb]
  have hs : 0 < α + β + 1 := by linarith only [hα0, hβ0]
  obtain ⟨e, he⟩ : ∃ e, e = η * (α + β + 1)⁻¹ := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact mul_pos hη (inv_pos.2 hs)
  have he1 : e * (α + β + 1) = η := by rw [he, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  have hA : 0 < α + e := by linarith only [hα0, he0]
  have hB : 0 < β + e := by linarith only [hβ0, he0]
  obtain ⟨c, hc⟩ : ∃ c, c = (β + e) / 2 * (α + e)⁻¹ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (α + e) / 2 * (β + e)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos (by linarith only [hB]) (inv_pos.2 hA)
  have hu0 : 0 < u := by rw [hu]; exact mul_pos (by linarith only [hA]) (inv_pos.2 hB)
  have hc1 : c * (α + e) = (β + e) / 2 := by rw [hc, mul_assoc, inv_mul_cancel₀ hA.ne', mul_one]
  have hu1 : u * (β + e) = (α + e) / 2 := by rw [hu, mul_assoc, inv_mul_cancel₀ hB.ne', mul_one]
  have hcu : 4 * c * u = 1 := by
    have h1 : (4 * c * u) * ((α + e) * (β + e)) = 1 * ((α + e) * (β + e)) := by
      calc (4 * c * u) * ((α + e) * (β + e)) = 4 * (c * (α + e)) * (u * (β + e)) := by ring
        _ = 4 * ((β + e) / 2) * ((α + e) / 2) := by rw [hc1, hu1]
        _ = 1 * ((α + e) * (β + e)) := by ring
    exact mul_right_cancel₀ (mul_pos hA hB).ne' h1
  have h0 := h c u hc0 hu0 hcu
  have h1 : c * a = α * (c * (α + e)) - c * α * e := by rw [ea]; ring
  have h2 : u * b = β * (u * (β + e)) - u * β * e := by rw [eb]; ring
  rw [hc1] at h1
  rw [hu1] at h2
  have h3 : 0 ≤ c * α * e := mul_nonneg (mul_nonneg hc0.le hα0) he0.le
  have h4 : 0 ≤ u * β * e := mul_nonneg (mul_nonneg hu0.le hβ0) he0.le
  have h5 : 0 ≤ α * β := mul_nonneg hα0 hβ0
  have h6 : 0 ≤ e * α := mul_nonneg he0.le hα0
  have h7 : 0 ≤ e * β := mul_nonneg he0.le hβ0
  rw [← hα, ← hβ]
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, he1, he0]

private lemma ls_tri {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |a * b - x * y| ≤ x * |b - y| + y * |a - x| + |a - x| * |b - y| := by
  have e : a * b - x * y = x * (b - y) + y * (a - x) + (a - x) * (b - y) := by ring
  have h1 := abs_add_le (x * (b - y) + y * (a - x)) ((a - x) * (b - y))
  have h2 := abs_add_le (x * (b - y)) (y * (a - x))
  have e1 : |x * (b - y)| = x * |b - y| := by rw [abs_mul, abs_of_pos hx]
  have e2 : |y * (a - x)| = y * |a - x| := by rw [abs_mul, abs_of_pos hy]
  have e3 : |(a - x) * (b - y)| = |a - x| * |b - y| := abs_mul _ _
  rw [e]
  linarith only [h1, h2, e1, e2, e3]

/-- The inequality (3.7) at one collision. -/
private lemma ls_point {C₀ X Y X₀ Y₀ d D c u : ℝ} (hL : LsLip C₀) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h0 : 0 < X₀)
    (hY0 : Y₀ = Real.exp d * X₀) (hd : |d| ≤ 1 / 2) (hc : 0 < c) (hu : 0 < u) (hcu : 4 * c * u = 1)
    (hfin : sqTerm X Y d ≠ ⊤) :
    |((Y - Y₀) - (X - X₀)) * D| ≤ c * (sqTerm X Y d).toReal + u * (X * D ^ 2 + Y * D ^ 2) +
      C₀ * (|X - X₀| * (|d| * |D|) + |Y - Y₀| * (|d| * |D|)) := by
  have hY1 : 0 < Y₀ := by rw [hY0]; exact mul_pos (Real.exp_pos d) h0
  have hΛ0 : logMean X₀ Y₀ * d = Y₀ - X₀ := by
    have h := logMean_mul_log h0 hY1
    have hl : Real.log Y₀ - Real.log X₀ = d := by
      rw [hY0, Real.log_mul (Real.exp_pos d).ne' h0.ne', Real.log_exp]
      ring
    rwa [hl] at h
  have hE : |Y - X - logMean X Y * d| * |D| ≤ c * (sqTerm X Y d).toReal + u * (X * D ^ 2 + Y * D ^ 2) := by
    rcases ls_sq hX hY hfin with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hl := logMean_mul_log hx hy
      have hp := logMean_pos hx hy
      have hm : logMean X Y ≤ X + Y :=
        (logMean_le_max hX hY).trans (max_le (by linarith only [hY]) (by linarith only [hX]))
      obtain ⟨r, hr⟩ : ∃ r, r = Real.log Y - Real.log X - d := ⟨_, rfl⟩
      have e1 : Y - X - logMean X Y * d = logMean X Y * r := by
        rw [hr]
        linear_combination (-1 : ℝ) * hl
      have e2 : (sqTerm X Y d).toReal = logMean X Y * r ^ 2 := by
        rw [sqTerm_pos hx hy, ← hr, ENNReal.toReal_ofReal (mul_nonneg hp.le (sq_nonneg _))]
      rw [e1, e2, abs_mul, abs_of_pos hp]
      exact ls_young hp.le hu hcu hm
    · have e1 : Y - X - logMean X Y * d = 0 := by
        rw [hx, hy, logMean_zero_left]
        ring
      have h1 : 0 ≤ c * (sqTerm X Y d).toReal := mul_nonneg hc.le ENNReal.toReal_nonneg
      have h2 : 0 ≤ u * (X * D ^ 2 + Y * D ^ 2) :=
        mul_nonneg hu.le (add_nonneg (mul_nonneg hX (sq_nonneg _)) (mul_nonneg hY (sq_nonneg _)))
      rw [e1, abs_zero, zero_mul]
      exact add_nonneg h1 h2
  have hLip := hL X Y X₀ d hX hY h0 hd
  rw [← hY0] at hLip
  have h3 : |(logMean X Y - logMean X₀ Y₀) * d| * |D| ≤ C₀ * (|X - X₀| + |Y - Y₀|) * (|d| * |D|) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hLip (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have e : (Y - Y₀) - (X - X₀) = (Y - X - logMean X Y * d) + (logMean X Y - logMean X₀ Y₀) * d := by
    linear_combination hΛ0
  have h4 := mul_le_mul_of_nonneg_right
    (abs_add_le (Y - X - logMean X Y * d) ((logMean X Y - logMean X₀ Y₀) * d)) (abs_nonneg D)
  rw [abs_mul, e]
  linarith only [h4, hE, h3]

/-! ### Sums of integrals -/

private lemma ls_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {f W X X' Y Y' : α → ℝ} {c u C : ℝ}
    (iW : Integrable W μ) (iX : Integrable X μ) (iX' : Integrable X' μ) (iY : Integrable Y μ) (iY' : Integrable Y' μ)
    (hb : ∀ᵐ p ∂μ, |f p| ≤ c * W p + u * (X p + X' p) + C * (Y p + Y' p)) :
    |∫ p, f p ∂μ| ≤ c * (∫ p, W p ∂μ) + u * ((∫ p, X p ∂μ) + ∫ p, X' p ∂μ) +
      C * ((∫ p, Y p ∂μ) + ∫ p, Y' p ∂μ) := by
  have j1 : Integrable (fun p => c * W p) μ := iW.const_mul c
  have j2 : Integrable (fun p => X p + X' p) μ := iX.add iX'
  have j3 : Integrable (fun p => u * (X p + X' p)) μ := j2.const_mul u
  have j4 : Integrable (fun p => c * W p + u * (X p + X' p)) μ := j1.add j3
  have j5 : Integrable (fun p => Y p + Y' p) μ := iY.add iY'
  have j6 : Integrable (fun p => C * (Y p + Y' p)) μ := j5.const_mul C
  have j7 : Integrable (fun p => c * W p + u * (X p + X' p) + C * (Y p + Y' p)) μ := j4.add j6
  have hb' : ∀ᵐ p ∂μ, ‖f p‖ ≤ c * W p + u * (X p + X' p) + C * (Y p + Y' p) := by
    filter_upwards [hb] with p hp
    rw [Real.norm_eq_abs]
    exact hp
  have h := norm_integral_le_of_norm_le j7 hb'
  have k1 : (∫ p, (c * W p + u * (X p + X' p) + C * (Y p + Y' p)) ∂μ) =
      (∫ p, (c * W p + u * (X p + X' p)) ∂μ) + ∫ p, C * (Y p + Y' p) ∂μ := integral_add j4 j6
  have k2 : (∫ p, (c * W p + u * (X p + X' p)) ∂μ) =
      (∫ p, c * W p ∂μ) + ∫ p, u * (X p + X' p) ∂μ := integral_add j1 j3
  have k3 : (∫ p, c * W p ∂μ) = c * ∫ p, W p ∂μ := integral_const_mul _ _
  have k4 : (∫ p, u * (X p + X' p) ∂μ) = u * ∫ p, (X p + X' p) ∂μ := integral_const_mul _ _
  have k5 : (∫ p, C * (Y p + Y' p) ∂μ) = C * ∫ p, (Y p + Y' p) ∂μ := integral_const_mul _ _
  have k6 : (∫ p, (X p + X' p) ∂μ) = (∫ p, X p ∂μ) + ∫ p, X' p ∂μ := integral_add iX iX'
  have k7 : (∫ p, (Y p + Y' p) ∂μ) = (∫ p, Y p ∂μ) + ∫ p, Y' p ∂μ := integral_add iY iY'
  rw [Real.norm_eq_abs, k1, k2, k3, k4, k5, k6, k7] at h
  exact h

private lemma ls_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C : α → ℝ}
    (iA : Integrable A μ) (iB : Integrable B μ) (iC : Integrable C μ) :
    Integrable (fun p => A p + B p + C p) μ ∧
      (∫ p, (A p + B p + C p) ∂μ) = (∫ p, A p ∂μ) + (∫ p, B p ∂μ) + ∫ p, C p ∂μ := by
  have j1 : Integrable (fun p => A p + B p) μ := iA.add iB
  have k1 : (∫ p, (A p + B p + C p) ∂μ) = (∫ p, (A p + B p) ∂μ) + ∫ p, C p ∂μ := integral_add j1 iC
  have k2 : (∫ p, (A p + B p) ∂μ) = (∫ p, A p ∂μ) + ∫ p, B p ∂μ := integral_add iA iB
  exact ⟨j1.add iC, by rw [k1, k2]⟩

/-! ### Measurability and integrability -/

private lemma ls_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) : Measurable fun x => |f x| :=
  continuous_abs.measurable.comp hf

private lemma ls_meas_D {φ : Vec3 → ℝ} (hφ : Measurable φ) : Measurable (Function.uncurry (lsDd φ)) := by
  have h1 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => φ z.2.1 := hφ.comp measurable_snd.fst
  have h2 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => φ z.2.2 := hφ.comp measurable_snd.snd
  have h3 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => φ z.1.1 := hφ.comp measurable_fst.fst
  have h4 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => φ z.1.2 := hφ.comp measurable_fst.snd
  exact ((h1.add h2).sub h3).sub h4

private lemma ls_meas_A {a b : Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => a z.1.1 * b z.1.2 := by
  have h3 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => a z.1.1 := ha.comp measurable_fst.fst
  have h4 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => b z.1.2 := hb.comp measurable_fst.snd
  exact h3.mul h4

private lemma ls_meas_H {a b : Vec3 → ℝ} {K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hK : Measurable (Function.uncurry K)) : Measurable (Function.uncurry (lsH a b K)) :=
  (ls_meas_A ha hb).mul hK

private lemma ls_meas_Q {ψ ζ : Vec3 → ℝ} (hψ : Measurable ψ) (hζ : Measurable ζ) :
    Measurable (Function.uncurry (lsQ ψ ζ)) :=
  (ls_abs (ls_meas_D hψ)).mul (ls_abs (ls_meas_D hζ))

private lemma ls_meas_Sq {ζ : Vec3 → ℝ} (hζ : Measurable ζ) : Measurable (Function.uncurry (lsSq ζ)) :=
  (ls_meas_D hζ).pow_const 2

private lemma ls_meas_N {g F ζ : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) (hζ : Measurable ζ) :
    Measurable (Function.uncurry (lsN g F ζ)) :=
  ((ls_meas_A hg hg).sub (ls_meas_A hF hF)).mul (ls_meas_D hζ)

private lemma ls_meas_Y {g F ψ ζ : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) (hψ : Measurable ψ)
    (hζ : Measurable ζ) : Measurable (Function.uncurry (lsY g F ψ ζ)) :=
  (ls_abs ((ls_meas_A hg hg).sub (ls_meas_A hF hF))).mul (ls_meas_Q hψ hζ)

private lemma ls_meas_norm : Measurable fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖ := by
  have h3 : Measurable fun p : (Vec3 × Vec3) × Sphere2 => p.1.1 := measurable_fst.fst
  have h4 : Measurable fun p : (Vec3 × Vec3) × Sphere2 => p.1.2 := measurable_fst.snd
  exact (h3.sub h4).norm

private lemma ls_meas_K {K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (hK : Measurable (Function.uncurry K)) :
    Measurable fun p : (Vec3 × Vec3) × Sphere2 => K p.1 (lsPost p) :=
  hK.comp (measurable_fst.prodMk ls_post_meas)

private lemma ls_meas_T {H : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable (lsT H) :=
  ls_meas_norm.mul (ls_meas_K hH)

private lemma ls_int {a b : Vec3 → ℝ} {K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} {S : ℝ} (hS : 0 ≤ S) (ha : Measurable a)
    (hb : Measurable b) (hK : Measurable (Function.uncurry K))
    (hKb : ∀ p : (Vec3 × Vec3) × Sphere2, |K p.1 (lsPost p)| ≤ S)
    (ia : Integrable fun v => ang v * |a v|) (ib : Integrable fun v => ang v * |b v|) :
    Integrable (lsT (lsH a b K)) collMeasure := by
  have h := (ErrAux.bilin_bound (μ := fun _ => (1 : ℝ)) (Ψ := fun p => K p.1 (lsPost p)) hS ha hb (ls_meas_K hK)
    (fun _ => zero_le_one)
    (fun q => by
      have h1 := hKb q
      show |K q.1 (lsPost q)| ≤ S * ((1 : ℝ) + 1)
      linarith only [h1, hS])
    ia (by simpa only [mul_one] using ia) ib (by simpa only [mul_one] using ib)).1
  have e : lsT (lsH a b K) = fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * K q.1 (lsPost q) := by
    funext q
    simp only [lsT, lsH]
    ring
  rw [e]
  exact h

private lemma ls_I (a b : Vec3 → ℝ) {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ}
    (hK : ∀ p, Ψ p = K p.1 (lsPost p)) : lbI a b Ψ = ∫ p, lsT (lsH a b K) p ∂collMeasure := by
  unfold lbI
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [lsT, lsH, hK p]
  ring

/-- The absolute value of a bilinear integral. -/
private lemma ls_abs_I (a b ζ : Vec3 → ℝ) :
    |∫ p, lsT (lsH a b (lsDd ζ)) p ∂collMeasure| ≤
      ∫ p, lsT (lsH (fun v => |a v|) (fun v => |b v|) (lsAb ζ)) p ∂collMeasure := by
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [lsT, lsH, lsAb, abs_mul, abs_norm]

private lemma ls_nonneg {a b : Vec3 → ℝ} {K : Vec3 × Vec3 → Vec3 × Vec3 → ℝ} (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hK : ∀ x y, 0 ≤ K x y) : 0 ≤ ∫ p, lsT (lsH a b K) p ∂collMeasure :=
  integral_nonneg fun p => mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (ha _) (hb _)) (hK _ _))

private lemma ls_D_swap (φ : Vec3 → ℝ) (x y : Vec3 × Vec3) : lsDd φ x.swap y.swap = lsDd φ x y := by
  show φ y.2 + φ y.1 - φ x.2 - φ x.1 = φ y.1 + φ y.2 - φ x.1 - φ x.2
  ring

private lemma ls_D_neg (φ : Vec3 → ℝ) (x y : Vec3 × Vec3) : lsDd φ y x = -lsDd φ x y := by
  show φ x.1 + φ x.2 - φ y.1 - φ y.2 = -(φ y.1 + φ y.2 - φ x.1 - φ x.2)
  ring

/-! ### The entropy production -/

private lemma ls_prod {ψ g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) (hψ : Measurable ψ)
    (hfin : prodψ ψ g ≠ ⊤) :
    Integrable (lsT (lsW ψ g)) collMeasure ∧
      (∫ p, lsT (lsW ψ g) p ∂collMeasure) ≤ 4 * (prodψ ψ g).toReal ∧
      ∀ᵐ p : (Vec3 × Vec3) × Sphere2 ∂collMeasure, ‖p.1.1 - p.1.2‖ = 0 ∨ lsS ψ g p.1 (lsPost p) ≠ ⊤ := by
  obtain ⟨hS, hle⟩ := ls_prod_eq hg h0 hψ
  have h4 : 4 * prodψ ψ g ≠ ⊤ := ENNReal.mul_ne_top (by simp) hfin
  have hne := ne_top_of_le_ne_top h4 hle
  have hm : Measurable fun p : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖p.1.1 - p.1.2‖ * lsS ψ g p.1 (lsPost p) := ls_meas_norm.ennreal_ofReal.mul hS
  have hlt := ae_lt_top hm hne
  have e : lsT (lsW ψ g) = fun p : (Vec3 × Vec3) × Sphere2 =>
      (ENNReal.ofReal ‖p.1.1 - p.1.2‖ * lsS ψ g p.1 (lsPost p)).toReal := by
    funext p
    show lsT (lsW ψ g) p = (ENNReal.ofReal ‖p.1.1 - p.1.2‖ * lsS ψ g p.1 (lsPost p)).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne
  · rw [e, integral_toReal hm.aemeasurable hlt]
    have h := ENNReal.toReal_mono h4 hle
    rw [ENNReal.toReal_mul] at h
    simpa using h
  · filter_upwards [hlt] with p hp
    by_cases hn : ‖p.1.1 - p.1.2‖ = 0
    · exact Or.inl hn
    · refine Or.inr fun ht => ?_
      have hpos : 0 < ‖p.1.1 - p.1.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at hp
      exact lt_irrefl _ hp

/-! ### The main steps -/

/-- The steps 3, 5 and 6 with free numbers `c`, `u` in place of the Cauchy-Schwarz inequality. -/
private lemma ls_core {C₀ c u : ℝ} {g F ψ ζ : Vec3 → ℝ} (hL : LsLip C₀) (hgm : Measurable g) (hFm : Measurable F)
    (hψm : Measurable ψ) (hζm : Measurable ζ) (hg : ∀ v, 0 ≤ g v) (hF : ∀ v, 0 < F v)
    (hFF : ∀ p : (Vec3 × Vec3) × Sphere2,
      F (lsPost p).1 * F (lsPost p).2 = Real.exp (lsDd ψ p.1 (lsPost p)) * (F p.1.1 * F p.1.2))
    (hd : ∀ p : (Vec3 × Vec3) × Sphere2, |lsDd ψ p.1 (lsPost p)| ≤ 1 / 2)
    (hfin : prodψ ψ g ≠ ⊤) (iN : Integrable (lsT (lsN g F ζ)) collMeasure)
    (iX : Integrable (lsT (lsH g g (lsSq ζ))) collMeasure) (iY : Integrable (lsT (lsY g F ψ ζ)) collMeasure)
    (hc : 0 < c) (hu : 0 < u) (hcu : 4 * c * u = 1) :
    2 * |∫ p, lsT (lsN g F ζ) p ∂collMeasure| ≤ 4 * (c * (prodψ ψ g).toReal) +
      2 * (u * ∫ p, lsT (lsH g g (lsSq ζ)) p ∂collMeasure) + 2 * (C₀ * ∫ p, lsT (lsY g F ψ ζ) p ∂collMeasure) := by
  obtain ⟨iN', eN⟩ := ls_exch (ls_meas_N hgm hFm hζm) iN
  obtain ⟨iX', eX⟩ := ls_exch (ls_meas_H hgm hgm (ls_meas_Sq hζm)) iX
  obtain ⟨iY', eY⟩ := ls_exch (ls_meas_Y hgm hFm hψm hζm) iY
  obtain ⟨iW, eW, aW⟩ := ls_prod hgm hg hψm hfin
  have hb : ∀ᵐ p ∂collMeasure, |lsT (lsN g F ζ) p + lsT (fun x y => lsN g F ζ y x) p| ≤
      c * lsT (lsW ψ g) p + u * (lsT (lsH g g (lsSq ζ)) p + lsT (fun x y => lsH g g (lsSq ζ) y x) p) +
        C₀ * (lsT (lsY g F ψ ζ) p + lsT (fun x y => lsY g F ψ ζ y x) p) := by
    filter_upwards [aW] with p hp
    rcases hp with hp | hp
    · simp only [lsT, hp, zero_mul, mul_zero, add_zero, abs_zero, le_refl]
    · have h1 := ls_point (D := lsDd ζ p.1 (lsPost p)) hL (mul_nonneg (hg p.1.1) (hg p.1.2))
        (mul_nonneg (hg (lsPost p).1) (hg (lsPost p).2)) (mul_pos (hF p.1.1) (hF p.1.2)) (hFF p) (hd p) hc hu hcu hp
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (p.1.1 - p.1.2))
      have sζ := ls_D_neg ζ p.1 (lsPost p)
      have sψ := ls_D_neg ψ p.1 (lsPost p)
      have el : lsT (lsN g F ζ) p + lsT (fun x y => lsN g F ζ y x) p =
          ‖p.1.1 - p.1.2‖ * -(((g (lsPost p).1 * g (lsPost p).2 - F (lsPost p).1 * F (lsPost p).2) -
            (g p.1.1 * g p.1.2 - F p.1.1 * F p.1.2)) * lsDd ζ p.1 (lsPost p)) := by
        simp only [lsT, lsN, sζ]
        ring
      rw [el, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg (p.1.1 - p.1.2))]
      refine h2.trans (le_of_eq ?_)
      simp only [lsT, lsW, lsS, lsH, lsSq, lsY, sζ, sψ, abs_neg]
      ring
  have h := ls_sum iW iX iX' iY iY' hb
  have k : (∫ p, (lsT (lsN g F ζ) p + lsT (fun x y => lsN g F ζ y x) p) ∂collMeasure) =
      (∫ p, lsT (lsN g F ζ) p ∂collMeasure) + ∫ p, lsT (fun x y => lsN g F ζ y x) p ∂collMeasure :=
    integral_add iN iN'
  rw [k, eN, eX, eY, ← two_mul (∫ p, lsT (lsN g F ζ) p ∂collMeasure), abs_mul, abs_two] at h
  have h5 := mul_le_mul_of_nonneg_left eW hc.le
  linarith only [h, h5]

/-- Step 2: the swap of the particles. -/
private lemma ls_N {g F ζ : Vec3 → ℝ} (hgm : Measurable g) (hFm : Measurable F) (hζm : Measurable ζ)
    (i1 : Integrable (lsT (lsH F (fun v => g v - F v) (lsDd ζ))) collMeasure)
    (i2 : Integrable (lsT (lsH (fun v => g v - F v) (fun v => g v - F v) (lsDd ζ))) collMeasure) :
    Integrable (lsT (lsN g F ζ)) collMeasure ∧ (∫ p, lsT (lsN g F ζ) p ∂collMeasure) =
      2 * (∫ p, lsT (lsH F (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure) +
        ∫ p, lsT (lsH (fun v => g v - F v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure := by
  have hGm : Measurable fun v => g v - F v := hgm.sub hFm
  obtain ⟨i3, e3⟩ := ls_swap (H := lsH F (fun v => g v - F v) (lsDd ζ)) (ls_meas_H hFm hGm (ls_meas_D hζm)) i1
  have h := ls_add3 i1 i3 i2
  have e : lsT (lsN g F ζ) = fun p => lsT (lsH F (fun v => g v - F v) (lsDd ζ)) p +
      lsT (fun x y => lsH F (fun v => g v - F v) (lsDd ζ) x.swap y.swap) p +
      lsT (lsH (fun v => g v - F v) (fun v => g v - F v) (lsDd ζ)) p := by
    funext p
    simp only [lsT, lsN, lsH, ls_D_swap, Prod.fst_swap, Prod.snd_swap]
    ring
  refine ⟨?_, ?_⟩
  · rw [e]
    exact h.1
  · have h2 := h.2
    rw [e]
    refine h2.trans ?_
    linarith only [e3]

/-- Step 6: the bound by `F |G_*| + F_* |G| + |G| |G_*|`. -/
private lemma ls_Y {g F ψ ζ : Vec3 → ℝ} (hgm : Measurable g) (hFm : Measurable F) (hψm : Measurable ψ)
    (hζm : Measurable ζ) (hF : ∀ v, 0 < F v)
    (i1 : Integrable (lsT (lsH F (fun v => |g v - F v|) (lsQ ψ ζ))) collMeasure)
    (i2 : Integrable (lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsQ ψ ζ))) collMeasure) :
    Integrable (lsT (lsY g F ψ ζ)) collMeasure ∧ (∫ p, lsT (lsY g F ψ ζ) p ∂collMeasure) ≤
      2 * (∫ p, lsT (lsH F (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure) +
        ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure := by
  have hGm : Measurable fun v => g v - F v := hgm.sub hFm
  have hGa : Measurable fun v => |g v - F v| := ls_abs hGm
  obtain ⟨i3, e3⟩ := ls_swap (H := lsH F (fun v => |g v - F v|) (lsQ ψ ζ))
    (ls_meas_H hFm hGa (ls_meas_Q hψm hζm)) i1
  have h := ls_add3 i1 i3 i2
  have hb : ∀ p, lsT (lsY g F ψ ζ) p ≤ lsT (lsH F (fun v => |g v - F v|) (lsQ ψ ζ)) p +
      lsT (fun x y => lsH F (fun v => |g v - F v|) (lsQ ψ ζ) x.swap y.swap) p +
      lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsQ ψ ζ)) p := by
    intro p
    have h1 := ls_tri (a := g p.1.1) (b := g p.1.2) (hF p.1.1) (hF p.1.2)
    have hq : 0 ≤ |lsDd ψ p.1 (lsPost p)| * |lsDd ζ p.1 (lsPost p)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hq) (norm_nonneg (p.1.1 - p.1.2))
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
    · simp only [lsT, lsY]
    · simp only [lsT, lsH, lsQ, ls_D_swap, Prod.fst_swap, Prod.snd_swap]
      ring
  have h0 : ∀ p, 0 ≤ lsT (lsY g F ψ ζ) p := fun p =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have iY : Integrable (lsT (lsY g F ψ ζ)) collMeasure := by
    refine Integrable.mono' h.1 (ls_meas_T (ls_meas_Y hgm hFm hψm hζm)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 p)]
    exact hb p
  refine ⟨iY, ?_⟩
  have h3 := (integral_mono iY h.1 hb).trans_eq h.2
  linarith only [h3, e3]

/-! ### The moments -/

private lemma ls_mom_sub {a b : Vec3 → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable fun v => ang v * |a v|) (ib : Integrable fun v => ang v * |b v|) :
    Integrable fun v => ang v * |a v - b v| := by
  refine Integrable.mono' (ia.add ib) (lb_ang_meas.mul (ls_abs (ha.sub hb))).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  show ‖ang v * |a v - b v|‖ ≤ ang v * |a v| + ang v * |b v|
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (lb_ang_nonneg v)
  have h := abs_add_le (a v) (-b v)
  rwa [abs_neg, ← sub_eq_add_neg] at h

private lemma ls_mom_g {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) :
    Integrable fun v => ang v * |g v| := by
  obtain ⟨hgm, hg0, hgi⟩ := lb_velfin hc.fin
  have hm : Measurable fun v => ang v * g v := lb_ang_meas.mul hgm
  have h0 : ∀ v, 0 ≤ ang v * g v := fun v => mul_nonneg (lb_ang_nonneg v) (hg0 v)
  have hS : MeasurableSet {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} :=
    measurableSet_le measurable_const (measurable_id.sub_const _).norm
  have h1 : Integrable (fun v => ang v * g v)
      (volume.restrict {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖}) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun v => ang v * g v) (Eventually.of_forall h0)]
    exact hc.tail.trans_lt ENNReal.ofReal_lt_top
  have h2 : Integrable (fun v => ang v * g v)
      (volume.restrict {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖}ᶜ) := by
    refine Integrable.mono' (hgi.const_mul (3 * Ct * R)).integrableOn hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hS.compl).2 (Eventually.of_forall fun v hv => ?_)
    show ‖ang v * g v‖ ≤ 3 * Ct * R * g v
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
    refine mul_le_mul_of_nonneg_right (lb_ang_ball hc ?_) (hg0 v)
    have h3 : ‖v - bulkCenter g‖ < 1 / 2 * R * bulkRadius g := not_le.1 hv
    have hR := hc.one_le_R
    have hCt := hc.two_le
    have h4 : 0 ≤ R * bulkRadius g :=
      mul_nonneg (by linarith only [hR]) (le_trans (inv_nonneg.2 (by linarith only [hCt])) hc.rad_lo)
    show v ∈ Metric.closedBall (bulkCenter g) (R * bulkRadius g)
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith only [h3, h4]
  have h5 := IntegrableOn.union h1 h2
  rw [union_compl_self, integrableOn_univ] at h5
  refine h5.congr (Eventually.of_forall fun v => ?_)
  show ang v * g v = ang v * |g v|
  rw [abs_of_nonneg (hg0 v)]

/-- `⟨v⟩ e^{-|v - V|²/(2ϑ)}` is bounded by a Gaussian. -/
private lemma ls_gauss {ϑ : ℝ} (hϑ : 0 < ϑ) (V v : Vec3) :
    ang v * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) ≤
      (2 + 8 * ϑ) * Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))) := by
  have hj : 0 < ϑ⁻¹ := inv_pos.2 hϑ
  have hn : ‖v‖ ^ 2 ≤ 2 * ‖v - V‖ ^ 2 + 2 * ‖V‖ ^ 2 := by
    have h1 := norm_add_le (v - V) V
    rw [sub_add_cancel] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
    have h3 := sq_nonneg (‖v - V‖ - ‖V‖)
    linarith only [h2, h3]
  obtain ⟨y, hy⟩ : ∃ y, y = ‖v‖ ^ 2 * ϑ⁻¹ / 8 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy1 : 8 * ϑ * y = ‖v‖ ^ 2 := by
    calc 8 * ϑ * y = ‖v‖ ^ 2 * (ϑ⁻¹ * ϑ) := by rw [hy]; ring
      _ = ‖v‖ ^ 2 := by rw [inv_mul_cancel₀ hϑ.ne', mul_one]
  have key1 : Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) ≤
      Real.exp (-y) * (Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have t := mul_le_mul_of_nonneg_left hn hj.le
    have e1 : -(‖v - V‖ ^ 2) / (2 * ϑ) = -(ϑ⁻¹ * ‖v - V‖ ^ 2) / 2 := by ring
    have e2 : ‖V‖ ^ 2 / (2 * ϑ) = ϑ⁻¹ * ‖V‖ ^ 2 / 2 := by ring
    have e3 : -(‖v‖ ^ 2) / (2 * (4 * ϑ)) = -(ϑ⁻¹ * ‖v‖ ^ 2) / 8 := by ring
    rw [e1, e2, e3, hy]
    linarith only [t]
  have key2 : ang v * Real.exp (-y) ≤ 2 + 8 * ϑ := by
    have h1 := lb_ang_le v
    have h2 : 1 + ‖v‖ ≤ 2 + ‖v‖ ^ 2 := by nlinarith only [sq_nonneg (2 * ‖v‖ - 1)]
    have h3 := Real.add_one_le_exp y
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 + 8 * ϑ by linarith only [hϑ])
    have h5 : ang v ≤ (2 + 8 * ϑ) * Real.exp y := by linarith only [h1, h2, h4, hy1, hy0, hϑ]
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-y)).le
    have h7 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ang v * Real.exp (-y) ≤ (2 + 8 * ϑ) * Real.exp y * Real.exp (-y) := h6
      _ = 2 + 8 * ϑ := by rw [mul_assoc, h7, mul_one]
  have hE : 0 ≤ Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc ang v * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ))
      ≤ ang v * (Real.exp (-y) * (Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))))) :=
        mul_le_mul_of_nonneg_left key1 (lb_ang_nonneg v)
    _ = ang v * Real.exp (-y) * (Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ)))) :=
        (mul_assoc _ _ _).symm
    _ ≤ (2 + 8 * ϑ) * (Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ)))) :=
        mul_le_mul_of_nonneg_right key2 hE
    _ = (2 + 8 * ϑ) * Real.exp (‖V‖ ^ 2 / (2 * ϑ)) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))) :=
        (mul_assoc _ _ _).symm

private lemma ls_par {Cb a ϑ : ℝ} {V : Vec3} (hCb : 1 ≤ Cb) (h : LbPar Cb a V ϑ) : 0 < a ∧ 0 < ϑ := by
  have h1 : 0 < Cb⁻¹ := inv_pos.2 (by linarith only [hCb])
  exact ⟨lt_of_lt_of_le h1 h.a_lo, lt_of_lt_of_le h1 h.t_lo⟩

private lemma ls_mom_max {Cb a ϑ : ℝ} {V : Vec3} (hCb : 1 ≤ Cb) (h : LbPar Cb a V ϑ) :
    Integrable fun v => ang v * |maxwellian a V ϑ v| := by
  obtain ⟨L, _, hL⟩ := lb_max hCb
  obtain ⟨hm, hb⟩ := hL a V ϑ h
  obtain ⟨ha, hϑ⟩ := ls_par hCb h
  have hϑ4 : 0 < 4 * ϑ := by linarith only [hϑ]
  have hi := gauss_int hϑ4
  obtain ⟨c₁, h1⟩ : ∃ x, x = (2 * Real.pi * ϑ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ x, x = (2 * Real.pi * (4 * ϑ)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hc1 : 0 < c₁ := by
    rw [h1]
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hϑ) _
  have hc2 : 0 < c₂ := by
    rw [h2]
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hϑ4) _
  obtain ⟨E, hE⟩ : ∃ x, x = (2 + 8 * ϑ) * Real.exp (‖V‖ ^ 2 / (2 * ϑ)) := ⟨_, rfl⟩
  refine Integrable.mono' (hi.const_mul (a * c₁ * E * c₂⁻¹)) (lb_ang_meas.mul (ls_abs hm)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  show ‖ang v * |maxwellian a V ϑ v|‖ ≤ a * c₁ * E * c₂⁻¹ * maxwellian 1 0 (4 * ϑ) v
  have hp := (hb v).1
  have e1 : maxwellian a V ϑ v = a * c₁ * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) := by rw [lb_max_eq, h1]
  have e2 : maxwellian 1 0 (4 * ϑ) v = c₂ * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))) := by
    rw [lb_max_eq, h2, sub_zero, one_mul]
  rw [Real.norm_eq_abs, abs_of_pos hp, abs_of_nonneg (mul_nonneg (lb_ang_nonneg v) hp.le), e1, e2]
  have key := ls_gauss hϑ V v
  rw [← hE] at key
  have h3 := mul_le_mul_of_nonneg_left key (mul_pos ha hc1).le
  calc ang v * (a * c₁ * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)))
      = a * c₁ * (ang v * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ))) := mul_left_comm _ _ _
    _ ≤ a * c₁ * (E * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ)))) := h3
    _ = a * c₁ * E * (c₂⁻¹ * c₂) * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ))) := by
        rw [inv_mul_cancel₀ hc2.ne', mul_one, mul_assoc (a * c₁)]
    _ = a * c₁ * E * c₂⁻¹ * (c₂ * Real.exp (-(‖v‖ ^ 2) / (2 * (4 * ϑ)))) := by
        simp only [mul_assoc]

private lemma ls_mom_F {M F ψ : Vec3 → ℝ} (hFm : Measurable F) (hF : ∀ v, F v = M v * Real.exp (ψ v))
    (hψ : ∀ v, |ψ v| ≤ 1) (iM : Integrable fun v => ang v * |M v|) : Integrable fun v => ang v * |F v| := by
  refine Integrable.mono' (iM.const_mul (Real.exp 1)) (lb_ang_meas.mul (ls_abs hFm)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  show ‖ang v * |F v|‖ ≤ Real.exp 1 * (ang v * |M v|)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)), hF v, abs_mul,
    abs_of_pos (Real.exp_pos (ψ v))]
  have h1 : Real.exp (ψ v) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans (hψ v))
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (lb_ang_nonneg v) (abs_nonneg (M v)))
  linarith only [h2]

/-! ### The split for general functions -/

set_option maxHeartbeats 1000000 in
private lemma ls_final {C₀ Z : ℝ} {g F M ψ ζ : Vec3 → ℝ} (hC0 : 1 ≤ C₀) (hL : LsLip C₀) (hgm : Measurable g)
    (hFm : Measurable F) (hMm : Measurable M) (hψm : Measurable ψ) (hζm : Measurable ζ) (hg : ∀ v, 0 ≤ g v)
    (hF : ∀ v, 0 < F v)
    (hFF : ∀ p : (Vec3 × Vec3) × Sphere2,
      F (lsPost p).1 * F (lsPost p).2 = Real.exp (lsDd ψ p.1 (lsPost p)) * (F p.1.1 * F p.1.2))
    (hd : ∀ p : (Vec3 × Vec3) × Sphere2, |lsDd ψ p.1 (lsPost p)| ≤ 1 / 2)
    (hZ0 : 0 ≤ Z) (hZ : ∀ x y, |lsDd ζ x y| ≤ Z) (hfin : prodψ ψ g ≠ ⊤)
    (ig : Integrable fun v => ang v * |g v|) (iF : Integrable fun v => ang v * |F v|)
    (iM : Integrable fun v => ang v * |M v|) :
    |lbI M (fun v => g v - F v) (lbD ζ)| ≤
      Real.sqrt (prodψ ψ g).toReal * Real.sqrt (lbI g g fun p => lbD ζ p ^ 2) +
      C₀ * lbI F (fun v => |g v - F v|) (fun p => |lbD ψ p| * |lbD ζ p|) +
      C₀ * lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD ψ p| * |lbD ζ p|) +
      lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) +
      lbI (fun v => |F v - M v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) := by
  have iG := ls_mom_sub hgm hFm ig iF
  have iE := ls_mom_sub hFm hMm iF iM
  have hGm : Measurable fun v => g v - F v := hgm.sub hFm
  have hEm : Measurable fun v => F v - M v := hFm.sub hMm
  have hGa : Measurable fun v => |g v - F v| := ls_abs hGm
  have iGa : Integrable fun v => ang v * |(|g v - F v|)| := by simpa only [abs_abs] using iG
  have hDm := ls_meas_D hζm
  have hQb : ∀ p : (Vec3 × Vec3) × Sphere2, |lsQ ψ ζ p.1 (lsPost p)| ≤ Z := by
    intro p
    have h1 := hd p
    have h2 := hZ p.1 (lsPost p)
    show |(|lsDd ψ p.1 (lsPost p)| * |lsDd ζ p.1 (lsPost p)|)| ≤ Z
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h3, hZ0]
  have hSb : ∀ p : (Vec3 × Vec3) × Sphere2, |lsSq ζ p.1 (lsPost p)| ≤ Z ^ 2 := by
    intro p
    show |lsDd ζ p.1 (lsPost p) ^ 2| ≤ Z ^ 2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hZ _ _) 2
  have hDb : ∀ p : (Vec3 × Vec3) × Sphere2, |lsDd ζ p.1 (lsPost p)| ≤ Z := fun p => hZ _ _
  have iFG := ls_int hZ0 hFm hGm hDm hDb iF iG
  have iGG := ls_int hZ0 hGm hGm hDm hDb iG iG
  have iEG := ls_int hZ0 hEm hGm hDm hDb iE iG
  have iX := ls_int (sq_nonneg Z) hgm hgm (ls_meas_Sq hζm) hSb ig ig
  have iK1 := ls_int hZ0 hFm hGa (ls_meas_Q hψm hζm) hQb iF iGa
  have iK2 := ls_int hZ0 hGa hGa (ls_meas_Q hψm hζm) hQb iGa iGa
  obtain ⟨iN, eN⟩ := ls_N hgm hFm hζm iFG iGG
  obtain ⟨iY, eY⟩ := ls_Y hgm hFm hψm hζm hF iK1 iK2
  have hs : ∀ p, lbD ζ p ^ 2 = lsSq ζ p.1 (lsPost p) := fun p => by rw [ls_D]; rfl
  have hq : ∀ p, |lbD ψ p| * |lbD ζ p| = lsQ ψ ζ p.1 (lsPost p) := fun p => by rw [ls_D ψ, ls_D ζ]; rfl
  have ha : ∀ p, |lbD ζ p| = lsAb ζ p.1 (lsPost p) := fun p => by rw [ls_D]; rfl
  have a0 : lbI M (fun v => g v - F v) (lbD ζ) = ∫ p, lsT (lsH M (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure :=
    ls_I _ _ (ls_D ζ)
  have a1 : (lbI g g fun p => lbD ζ p ^ 2) = ∫ p, lsT (lsH g g (lsSq ζ)) p ∂collMeasure := ls_I _ _ hs
  have a2 : lbI F (fun v => |g v - F v|) (fun p => |lbD ψ p| * |lbD ζ p|) =
      ∫ p, lsT (lsH F (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure := ls_I _ _ hq
  have a3 : lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD ψ p| * |lbD ζ p|) =
      ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure := ls_I _ _ hq
  have a4 : lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) =
      ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure := ls_I _ _ ha
  have a5 : lbI (fun v => |F v - M v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) =
      ∫ p, lsT (lsH (fun v => |F v - M v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure := ls_I _ _ ha
  have eM : (∫ p, lsT (lsH M (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure) =
      (∫ p, lsT (lsH F (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure) -
        ∫ p, lsT (lsH (fun v => F v - M v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure := by
    rw [← integral_sub iFG iEG]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [lsT, lsH]
    ring
  have b1 : |∫ p, lsT (lsH (fun v => g v - F v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure| ≤
      ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure := ls_abs_I _ _ ζ
  have b2 : |∫ p, lsT (lsH (fun v => F v - M v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure| ≤
      ∫ p, lsT (lsH (fun v => |F v - M v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure := ls_abs_I _ _ ζ
  have n3 := ls_nonneg (a := fun v => |g v - F v|) (b := fun v => |g v - F v|) (K := lsQ ψ ζ)
    (fun v => abs_nonneg _) (fun v => abs_nonneg _) (fun x y => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have n4 := ls_nonneg (a := fun v => |g v - F v|) (b := fun v => |g v - F v|) (K := lsAb ζ)
    (fun v => abs_nonneg _) (fun v => abs_nonneg _) (fun x y => abs_nonneg _)
  have n1 := ls_nonneg (a := g) (b := g) (K := lsSq ζ) hg hg (fun x y => sq_nonneg _)
  have core := fun (c u : ℝ) (hc : 0 < c) (hu : 0 < u) (hcu : 4 * c * u = 1) =>
    ls_core hL hgm hFm hψm hζm hg hF hFF hd hfin iN iX iY hc hu hcu
  rw [a0, a1, a2, a3, a4, a5]
  obtain ⟨JM, hJM⟩ : ∃ x, x = ∫ p, lsT (lsH M (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ x, x = ∫ p, lsT (lsH F (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ x, x = ∫ p, lsT (lsH (fun v => g v - F v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure :=
    ⟨_, rfl⟩
  obtain ⟨JD, hJD⟩ : ∃ x, x = ∫ p, lsT (lsH (fun v => F v - M v) (fun v => g v - F v) (lsDd ζ)) p ∂collMeasure :=
    ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ x, x = ∫ p, lsT (lsN g F ζ) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ x, x = ∫ p, lsT (lsH g g (lsSq ζ)) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x, x = ∫ p, lsT (lsY g F ψ ζ) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ x, x = ∫ p, lsT (lsH F (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ x, x = ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsQ ψ ζ)) p ∂collMeasure :=
    ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ x, x = ∫ p, lsT (lsH (fun v => |g v - F v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure :=
    ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ x, x = ∫ p, lsT (lsH (fun v => |F v - M v|) (fun v => |g v - F v|) (lsAb ζ)) p ∂collMeasure :=
    ⟨_, rfl⟩
  rw [← hJM, ← hX, ← hK1, ← hK2, ← hK3, ← hK4]
  rw [← hJM, ← hJ1, ← hJD] at eM
  rw [← hI, ← hJ1, ← hJ2] at eN
  rw [← hY, ← hK1, ← hK2] at eY
  rw [← hJ2, ← hK3] at b1
  rw [← hJD, ← hK4] at b2
  rw [← hK2] at n3
  rw [← hK3] at n4
  rw [← hX] at n1
  rw [← hI, ← hX, ← hY] at core
  have h1 : |JM| ≤ 1 / 2 * |I| + 1 / 2 * |J2| + |JD| := by
    have e : JM = 1 / 2 * I - 1 / 2 * J2 - JD := by linarith only [eM, eN]
    rw [abs_le]
    have i1 := abs_le.1 (le_refl |I|)
    have i2 := abs_le.1 (le_refl |J2|)
    have i3 := abs_le.1 (le_refl |JD|)
    constructor
    · linarith only [e, i1.1, i2.2, i3.2]
    · linarith only [e, i1.2, i2.1, i3.1]
  have h2 := mul_le_mul_of_nonneg_left eY (show 0 ≤ C₀ by linarith only [hC0])
  have h3 : 0 ≤ C₀ * K2 := mul_nonneg (by linarith only [hC0]) n3
  have h4 : |JM| ≤ Real.sqrt (prodψ ψ g).toReal * Real.sqrt X + (C₀ * K1 + C₀ * K2 + K3 + K4) := by
    refine ls_opt ENNReal.toReal_nonneg n1 fun c u hc hu hcu => ?_
    have h5 := core c u hc hu hcu
    linarith only [h5, h1, h2, h3, b1, b2, n4]
  linarith only [h4]

/-- A bounded test function. -/
private lemma ls_zeta {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {Cz : ℝ} {k : ℕ}
    {ζ : Vec3 → ℝ} (h0 : ∀ v ∉ ballB R g, ζ v = 0) (h1 : ∀ v, |ζ v| ≤ Cz * ang v ^ k) :
    ∃ Z ≥ (0 : ℝ), ∀ x y, |lsDd ζ x y| ≤ Z := by
  have hR := hc.one_le_R
  have hCt := hc.two_le
  have hS : 0 ≤ 3 * Ct * R := mul_nonneg (by linarith only [hCt]) (by linarith only [hR])
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |Cz| * (3 * Ct * R) ^ k := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact mul_nonneg (abs_nonneg _) (pow_nonneg hS _)
  have hb : ∀ v, |ζ v| ≤ Z := by
    intro v
    by_cases hv : v ∈ ballB R g
    · have h2 := pow_le_pow_left₀ (lb_ang_nonneg v) (lb_ang_ball hc hv) k
      rw [hZ]
      calc |ζ v| ≤ Cz * ang v ^ k := h1 v
        _ ≤ |Cz| * ang v ^ k := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (lb_ang_nonneg v) _)
        _ ≤ |Cz| * (3 * Ct * R) ^ k := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · rw [h0 v hv, abs_zero]
      exact hZ0
  refine ⟨4 * Z, by linarith only [hZ0], fun x y => ?_⟩
  have i1 := abs_le.1 (hb y.1)
  have i2 := abs_le.1 (hb y.2)
  have i3 := abs_le.1 (hb x.1)
  have i4 := abs_le.1 (hb x.2)
  show |ζ y.1 + ζ y.2 - ζ x.1 - ζ x.2| ≤ 4 * Z
  rw [abs_le]
  constructor
  · linarith only [i1.1, i2.1, i3.2, i4.2]
  · linarith only [i1.2, i2.2, i3.1, i4.1]

/-- `F' F'_* = e^δ F F_*`. -/
private lemma ls_FF {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (V : Vec3) (P : Loc) (p : (Vec3 × Vec3) × Sphere2) :
    P.locGas a V ϑ (lsPost p).1 * P.locGas a V ϑ (lsPost p).2 =
      Real.exp (lsDd P.ψ p.1 (lsPost p)) * (P.locGas a V ϑ p.1.1 * P.locGas a V ϑ p.1.2) := by
  have h := ls_max_post ha hϑ V p
  have e : Real.exp (P.ψ (lsPost p).1) * Real.exp (P.ψ (lsPost p).2) =
      Real.exp (lsDd P.ψ p.1 (lsPost p)) * (Real.exp (P.ψ p.1.1) * Real.exp (P.ψ p.1.2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold lsDd
    ring
  simp only [Loc.locGas]
  linear_combination (Real.exp (P.ψ (lsPost p).1) * Real.exp (P.ψ (lsPost p).2)) * h +
    (maxwellian a V ϑ p.1.1 * maxwellian a V ϑ p.1.2) * e

/-- (3.7), the Cauchy-Schwarz inequality with the weight `Λ`, and `logMean_lipschitz`. -/
theorem lb_split {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → ∀ (Cz : ℝ) (k : ℕ) (ζ : Vec3 → ℝ), Measurable ζ → (∀ v ∉ ballB R g, ζ v = 0) → (∀ v, |ζ v| ≤ Cz * ang v ^ k) →
        |lbI (maxwellian a V ϑ) (lbG P g a V ϑ) (lbD ζ)| ≤
          Real.sqrt (prodψ P.ψ g).toReal * Real.sqrt (lbI g g fun p => lbD ζ p ^ 2) +
          C * lbI (P.locGas a V ϑ) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) +
          C * lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) +
          lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) +
          lbI (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) := by
  obtain ⟨C₀, hC0, hL⟩ := logMean_lipschitz
  obtain ⟨L₁, _, hM⟩ := lb_max hCb
  obtain ⟨L₂, _, hG⟩ := lb_locGas hCb
  refine ⟨C₀, hC0, ?_⟩
  intro ε R t P g a V ϑ hc hp Cz k ζ hζm hζ0 hζb
  obtain ⟨hgm, hg0, _⟩ := lb_velfin hc.fin
  obtain ⟨hMm, _⟩ := hM a V ϑ hp
  obtain ⟨hFm, hF⟩ := hG P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨ha, hϑ⟩ := ls_par hCb hp
  obtain ⟨Z, hZ0, hZ⟩ := ls_zeta hc hζ0 hζb
  have iM := ls_mom_max hCb hp
  have iF : Integrable fun v => ang v * |P.locGas a V ϑ v| :=
    ls_mom_F (M := maxwellian a V ϑ) (ψ := P.ψ) hFm (fun v => rfl) hc.psi_one iM
  have hd : ∀ p : (Vec3 × Vec3) × Sphere2, |lsDd P.ψ p.1 (lsPost p)| ≤ 1 / 2 := by
    intro p
    rw [← ls_D]
    exact hc.diff_half p.1.1 p.1.2 p.2
  exact ls_final hC0 hL hgm hFm hMm hc.psi_meas hζm hg0 (fun v => (hF v).1) (ls_FF ha hϑ V P) hd hZ0 hZ hc.prod_fin
    (ls_mom_g hc) iF iM

end HilbertExpansion
