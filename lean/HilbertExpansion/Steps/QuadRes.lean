-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomDeriv

import Mathlib.Tactic

@[expose] public section

/-!
# The collision term of a function near equilibrium
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Real numbers -/

private lemma qr_exp_upper (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [h2] at h3
  linarith only [h3]

private lemma qr_exp_abs (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith only [h1, h])]
    exact qr_exp_upper x
  · have h2 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith only [h2])]
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith only [h])
    have h4 := mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 h)
    linarith only [h1, h4]

private lemma qr_exp_rem (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  have h2 := qr_exp_upper x
  have h3 := qr_exp_abs x
  rw [abs_of_nonneg (by linarith only [h1])]
  have h4 : x * (Real.exp x - 1) ≤ |x| * (|x| * Real.exp |x|) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg x))
  have h5 : |x| * (|x| * Real.exp |x|) = x ^ 2 * Real.exp |x| := by rw [← mul_assoc, abs_mul_abs_self]; ring
  rw [h5] at h4
  linarith only [h2, h4]

private lemma qr_three {p₁ p₂ p₃ Z : ℝ} (h1 : |p₁| ≤ Z) (h2 : |p₂| ≤ Z) (h3 : |p₃| ≤ Z) : |p₁ + p₂ - p₃| ≤ 3 * Z := by
  rw [abs_le] at *
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The integrand is of the first order. -/
private lemma qr_first {p₁ p₂ p₃ p₄ D P X : ℝ} (h1 : |p₁| ≤ P) (h2 : |p₂| ≤ P) (h3 : |p₃| ≤ P) (h4 : |p₄| ≤ P)
    (k1 : |p₁| ≤ X) (k2 : |p₂| ≤ X) (k3 : |p₃| ≤ X) (k4 : |p₄| ≤ X) (hD : |D| ≤ 4 * X) :
    |Real.exp (p₁ + p₂ - p₃) - Real.exp p₄ - D| ≤ 8 * Real.exp (3 * P) * X := by
  have hP : 0 ≤ P := (abs_nonneg _).trans h1
  have hX : 0 ≤ X := (abs_nonneg _).trans k1
  have a1 := qr_exp_abs (p₁ + p₂ - p₃)
  have a2 := qr_exp_abs p₄
  have b1 : Real.exp |p₁ + p₂ - p₃| ≤ Real.exp (3 * P) := Real.exp_le_exp.2 (qr_three h1 h2 h3)
  have b2 : Real.exp |p₄| ≤ Real.exp (3 * P) := Real.exp_le_exp.2 (by linarith only [h4, hP])
  have b3 : 1 ≤ Real.exp (3 * P) := Real.one_le_exp (by linarith only [hP])
  have c1 := a1.trans (mul_le_mul (qr_three k1 k2 k3) b1 (Real.exp_pos _).le (by linarith only [hX]))
  have c2 := a2.trans (mul_le_mul k4 b2 (Real.exp_pos _).le hX)
  have c3 := mul_le_mul_of_nonneg_right b3 hX
  rw [abs_le] at c1 c2 hD ⊢
  constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, hD.1, hD.2, c3]

/-- The integrand is of the second order where the cut-off is one. -/
private lemma qr_second {p₁ p₂ p₃ p₄ P X : ℝ} (h1 : |p₁| ≤ P) (h2 : |p₂| ≤ P) (h3 : |p₃| ≤ P) (h4 : |p₄| ≤ P)
    (k1 : |p₁| ≤ X) (k2 : |p₂| ≤ X) (k3 : |p₃| ≤ X) (k4 : |p₄| ≤ X) :
    |Real.exp (p₁ + p₂ - p₃) - Real.exp p₄ - (p₁ + p₂ - p₃ - p₄)| ≤ 10 * Real.exp (3 * P) * X ^ 2 := by
  have hP : 0 ≤ P := (abs_nonneg _).trans h1
  have a1 := qr_exp_rem (p₁ + p₂ - p₃)
  have a2 := qr_exp_rem p₄
  have b1 : Real.exp |p₁ + p₂ - p₃| ≤ Real.exp (3 * P) := Real.exp_le_exp.2 (qr_three h1 h2 h3)
  have b2 : Real.exp |p₄| ≤ Real.exp (3 * P) := Real.exp_le_exp.2 (by linarith only [h4, hP])
  have s1 : (p₁ + p₂ - p₃) ^ 2 ≤ 9 * X ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (qr_three k1 k2 k3) 2
    rw [sq_abs] at h
    linarith only [h]
  have s2 : p₄ ^ 2 ≤ X ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) k4 2
    rwa [sq_abs] at h
  have c1 := a1.trans (mul_le_mul s1 b1 (Real.exp_pos _).le (by positivity))
  have c2 := a2.trans (mul_le_mul s2 b2 (Real.exp_pos _).le (by positivity))
  rw [abs_le] at c1 c2 ⊢
  constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2]

/-- The tail outside of the cut-off has two powers of `ε` to spare. -/
private lemma qr_tail {b δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) {N : ℕ} (hN : 2 ≤ b * N) {r a : ℝ}
    (hr : δ * ε ^ (-b) / 2 < r) (ha : r ≤ a) : 1 ≤ (2 / δ) ^ N * ε ^ 2 * a ^ N := by
  have hp : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have h1 : (ε ^ b) ^ N ≤ ε ^ 2 := by
    rw [← Real.rpow_natCast (ε ^ b) N, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; exact hN)
  have h2 : 1 ≤ 2 / δ * ε ^ b * a := by
    rw [Real.rpow_neg hε.le] at hr
    have h3 : δ * (ε ^ b)⁻¹ / 2 * (2 / δ * ε ^ b) = 1 := by
      field_simp
    have h4 : 0 < 2 / δ * ε ^ b := mul_pos (div_pos two_pos hδ) hp
    have h5 := mul_le_mul_of_nonneg_right (hr.le.trans ha) h4.le
    rw [h3] at h5
    linarith only [h5]
  have ha0 : 0 ≤ a := by
    have : 0 < δ * ε ^ (-b) / 2 := div_pos (mul_pos hδ (Real.rpow_pos_of_pos hε _)) two_pos
    linarith only [this, hr, ha]
  have h6 : (1 : ℝ) ≤ (2 / δ * ε ^ b * a) ^ N := one_le_pow₀ h2
  rw [mul_pow, mul_pow] at h6
  have h7 : (2 / δ) ^ N * (ε ^ b) ^ N * a ^ N ≤ (2 / δ) ^ N * ε ^ 2 * a ^ N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg (div_pos two_pos hδ).le N)) (pow_nonneg ha0 N)
  exact h6.trans h7

/-! ### What the definitions say -/

private lemma qr_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
  | exact ang_sq v
  | (unfold ang; exact Real.sq_sqrt (by positivity))

private lemma qr_ang_nonneg (v : Vec3) : 0 ≤ ang v := by
  first
  | exact (ang_pos v).le
  | (unfold ang; exact Real.sqrt_nonneg _)

private lemma qr_ang_meas : Measurable (fun v : Vec3 => ang v) := by
  have h : Continuous (fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2)) := by fun_prop
  first
  | exact h.measurable
  | (unfold ang; exact h.measurable)

private lemma qr_vPost_cont (c : Vec3) : Continuous (fun p : Vec3 × Sphere2 => vPost c p.1 p.2.1) := by
  have h : Continuous (fun p : Vec3 × Sphere2 => (p.2.1 : Vec3)) := continuous_subtype_val.comp continuous_snd
  unfold vPost
  first
  | fun_prop
  | continuity

private lemma qr_wPost_cont (c : Vec3) : Continuous (fun p : Vec3 × Sphere2 => wPost c p.1 p.2.1) := by
  have h : Continuous (fun p : Vec3 × Sphere2 => (p.2.1 : Vec3)) := continuous_subtype_val.comp continuous_snd
  unfold wPost
  first
  | fun_prop
  | continuity

private lemma qr_para (v w s : Vec3) (hs : ‖s‖ = 1) :
    ‖(1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • s‖ ^ 2 + ‖(1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • s‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h1 := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • (v + w)) ((‖v - w‖ / 2) • s)
  have h2 := parallelogram_law_with_norm ℝ v w
  have e1 : ‖(1 / 2 : ℝ) • (v + w)‖ = 1 / 2 * ‖v + w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have e2 : ‖(‖v - w‖ / 2) • s‖ = ‖v - w‖ / 2 := by
    rw [norm_smul, hs, mul_one, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by norm_num))]
  rw [e1, e2] at h1
  linarith only [h1, h2]

/-- The conservation of the energy. -/
private lemma qr_energy (v w : Vec3) (σ : Sphere2) : ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  first
  | exact norm_sq_vPost_add_wPost v w σ
  | exact norm_sq_vPost_add_wPost v w σ.1 σ.2
  | exact qr_para v w σ.1 (mem_sphere_zero_iff_norm.1 σ.2)
  | (rw [← qr_para v w σ.1 (mem_sphere_zero_iff_norm.1 σ.2)]
     unfold vPost wPost
     congr 3 <;> module)
  | (have hs : ‖(σ.1 : Vec3)‖ = 1 := by simpa using σ.2
     rw [← qr_para v w σ.1 hs]
     unfold vPost wPost
     congr 3 <;> module)

private lemma qr_Q (g : Vec3 → ℝ) (v : Vec3) :
    Q g v = (∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) -
      g v * ∫ w : Vec3, ‖v - w‖ * g w := by
  first
  | rfl
  | (unfold Q Qplus nu; rfl)

private lemma qr_cd (φ : Vec3 → ℝ) (v w s : Vec3) :
    collDiff φ v w s = φ (vPost v w s) + φ (wPost v w s) - φ v - φ w := by
  first
  | rfl
  | (unfold collDiff; ring)

private lemma qr_linL (M φ : Vec3 → ℝ) (v : Vec3) :
    linL M φ v = -∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * M w * collDiff φ v w σ.1 ∂sphereProb := by
  first
  | rfl
  | (unfold linL; rfl)
  | (unfold linL
     congr 1
     refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun σ => ?_))
     simp only [qr_cd]
     ring)
  | (unfold linL
     rw [← integral_neg]
     refine integral_congr_ae (Eventually.of_forall fun w => ?_)
     simp only [← integral_neg]
     refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
     simp only [qr_cd]
     ring)
  | (unfold linL
     simp only [← integral_neg, ← integral_const_mul]
     refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun σ => ?_))
     simp only [qr_cd]
     ring)

private lemma qr_maxw_form (r θ : ℝ) : ∃ a b : ℝ, ∀ v : Vec3, maxwellian r 0 θ v = a * Real.exp (b * ‖v‖ ^ 2) := by
  refine ⟨maxwellian r 0 θ 0, -(1 / (2 * θ)), fun v => ?_⟩
  first
  | (unfold maxwellian
     simp only [sub_zero, norm_zero]
     rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
     congr 2
     ring)
  | (unfold maxwellian
     simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])

private lemma qr_fst {f : Vec3 → ℝ} : ∫ p : Vec3 × Sphere2, f p.1 ∂((volume : Measure Vec3).prod sphereProb) = ∫ w, f w := by
  rw [integral_fun_fst, probReal_univ, one_smul]

/-! ### Velocities and Gaussian moments -/

private lemma qr_one_le_ang (v : Vec3) : 1 ≤ ang v := by
  nlinarith only [qr_ang_sq v, qr_ang_nonneg v, sq_nonneg ‖v‖]

private lemma qr_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  nlinarith only [qr_ang_sq v, qr_ang_nonneg v, norm_nonneg v]

private lemma qr_ang_prod {c w v : Vec3} (h : ‖v‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2) : ang v ≤ ang c * ang w := by
  have h0 := mul_nonneg (qr_ang_nonneg c) (qr_ang_nonneg w)
  refine le_of_sq_le_sq ?_ h0
  rw [mul_pow, qr_ang_sq, qr_ang_sq, qr_ang_sq]
  nlinarith only [h, mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖w‖)]

private lemma qr_rel (c w : Vec3) : ‖c - w‖ ≤ 2 * (ang c * ang w) := by
  have h1 := norm_sub_le c w
  have h2 := qr_norm_le_ang c
  have h3 := qr_norm_le_ang w
  have h4 := le_mul_of_one_le_right (qr_ang_nonneg c) (qr_one_le_ang w)
  have h5 := le_mul_of_one_le_left (qr_ang_nonneg w) (qr_one_le_ang c)
  linarith only [h1, h2, h3, h4, h5]

private lemma qr_gauss_le {β : ℝ} (hβ : 0 < β) (n : ℕ) : ∃ A : ℝ, ∀ v : Vec3,
    ang v ^ n * Real.exp (-(β * ‖v‖ ^ 2)) ≤ A * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
  refine ⟨16 * (Real.exp β * ((n + 4).factorial / β ^ (n + 4))), fun v => ?_⟩
  have ha := qr_one_le_ang v
  have ha0 : 0 < ang v := by linarith only [ha]
  have hf : (0 : ℝ) < (n + 4).factorial := by exact_mod_cast Nat.factorial_pos _
  have hz : 0 ≤ β * ang v ^ 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hz (n + 4)
  have h2 : Real.exp (β * ang v ^ 2) * Real.exp (-(β * ‖v‖ ^ 2)) = Real.exp β := by
    rw [← Real.exp_add, qr_ang_sq]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(β * ‖v‖ ^ 2))).le
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ hf, mul_pow] at h3
  have h4 : (ang v ^ 2) ^ (n + 4) * Real.exp (-(β * ‖v‖ ^ 2)) ≤ Real.exp β * ((n + 4).factorial / β ^ (n + 4)) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hβ _)]
    linarith only [h3]
  have h5 : ang v ^ n * ang v ^ 4 ≤ (ang v ^ 2) ^ (n + 4) := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ ha (by omega)
  have h6 : (1 + ‖v‖) ^ 4 ≤ 16 * ang v ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) (show 1 + ‖v‖ ≤ 2 * ang v by linarith only [ha, qr_norm_le_ang v]) 4
    rw [mul_pow] at h
    linarith only [h]
  have hp : (0 : ℝ) < 1 + ‖v‖ := by positivity
  have h7 : (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hp.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖v‖) 4
  have he := (Real.exp_pos (-(β * ‖v‖ ^ 2))).le
  have hg : 0 ≤ ang v ^ n * Real.exp (-(β * ‖v‖ ^ 2)) := mul_nonneg (pow_nonneg ha0.le n) he
  rw [h7, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 4)]
  calc ang v ^ n * Real.exp (-(β * ‖v‖ ^ 2)) * (1 + ‖v‖) ^ 4
      ≤ ang v ^ n * Real.exp (-(β * ‖v‖ ^ 2)) * (16 * ang v ^ 4) := mul_le_mul_of_nonneg_left h6 hg
    _ = 16 * (ang v ^ n * ang v ^ 4 * Real.exp (-(β * ‖v‖ ^ 2))) := by ring
    _ ≤ 16 * ((ang v ^ 2) ^ (n + 4) * Real.exp (-(β * ‖v‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 he) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by norm_num)

private lemma qr_moment {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Integrable (fun v : Vec3 => ang v ^ n * Real.exp (-(β * ‖v‖ ^ 2))) := by
  obtain ⟨A, hA⟩ := qr_gauss_le hβ n
  have h3 : (Module.finrank ℝ Vec3 : ℝ) < 4 := by
    have h : Module.finrank ℝ Vec3 = 3 := by
      first
      | exact finrank_euclideanSpace_fin
      | simp
    rw [h]
    norm_num
  have hi : Integrable (fun v : Vec3 => (1 + ‖v‖) ^ (-(4 : ℝ))) := integrable_one_add_norm h3
  have hc : Continuous (fun v : Vec3 => Real.exp (-(β * ‖v‖ ^ 2))) := by fun_prop
  refine (hi.const_mul A).mono' ((qr_ang_meas.pow_const n).mul hc.measurable).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (qr_ang_nonneg v) n) (Real.exp_pos _).le)]
  exact hA v

/-! ### The integral over the partner and the direction -/

private lemma qr_int {M ψ ψ₀ : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v) (hψ : Measurable ψ) (hψ₀ : Measurable ψ₀)
    {c : Vec3} (hE : ∀ (w : Vec3) (σ : Sphere2), M (vPost c w σ.1) * M (wPost c w σ.1) = M c * M w)
    {P : ℝ} (hP : ∀ v, |ψ v| ≤ P) {Y H : Vec3 → ℝ} (i1 : Integrable fun w => ‖c - w‖ * M w)
    (i2 : Integrable fun w => ‖c - w‖ * M w * Y w) (i3 : Integrable H)
    (hY : ∀ (w : Vec3) (σ : Sphere2), |collDiff ψ₀ c w σ.1| ≤ Y w)
    (hH : ∀ (w : Vec3) (σ : Sphere2), ‖c - w‖ * M w *
      |Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1) - ψ c) - Real.exp (ψ w) - collDiff ψ₀ c w σ.1| ≤ H w) :
    |Q (fun v => M v * Real.exp (ψ v)) c + M c * Real.exp (ψ c) * linL M ψ₀ c| ≤ M c * Real.exp (ψ c) * ∫ w, H w := by
  have mv : Measurable (fun p : Vec3 × Sphere2 => vPost c p.1 p.2.1) := (qr_vPost_cont c).measurable
  have mw : Measurable (fun p : Vec3 × Sphere2 => wPost c p.1 p.2.1) := (qr_wPost_cont c).measurable
  have mk : Measurable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * M p.1) :=
    (measurable_const.sub measurable_fst).norm.mul (hM.comp measurable_fst)
  have mcd : Measurable (fun p : Vec3 × Sphere2 => collDiff ψ₀ c p.1 p.2.1) := by
    have e : (fun p : Vec3 × Sphere2 => collDiff ψ₀ c p.1 p.2.1) =
        fun p => ψ₀ (vPost c p.1 p.2.1) + ψ₀ (wPost c p.1 p.2.1) - ψ₀ c - ψ₀ p.1 := funext fun p => qr_cd _ _ _ _
    rw [e]
    exact (((hψ₀.comp mv).add (hψ₀.comp mw)).sub_const _).sub (hψ₀.comp measurable_fst)
  have k0 : ∀ w, 0 ≤ ‖c - w‖ * M w := fun w => mul_nonneg (norm_nonneg _) (hM0 w).le
  have j1 := i1.comp_fst (sphereProb : Measure Sphere2)
  have j2 := i2.comp_fst (sphereProb : Measure Sphere2)
  have j3 := i3.comp_fst (sphereProb : Measure Sphere2)
  have Ia : Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1)))
      ((volume : Measure Vec3).prod sphereProb) := by
    refine (j1.mul_const (Real.exp (2 * P))).mono'
      (mk.mul (Real.measurable_exp.comp ((hψ.comp mv).add (hψ.comp mw)))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (k0 _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (k0 _)
    linarith only [(le_abs_self _).trans (hP (vPost c p.1 p.2.1)), (le_abs_self _).trans (hP (wPost c p.1 p.2.1))]
  have Ib0 : Integrable (fun w : Vec3 => ‖c - w‖ * M w * Real.exp (ψ w)) := by
    refine (i1.mul_const (Real.exp P)).mono'
      (((measurable_const.sub measurable_id).norm.mul hM).mul (Real.measurable_exp.comp hψ)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (k0 _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((le_abs_self _).trans (hP w))) (k0 _)
  have Ib := Ib0.comp_fst (sphereProb : Measure Sphere2)
  have Id : Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1)
      ((volume : Measure Vec3).prod sphereProb) := by
    refine j2.mono' (mk.mul mcd).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (k0 _)]
    exact mul_le_mul_of_nonneg_left (hY _ _) (k0 _)
  have e1 : (∫ w : Vec3, ∫ σ : Sphere2, ‖c - w‖ * (M (vPost c w σ.1) * Real.exp (ψ (vPost c w σ.1)) *
      (M (wPost c w σ.1) * Real.exp (ψ (wPost c w σ.1)))) ∂sphereProb) =
      M c * ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [integral_prod _ Ia, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show (∫ σ : Sphere2, ‖c - w‖ * (M (vPost c w σ.1) * Real.exp (ψ (vPost c w σ.1)) *
      (M (wPost c w σ.1) * Real.exp (ψ (wPost c w σ.1)))) ∂sphereProb) =
      M c * ∫ σ : Sphere2, ‖c - w‖ * M w * Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1)) ∂sphereProb
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    show ‖c - w‖ * (M (vPost c w σ.1) * Real.exp (ψ (vPost c w σ.1)) *
      (M (wPost c w σ.1) * Real.exp (ψ (wPost c w σ.1)))) =
      M c * (‖c - w‖ * M w * Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1)))
    rw [Real.exp_add]
    linear_combination (‖c - w‖ * Real.exp (ψ (vPost c w σ.1)) * Real.exp (ψ (wPost c w σ.1))) * hE w σ
  have e2 : (∫ w : Vec3, ‖c - w‖ * (M w * Real.exp (ψ w))) =
      ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [qr_fst (f := fun w => ‖c - w‖ * M w * Real.exp (ψ w))]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show ‖c - w‖ * (M w * Real.exp (ψ w)) = ‖c - w‖ * M w * Real.exp (ψ w)
    ring
  have e3 : (∫ w : Vec3, ∫ σ : Sphere2, ‖c - w‖ * M w * collDiff ψ₀ c w σ.1 ∂sphereProb) =
      ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1 ∂((volume : Measure Vec3).prod sphereProb) :=
    (integral_prod _ Id).symm
  have hI : (∫ p : Vec3 × Sphere2, (Real.exp (-ψ c) * (‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))) -
        ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) - ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1) ∂((volume : Measure Vec3).prod sphereProb)) =
      Real.exp (-ψ c) * (∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))
        ∂((volume : Measure Vec3).prod sphereProb)) -
      (∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) ∂((volume : Measure Vec3).prod sphereProb)) -
      ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1 ∂((volume : Measure Vec3).prod sphereProb) := by
    have q1 := integral_sub ((Ia.const_mul (Real.exp (-ψ c))).sub Ib) Id
    have q2 := integral_sub (Ia.const_mul (Real.exp (-ψ c))) Ib
    simp only [Pi.sub_apply] at q1 q2
    rw [q1, q2, integral_const_mul]
  have hb : |∫ p : Vec3 × Sphere2, (Real.exp (-ψ c) * (‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))) -
        ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) - ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1) ∂((volume : Measure Vec3).prod sphereProb)| ≤
      ∫ w, H w := by
    rw [← qr_fst (f := H), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le j3 (Eventually.of_forall fun p => ?_)
    refine le_trans (le_of_eq ?_) (hH p.1 p.2)
    have e : Real.exp (-ψ c) * (‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))) -
        ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) - ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1 =
        ‖c - p.1‖ * M p.1 * (Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1) - ψ c) - Real.exp (ψ p.1) -
          collDiff ψ₀ c p.1 p.2.1) := by
      rw [sub_eq_add_neg (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1)) (ψ c), Real.exp_add _ (-ψ c)]
      ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (k0 _)]
  have hc1 : Real.exp (ψ c) * Real.exp (-ψ c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key : Q (fun v => M v * Real.exp (ψ v)) c + M c * Real.exp (ψ c) * linL M ψ₀ c = M c * Real.exp (ψ c) *
      ∫ p : Vec3 × Sphere2, (Real.exp (-ψ c) * (‖c - p.1‖ * M p.1 * Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1))) -
        ‖c - p.1‖ * M p.1 * Real.exp (ψ p.1) - ‖c - p.1‖ * M p.1 * collDiff ψ₀ c p.1 p.2.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [qr_Q, qr_linL, hI, e3]
    refine (congrArg₂ (fun a b => a - M c * Real.exp (ψ c) * b + _) e1 e2).trans ?_
    linear_combination (-(M c * ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * M p.1 *
      Real.exp (ψ (vPost c p.1 p.2.1) + ψ (wPost c p.1 p.2.1)) ∂((volume : Measure Vec3).prod sphereProb))) * hc1
  have hpos : 0 ≤ M c * Real.exp (ψ c) := mul_nonneg (hM0 c).le (Real.exp_pos _).le
  rw [key, abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left hb hpos

/-! ### The bound at one velocity -/

private lemma qr_kernel {M : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v) {S β : ℝ} (hβ : 0 < β)
    (hS : ∀ v, M v ≤ S * Real.exp (-(β * ‖v‖ ^ 2))) (c : Vec3) (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun w => ‖c - w‖ * M w * (κ * ang w ^ n)) := by
  refine ((qr_moment hβ (n + 1)).const_mul (2 * ang c * κ * S)).mono'
    (((measurable_const.sub measurable_id).norm.mul hM).mul ((qr_ang_meas.pow_const n).const_mul κ)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  have a0 := qr_ang_nonneg w
  have hq : 0 ≤ κ * ang w ^ n := mul_nonneg hκ (pow_nonneg a0 n)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (hM0 w).le) hq)]
  calc ‖c - w‖ * M w * (κ * ang w ^ n)
      ≤ 2 * (ang c * ang w) * (S * Real.exp (-(β * ‖w‖ ^ 2))) * (κ * ang w ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (qr_rel c w) (hS w) (hM0 w).le
          (mul_nonneg two_pos.le (mul_nonneg (qr_ang_nonneg c) a0))) hq
    _ = 2 * ang c * κ * S * (ang w ^ (n + 1) * Real.exp (-(β * ‖w‖ ^ 2))) := by ring

/-- The bounds for the integrand: of the first order for all `w`, and of the second order for `‖c‖, ‖w‖ ≤ R/2`. -/
private lemma qr_integrand {ψ ψ₀ : Vec3 → ℝ} {P a R : ℝ} {m : ℕ} (ha : 0 ≤ a) (hP : ∀ v, |ψ v| ≤ P)
    (hle : ∀ v, |ψ v| ≤ |ψ₀ v|) (h0 : ∀ v, |ψ₀ v| ≤ a * ang v ^ m) (hcut : ∀ v, ‖v‖ ≤ R → ψ v = ψ₀ v) (c w : Vec3) (σ : Sphere2) :
    |collDiff ψ₀ c w σ.1| ≤ 4 * (a * (ang c * ang w) ^ m) ∧
    |Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1) - ψ c) - Real.exp (ψ w) - collDiff ψ₀ c w σ.1| ≤
      8 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) ∧
    (‖c‖ ≤ R / 2 → ‖w‖ ≤ R / 2 →
      |Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1) - ψ c) - Real.exp (ψ w) - collDiff ψ₀ c w σ.1| ≤
        10 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) ^ 2) := by
  have he := qr_energy c w σ
  have hv : ‖vPost c w σ.1‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 := by linarith only [he, sq_nonneg ‖wPost c w σ.1‖]
  have hw : ‖wPost c w σ.1‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 := by linarith only [he, sq_nonneg ‖vPost c w σ.1‖]
  have hc' : ‖c‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 := by linarith only [sq_nonneg ‖w‖]
  have hw' : ‖w‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 := by linarith only [sq_nonneg ‖c‖]
  have hq : ∀ v : Vec3, ‖v‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 → |ψ₀ v| ≤ a * (ang c * ang w) ^ m := fun v h =>
    (h0 v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (qr_ang_nonneg v) (qr_ang_prod h) m) ha)
  have hp : ∀ v : Vec3, ‖v‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 → |ψ v| ≤ a * (ang c * ang w) ^ m := fun v h => (hle v).trans (hq v h)
  have hD : |collDiff ψ₀ c w σ.1| ≤ 4 * (a * (ang c * ang w) ^ m) := by
    have t1 := hq _ hv
    have t2 := hq _ hw
    have t3 := hq _ hc'
    have t4 := hq _ hw'
    rw [qr_cd]
    rw [abs_le] at t1 t2 t3 t4 ⊢
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  refine ⟨hD, qr_first (hP _) (hP _) (hP _) (hP _) (hp _ hv) (hp _ hw) (hp _ hc') (hp _ hw') hD, fun h1 h2 => ?_⟩
  have hR : 0 ≤ R := by linarith only [h1, norm_nonneg c]
  have hs : ‖c‖ ^ 2 + ‖w‖ ^ 2 ≤ R ^ 2 := by
    have s1 := pow_le_pow_left₀ (norm_nonneg c) h1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg w) h2 2
    rw [div_pow] at s1 s2
    linarith only [s1, s2, sq_nonneg R]
  have hr : ∀ v : Vec3, ‖v‖ ^ 2 ≤ ‖c‖ ^ 2 + ‖w‖ ^ 2 → ψ v = ψ₀ v := fun v h =>
    hcut v (le_of_sq_le_sq (h.trans hs) hR)
  have hd : collDiff ψ₀ c w σ.1 = ψ (vPost c w σ.1) + ψ (wPost c w σ.1) - ψ c - ψ w := by
    rw [qr_cd, hr _ hv, hr _ hw, hr _ hc', hr _ hw']
  rw [hd]
  exact qr_second (hP _) (hP _) (hP _) (hP _) (hp _ hv) (hp _ hw) (hp _ hc') (hp _ hw')

/-- The bound for all `c`. -/
private lemma qr_far {M ψ ψ₀ : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v) (hψ : Measurable ψ) (hψ₀ : Measurable ψ₀)
    {c : Vec3} (hE : ∀ (w : Vec3) (σ : Sphere2), M (vPost c w σ.1) * M (wPost c w σ.1) = M c * M w)
    {S β P a R : ℝ} {m : ℕ} (hβ : 0 < β) (hS : ∀ v, M v ≤ S * Real.exp (-(β * ‖v‖ ^ 2))) (ha : 0 ≤ a) (hP : ∀ v, |ψ v| ≤ P)
    (hle : ∀ v, |ψ v| ≤ |ψ₀ v|) (h0 : ∀ v, |ψ₀ v| ≤ a * ang v ^ m) (hcut : ∀ v, ‖v‖ ≤ R → ψ v = ψ₀ v) :
    |Q (fun v => M v * Real.exp (ψ v)) c + M c * Real.exp (ψ c) * linL M ψ₀ c| ≤ M c * Real.exp (ψ c) *
      (16 * Real.exp (3 * P) * S * a * ang c ^ (m + 1) * ∫ w : Vec3, ang w ^ (m + 1) * Real.exp (-(β * ‖w‖ ^ 2))) := by
  have a0 := qr_ang_nonneg c
  have i0 := qr_kernel hM hM0 hβ hS c 0 zero_le_one
  have i1 : Integrable fun w => ‖c - w‖ * M w := by simpa using i0
  have i2 : Integrable fun w => ‖c - w‖ * M w * (4 * (a * (ang c * ang w) ^ m)) := by
    have h := qr_kernel hM hM0 hβ hS c m (κ := 4 * (a * ang c ^ m)) (mul_nonneg (by norm_num) (mul_nonneg ha (pow_nonneg a0 m)))
    refine h.congr (Eventually.of_forall fun w => ?_)
    show ‖c - w‖ * M w * (4 * (a * ang c ^ m) * ang w ^ m) = ‖c - w‖ * M w * (4 * (a * (ang c * ang w) ^ m))
    rw [mul_pow]
    ring
  have h := qr_int hM hM0 hψ hψ₀ hE hP i1 i2
    ((qr_moment hβ (m + 1)).const_mul (16 * Real.exp (3 * P) * S * a * ang c ^ (m + 1)))
    (fun w σ => (qr_integrand (R := R) ha hP hle h0 hcut c w σ).1) (fun w σ => ?_)
  · rw [integral_const_mul] at h
    exact h
  have h1 := (qr_integrand (R := R) ha hP hle h0 hcut c w σ).2.1
  have hz := mul_nonneg a0 (qr_ang_nonneg w)
  calc _ ≤ 2 * (ang c * ang w) * (S * Real.exp (-(β * ‖w‖ ^ 2))) * (8 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m)) :=
        mul_le_mul (mul_le_mul (qr_rel c w) (hS w) (hM0 w).le (mul_nonneg two_pos.le hz)) h1 (abs_nonneg _)
          (mul_nonneg (mul_nonneg two_pos.le hz) ((hM0 w).le.trans (hS w)))
    _ = _ := by
        rw [mul_pow]
        ring

/-- The bound for `‖c‖ < R/2`. -/
private lemma qr_near {M ψ ψ₀ : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v) (hψ : Measurable ψ) (hψ₀ : Measurable ψ₀)
    {c : Vec3} (hE : ∀ (w : Vec3) (σ : Sphere2), M (vPost c w σ.1) * M (wPost c w σ.1) = M c * M w)
    {S β P a R T : ℝ} {m N : ℕ} (hβ : 0 < β) (hS : ∀ v, M v ≤ S * Real.exp (-(β * ‖v‖ ^ 2))) (ha : 0 ≤ a) (hP : ∀ v, |ψ v| ≤ P)
    (hle : ∀ v, |ψ v| ≤ |ψ₀ v|) (h0 : ∀ v, |ψ₀ v| ≤ a * ang v ^ m) (hcut : ∀ v, ‖v‖ ≤ R → ψ v = ψ₀ v)
    (hT0 : 0 ≤ T) (hT : ∀ w : Vec3, R / 2 < ‖w‖ → 1 ≤ T * ang w ^ N) (hc : ‖c‖ ≤ R / 2) :
    |Q (fun v => M v * Real.exp (ψ v)) c + M c * Real.exp (ψ c) * linL M ψ₀ c| ≤ M c * Real.exp (ψ c) *
      (20 * Real.exp (3 * P) * S * a ^ 2 * ang c ^ (2 * m + 1) * (∫ w : Vec3, ang w ^ (2 * m + 1) * Real.exp (-(β * ‖w‖ ^ 2))) +
        16 * Real.exp (3 * P) * S * a * T * ang c ^ (m + 1) *
          ∫ w : Vec3, ang w ^ (m + 1 + N) * Real.exp (-(β * ‖w‖ ^ 2))) := by
  have a0 := qr_ang_nonneg c
  have i0 := qr_kernel hM hM0 hβ hS c 0 zero_le_one
  have i1 : Integrable fun w => ‖c - w‖ * M w := by simpa using i0
  have i2 : Integrable fun w => ‖c - w‖ * M w * (4 * (a * (ang c * ang w) ^ m)) := by
    have h := qr_kernel hM hM0 hβ hS c m (κ := 4 * (a * ang c ^ m)) (mul_nonneg (by norm_num) (mul_nonneg ha (pow_nonneg a0 m)))
    refine h.congr (Eventually.of_forall fun w => ?_)
    show ‖c - w‖ * M w * (4 * (a * ang c ^ m) * ang w ^ m) = ‖c - w‖ * M w * (4 * (a * (ang c * ang w) ^ m))
    rw [mul_pow]
    ring
  have j1 := (qr_moment hβ (2 * m + 1)).const_mul (20 * Real.exp (3 * P) * S * a ^ 2 * ang c ^ (2 * m + 1))
  have j2 := (qr_moment hβ (m + 1 + N)).const_mul (16 * Real.exp (3 * P) * S * a * T * ang c ^ (m + 1))
  have h := qr_int hM hM0 hψ hψ₀ hE hP i1 i2 (j1.add j2)
    (fun w σ => (qr_integrand (R := R) ha hP hle h0 hcut c w σ).1) (fun w σ => ?_)
  · have e := integral_add j1 j2
    rw [integral_const_mul, integral_const_mul] at e
    rw [← e]
    exact h
  have hz := mul_nonneg a0 (qr_ang_nonneg w)
  have hG := (Real.exp_pos (3 * P)).le
  have hX : 0 ≤ a * (ang c * ang w) ^ m := mul_nonneg ha (pow_nonneg hz m)
  have hb : |Real.exp (ψ (vPost c w σ.1) + ψ (wPost c w σ.1) - ψ c) - Real.exp (ψ w) - collDiff ψ₀ c w σ.1| ≤
      10 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) ^ 2 +
        8 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) * (T * ang w ^ N) := by
    have hu : 0 ≤ 8 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) := mul_nonneg (mul_nonneg (by norm_num) hG) hX
    rcases le_or_gt ‖w‖ (R / 2) with hw | hw
    · have h1 := (qr_integrand (R := R) ha hP hle h0 hcut c w σ).2.2 hc hw
      have h2 := mul_nonneg hu (mul_nonneg hT0 (pow_nonneg (qr_ang_nonneg w) N))
      linarith only [h1, h2]
    · have h1 := (qr_integrand (R := R) ha hP hle h0 hcut c w σ).2.1
      have h2 := le_mul_of_one_le_right hu (hT w hw)
      have h3 : 0 ≤ 10 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)
      linarith only [h1, h2, h3]
  calc _ ≤ 2 * (ang c * ang w) * (S * Real.exp (-(β * ‖w‖ ^ 2))) * (10 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) ^ 2 +
        8 * Real.exp (3 * P) * (a * (ang c * ang w) ^ m) * (T * ang w ^ N)) :=
        mul_le_mul (mul_le_mul (qr_rel c w) (hS w) (hM0 w).le (mul_nonneg two_pos.le hz)) hb (abs_nonneg _)
          (mul_nonneg (mul_nonneg two_pos.le hz) ((hM0 w).le.trans (hS w)))
    _ = 20 * Real.exp (3 * P) * S * a ^ 2 * ang c ^ (2 * m + 1) * (ang w ^ (2 * m + 1) * Real.exp (-(β * ‖w‖ ^ 2))) +
        16 * Real.exp (3 * P) * S * a * T * ang c ^ (m + 1) * (ang w ^ (m + 1 + N) * Real.exp (-(β * ‖w‖ ^ 2))) := by
        rw [mul_pow]
        ring

/-- The arithmetic at the end for `‖c‖ < R/2`. -/
private lemma qr_arith_near {G S A ε D J₂ J₃ z z₁ : ℝ} (hG : 0 ≤ G) (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hJ : D * J₃ * ε ≤ 1) (hz₁ : z₁ ≤ z) (hz₀ : 0 ≤ z₁) :
    20 * G * S * (A * ε) ^ 2 * z * J₂ + 16 * G * S * (A * ε) * (D * ε ^ 2) * z₁ * J₃ ≤
      (20 * G * S * A ^ 2 * J₂ + 16 * G * S * A) * ε ^ 2 * z := by
  have k : 0 ≤ 16 * G * S * A * ε ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) hS) hA) (sq_nonneg ε)
  have h1 := mul_le_mul_of_nonneg_left hJ (mul_nonneg k hz₀)
  have h2 := mul_le_mul_of_nonneg_left hz₁ k
  linarith only [h1, h2]

/-! ### The functions of a truncated series -/

private lemma qr_cut_mem (x : ℝ) : 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

private lemma qr_psi_le (F : Approx) (t y : ℝ) (c : Vec3) : |F.ψ t y c| ≤ |F.ψ₀ t y c| := by
  show |Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c| ≤ |F.ψ₀ t y c|
  obtain ⟨h1, h2⟩ := qr_cut_mem (2 - ‖c‖ / F.Rs)
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_left (abs_nonneg _) h2

private lemma qr_psi_eq {F : Approx} (hR : 0 < F.Rs) (t y : ℝ) {c : Vec3} (hc : ‖c‖ ≤ F.Rs) : F.ψ t y c = F.ψ₀ t y c := by
  show Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c = F.ψ₀ t y c
  have h : ‖c‖ / F.Rs ≤ 1 := (div_le_one hR).2 hc
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h]), one_mul]

private lemma qr_psi0_meas {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : Measurable (F.ψ₀ t y) := by
  have h := (hF.ψ_near t ht y).self_of_nhds
  have hc : Continuous (F.ψ₀ t y) := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    have h1 : ContinuousAt (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) ((t, y), c) := (h c).1.continuousAt
    have h2 : ContinuousAt (fun c' : Vec3 => (((t, y), c') : (ℝ × ℝ) × Vec3)) c := by fun_prop
    exact ContinuousAt.comp (f := fun c' : Vec3 => (((t, y), c') : (ℝ × ℝ) × Vec3)) h1 h2
  exact hc.measurable

private lemma qr_psi_meas {F : Approx} {t y : ℝ} (h : Measurable (F.ψ₀ t y)) : Measurable (F.ψ t y) := by
  have h1 : Continuous (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / F.Rs)) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.div_const _))
  exact h1.measurable.mul h

/-- `Q(F, F) = -F 𝓛_M ψ⁰` up to `C ε²` for `|c| < R_*/2`, and up to `C ε` for all `c`, times a power of `⟨c⟩` and `F`. -/
theorem quad_res (K C₀ : ℝ) {q : ℕ} (m : ℕ) (hm : 2 * m + 1 ≤ q) (A : ℝ) : ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
    ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), ε ≤ ε₀ → IsPre k T ε U F →
    ∀ t ∈ Icc 0 (T / ε), ∀ y, (∀ c, |F.ψ₀ t y c| ≤ A * ε * ang c ^ m) → ∀ c,
      |Q (F.gas t y) c + F.gas t y c * linL (F.maxw t y) (F.ψ₀ t y) c| ≤
        C * (ε ^ 2 + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ k.q * F.gas t y c := by
  obtain ⟨C₁, hC₁, β, hβ, hpre⟩ := pre_gas K C₀ q
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hJ : ∀ n : ℕ, 0 ≤ ∫ w : Vec3, ang w ^ n * Real.exp (-(β * ‖w‖ ^ 2)) := fun n =>
    integral_nonneg fun w => mul_nonneg (pow_nonneg (qr_ang_nonneg w) n) (Real.exp_pos _).le
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ → ℝ, ∀ n, J n = ∫ w : Vec3, ang w ^ n * Real.exp (-(β * ‖w‖ ^ 2)) := ⟨_, fun _ => rfl⟩
  have hJ0 : ∀ n, 0 ≤ J n := fun n => by rw [hJdef]; exact hJ n
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (3 * C₁) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = C₁ * C₁ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; exact (Real.exp_pos _).le
  have hS0 : 0 ≤ S := by rw [hSd]; exact mul_self_nonneg _
  have hA0 := abs_nonneg A
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = 16 * G * S * |A| * J (m + 1) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = 20 * G * S * |A| ^ 2 * J (2 * m + 1) + 16 * G * S * |A| := ⟨_, rfl⟩
  have hGS : 0 ≤ 16 * G * S * |A| := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG0) hS0) hA0
  have hL₁0 : 0 ≤ L₁ := by rw [hL₁]; exact mul_nonneg hGS (hJ0 _)
  have hL₂0 : 0 ≤ L₂ := by
    rw [hL₂]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG0) hS0) (sq_nonneg _)) (hJ0 _)) hGS
  refine ⟨1 + L₁ + L₂, by linarith only [hL₁0, hL₂0], fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / k.b)
  obtain ⟨D, hD⟩ : ∃ D, D = (2 / |k.δ|) ^ N := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact pow_nonneg (div_nonneg two_pos.le (abs_nonneg _)) N
  have hDJ := mul_nonneg hD0 (hJ0 (m + 1 + N))
  have hd : 0 < 2 + D * J (m + 1 + N) := by linarith only [hDJ]
  refine ⟨(2 + D * J (m + 1 + N))⁻¹, ⟨inv_pos.2 hd, inv_lt_one_of_one_lt₀ (by linarith only [hDJ])⟩, ?_⟩
  intro T ε U F hε₀ hF t ht y hA c
  have hε := hF.ε_pos
  have hδ := hF.good.δ_pos
  have hb := hF.good.b_pos
  have hεJ : D * J (m + 1 + N) * ε ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hε₀ hd.le
    rw [mul_inv_cancel₀ hd.ne'] at h1
    linarith only [h1, hε]
  have hRs : F.Rs = k.δ * ε ^ (-k.b) := hF.radius
  have hR0 : 0 < F.Rs := by rw [hRs]; exact mul_pos hδ (Real.rpow_pos_of_pos hε _)
  have hp := (hpre k hk T ε U F hF t ht y).self_of_nhds
  have hgas : F.gas t y = fun v => F.maxw t y v * Real.exp (F.ψ t y v) := rfl
  have hM0 : ∀ v, 0 < F.maxw t y v := fun v => by
    have h : 0 < F.maxw t y v * Real.exp (F.ψ t y v) := (hp v).2.1
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  have hP : ∀ v, |F.ψ t y v| ≤ C₁ := fun v => (hp v).2.2.1
  have hMS : ∀ v, F.maxw t y v ≤ S * Real.exp (-(β * ‖v‖ ^ 2)) := fun v => by
    have h1 : F.gas t y v ≤ C₁ * Real.exp (-(β * ‖v‖ ^ 2)) := (hp v).2.2.2.1
    have h2 : C₁⁻¹ * F.maxw t y v ≤ F.gas t y v := (hp v).2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hC₁0.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₁0.ne', one_mul, ← mul_assoc, ← hSd] at h3
    exact h3
  obtain ⟨u₁, u₂, hu⟩ := qr_maxw_form (F.ρ t y) (F.θ t y)
  have hMf : ∀ v, F.maxw t y v = u₁ * Real.exp (u₂ * ‖v‖ ^ 2) := hu
  have hMm : Measurable (F.maxw t y) := by
    have h : Continuous (fun v : Vec3 => u₁ * Real.exp (u₂ * ‖v‖ ^ 2)) := by fun_prop
    rw [show F.maxw t y = fun v => u₁ * Real.exp (u₂ * ‖v‖ ^ 2) from funext hMf]
    exact h.measurable
  have hE : ∀ (w : Vec3) (σ : Sphere2),
      F.maxw t y (vPost c w σ.1) * F.maxw t y (wPost c w σ.1) = F.maxw t y c * F.maxw t y w := fun w σ => by
    simp only [hMf]
    have e : Real.exp (u₂ * ‖vPost c w σ.1‖ ^ 2) * Real.exp (u₂ * ‖wPost c w σ.1‖ ^ 2) =
        Real.exp (u₂ * ‖c‖ ^ 2) * Real.exp (u₂ * ‖w‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, qr_energy]
    linear_combination (u₁ * u₁) * e
  have hψ₀ := qr_psi0_meas hF ht y
  have hψ := qr_psi_meas hψ₀
  have ha : 0 ≤ |A| * ε := mul_nonneg hA0 hε.le
  have h0 : ∀ v, |F.ψ₀ t y v| ≤ |A| * ε * ang v ^ m := fun v =>
    (hA v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hε.le) (pow_nonneg (qr_ang_nonneg v) m))
  have hcut : ∀ v, ‖v‖ ≤ F.Rs → F.ψ t y v = F.ψ₀ t y v := fun v hv => qr_psi_eq hR0 t y hv
  have hle : ∀ v, |F.ψ t y v| ≤ |F.ψ₀ t y v| := qr_psi_le F t y
  have hz1 := qr_one_le_ang c
  have hz0 := qr_ang_nonneg c
  have w1 : ang c ^ (m + 1) ≤ ang c ^ q := pow_le_pow_right₀ hz1 (by omega)
  have w2 : ang c ^ (2 * m + 1) ≤ ang c ^ q := pow_le_pow_right₀ hz1 hm
  have w3 : 0 ≤ ang c ^ q := pow_nonneg hz0 q
  have hg0 : 0 ≤ F.maxw t y c * Real.exp (F.ψ t y c) := mul_nonneg (hM0 c).le (Real.exp_pos _).le
  have hkq : k.q = q := hk.2.2
  rw [hkq, hgas]
  show |Q (fun v => F.maxw t y v * Real.exp (F.ψ t y v)) c + F.maxw t y c * Real.exp (F.ψ t y c) * linL (F.maxw t y) (F.ψ₀ t y) c| ≤
    (1 + L₁ + L₂) * (ε ^ 2 + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ q * (F.maxw t y c * Real.exp (F.ψ t y c))
  have hε2 := sq_nonneg ε
  by_cases hc : F.Rs / 2 ≤ ‖c‖
  · rw [if_pos hc]
    have h := qr_far hMm hM0 hψ hψ₀ hE hβ hMS ha hP hle h0 hcut
    rw [← hJdef, ← hG] at h
    refine h.trans ?_
    rw [mul_comm (F.maxw t y c * Real.exp (F.ψ t y c))]
    refine mul_le_mul_of_nonneg_right ?_ hg0
    have t1 : 16 * G * S * (|A| * ε) * ang c ^ (m + 1) * J (m + 1) = L₁ * ε * ang c ^ (m + 1) := by rw [hL₁]; ring
    rw [t1]
    have t2 := mul_le_mul_of_nonneg_left w1 (mul_nonneg hL₁0 hε.le)
    have t3 : 0 ≤ ((1 + L₂) * (ε ^ 2 + ε) + L₁ * ε ^ 2) * ang c ^ q :=
      mul_nonneg (add_nonneg (mul_nonneg (by linarith only [hL₂0]) (by linarith only [hε2, hε])) (mul_nonneg hL₁0 hε2)) w3
    linarith only [t2, t3]
  · rw [if_neg hc, add_zero]
    have hbN : 2 ≤ k.b * N := by
      have h := (div_le_iff₀ hb).1 hN
      linarith only [h]
    have hT : ∀ w : Vec3, F.Rs / 2 < ‖w‖ → 1 ≤ D * ε ^ 2 * ang w ^ N := fun w hw => by
      rw [hD, abs_of_pos hδ]
      rw [hRs] at hw
      exact qr_tail hδ hε hF.ε_le hbN hw (qr_norm_le_ang w)
    have h := qr_near hMm hM0 hψ hψ₀ hE hβ hMS ha hP hle h0 hcut (mul_nonneg hD0 hε2) hT (not_le.1 hc).le
    rw [← hJdef, ← hJdef, ← hG] at h
    refine h.trans ?_
    rw [mul_comm (F.maxw t y c * Real.exp (F.ψ t y c))]
    refine mul_le_mul_of_nonneg_right ?_ hg0
    have t1 := qr_arith_near (J₂ := J (2 * m + 1)) hG0 hS0 hA0 hεJ
      (pow_le_pow_right₀ hz1 (by omega : m + 1 ≤ 2 * m + 1)) (pow_nonneg hz0 (m + 1))
    rw [← hL₂] at t1
    refine t1.trans ?_
    have t2 := mul_le_mul_of_nonneg_left w2 (mul_nonneg hL₂0 hε2)
    have t3 : 0 ≤ (1 + L₁) * ε ^ 2 * ang c ^ q := mul_nonneg (mul_nonneg (by linarith only [hL₁0]) hε2) w3
    linarith only [t2, t3]

end HilbertExpansion
