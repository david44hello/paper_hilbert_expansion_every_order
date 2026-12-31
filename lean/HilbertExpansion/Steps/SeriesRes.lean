-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CollJet

public import HilbertExpansion.Steps.TransJet

public import HilbertExpansion.Steps.CollForm

import Mathlib.Tactic

@[expose] public section

/-!
# The error of a truncated series in the equation
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Real numbers -/

private lemma sr_mul {a b a' b' : ℝ} (ha : |a| ≤ a') (hb : |b| ≤ b') : |a * b| ≤ a' * b' := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma sr_add {a b a' b' : ℝ} (ha : |a| ≤ a') (hb : |b| ≤ b') : |a + b| ≤ a' + b' := by
  rw [abs_le] at ha hb ⊢
  exact ⟨by linarith only [ha.1, hb.1], by linarith only [ha.2, hb.2]⟩

private lemma sr_sub {a b a' b' : ℝ} (ha : |a| ≤ a') (hb : |b| ≤ b') : |a - b| ≤ a' + b' := by
  rw [abs_le] at ha hb ⊢
  exact ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

/-- `|e^x - 1| ≤ e^A |x|` for `|x| ≤ A`. -/
private lemma sr_exp_sub {x A : ℝ} (hx : |x| ≤ A) : |Real.exp x - 1| ≤ Real.exp A * |x| := by
  have hxA := abs_le.1 hx
  have hA : 0 ≤ A := (abs_nonneg x).trans hx
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := Real.exp_pos x
  have h5 : Real.exp x ≤ Real.exp A := Real.exp_le_exp.2 hxA.2
  have h6 : 1 ≤ Real.exp A := by
    have h := Real.add_one_le_exp A
    linarith only [h, hA]
  have h7 : Real.exp x - 1 ≤ x * Real.exp x := by
    have h := mul_le_mul_of_nonneg_left h2 h4.le
    rw [h3] at h
    linarith only [h]
  rcases le_total 0 x with h | h
  · have h8 := mul_le_mul_of_nonneg_right h5 h
    rw [abs_of_nonneg h, abs_le]
    have h9 := mul_nonneg (Real.exp_pos A).le h
    exact ⟨by linarith only [h1, h9, h], by linarith only [h7, h8]⟩
  · have h8 := mul_le_mul_of_nonneg_right h6 (neg_nonneg.2 h)
    have h9 : x * Real.exp x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h4.le
    rw [abs_of_nonpos h, abs_le]
    exact ⟨by linarith only [h1, h8], by linarith only [h7, h8, h9, h]⟩

/-- The factor `m ≤ 2 a b` of an integrand. -/
private lemma sr_combine {x m E a b G : ℝ} {n : ℕ} (hm : 0 ≤ m) (hab : m ≤ 2 * (a * b)) (hx : |x| ≤ E * (a * b) ^ n * G) :
    |m * x| ≤ 2 * E * a ^ (n + 1) * (b ^ (n + 1) * G) := by
  rw [abs_mul, abs_of_nonneg hm]
  calc m * |x| ≤ 2 * (a * b) * (E * (a * b) ^ n * G) := mul_le_mul hab hx (abs_nonneg _) (hm.trans hab)
    _ = 2 * E * a ^ (n + 1) * (b ^ (n + 1) * G) := by ring

/-- `∂_t f + ρ c₁ ∂_y f` for a function with small derivatives. -/
private lemma sr_drift_real {K a ε ρ c₀ x y B : ℝ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hρ : |ρ| ≤ K) (hc : |c₀| ≤ a)
    (hx : |x| ≤ K * ε * B) (hy : |y| ≤ K * ε * B) : |x + ρ * c₀ * y| ≤ 2 * K ^ 2 * ε * a * B := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 := sr_add hx (sr_mul (sr_mul hρ hc) hy)
  have h2 : 1 ≤ K * a := one_le_mul_of_one_le_of_one_le hK ha
  have h3 : 0 ≤ K * ε * B := mul_nonneg (mul_nonneg hK0 hε) hB
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  calc _ ≤ K * ε * B + K * a * (K * ε * B) := h1
    _ ≤ 2 * K ^ 2 * ε * a * B := by linarith only [h4]

/-- The bound for the linear part, for all velocities. The letters: `D₁`, `D₂`, `D₃`, `D₄` are the drifts of `τ`, `θ`, `ψ` and `u`. -/
private lemma sr_lin_real {K a ε τ θ n c₀ z D₁ D₂ D₃ D₄ M E : ℝ} {p : ℕ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    (hE : 0 ≤ E) (hτ : K⁻¹ ≤ τ) (hθ : K⁻¹ ≤ θ) (hn : 0 ≤ n) (hna : n ≤ a ^ 2) (hc : |c₀| ≤ a) (h1 : |D₁| ≤ 2 * K ^ 2 * ε * a)
    (h2 : |D₂| ≤ 2 * K ^ 2 * ε * a) (h3 : |D₃| ≤ 2 * K ^ 2 * ε * a * a ^ p) (h4 : |D₄| ≤ 2 * K ^ 2 * ε * a)
    (hz : |z| ≤ (1 + M) * K * a ^ p * E) :
    |-(D₁ / τ) + (n / (2 * θ) - 3 / 2) * (D₂ / θ) + D₃ + D₄ * (c₀ / θ - z)| ≤
      2 * K ^ 2 * (K + 2 * K ^ 2 + 1 + K + (1 + M) * K * E) * ε * a ^ (p + 3) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hinv : ∀ s : ℝ, K⁻¹ ≤ s → |s⁻¹| ≤ K := by
    intro s hs
    have hs0 : 0 < s := hKi.trans_le hs
    rw [abs_of_pos (inv_pos.2 hs0)]
    have h := inv_anti₀ hKi hs
    rwa [inv_inv] at h
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K ^ 2 * ε * a := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  rw [← hD] at h1 h2 h3 h4
  have g1 : |-(D₁ / τ)| ≤ D * K := by
    rw [abs_neg, div_eq_mul_inv]
    exact sr_mul h1 (hinv τ hτ)
  have g2 : |D₂ / θ| ≤ D * K := by
    rw [div_eq_mul_inv]
    exact sr_mul h2 (hinv θ hθ)
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have g3 : |n / (2 * θ) - 3 / 2| ≤ 2 * K * a ^ 2 := by
    have e : n / (2 * θ) = 1 / 2 * n * θ⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
    have hi := abs_le.1 (hinv θ hθ)
    have hθi : 0 ≤ θ⁻¹ := (inv_pos.2 (hKi.trans_le hθ)).le
    have hx0 : 0 ≤ 1 / 2 * n * θ⁻¹ := by positivity
    have hx1 : 1 / 2 * n * θ⁻¹ ≤ 1 / 2 * a ^ 2 * K :=
      mul_le_mul (by linarith only [hna]) hi.2 hθi (by positivity)
    have hx2 : 1 ≤ K * a ^ 2 := one_le_mul_of_one_le_of_one_le hK ha2
    rw [e, abs_le]
    exact ⟨by linarith only [hx0, hx2], by linarith only [hx1, hx2]⟩
  have g4 : |c₀ / θ - z| ≤ a * K + (1 + M) * K * a ^ p * E := by
    rw [div_eq_mul_inv]
    exact sr_sub (sr_mul hc (hinv θ hθ)) hz
  have h := sr_add (sr_add (sr_add g1 (sr_mul g3 g2)) h3) (sr_mul h4 g4)
  refine h.trans ?_
  -- the powers of `a`
  have p0 : ∀ m : ℕ, m ≤ p + 2 → a ^ m ≤ a ^ (p + 2) := fun m hm => pow_le_pow_right₀ ha hm
  have q0 := p0 0 (by omega)
  have q1 := p0 1 (by omega)
  have q2 := p0 2 (by omega)
  have q3 := p0 p (by omega)
  rw [pow_zero] at q0
  rw [pow_one] at q1
  obtain ⟨P, hP⟩ : ∃ P, P = a ^ (p + 2) := ⟨_, rfl⟩
  rw [← hP] at q0 q1 q2 q3
  have hP0 : 0 ≤ P := zero_le_one.trans q0
  have e1 : 2 * K ^ 2 * (K + 2 * K ^ 2 + 1 + K + (1 + M) * K * E) * ε * a ^ (p + 3) =
      D * ((K + 2 * K ^ 2 + 1 + K + (1 + M) * K * E) * P) := by rw [hD, hP]; ring
  have e2 : D * K + 2 * K * a ^ 2 * (D * K) + D * a ^ p + D * (a * K + (1 + M) * K * a ^ p * E) =
      D * (K * 1 + 2 * K ^ 2 * a ^ 2 + a ^ p + K * a + (1 + M) * K * E * a ^ p) := by ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  have r1 := mul_le_mul_of_nonneg_left q0 hK0.le
  have r2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ 2 * K ^ 2)
  have r3 := mul_le_mul_of_nonneg_left q1 hK0.le
  have r4 := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ (1 + M) * K * E)
  linarith only [r1, r2, r3, r4, q3]

/-- `exp (-γ (δ R)²)` with `R = ε^{-b}` is smaller than every power of `ε`. -/
private lemma sr_tail {γ δ b : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hb : 0 < b) (N : ℕ) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, Real.exp (-(γ * (δ * ε ^ (-b)) ^ 2)) ≤ ε ^ N := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((N : ℝ) / b)
  obtain ⟨m, hm⟩ : ∃ m, m = M + 1 := ⟨_, rfl⟩
  have hNm : (N : ℝ) - b * m ≤ 0 := by
    have h1 : (N : ℝ) ≤ M * b := (div_le_iff₀ hb).1 hM
    have h2 : (m : ℝ) = M + 1 := by rw [hm]; push_cast; ring
    rw [h2]
    linarith only [h1, hb]
  obtain ⟨g, hg⟩ : ∃ g, g = γ * δ ^ 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgm : 0 < g ^ m := pow_pos hg0 m
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  obtain ⟨ε₀, h0, h⟩ := R_large hb (max 1 ((m.factorial : ℝ) / g ^ m))
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have hR := h ε hε
  have hε0 : 0 < ε := hε.1
  have hN := eps_R_pow (b := b) hε0 N m
  have hN1 : 1 ≤ ε ^ ((N : ℝ) - b * m) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 (hε.2.trans h0.2.le) hNm
  rw [← hN] at hN1
  obtain ⟨R, hRe⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRe] at hR hN1 ⊢
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRm : R ≤ R ^ m := le_self_pow₀ hR1 (by omega)
  have hR2 : (m.factorial : ℝ) ≤ g ^ m * R ^ m := by
    have h1 := (div_le_iff₀ hgm).1 (((le_max_right _ _).trans hR).trans hRm)
    linarith only [h1]
  have e : γ * (δ * R) ^ 2 = g * R ^ 2 := by rw [hg]; ring
  rw [e]
  have hz : 0 ≤ g * R ^ 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hz m
  have hRm0 : 0 < R ^ m := pow_pos hR0 m
  have h2 : R ^ m ≤ Real.exp (g * R ^ 2) := by
    refine le_trans ?_ h1
    rw [le_div_iff₀ hf]
    calc R ^ m * (m.factorial : ℝ) ≤ R ^ m * (g ^ m * R ^ m) := mul_le_mul_of_nonneg_left hR2 hRm0.le
      _ = (g * R ^ 2) ^ m := by ring
  have hεN : 0 < ε ^ N := pow_pos hε0 N
  have h3 : 1 ≤ ε ^ N * Real.exp (g * R ^ 2) := hN1.trans (mul_le_mul_of_nonneg_left h2 hεN.le)
  have h4 : Real.exp (g * R ^ 2) * Real.exp (-(g * R ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(g * R ^ 2))).le
  calc Real.exp (-(g * R ^ 2)) = 1 * Real.exp (-(g * R ^ 2)) := (one_mul _).symm
    _ ≤ ε ^ N * Real.exp (g * R ^ 2) * Real.exp (-(g * R ^ 2)) := h5
    _ = ε ^ N := by rw [mul_assoc, h4, mul_one]

/-! ### Velocities and collisions -/

private lemma sr_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
  | exact ang_sq v
  | (unfold ang; exact Real.sq_sqrt (by positivity))
  | (unfold ang angR; exact Real.sq_sqrt (by positivity))

private lemma sr_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

private lemma sr_ang_pos (v : Vec3) : 0 < ang v := lt_of_lt_of_le one_pos (sr_one_le_ang v)

private lemma sr_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  have h := sr_ang_sq v
  refine le_of_sq_le_sq ?_ (sr_ang_pos v).le
  linarith only [h]

private lemma sr_ang_cont : Continuous (fun v : Vec3 => ang v) := by
  have h : Continuous fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  refine h.congr fun v => ?_
  rw [← sr_ang_sq v, Real.sqrt_sq (sr_ang_pos v).le]

private lemma sr_vPost (v w σ : Vec3) : vPost v w σ = (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold vPost; module)
  | (simp only [vPost]; module)

private lemma sr_wPost (v w σ : Vec3) : wPost v w σ = (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold wPost; module)
  | (simp only [wPost]; module)

private lemma sr_sphere (σ : Sphere2) : ‖σ.1‖ = 1 := by
  first
  | exact mem_sphere_zero_iff_norm.1 σ.2
  | (simp [Sphere2]; done)

private lemma sr_diff (ψ : Vec3 → ℝ) (v w σ : Vec3) :
    collDiff ψ v w σ = ψ (vPost v w σ) + ψ (wPost v w σ) - ψ v - ψ w := by
  first
  | rfl
  | (unfold collDiff; ring; done)

/-- The energy is conserved in a collision. -/
private lemma sr_energy (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hpar : ∀ x y : Vec3, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have h1 := norm_add_sq_real x y
    have h2 := norm_sub_sq_real x y
    linarith only [h1, h2]
  rw [sr_vPost, sr_wPost, hpar, norm_smul, norm_smul, sr_sphere, Real.norm_of_nonneg (div_nonneg (norm_nonneg (v - w)) zero_le_two),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := hpar v w
  linear_combination (1 / 2 : ℝ) * h

private lemma sr_ang_of_sq {v w x : Vec3} (h : ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2) : ang x ≤ ang v * ang w := by
  have h1 := sr_ang_sq v
  have h2 := sr_ang_sq w
  have h3 := sr_ang_sq x
  refine le_of_sq_le_sq ?_ (mul_pos (sr_ang_pos v) (sr_ang_pos w)).le
  rw [mul_pow, h1, h2, h3]
  have h4 := mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)
  linarith only [h, h4]

private lemma sr_ang_post (v w : Vec3) (σ : Sphere2) : ang (vPost v w σ.1) ≤ ang v * ang w ∧ ang (wPost v w σ.1) ≤ ang v * ang w := by
  have h := sr_energy v w σ
  have h1 := sq_nonneg ‖vPost v w σ.1‖
  have h2 := sq_nonneg ‖wPost v w σ.1‖
  exact ⟨sr_ang_of_sq (by linarith only [h, h2]), sr_ang_of_sq (by linarith only [h, h1])⟩

private lemma sr_ang_left (v w : Vec3) : ang v ≤ ang v * ang w := le_mul_of_one_le_right (sr_ang_pos v).le (sr_one_le_ang w)

private lemma sr_ang_right (v w : Vec3) : ang w ≤ ang v * ang w := le_mul_of_one_le_left (sr_ang_pos w).le (sr_one_le_ang v)

private lemma sr_rel (c w : Vec3) : ‖c - w‖ ≤ 2 * (ang c * ang w) := by
  have h1 := norm_sub_le c w
  have h2 := sr_norm_le_ang c
  have h3 := sr_norm_le_ang w
  have h4 := sr_ang_left c w
  have h5 := sr_ang_right c w
  linarith only [h1, h2, h3, h4, h5]

private lemma sr_coord (c : Vec3) : |c 0| ≤ ang c := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le c 0).trans (sr_norm_le_ang c)

/-- A function with `|ψ| ≤ B ⟨x⟩^p` for all `x`. -/
private lemma sr_diff_pow {ψ : Vec3 → ℝ} {B : ℝ} {p : ℕ} (hB : 0 ≤ B) (h : ∀ x, |ψ x| ≤ B * ang x ^ p) (c w : Vec3) (σ : Sphere2) :
    |collDiff ψ c w σ.1| ≤ 4 * B * (ang c * ang w) ^ p := by
  have key : ∀ x : Vec3, ang x ≤ ang c * ang w → |ψ x| ≤ B * (ang c * ang w) ^ p := fun x hx =>
    (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sr_ang_pos x).le hx p) hB)
  have h1 := key _ (sr_ang_post c w σ).1
  have h2 := key _ (sr_ang_post c w σ).2
  have h3 := key _ (sr_ang_left c w)
  have h4 := key _ (sr_ang_right c w)
  rw [sr_diff]
  refine (sr_sub (sr_sub (sr_add h1 h2) h3) h4).trans (le_of_eq ?_)
  ring

private lemma sr_diff_const {ψ : Vec3 → ℝ} {B : ℝ} (h : ∀ x, |ψ x| ≤ B) (c w : Vec3) (σ : Sphere2) : |collDiff ψ c w σ.1| ≤ 4 * B := by
  rw [sr_diff]
  refine (sr_sub (sr_sub (sr_add (h _) (h _)) (h _)) (h _)).trans (le_of_eq ?_)
  ring

/-! ### The Maxwellian and Gaussian integrals -/

private lemma sr_maxw_eq (m θ : ℝ) (v : Vec3) :
    maxwellian m 0 θ v = m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by
  first
  | (unfold maxwellian; simp only [sub_zero, neg_div]; done)
  | (unfold maxwellian; simp only [sub_zero, neg_div, div_eq_mul_inv]; done)
  | (unfold maxwellian; simp only [sub_zero]; ring_nf; done)
  | (simp [maxwellian, neg_div]; done)

private lemma sr_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun w : Vec3 => Real.exp (-(b * ‖w‖ ^ 2))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 * b)⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have h2 : (2 * θ)⁻¹ = b := by
    rw [hθ, mul_inv, inv_inv]
    ring
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hθ0) _
  refine ((gauss_int hθ0).const_mul A⁻¹).congr (Eventually.of_forall fun w => ?_)
  show A⁻¹ * maxwellian 1 0 θ w = Real.exp (-(b * ‖w‖ ^ 2))
  rw [sr_maxw_eq, ← hA, one_mul, inv_mul_cancel_left₀ hA0.ne', div_eq_mul_inv, h2, mul_comm (‖w‖ ^ 2) b]

/-- A power of `⟨w⟩` is absorbed by a Gaussian. -/
private lemma sr_mom_le {b : ℝ} (hb : 0 < b) (n : ℕ) : ∃ D : ℝ, ∀ w : Vec3,
    ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2)) ≤ D * Real.exp (-(b / 2 * ‖w‖ ^ 2)) := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  refine ⟨(2 / b) ^ n * (n.factorial : ℝ) * Real.exp (b / 2), fun w => ?_⟩
  have h1 := sr_one_le_ang w
  have hs := sr_ang_sq w
  have hb2 : 0 < b / 2 := half_pos hb
  obtain ⟨s, hs'⟩ : ∃ s, s = b / 2 * ang w ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs']; exact mul_nonneg hb2.le (sq_nonneg _)
  have h2 := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ hs0 n)
  have h3 : ang w ^ n ≤ (ang w ^ 2) ^ n := pow_le_pow_left₀ (sr_ang_pos w).le (le_self_pow₀ h1 two_ne_zero) n
  have h4 : ang w ^ 2 = 2 / b * s := by
    rw [hs']
    have e : 2 / b * (b / 2 * ang w ^ 2) = b * b⁻¹ * ang w ^ 2 := by ring
    rw [e, mul_inv_cancel₀ hb.ne', one_mul]
  have h5 : ang w ^ n ≤ (2 / b) ^ n * (Real.exp s * (n.factorial : ℝ)) := by
    refine h3.trans ?_
    rw [h4, mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_pos two_pos hb).le n)
  have h6 : Real.exp s * Real.exp (-(b * ‖w‖ ^ 2)) = Real.exp (b / 2) * Real.exp (-(b / 2 * ‖w‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [hs', hs]
    ring
  calc ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2))
      ≤ (2 / b) ^ n * (Real.exp s * (n.factorial : ℝ)) * Real.exp (-(b * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = (2 / b) ^ n * (n.factorial : ℝ) * (Real.exp s * Real.exp (-(b * ‖w‖ ^ 2))) := by ring
    _ = (2 / b) ^ n * (n.factorial : ℝ) * Real.exp (b / 2) * Real.exp (-(b / 2 * ‖w‖ ^ 2)) := by rw [h6]; ring

private lemma sr_mom {b : ℝ} (hb : 0 < b) (n : ℕ) : Integrable (fun w : Vec3 => ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2))) := by
  obtain ⟨D, hD⟩ := sr_mom_le hb n
  have hc : Continuous fun w : Vec3 => ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2)) :=
    (sr_ang_cont.pow n).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg)
  refine ((sr_gauss (half_pos hb)).const_mul D).mono' hc.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  show ‖ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2))‖ ≤ D * Real.exp (-(b / 2 * ‖w‖ ^ 2))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sr_ang_pos w).le n) (Real.exp_pos _).le)]
  exact hD w

private lemma sr_dom {b : ℝ} (hb : 0 < b) (n : ℕ) (D : ℝ) :
    Integrable (fun p : Vec3 × Sphere2 => D * (ang p.1 ^ n * Real.exp (-(b * ‖p.1‖ ^ 2)))) ((volume : Measure Vec3).prod sphereProb) :=
  ((sr_mom hb n).comp_fst sphereProb).const_mul D

private lemma sr_int_of_le {b : ℝ} (hb : 0 < b) (n : ℕ) {f : Vec3 × Sphere2 → ℝ} (hf : Measurable f) {D : ℝ}
    (h : ∀ p, |f p| ≤ D * (ang p.1 ^ n * Real.exp (-(b * ‖p.1‖ ^ 2)))) : Integrable f ((volume : Measure Vec3).prod sphereProb) :=
  (sr_dom hb n D).mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact h p)

private lemma sr_int_le {b : ℝ} (hb : 0 < b) (n : ℕ) {f : Vec3 × Sphere2 → ℝ} {D : ℝ}
    (h : ∀ p, |f p| ≤ D * (ang p.1 ^ n * Real.exp (-(b * ‖p.1‖ ^ 2)))) :
    |∫ p, f p ∂((volume : Measure Vec3).prod sphereProb)| ≤ D * ∫ w : Vec3, ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2)) := by
  have e : (∫ p : Vec3 × Sphere2, D * (ang p.1 ^ n * Real.exp (-(b * ‖p.1‖ ^ 2))) ∂((volume : Measure Vec3).prod sphereProb)) =
      D * ∫ w : Vec3, ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2)) := by
    rw [integral_const_mul, integral_fun_fst (fun w : Vec3 => ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2))), probReal_univ, one_smul]
  rw [← e, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (sr_dom hb n D) (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact h p)

private lemma sr_mom_nonneg (b : ℝ) (n : ℕ) : 0 ≤ ∫ w : Vec3, ang w ^ n * Real.exp (-(b * ‖w‖ ^ 2)) :=
  integral_nonneg fun w => mul_nonneg (pow_nonneg (sr_ang_pos w).le n) (Real.exp_pos _).le

/-! ### Derivatives of the logarithm -/

private lemma sr_deriv_alg {τ τ' θ θ' ψ' π n P E X : ℝ} (hτ : τ ≠ 0) (hθ : θ ≠ 0) (hπ : π ≠ 0) :
    ((-τ' / τ ^ 2 * P + τ⁻¹ * (2 * π * θ' * (-(3 : ℝ) / 2) * (P / (2 * π * θ)))) * E +
        τ⁻¹ * P * (E * -(n * (-(2 * θ') / (2 * θ) ^ 2)))) * X + τ⁻¹ * P * E * (X * ψ') =
      τ⁻¹ * P * E * X * (-(τ' / τ) + (n * (2 * θ)⁻¹ - 3 / 2) * (θ' / θ) + ψ') := by
  field_simp
  ring

/-- The derivative of `M e^ψ` in one real variable. -/
private lemma sr_deriv_gas {τ θ ψ : ℝ → ℝ} {τ' θ' ψ' s : ℝ} (c : Vec3) (hτ : HasDerivAt τ τ' s) (hθ : HasDerivAt θ θ' s)
    (hψ : HasDerivAt ψ ψ' s) (hτ0 : 0 < τ s) (hθ0 : 0 < θ s) :
    deriv (fun r => maxwellian (τ r)⁻¹ 0 (θ r) c * Real.exp (ψ r)) s =
      maxwellian (τ s)⁻¹ 0 (θ s) c * Real.exp (ψ s) * (-(τ' / τ s) + (‖c‖ ^ 2 / (2 * θ s) - 3 / 2) * (θ' / θ s) + ψ') := by
  have h2π : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hP0 : 2 * Real.pi * θ s ≠ 0 := (mul_pos h2π hθ0).ne'
  have e : (fun r => maxwellian (τ r)⁻¹ 0 (θ r) c * Real.exp (ψ r)) =
      fun r => (τ r)⁻¹ * (2 * Real.pi * θ r) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖c‖ ^ 2 * (2 * θ r)⁻¹)) * Real.exp (ψ r) := by
    funext r
    rw [sr_maxw_eq, div_eq_mul_inv (‖c‖ ^ 2)]
  have h1 : HasDerivAt (fun r => (τ r)⁻¹) (-τ' / τ s ^ 2) s := hτ.fun_inv hτ0.ne'
  have h2 : HasDerivAt (fun r => (2 * Real.pi * θ r) ^ (-(3 : ℝ) / 2))
      (2 * Real.pi * θ' * (-(3 : ℝ) / 2) * (2 * Real.pi * θ s) ^ (-(3 : ℝ) / 2 - 1)) s :=
    (hθ.const_mul (2 * Real.pi)).rpow_const (Or.inl hP0)
  have h3 : HasDerivAt (fun r => (2 * θ r)⁻¹) (-(2 * θ') / (2 * θ s) ^ 2) s :=
    (hθ.const_mul 2).fun_inv (mul_pos two_pos hθ0).ne'
  have h4 : HasDerivAt (fun r => Real.exp (-(‖c‖ ^ 2 * (2 * θ r)⁻¹)))
      (Real.exp (-(‖c‖ ^ 2 * (2 * θ s)⁻¹)) * -(‖c‖ ^ 2 * (-(2 * θ') / (2 * θ s) ^ 2))) s := ((h3.const_mul (‖c‖ ^ 2)).fun_neg).exp
  have h5 := ((h1.fun_mul h2).fun_mul h4).fun_mul hψ.exp
  rw [e, h5.deriv, sr_maxw_eq, div_eq_mul_inv (‖c‖ ^ 2), Real.rpow_sub_one hP0]
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * Real.pi * θ s) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(‖c‖ ^ 2 * (2 * θ s)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (ψ s) := ⟨_, rfl⟩
  rw [← hP, ← hE, ← hX]
  exact sr_deriv_alg hτ0.ne' hθ0.ne' Real.pi_pos.ne'

private lemma sr_inner (c : Vec3) : inner ℝ c (e1 : Vec3) = c 0 := by
  first
  | (unfold e1 BoltzmannRelaxation.stdBasis; rw [EuclideanSpace.inner_single_right]; simp; done)
  | (simp [e1, BoltzmannRelaxation.stdBasis, EuclideanSpace.inner_single_right]; done)
  | (simp [e1, BoltzmannRelaxation.stdBasis, PiLp.inner_apply, Fin.sum_univ_three]; done)
  | (simp [e1, EuclideanSpace.inner_single_right]; done)
  | (simp [e1, PiLp.inner_apply, Fin.sum_univ_three]; done)

/-- The derivative of `M e^ψ` in the direction of the first coordinate. -/
private lemma sr_fderiv_gas (m : ℝ) {θ : ℝ} {ψ : Vec3 → ℝ} {c : Vec3} (hψ : DifferentiableAt ℝ ψ c) :
    fderiv ℝ (fun x => maxwellian m 0 θ x * Real.exp (ψ x)) c e1 =
      maxwellian m 0 θ c * Real.exp (ψ c) * (-(c 0 / θ) + fderiv ℝ ψ c e1) := by
  obtain ⟨A, hA⟩ : ∃ A, A = m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have e : (fun x : Vec3 => maxwellian m 0 θ x * Real.exp (ψ x)) =
      fun x => A * Real.exp (-(2 * θ)⁻¹ * ‖x‖ ^ 2 + ψ x) := by
    funext x
    rw [sr_maxw_eq, ← hA, mul_assoc, ← Real.exp_add]
    refine congrArg (fun z => A * Real.exp z) ?_
    rw [div_eq_mul_inv]
    ring
  have h1 : HasFDerivAt (fun x : Vec3 => ‖x‖ ^ 2) (2 • (innerSL ℝ c)) c := (hasStrictFDerivAt_norm_sq c).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Vec3 => -(2 * θ)⁻¹ * ‖x‖ ^ 2 + ψ x)
      (-(2 * θ)⁻¹ • (2 • (innerSL ℝ c)) + fderiv ℝ ψ c) c := (h1.const_mul (-(2 * θ)⁻¹)).fun_add hψ.hasFDerivAt
  have h3 := h2.exp.const_mul A
  have e2 : A * Real.exp (-(2 * θ)⁻¹ * ‖c‖ ^ 2 + ψ c) = maxwellian m 0 θ c * Real.exp (ψ c) := (congrFun e c).symm
  have h4 : (2 • (innerSL ℝ c)) (e1 : Vec3) = 2 * c 0 := by
    have h : (2 • (innerSL ℝ c)) (e1 : Vec3) = 2 • (innerSL ℝ c (e1 : Vec3)) := by
      first
      | rfl
      | rw [ContinuousLinearMap.smul_apply]
    rw [h, innerSL_apply_apply, sr_inner, two_smul, two_mul]
  have h5 : ∀ (a₁ a₂ a₃ : ℝ), (a₁ • (a₂ • (a₃ • (2 • (innerSL ℝ c)) + fderiv ℝ ψ c))) (e1 : Vec3) =
      a₁ * (a₂ * (a₃ * (2 • (innerSL ℝ c)) (e1 : Vec3) + fderiv ℝ ψ c e1)) := fun a₁ a₂ a₃ => by
    first
    | rfl
    | rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [e, h3.fderiv, h5, h4, ← mul_assoc, e2]
  have e3 : -(2 * θ)⁻¹ * (2 * c 0) = -(c 0 / θ) := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [e3]

/-! ### The cut-off -/

private lemma sr_trans_diff {x : ℝ} : DifferentiableAt ℝ Real.smoothTransition x := by
  first
  | exact (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
  | exact (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)

private lemma sr_trans_bound : ∃ M ≥ (0 : ℝ), ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) := by
    first
    | exact ContDiff.continuous_deriv_one (Real.smoothTransition.contDiff (n := 1))
    | exact ContDiff.continuous_deriv (Real.smoothTransition.contDiff (n := 1)) (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  rcases lt_or_ge x 0 with h | h
  · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [e.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · rcases lt_or_ge 1 x with h' | h'
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h'] with z hz
        exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
      rw [e.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · have h1 := hM x ⟨h, h'⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)

private lemma sr_cut_one {F : Approx} (hR : 0 < F.Rs) {c : Vec3} (hc : ‖c‖ ≤ F.Rs) (t y : ℝ) : F.ψ t y c = F.ψ₀ t y c := by
  have h : ‖c‖ / F.Rs ≤ 1 := (div_le_one hR).2 hc
  show Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c = F.ψ₀ t y c
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h]), one_mul]

private lemma sr_cut_le (F : Approx) (t y : ℝ) (c : Vec3) : |F.ψ t y c| ≤ |F.ψ₀ t y c| := by
  show |Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c| ≤ |F.ψ₀ t y c|
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

private lemma sr_cut_near {F : Approx} (hR : 0 < F.Rs) {c : Vec3} (hc : ‖c‖ < F.Rs) (t y : ℝ) : F.ψ t y =ᶠ[𝓝 c] F.ψ₀ t y := by
  have h : ∀ᶠ x : Vec3 in 𝓝 c, ‖x‖ < F.Rs := continuous_norm.continuousAt.eventually (Iio_mem_nhds hc)
  exact h.mono fun x hx => sr_cut_one hR hx.le t y

/-- The derivative in `c` of the function with the cut-off. -/
private lemma sr_cut_fderiv {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |deriv Real.smoothTransition x| ≤ M) {F : Approx} (hR : 1 ≤ F.Rs) {t y : ℝ}
    {c : Vec3} (hd : DifferentiableAt ℝ (F.ψ₀ t y) c) :
    DifferentiableAt ℝ (F.ψ t y) c ∧ ‖fderiv ℝ (F.ψ t y) c‖ ≤ ‖fderiv ℝ (F.ψ₀ t y) c‖ + M * |F.ψ₀ t y c| := by
  have hR0 : 0 < F.Rs := lt_of_lt_of_le one_pos hR
  rcases lt_or_ge ‖c‖ F.Rs with h | h
  · have e := sr_cut_near hR0 h t y
    refine ⟨hd.congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq]
    exact le_add_of_nonneg_right (mul_nonneg hM0 (abs_nonneg _))
  · have hc0 : c ≠ 0 := norm_pos_iff.1 (hR0.trans_le h)
    have h1 : HasFDerivAt (fun x : Vec3 => ‖x‖) (fderiv ℝ (fun x : Vec3 => ‖x‖) c) c :=
      ((contDiffAt_norm ℝ hc0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have h1n : ‖fderiv ℝ (fun x : Vec3 => ‖x‖) c‖ ≤ 1 := by
      have h' := norm_fderiv_le_of_lipschitz ℝ (f := fun x : Vec3 => ‖x‖) (x₀ := c) (C := 1) lipschitzWith_one_norm
      simpa using h'
    have h2 : HasFDerivAt (fun x : Vec3 => 2 - ‖x‖ * F.Rs⁻¹) (-(F.Rs⁻¹ • fderiv ℝ (fun x : Vec3 => ‖x‖) c)) c :=
      (h1.mul_const F.Rs⁻¹).const_sub 2
    have h3 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - ‖c‖ * F.Rs⁻¹)) (2 - ‖c‖ * F.Rs⁻¹) :=
      sr_trans_diff.hasDerivAt
    have h4 := h3.comp_hasFDerivAt c h2
    have h5 := h4.fun_mul hd.hasFDerivAt
    have e : F.ψ t y = fun x : Vec3 => (Real.smoothTransition ∘ fun x : Vec3 => 2 - ‖x‖ * F.Rs⁻¹) x * F.ψ₀ t y x := by
      funext x
      show Real.smoothTransition (2 - ‖x‖ / F.Rs) * F.ψ₀ t y x = Real.smoothTransition (2 - ‖x‖ * F.Rs⁻¹) * F.ψ₀ t y x
      rw [div_eq_mul_inv]
    rw [e]
    refine ⟨h5.differentiableAt, ?_⟩
    rw [h5.fderiv]
    have hi : F.Rs⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have hi0 : 0 ≤ F.Rs⁻¹ := (inv_pos.2 hR0).le
    have k1 : ‖(Real.smoothTransition ∘ fun x : Vec3 => 2 - ‖x‖ * F.Rs⁻¹) c • fderiv ℝ (F.ψ₀ t y) c‖ ≤ ‖fderiv ℝ (F.ψ₀ t y) c‖ := by
      rw [norm_smul, Function.comp_apply, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    have k2 : ‖F.ψ₀ t y c • (deriv Real.smoothTransition (2 - ‖c‖ * F.Rs⁻¹) • -(F.Rs⁻¹ • fderiv ℝ (fun x : Vec3 => ‖x‖) c))‖ ≤
        M * |F.ψ₀ t y c| := by
      rw [norm_smul, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hi0, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      have k3 : F.Rs⁻¹ * ‖fderiv ℝ (fun x : Vec3 => ‖x‖) c‖ ≤ 1 := mul_le_one₀ hi (norm_nonneg _) h1n
      have k4 : |deriv Real.smoothTransition (2 - ‖c‖ * F.Rs⁻¹)| * (F.Rs⁻¹ * ‖fderiv ℝ (fun x : Vec3 => ‖x‖) c‖) ≤ M * 1 :=
        mul_le_mul (hM _) k3 (mul_nonneg hi0 (norm_nonneg _)) hM0
      rw [mul_one] at k4
      exact mul_le_mul_of_nonneg_right k4 (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add k1 k2)

/-- The three sections of a function of class `C¹` of `((t, y), c)`. -/
private lemma sr_sections {f : ℝ → ℝ → Vec3 → ℝ} {t y : ℝ} {c : Vec3}
    (h : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) ((t, y), c)) :
    DifferentiableAt ℝ (fun s => f s y c) t ∧ DifferentiableAt ℝ (fun z => f t z c) y ∧ DifferentiableAt ℝ (f t y) c := by
  have h' := h.differentiableAt one_ne_zero
  have d1 : DifferentiableAt ℝ (fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) t :=
    (differentiableAt_id.prodMk (differentiableAt_const y)).prodMk (differentiableAt_const c)
  have d2 : DifferentiableAt ℝ (fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) y :=
    ((differentiableAt_const t).prodMk differentiableAt_id).prodMk (differentiableAt_const c)
  have d3 : DifferentiableAt ℝ (fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) c :=
    (differentiableAt_const (t, y)).prodMk differentiableAt_id
  exact ⟨DifferentiableAt.comp t (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) h' d1,
    DifferentiableAt.comp y (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) h' d2,
    DifferentiableAt.comp c (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) h' d3⟩

/-! ### The error divided by `F` -/

/-- The transport term of `log F`, with the cut-off. -/
private noncomputable def srLin (F : Approx) (t y : ℝ) (c : Vec3) : ℝ :=
  -(Series.drift F.τ (F.ρ t y) t y c / F.τ t y) + (‖c‖ ^ 2 / (2 * F.θ t y) - 3 / 2) * (Series.drift F.θ (F.ρ t y) t y c / F.θ t y)
    + Series.drift (fun s z => F.ψ s z c) (F.ρ t y) t y c
    + Series.drift F.u (F.ρ t y) t y c * (c 0 / F.θ t y - fderiv ℝ (F.ψ t y) c e1)

/-- The collision term divided by `F`. -/
private noncomputable def srInt (F : Approx) (t y : ℝ) (c : Vec3) : ℝ :=
  ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * (F.gas t y p.1 * (Real.exp (collDiff (F.ψ t y) c p.1 p.2.1) - 1)) ∂((volume : Measure Vec3).prod sphereProb)

private lemma sr_box {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    0 < F.τ t y ∧ 0 < F.θ t y ∧ |F.ρ t y| ≤ k.K := by
  have hKi : 0 < k.K⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hF.good.one_le_K)
  have h1 := (hF.box_τ t ht y).1
  have hτ := hKi.trans_le h1
  refine ⟨hτ, hKi.trans_le (hF.box_θ t ht y).1, ?_⟩
  show |(F.τ t y)⁻¹| ≤ k.K
  rw [abs_of_pos (inv_pos.2 hτ)]
  have h := inv_anti₀ hKi h1
  rwa [inv_inv] at h

private lemma sr_residual {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) (hR : 1 ≤ F.Rs) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) : F.residual t y c = F.gas t y c * (srLin F t y c - srInt F t y c) := by
  obtain ⟨M, hM0, hM⟩ := sr_trans_bound
  obtain ⟨hτ0, hθ0, -⟩ := sr_box hF ht y
  obtain ⟨a1, a2⟩ := mix_sections ((hF.smooth_τ t ht y).differentiableAt two_ne_zero)
  obtain ⟨b1, b2⟩ := mix_sections ((hF.smooth_θ t ht y).differentiableAt two_ne_zero)
  have hE : ExpBound k.K ε k.q F (t, y) := (hF.ψ_near t ht y).self_of_nhds
  obtain ⟨s1, s2, s3⟩ := sr_sections (f := F.ψ₀) (hE c).1
  have s1' : DifferentiableAt ℝ (fun s => F.ψ s y c) t := s1.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))
  have s2' : DifferentiableAt ℝ (fun z => F.ψ t z c) y := s2.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))
  have s3' := (sr_cut_fderiv hM0 hM hR s3).1
  have g1 : deriv (fun s => F.gas s y c) t = F.gas t y c * (-(deriv (fun s => F.τ s y) t / F.τ t y) +
      (‖c‖ ^ 2 / (2 * F.θ t y) - 3 / 2) * (deriv (fun s => F.θ s y) t / F.θ t y) + deriv (fun s => F.ψ s y c) t) :=
    sr_deriv_gas (τ := fun s => F.τ s y) (θ := fun s => F.θ s y) (ψ := fun s => F.ψ s y c) c a1.hasDerivAt b1.hasDerivAt s1'.hasDerivAt hτ0 hθ0
  have g2 : deriv (fun z => F.gas t z c) y = F.gas t y c * (-(deriv (F.τ t) y / F.τ t y) +
      (‖c‖ ^ 2 / (2 * F.θ t y) - 3 / 2) * (deriv (F.θ t) y / F.θ t y) + deriv (fun z => F.ψ t z c) y) :=
    sr_deriv_gas (τ := F.τ t) (θ := F.θ t) (ψ := fun z => F.ψ t z c) c a2.hasDerivAt b2.hasDerivAt s2'.hasDerivAt hτ0 hθ0
  have g3 : fderiv ℝ (F.gas t y) c e1 = F.gas t y c * (-(c 0 / F.θ t y) + fderiv ℝ (F.ψ t y) c e1) :=
    sr_fderiv_gas (F.ρ t y) (θ := F.θ t y) (ψ := F.ψ t y) s3'
  have g4 : Q (F.gas t y) c = F.gas t y c * srInt F t y c := (coll_form hF ht y c).2
  have e0 : F.residual t y c = deriv (fun s => F.gas s y c) t + F.ρ t y * c 0 * deriv (fun z => F.gas t z c) y
      - (deriv (fun s => F.u s y) t + c 0 * (F.ρ t y * deriv (F.u t) y)) * fderiv ℝ (F.gas t y) c e1 - Q (F.gas t y) c := rfl
  have e1' : srLin F t y c = -((deriv (fun s => F.τ s y) t + F.ρ t y * c 0 * deriv (F.τ t) y) / F.τ t y)
      + (‖c‖ ^ 2 / (2 * F.θ t y) - 3 / 2) * ((deriv (fun s => F.θ s y) t + F.ρ t y * c 0 * deriv (F.θ t) y) / F.θ t y)
      + (deriv (fun s => F.ψ s y c) t + F.ρ t y * c 0 * deriv (fun z => F.ψ t z c) y)
      + (deriv (fun s => F.u s y) t + F.ρ t y * c 0 * deriv (F.u t) y) * (c 0 / F.θ t y - fderiv ℝ (F.ψ t y) c e1) := rfl
  rw [e0, e1', g1, g2, g3, g4]
  ring

/-! ### All velocities: the error is of the order `ε` -/

private lemma sr_large {K : ℝ} (hK : 1 ≤ K) (C₀ : ℝ) {q p : ℕ} (hq : p + 3 ≤ q) : ∃ C ≥ (1 : ℝ), ∀ kk : Consts, kk.Same K C₀ q →
    ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), IsPre kk T ε U F → 1 ≤ F.Rs → (∀ t ∈ Icc 0 (T / ε), ∀ y, ExpBound K ε p F (t, y)) →
      ∀ t ∈ Icc 0 (T / ε), ∀ y c, |srLin F t y c - srInt F t y c| ≤ C * ε * ang c ^ q := by
  obtain ⟨M, hM0, hM⟩ := sr_trans_bound
  obtain ⟨C₁, hC₁, β, hβ, H⟩ := pre_gas K C₀ q
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ w : Vec3, ang w ^ (p + 1) * Real.exp (-(β * ‖w‖ ^ 2)) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact sr_mom_nonneg β (p + 1)
  have hE := norm_nonneg (e1 : Vec3)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = 2 * K ^ 2 * (K + 2 * K ^ 2 + 1 + K + (1 + M) * K * ‖(e1 : Vec3)‖) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = 2 * (C₁ * Real.exp (4 * C₁) * (4 * K)) * J := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hx := Real.exp_pos (4 * C₁)
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  refine ⟨1 + A₁ + A₂, by linarith only [hA₁0, hA₂0], fun kk hkk T ε U F hF hR hB t ht y c => ?_⟩
  have hε := hF.ε_pos
  have hkK : kk.K = K := hkk.1
  obtain ⟨hτ0, hθ0, hρ⟩ := sr_box hF ht y
  have ha := sr_one_le_ang c
  have ha0 := (sr_ang_pos c).le
  have hap : 0 ≤ ang c ^ p := pow_nonneg ha0 p
  have hpt := (H kk hkk T ε U F hF t ht y).self_of_nhds
  have hψ : ∀ x : Vec3, |F.ψ t y x| ≤ K * ε * ang x ^ p := by
    intro x
    have h1 := (hB t ht y x).2.1
    have h2 := norm_nonneg (fderiv ℝ (F.ψ₀ t y) x)
    have h3 : |F.ψ₀ t y x| + ‖fderiv ℝ (F.ψ₀ t y) x‖ ≤ K * ε * ang x ^ p := h1
    exact (sr_cut_le F t y x).trans (by linarith only [h2, h3])
  -- the linear part
  have hlin : |srLin F t y c| ≤ A₁ * ε * ang c ^ (p + 3) := by
    have b1 := (hF.box_τ t ht y).1
    have b2 := (hF.box_θ t ht y).1
    obtain ⟨t1, t2⟩ := hF.first_τ t ht y
    obtain ⟨t3, t4⟩ := hF.first_θ t ht y
    obtain ⟨t5, t6⟩ := hF.first_u t ht y
    rw [hkK] at b1 b2 t1 t2 t3 t4 t5 t6 hρ
    have hc := sr_coord c
    have d0 : ∀ x y' : ℝ, |x| ≤ K * ε → |y'| ≤ K * ε → |x + F.ρ t y * c 0 * y'| ≤ 2 * K ^ 2 * ε * ang c := by
      intro x y' h1 h2
      have h1' : |x| ≤ K * ε * 1 := by rwa [mul_one]
      have h2' : |y'| ≤ K * ε * 1 := by rwa [mul_one]
      have h := sr_drift_real hK ha hε.le zero_le_one hρ hc h1' h2'
      rwa [mul_one] at h
    obtain ⟨hd, h1, h2, h3⟩ := hB t ht y c
    have h1' : |F.ψ₀ t y c| + ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ K * ε * ang c ^ p := h1
    have h2' : |deriv (fun s => F.ψ₀ s y c) t| ≤ K * ε ^ 2 * ang c ^ p := h2
    have h3' : |deriv (fun z => F.ψ₀ t z c) y| ≤ K * ε ^ 2 * ang c ^ p := h3
    obtain ⟨s1, s2, s3⟩ := sr_sections (f := F.ψ₀) hd
    have hχ : |Real.smoothTransition (2 - ‖c‖ / F.Rs)| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hee : K * ε ^ 2 * ang c ^ p ≤ K * ε * ang c ^ p := by
      have h4 : ε ^ 2 ≤ ε := by
        have h5 := mul_le_mul_of_nonneg_left hF.ε_le hε.le
        rw [pow_two]
        linarith only [h5]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK0.le) hap
    have r1 : |deriv (fun s => F.ψ s y c) t| ≤ K * ε * ang c ^ p := by
      have e : deriv (fun s => F.ψ s y c) t = Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun s => F.ψ₀ s y c) t :=
        (s1.hasDerivAt.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))).deriv
      rw [e]
      refine (sr_mul hχ h2').trans ?_
      rw [one_mul]
      exact hee
    have r2 : |deriv (fun z => F.ψ t z c) y| ≤ K * ε * ang c ^ p := by
      have e : deriv (fun z => F.ψ t z c) y = Real.smoothTransition (2 - ‖c‖ / F.Rs) * deriv (fun z => F.ψ₀ t z c) y :=
        (s2.hasDerivAt.const_mul (Real.smoothTransition (2 - ‖c‖ / F.Rs))).deriv
      rw [e]
      refine (sr_mul hχ h3').trans ?_
      rw [one_mul]
      exact hee
    have r3 : |fderiv ℝ (F.ψ t y) c e1| ≤ (1 + M) * K * ang c ^ p * ‖(e1 : Vec3)‖ := by
      have k1 := (sr_cut_fderiv hM0 hM hR s3).2
      have k2 := abs_nonneg (F.ψ₀ t y c)
      have k3 := norm_nonneg (fderiv ℝ (F.ψ₀ t y) c)
      have k4 : K * ε * ang c ^ p ≤ K * ang c ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK0.le hF.ε_le) hap
      have k5 : M * |F.ψ₀ t y c| ≤ M * (K * ang c ^ p) := mul_le_mul_of_nonneg_left (by linarith only [h1', k3, k4]) hM0
      have k6 : ‖fderiv ℝ (F.ψ t y) c‖ ≤ (1 + M) * K * ang c ^ p := by linarith only [k1, k2, k4, k5, h1']
      have k7 := ContinuousLinearMap.le_opNorm (fderiv ℝ (F.ψ t y) c) (e1 : Vec3)
      rw [Real.norm_eq_abs] at k7
      exact k7.trans (mul_le_mul_of_nonneg_right k6 hE)
    have hn : ‖c‖ ^ 2 ≤ ang c ^ 2 := by
      have h := sr_ang_sq c
      linarith only [h]
    rw [hA₁]
    exact sr_lin_real hK ha hε.le hF.ε_le hM0 hE b1 b2 (sq_nonneg _) hn hc (d0 _ _ t1 t2) (d0 _ _ t3 t4)
      (sr_drift_real hK ha hε.le hap hρ hc r1 r2) (d0 _ _ t5 t6) r3
  -- the collision term
  have hint : |srInt F t y c| ≤ A₂ * ε * ang c ^ (p + 1) := by
    have hKε : 0 ≤ K * ε := mul_nonneg hK0.le hε.le
    have h1 := sr_int_le hβ (p + 1) (f := fun r : Vec3 × Sphere2 =>
      ‖c - r.1‖ * (F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1)))
      (D := 2 * (C₁ * Real.exp (4 * C₁) * (4 * (K * ε))) * ang c ^ (p + 1)) (fun r => by
        refine sr_combine (norm_nonneg _) (sr_rel c r.1) ?_
        have k1 := sr_exp_sub (sr_diff_const (fun x => (hpt x).2.2.1) c r.1 r.2)
        have k2 := sr_diff_pow hKε hψ c r.1 r.2
        have k3 := k1.trans (mul_le_mul_of_nonneg_left k2 hx.le)
        have k4 : |F.gas t y r.1| ≤ C₁ * Real.exp (-(β * ‖r.1‖ ^ 2)) := by
          rw [abs_of_pos (hpt r.1).2.1]
          exact (hpt r.1).2.2.2.1
        refine (sr_mul k4 k3).trans (le_of_eq ?_)
        ring)
    refine h1.trans (le_of_eq ?_)
    rw [hA₂, hJ]
    ring
  have w1 : ang c ^ (p + 3) ≤ ang c ^ q := pow_le_pow_right₀ ha hq
  have w2 : ang c ^ (p + 1) ≤ ang c ^ q := pow_le_pow_right₀ ha (by omega)
  have w3 := mul_le_mul_of_nonneg_left w1 (mul_nonneg hA₁0 hε.le)
  have w4 := mul_le_mul_of_nonneg_left w2 (mul_nonneg hA₂0 hε.le)
  have w5 : 0 ≤ ε * ang c ^ q := mul_nonneg hε.le (pow_nonneg ha0 q)
  have w6 := sr_sub hlin hint
  linarith only [w3, w4, w5, w6]

/-! ### Velocities below the cut-off: the orders `1, …, k + 1` cancel -/

private lemma sr_drift_scale (f : ℝ → ℝ → ℝ) (ρ ε t y : ℝ) (c : Vec3) :
    Series.drift (fun s z => f (ε * s) (ε * z)) ρ t y c = ε * Series.drift f ρ (ε * t) (ε * y) c := by
  have h1 : deriv (fun s => f (ε * s) (ε * y)) t = ε * deriv (fun s => f s (ε * y)) (ε * t) := by
    have h := deriv_comp_mul_left ε (fun s => f s (ε * y)) t
    rwa [smul_eq_mul] at h
  have h2 : deriv (fun z => f (ε * t) (ε * z)) y = ε * deriv (f (ε * t)) (ε * y) := by
    have h := deriv_comp_mul_left ε (f (ε * t)) y
    rwa [smul_eq_mul] at h
  show deriv (fun s => f (ε * s) (ε * y)) t + ρ * c 0 * deriv (fun z => f (ε * t) (ε * z)) y =
    ε * (deriv (fun s => f s (ε * y)) (ε * t) + ρ * c 0 * deriv (f (ε * t)) (ε * y))
  rw [h1, h2]
  ring

/-- Where the cut-off is one, the transport term is the one of the series, with the factor `ε`. -/
private lemma sr_lin_eq (X : Series) (k : ℕ) {ε Rs : ℝ} (hR : 0 < Rs) (t y : ℝ) {c : Vec3} (hc : ‖c‖ < Rs) :
    srLin (X.approx k (k + 1) ε Rs) t y c = ε * X.transport k ε (ε * t) (ε * y) c := by
  obtain ⟨F, hF⟩ : ∃ F, F = X.approx k (k + 1) ε Rs := ⟨_, rfl⟩
  have hRs : F.Rs = Rs := by rw [hF]; rfl
  have hR' : 0 < F.Rs := by rw [hRs]; exact hR
  have hc' : ‖c‖ < F.Rs := by rw [hRs]; exact hc
  have e1' : (fun s z => F.ψ s z c) = fun s z => (fun s z => X.ψs (k + 1) ε s z c) (ε * s) (ε * z) := by
    funext s z
    rw [sr_cut_one hR' hc'.le s z, hF]
    rfl
  have e2 : fderiv ℝ (F.ψ t y) c = fderiv ℝ (X.ψs (k + 1) ε (ε * t) (ε * y)) c := by
    rw [(sr_cut_near hR' hc' t y).fderiv_eq, hF]
    rfl
  have h1 : Series.drift F.τ (F.ρ t y) t y c = ε * Series.drift (X.τs k ε) (X.τs k ε (ε * t) (ε * y))⁻¹ (ε * t) (ε * y) c := by
    rw [hF]
    exact sr_drift_scale (X.τs k ε) _ ε t y c
  have h2 : Series.drift F.θ (F.ρ t y) t y c = ε * Series.drift (X.θs k ε) (X.τs k ε (ε * t) (ε * y))⁻¹ (ε * t) (ε * y) c := by
    rw [hF]
    exact sr_drift_scale (X.θs k ε) _ ε t y c
  have h3 : Series.drift F.u (F.ρ t y) t y c = ε * Series.drift (X.us k ε) (X.τs k ε (ε * t) (ε * y))⁻¹ (ε * t) (ε * y) c := by
    rw [hF]
    exact sr_drift_scale (X.us k ε) _ ε t y c
  have h4 : Series.drift (fun s z => F.ψ s z c) (F.ρ t y) t y c =
      ε * Series.drift (fun s z => X.ψs (k + 1) ε s z c) (X.τs k ε (ε * t) (ε * y))⁻¹ (ε * t) (ε * y) c := by
    rw [e1', hF]
    exact sr_drift_scale (fun s z => X.ψs (k + 1) ε s z c) _ ε t y c
  have e3 : F.τ t y = X.τs k ε (ε * t) (ε * y) := by rw [hF]; rfl
  have e4 : F.θ t y = X.θs k ε (ε * t) (ε * y) := by rw [hF]; rfl
  rw [← hF]
  unfold srLin Series.transport
  rw [h1, h2, h3, h4, e2, e3, e4]
  ring

/-- Where all four velocities are below the cut-off, the exponents are the ones of the series. -/
private lemma sr_coll_eq (X : Series) (k : ℕ) {ε Rs : ℝ} (hR : 0 < Rs) (t y : ℝ) {c w : Vec3} (hc : ‖c‖ ≤ Rs / 2) (hw : ‖w‖ ≤ Rs / 2)
    (σ : Sphere2) :
    X.ψs (k + 1) ε (ε * t) (ε * y) w = (X.approx k (k + 1) ε Rs).ψ t y w ∧
      collDiff (X.ψs (k + 1) ε (ε * t) (ε * y)) c w σ.1 = collDiff ((X.approx k (k + 1) ε Rs).ψ t y) c w σ.1 ∧
      X.coll k ε (ε * t) (ε * y) c w σ =
        (X.approx k (k + 1) ε Rs).gas t y w * (Real.exp (collDiff ((X.approx k (k + 1) ε Rs).ψ t y) c w σ.1) - 1) := by
  have key : ∀ x : Vec3, ‖x‖ ≤ Rs → X.ψs (k + 1) ε (ε * t) (ε * y) x = (X.approx k (k + 1) ε Rs).ψ t y x := fun x hx =>
    (sr_cut_one (F := X.approx k (k + 1) ε Rs) hR hx t y).symm
  have hen := sr_energy c w σ
  have hn1 := sq_nonneg ‖vPost c w σ.1‖
  have hn2 := sq_nonneg ‖wPost c w σ.1‖
  have hc2 : ‖c‖ ^ 2 ≤ (Rs / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
  have hw2 : ‖w‖ ^ 2 ≤ (Rs / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hRR := sq_nonneg Rs
  have v1 : ‖vPost c w σ.1‖ ≤ Rs := le_of_sq_le_sq (by linarith only [hen, hn2, hc2, hw2, hRR]) hR.le
  have v2 : ‖wPost c w σ.1‖ ≤ Rs := le_of_sq_le_sq (by linarith only [hen, hn1, hc2, hw2, hRR]) hR.le
  have k1 := key w (by linarith only [hw, hR])
  have k2 : collDiff (X.ψs (k + 1) ε (ε * t) (ε * y)) c w σ.1 = collDiff ((X.approx k (k + 1) ε Rs).ψ t y) c w σ.1 := by
    rw [sr_diff, sr_diff, key _ v1, key _ v2, key c (by linarith only [hc, hR]), k1]
  refine ⟨k1, k2, ?_⟩
  have e : X.coll k ε (ε * t) (ε * y) c w σ = maxwellian (X.τs k ε (ε * t) (ε * y))⁻¹ 0 (X.θs k ε (ε * t) (ε * y)) w *
      Real.exp (X.ψs (k + 1) ε (ε * t) (ε * y) w) * (Real.exp (collDiff (X.ψs (k + 1) ε (ε * t) (ε * y)) c w σ.1) - 1) := rfl
  rw [e, k1, k2]
  rfl

/-- The sum of the integrals of the orders `1, …, k + 1`. -/
private lemma sr_order {α : Type*} [MeasurableSpace α] {μ : Measure α} (k : ℕ) (ε : ℝ) (a : ℕ → α → ℝ)
    (hi : ∀ j ≤ k + 1, Integrable (a j) μ) (h0 : ∀ p, a 0 p = 0) :
    Integrable (fun p => ∑ j ∈ Finset.range (k + 2), ε ^ j * a j p) μ ∧
      ε * ∑ j ∈ Finset.range (k + 1), ε ^ j * ∫ p, a (j + 1) p ∂μ = ∫ p, ∑ j ∈ Finset.range (k + 2), ε ^ j * a j p ∂μ := by
  have hi' : ∀ j ∈ Finset.range (k + 2), Integrable (fun p => ε ^ j * a j p) μ := fun j hj =>
    (hi j (by have := Finset.mem_range.1 hj; omega)).const_mul (ε ^ j)
  refine ⟨integrable_finsetSum _ hi', ?_⟩
  have h1 : (∫ p, a 0 p ∂μ) = 0 := by simp only [h0, integral_zero]
  rw [integral_finsetSum _ hi', Finset.sum_range_succ' _ (k + 1), integral_const_mul, h1, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, pow_succ]
  ring

/-- The remainder at one partner `w`: `H` is the integrand, `S` the sum of its orders, `G₀` the common Gaussian, `G₁` its square root and `e = ε^{k+2}`. -/
private lemma sr_far {H S C₁ C₂ X W e G₀ G₁ : ℝ} (hW : 0 ≤ W) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁) (hG₁ : 0 ≤ G₁)
    (hH : |H| ≤ C₁ * G₀ * X) (hS : |S| ≤ C₂ * W * G₀) (hW1 : 1 ≤ W) (hG : G₀ = G₁ * G₁) (he : G₁ ≤ e) :
    |H - S| ≤ (C₁ * X + C₂) * e * W * G₁ := by
  have h1 := sr_sub hH hS
  have h2 : G₁ * G₁ ≤ e * G₁ := mul_le_mul_of_nonneg_right he hG₁
  have hG0 : 0 ≤ G₀ := by rw [hG]; exact mul_nonneg hG₁ hG₁
  have h3 : C₁ * G₀ * X ≤ C₁ * X * W * G₀ := by
    have h := mul_le_mul_of_nonneg_left hW1 (mul_nonneg (mul_nonneg hC₁ hG0) hX)
    linarith only [h]
  have h4 : 0 ≤ (C₁ * X + C₂) * W := mul_nonneg (add_nonneg (mul_nonneg hC₁ hX) hC₂) hW
  calc |H - S| ≤ (C₁ * X + C₂) * W * G₀ := by linarith only [h1, h3]
    _ ≤ (C₁ * X + C₂) * W * (e * G₁) := by
        rw [hG]
        exact mul_le_mul_of_nonneg_left h2 h4
    _ = (C₁ * X + C₂) * e * W * G₁ := by ring

private lemma sr_sum_le {k : ℕ} {ε B : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {g : ℕ → ℝ} (hg : ∀ j ≤ k + 1, |g j| ≤ B) :
    |∑ j ∈ Finset.range (k + 2), ε ^ j * g j| ≤ ((k : ℝ) + 2) * B := by
  have h1 : ∀ j ∈ Finset.range (k + 2), |ε ^ j * g j| ≤ B := by
    intro j hj
    have h2 : |ε ^ j| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hε j)]
      exact pow_le_one₀ hε hε1
    have h3 := sr_mul h2 (hg j (by have := Finset.mem_range.1 hj; omega))
    rwa [one_mul] at h3
  have h4 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h1)
  rw [Finset.card_range, nsmul_eq_mul] at h4
  refine h4.trans (le_of_eq ?_)
  push_cast
  ring

private lemma sr_small {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ q₁ : ℕ, ∀ (K C₀ : ℝ) (q : ℕ), q₁ ≤ q → ∃ C ≥ (1 : ℝ), ∀ kk : Consts, kk.Same K C₀ q → kk.Good → ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε : ℝ, ε ≤ ε₀ → IsPre kk T ε U (X.approx k (k + 1) ε (kk.δ * kk.R ε)) → ∀ t ∈ Icc 0 (T / ε), ∀ y c, ‖c‖ < kk.δ * kk.R ε / 2 →
        |srLin (X.approx k (k + 1) ε (kk.δ * kk.R ε)) t y c - srInt (X.approx k (k + 1) ε (kk.δ * kk.R ε)) t y c| ≤
          C * ε ^ (k + 2) * ang c ^ q := by
  obtain ⟨Ct, hCt, qt, et, het, HT⟩ := transport_jet hU hX
  obtain ⟨qc, βc, hβc, ec, hec, HC⟩ := coll_jet hU hX
  refine ⟨qt + qc + 1, fun K C₀ q hq => ?_⟩
  obtain ⟨C₁, hC₁, β, hβ, H⟩ := pre_gas K C₀ q
  obtain ⟨C₂, hC₂, HC⟩ := HC (4 * C₁)
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂
  have hCt0 : 0 < Ct := lt_of_lt_of_le one_pos hCt
  have hx := Real.exp_pos (4 * C₁)
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, β₀ = min β βc := ⟨_, rfl⟩
  have hβ₀0 : 0 < β₀ := by rw [hβ₀]; exact lt_min hβ hβc
  have hβ₀1 : β₀ ≤ β := by rw [hβ₀]; exact min_le_left _ _
  have hβ₀2 : β₀ ≤ βc := by rw [hβ₀]; exact min_le_right _ _
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ w : Vec3, ang w ^ (qc + 1) * Real.exp (-(β₀ / 2 * ‖w‖ ^ 2)) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; exact sr_mom_nonneg (β₀ / 2) (qc + 1)
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = C₁ * (Real.exp (4 * C₁) * (4 * C₁)) + ((k : ℝ) + 2) * C₂ := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA₃1 : C₂ ≤ A₃ := by
    have h1 : 0 ≤ C₁ * (Real.exp (4 * C₁) * (4 * C₁)) := by positivity
    have h2 := mul_nonneg hk0 hC₂0.le
    rw [hA₃]
    linarith only [h1, h2, hC₂0]
  have hA₃0 : 0 ≤ A₃ := hC₂0.le.trans hA₃1
  have hCJ : 0 ≤ 2 * A₃ * J := mul_nonneg (mul_nonneg zero_le_two hA₃0) hJ0
  refine ⟨Ct + 2 * A₃ * J, by linarith only [hCt, hCJ], fun kk hkk hg => ?_⟩
  obtain ⟨ε₁, hε₁, HE⟩ := sr_tail (γ := β₀ / 8) (by linarith only [hβ₀0]) hg.δ_pos hg.b_pos (k + 2)
  refine ⟨min ε₁ (min et ec), ⟨lt_min hε₁.1 (lt_min het.1 hec.1), (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε hF t ht y c hc
  have hε0 : 0 < ε := hF.ε_pos
  have hεt : ε ∈ Ioc (0 : ℝ) et := ⟨hε0, hε.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεc : ε ∈ Ioc (0 : ℝ) ec := ⟨hε0, hε.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have htail : Real.exp (-(β₀ / 8 * (kk.δ * kk.R ε) ^ 2)) ≤ ε ^ (k + 2) := HE ε ⟨hε0, hε.trans (min_le_left _ _)⟩
  have ht' : ε * t ∈ Icc 0 T := by
    refine ⟨mul_nonneg hε0.le ht.1, ?_⟩
    have h := (le_div_iff₀ hε0).1 ht.2
    linarith only [h]
  have hpt := (H kk hkk T ε U _ hF t ht y).self_of_nhds
  have hcf := (coll_form hF ht y c).1
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = kk.δ * kk.R ε := ⟨_, rfl⟩
  rw [← hRs] at hc htail hpt hcf ⊢
  have hR0 : 0 < Rs := by
    have h := norm_nonneg c
    linarith only [h, hc]
  obtain ⟨F, hFe⟩ : ∃ F, F = X.approx k (k + 1) ε Rs := ⟨_, rfl⟩
  have ha := sr_one_le_ang c
  have ha0 := (sr_ang_pos c).le
  have he0 : 0 < ε ^ (k + 2) := pow_pos hε0 _
  -- the coefficients
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Vec3 × Sphere2 → ℝ, g = fun j r => coef j (fun e => X.coll k e (ε * t) (ε * y) c r.1 r.2) := ⟨_, rfl⟩
  have hg0 : ∀ r, g 0 r = 0 := fun r => by
    rw [hgd]
    exact (HC (ε * t) ht' (ε * y) c r.1 r.2).1
  have hgb : ∀ j ≤ k + 1, ∀ r, |g j r| ≤ C₂ * (ang c * ang r.1) ^ qc * Real.exp (-(βc * ‖r.1‖ ^ 2)) := fun j hj r => by
    rw [hgd]
    exact (HC (ε * t) ht' (ε * y) c r.1 r.2).2.1 j hj
  have hgm : ∀ j, Measurable (g j) := fun j => by
    rw [hgd]
    exact coll_coef_meas hX ht' (ε * y) c j
  have hnm : Measurable fun r : Vec3 × Sphere2 => ‖c - r.1‖ := (continuous_const.sub continuous_fst).norm.measurable
  have hai : ∀ j ≤ k + 1, Integrable (fun r : Vec3 × Sphere2 => ‖c - r.1‖ * g j r) ((volume : Measure Vec3).prod sphereProb) :=
    fun j hj => sr_int_of_le hβc (qc + 1) (hnm.mul (hgm j)) fun r => sr_combine (norm_nonneg _) (sr_rel c r.1) (hgb j hj r)
  obtain ⟨hSi, hSe⟩ := sr_order k ε (fun j r => ‖c - r.1‖ * g j r) hai (fun r => by
    show ‖c - r.1‖ * g 0 r = 0
    rw [hg0, mul_zero])
  -- the equation at each order
  have heq : ∀ j ∈ Finset.range (k + 1), ε ^ j * coef j (fun e => X.transport k e (ε * t) (ε * y) c) =
      ε ^ j * ∫ r : Vec3 × Sphere2, ‖c - r.1‖ * g (j + 1) r ∂((volume : Measure Vec3).prod sphereProb) := by
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.1 hj; omega
    rw [hX.eq j hj' (ε * t) ht' (ε * y) c, integral_prod _ (hai (j + 1) (by omega)), hgd]
  have hTr := HT (ε * t) ht' (ε * y) c ε hεt
  rw [Finset.sum_congr rfl heq] at hTr
  have h1 : |ε * X.transport k ε (ε * t) (ε * y) c -
      ∫ r : Vec3 × Sphere2, ∑ j ∈ Finset.range (k + 2), ε ^ j * (‖c - r.1‖ * g j r) ∂((volume : Measure Vec3).prod sphereProb)| ≤
        Ct * ε ^ (k + 2) * ang c ^ qt := by
    rw [← hSe, ← mul_sub, abs_mul, abs_of_pos hε0]
    refine (mul_le_mul_of_nonneg_left hTr hε0.le).trans (le_of_eq ?_)
    ring
  -- the remainder at each partner
  have hpw : ∀ r : Vec3 × Sphere2, |F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1) -
      ∑ j ∈ Finset.range (k + 2), ε ^ j * g j r| ≤ A₃ * ε ^ (k + 2) * (ang c * ang r.1) ^ qc * Real.exp (-(β₀ / 2 * ‖r.1‖ ^ 2)) := by
    intro r
    have hW1 : 1 ≤ (ang c * ang r.1) ^ qc := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha (sr_one_le_ang r.1))
    have hW0 := zero_le_one.trans hW1
    have hn2 := sq_nonneg ‖r.1‖
    have hG1 := Real.exp_pos (-(β₀ / 2 * ‖r.1‖ ^ 2))
    have hψ : ∀ x, |F.ψ t y x| ≤ C₁ := fun x => by
      rw [hFe]
      exact (hpt x).2.2.1
    have hd := sr_diff_const hψ c r.1 r.2
    have hexpc : Real.exp (-(βc * ‖r.1‖ ^ 2)) ≤ Real.exp (-(β₀ * ‖r.1‖ ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hβ₀2 hn2))
    have hexp0 : Real.exp (-(β * ‖r.1‖ ^ 2)) ≤ Real.exp (-(β₀ * ‖r.1‖ ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hβ₀1 hn2))
    have hexph : Real.exp (-(β₀ * ‖r.1‖ ^ 2)) ≤ Real.exp (-(β₀ / 2 * ‖r.1‖ ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hβ₀0]) hn2))
    rcases le_or_gt ‖r.1‖ (Rs / 2) with hw | hw
    · obtain ⟨m1, m2, m3⟩ := sr_coll_eq X k (ε := ε) hR0 t y hc.le hw r.2
      rw [← hFe] at m1 m2 m3
      have hj := (HC (ε * t) ht' (ε * y) c r.1 r.2).2.2 ε hεc
        (by rw [m1]; exact (hψ r.1).trans (by linarith only [hC₁0])) (by rw [m2]; exact hd)
      rw [m3] at hj
      have hj' : |F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1) - ∑ j ∈ Finset.range (k + 2), ε ^ j * g j r| ≤
          C₂ * ε ^ (k + 2) * (ang c * ang r.1) ^ qc * Real.exp (-(βc * ‖r.1‖ ^ 2)) := by
        rw [hgd]
        exact hj
      refine hj'.trans (mul_le_mul ?_ (hexpc.trans hexph) (Real.exp_pos _).le (mul_nonneg (mul_nonneg hA₃0 he0.le) hW0))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₃1 he0.le) hW0
    · have hG : Real.exp (-(β₀ * ‖r.1‖ ^ 2)) = Real.exp (-(β₀ / 2 * ‖r.1‖ ^ 2)) * Real.exp (-(β₀ / 2 * ‖r.1‖ ^ 2)) := by
        rw [← Real.exp_add]
        refine congrArg Real.exp ?_
        ring
      have hsm : Real.exp (-(β₀ / 2 * ‖r.1‖ ^ 2)) ≤ ε ^ (k + 2) := by
        refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) htail
        have h2 : (Rs / 2) ^ 2 ≤ ‖r.1‖ ^ 2 := pow_le_pow_left₀ (half_pos hR0).le hw.le 2
        have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hβ₀0).le
        linarith only [h3]
      have hH : |F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1)| ≤
          C₁ * Real.exp (-(β₀ * ‖r.1‖ ^ 2)) * (Real.exp (4 * C₁) * (4 * C₁)) := by
        refine sr_mul ?_ ((sr_exp_sub hd).trans (mul_le_mul_of_nonneg_left hd hx.le))
        have hp := hpt r.1
        rw [← hFe] at hp
        rw [abs_of_pos hp.2.1]
        exact hp.2.2.2.1.trans (mul_le_mul_of_nonneg_left hexp0 hC₁0.le)
      have hS : |∑ j ∈ Finset.range (k + 2), ε ^ j * g j r| ≤
          ((k : ℝ) + 2) * C₂ * (ang c * ang r.1) ^ qc * Real.exp (-(β₀ * ‖r.1‖ ^ 2)) := by
        have h2 := sr_sum_le (k := k) hε0.le hF.ε_le (g := fun j => g j r)
          (B := C₂ * (ang c * ang r.1) ^ qc * Real.exp (-(β₀ * ‖r.1‖ ^ 2)))
          (fun j hj => (hgb j hj r).trans (mul_le_mul_of_nonneg_left hexpc (mul_nonneg hC₂0.le hW0)))
        refine h2.trans (le_of_eq ?_)
        ring
      rw [hA₃]
      exact sr_far hW0 (mul_nonneg (by linarith only [hk0]) hC₂0.le) (mul_nonneg hx.le (by linarith only [hC₁0])) hC₁0.le hG1.le hH hS hW1 hG hsm
  -- the difference of the integrals
  have hcf' : Integrable (fun r : Vec3 × Sphere2 => ‖c - r.1‖ * (F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1)))
      ((volume : Measure Vec3).prod sphereProb) := by
    rw [hFe]
    exact hcf
  have h2 : |srInt F t y c -
      ∫ r : Vec3 × Sphere2, ∑ j ∈ Finset.range (k + 2), ε ^ j * (‖c - r.1‖ * g j r) ∂((volume : Measure Vec3).prod sphereProb)| ≤
        2 * (A₃ * ε ^ (k + 2)) * ang c ^ (qc + 1) * J := by
    unfold srInt
    rw [← integral_sub hcf' hSi, hJ]
    refine sr_int_le (half_pos hβ₀0) (qc + 1) fun r => ?_
    have e : ‖c - r.1‖ * (F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1)) -
        ∑ j ∈ Finset.range (k + 2), ε ^ j * (‖c - r.1‖ * g j r) =
        ‖c - r.1‖ * (F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1) - ∑ j ∈ Finset.range (k + 2), ε ^ j * g j r) := by
      rw [mul_sub (‖c - r.1‖) _ (∑ j ∈ Finset.range (k + 2), ε ^ j * g j r), Finset.mul_sum]
      refine congrArg (fun z => ‖c - r.1‖ * (F.gas t y r.1 * (Real.exp (collDiff (F.ψ t y) c r.1 r.2.1) - 1)) - z) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact sr_combine (norm_nonneg _) (sr_rel c r.1) (hpw r)
  rw [← hFe]
  have h3 : srLin F t y c = ε * X.transport k ε (ε * t) (ε * y) c := by
    rw [hFe]
    exact sr_lin_eq X k hR0 t y (by linarith only [hc, hR0])
  rw [h3]
  have h4 := sr_sub h1 h2
  rw [sub_sub_sub_cancel_right] at h4
  have w1 : ang c ^ qt ≤ ang c ^ q := pow_le_pow_right₀ ha (by omega)
  have w2 : ang c ^ (qc + 1) ≤ ang c ^ q := pow_le_pow_right₀ ha (by omega)
  have w3 := mul_le_mul_of_nonneg_left w1 (mul_nonneg hCt0.le he0.le)
  have w4 := mul_le_mul_of_nonneg_left w2 (mul_nonneg hCJ he0.le)
  linarith only [h4, w3, w4]

/-- (A4) for the truncated series: the error is at most `C ε^{k+2}` for `|c| < R_*/2`, and at most `C ε` for all `c`. -/
theorem exp_res {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ q₁ : ℕ, ∀ (K C₀ : ℝ) (q p : ℕ), q₁ + 2 * p ≤ q → ∃ C ≥ (1 : ℝ), ∀ kk : Consts, kk.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (ε : ℝ) (F : Approx), ε ≤ ε₀ →
      F = X.approx k (k + 1) ε (kk.δ * kk.R ε) → IsPre kk T ε U F → (∀ t ∈ Icc 0 (T / ε), ∀ y, ExpBound K ε p F (t, y)) → ∀ t ∈ Icc 0 (T / ε), ∀ y c,
        |F.residual t y c| ≤ C * (ε ^ (k + 2) + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ q * F.gas t y c := by
  obtain ⟨q₀, HS⟩ := sr_small hU hX
  refine ⟨q₀ + 3, fun K C₀ q p hq => ?_⟩
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, le_rfl, fun kk hkk => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ε F _ _ hF => ?_⟩⟩
    exact absurd (by rw [← hkk.1]; exact hF.good.one_le_K) hK
  obtain ⟨Cs, hCs, HS⟩ := HS K C₀ q (by omega)
  obtain ⟨Cl, hCl, HL⟩ := sr_large hK C₀ (q := q) (p := p) (by omega)
  obtain ⟨C₁, -, β, -, H⟩ := pre_gas K C₀ q
  refine ⟨Cs + Cl, by linarith only [hCs, hCl], fun kk hkk => ?_⟩
  by_cases hg : kk.Good
  swap
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ε F _ _ hF => absurd hF.good hg⟩
  obtain ⟨ε₁, hε₁, HS⟩ := HS kk hkk hg
  obtain ⟨ε₂, hε₂, HR⟩ := R_large hg.b_pos kk.δ⁻¹
  refine ⟨min ε₁ ε₂, ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro ε F hε hFe hF hB t ht y c
  have hε0 : 0 < ε := hF.ε_pos
  have hR : 1 ≤ F.Rs := by
    have h1 : kk.δ⁻¹ ≤ kk.R ε := HR ε ⟨hε0, hε.trans (min_le_right _ _)⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hg.δ_pos.le
    rw [mul_inv_cancel₀ hg.δ_pos.ne'] at h2
    rw [hF.radius]
    exact h2
  have hgas : 0 < F.gas t y c := ((H kk hkk T ε U F hF t ht y).self_of_nhds c).2.1
  have ha : 0 ≤ ang c ^ q := pow_nonneg (sr_ang_pos c).le q
  have he : 0 ≤ ε ^ (k + 2) := (pow_pos hε0 _).le
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have hCl0 : 0 ≤ Cl := zero_le_one.trans hCl
  rw [sr_residual hF hR ht y c, abs_mul, abs_of_pos hgas, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hgas.le
  split_ifs with hc
  · refine (HL kk hkk T ε U F hF hR hB t ht y c).trans (mul_le_mul_of_nonneg_right ?_ ha)
    have h1 := mul_nonneg hCs0 hε0.le
    have h2 := mul_nonneg (add_nonneg hCs0 hCl0) he
    linarith only [h1, h2]
  · have hc' : ‖c‖ < kk.δ * kk.R ε / 2 := by
      rw [← hF.radius]
      exact not_le.1 hc
    have h1 := HS ε (hε.trans (min_le_left _ _)) (hFe ▸ hF) t ht y c hc'
    rw [← hFe] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ha)
    have h2 := mul_nonneg hCl0 he
    linarith only [h2]

end HilbertExpansion
