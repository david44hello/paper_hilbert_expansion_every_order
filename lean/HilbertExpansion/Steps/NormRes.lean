-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.NormPoint

import Mathlib.Tactic

@[expose] public section

/-!
# The error of the normalized function in the equation
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Real numbers -/

private lemma nr_exp_real {K θ r : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) (hθK : θ ≤ K) (hr : 0 ≤ r) :
    (1 + r) * Real.exp (-(r ^ 2 / (2 * θ))) ≤ (1 + K) * Real.exp (-(r ^ 2 / (2 * (2 * K)))) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  obtain ⟨x, hx⟩ : ∃ x, x = r ^ 2 / (2 * (2 * K)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 : x + x ≤ r ^ 2 / (2 * θ) := by
    have e : x + x = r ^ 2 / (2 * K) := by rw [hx]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith only [hθK])
  have h2 : r ≤ K + x := by
    have e : x * (4 * K) = r ^ 2 := by rw [hx]; field_simp; ring
    have h3 : r * (4 * K) ≤ (K + x) * (4 * K) := by
      nlinarith only [e, sq_nonneg (r - 2 * K)]
    exact le_of_mul_le_mul_right h3 (by linarith only [hK0])
  have h4 : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h5 : 1 + r ≤ (1 + K) * Real.exp x := by
    have h6 : (1 + K) * (1 + x) ≤ (1 + K) * Real.exp x :=
      mul_le_mul_of_nonneg_left h4 (by linarith only [hK0])
    nlinarith only [h2, h6, mul_nonneg hK0.le hx0]
  have h7 : Real.exp (-(r ^ 2 / (2 * θ))) ≤ Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [h1])
  have h8 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  rw [← hx]
  calc (1 + r) * Real.exp (-(r ^ 2 / (2 * θ)))
      ≤ ((1 + K) * Real.exp x) * (Real.exp (-x) * Real.exp (-x)) :=
        mul_le_mul h5 h7 (Real.exp_pos _).le (mul_pos (by linarith only [hK0]) (Real.exp_pos _)).le
    _ = (1 + K) * (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
    _ = (1 + K) * Real.exp (-x) := by rw [h8, mul_one]

private lemma nr_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

private lemma nr_term {a b a' b' η : ℝ} (ha : |a| ≤ a') (hb : |b| ≤ b') (h : a' * b' ≤ η) : |a * b| ≤ η := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans h

/-- The six products in `Q(g + h) - Q(g)`. The letters: `P = M(v')`, `P' = M(w')`, `S = M(v)`, `S' = M(w)`. -/
private lemma nr_products {P P' S S' D η g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ : ℝ} (hP : 0 ≤ P) (hP' : 0 ≤ P') (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hD : 1 ≤ D) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hcons : P * P' = S * S')
    (g1 : |g₁| ≤ D * P) (g2 : |g₂| ≤ D * P') (g3 : |g₃| ≤ D * S) (g4 : |g₄| ≤ D * S')
    (h1 : |h₁| ≤ η * P) (h2 : |h₂| ≤ η * P') (h3 : |h₃| ≤ η * S) (h4 : |h₄| ≤ η * S') :
    |((g₁ + h₁) * (g₂ + h₂) - (g₃ + h₃) * (g₄ + h₄)) - (g₁ * g₂ - g₃ * g₄)| ≤ 6 * D * η * (S * S') := by
  have hZ : 0 ≤ S * S' := mul_nonneg hS hS'
  have hηη : η * η ≤ D * η := mul_le_mul_of_nonneg_right (hη1.trans hD) hη
  have hz := mul_le_mul_of_nonneg_right hηη hZ
  have a1 : |g₁ * h₂| ≤ D * η * (S * S') := nr_term g1 h2 (le_of_eq (by rw [← hcons]; ring))
  have a2 : |h₁ * g₂| ≤ D * η * (S * S') := nr_term h1 g2 (le_of_eq (by rw [← hcons]; ring))
  have a3 : |h₁ * h₂| ≤ D * η * (S * S') := nr_term h1 h2 (le_trans (le_of_eq (by rw [← hcons]; ring)) hz)
  have a4 : |g₃ * h₄| ≤ D * η * (S * S') := nr_term g3 h4 (le_of_eq (by ring))
  have a5 : |h₃ * g₄| ≤ D * η * (S * S') := nr_term h3 g4 (le_of_eq (by ring))
  have a6 : |h₃ * h₄| ≤ D * η * (S * S') := nr_term h3 h4 (le_trans (le_of_eq (by ring)) hz)
  have e : ((g₁ + h₁) * (g₂ + h₂) - (g₃ + h₃) * (g₄ + h₄)) - (g₁ * g₂ - g₃ * g₄) =
      g₁ * h₂ + h₁ * g₂ + h₁ * h₂ - g₃ * h₄ - h₃ * g₄ - h₃ * h₄ := by ring
  rw [e, abs_le]
  rw [abs_le] at a1 a2 a3 a4 a5 a6
  constructor
  · linarith only [a1.1, a2.1, a3.1, a4.2, a5.2, a6.2]
  · linarith only [a1.2, a2.2, a3.2, a4.1, a5.1, a6.1]

/-- The linear part. -/
private lemma nr_linear {ρ a u c₀ x y z E K H X : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E) (hH : 0 ≤ H) (hρ : |ρ| ≤ K) (ha : |a| ≤ K)
    (hu : |u| ≤ K * K) (hc : |c₀| ≤ 1) (hx : |x| ≤ H) (hy : |y| ≤ H) (hz : |z| ≤ H * E) (hX : X = (1 + K + (K + K * K) * E) * H) :
    |x + ρ * c₀ * y - (a + c₀ * u) * z| ≤ X := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h1 : |ρ * c₀| ≤ K := nr_term hρ hc (le_of_eq (mul_one K))
  have h2 : |ρ * c₀ * y| ≤ K * H := nr_term h1 hy le_rfl
  have h3 : |c₀ * u| ≤ K * K := nr_term hc hu (le_of_eq (one_mul _))
  have h4 : |a + c₀ * u| ≤ K + K * K := by
    rw [abs_le] at ha h3 ⊢
    constructor
    · linarith only [ha.1, h3.1]
    · linarith only [ha.2, h3.2]
  have h5 : |(a + c₀ * u) * z| ≤ (K + K * K) * (H * E) := nr_term h4 hz le_rfl
  have e : X = H + K * H + (K + K * K) * (H * E) := by rw [hX]; ring
  rw [e]
  rw [abs_le] at hx h2 h5 ⊢
  constructor
  · linarith only [hx.1, h2.1, h5.2]
  · linarith only [hx.2, h2.2, h5.1]

/-- The last step: the error of `F`, the difference, and `gas ≤ 2 norm.gas`. -/
private lemma nr_final {r r' K X e s w g g' : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (he : 0 ≤ e) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h1 : |r| ≤ K * (e + s) * w * g) (h2 : |r' - r| ≤ X * e * w * g) (hg : g ≤ 2 * g') (hg0 : 0 ≤ g) :
    |r'| ≤ 2 * (K + X) * (e + s) * w * g' := by
  have h3 : |r'| ≤ |r| + |r' - r| := by
    have := abs_add_le r (r' - r)
    rwa [add_sub_cancel] at this
  have hwg : 0 ≤ w * g := mul_nonneg hw hg0
  have h4 : X * e * w * g ≤ X * (e + s) * w * g := by
    have := mul_nonneg (mul_nonneg hX hs) hwg
    nlinarith only [this]
  have h5 : 0 ≤ (K + X) * (e + s) * w := mul_nonneg (mul_nonneg (add_nonneg hK hX) (add_nonneg he hs)) hw
  calc |r'| ≤ (K + X) * (e + s) * w * g := by linarith only [h1, h2, h3, h4]
    _ ≤ (K + X) * (e + s) * w * (2 * g') := mul_le_mul_of_nonneg_left hg h5
    _ = 2 * (K + X) * (e + s) * w * g' := by ring

/-! ### Velocities and collisions -/

private lemma nr_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

private lemma nr_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
  | exact ang_sq v
  | (unfold ang; exact Real.sq_sqrt (by positivity))
  | (unfold ang angR; exact Real.sq_sqrt (by positivity))

private lemma nr_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  have h0 : 0 ≤ ang v := zero_le_one.trans (nr_one_le_ang v)
  have h := nr_ang_sq v
  nlinarith only [h, h0, norm_nonneg v]

private lemma nr_vPost (v w σ : Vec3) : vPost v w σ = (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold vPost; module)
  | (simp only [vPost]; module)

private lemma nr_wPost (v w σ : Vec3) : wPost v w σ = (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold wPost; module)
  | (simp only [wPost]; module)

private lemma nr_sphere (σ : Sphere2) : ‖σ.1‖ = 1 := by
  first
  | exact mem_sphere_zero_iff_norm.1 σ.2
  | simp [Sphere2]

/-- The energy is conserved in a collision. -/
private lemma nr_energy (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hpar : ∀ x y : Vec3, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have h1 := norm_add_sq_real x y
    have h2 := norm_sub_sq_real x y
    linarith only [h1, h2]
  rw [nr_vPost, nr_wPost, hpar, norm_smul, norm_smul, nr_sphere, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v - w‖ / 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := hpar v w
  linear_combination (1 / 2 : ℝ) * h

private lemma nr_vPost_cont (v : Vec3) : Continuous fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1 := by
  have h : Continuous fun p : Vec3 × Sphere2 => (1 / 2 : ℝ) • (v + p.1) + (‖v - p.1‖ / 2) • p.2.1 :=
    ((continuous_const.add continuous_fst).const_smul (1 / 2 : ℝ)).add
      (((continuous_const.sub continuous_fst).norm.div_const 2).smul (continuous_subtype_val.comp continuous_snd))
  exact h.congr fun p => (nr_vPost v p.1 p.2.1).symm

private lemma nr_wPost_cont (v : Vec3) : Continuous fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1 := by
  have h : Continuous fun p : Vec3 × Sphere2 => (1 / 2 : ℝ) • (v + p.1) - (‖v - p.1‖ / 2) • p.2.1 :=
    ((continuous_const.add continuous_fst).const_smul (1 / 2 : ℝ)).sub
      (((continuous_const.sub continuous_fst).norm.div_const 2).smul (continuous_subtype_val.comp continuous_snd))
  exact h.congr fun p => (nr_wPost v p.1 p.2.1).symm

/-! ### The Maxwellian -/

private lemma nr_maxw_eq (m θ : ℝ) (v : Vec3) :
    maxwellian m 0 θ v = m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by
  unfold maxwellian
  rw [sub_zero, neg_div (2 * θ) (‖v‖ ^ 2)]

private lemma nr_maxw_cont (m θ : ℝ) : Continuous (maxwellian m 0 θ) := by
  have h : Continuous fun v : Vec3 => m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _).neg)
  exact h.congr fun v => (nr_maxw_eq m θ v).symm

private lemma nr_maxw_pos {m θ : ℝ} (hm : 0 < m) (hθ : 0 < θ) (v : Vec3) : 0 < maxwellian m 0 θ v := by
  rw [nr_maxw_eq]
  have h : 0 < (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (mul_pos hm h) (Real.exp_pos _)

/-- The product of the Maxwellian at the two velocities is conserved. -/
private lemma nr_maxw_post (m θ : ℝ) (v w : Vec3) (σ : Sphere2) :
    maxwellian m 0 θ (vPost v w σ.1) * maxwellian m 0 θ (wPost v w σ.1) = maxwellian m 0 θ v * maxwellian m 0 θ w := by
  have hE : Real.exp (-(‖vPost v w σ.1‖ ^ 2 / (2 * θ))) * Real.exp (-(‖wPost v w σ.1‖ ^ 2 / (2 * θ))) =
      Real.exp (-(‖v‖ ^ 2 / (2 * θ))) * Real.exp (-(‖w‖ ^ 2 / (2 * θ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [← neg_add, ← neg_add, ← add_div, ← add_div, nr_energy]
  rw [nr_maxw_eq, nr_maxw_eq, nr_maxw_eq, nr_maxw_eq]
  linear_combination (m * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) ^ 2 * hE

/-- A lower bound on the unit ball, and the collision frequency. Both constants depend only on the box. -/
private lemma nr_maxw_bounds {K : ℝ} (hK : 1 ≤ K) : ∃ m₀ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ m θ : ℝ, K⁻¹ ≤ m → m ≤ K → K⁻¹ ≤ θ → θ ≤ K →
    (∀ w : Vec3, ‖w‖ ≤ 1 → m₀ ≤ maxwellian m 0 θ w) ∧
      ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * maxwellian m 0 θ w) ∧ (∫ w, ‖v - w‖ * maxwellian m 0 θ w) ≤ A * ang v := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have hp : -(3 : ℝ) / 2 ≤ 0 := by norm_num
  have hpi := Real.pi_pos
  obtain ⟨a₀, ha₀⟩ : ∃ x, x = (2 * Real.pi * K) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x, x = (2 * Real.pi * K⁻¹) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x, x = (2 * Real.pi * (2 * K)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have ha₀p : 0 < a₀ := by rw [ha₀]; exact Real.rpow_pos_of_pos (by positivity) _
  have ha₁p : 0 < a₁ := by rw [ha₁]; exact Real.rpow_pos_of_pos (by positivity) _
  have hbp : 0 < b := by rw [hb]; exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K⁻¹ * a₀ * Real.exp (-(K / 2)), by positivity, K * a₁ * (1 + K) / b, by positivity, ?_⟩
  intro m θ hm hmK hθ hθK
  have hθ0 : 0 < θ := hKi.trans_le hθ
  have hm0 : 0 < m := hKi.trans_le hm
  have h2θ : 0 < 2 * Real.pi * θ := by positivity
  obtain ⟨a, ha⟩ : ∃ x, x = (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hap : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos h2θ _
  have hlow : a₀ ≤ a := by
    rw [ha, ha₀]
    exact Real.rpow_le_rpow_of_nonpos h2θ (mul_le_mul_of_nonneg_left hθK (by positivity)) hp
  have hup : a ≤ a₁ := by
    rw [ha, ha₁]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hθ (by positivity)) hp
  constructor
  · intro w hw
    rw [nr_maxw_eq, ← ha]
    have h1 : ‖w‖ ^ 2 / (2 * θ) ≤ K / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 ≤ K * θ := by
        have := mul_le_mul_of_nonneg_left hθ hK0.le
        rwa [mul_inv_cancel₀ hK0.ne'] at this
      nlinarith only [h2, hw, norm_nonneg w]
    exact mul_le_mul (mul_le_mul hm hlow ha₀p.le hm0.le) (Real.exp_le_exp.2 (by linarith only [h1])) (Real.exp_pos _).le
      (mul_pos hm0 hap).le
  · intro v
    have hang : 0 < ang v := lt_of_lt_of_le one_pos (nr_one_le_ang v)
    have h2K : 0 < 2 * K := by positivity
    obtain ⟨B, hB⟩ : ∃ x, x = ang v * (K * a₁ * (1 + K) / b) := ⟨_, rfl⟩
    have hG : Integrable fun w => B * maxwellian 1 0 (2 * K) w := (gauss_int h2K).const_mul B
    have hle : ∀ w : Vec3, ‖v - w‖ * maxwellian m 0 θ w ≤ B * maxwellian 1 0 (2 * K) w := by
      intro w
      have h1 : ‖v - w‖ ≤ ang v * (1 + ‖w‖) := by
        have h2 := norm_sub_le v w
        have h3 := nr_norm_le_ang v
        have h4 := mul_nonneg (sub_nonneg.2 (nr_one_le_ang v)) (norm_nonneg w)
        nlinarith only [h2, h3, h4]
      have h5 := nr_exp_real hK hθ0 hθK (norm_nonneg w)
      have h6 : m * a ≤ K * a₁ := mul_le_mul hmK hup hap.le hK0.le
      rw [nr_maxw_eq, nr_maxw_eq, ← ha, ← hb]
      obtain ⟨E, hE⟩ : ∃ x, x = Real.exp (-(‖w‖ ^ 2 / (2 * θ))) := ⟨_, rfl⟩
      obtain ⟨E', hE'⟩ : ∃ x, x = Real.exp (-(‖w‖ ^ 2 / (2 * (2 * K)))) := ⟨_, rfl⟩
      have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
      have hE0' : 0 < E' := by rw [hE']; exact Real.exp_pos _
      rw [← hE, ← hE'] at h5
      rw [← hE, ← hE']
      have h7 : 0 ≤ (1 + ‖w‖) * E := mul_nonneg (add_nonneg zero_le_one (norm_nonneg w)) hE0.le
      calc ‖v - w‖ * (m * a * E) ≤ ang v * (1 + ‖w‖) * (m * a * E) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ang v * ((m * a) * ((1 + ‖w‖) * E)) := by ring
        _ ≤ ang v * ((K * a₁) * ((1 + K) * E')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h6 h5 h7 (by positivity)) hang.le
        _ = B * (1 * b * E') := by rw [hB]; field_simp
    have hcont : Continuous fun w : Vec3 => ‖v - w‖ * maxwellian m 0 θ w :=
      (continuous_const.sub continuous_id).norm.mul (nr_maxw_cont m θ)
    have hint : Integrable fun w => ‖v - w‖ * maxwellian m 0 θ w := by
      refine hG.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (nr_maxw_pos hm0 hθ0 w).le)]
      exact hle w
    refine ⟨hint, (integral_mono hint hG hle).trans (le_of_eq ?_)⟩
    rw [integral_const_mul, gauss_mass h2K, hB]
    ring

/-! ### The collision operator -/

private lemma nr_Q_def (f : Vec3 → ℝ) (v : Vec3) : Q f v =
    (∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * (f (vPost v w σ.1) * f (wPost v w σ.1)) ∂sphereProb) - f v * ∫ w : Vec3, ‖v - w‖ * f w := by
  first
  | rfl
  | (unfold Q Qplus nu; rfl)
  | (simp only [Q, Qplus, nu])

/-- `Q(f, f)` as one integral over the product, for a function that is bounded by a multiple of a Maxwellian. -/
private lemma nr_Q_prod {M f : Vec3 → ℝ} {D : ℝ} (v : Vec3) (hf : Measurable f)
    (hM0 : ∀ w, 0 ≤ M w) (hD : 0 ≤ D) (hfM : ∀ w, |f w| ≤ D * M w)
    (hcons : ∀ (w : Vec3) (σ : Sphere2), M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w)
    (hint : Integrable fun w => ‖v - w‖ * M w) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1) - f v * f p.1))
        ((volume : Measure Vec3).prod sphereProb) ∧
      Q f v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1) - f v * f p.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
  have hn : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖ := (continuous_const.sub continuous_fst).norm.measurable
  have hdom : Integrable (fun p : Vec3 × Sphere2 => D * D * M v * (‖v - p.1‖ * M p.1)) ((volume : Measure Vec3).prod sphereProb) :=
    (hint.comp_fst sphereProb).const_mul (D * D * M v)
  have iP : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1)))
      ((volume : Measure Vec3).prod sphereProb) := by
    refine hdom.mono' (hn.mul ((hf.comp (nr_vPost_cont v).measurable).mul
      (hf.comp (nr_wPost_cont v).measurable))).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h1 : |f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1)| ≤ D * D * (M v * M p.1) :=
      nr_term (hfM _) (hfM _) (le_of_eq (by rw [← hcons p.1 p.2]; ring))
    show ‖‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1))‖ ≤ D * D * M v * (‖v - p.1‖ * M p.1)
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    calc _ ≤ ‖v - p.1‖ * (D * D * (M v * M p.1)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have iL : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (f v * f p.1)) ((volume : Measure Vec3).prod sphereProb) := by
    refine hdom.mono' (hn.mul (measurable_const.mul (hf.comp measurable_fst))).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h1 : |f v * f p.1| ≤ D * D * (M v * M p.1) := nr_term (hfM _) (hfM _) (le_of_eq (by ring))
    show ‖‖v - p.1‖ * (f v * f p.1)‖ ≤ D * D * M v * (‖v - p.1‖ * M p.1)
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    calc _ ≤ ‖v - p.1‖ * (D * D * (M v * M p.1)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have e1 : (∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * (f (vPost v w σ.1) * f (wPost v w σ.1)) ∂sphereProb) =
      ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1)) ∂((volume : Measure Vec3).prod sphereProb) :=
    (integral_prod _ iP).symm
  have e2 : (f v * ∫ w : Vec3, ‖v - w‖ * f w) =
      ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * (f v * f p.1) ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [integral_fun_fst (fun w : Vec3 => ‖v - w‖ * (f v * f w)), probReal_univ, one_smul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by
      show f v * (‖v - w‖ * f w) = ‖v - w‖ * (f v * f w)
      ring)
  have e3 : (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1) - f v * f p.1)) =
      fun p => ‖v - p.1‖ * (f (vPost v p.1 p.2.1) * f (wPost v p.1 p.2.1)) - ‖v - p.1‖ * (f v * f p.1) :=
    funext fun p => mul_sub _ _ _
  rw [e3]
  exact ⟨iP.sub iL, by rw [nr_Q_def, e1, e2, integral_sub iP iL]⟩

/-- The difference of the collision terms: `|Q(g + h) - Q(g)| ≤ 6 D η M(v) ∫ |v - w| M(w) dw`. -/
private lemma nr_Q_diff {M g h : Vec3 → ℝ} {D η : ℝ} (v : Vec3) (hg : Measurable g) (hh : Measurable h)
    (hM0 : ∀ w, 0 ≤ M w) (hD : 1 ≤ D) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hgM : ∀ w, |g w| ≤ D * M w) (hhM : ∀ w, |h w| ≤ η * M w)
    (hcons : ∀ (w : Vec3) (σ : Sphere2), M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w)
    (hint : Integrable fun w => ‖v - w‖ * M w) :
    |Q (fun w => g w + h w) v - Q g v| ≤ 6 * D * η * M v * ∫ w, ‖v - w‖ * M w := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hsM : ∀ w, |g w + h w| ≤ (D + 1) * M w := by
    intro w
    have h1 := abs_add_le (g w) (h w)
    have h2 := mul_le_mul_of_nonneg_right hη1 (hM0 w)
    linarith only [h1, h2, hgM w, hhM w]
  obtain ⟨i1, q1⟩ := nr_Q_prod (f := fun w => g w + h w) v (hg.add hh) hM0 (by linarith only [hD0] : (0 : ℝ) ≤ D + 1) hsM hcons hint
  obtain ⟨i2, q2⟩ := nr_Q_prod v hg hM0 hD0 hgM hcons hint
  have hdom : Integrable (fun p : Vec3 × Sphere2 => 6 * D * η * M v * (‖v - p.1‖ * M p.1)) ((volume : Measure Vec3).prod sphereProb) :=
    (hint.comp_fst sphereProb).const_mul (6 * D * η * M v)
  have e : (∫ p : Vec3 × Sphere2, 6 * D * η * M v * (‖v - p.1‖ * M p.1) ∂((volume : Measure Vec3).prod sphereProb)) =
      6 * D * η * M v * ∫ w, ‖v - w‖ * M w := by
    rw [integral_const_mul, integral_fun_fst (fun w : Vec3 => ‖v - w‖ * M w), probReal_univ, one_smul]
  have q1' : Q (fun w => g w + h w) v = _ := q1
  rw [q1', q2, ← integral_sub i1 i2, ← e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun p => ?_)
  have h1 := nr_products (hM0 (vPost v p.1 p.2.1)) (hM0 (wPost v p.1 p.2.1)) (hM0 v) (hM0 p.1) hD hη hη1 (hcons p.1 p.2)
    (hgM _) (hgM _) (hgM _) (hgM _) (hhM _) (hhM _) (hhM _) (hhM _)
  beta_reduce
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_norm]
  calc _ ≤ ‖v - p.1‖ * (6 * D * η * (M v * M p.1)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

/-! ### Derivatives of a sum -/

/-- The three partial derivatives of `g + h` at a point where both are of class `C¹`. -/
private lemma nr_deriv {g h n : ℝ → ℝ → Vec3 → ℝ} {t y : ℝ} {c : Vec3}
    (hg : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => g z.1.1 z.1.2 z.2) ((t, y), c))
    (hh : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => h z.1.1 z.1.2 z.2) ((t, y), c))
    (he : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c, n p.1 p.2 c = g p.1 p.2 c + h p.1 p.2 c) :
    deriv (fun s => n s y c) t = deriv (fun s => g s y c) t + deriv (fun s => h s y c) t ∧
      deriv (fun z => n t z c) y = deriv (fun z => g t z c) y + deriv (fun z => h t z c) y ∧
      fderiv ℝ (n t y) c = fderiv ℝ (g t y) c + fderiv ℝ (h t y) c := by
  have hg' := hg.differentiableAt one_ne_zero
  have hh' := hh.differentiableAt one_ne_zero
  have d1 : DifferentiableAt ℝ (fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) t :=
    (differentiableAt_id.prodMk (differentiableAt_const y)).prodMk (differentiableAt_const c)
  have d2 : DifferentiableAt ℝ (fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) y :=
    ((differentiableAt_const t).prodMk differentiableAt_id).prodMk (differentiableAt_const c)
  have d3 : DifferentiableAt ℝ (fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) c :=
    (differentiableAt_const (t, y)).prodMk differentiableAt_id
  have g1 : DifferentiableAt ℝ (fun s => g s y c) t :=
    DifferentiableAt.comp t (g := fun z : (ℝ × ℝ) × Vec3 => g z.1.1 z.1.2 z.2) (f := fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) hg' d1
  have h1 : DifferentiableAt ℝ (fun s => h s y c) t :=
    DifferentiableAt.comp t (g := fun z : (ℝ × ℝ) × Vec3 => h z.1.1 z.1.2 z.2) (f := fun s : ℝ => (((s, y), c) : (ℝ × ℝ) × Vec3)) hh' d1
  have g2 : DifferentiableAt ℝ (fun z => g t z c) y :=
    DifferentiableAt.comp y (g := fun z : (ℝ × ℝ) × Vec3 => g z.1.1 z.1.2 z.2) (f := fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) hg' d2
  have h2 : DifferentiableAt ℝ (fun z => h t z c) y :=
    DifferentiableAt.comp y (g := fun z : (ℝ × ℝ) × Vec3 => h z.1.1 z.1.2 z.2) (f := fun z : ℝ => (((t, z), c) : (ℝ × ℝ) × Vec3)) hh' d2
  have g3 : DifferentiableAt ℝ (g t y) c :=
    DifferentiableAt.comp c (g := fun z : (ℝ × ℝ) × Vec3 => g z.1.1 z.1.2 z.2) (f := fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) hg' d3
  have h3 : DifferentiableAt ℝ (h t y) c :=
    DifferentiableAt.comp c (g := fun z : (ℝ × ℝ) × Vec3 => h z.1.1 z.1.2 z.2) (f := fun w : Vec3 => (((t, y), w) : (ℝ × ℝ) × Vec3)) hh' d3
  have c1 : Tendsto (fun s : ℝ => ((s, y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
    (continuous_id.prodMk continuous_const).tendsto t
  have c2 : Tendsto (fun z : ℝ => ((t, z) : ℝ × ℝ)) (𝓝 y) (𝓝 (t, y)) :=
    (continuous_const.prodMk continuous_id).tendsto y
  have e1 : (fun s => n s y c) =ᶠ[𝓝 t] ((fun s => g s y c) + fun s => h s y c) := (c1.eventually he).mono fun s hs => hs c
  have e2 : (fun z => n t z c) =ᶠ[𝓝 y] ((fun z => g t z c) + fun z => h t z c) := (c2.eventually he).mono fun z hz => hz c
  have e3 : n t y = g t y + h t y := funext he.self_of_nhds
  exact ⟨by rw [e1.deriv_eq, deriv_add g1 h1], by rw [e2.deriv_eq, deriv_add g2 h2], by rw [e3, fderiv_add g3 h3]⟩

/-! ### The difference of the errors at one point -/

private lemma nr_coord (c : Vec3) : |c 0| ≤ ‖c‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le c 0

/-- The numbers in the linear part. -/
private lemma nr_fields {k : Consts} {N : ℕ} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsRaw k N T ε U F) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    (k.K⁻¹ ≤ F.ρ t y ∧ F.ρ t y ≤ k.K) ∧ |F.ρ t y| ≤ k.K ∧ |F.acc t y| ≤ k.K ∧ |F.ux t y| ≤ k.K * k.K := by
  have hK := hF.good.one_le_K
  have hK0 : 0 < k.K := lt_of_lt_of_le one_pos hK
  have hKi : 0 < k.K⁻¹ := inv_pos.2 hK0
  obtain ⟨b1, b2⟩ := hF.box_τ t ht y
  have hτ : 0 < F.τ t y := hKi.trans_le b1
  have r1 : k.K⁻¹ ≤ F.ρ t y := inv_anti₀ hτ b2
  have r2 : F.ρ t y ≤ k.K := by
    have h := inv_anti₀ hKi b1
    rwa [inv_inv] at h
  have r3 : |F.ρ t y| ≤ k.K := by rwa [abs_of_pos (hKi.trans_le r1)]
  have hε : k.K * ε ≤ k.K := mul_le_of_le_one_right hK0.le hF.ε_le
  obtain ⟨u1, u2⟩ := hF.first_u t ht y
  exact ⟨⟨r1, r2⟩, r3, u1.trans hε, nr_term r3 (u2.trans hε) le_rfl⟩

/-- Everything at one point `(t, y, c)`, with the constants as variables. -/
private lemma nr_point {k : Consts} {N : ℕ} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsRaw k N T ε U F) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) {C₁ C₂ m₀ A : ℝ} (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hm₀ : 0 < m₀) (hA : 0 < A) (hq : 1 ≤ k.q)
    (hsmall : 2 * C₁ * (C₂ / m₀ * ε ^ N) ≤ 1)
    (hnear : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c, F.norm.gas p.1 p.2 c = F.gas p.1 p.2 c + F.fix p.1 p.2 c)
    (hgas : ∀ c : Vec3, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c) ∧ 0 < F.gas t y c ∧
      C₁⁻¹ * F.maxw t y c ≤ F.gas t y c ∧ F.gas t y c ≤ C₁ * F.maxw t y c)
    (hfix : ∀ c : Vec3, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) ((t, y), c) ∧
      |F.fix t y c| + ‖fderiv ℝ (F.fix t y) c‖ + |deriv (fun s => F.fix s y c) t| + |deriv (fun z => F.fix t z c) y| ≤ C₂ * ε ^ N ∧
      (1 ≤ ‖c‖ → F.fix t y c = 0 ∧ fderiv ℝ (F.fix t y) c = 0 ∧ deriv (fun s => F.fix s y c) t = 0 ∧ deriv (fun z => F.fix t z c) y = 0))
    (hmax : ∀ w : Vec3, ‖w‖ ≤ 1 → m₀ ≤ F.maxw t y w)
    (hfreq : ∀ v : Vec3, Integrable (fun w => ‖v - w‖ * F.maxw t y w) ∧ (∫ w, ‖v - w‖ * F.maxw t y w) ≤ A * ang v) (c : Vec3) :
    F.gas t y c ≤ 2 * F.norm.gas t y c ∧
      |F.norm.residual t y c - F.residual t y c| ≤
        ((1 + k.K + (k.K + k.K * k.K) * ‖(e1 : Vec3)‖) * C₂ * (C₁ / m₀) + 6 * C₁ * (C₂ / m₀) * C₁ * A) * ε ^ N * ang c ^ k.q *
          F.gas t y c := by
  have hK := hF.good.one_le_K
  have hK0 : 0 < k.K := lt_of_lt_of_le one_pos hK
  have hKi : 0 < k.K⁻¹ := inv_pos.2 hK0
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂
  have hε0 : 0 < ε := hF.ε_pos
  have he0 : 0 < ε ^ N := pow_pos hF.ε_pos N
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := nr_fields hF ht y
  have hρ0 : 0 < F.ρ t y := hKi.trans_le r1
  have hθ0 : 0 < F.θ t y := hKi.trans_le (hF.box_θ t ht y).1
  have hM : ∀ w, 0 < F.maxw t y w := fun w => nr_maxw_pos hρ0 hθ0 w
  obtain ⟨η, hη⟩ : ∃ x, x = C₂ / m₀ * ε ^ N := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  rw [← hη] at hsmall
  have hη1 : η ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hC₁ hη0
    linarith only [this, hsmall, hη0]
  have hhM : ∀ w, |F.fix t y w| ≤ η * F.maxw t y w := by
    intro w
    obtain ⟨_, b, z⟩ := hfix w
    rcases le_total 1 ‖w‖ with h | h
    · rw [(z h).1, abs_zero]
      exact mul_nonneg hη0 (hM w).le
    · have h1 : |F.fix t y w| ≤ C₂ * ε ^ N := by
        have a1 := norm_nonneg (fderiv ℝ (F.fix t y) w)
        have a2 := abs_nonneg (deriv (fun s => F.fix s y w) t)
        have a3 := abs_nonneg (deriv (fun z => F.fix t z w) y)
        linarith only [b, a1, a2, a3]
      have h2 : C₂ * ε ^ N = η * m₀ := by rw [hη]; field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hmax w h) hη0)
  obtain ⟨g1, g2, g3, g4⟩ := hgas c
  obtain ⟨f1, f2, f3⟩ := hfix c
  have hMg : F.maxw t y c ≤ C₁ * F.gas t y c := by
    have h1 := mul_le_mul_of_nonneg_left g3 hC₁0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC₁0.ne', one_mul] at h1
  have hng : F.norm.gas t y c = F.gas t y c + F.fix t y c := hnear.self_of_nhds c
  constructor
  · have h1 := (abs_le.1 (hhM c)).1
    have h2 := mul_le_mul_of_nonneg_left hMg hη0
    have h3 := mul_le_mul_of_nonneg_right hsmall g2.le
    rw [hng]
    nlinarith only [h1, h2, h3]
  -- the difference of the errors
  have hang1 := nr_one_le_ang c
  have hang0 : 0 < ang c := lt_of_lt_of_le one_pos hang1
  have hangq : 1 ≤ ang c ^ k.q := one_le_pow₀ hang1
  have hangq' : ang c ≤ ang c ^ k.q := le_self_pow₀ hang1 (by omega)
  obtain ⟨d1, d2, d3⟩ := nr_deriv (g := F.gas) (h := F.fix) (n := F.norm.gas) g1 f1 hnear
  have d3' : fderiv ℝ (F.norm.gas t y) c e1 = fderiv ℝ (F.gas t y) c e1 + fderiv ℝ (F.fix t y) c e1 := by
    rw [d3]
    rfl
  have hQe : F.norm.gas t y = fun w => F.gas t y w + F.fix t y w := funext hnear.self_of_nhds
  have hdiff : F.norm.residual t y c - F.residual t y c =
      (deriv (fun s => F.fix s y c) t + F.ρ t y * c 0 * deriv (fun z => F.fix t z c) y -
        (F.acc t y + c 0 * F.ux t y) * fderiv ℝ (F.fix t y) c e1) -
        (Q (fun w => F.gas t y w + F.fix t y w) c - Q (F.gas t y) c) := by
    have e0 : F.norm.residual t y c = deriv (fun s => F.norm.gas s y c) t + F.ρ t y * c 0 * deriv (fun z => F.norm.gas t z c) y
        - (F.acc t y + c 0 * F.ux t y) * fderiv ℝ (F.norm.gas t y) c e1 - Q (F.norm.gas t y) c := rfl
    have e0' : F.residual t y c = deriv (fun s => F.gas s y c) t + F.ρ t y * c 0 * deriv (fun z => F.gas t z c) y
        - (F.acc t y + c 0 * F.ux t y) * fderiv ℝ (F.gas t y) c e1 - Q (F.gas t y) c := rfl
    rw [e0, e0', d1, d2, d3', hQe]
    ring
  have hgm : Measurable (F.gas t y) := by
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun w => ?_)
    have h1 : ContinuousAt (fun x : Vec3 => (((t, y), x) : (ℝ × ℝ) × Vec3)) w := (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp (f := fun x : Vec3 => (((t, y), x) : (ℝ × ℝ) × Vec3)) (g := fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (x := w) (hgas w).1.continuousAt h1
  have hfm : Measurable (F.fix t y) := by
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun w => ?_)
    have h1 : ContinuousAt (fun x : Vec3 => (((t, y), x) : (ℝ × ℝ) × Vec3)) w := (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp (f := fun x : Vec3 => (((t, y), x) : (ℝ × ℝ) × Vec3)) (g := fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) (x := w) (hfix w).1.continuousAt h1
  have hgM : ∀ w, |F.gas t y w| ≤ C₁ * F.maxw t y w := by
    intro w
    rw [abs_of_pos (hgas w).2.1]
    exact (hgas w).2.2.2
  have hcoll : |Q (fun w => F.gas t y w + F.fix t y w) c - Q (F.gas t y) c| ≤
      6 * C₁ * (C₂ / m₀) * C₁ * A * ε ^ N * ang c ^ k.q * F.gas t y c := by
    have h1 := nr_Q_diff (M := F.maxw t y) c hgm hfm (fun w => (hM w).le) hC₁ hη0 hη1 hgM hhM
      (fun w σ => nr_maxw_post (F.ρ t y) (F.θ t y) c w σ) (hfreq c).1
    refine h1.trans ?_
    have h2 : (∫ w, ‖c - w‖ * F.maxw t y w) ≤ A * ang c ^ k.q := (hfreq c).2.trans (mul_le_mul_of_nonneg_left hangq' hA.le)
    have h3 : 0 ≤ 6 * C₁ * η := by positivity
    have h4 : 6 * C₁ * η * F.maxw t y c ≤ 6 * C₁ * η * (C₁ * F.gas t y c) := mul_le_mul_of_nonneg_left hMg h3
    have h5 : 0 ≤ A * ang c ^ k.q := mul_nonneg hA.le (zero_le_one.trans hangq)
    calc _ ≤ 6 * C₁ * η * F.maxw t y c * (A * ang c ^ k.q) := mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (hM c).le)
      _ ≤ 6 * C₁ * η * (C₁ * F.gas t y c) * (A * ang c ^ k.q) := mul_le_mul_of_nonneg_right h4 h5
      _ = _ := by rw [hη]; ring
  have hE := norm_nonneg (e1 : Vec3)
  obtain ⟨L, hL⟩ : ∃ x, x = 1 + k.K + (k.K + k.K * k.K) * ‖(e1 : Vec3)‖ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hlin : |deriv (fun s => F.fix s y c) t + F.ρ t y * c 0 * deriv (fun z => F.fix t z c) y -
        (F.acc t y + c 0 * F.ux t y) * fderiv ℝ (F.fix t y) c e1| ≤ L * C₂ * (C₁ / m₀) * ε ^ N * ang c ^ k.q * F.gas t y c := by
    rcases le_total 1 ‖c‖ with h | h
    · obtain ⟨_, z2, z3, z4⟩ := f3 h
      have z2' : fderiv ℝ (F.fix t y) c e1 = 0 := by
        rw [z2]
        rfl
      rw [z2', z3, z4, mul_zero, mul_zero, add_zero, sub_zero, abs_zero]
      have := g2.le
      positivity
    · have a0 := abs_nonneg (F.fix t y c)
      have a1 := norm_nonneg (fderiv ℝ (F.fix t y) c)
      have a2 := abs_nonneg (deriv (fun s => F.fix s y c) t)
      have a3 := abs_nonneg (deriv (fun z => F.fix t z c) y)
      have hH : 0 ≤ C₂ * ε ^ N := by positivity
      have b3 : |fderiv ℝ (F.fix t y) c e1| ≤ C₂ * ε ^ N * ‖(e1 : Vec3)‖ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [f2, a0, a2, a3]) hE)
      have b1 : |deriv (fun s => F.fix s y c) t| ≤ C₂ * ε ^ N := by linarith only [f2, a0, a1, a3]
      have b2 : |deriv (fun z => F.fix t z c) y| ≤ C₂ * ε ^ N := by linarith only [f2, a0, a1, a2]
      have h1 := nr_linear hK hE hH r3 r4 r5 ((nr_coord c).trans h) b1 b2 b3 rfl
      refine h1.trans ?_
      rw [← hL]
      have h2 : 1 ≤ C₁ / m₀ * F.gas t y c := by
        have h3 : m₀ ≤ C₁ * F.gas t y c := (hmax c h).trans hMg
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₀, one_mul]
        exact h3
      have h4 : 1 ≤ ang c ^ k.q * (C₁ / m₀ * F.gas t y c) := one_le_mul_of_one_le_of_one_le hangq h2
      calc L * (C₂ * ε ^ N) = L * (C₂ * ε ^ N) * 1 := (mul_one _).symm
        _ ≤ L * (C₂ * ε ^ N) * (ang c ^ k.q * (C₁ / m₀ * F.gas t y c)) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hL0 hH)
        _ = _ := by ring
  rw [hdiff, ← hL]
  calc _ ≤ _ := nr_sub _ _
    _ ≤ L * C₂ * (C₁ / m₀) * ε ^ N * ang c ^ k.q * F.gas t y c +
        6 * C₁ * (C₂ / m₀) * C₁ * A * ε ^ N * ang c ^ k.q * F.gas t y c := add_le_add hlin hcoll
    _ = _ := by ring

/-- The normalized function has an error of the same order in the equation. -/
theorem norm_res (K C₀ : ℝ) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : 2 ≤ N) : ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (T ε : ℝ) (U : ℝ → ℝ → State)
    (F : Approx), ε ≤ ε₀ → IsRaw k N T ε U F → ∀ t ∈ Icc 0 (T / ε), ∀ y c,
      |F.norm.residual t y c| ≤ C * (ε ^ N + (if F.Rs / 2 ≤ ‖c‖ then ε else 0)) * ang c ^ k.q * F.norm.gas t y c := by
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, le_rfl, fun k hk => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun T ε U F _ hF => ?_⟩⟩
    exact absurd (by rw [← hk.1]; exact hF.good.one_le_K) hK
  obtain ⟨C₁, hC₁, β, -, H₁⟩ := pre_gas K C₀ q
  obtain ⟨C₂, hC₂, H₂⟩ := fix_bounds K C₀ q N
  obtain ⟨C₃, -, H₃⟩ := norm_point K C₀ q hN
  obtain ⟨m₀, hm₀, A, hA, H₄⟩ := nr_maxw_bounds hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂
  obtain ⟨X, hX⟩ : ∃ x, x = (1 + K + (K + K * K) * ‖(e1 : Vec3)‖) * C₂ * (C₁ / m₀) + 6 * C₁ * (C₂ / m₀) * C₁ * A := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨2 * (K + X), by linarith only [hK, hX0], fun k hk => ?_⟩
  obtain ⟨ε₁, hε₁, H₃⟩ := H₃ k hk
  have hd : 0 < m₀ / (2 * C₁ * C₂) := by positivity
  refine ⟨min ε₁ (m₀ / (2 * C₁ * C₂)), ⟨lt_min hε₁.1 hd, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro T ε U F hε hF t ht y c
  have hn := (H₃ T ε U F (hε.trans (min_le_left _ _)) hF t ht y).1
  have hg := (H₁ k hk T ε U F hF.toIsPre t ht y).self_of_nhds
  have hf := H₂ k hk T ε U F hF t ht y
  obtain ⟨⟨r1, r2⟩, -, -, -⟩ := nr_fields hF ht y
  obtain ⟨s1, s2⟩ := hF.box_θ t ht y
  have hkK : k.K = K := hk.1
  have hkq : k.q = q := hk.2.2
  have hres := hF.res t ht y c
  rw [hkK] at r1 r2 s1 s2 hres
  obtain ⟨m1, m2⟩ := H₄ (F.ρ t y) (F.θ t y) r1 r2 s1 s2
  have hsmall : 2 * C₁ * (C₂ / m₀ * ε ^ N) ≤ 1 := by
    have h1 : ε ^ N ≤ ε := pow_le_of_le_one hF.ε_pos.le hF.ε_le (by omega)
    have h2 : ε ^ N ≤ m₀ / (2 * C₁ * C₂) := h1.trans (hε.trans (min_le_right _ _))
    have h3 : 0 ≤ 2 * C₁ * C₂ / m₀ := by positivity
    calc 2 * C₁ * (C₂ / m₀ * ε ^ N) = 2 * C₁ * C₂ / m₀ * ε ^ N := by ring
      _ ≤ 2 * C₁ * C₂ / m₀ * (m₀ / (2 * C₁ * C₂)) := mul_le_mul_of_nonneg_left h2 h3
      _ = 1 := by field_simp
  obtain ⟨p1, p2⟩ := nr_point hF ht y hC₁ hC₂ hm₀ hA (by rw [hkq]; exact hq) hsmall hn
    (fun c => ⟨(hg c).1, (hg c).2.1, (hg c).2.2.2.2.1, (hg c).2.2.2.2.2.1⟩)
    (fun c => ⟨(hf c).1, (hf c).2.1, (hf c).2.2.1⟩) m1 m2 c
  rw [hkK, ← hX] at p2
  have hs : (0 : ℝ) ≤ if F.Rs / 2 ≤ ‖c‖ then ε else 0 := by
    split_ifs
    · exact hF.ε_pos.le
    · exact le_rfl
  have hw : 0 ≤ ang c ^ k.q := pow_nonneg (zero_le_one.trans (nr_one_le_ang c)) _
  exact nr_final hK0.le hX0 (pow_pos hF.ε_pos N).le hs hw hres p2 p1 (hg c).2.1.le

end HilbertExpansion
