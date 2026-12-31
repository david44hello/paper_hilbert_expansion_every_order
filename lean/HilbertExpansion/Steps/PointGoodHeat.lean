-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointGoodAux

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 4.2: the heat flux
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The definitions, as formulas -/

private lemma ph_ang (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | (simp only [ang]; done)
    | (simp only [ang, Real.sqrt_eq_rpow]; done)

private lemma ph_rel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    relDensity a b = a * Real.log a - a * Real.log b - a + b := by
  rcases ha.eq_or_lt with h | h
  · subst h
    first
      | (simp [relDensity]; done)
      | (simp [relDensity, hb.ne']; done)
  · first
      | (simp only [relDensity]; ring1)
      | (simp only [relDensity, Real.log_div h.ne' hb.ne']; ring1)
      | (simp only [relDensity, Real.log_div h.ne' hb.ne', if_neg h.ne']; ring1)
      | (simp only [relDensity, Real.log_div h.ne' hb.ne', if_pos h]; ring1)

private lemma ph_max (a : ℝ) (V : Vec3) {ϑ : ℝ} (hϑ : 0 < ϑ) (v : Vec3) :
    maxwellian a V ϑ v = a * (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) * Real.exp (-((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2)) := by
  have h0 : (0 : ℝ) < 2 * Real.pi * ϑ := by positivity
  have k1 : (-(3 : ℝ) / 2) = -(3 / 2) := by ring
  have k2 : -‖v - V‖ ^ 2 / (2 * ϑ) = -((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2) := by rw [neg_div, div_eq_inv_mul]
  have k3 : -(‖v - V‖ ^ 2 / (2 * ϑ)) = -((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2) := by rw [div_eq_inv_mul]
  first
    | (simp only [maxwellian, k1, k2]; done)
    | (simp only [maxwellian, k1, k3]; done)
    | (simp only [maxwellian]; ring_nf; done)
    | (simp only [maxwellian, Real.rpow_neg h0.le]; ring_nf; done)
    | (simp only [maxwellian, Real.rpow_neg h0.le, div_eq_mul_inv]; ring_nf; done)

private lemma ph_gas (P : Loc) (v : Vec3) :
    P.gas v = maxwellian P.S.ρ (P.S.u • e1) P.S.θ v * Real.exp (P.ψ v) := by
  first
    | rfl
    | (simp only [Loc.gas, State.gas]; done)
    | (simp only [Loc.gas, State.gas]; ring1)

private lemma ph_loc (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) :
    P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := by
  first
    | rfl
    | (simp only [Loc.locGas]; done)
    | (simp only [Loc.locGas]; ring1)

private lemma ph_tt (P : Loc) (ε : ℝ) (N : ℕ) (g : Vec3 → ℝ) :
    P.tt ε N g = (prodψ P.ψ g).toReal + ε ^ N := by
  first
    | rfl
    | (simp only [Loc.tt]; done)
    | (simp only [Loc.tt]; ring1)

private lemma ph_dens (g : Vec3 → ℝ) : dens g = ∫ v, g v := by
  first
    | rfl
    | (simp only [dens]; done)

private lemma ph_massFlux (g : Vec3 → ℝ) : massFlux g = ∫ v, v 0 * g v := by
  first
    | rfl
    | (simp only [massFlux]; done)
    | (simp only [massFlux, mul_comm]; done)

private lemma ph_box_low {S : State} {m B : ℝ} (h : S.InBox m B) : m ≤ S.ρ ∧ m ≤ S.θ := by
  first
    | (cases h; constructor <;> assumption)
    | (unfold State.InBox at h; casesm* _ ∧ _; constructor <;> assumption)
    | (simp only [State.InBox, Set.mem_Icc] at h; casesm* _ ∧ _; constructor <;> assumption)
    | exact ⟨h.1.1, h.2.1.1⟩
    | exact ⟨h.1.1, h.2.2.1⟩

private lemma ph_adm {P : Loc} {m B K b δ ε : ℝ} {q : ℕ} (h : P.Adm m B K q b δ ε) :
    P.S.InBox m B ∧ Measurable P.ψ := by
  first
    | (cases h; constructor <;> assumption)
    | (unfold Loc.Adm at h; casesm* _ ∧ _; constructor <;> assumption)
    | exact ⟨h.1, h.2.1⟩

private lemma ph_near_ent {P : Loc} {κ R : ℝ} {A : ℕ} {g : Vec3 → ℝ} (h : P.Near κ A R g) : velEnt g P.gas ≤ κ := by
  first
    | (cases h; apply le_of_lt; assumption)
    | (cases h; assumption)
    | (unfold Loc.Near at h; casesm* _ ∧ _; apply le_of_lt; assumption)
    | (unfold Loc.Near at h; casesm* _ ∧ _; assumption)
    | exact h.2.1.le
    | exact h.1.le

private lemma ph_fin_meas {g : Vec3 → ℝ} (h : VelFin g) : Measurable g := h.meas

private lemma ph_fin_nonneg {g : Vec3 → ℝ} (h : VelFin g) : ∀ v, 0 ≤ g v := h.nonneg

/-- The ball `𝖡₀` is bounded. -/
private lemma ph_ball_norm (R : ℝ) (g : Vec3 → ℝ) : ∃ M : ℝ, ∀ v ∈ ballB R g, ‖v‖ ≤ M := by
  refine ⟨‖bulkCenter g‖ + R * bulkRadius g, fun v hv => ?_⟩
  have h1 : ‖v - bulkCenter g‖ ≤ R * bulkRadius g := mem_closedBall_iff_norm.1 hv
  have h2 := norm_le_norm_sub_add v (bulkCenter g)
  linarith

/-- The first derivatives of the temperature of the reference. -/
private lemma ph_first (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ), 0 < ε →
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ y' : ℝ,
        |deriv (fun s => F.θ s y') t| ≤ C * ε ∧ |deriv (F.θ t) y'| ≤ C * ε := by
  refine ⟨1 + |K| + |C₀|, by linarith [abs_nonneg K, abs_nonneg C₀], ?_⟩
  intro b δ T ε U F r hε h t ht y'
  have hK : K * ε ≤ (1 + |K| + |C₀|) * ε :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K, abs_nonneg C₀]) hε.le
  have hC : C₀ * ε ≤ (1 + |K| + |C₀|) * ε :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀, abs_nonneg K]) hε.le
  have a1 := abs_nonneg (deriv (fun s => F.θ s y') t)
  have a2 := abs_nonneg (deriv (F.θ t) y')
  first
    | exact ⟨(h.first_θ t ht y').1.trans hK, (h.first_θ t ht y').2.trans hK⟩
    | exact ⟨(h.first_θ t ht y').1.trans hC, (h.first_θ t ht y').2.trans hC⟩
    | (have h1 := h.first_θ t ht y'; (try dsimp only at h1); constructor <;> linarith)
    | (have h1 := h.first_θ t y' ht; (try dsimp only at h1); constructor <;> linarith [h1.1, h1.2])
    | (have h1 := h.first_θ ht y'; (try dsimp only at h1); constructor <;> linarith [h1.1, h1.2])
    | (have h1 := h.first_θ ht y'; (try dsimp only at h1); constructor <;> linarith)

/-! ### The weight -/

private lemma ph_one_le (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

private lemma ph_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [ph_ang, Real.sq_sqrt (by positivity)]

private lemma ph_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  by_contra h
  have h1 := mul_pos (sub_pos.2 (not_le.1 h)) (by linarith [ph_one_le v, norm_nonneg v] : 0 < ‖v‖ + ang v)
  nlinarith only [h1, ph_ang_sq v]

private lemma ph_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  rw [ph_ang]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [norm_nonneg v]

private lemma ph_ang_cont : Continuous (ang : Vec3 → ℝ) := by
  have h : (ang : Vec3 → ℝ) = fun v => Real.sqrt (1 + ‖v‖ ^ 2) := funext ph_ang
  rw [h]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

private lemma ph_coord (v : Vec3) : |v 0| ≤ ‖v‖ := by
  first
    | exact PiLp.norm_apply_le v 0
    | simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0

private lemma ph_coord_cont : Continuous (fun v : Vec3 => v 0) := by
  first
    | fun_prop
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous

private lemma ph_ball (R : ℝ) (g : Vec3 → ℝ) : ∃ M : ℝ, ∀ v ∈ ballB R g, ang v ≤ M := by
  obtain ⟨M, hM⟩ := ph_ball_norm R g
  exact ⟨1 + M, fun v hv => (ph_ang_le v).trans (by linarith [hM v hv])⟩

/-! ### The entropy density -/

private lemma ph_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a * (Real.log b - Real.log a) ≤ b - a := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a - 1) = b - a := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
  linarith

private lemma ph_alg0 {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a - b ≤ a * p) (h2 : b * p ≤ a - b) :
    a * p - a + b ≤ p ^ 2 * (a + b) := by
  rcases le_total 0 p with hp | hp
  · have h3 := mul_le_mul_of_nonneg_right h1 hp
    have h4 := mul_nonneg (sq_nonneg p) hb.le
    nlinarith only [h3, h4, h2]
  · have h3 := mul_le_mul_of_nonpos_right h2 hp
    have h4 := mul_nonneg (sq_nonneg p) ha.le
    nlinarith only [h3, h4, h2]

private lemma ph_rel_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    relDensity a b ≤ (Real.log a - Real.log b) ^ 2 * (a + b) := by
  have h1 := ph_tangent ha hb
  have h2 := ph_tangent hb ha
  have h3 := ph_alg0 (p := Real.log a - Real.log b) ha hb (by linarith) (by linarith)
  rw [ph_rel ha.le hb]
  linarith

private lemma ph_rel_nonneg {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) : 0 ≤ relDensity x b := by
  rw [ph_rel hx hb]
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have h1 := ph_tangent h hb
    linarith

private lemma ph_rel_split {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    relDensity x b = relDensity x a + (x - a) * (Real.log a - Real.log b) + relDensity a b := by
  rw [ph_rel hx hb, ph_rel hx ha, ph_rel ha.le hb]
  ring

/-- The three terms at one velocity. -/
private lemma ph_point {x a b A D c' Q : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hA : 1 ≤ A) (hc : 0 ≤ c')
    (hD : |D| ≤ c' * A) (hp : |Real.log a - Real.log b| ≤ Q * A ^ 2) :
    D * relDensity x b ≤ c' * (A * relDensity x a) + c' * Q * (A ^ 3 * |x - a|) + c' * Q ^ 2 * (A ^ 5 * (a + b)) := by
  have h1 : D * relDensity x b ≤ c' * A * relDensity x b :=
    mul_le_mul_of_nonneg_right ((le_abs_self D).trans hD) (ph_rel_nonneg hx hb)
  have h2 : (x - a) * (Real.log a - Real.log b) ≤ |x - a| * (Q * A ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have h3 : (Real.log a - Real.log b) ^ 2 ≤ (Q * A ^ 2) ^ 2 := by
    rw [← sq_abs (Real.log a - Real.log b)]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have h4 : relDensity a b ≤ (Q * A ^ 2) ^ 2 * (a + b) :=
    (ph_rel_sq ha hb).trans (mul_le_mul_of_nonneg_right h3 (add_pos ha hb).le)
  have h5 : relDensity x b ≤ relDensity x a + |x - a| * (Q * A ^ 2) + (Q * A ^ 2) ^ 2 * (a + b) := by
    rw [ph_rel_split hx ha hb]
    linarith
  have h6 : 0 ≤ c' * A := mul_nonneg hc (by linarith)
  calc D * relDensity x b ≤ c' * A * relDensity x b := h1
    _ ≤ c' * A * (relDensity x a + |x - a| * (Q * A ^ 2) + (Q * A ^ 2) ^ 2 * (a + b)) :=
        mul_le_mul_of_nonneg_left h5 h6
    _ = _ := by ring

/-! ### Maxwellians in a box -/

private lemma ph_max_pos {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (V v : Vec3) : 0 < maxwellian a V ϑ v := by
  rw [ph_max a V hϑ v]
  have h0 : (0 : ℝ) < 2 * Real.pi * ϑ := by positivity
  exact mul_pos (mul_pos ha (Real.rpow_pos_of_pos h0 _)) (Real.exp_pos _)

private lemma ph_max_meas (a : ℝ) (V : Vec3) {ϑ : ℝ} (hϑ : 0 < ϑ) : Measurable (maxwellian a V ϑ) := by
  have h : maxwellian a V ϑ =
      fun v => a * (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) * Real.exp (-((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2)) :=
    funext (ph_max a V hϑ)
  rw [h]
  have h1 : Continuous (fun v : Vec3 => -((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2)) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).neg
  have h2 : Continuous (fun v : Vec3 =>
      a * (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) * Real.exp (-((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2))) :=
    continuous_const.mul (Real.continuous_exp.comp h1)
  exact h2.measurable

private lemma ph_log {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (V v : Vec3) :
    Real.log (maxwellian a V ϑ v) =
      Real.log a - 3 / 2 * (Real.log (2 * Real.pi) + Real.log ϑ) - (2 * ϑ)⁻¹ * ‖v - V‖ ^ 2 := by
  have h0 : (0 : ℝ) < 2 * Real.pi * ϑ := by positivity
  have h1 := Real.rpow_pos_of_pos h0 (-(3 / 2) : ℝ)
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [ph_max a V hϑ v, Real.log_mul (mul_pos ha h1).ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' h1.ne',
    Real.log_rpow h0, Real.log_exp, Real.log_mul h2 hϑ.ne']
  ring

private lemma ph_logdiff {L x y : ℝ} (hL : 0 < L) (hx : L⁻¹ ≤ x) (hy : L⁻¹ ≤ y) :
    |Real.log x - Real.log y| ≤ L * |x - y| := by
  have key : ∀ s t : ℝ, L⁻¹ ≤ s → L⁻¹ ≤ t → Real.log s - Real.log t ≤ L * |s - t| := by
    intro s t hs ht
    have hi : 0 < L⁻¹ := inv_pos.mpr hL
    have hs0 : 0 < s := hi.trans_le hs
    have ht0 : 0 < t := hi.trans_le ht
    have h1 : Real.log (s / t) ≤ s / t - 1 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
    rw [Real.log_div hs0.ne' ht0.ne'] at h1
    have h2 : s / t - 1 = t⁻¹ * (s - t) := by
      rw [mul_sub, inv_mul_cancel₀ ht0.ne', div_eq_inv_mul]
    have h3 : t⁻¹ ≤ L := (inv_le_comm₀ hL ht0).1 ht
    have h4 : t⁻¹ * (s - t) ≤ L * |s - t| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 ht0.le)).trans
        (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
    linarith
  refine abs_sub_le_iff.2 ⟨key x y hx hy, ?_⟩
  rw [abs_sub_comm x y]
  exact key y x hy hx

private lemma ph_quad {L A α β x y s₂ s₃ : ℝ} (hL : 1 ≤ L) (hα0 : 0 ≤ α) (hα : α ≤ L)
    (hd : |α - β| ≤ L ^ 2 * s₃) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ 2 * L * A) (hy : y ≤ 2 * L * A)
    (hxy : |x - y| ≤ s₂) : |α * x ^ 2 - β * y ^ 2| ≤ 4 * L ^ 2 * A * s₂ + 4 * L ^ 4 * A ^ 2 * s₃ := by
  have h1 : α * x ^ 2 - β * y ^ 2 = α * ((x - y) * (x + y)) + (α - β) * y ^ 2 := by ring
  have h2 : |(x - y) * (x + y)| ≤ s₂ * (4 * L * A) := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
    exact mul_le_mul hxy (by linarith) (add_nonneg hx0 hy0) ((abs_nonneg _).trans hxy)
  have h3 : |α * ((x - y) * (x + y))| ≤ L * (s₂ * (4 * L * A)) := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul hα h2 (abs_nonneg _) (by linarith)
  have h4 : y ^ 2 ≤ (2 * L * A) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have h5 : |(α - β) * y ^ 2| ≤ L ^ 2 * s₃ * (2 * L * A) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul hd h4 (sq_nonneg y) ((abs_nonneg _).trans hd)
  rw [h1]
  calc |α * ((x - y) * (x + y)) + (α - β) * y ^ 2|
      ≤ |α * ((x - y) * (x + y))| + |(α - β) * y ^ 2| := abs_add_le _ _
    _ ≤ L * (s₂ * (4 * L * A)) + L ^ 2 * s₃ * (2 * L * A) ^ 2 := add_le_add h3 h5
    _ = _ := by ring

private lemma ph_sum {L A s₁ s₂ s₃ E₁ E₂ E₃ : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) (h3 : 0 ≤ s₃)
    (hE₁ : |E₁| ≤ L * s₁) (hE₂ : |E₂| ≤ L * s₃) (hE₃ : |E₃| ≤ 4 * L ^ 2 * A * s₂ + 4 * L ^ 4 * A ^ 2 * s₃) :
    |E₁ - 3 / 2 * E₂ - E₃| ≤ 10 * L ^ 4 * (s₁ + s₂ + s₃) * A ^ 2 := by
  have hL4 : (0 : ℝ) ≤ L ^ 4 := by positivity
  have hA2 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA
  have w1 : L ≤ L ^ 4 * A ^ 2 :=
    (le_self_pow₀ hL (by norm_num)).trans (le_mul_of_one_le_right hL4 hA2)
  have w2 : L ^ 2 * A ≤ L ^ 4 * A ^ 2 :=
    mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (le_self_pow₀ hA (by norm_num)) (by linarith) hL4
  have m1 := mul_le_mul_of_nonneg_right w1 h1
  have m2 := mul_le_mul_of_nonneg_right w2 h2
  have m3 := mul_le_mul_of_nonneg_right w1 h3
  have n1 : 0 ≤ L ^ 4 * A ^ 2 * s₁ := by positivity
  have n2 : 0 ≤ L ^ 4 * A ^ 2 * s₂ := by positivity
  have n3 : 0 ≤ L ^ 4 * A ^ 2 * s₃ := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 hE₁
  obtain ⟨b1, b2⟩ := abs_le.1 hE₂
  obtain ⟨c1, c2⟩ := abs_le.1 hE₃
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [m1, m2, m3, n1, n2, n3, a1, a2, b1, b2, c1, c2]
  · linarith only [m1, m2, m3, n1, n2, n3, a1, a2, b1, b2, c1, c2]

private lemma ph_inv_diff {L ϑ θ : ℝ} (hL : 1 ≤ L) (hϑ : L⁻¹ ≤ ϑ) (hθ : L⁻¹ ≤ θ) :
    (2 * ϑ)⁻¹ ≤ L ∧ |(2 * ϑ)⁻¹ - (2 * θ)⁻¹| ≤ L ^ 2 * |ϑ - θ| := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.mpr hL0
  have p1 : 0 < ϑ := hi.trans_le hϑ
  have p2 : 0 < θ := hi.trans_le hθ
  have i1 : ϑ⁻¹ ≤ L := (inv_le_comm₀ hL0 p1).1 hϑ
  have i2 : θ⁻¹ ≤ L := (inv_le_comm₀ hL0 p2).1 hθ
  have j1 : 0 < ϑ⁻¹ := inv_pos.mpr p1
  have j2 : 0 < θ⁻¹ := inv_pos.mpr p2
  have hz : ϑ⁻¹ * θ⁻¹ ≤ L * L := mul_le_mul i1 i2 j2.le hL0.le
  have hz0 : 0 < ϑ⁻¹ * θ⁻¹ := mul_pos j1 j2
  constructor
  · rw [mul_inv]
    linarith
  · have h1 : (2 * ϑ)⁻¹ - (2 * θ)⁻¹ = 2⁻¹ * (ϑ⁻¹ * θ⁻¹) * (θ - ϑ) := by
      have t1 : ϑ⁻¹ * ϑ = 1 := inv_mul_cancel₀ p1.ne'
      have t2 : θ⁻¹ * θ = 1 := inv_mul_cancel₀ p2.ne'
      rw [mul_inv, mul_inv]
      first
        | linear_combination (-(2⁻¹ * ϑ⁻¹)) * t2 + (2⁻¹ * θ⁻¹) * t1
        | (field_simp; done)
        | (field_simp; ring1)
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹ * (ϑ⁻¹ * θ⁻¹)), abs_sub_comm θ ϑ]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith only [hz, hz0]

/-- The polynomial `𝗉 = log (M_b/M̂)` is small. -/
private lemma ph_p {L : ℝ} (hL : 1 ≤ L) {a ρ ϑ θ : ℝ} {V W : Vec3} (ha : L⁻¹ ≤ a) (hρ : L⁻¹ ≤ ρ) (hϑ : L⁻¹ ≤ ϑ)
    (hθ : L⁻¹ ≤ θ) (hV : ‖V‖ ≤ L) (hW : ‖W‖ ≤ L) (v : Vec3) :
    |Real.log (maxwellian a V ϑ v) - Real.log (maxwellian ρ W θ v)| ≤
      10 * L ^ 4 * (|a - ρ| + ‖V - W‖ + |ϑ - θ|) * ang v ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.mpr hL0
  have hA := ph_one_le v
  have hn := ph_norm_le v
  have k1 : ang v ≤ L * ang v := le_mul_of_one_le_left (by linarith) hL
  have k2 : L ≤ L * ang v := le_mul_of_one_le_right hL0.le hA
  have hx : ‖v - V‖ ≤ 2 * L * ang v := by linarith [norm_sub_le v V]
  have hy : ‖v - W‖ ≤ 2 * L * ang v := by linarith [norm_sub_le v W]
  have hxy : |‖v - V‖ - ‖v - W‖| ≤ ‖V - W‖ := by
    have h := abs_norm_sub_norm_le (v - V) (v - W)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev W V] at h
  obtain ⟨d1, d2⟩ := ph_inv_diff hL hϑ hθ
  have p1 : 0 < ϑ := hi.trans_le hϑ
  have h3 := ph_quad (A := ang v) hL (by positivity : (0 : ℝ) ≤ (2 * ϑ)⁻¹) d1 d2 (norm_nonneg (v - V))
    (norm_nonneg (v - W)) hx hy hxy
  have h := ph_sum hL hA (abs_nonneg (a - ρ)) (norm_nonneg (V - W)) (abs_nonneg (ϑ - θ)) (ph_logdiff hL0 ha hρ)
    (ph_logdiff hL0 hϑ hθ) h3
  have hE : Real.log (maxwellian a V ϑ v) - Real.log (maxwellian ρ W θ v) =
      (Real.log a - Real.log ρ) - 3 / 2 * (Real.log ϑ - Real.log θ) -
        ((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2 - (2 * θ)⁻¹ * ‖v - W‖ ^ 2) := by
    rw [ph_log (hi.trans_le ha) p1 V v, ph_log (hi.trans_le hρ) (hi.trans_le hθ) W v]
    ring
  rw [hE]
  exact h

private lemma ph_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 3 ≤ 27 * Real.exp x := by
  have h1 : x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
  have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ x / 3) h1 3
  have h3 : Real.exp (x / 3) ^ 3 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3] at h2
  nlinarith only [h2]

private lemma ph_expo {L ϑ : ℝ} (hL : 1 ≤ L) {V : Vec3} (hV : ‖V‖ ≤ L) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ L) (v : Vec3) :
    -((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2) ≤ L / 2 - (4 * L)⁻¹ * ‖v‖ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have t1 : ‖v‖ ≤ ‖v - V‖ + L := by
    have h := norm_add_le (v - V) V
    rw [sub_add_cancel] at h
    linarith
  have t2 : ‖v‖ ^ 2 ≤ 2 * ‖v - V‖ ^ 2 + 2 * L ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg v) t1 2
    nlinarith only [h, sq_nonneg (‖v - V‖ - L)]
  have t3 : (2 * L)⁻¹ ≤ (2 * ϑ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have t4 := mul_le_mul_of_nonneg_right t3 (sq_nonneg ‖v - V‖)
  have t5 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ (2 * L)⁻¹)
  have i1 : (2 * L)⁻¹ * L ^ 2 = L / 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
  have i2 : (4 * L)⁻¹ = (2 * L)⁻¹ / 2 := by
    first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
  rw [i2]
  have t6 : (2 * L)⁻¹ * (2 * ‖v - V‖ ^ 2 + 2 * L ^ 2) =
      2 * ((2 * L)⁻¹ * ‖v - V‖ ^ 2) + 2 * ((2 * L)⁻¹ * L ^ 2) := by ring
  have t7 : (2 * L)⁻¹ / 2 * ‖v‖ ^ 2 = ((2 * L)⁻¹ * ‖v‖ ^ 2) / 2 := by ring
  rw [t6, i1] at t5
  rw [t7]
  linarith

private lemma ph_poly {L : ℝ} (hL : 1 ≤ L) (v : Vec3) :
    ang v ^ 5 ≤ 27 * (8 * L) ^ 3 * Real.exp ((8 * L)⁻¹ * (1 + ‖v‖ ^ 2)) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (8 * L)⁻¹ * (1 + ‖v‖ ^ 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have h1 : 1 + ‖v‖ ^ 2 = 8 * L * X := by
    rw [hX, ← mul_assoc, mul_inv_cancel₀ (by positivity : (8 * L : ℝ) ≠ 0), one_mul]
  have h2 : ang v ^ 5 ≤ ang v ^ 6 := pow_le_pow_right₀ (ph_one_le v) (by norm_num)
  have h3 : ang v ^ 6 = (8 * L) ^ 3 * X ^ 3 := by
    have h : ang v ^ 6 = (ang v ^ 2) ^ 3 := by ring
    rw [h, ph_ang_sq, h1, mul_pow]
  have h4 := mul_le_mul_of_nonneg_left (ph_cube hX0) (by positivity : (0 : ℝ) ≤ (8 * L) ^ 3)
  rw [← hX]
  calc ang v ^ 5 ≤ (8 * L) ^ 3 * X ^ 3 := h2.trans h3.le
    _ ≤ (8 * L) ^ 3 * (27 * Real.exp X) := h4
    _ = _ := by ring

/-- One Gaussian for all Maxwellians in the box, with a power of the velocity. -/
private lemma ph_gauss {L : ℝ} (hL : 1 ≤ L) :
    ∃ A > (0 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), 0 ≤ a → a ≤ L → ‖V‖ ≤ L → L⁻¹ ≤ ϑ → ϑ ≤ L → ∀ v : Vec3,
      ang v ^ 5 * maxwellian a V ϑ v ≤ A * maxwellian 1 0 (4 * L) v := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.mpr hL0
  have hpi := Real.pi_pos
  obtain ⟨k₁, hk₁⟩ : ∃ x : ℝ, x = (2 * Real.pi * L⁻¹) ^ (-(3 / 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ x : ℝ, x = (2 * Real.pi * (4 * L)) ^ (-(3 / 2) : ℝ) := ⟨_, rfl⟩
  have p1 : 0 < k₁ := by
    rw [hk₁]
    exact Real.rpow_pos_of_pos (by positivity) _
  have p2 : 0 < k₂ := by
    rw [hk₂]
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨L * k₁ * (27 * (8 * L) ^ 3 * Real.exp (L / 2 + (8 * L)⁻¹)) * k₂⁻¹, by positivity, ?_⟩
  intro a V ϑ ha ha' hV h1 h2 v
  have hϑ : 0 < ϑ := hi.trans_le h1
  have h4L : (0 : ℝ) < 4 * L := by positivity
  rw [ph_max a V hϑ v, ph_max 1 0 h4L v, sub_zero, ← hk₂]
  have hbase : (0 : ℝ) < 2 * Real.pi * L⁻¹ := by positivity
  have hle : 2 * Real.pi * L⁻¹ ≤ 2 * Real.pi * ϑ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have c1 : (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) ≤ k₁ := by
    rw [hk₁]
    first
      | exact Real.rpow_le_rpow_of_nonpos hbase hle (by norm_num)
      | exact Real.rpow_le_rpow_of_exponent_nonpos hbase hle (by norm_num)
  have c0 : 0 ≤ (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have c2 := ph_expo hL hV hϑ h2 v
  have c3 := ph_poly hL v
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = (2 * Real.pi * ϑ) ^ (-(3 / 2) : ℝ) := ⟨_, rfl⟩
  rw [← hκ] at c1 c0 ⊢
  have m1 : a * κ * Real.exp (-((2 * ϑ)⁻¹ * ‖v - V‖ ^ 2)) ≤ L * k₁ * Real.exp (L / 2 - (4 * L)⁻¹ * ‖v‖ ^ 2) :=
    mul_le_mul (mul_le_mul ha' c1 c0 hL0.le) (Real.exp_le_exp.2 c2) (Real.exp_pos _).le (by positivity)
  have m2 := mul_le_mul c3 m1 (mul_nonneg (mul_nonneg ha c0) (Real.exp_pos _).le) (by positivity)
  have hE : Real.exp ((8 * L)⁻¹ * (1 + ‖v‖ ^ 2)) * Real.exp (L / 2 - (4 * L)⁻¹ * ‖v‖ ^ 2) =
      Real.exp (L / 2 + (8 * L)⁻¹) * Real.exp (-((2 * (4 * L))⁻¹ * ‖v‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have j1 : (4 * L)⁻¹ = 2 * (8 * L)⁻¹ := by
      first
        | ring1
        | (field_simp; done)
        | (field_simp; ring1)
        | (field_simp; norm_num; done)
    have j2 : (2 * (4 * L))⁻¹ = (8 * L)⁻¹ := by
      rw [show 2 * (4 * L) = 8 * L by ring]
    rw [j1, j2]
    ring
  refine m2.trans (le_of_eq ?_)
  have hk : k₂⁻¹ * k₂ = 1 := inv_mul_cancel₀ p2.ne'
  obtain ⟨X, hX⟩ : ∃ x, x = Real.exp ((8 * L)⁻¹ * (1 + ‖v‖ ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x, x = Real.exp (L / 2 - (4 * L)⁻¹ * ‖v‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = Real.exp (L / 2 + (8 * L)⁻¹) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x, x = Real.exp (-((2 * (4 * L))⁻¹ * ‖v‖ ^ 2)) := ⟨_, rfl⟩
  rw [← hX, ← hY, ← hZ, ← hW] at hE
  rw [← hX, ← hY, ← hZ, ← hW]
  calc 27 * (8 * L) ^ 3 * X * (L * k₁ * Y) = 27 * (8 * L) ^ 3 * (L * k₁) * (X * Y) := by ring
    _ = 27 * (8 * L) ^ 3 * (L * k₁) * (Z * W) * 1 := by rw [hE, mul_one]
    _ = 27 * (8 * L) ^ 3 * (L * k₁) * (Z * W) * (k₂⁻¹ * k₂) := by rw [hk]
    _ = _ := by ring

/-- The facts for `M e^φ`. -/
private lemma ph_E {L A : ℝ} (hL : 1 ≤ L) (hA0 : 0 < A)
    (hA : ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), 0 ≤ a → a ≤ L → ‖V‖ ≤ L → L⁻¹ ≤ ϑ → ϑ ≤ L → ∀ v : Vec3,
      ang v ^ 5 * maxwellian a V ϑ v ≤ A * maxwellian 1 0 (4 * L) v)
    {φ : Vec3 → ℝ} (hφm : Measurable φ) (hφ : ∀ v, |φ v| ≤ 1) {a ϑ : ℝ} {V : Vec3} (ha : L⁻¹ ≤ a) (ha' : a ≤ L)
    (hV : ‖V‖ ≤ L) (h1 : L⁻¹ ≤ ϑ) (h2 : ϑ ≤ L) {E : Vec3 → ℝ} (hE : ∀ v, E v = maxwellian a V ϑ v * Real.exp (φ v)) :
    Measurable E ∧ (∀ v, 0 < E v) ∧ Integrable E ∧
      (∀ v, ang v ^ 5 * E v ≤ Real.exp 1 * A * maxwellian 1 0 (4 * L) v) ∧
      ∀ v, Real.log (E v) = Real.log (maxwellian a V ϑ v) + φ v := by
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.mpr hL0
  have h4L : (0 : ℝ) < 4 * L := by positivity
  have a0 : 0 < a := hi.trans_le ha
  have t0 : 0 < ϑ := hi.trans_le h1
  have hm : Measurable E := by
    have h : E = fun v => maxwellian a V ϑ v * Real.exp (φ v) := funext hE
    rw [h]
    exact (ph_max_meas a V t0).mul (Real.measurable_exp.comp hφm)
  have hpos : ∀ v, 0 < E v := by
    intro v
    rw [hE v]
    exact mul_pos (ph_max_pos a0 t0 V v) (Real.exp_pos _)
  have hb : ∀ v, ang v ^ 5 * E v ≤ Real.exp 1 * A * maxwellian 1 0 (4 * L) v := by
    intro v
    have k1 : Real.exp (φ v) ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self _).trans (hφ v))
    have k2 := mul_le_mul (hA a V ϑ a0.le ha' hV h1 h2 v) k1 (Real.exp_pos _).le
      (mul_nonneg hA0.le (ph_max_pos one_pos h4L 0 v).le)
    rw [hE v]
    calc ang v ^ 5 * (maxwellian a V ϑ v * Real.exp (φ v))
        = ang v ^ 5 * maxwellian a V ϑ v * Real.exp (φ v) := by ring
      _ ≤ A * maxwellian 1 0 (4 * L) v * Real.exp 1 := k2
      _ = _ := by ring
  refine ⟨hm, hpos, ?_, hb, ?_⟩
  · refine Integrable.mono' ((gauss_int h4L).const_mul (Real.exp 1 * A)) hm.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    show ‖E v‖ ≤ Real.exp 1 * A * maxwellian 1 0 (4 * L) v
    rw [Real.norm_eq_abs, abs_of_pos (hpos v)]
    exact (le_mul_of_one_le_left (hpos v).le (one_le_pow₀ (ph_one_le v))).trans (hb v)
  · intro v
    rw [hE v, Real.log_mul (ph_max_pos a0 t0 V v).ne' (Real.exp_pos _).ne', Real.log_exp]

/-! ### The integrals over the ball -/

private lemma ph_bdd {B : Set Vec3} (hB : MeasurableSet B) {w f : Vec3 → ℝ} {N : ℝ} (hw : Measurable w)
    (hN : ∀ v ∈ B, |w v| ≤ N) (hf : Integrable f (volume.restrict B)) :
    Integrable (fun v => w v * f v) (volume.restrict B) := by
  have h1 : Integrable (fun v => N * ‖f v‖) (volume.restrict B) := hf.norm.const_mul N
  refine Integrable.mono' h1 (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hB).2 (Eventually.of_forall fun v hv => ?_)
  show ‖w v * f v‖ ≤ N * ‖f v‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hN v hv) (norm_nonneg _)

private lemma ph_integral {B : Set Vec3} (hB : MeasurableSet B) {f r d G : Vec3 → ℝ} {c₁ c₂ c₃ I₁ I₂ I₃ : ℝ}
    (hf : Integrable f (volume.restrict B)) (hr : Integrable r (volume.restrict B))
    (hd : Integrable d (volume.restrict B)) (hG : Integrable G) (hG0 : ∀ v, 0 ≤ G v) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (h3 : 0 ≤ c₃) (hp : ∀ v ∈ B, f v ≤ c₁ * r v + c₂ * d v + c₃ * G v) (i1 : (∫ v in B, r v) ≤ I₁)
    (i2 : (∫ v in B, d v) ≤ I₂) (i3 : (∫ v, G v) ≤ I₃) :
    (∫ v in B, f v) ≤ c₁ * I₁ + c₂ * I₂ + c₃ * I₃ := by
  have hGr : Integrable G (volume.restrict B) := hG.restrict
  have j1 : Integrable (fun v => c₁ * r v) (volume.restrict B) := hr.const_mul c₁
  have j2 : Integrable (fun v => c₂ * d v) (volume.restrict B) := hd.const_mul c₂
  have j3 : Integrable (fun v => c₃ * G v) (volume.restrict B) := hGr.const_mul c₃
  have j12 : Integrable (fun v => c₁ * r v + c₂ * d v) (volume.restrict B) := j1.add j2
  have j123 : Integrable (fun v => c₁ * r v + c₂ * d v + c₃ * G v) (volume.restrict B) := j12.add j3
  have k1 : (∫ v in B, f v) ≤ ∫ v in B, (c₁ * r v + c₂ * d v + c₃ * G v) := setIntegral_mono_on hf j123 hB hp
  have k2 : (∫ v in B, (c₁ * r v + c₂ * d v + c₃ * G v)) =
      c₁ * (∫ v in B, r v) + c₂ * (∫ v in B, d v) + c₃ * (∫ v in B, G v) := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
  have k3 : (∫ v in B, G v) ≤ I₃ := (setIntegral_le_integral hG (Eventually.of_forall hG0)).trans i3
  have m1 := mul_le_mul_of_nonneg_left i1 h1
  have m2 := mul_le_mul_of_nonneg_left i2 h2
  have m3 := mul_le_mul_of_nonneg_left k3 h3
  linarith

/-- The heat flux for abstract functions. -/
private lemma ph_core {B : Set Vec3} (hB : MeasurableSet B) {M : ℝ} (hM : ∀ v ∈ B, ang v ≤ M)
    {g Fb Fh G D : Vec3 → ℝ} {c' Q I₁ I₂ I₃ : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hg0 : ∀ v, 0 ≤ g v) (hgi : Integrable g)
    (hbm : Measurable Fb) (hb0 : ∀ v, 0 < Fb v) (hbi : Integrable Fb)
    (hhm : Measurable Fh) (hh0 : ∀ v, 0 < Fh v) (hhi : Integrable Fh)
    (hrel : Integrable (fun v => relDensity (g v) (Fh v)))
    (hDm : Measurable D) (hD : ∀ v, |D v| ≤ c' * ang v) (hc : 0 ≤ c') (hQ : 0 ≤ Q)
    (hp : ∀ v, |Real.log (Fb v) - Real.log (Fh v)| ≤ Q * ang v ^ 2)
    (hG5 : ∀ v, ang v ^ 5 * (Fb v + Fh v) ≤ G v) (hGi : Integrable G) (hG0 : ∀ v, 0 ≤ G v)
    (h1 : (∫ v in B, ang v * relDensity (g v) (Fb v)) ≤ I₁)
    (h2 : (∫ v in B, ang v ^ n * |g v - Fb v|) ≤ I₂) (h3 : (∫ v, G v) ≤ I₃) :
    IntegrableOn (fun v => D v * relDensity (g v) (Fh v)) B ∧
      (∫ v in B, D v * relDensity (g v) (Fh v)) ≤ c' * I₁ + c' * Q * I₂ + c' * Q ^ 2 * I₃ := by
  have hw : ∀ v : Vec3, 1 ≤ ang v := ph_one_le
  have hw0 : ∀ v : Vec3, 0 ≤ ang v := fun v => zero_le_one.trans (hw v)
  have int0 : Integrable (fun v => D v * relDensity (g v) (Fh v)) (volume.restrict B) :=
    ph_bdd hB (N := c' * M) hDm (fun v hv => (hD v).trans (mul_le_mul_of_nonneg_left (hM v hv) hc)) hrel.restrict
  have pm : Measurable (fun v => Real.log (Fb v) - Real.log (Fh v)) :=
    (Real.measurable_log.comp hbm).sub (Real.measurable_log.comp hhm)
  have intp : Integrable (fun v => (Real.log (Fb v) - Real.log (Fh v)) * g v) (volume.restrict B) :=
    ph_bdd hB (N := Q * M ^ 2) pm (fun v hv => (hp v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw0 v) (hM v hv) 2) hQ)) hgi.restrict
  have intr : Integrable (fun v => relDensity (g v) (Fb v)) (volume.restrict B) := by
    have he : (fun v => relDensity (g v) (Fb v)) = fun v => relDensity (g v) (Fh v) -
        (Real.log (Fb v) - Real.log (Fh v)) * g v + (Fb v - Fh v) := by
      funext v
      rw [ph_rel (hg0 v) (hb0 v), ph_rel (hg0 v) (hh0 v)]
      ring
    rw [he]
    exact (hrel.restrict.sub intp).add (hbi.restrict.sub hhi.restrict)
  have int1 : Integrable (fun v => ang v * relDensity (g v) (Fb v)) (volume.restrict B) :=
    ph_bdd hB (N := M) ph_ang_cont.measurable (fun v hv => by
      show |ang v| ≤ M
      rw [abs_of_nonneg (hw0 v)]
      exact hM v hv) intr
  have inta : Integrable (fun v => |g v - Fb v|) (volume.restrict B) := (hgi.restrict.sub hbi.restrict).abs
  have pn : Measurable (fun v : Vec3 => ang v ^ n) := (ph_ang_cont.pow n).measurable
  have int2 : Integrable (fun v => ang v ^ n * |g v - Fb v|) (volume.restrict B) :=
    ph_bdd hB (N := M ^ n) pn (fun v hv => by
      show |ang v ^ n| ≤ M ^ n
      rw [abs_of_nonneg (pow_nonneg (hw0 v) n)]
      exact pow_le_pow_left₀ (hw0 v) (hM v hv) n) inta
  have q1 : 0 ≤ c' * Q := mul_nonneg hc hQ
  have q2 : 0 ≤ c' * Q ^ 2 := mul_nonneg hc (sq_nonneg Q)
  refine ⟨int0, ph_integral hB int0 int1 int2 hGi hG0 hc q1 q2 ?_ h1 h2 h3⟩
  intro v _
  show D v * relDensity (g v) (Fh v) ≤ c' * (ang v * relDensity (g v) (Fb v)) +
    c' * Q * (ang v ^ n * |g v - Fb v|) + c' * Q ^ 2 * G v
  have k1 := ph_point (hg0 v) (hb0 v) (hh0 v) (hw v) hc (hD v) (hp v)
  have k2 : ang v ^ 3 * |g v - Fb v| ≤ ang v ^ n * |g v - Fb v| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw v) hn) (abs_nonneg _)
  have k3 := mul_le_mul_of_nonneg_left k2 q1
  have k4 := mul_le_mul_of_nonneg_left (hG5 v) q2
  linarith

/-! ### Moments of the gas -/

private lemma ph_alg1 {x b w E S X s r : ℝ} (hs : 0 < s) (hw : 1 ≤ w) (hE : 1 ≤ E) (hb0 : 0 < b) (hb : b ≤ 3 * S)
    (hy : s * w * |x - b| ≤ r + b * (E - 1 - s * w)) (hg : w * E * S ≤ X) : w * x ≤ s⁻¹ * (r + 3 * X) + 3 * X := by
  have hS : 0 ≤ S := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hE0 : 0 ≤ E := by linarith
  have a1 : b * E ≤ 3 * S * E := mul_le_mul_of_nonneg_right hb hE0
  have a2 : S * E ≤ w * (S * E) := le_mul_of_one_le_left (mul_nonneg hS hE0) hw
  have a3 : w * b ≤ w * (3 * S) := mul_le_mul_of_nonneg_left hb hw0
  have a4 : w * S ≤ w * S * E := le_mul_of_one_le_right (mul_nonneg hw0 hS) hE
  have k1 : b * E ≤ 3 * X := by nlinarith only [a1, a2, hg]
  have k2 : w * b ≤ 3 * X := by nlinarith only [a3, a4, hg]
  have k3 : 0 ≤ b * (1 + s * w) := by positivity
  have k4 : s * (w * |x - b|) ≤ r + 3 * X := by nlinarith only [hy, k1, k3]
  have k5 : w * |x - b| ≤ s⁻¹ * (r + 3 * X) := by
    have h := mul_le_mul_of_nonneg_left k4 (inv_pos.mpr hs).le
    rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at h
  have k6 : w * (x - b) ≤ w * |x - b| := mul_le_mul_of_nonneg_left (le_abs_self _) hw0
  nlinarith only [k2, k5, k6]

private lemma ph_mom {m B : ℝ} (hm : 0 < m) {P : Loc} (hS : P.S.InBox m B) (hψm : Measurable P.ψ)
    (hψ : ∀ v, |P.ψ v| ≤ 1) {g : Vec3 → ℝ} (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    (hrel : Integrable (fun v => relDensity (g v) (P.gas v))) :
    Integrable (fun v => ang v ^ 2 * g v) ∧ Integrable g := by
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A, hA, hb⟩ := gauss_bound (m := m) (B := B) hm 2
  obtain ⟨-, f1, f2, -⟩ := loc_gas_facts hm hS hψm hψ
  have hN : Integrable (fun v => 3 * (A * maxwellian 1 0 θ₂ v)) := ((gauss_int hθ₂).const_mul A).const_mul 3
  have hsum : Integrable (fun v => relDensity (g v) (P.gas v) + 3 * (A * maxwellian 1 0 θ₂ v)) := hrel.add hN
  have hdom : Integrable (fun v => s₀⁻¹ * (relDensity (g v) (P.gas v) + 3 * (A * maxwellian 1 0 θ₂ v)) +
      3 * (A * maxwellian 1 0 θ₂ v)) := (hsum.const_mul s₀⁻¹).add hN
  have h2m : Measurable (fun v => ang v ^ 2 * g v) := (ph_ang_cont.pow 2).measurable.mul hgm
  have hsq : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (ph_one_le v)
  have h2 : Integrable (fun v => ang v ^ 2 * g v) := by
    refine Integrable.mono' hdom h2m.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hw := hsq v
    have hsw : 0 ≤ s₀ * ang v ^ 2 := mul_nonneg hs₀.1.le (by linarith)
    have hE : 1 ≤ Real.exp (s₀ * ang v ^ 2) := Real.one_le_exp hsw
    show ‖ang v ^ 2 * g v‖ ≤ s₀⁻¹ * (relDensity (g v) (P.gas v) + 3 * (A * maxwellian 1 0 θ₂ v)) +
      3 * (A * maxwellian 1 0 θ₂ v)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (hg0 v))]
    exact ph_alg1 hs₀.1 hw hE (f1 v) (f2 v) (young_rel (hg0 v) (f1 v) hsw) (hb P.S hS v)
  refine ⟨h2, Integrable.mono' h2 hgm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)⟩
  show ‖g v‖ ≤ ang v ^ 2 * g v
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 v)]
  exact le_mul_of_one_le_left (hg0 v) (hsq v)

private lemma ph_dens_flux {g : Vec3 → ℝ} (hg0 : ∀ v, 0 ≤ g v) (h2 : Integrable (fun v => ang v ^ 2 * g v)) :
    |dens g| ≤ (∫ v, ang v ^ 2 * g v) ∧ |massFlux g| ≤ ∫ v, ang v ^ 2 * g v := by
  rw [ph_dens, ph_massFlux, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  have hle : ∀ v : Vec3, ang v ≤ ang v ^ 2 := fun v => le_self_pow₀ (ph_one_le v) (by norm_num)
  constructor
  · refine norm_integral_le_of_norm_le h2 (Eventually.of_forall fun v => ?_)
    show ‖g v‖ ≤ ang v ^ 2 * g v
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 v)]
    exact le_mul_of_one_le_left (hg0 v) (one_le_pow₀ (ph_one_le v))
  · refine norm_integral_le_of_norm_le h2 (Eventually.of_forall fun v => ?_)
    show ‖v 0 * g v‖ ≤ ang v ^ 2 * g v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 v)]
    exact mul_le_mul_of_nonneg_right (((ph_coord v).trans (ph_norm_le v)).trans (hle v)) (hg0 v)

private lemma ph_coef {d₁ d₂ y ρ f A C₂ τ : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C₂) (h1 : |d₁| ≤ τ) (h2 : |d₂| ≤ τ) (hy : |y| ≤ A)
    (hρ : |ρ| ≤ 2 * C₂) (hf : |f| ≤ 2 * C₂) : |d₁ + (y * ρ - f) * d₂| ≤ 5 * C₂ * τ * A := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans h1
  have hA0 : 0 ≤ A := by linarith
  have k1 : |y * ρ| ≤ A * (2 * C₂) := by
    rw [abs_mul]
    exact mul_le_mul hy hρ (abs_nonneg _) hA0
  have k2 : C₂ ≤ C₂ * A := le_mul_of_one_le_right (by linarith) hA
  have k3 : |y * ρ - f| ≤ 4 * (C₂ * A) := by
    obtain ⟨a1, a2⟩ := abs_le.1 k1
    obtain ⟨b1, b2⟩ := abs_le.1 hf
    exact abs_le.2 ⟨by nlinarith only [a1, b2, k2], by nlinarith only [a2, b1, k2]⟩
  have k4 : |(y * ρ - f) * d₂| ≤ 4 * (C₂ * A) * τ := by
    rw [abs_mul]
    exact mul_le_mul k3 h2 (abs_nonneg _) ((abs_nonneg _).trans k3)
  have k5 : 1 * τ ≤ C₂ * A * τ := mul_le_mul_of_nonneg_right (by linarith) hτ
  have k6 := abs_add_le d₁ ((y * ρ - f) * d₂)
  nlinarith only [k4, k5, k6, h1]

private lemma ph_box {Cb m a ρ ϑ θ σ : ℝ} {V W : Vec3} (hCb : 1 ≤ Cb) (hm : 0 < m) (hρ : m ≤ ρ) (hθ : m ≤ θ)
    (h1 : Cb⁻¹ ≤ a) (h2 : a ≤ Cb) (h3 : ‖V‖ ≤ Cb) (h4 : Cb⁻¹ ≤ ϑ) (h5 : ϑ ≤ Cb) (hσ : σ ≤ 1)
    (h6 : |a - ρ| + ‖V - W‖ + |ϑ - θ| ≤ Cb * σ) :
    1 ≤ 2 * Cb + m⁻¹ ∧
    ((2 * Cb + m⁻¹)⁻¹ ≤ a ∧ a ≤ 2 * Cb + m⁻¹ ∧ ‖V‖ ≤ 2 * Cb + m⁻¹ ∧ (2 * Cb + m⁻¹)⁻¹ ≤ ϑ ∧ ϑ ≤ 2 * Cb + m⁻¹) ∧
    ((2 * Cb + m⁻¹)⁻¹ ≤ ρ ∧ ρ ≤ 2 * Cb + m⁻¹ ∧ ‖W‖ ≤ 2 * Cb + m⁻¹ ∧ (2 * Cb + m⁻¹)⁻¹ ≤ θ ∧ θ ≤ 2 * Cb + m⁻¹) := by
  have hi : 0 < m⁻¹ := inv_pos.mpr hm
  have hCb0 : 0 < Cb := by linarith
  have hL0 : 0 < 2 * Cb + m⁻¹ := by linarith
  have k1 : (2 * Cb + m⁻¹)⁻¹ ≤ Cb⁻¹ := inv_anti₀ hCb0 (by linarith)
  have k2 : (2 * Cb + m⁻¹)⁻¹ ≤ m := (inv_le_comm₀ hL0 hm).2 (by linarith)
  have k3 : Cb * σ ≤ Cb := mul_le_of_le_one_right hCb0.le hσ
  have a1 := abs_nonneg (a - ρ)
  have a2 := norm_nonneg (V - W)
  have a3 := abs_nonneg (ϑ - θ)
  have b1 := neg_abs_le (a - ρ)
  have b3 := neg_abs_le (ϑ - θ)
  have b2 : ‖W‖ ≤ ‖V‖ + ‖V - W‖ := by
    have h := norm_sub_norm_le W V
    rw [norm_sub_rev W V] at h
    linarith
  exact ⟨by linarith, ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ### The bound at one point -/

private lemma ph_at {m B : ℝ} (hm : 0 < m) {Cb AG : ℝ} (hCb : 1 ≤ Cb) (hA0 : 0 < AG)
    (hAG : ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), 0 ≤ a → a ≤ 2 * Cb + m⁻¹ → ‖V‖ ≤ 2 * Cb + m⁻¹ → (2 * Cb + m⁻¹)⁻¹ ≤ ϑ →
      ϑ ≤ 2 * Cb + m⁻¹ → ∀ v : Vec3, ang v ^ 5 * maxwellian a V ϑ v ≤ AG * maxwellian 1 0 (4 * (2 * Cb + m⁻¹)) v)
    {P : Loc} (hS : P.S.InBox m B) (hψm : Measurable P.ψ) (hψ : ∀ v, |P.ψ v| ≤ 1) {g : Vec3 → ℝ}
    (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hrel : Integrable (fun v => relDensity (g v) (P.gas v)))
    {C₂ : ℝ} (hC₂ : 1 ≤ C₂) (hmom : (∫ v, ang v ^ 2 * g v) ≤ 2 * C₂) {e : ℝ} (he1 : e ≤ 1)
    {a : ℝ} {V : Vec3} {ϑ : ℝ} (h1 : Cb⁻¹ ≤ a) (h2 : a ≤ Cb) (h3 : ‖V‖ ≤ Cb) (h4 : Cb⁻¹ ≤ ϑ) (h5 : ϑ ≤ Cb)
    (h6 : |a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ| ≤ Cb * Real.sqrt e) {R I₁ I₂ : ℝ} {q : ℕ}
    (hI₁ : (∫ v in ballB R g, ang v * relDensity (g v) (P.locGas a V ϑ v)) ≤ I₁)
    (hI₂ : (∫ v in ballB R g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ I₂)
    {d₁ d₂ τ : ℝ} (hd₁ : |d₁| ≤ τ) (hd₂ : |d₂| ≤ τ) :
    IntegrableOn (fun v => (d₁ + (v 0 * dens g - massFlux g) * d₂) * relDensity (g v) (P.gas v)) (ballB R g) ∧
      (∫ v in ballB R g, (d₁ + (v 0 * dens g - massFlux g) * d₂) * relDensity (g v) (P.gas v)) ≤
        5 * C₂ * τ * I₁ + 5 * C₂ * τ * (10 * (2 * Cb + m⁻¹) ^ 4 * Cb * Real.sqrt e) * I₂ +
          5 * C₂ * τ * (10 * (2 * Cb + m⁻¹) ^ 4 * Cb * Real.sqrt e) ^ 2 * (2 * (Real.exp 1 * AG)) := by
  have hCb0 : 0 < Cb := by linarith
  have hσ : Real.sqrt e ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; exact he1⟩
  obtain ⟨b1, b2⟩ := ph_box_low hS
  obtain ⟨hL, ⟨x1, x2, x3, x4, x5⟩, ⟨y1, y2, y3, y4, y5⟩⟩ := ph_box hCb hm b1 b2 h1 h2 h3 h4 h5 hσ h6
  obtain ⟨L, hLdef⟩ : ∃ L, L = 2 * Cb + m⁻¹ := ⟨_, rfl⟩
  rw [← hLdef] at hL x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 ⊢
  simp only [← hLdef] at hAG
  have hL0 : 0 < L := by linarith
  have h4L : (0 : ℝ) < 4 * L := by positivity
  obtain ⟨p1, p2, p3, p4, p5⟩ := ph_E hL hA0 hAG hψm hψ x1 x2 x3 x4 x5 (ph_loc P a V ϑ)
  obtain ⟨r1, r2, r3, r4, r5⟩ := ph_E hL hA0 hAG hψm hψ y1 y2 y3 y4 y5 (ph_gas P)
  obtain ⟨M, hM⟩ := ph_ball R g
  obtain ⟨hm2, hgi⟩ := ph_mom hm hS hψm hψ hgm hg0 hrel
  obtain ⟨u1, u2⟩ := ph_dens_flux hg0 hm2
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hd₁
  have hGi : Integrable (fun v => 2 * (Real.exp 1 * AG) * maxwellian 1 0 (4 * L) v) :=
    (gauss_int h4L).const_mul (2 * (Real.exp 1 * AG))
  have hGe : (∫ v, 2 * (Real.exp 1 * AG) * maxwellian 1 0 (4 * L) v) ≤ 2 * (Real.exp 1 * AG) := by
    rw [integral_const_mul, gauss_mass h4L, mul_one]
  have hDc : Continuous (fun v : Vec3 => d₁ + (v 0 * dens g - massFlux g) * d₂) :=
    continuous_const.add (((ph_coord_cont.mul continuous_const).sub continuous_const).mul continuous_const)
  have hDm := hDc.measurable
  refine ph_core (pg_ball_meas R g) hM (n := q + 4) (by omega) hg0 hgi p1 p2 p3 r1 r2 r3 hrel hDm ?_ ?_ ?_ ?_ ?_ hGi
    ?_ hI₁ hI₂ hGe
  · intro v
    exact ph_coef (ph_one_le v) hC₂ hd₁ hd₂ ((ph_coord v).trans (ph_norm_le v)) (u1.trans hmom) (u2.trans hmom)
  · exact mul_nonneg (by linarith) hτ
  · positivity
  · intro v
    have k1 := ph_p hL x1 y1 x4 y4 x3 y3 v
    have k2 : Real.log (P.locGas a V ϑ v) - Real.log (P.gas v) =
        Real.log (maxwellian a V ϑ v) - Real.log (maxwellian P.S.ρ (P.S.u • e1) P.S.θ v) := by
      rw [p5 v, r5 v]
      ring
    rw [k2]
    refine k1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have k3 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 10 * L ^ 4)
    calc 10 * L ^ 4 * (|a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ|) ≤ 10 * L ^ 4 * (Cb * Real.sqrt e) := k3
      _ = _ := by ring
  · intro v
    have k1 := p4 v
    have k2 := r4 v
    show ang v ^ 5 * (P.locGas a V ϑ v + P.gas v) ≤ 2 * (Real.exp 1 * AG) * maxwellian 1 0 (4 * L) v
    calc ang v ^ 5 * (P.locGas a V ϑ v + P.gas v) = ang v ^ 5 * P.locGas a V ϑ v + ang v ^ 5 * P.gas v := by ring
      _ ≤ Real.exp 1 * AG * maxwellian 1 0 (4 * L) v + Real.exp 1 * AG * maxwellian 1 0 (4 * L) v := add_le_add k1 k2
      _ = _ := by ring
  · intro v
    exact mul_nonneg (by positivity) (ph_max_pos one_pos h4L 0 v).le

/-! ### Small numbers -/

private lemma ph_final {Cd C₁ Q₀ A' ε W t₀ D e n η : ℝ} (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hQ : 0 ≤ Q₀) (hA : 0 ≤ A')
    (hε : 0 ≤ ε) (hW : 1 ≤ W) (hD : 0 ≤ D) (hn : 0 ≤ n) (ht : t₀ = D + n) (he : 0 ≤ e)
    (hs : Cd * C₁ * (1 + Q₀) * (ε * W) ≤ min η 1) :
    Cd * ε * (C₁ * W * t₀) + Cd * ε * (Q₀ * Real.sqrt e) * (C₁ * Real.sqrt t₀) +
        Cd * ε * (Q₀ * Real.sqrt e) ^ 2 * A' ≤
      η * D + (1 + Cd * (Q₀ * C₁ + Q₀ ^ 2 * A')) * ε * e + (1 + Cd * (Q₀ * C₁ + Q₀ ^ 2 * A')) * n := by
  have h0 : 0 ≤ t₀ := by linarith
  have s1 := Real.sq_sqrt he
  have s2 := Real.sq_sqrt h0
  have r1 : Real.sqrt e * Real.sqrt t₀ ≤ e + t₀ := by
    nlinarith only [sq_nonneg (Real.sqrt e - Real.sqrt t₀), s1, s2, he, h0]
  have z0 : 0 ≤ Cd * ε * Q₀ * C₁ := by positivity
  have r2 := mul_le_mul_of_nonneg_left r1 z0
  have r3 : Cd * ε * Q₀ * C₁ * t₀ ≤ Cd * ε * Q₀ * C₁ * t₀ * W := le_mul_of_one_le_right (mul_nonneg z0 h0) hW
  have r4 := mul_le_mul_of_nonneg_right hs h0
  have r5 : min η 1 * t₀ ≤ η * D + 1 * n := by
    rw [ht, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hD) (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)
  have x0 : 0 ≤ Cd * (Q₀ * C₁ + Q₀ ^ 2 * A') := by positivity
  have r6 := mul_nonneg x0 hn
  have r7 := mul_nonneg hε he
  have t1 : Cd * ε * (Q₀ * Real.sqrt e) * (C₁ * Real.sqrt t₀) = Cd * ε * Q₀ * C₁ * (Real.sqrt e * Real.sqrt t₀) := by
    ring
  have t2 : Cd * ε * (Q₀ * Real.sqrt e) ^ 2 * A' = Cd * ε * Q₀ ^ 2 * A' * e := by
    rw [mul_pow, s1]
    ring
  rw [t1, t2]
  have t3 : Cd * C₁ * (1 + Q₀) * (ε * W) * t₀ = Cd * ε * (C₁ * W * t₀) + Cd * ε * Q₀ * C₁ * t₀ * W := by ring
  rw [t3] at r4
  have t4 : Cd * ε * Q₀ * C₁ * (e + t₀) = Cd * ε * Q₀ * C₁ * e + Cd * ε * Q₀ * C₁ * t₀ := by ring
  rw [t4] at r2
  have t5 : (1 + Cd * (Q₀ * C₁ + Q₀ ^ 2 * A')) * ε * e =
      ε * e + Cd * ε * Q₀ * C₁ * e + Cd * ε * Q₀ ^ 2 * A' * e := by ring
  have t6 : (1 + Cd * (Q₀ * C₁ + Q₀ ^ 2 * A')) * n = 1 * n + Cd * (Q₀ * C₁ + Q₀ ^ 2 * A') * n := by ring
  rw [t5, t6]
  linarith

private lemma ph_eps {b ε : ℝ} (hb : b * 7 ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (ε ^ (-b)) ^ 7 ≤ ε ^ (1 / 2 : ℝ) := by
  have h := eps_R_pow (b := b) hε 1 7
  rw [pow_one] at h
  rw [h]
  refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
  push_cast
  linarith

/-- The heat flux: the three terms in (4.7). The proof uses `pg_local`. -/
theorem pg_heat (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), entProd g ≠ ⊤ →
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            IntegrableOn (fun v => (deriv (fun s => F.θ s y') t + (v 0 * dens g - massFlux g) * deriv (F.θ t) y') *
              relDensity (g v) ((F.hat Y t x y').gas v)) (ballB (ε ^ (-b)) g) ∧
            (∫ v in ballB (ε ^ (-b)) g, (deriv (fun s => F.θ s y') t + (v 0 * dens g - massFlux g) * deriv (F.θ t) y') *
              relDensity (g v) ((F.hat Y t x y').gas v)) ≤
              η * (prodψ (F.hat Y t x y').ψ g).toReal + C * ε * velEnt g (F.hat Y t x y').gas + C * ε ^ (2 * K₀ + 10) := by
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨Cb, hCb, κ₀, hκ₀, δ₀, hδ₀, A₀, hloc⟩ := pg_local (m := m) (B := B) H hm K' q
  obtain ⟨Cθ, hCθ, hfirst⟩ := ph_first K c C₀ q K₀
  have hCb0 : 0 < Cb := lt_of_lt_of_le one_pos hCb
  have hmi : 0 < m⁻¹ := inv_pos.mpr hm
  have hL : 1 ≤ 2 * Cb + m⁻¹ := by linarith [hCb]
  obtain ⟨AG, hAG0, hAG⟩ := ph_gauss hL
  refine ⟨κ₀, hκ₀, δ₀, hδ₀, A₀, ?_⟩
  intro A hA
  obtain ⟨b₁, hb₁, hloc₁⟩ := hloc A hA
  have hq7 : (0 : ℝ) < 2 * ((q : ℝ) + 7) := by positivity
  refine ⟨min b₁ (1 / (2 * ((q : ℝ) + 7))), lt_min hb₁ (by positivity), ?_⟩
  intro b hb δ hδ
  have hb0 : 0 < b := hb.1
  have hbB : b * (2 * ((q : ℝ) + 7)) ≤ 1 := (le_div_iff₀ hq7).1 (hb.2.trans (min_le_right _ _))
  have hbqn : 0 ≤ b * (q : ℝ) := by positivity
  have hbq : b * (q : ℝ) ≤ 1 / 2 := by nlinarith only [hbB, hbqn, hb0]
  have hb7 : b * 7 ≤ 1 / 2 := by nlinarith only [hbB, hbqn, hb0]
  obtain ⟨C₁, hC₁, ε₁, hε₁, hl⟩ := hloc₁ b ⟨hb0, hb.2.trans (min_le_left _ _)⟩ (2 * K₀ + 10) (by omega)
  obtain ⟨C₂, hC₂, ε₂, hε₂, hmo⟩ := loc_moments (m := m) (B := B) hm K' q hb0 hbq
  obtain ⟨ε₃, hε₃, hps⟩ := psi_small K' q hb0 hbq one_pos
  obtain ⟨Q₀, hQ₀⟩ : ∃ x, x = 10 * (2 * Cb + m⁻¹) ^ 4 * Cb := ⟨_, rfl⟩
  have hQ₀p : 0 < Q₀ := by rw [hQ₀]; positivity
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂
  have hCθ0 : 0 < Cθ := lt_of_lt_of_le one_pos hCθ
  have hEp : 0 < 5 * C₂ * Cθ * C₁ * (1 + Q₀) := by positivity
  have hmin : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨ε₄, hε₄, hsm⟩ := eps_small (a := 1 / 2) (by norm_num) (div_pos hmin hEp)
  have hA' : 0 ≤ 2 * (Real.exp 1 * AG) := by positivity
  have hX : 0 ≤ 5 * C₂ * Cθ * (Q₀ * C₁ + Q₀ ^ 2 * (2 * (Real.exp 1 * AG))) := by positivity
  refine ⟨1 + 5 * C₂ * Cθ * (Q₀ * C₁ + Q₀ ^ 2 * (2 * (Real.exp 1 * AG))), by linarith,
    min (min ε₁ ε₂) (min ε₃ ε₄),
    ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 hε₄.1),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g _ hN
  have hε0 : 0 < ε := hε.1
  have e1' : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2' : ε ≤ ε₂ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3' : ε ≤ ε₃ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4' : ε ≤ ε₄ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := e1'.trans hε₁.2.le
  have hP := hadm b δ T ε U F r Y hF t ht x y'
  have hfin := pg_near_fin hN
  have hent := ph_near_ent hN
  obtain ⟨hd₁, hd₂⟩ := hfirst b δ T ε U F r hε0 hF t ht y'
  obtain ⟨P, hPdef⟩ : ∃ P, P = F.hat Y t x y' := ⟨_, rfl⟩
  rw [← hPdef] at hP hN hent ⊢
  obtain ⟨hS, hψm⟩ := ph_adm hP
  have hψ : ∀ v, |P.ψ v| ≤ 1 := (hps ε ⟨hε0, e3'⟩ m B δ P hP).1
  obtain ⟨a, V, ϑ, h1, h2, h3, h4, h5, h6, hI₂, hI₁⟩ := hl ε ⟨hε0, e1'⟩ δ hδ P hP g hN
  obtain ⟨hrel, he0, -, hmom, -⟩ := hmo ε ⟨hε0, e2'⟩ δ P hP g hfin
  have he1 : velEnt g P.gas ≤ 1 := hent.trans hκ₀.2.le
  have hmom2 : (∫ v, ang v ^ 2 * g v) ≤ 2 * C₂ := by
    refine hmom.trans ?_
    have h := mul_le_mul_of_nonneg_left he1 hC₂0.le
    nlinarith only [h]
  obtain ⟨res1, res2⟩ := ph_at hm hCb hAG0 hAG hS hψm hψ (ph_fin_meas hfin) (ph_fin_nonneg hfin) hrel hC₂ hmom2 he1
    h1 h2 h3 h4 h5 h6 hI₁ hI₂ hd₁ hd₂
  refine ⟨res1, res2.trans ?_⟩
  have hW : 1 ≤ (ε ^ (-b)) ^ 7 := one_le_pow₀ (one_le_R hb0.le ⟨hε0, hε1⟩)
  have hs : 5 * C₂ * Cθ * C₁ * (1 + Q₀) * (ε * (ε ^ (-b)) ^ 7) ≤ min η 1 := by
    have h := (ph_eps hb7 hε0 hε1).trans (hsm ε ⟨hε0, e4'⟩)
    refine le_trans (le_of_eq ?_) ((le_div_iff₀ hEp).1 h)
    ring
  have hf := ph_final (η := η) (by positivity : (0 : ℝ) ≤ 5 * C₂ * Cθ) hC₁0.le hQ₀p.le hA' hε0.le hW
    (ENNReal.toReal_nonneg : 0 ≤ (prodψ P.ψ g).toReal) (by positivity : (0 : ℝ) ≤ ε ^ (2 * K₀ + 10))
    (ph_tt P ε (2 * K₀ + 10) g) he0 hs
  rw [← hQ₀]
  refine le_trans (le_of_eq ?_) hf
  ring

end HilbertExpansion
