-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Moments

import Mathlib.Tactic

@[expose] public section

/-!
# The change of the reference `M̂ e^ψ`

If the parameters of two references differ at most by `d` and the functions `ψ` at most by `d ⟨v⟩²`, then the entropy relative to the second one is at
most `C` times the one relative to the first one plus `C d²`. The bound for the distance in `L¹` with the weight `⟨v⟩²` is proved in the same way.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The logarithm of a Maxwellian (from ChangeRef.lean) -/

private lemma abs_log_sub_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ x y : ℝ, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    have h3 : (x - y) / y ≤ |x - y| / m :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) hm hy
    linarith
  rw [abs_le]
  constructor
  · have := key b a hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact key a b ha hb

private lemma norm_sub_e1_sq (v : Vec3) (u : ℝ) :
    ‖v - u • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3]
  simp [e1, stdBasis_apply]
  ring

private lemma sq_v0_le (v : Vec3) : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_vec3]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma log_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    Real.log (S.gas v) = Real.log S.ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log S.θ)
      - ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
  unfold State.gas maxwellian
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

private lemma log_gas_sub_le {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
      |Real.log (S.gas v) - Real.log (S'.gas v)| ≤ C * stateDist S S' * ang v ^ 2 := by
  refine ⟨1 / m + 3 / (2 * m) + (B + 1) / m + B ^ 2 / m ^ 2, by positivity, ?_⟩
  rintro S S' ⟨h1, h2, h3, h4, h5⟩ ⟨h1', h2', h3', h4', h5'⟩ v
  have hθ : 0 < S.θ := by linarith
  have hθ' : 0 < S'.θ := by linarith
  rw [log_gas (by linarith) hθ, log_gas (by linarith) hθ']
  have a1 := abs_log_sub_le hm h1 h1'
  have a2 := abs_log_sub_le hm h4 h4'
  have hv : |v 0| ≤ ‖v‖ := abs_le_of_sq_le_sq (sq_v0_le v) (norm_nonneg _)
  have hang := ang_sq v
  have hang1 : 1 ≤ ang v ^ 2 := by rw [hang]; nlinarith [sq_nonneg ‖v‖]
  set a := ‖v - S.u • e1‖ ^ 2 with ha
  set b := ‖v - S'.u • e1‖ ^ 2 with hb
  have a3 : |a - b| ≤ |S.u - S'.u| * (2 * (B + 1) * ang v ^ 2) := by
    have : a - b = (S.u - S'.u) * (S.u + S'.u - 2 * v 0) := by
      rw [ha, hb, norm_sub_e1_sq, norm_sub_e1_sq]; ring
    rw [this, abs_mul]
    gcongr
    have : |S.u + S'.u - 2 * v 0| ≤ |S.u| + |S'.u| + 2 * |v 0| := by
      calc |S.u + S'.u - 2 * v 0| ≤ |S.u + S'.u| + |2 * v 0| := abs_sub _ _
        _ ≤ |S.u| + |S'.u| + 2 * |v 0| := by rw [abs_mul, abs_two]; gcongr; exact abs_add_le _ _
    nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  have a4 : 0 ≤ b ∧ b ≤ 2 * B ^ 2 * ang v ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have hu : S'.u ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; gcongr
    rw [hb, norm_sub_e1_sq, hang]
    nlinarith [sq_v0_le v, sq_nonneg (v 0 + S'.u), sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖v‖) (by nlinarith : 0 ≤ B ^ 2 - 1)]
  have a5 : |a / (2 * S.θ) - b / (2 * S'.θ)| ≤
      |S.u - S'.u| * ((B + 1) / m * ang v ^ 2) + |S.θ - S'.θ| * (B ^ 2 / m ^ 2 * ang v ^ 2) := by
    have e : a / (2 * S.θ) - b / (2 * S'.θ) = (a - b) / (2 * S.θ) + b * (S'.θ - S.θ) / (2 * (S.θ * S'.θ)) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * S.θ)]
      calc |a - b| / (2 * S.θ) ≤ (|S.u - S'.u| * (2 * (B + 1) * ang v ^ 2)) / (2 * m) := by gcongr
        _ = _ := by field_simp
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (S.θ * S'.θ)), abs_mul, abs_of_nonneg a4.1, abs_sub_comm]
      calc b * |S.θ - S'.θ| / (2 * (S.θ * S'.θ)) ≤ (2 * B ^ 2 * ang v ^ 2) * |S.θ - S'.θ| / (2 * (m * m)) := by
            gcongr; exact a4.2
        _ = _ := by field_simp
  have hd1 : |S.ρ - S'.ρ| ≤ stateDist S S' := by unfold stateDist; linarith [abs_nonneg (S.u - S'.u), abs_nonneg (S.θ - S'.θ)]
  have hd2 : |S.u - S'.u| ≤ stateDist S S' := by unfold stateDist; linarith [abs_nonneg (S.ρ - S'.ρ), abs_nonneg (S.θ - S'.θ)]
  have hd3 : |S.θ - S'.θ| ≤ stateDist S S' := by unfold stateDist; linarith [abs_nonneg (S.u - S'.u), abs_nonneg (S.ρ - S'.ρ)]
  have hd0 : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  set D := stateDist S S'
  have b1 : |Real.log S.ρ - Real.log S'.ρ| ≤ 1 / m * D * ang v ^ 2 := by
    calc _ ≤ |S.ρ - S'.ρ| / m := a1
      _ ≤ D / m * 1 := by rw [mul_one]; gcongr
      _ ≤ D / m * ang v ^ 2 := by gcongr
      _ = _ := by ring
  have b2 : |Real.log S.θ - Real.log S'.θ| ≤ 1 / m * D * ang v ^ 2 := by
    calc _ ≤ |S.θ - S'.θ| / m := a2
      _ ≤ D / m * 1 := by rw [mul_one]; gcongr
      _ ≤ D / m * ang v ^ 2 := by gcongr
      _ = _ := by ring
  have b3 : |a / (2 * S.θ) - b / (2 * S'.θ)| ≤ (D * ((B + 1) / m * ang v ^ 2)) + D * (B ^ 2 / m ^ 2 * ang v ^ 2) := by
    refine a5.trans ?_
    gcongr
  have e : Real.log S.ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log S.θ) - a / (2 * S.θ) -
      (Real.log S'.ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log S'.θ) - b / (2 * S'.θ)) =
      (Real.log S.ρ - Real.log S'.ρ) - 3 / 2 * (Real.log S.θ - Real.log S'.θ) - (a / (2 * S.θ) - b / (2 * S'.θ)) := by
    ring
  rw [e]
  have b4 : (1 / m + 3 / (2 * m) + (B + 1) / m + B ^ 2 / m ^ 2) * D * ang v ^ 2 =
      1 / m * D * ang v ^ 2 + 3 / 2 * (1 / m * D * ang v ^ 2) +
        ((D * ((B + 1) / m * ang v ^ 2)) + D * (B ^ 2 / m ^ 2 * ang v ^ 2)) := by
    field_simp
    ring
  rw [b4]
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-! ### Numbers -/

private lemma lc_rel {g M l : ℝ} (hg : 0 ≤ g) (hM : 0 < M) :
    relDensity g (M * Real.exp l) = relDensity g M - (g - M) * l + M * (Real.exp l - 1 - l) := by
  unfold relDensity
  rcases hg.eq_or_lt with h | h
  · rw [← h]; simp; ring
  · have h1 : Real.log (g / (M * Real.exp l)) = Real.log (g / M) - l := by
      rw [← div_div, Real.log_div (by positivity) (Real.exp_pos l).ne', Real.log_exp]
    rw [h1]; ring

private lemma lc_exp {l : ℝ} : Real.exp l - 1 - l ≤ l ^ 2 * (1 + Real.exp l) := by
  rcases le_total 0 l with h | h
  · have := exp_rem_le h
    nlinarith [sq_nonneg l]
  · have h1 : 0 < Real.exp l := Real.exp_pos l
    have h2 : 1 - l ≤ Real.exp (-l) := by linarith [Real.add_one_le_exp (-l)]
    have h3 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp l * (1 - l) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 h1.le
      rwa [h3] at this
    have h5 : 0 < 1 - l := by linarith
    have h6 : Real.exp l ≤ (1 - l)⁻¹ := by rw [← one_div, le_div_iff₀ h5]; exact h4
    have h7 : (1 - l)⁻¹ - 1 - l = l ^ 2 * (1 - l)⁻¹ := by field_simp; ring
    have h8 : (1 - l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc _ ≤ (1 - l)⁻¹ - 1 - l := by linarith
      _ = l ^ 2 * (1 - l)⁻¹ := h7
      _ ≤ l ^ 2 * (1 + Real.exp l) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg l)

/-- The change from `M` to `M' = M e^l` at one velocity, with `|l| ≤ N s`. -/
private lemma lc_change {g M M' l N s : ℝ} (hg : 0 ≤ g) (hM : 0 < M) (hM' : M' = M * Real.exp l) (hN : 1 ≤ N) (hs : 0 ≤ s) (hl : |l| ≤ N * s) :
    relDensity g M' ≤ (1 + N) * relDensity g M + 3 * N ^ 2 * s ^ 2 * Real.exp s * (M + M') := by
  have hr : 0 ≤ relDensity g M := relEntropy_integrand_nonneg hg hM
  have hN0 : 0 < N := by linarith
  have h1 := young_rel hg hM hs
  have h2 := exp_rem_le hs
  have h3 : -((g - M) * l) ≤ N * (s * |g - M|) := by
    calc _ ≤ |(g - M) * l| := neg_le_abs _
      _ = |g - M| * |l| := abs_mul _ _
      _ ≤ |g - M| * (N * s) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = _ := by ring
  have h4 : N * (s * |g - M|) ≤ N * (relDensity g M + M * (s ^ 2 * Real.exp s)) :=
    mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hM.le))) hN0.le
  have h5 : M * (Real.exp l - 1 - l) ≤ l ^ 2 * (M + M') := by
    calc _ ≤ M * (l ^ 2 * (1 + Real.exp l)) := mul_le_mul_of_nonneg_left lc_exp hM.le
      _ = _ := by rw [hM']; ring
  have h6 : l ^ 2 ≤ N ^ 2 * s ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hM'0 : 0 < M' := by rw [hM']; exact mul_pos hM (Real.exp_pos _)
  have he : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h7 : l ^ 2 * (M + M') ≤ N ^ 2 * s ^ 2 * Real.exp s * (M + M') := by
    refine mul_le_mul_of_nonneg_right (h6.trans (le_mul_of_one_le_right (by positivity) he)) (by linarith)
  have h8 : N * (M * (s ^ 2 * Real.exp s)) ≤ N ^ 2 * s ^ 2 * Real.exp s * (M + M') := by
    have e1 : N ≤ N ^ 2 := le_self_pow₀ hN two_ne_zero
    calc N * (M * (s ^ 2 * Real.exp s)) = N * (s ^ 2 * Real.exp s) * M := by ring
      _ ≤ N ^ 2 * (s ^ 2 * Real.exp s) * (M + M') := mul_le_mul (mul_le_mul_of_nonneg_right e1 (by positivity)) (by linarith) hM.le (by positivity)
      _ = _ := by ring
  have h9 : 0 ≤ N ^ 2 * s ^ 2 * Real.exp s * (M + M') := by positivity
  have hrel := lc_rel (l := l) hg hM
  rw [← hM'] at hrel
  rw [hrel]
  linarith

/-! ### The change of the reference -/

/-- The conditions for one reference: the state lies in a box, `ψ` is measurable and bounded. -/
structure Loc.Bdd (m B L : ℝ) (P : Loc) : Prop where
  box : P.S.InBox m B
  meas : Measurable P.ψ
  bound : ∀ v, |P.ψ v| ≤ L

theorem Loc.Bdd.gas_pos {m B L : ℝ} (hm : 0 < m) {P : Loc} (h : P.Bdd m B L) (v : Vec3) : 0 < P.gas v :=
  mul_pos (gas_nonneg hm h.box v) (Real.exp_pos _)

theorem Loc.Bdd.gas_le {m B L : ℝ} (hm : 0 < m) {P : Loc} (h : P.Bdd m B L) (v : Vec3) : P.gas v ≤ Real.exp L * P.S.gas v := by
  unfold Loc.gas
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (h.bound v))) (gas_nonneg hm h.box v).le

theorem Loc.Bdd.gas_meas {m B L : ℝ} {P : Loc} (h : P.Bdd m B L) : Measurable P.gas :=
  (SFlow.gas_meas _).mul (Real.measurable_exp.comp h.meas)

private lemma lc_gauss_int {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) : ∫⁻ v, ENNReal.ofReal (a * maxwellian 1 0 θ v) = ENNReal.ofReal a := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((gauss_int hθ).const_mul a)
    (Eventually.of_forall fun v => mul_nonneg ha (maxwellian_pos one_pos hθ _ _).le), integral_const_mul, gauss_mass hθ, mul_one]

/-- **The change of the reference**, and the distance in `L¹` with the weight `⟨v⟩²`. -/
theorem loc_change {m B L : ℝ} (hm : 0 < m) (hL : 0 ≤ L) :
    ∃ C ≥ (1 : ℝ), ∀ (P P' : Loc), P.Bdd m B L → P'.Bdd m B L → ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      (∀ d ∈ Icc (0 : ℝ) 1, stateDist P'.S P.S ≤ L * d → (∀ v, |P'.ψ v - P.ψ v| ≤ L * d * ang v ^ 2) →
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (P'.gas v))) ≤
          ENNReal.ofReal C * (∫⁻ v, ENNReal.ofReal (relDensity (g v) (P.gas v))) + ENNReal.ofReal (C * d ^ 2)) ∧
      ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - P.gas v|)) ≤
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (P.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
  obtain ⟨C₁, hC₁, hlog⟩ := log_gas_sub_le (B := max 1 B) hm (le_max_left _ _)
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A, hA, hgau⟩ := gauss_bound (B := B) hm 4
  have hs0 := hs₀.1
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * L + L := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + K / s₀ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; have : 0 ≤ K / s₀ := by positivity
                         linarith
  have hKN : K ≤ N * s₀ := by rw [hN, add_mul, div_mul_cancel₀ _ hs0.ne']; linarith
  have hE : 0 < Real.exp L := Real.exp_pos L
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * N ^ 2 * s₀ ^ 2 * (2 * Real.exp L * A) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hGm : ∀ a : ℝ, Measurable fun v : Vec3 => ENNReal.ofReal (a * maxwellian 1 0 θ₂ v) := fun a => by
    have h1 := (SFlow.gas_meas ⟨1, 0, θ₂⟩).const_mul a
    unfold State.gas at h1
    simp only [zero_smul] at h1
    exact h1.ennreal_ofReal
  have hi : 0 < s₀⁻¹ := by positivity
  refine ⟨1 + N + D + s₀⁻¹ + Real.exp L * A, by have : 0 ≤ Real.exp L * A := by positivity
                                                linarith, ?_⟩
  intro P P' hP hP' g hgm hg0
  have hEA : 0 ≤ Real.exp L * A := by positivity
  have hbig : ∀ S : State, S.InBox m B → S.InBox m (max 1 B) := fun S h => inBox_max h
  have hw : ∀ v : Vec3, 1 ≤ ang v ^ 2 := one_le_ang_sq
  constructor
  · intro d hd h1 h2
    have hpt : ∀ v, ENNReal.ofReal (relDensity (g v) (P'.gas v)) ≤
        ENNReal.ofReal (1 + N) * ENNReal.ofReal (relDensity (g v) (P.gas v)) + ENNReal.ofReal (D * d ^ 2 * maxwellian 1 0 θ₂ v) := by
      intro v
      have hM := hP.gas_pos hm v
      have hM' := hP'.gas_pos hm v
      have hr : 0 ≤ relDensity (g v) (P.gas v) := relEntropy_integrand_nonneg (hg0 v) hM
      have hG0 : 0 < maxwellian 1 0 θ₂ v := maxwellian_pos one_pos hθ₂ _ _
      obtain ⟨l, hl⟩ : ∃ l, l = Real.log (P'.gas v) - Real.log (P.gas v) := ⟨_, rfl⟩
      have e1 : P'.gas v = P.gas v * Real.exp l := by
        rw [hl, Real.exp_sub, Real.exp_log hM', Real.exp_log hM]; field_simp
      have e2 : l = (Real.log (P'.S.gas v) - Real.log (P.S.gas v)) + (P'.ψ v - P.ψ v) := by
        rw [hl]; unfold Loc.gas
        rw [Real.log_mul (gas_nonneg hm hP'.box v).ne' (Real.exp_pos _).ne', Real.log_mul (gas_nonneg hm hP.box v).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp]
        ring
      have h3 : |l| ≤ N * (s₀ * d * ang v ^ 2) := by
        have a1 := hlog P'.S P.S (hbig _ hP'.box) (hbig _ hP.box) v
        have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₁.le) (sq_nonneg (ang v))
        have hdw : 0 ≤ d * ang v ^ 2 := mul_nonneg hd.1 (sq_nonneg _)
        rw [e2]
        calc _ ≤ |Real.log (P'.S.gas v) - Real.log (P.S.gas v)| + |P'.ψ v - P.ψ v| := abs_add_le _ _
          _ ≤ C₁ * (L * d) * ang v ^ 2 + L * d * ang v ^ 2 := add_le_add (a1.trans a2) (h2 v)
          _ = K * (d * ang v ^ 2) := by rw [hK]; ring
          _ ≤ N * s₀ * (d * ang v ^ 2) := mul_le_mul_of_nonneg_right hKN hdw
          _ = _ := by ring
      have hsn : 0 ≤ s₀ * d * ang v ^ 2 := mul_nonneg (mul_nonneg hs0.le hd.1) (sq_nonneg _)
      have h4 := lc_change (hg0 v) hM e1 hN1 hsn h3
      have h5 : Real.exp (s₀ * d * ang v ^ 2) ≤ Real.exp (s₀ * ang v ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs0.le hd.2) (sq_nonneg _))
      have h6 : ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * (P.gas v + P'.gas v) ≤ 2 * Real.exp L * A * maxwellian 1 0 θ₂ v := by
        have a1 := hgau P.S hP.box v
        have a2 := hgau P'.S hP'.box v
        have a3 : 0 ≤ ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) := by positivity
        calc _ ≤ ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * (Real.exp L * P.S.gas v + Real.exp L * P'.S.gas v) :=
              mul_le_mul_of_nonneg_left (add_le_add (hP.gas_le hm v) (hP'.gas_le hm v)) a3
          _ = Real.exp L * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * P.S.gas v) + Real.exp L * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * P'.S.gas v) := by ring
          _ ≤ Real.exp L * (A * maxwellian 1 0 θ₂ v) + Real.exp L * (A * maxwellian 1 0 θ₂ v) :=
              add_le_add (mul_le_mul_of_nonneg_left a1 hE.le) (mul_le_mul_of_nonneg_left a2 hE.le)
          _ = _ := by ring
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (mul_nonneg (by linarith) hr) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h4.trans (add_le_add le_rfl ?_))
      calc 3 * N ^ 2 * (s₀ * d * ang v ^ 2) ^ 2 * Real.exp (s₀ * d * ang v ^ 2) * (P.gas v + P'.gas v)
          ≤ 3 * N ^ 2 * (s₀ * d * ang v ^ 2) ^ 2 * Real.exp (s₀ * ang v ^ 2) * (P.gas v + P'.gas v) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (by linarith)
        _ = 3 * N ^ 2 * s₀ ^ 2 * d ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * (P.gas v + P'.gas v)) := by ring
        _ ≤ 3 * N ^ 2 * s₀ ^ 2 * d ^ 2 * (2 * Real.exp L * A * maxwellian 1 0 θ₂ v) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by rw [hD]; ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (hGm _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lc_gauss_int (by positivity) hθ₂]
    refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  · intro s hs
    have hs1 : s ≤ s₀ := by
      refine hs.2.trans ?_
      rw [inv_le_comm₀ (by linarith) hs0]
      linarith
    have hpt : ∀ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - P.gas v|) ≤
        ENNReal.ofReal (relDensity (g v) (P.gas v)) + ENNReal.ofReal (Real.exp L * A * s ^ 2 * maxwellian 1 0 θ₂ v) := by
      intro v
      have hM := hP.gas_pos hm v
      have hr : 0 ≤ relDensity (g v) (P.gas v) := relEntropy_integrand_nonneg (hg0 v) hM
      have hG0 : 0 < maxwellian 1 0 θ₂ v := maxwellian_pos one_pos hθ₂ _ _
      have hsn : 0 ≤ s * ang v ^ 2 := mul_nonneg hs.1 (sq_nonneg _)
      rw [← ENNReal.ofReal_add hr (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((young_rel (hg0 v) hM hsn).trans (add_le_add le_rfl ?_))
      have h5 : Real.exp (s * ang v ^ 2) ≤ Real.exp (s₀ * ang v ^ 2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs1 (sq_nonneg _))
      calc P.gas v * (Real.exp (s * ang v ^ 2) - 1 - s * ang v ^ 2) ≤ P.gas v * ((s * ang v ^ 2) ^ 2 * Real.exp (s * ang v ^ 2)) :=
            mul_le_mul_of_nonneg_left (exp_rem_le hsn) hM.le
        _ ≤ (Real.exp L * P.S.gas v) * ((s * ang v ^ 2) ^ 2 * Real.exp (s₀ * ang v ^ 2)) :=
            mul_le_mul (hP.gas_le hm v) (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) (by positivity)
              (mul_nonneg hE.le (gas_nonneg hm hP.box v).le)
        _ = Real.exp L * s ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * P.S.gas v) := by ring
        _ ≤ Real.exp L * s ^ 2 * (A * maxwellian 1 0 θ₂ v) := mul_le_mul_of_nonneg_left (hgau P.S hP.box v) (by positivity)
        _ = _ := by ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (hGm _), lc_gauss_int (by positivity) hθ₂]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)))

/-! ### From points to intervals -/

/-- Young's inequality with a free number at each point gives the bound `2 C (e + (e |B|)^{1/2})` for the integral over an interval `B`. -/
theorem interval_young {J H : ℝ → ℝ≥0∞} {C e : ℝ} (hC : 1 ≤ C) (he : 0 < e)
    (h : ∀ᵐ x : ℝ, ∀ s ∈ Icc (0 : ℝ) C⁻¹, ENNReal.ofReal s * J x ≤ H x + ENNReal.ofReal (C * s ^ 2)) (hH : ∫⁻ x, H x ≤ ENNReal.ofReal e) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Icc a b, J x ≤ ENNReal.ofReal (2 * C * (e + Real.sqrt (e * (b - a)))) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = b - a := ⟨_, rfl⟩
  rw [← hl]
  have hl0 : 0 ≤ l := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (e * (e + l)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.2 (by positivity)
  have hws : w ^ 2 = e * (e + l) := by rw [hw]; exact Real.sq_sqrt (by positivity)
  have hew : e ≤ w := by rw [hw]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨s, hs⟩ : ∃ s, s = C⁻¹ * (e / w) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsC : s ≤ C⁻¹ := by rw [hs]; exact mul_le_of_le_one_right (by positivity) ((div_le_one hw0).2 hew)
  have hsum : ENNReal.ofReal s * ∫⁻ x in Icc a b, J x ≤ ENNReal.ofReal (2 * e) := by
    calc ENNReal.ofReal s * ∫⁻ x in Icc a b, J x = ∫⁻ x in Icc a b, ENNReal.ofReal s * J x :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Icc a b, (H x + ENNReal.ofReal (C * s ^ 2)) :=
          lintegral_mono_ae (ae_restrict_of_ae (h.mono fun x hx => hx s ⟨hs0.le, hsC⟩))
      _ ≤ (∫⁻ x, H x) + ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal l := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, hl]
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine add_le_add hH (ENNReal.ofReal_le_ofReal ?_)
          have h4 : C * s ^ 2 * l = C⁻¹ * (e * (l / (e + l))) := by
            rw [hs, mul_pow, div_pow, hws]
            have : e + l ≠ 0 := by positivity
            field_simp
          rw [h4]
          have h5 : l / (e + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc C⁻¹ * (e * (l / (e + l))) ≤ 1 * (e * 1) :=
                mul_le_mul (inv_le_one_of_one_le₀ hC) (mul_le_mul_of_nonneg_left h5 he.le) (by positivity) zero_le_one
            _ = e := by ring
      _ = _ := by rw [← ENNReal.ofReal_add he.le he.le, two_mul]
  have h6 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one]
  calc ∫⁻ x in Icc a b, J x = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * ∫⁻ x in Icc a b, J x) := by rw [← mul_assoc, h6, one_mul]
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (2 * e) := by gcongr
    _ = ENNReal.ofReal (s⁻¹ * (2 * e)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : s⁻¹ * (2 * e) = 2 * C * w := by rw [hs]; field_simp
        have h8 : w ≤ e + Real.sqrt (e * l) := by
          rw [hw, Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ e * l), Real.sqrt_nonneg (e * l)]
        rw [h7]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)

end HilbertExpansion
