-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import BoltzmannRelaxation.Proofs.Elementary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Elementary inequalities -/

private lemma young_rel {g M σ : ℝ} (hg : 0 ≤ g) (hM : 0 < M) (hσ : 0 ≤ σ) :
    σ * |g - M| ≤ relDensity g M + M * (Real.exp σ - 1 - σ) := by
  unfold relDensity
  rcases hg.eq_or_lt with rfl | hgp
  · have h1 : σ + 1 ≤ Real.exp σ := Real.add_one_le_exp σ
    have h2 : σ ≤ Real.sinh σ := Real.self_le_sinh_iff.mpr hσ
    rw [Real.sinh_eq] at h2
    have h3 : 0 < Real.exp (-σ) := Real.exp_pos _
    have h4 : |0 - M| = M := by rw [zero_sub, abs_neg, abs_of_pos hM]
    rw [h4]
    have h5 : 2 * σ * M ≤ Real.exp σ * M := by nlinarith
    simp only [zero_mul, zero_div]
    nlinarith
  · set l := Real.log (g / M) with hl
    have hgM : g = M * Real.exp l := by
      rw [hl, Real.exp_log (by positivity)]; field_simp
    rcases le_total M g with h | h
    · rw [abs_of_nonneg (by linarith)]
      have h1 := Real.add_one_le_exp (σ - l)
      have h2 : g * Real.exp (σ - l) = M * Real.exp σ := by
        rw [Real.exp_sub]
        nth_rewrite 1 [hgM]
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hg
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have h1 := Real.add_one_le_exp (-σ - l)
      have h2 : g * Real.exp (-σ - l) = M * Real.exp (-σ) := by
        rw [Real.exp_sub]
        nth_rewrite 1 [hgM]
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hg
      have h4 : σ ≤ Real.sinh σ := Real.self_le_sinh_iff.mpr hσ
      rw [Real.sinh_eq] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hM.le
      nlinarith

private lemma exp_rem_le {σ : ℝ} (hσ : 0 ≤ σ) : Real.exp σ - 1 - σ ≤ σ ^ 2 * Real.exp σ := by
  have h1 := Real.add_one_le_exp (-σ)
  have h2 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos σ
  have h4 : Real.exp σ - 1 ≤ σ * Real.exp σ := by nlinarith
  nlinarith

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

/-- The entropy relative to another number. -/
private lemma relDensity_change {g M M' : ℝ} (hg : 0 ≤ g) (hM : 0 < M) (hM' : 0 < M') :
    relDensity g M' ≤ relDensity g M + |Real.log M - Real.log M'| * |g - M|
      + (Real.log M - Real.log M') ^ 2 * max M M' := by
  set l := Real.log M - Real.log M' with hl
  have h1 : relDensity g M' = relDensity g M + l * (g - M) + relDensity M M' := by
    unfold relDensity
    have h3 : Real.log (M / M') = l := by rw [Real.log_div hM.ne' hM'.ne']
    rw [h3]
    rcases hg.eq_or_lt with rfl | hgp
    · simp only [zero_mul]; ring
    · rw [Real.log_div hgp.ne' hM'.ne', Real.log_div hgp.ne' hM.ne', hl]; ring
  have h2 : l * (g - M) ≤ |l| * |g - M| := by
    rw [← abs_mul]; exact le_abs_self _
  have h4 : relDensity M M' ≤ l ^ 2 * max M M' := by
    unfold relDensity
    have h3 : Real.log (M / M') = l := by rw [Real.log_div hM.ne' hM'.ne']
    rw [h3]
    have h5 : M' = M * Real.exp (-l) := by
      rw [hl, neg_sub, Real.exp_sub, Real.exp_log hM', Real.exp_log hM]; field_simp
    have h6 : M = M' * Real.exp l := by
      rw [hl, Real.exp_sub, Real.exp_log hM', Real.exp_log hM]; field_simp
    have h7 := Real.add_one_le_exp (-l)
    have h8 := Real.add_one_le_exp l
    rcases le_total 0 l with h | h
    · have h9 : M' ≤ M := by
        have : M * Real.exp (-l) ≤ M * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
        linarith
      rw [max_eq_left h9]
      -- M l - M + M e^{-l} ≤ l² M
      have : Real.exp (-l) ≤ 1 - l + l ^ 2 := by
        by_cases h10 : 1 ≤ l
        · have : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith
        · push Not at h10
          have h11 := Real.exp_bound_div_one_sub_of_interval h h10
          have h12 : Real.exp (-l) ≤ 1 / (1 + l) := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
          have h13 : 1 / (1 + l) ≤ 1 - l + l ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [pow_nonneg h 3]
          linarith
      nlinarith
    · have h9 : M ≤ M' := by
        have : M' * Real.exp l ≤ M' * 1 := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
        linarith
      rw [max_eq_right h9]
      have h10 : M' * (l + 1) ≤ M := by nlinarith
      nlinarith
  rw [h1]
  linarith

/-! ### Maxwellians of a box -/

private lemma norm_sub_e1_sq (v : Vec3) (u : ℝ) :
    ‖v - u • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3]
  simp [e1, stdBasis_apply]
  ring

private lemma sq_v0_le (v : Vec3) : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_vec3]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (lt_of_lt_of_le hm hS.1) (lt_of_lt_of_le hm hS.2.2.2.1) _ _

private lemma gas_le_gauss {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ A > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      S.gas v ≤ A * Real.exp (-lam * ‖v‖ ^ 2) := by
  refine ⟨B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2), by positivity, 1 / (4 * B), by positivity, ?_⟩
  rintro S ⟨h1, h2, h3, h4, h5⟩ v
  have hθ : 0 < S.θ := by linarith
  have hu : S.u ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; gcongr
  unfold State.gas maxwellian
  have e1' : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have e2 : ‖v‖ ^ 2 / 2 - B ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := by
    rw [norm_sub_e1_sq]
    nlinarith [sq_v0_le v, sq_nonneg (v 0 - 2 * S.u), sq_nonneg (v 0 - S.u)]
  have e3 : -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ B / 2 + -(1 / (4 * B)) * ‖v‖ ^ 2 := by
    have h6 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by gcongr
    have h7 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) := by gcongr
    have h8 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) = 1 / (4 * B) * ‖v‖ ^ 2 - B / 2 := by field_simp; ring
    rw [neg_div]; linarith
  calc S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ))
      ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2 + -(1 / (4 * B)) * ‖v‖ ^ 2) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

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

private lemma stateDist_le_box {m B : ℝ} (hm : 0 < m) {S S' : State} (hS : S.InBox m B) (hS' : S'.InBox m B) :
    stateDist S S' ≤ 6 * B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hS'
  rw [abs_le] at h3 h3'
  unfold stateDist
  have a1 : |S.ρ - S'.ρ| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  have a2 : |S.u - S'.u| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  have a3 : |S.θ - S'.θ| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
  linarith

private lemma integrable_ang4_gauss {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun v : Vec3 => ang v ^ 4 * Real.exp (-lam * ‖v‖ ^ 2)) volume := by
  have h0 := (integrable_exp_neg_mul_sq_vec3 (half_pos hlam)).const_mul (8 / lam ^ 2 * Real.exp (lam / 2))
  refine h0.mono' (by unfold ang angR; fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by have := ang_pos v; positivity)]
  have h1 := Real.pow_div_factorial_le_exp (lam / 2 * (1 + ‖v‖ ^ 2)) (by positivity) 2
  have h2 : ang v ^ 4 = (1 + ‖v‖ ^ 2) ^ 2 := by rw [← ang_sq]; ring
  have h3 : (1 + ‖v‖ ^ 2) ^ 2 ≤ 8 / lam ^ 2 * Real.exp (lam / 2 * (1 + ‖v‖ ^ 2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simp only [Nat.factorial] at h1
    norm_num at h1
    nlinarith
  rw [h2]
  calc (1 + ‖v‖ ^ 2) ^ 2 * Real.exp (-lam * ‖v‖ ^ 2)
      ≤ 8 / lam ^ 2 * Real.exp (lam / 2 * (1 + ‖v‖ ^ 2)) * Real.exp (-lam * ‖v‖ ^ 2) := by gcongr
    _ = 8 / lam ^ 2 * (Real.exp (lam / 2 * (1 + ‖v‖ ^ 2)) * Real.exp (-lam * ‖v‖ ^ 2)) := by ring
    _ = 8 / lam ^ 2 * (Real.exp (lam / 2) * Real.exp (-(lam / 2) * ‖v‖ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

/-- The two pointwise inequalities. -/
private lemma pointwise {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∃ s₀ > (0 : ℝ), ∃ G : Vec3 → ℝ, Measurable G ∧ (∀ v, 0 ≤ G v) ∧ Integrable G ∧
      (∀ S : State, S.InBox m B → ∀ v, ∀ g ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) s₀,
        s * ang v ^ 2 * |g - S.gas v| ≤ relDensity g (S.gas v) + s ^ 2 * G v) ∧
      (∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v, ∀ g ≥ (0 : ℝ),
        relDensity g (S'.gas v) ≤ C * relDensity g (S.gas v) + stateDist S S' ^ 2 * (C * G v)) := by
  obtain ⟨A, hA, lam, hlam, hgauss⟩ := gas_le_gauss hm hB
  obtain ⟨C₀, hC₀, hlog⟩ := log_gas_sub_le hm hB
  set G : Vec3 → ℝ := fun v => A * Real.exp (lam / 2) * (ang v ^ 4 * Real.exp (-(lam / 2) * ‖v‖ ^ 2)) with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v => by have := ang_pos v; positivity
  have hY : ∀ S : State, S.InBox m B → ∀ v, ∀ g ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (lam / 2),
      s * ang v ^ 2 * |g - S.gas v| ≤ relDensity g (S.gas v) + s ^ 2 * G v := by
    intro S hS v g hg s hs
    have hap := ang_pos v
    have hs0 := hs.1
    have hσ : 0 ≤ s * ang v ^ 2 := by positivity
    have h1 := young_rel hg (gas_pos hm hS v) hσ
    have h2 := exp_rem_le hσ
    have h3 : S.gas v * (Real.exp (s * ang v ^ 2) - 1 - s * ang v ^ 2) ≤ s ^ 2 * G v := by
      calc S.gas v * (Real.exp (s * ang v ^ 2) - 1 - s * ang v ^ 2)
          ≤ S.gas v * ((s * ang v ^ 2) ^ 2 * Real.exp (s * ang v ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (gas_pos hm hS v).le
        _ ≤ (A * Real.exp (-lam * ‖v‖ ^ 2)) * ((s * ang v ^ 2) ^ 2 * Real.exp (lam / 2 * ang v ^ 2)) := by
            have := hgauss S hS v
            have := hs.2
            gcongr
        _ = A * s ^ 2 * ang v ^ 4 * (Real.exp (-lam * ‖v‖ ^ 2) * Real.exp (lam / 2 * ang v ^ 2)) := by ring
        _ = A * s ^ 2 * ang v ^ 4 * (Real.exp (lam / 2) * Real.exp (-(lam / 2) * ‖v‖ ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add, ang_sq]; ring_nf
        _ = s ^ 2 * G v := by rw [hG]; ring
    linarith
  have hB0 : 0 < B := by linarith
  set k := C₀ * (6 * B) / (lam / 2) with hk
  have hk0 : 0 < k := by positivity
  set C := 1 + k + (k * ((lam / 2) / (6 * B)) ^ 2 + C₀ ^ 2) with hC
  refine ⟨C, by rw [hC]; have : 0 ≤ k * ((lam / 2) / (6 * B)) ^ 2 + C₀ ^ 2 := by positivity
                linarith, lam / 2, by positivity, G, ?_, hG0, ?_, hY, ?_⟩
  · rw [hG]; unfold ang angR; fun_prop
  · exact (integrable_ang4_gauss (half_pos hlam)).const_mul _
  · intro S S' hS hS' v g hg
    have hD := stateDist_le_box hm hS hS'
    have hD0 : 0 ≤ stateDist S S' := by unfold stateDist; positivity
    set D := stateDist S S' with hDdef
    have hap := ang_pos v
    have h1 := relDensity_change hg (gas_pos hm hS v) (gas_pos hm hS' v)
    have h2 := hlog S S' hS hS' v
    have hs : (lam / 2) / (6 * B) * D ∈ Icc (0 : ℝ) (lam / 2) := by
      refine ⟨by positivity, ?_⟩
      calc (lam / 2) / (6 * B) * D ≤ (lam / 2) / (6 * B) * (6 * B) := by gcongr
        _ = lam / 2 := by field_simp
    have h3 := hY S hS v g hg _ hs
    have h4 : |Real.log (S.gas v) - Real.log (S'.gas v)| * |g - S.gas v| ≤
        k * (relDensity g (S.gas v) + ((lam / 2) / (6 * B) * D) ^ 2 * G v) := by
      calc _ ≤ C₀ * D * ang v ^ 2 * |g - S.gas v| := by gcongr
        _ = k * ((lam / 2) / (6 * B) * D * ang v ^ 2 * |g - S.gas v|) := by rw [hk]; field_simp
        _ ≤ _ := by gcongr
    have h5 : max (S.gas v) (S'.gas v) ≤ A * Real.exp (-lam * ‖v‖ ^ 2) := max_le (hgauss S hS v) (hgauss S' hS' v)
    have h6 : (Real.log (S.gas v) - Real.log (S'.gas v)) ^ 2 * max (S.gas v) (S'.gas v) ≤ C₀ ^ 2 * D ^ 2 * G v := by
      have e1 : Real.exp (-lam * ‖v‖ ^ 2) ≤ Real.exp (lam / 2) * Real.exp (-(lam / 2) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg ‖v‖]
      have e0 : 0 ≤ max (S.gas v) (S'.gas v) := le_max_of_le_left (gas_pos hm hS v).le
      calc _ ≤ (C₀ * D * ang v ^ 2) ^ 2 * (A * (Real.exp (lam / 2) * Real.exp (-(lam / 2) * ‖v‖ ^ 2))) := by
            rw [← sq_abs]
            gcongr
            exact h5.trans (by gcongr)
        _ = _ := by rw [hG]; ring
    have hr : 0 ≤ relDensity g (S.gas v) := relEntropy_integrand_nonneg hg (gas_pos hm hS v)
    have h7 : 0 ≤ (k * ((lam / 2) / (6 * B)) ^ 2 + C₀ ^ 2) * relDensity g (S.gas v) := by positivity
    have h8 : 0 ≤ (1 + k) * (D ^ 2 * G v) := by have := hG0 v; positivity
    calc relDensity g (S'.gas v) ≤ relDensity g (S.gas v) +
          k * (relDensity g (S.gas v) + ((lam / 2) / (6 * B) * D) ^ 2 * G v) + C₀ ^ 2 * D ^ 2 * G v := by linarith
      _ ≤ relDensity g (S.gas v) +
          k * (relDensity g (S.gas v) + ((lam / 2) / (6 * B) * D) ^ 2 * G v) + C₀ ^ 2 * D ^ 2 * G v
          + (k * ((lam / 2) / (6 * B)) ^ 2 + C₀ ^ 2) * relDensity g (S.gas v) + (1 + k) * (D ^ 2 * G v) := by linarith
      _ = _ := by rw [hC]; ring

/-- Relative to another Maxwellian of the box the entropy changes at most by the square of the distance of
the parameters. -/
theorem change_reference {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (S S' : State) (g : Vec3 → ℝ), S.InBox m B → S'.InBox m B → Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S'.gas v))) ≤
        ENNReal.ofReal C * (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) +
          ENNReal.ofReal (C * stateDist S S' ^ 2) ∧
      ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - S.gas v|)) ≤
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
  obtain ⟨C₁, hC₁, s₀, hs₀, G, hGm, hG0, hGi, hY, hX⟩ := pointwise hm hB
  have hI0 : 0 ≤ ∫ v, G v := integral_nonneg hG0
  have hGl : ∀ a : ℝ, 0 ≤ a → (∫⁻ v, ENNReal.ofReal (a * G v)) = ENNReal.ofReal (a * ∫ v, G v) := by
    intro a ha
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hGi.const_mul a)
      (Eventually.of_forall fun v => mul_nonneg ha (hG0 v))]
  set I := ∫ v, G v
  set C := C₁ * (1 + I) + s₀⁻¹ with hC
  have hs₀i : 0 < s₀⁻¹ := by positivity
  have hC1 : C₁ ≤ C := by rw [hC]; nlinarith
  have hC2 : C₁ * I ≤ C := by rw [hC]; nlinarith
  have hC3 : I ≤ C := by nlinarith
  have hC4 : C⁻¹ ≤ s₀ := by
    rw [inv_le_comm₀ (by linarith) hs₀, hC]
    nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro S S' g hS hS' hg hg0
  constructor
  · calc (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S'.gas v)))
        ≤ ∫⁻ v, (ENNReal.ofReal C₁ * ENNReal.ofReal (relDensity (g v) (S.gas v)) +
            ENNReal.ofReal (stateDist S S' ^ 2 * C₁ * G v)) := by
          refine lintegral_mono fun v => ?_
          have hr : 0 ≤ relDensity (g v) (S.gas v) := relEntropy_integrand_nonneg (hg0 v) (gas_pos hm hS v)
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity)
            (by have := hG0 v; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hX S S' hS hS' v (g v) (hg0 v)
          rw [mul_assoc]; exact this
      _ = ENNReal.ofReal C₁ * (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) +
            ENNReal.ofReal (stateDist S S' ^ 2 * C₁ * I) := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            hGl _ (by positivity)]
      _ ≤ _ := by
          refine add_le_add (by gcongr) (ENNReal.ofReal_le_ofReal ?_)
          nlinarith [mul_le_mul_of_nonneg_left hC2 (sq_nonneg (stateDist S S'))]
  · intro s hs
    calc (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - S.gas v|))
        ≤ ∫⁻ v, (ENNReal.ofReal (relDensity (g v) (S.gas v)) + ENNReal.ofReal (s ^ 2 * G v)) := by
          refine lintegral_mono fun v => ?_
          have hr : 0 ≤ relDensity (g v) (S.gas v) := relEntropy_integrand_nonneg (hg0 v) (gas_pos hm hS v)
          rw [← ENNReal.ofReal_add hr (by have := hG0 v; positivity)]
          exact ENNReal.ofReal_le_ofReal (hY S hS v (g v) (hg0 v) s ⟨hs.1, hs.2.trans hC4⟩)
      _ = (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (s ^ 2 * I) := by
          rw [lintegral_add_right _ (by fun_prop), hGl _ (by positivity)]
      _ ≤ _ := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          nlinarith [mul_le_mul_of_nonneg_left hC3 (sq_nonneg s)]

end GasFollowsEuler
