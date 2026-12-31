-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Jets

public import HilbertExpansion.Steps.FirstFields

import Mathlib.Tactic

@[expose] public section

/-!
# Taylor's formula for the transport term of a truncated series
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Sums of powers -/

private noncomputable def tjR (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, x ^ j * a j

private noncomputable def tjC (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range n, z ^ j * (a j : ℂ)

/-- The transport term as a rational function of the fields, their derivatives, `c₁` and `|c|²`. -/
private noncomputable def tjF {𝕜 : Type*} [Field 𝕜] (τ θ τt τy θt θy ut uy ψt ψy ψc c₀ n₂ : 𝕜) : 𝕜 :=
  -((τt + τ⁻¹ * c₀ * τy) / τ) + (n₂ / (2 * θ) - 3 / 2) * ((θt + τ⁻¹ * c₀ * θy) / θ) + (ψt + τ⁻¹ * c₀ * ψy)
    + (ut + τ⁻¹ * c₀ * uy) * (c₀ / θ - ψc)

private lemma tjC_ofReal (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : tjC n a (x : ℂ) = ((tjR n a x : ℝ) : ℂ) := by
  simp [tjC, tjR]

private lemma tjC_diff (n : ℕ) (a : ℕ → ℝ) (z : ℂ) : DifferentiableAt ℂ (fun z => tjC n a z) z := by
  unfold tjC
  fun_prop

private lemma tj_zmul {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) : DifferentiableAt ℂ (fun z => z * f z) z := by
  fun_prop

private lemma tjR_shift (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ∑ j ∈ Finset.range n, x ^ (j + 1) * a j = x * tjR n a x := by
  unfold tjR
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma tjC_norm {n : ℕ} {a : ℕ → ℝ} {B : ℝ} {z : ℂ} (h : ∀ j ∈ Finset.range n, |a j| ≤ B) (hz : ‖z‖ ≤ 1) :
    ‖tjC n a z‖ ≤ n * B := by
  unfold tjC
  calc ‖∑ j ∈ Finset.range n, z ^ j * (a j : ℂ)‖ ≤ ∑ j ∈ Finset.range n, ‖z ^ j * (a j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, B := Finset.sum_le_sum fun j hj => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ ^ j * |a j| ≤ 1 * B :=
              mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) (h j hj) (abs_nonneg _) zero_le_one
          _ = B := one_mul _
    _ = n * B := by simp

private lemma tjC_low {k : ℕ} {a : ℕ → ℝ} {B m : ℝ} {z : ℂ} (h : ∀ j ∈ Finset.range (k + 1), |a j| ≤ B) (ha : m ≤ a 0)
    (hz : ‖z‖ ≤ 1) (hr : ‖z‖ * (k * B) ≤ m / 2) : m / 2 ≤ ‖tjC (k + 1) a z‖ := by
  have e : tjC (k + 1) a z = (a 0 : ℂ) - -(z * tjC k (fun j => a (j + 1)) z) := by
    unfold tjC
    rw [Finset.sum_range_succ', Finset.mul_sum, sub_neg_eq_add, add_comm (a 0 : ℂ)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (by simp)
    rw [pow_succ]
    ring
  have h1 : ‖z * tjC k (fun j => a (j + 1)) z‖ ≤ m / 2 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (tjC_norm (B := B) (fun j hj => ?_) hz) (norm_nonneg _)).trans hr
    exact h (j + 1) (Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hj)))
  have h2 : ‖(a 0 : ℂ)‖ = |a 0| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 := norm_sub_norm_le (a 0 : ℂ) (-(z * tjC k (fun j => a (j + 1)) z))
  rw [norm_neg, h2] at h3
  rw [e]
  linarith only [h1, h3, ha, le_abs_self (a 0)]

/-! ### The rational function -/

private lemma tjF_diff {τ θ τt τy θt θy ut uy ψt ψy ψc : ℂ → ℂ} {z : ℂ} (c₀ n₂ : ℂ)
    (h1 : DifferentiableAt ℂ τ z) (h2 : DifferentiableAt ℂ θ z) (h3 : DifferentiableAt ℂ τt z) (h4 : DifferentiableAt ℂ τy z)
    (h5 : DifferentiableAt ℂ θt z) (h6 : DifferentiableAt ℂ θy z) (h7 : DifferentiableAt ℂ ut z) (h8 : DifferentiableAt ℂ uy z)
    (h9 : DifferentiableAt ℂ ψt z) (h10 : DifferentiableAt ℂ ψy z) (h11 : DifferentiableAt ℂ ψc z)
    (hτ : τ z ≠ 0) (hθ : θ z ≠ 0) :
    DifferentiableAt ℂ (fun z => tjF (τ z) (θ z) (τt z) (τy z) (θt z) (θy z) (ut z) (uy z) (ψt z) (ψy z) (ψc z) c₀ n₂) z := by
  have hθ' : 2 * θ z ≠ 0 := mul_ne_zero two_ne_zero hθ
  unfold tjF
  fun_prop (disch := first | assumption | norm_num)

private lemma tj_lin {i c x y : ℂ} {M G P : ℝ} (hM : 1 ≤ M) (hG : 1 ≤ G) (hi : ‖i‖ ≤ M) (hc : ‖c‖ ≤ G) (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P) :
    ‖x + i * c * y‖ ≤ 2 * (M * G * P) := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hx
  have h1 : ‖i * c * y‖ ≤ M * G * P := by
    rw [norm_mul, norm_mul]
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hG0 : 0 ≤ G := zero_le_one.trans hG
    exact mul_le_mul (mul_le_mul hi hc (norm_nonneg _) hM0) hy (norm_nonneg _) (mul_nonneg hM0 hG0)
  have h2 : 1 * P ≤ M * G * P := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM hG) hP
  linarith only [norm_add_le x (i * c * y), h1, h2, hx]

private lemma tj_pow {M G : ℝ} (hM : 1 ≤ M) (hG : 1 ≤ G) :
    2 * (M * G * M) * M + 2 * (M * G) * (2 * (M * G * M) * M) + 2 * (M * G * (M * G)) + 2 * (M * G * M) * (2 * (M * G))
      ≤ 12 * M ^ 4 * G ^ 2 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have g1 : G ≤ G ^ 2 := le_self_pow₀ hG (by norm_num)
  have a1 : M ^ 3 * G ≤ M ^ 4 * G ^ 2 := mul_le_mul h3 g1 hG0 (by positivity)
  have a2 : M ^ 2 * G ^ 2 ≤ M ^ 4 * G ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
  have a3 : M ^ 3 * G ^ 2 ≤ M ^ 4 * G ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
  calc _ = 2 * (M ^ 3 * G) + 4 * (M ^ 4 * G ^ 2) + 2 * (M ^ 2 * G ^ 2) + 4 * (M ^ 3 * G ^ 2) := by ring
    _ ≤ 12 * (M ^ 4 * G ^ 2) := by linarith only [a1, a2, a3]
    _ = _ := by ring

private lemma tjF_norm {τ θ τt τy θt θy ut uy ψt ψy ψc c₀ n₂ : ℂ} {M G : ℝ} (hM : 1 ≤ M) (hG : 1 ≤ G)
    (hτ : ‖τ⁻¹‖ ≤ M) (hθ : ‖θ⁻¹‖ ≤ M) (h3 : ‖τt‖ ≤ M) (h4 : ‖τy‖ ≤ M) (h5 : ‖θt‖ ≤ M) (h6 : ‖θy‖ ≤ M) (h7 : ‖ut‖ ≤ M) (h8 : ‖uy‖ ≤ M)
    (h9 : ‖ψt‖ ≤ M * G) (h10 : ‖ψy‖ ≤ M * G) (h11 : ‖ψc‖ ≤ M * G) (hc : ‖c₀‖ ≤ G) (hn : ‖n₂‖ ≤ G) :
    ‖tjF τ θ τt τy θt θy ut uy ψt ψy ψc c₀ n₂‖ ≤ 12 * M ^ 4 * G ^ 2 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hMG : 1 ≤ M * G := one_le_mul_of_one_le_of_one_le hM hG
  have e : tjF τ θ τt τy θt θy ut uy ψt ψy ψc c₀ n₂ = -((τt + τ⁻¹ * c₀ * τy) * τ⁻¹)
      + (n₂ * θ⁻¹ * (1 / 2) - 3 / 2) * ((θt + τ⁻¹ * c₀ * θy) * θ⁻¹) + (ψt + τ⁻¹ * c₀ * ψy)
      + (ut + τ⁻¹ * c₀ * uy) * (c₀ * θ⁻¹ - ψc) := by
    unfold tjF
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have t1 : ‖-((τt + τ⁻¹ * c₀ * τy) * τ⁻¹)‖ ≤ 2 * (M * G * M) * M := by
    rw [norm_neg, norm_mul]
    exact mul_le_mul (tj_lin hM hG hτ hc h3 h4) hτ (norm_nonneg _) (by positivity)
  have s2 : ‖n₂ * θ⁻¹ * (1 / 2) - 3 / 2‖ ≤ 2 * (M * G) := by
    have b1 : ‖n₂ * θ⁻¹ * (1 / 2)‖ ≤ G * M * (1 / 2) := by
      rw [norm_mul, norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hn hθ (norm_nonneg _) hG0) (by norm_num)
    have b2 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
    have b3 := norm_sub_le (n₂ * θ⁻¹ * (1 / 2)) (3 / 2)
    rw [b2] at b3
    have b4 : G * M = M * G := mul_comm _ _
    linarith only [b1, b3, b4, hMG]
  have t2 : ‖(n₂ * θ⁻¹ * (1 / 2) - 3 / 2) * ((θt + τ⁻¹ * c₀ * θy) * θ⁻¹)‖ ≤ 2 * (M * G) * (2 * (M * G * M) * M) := by
    rw [norm_mul]
    refine mul_le_mul s2 ?_ (norm_nonneg _) (by positivity)
    rw [norm_mul]
    exact mul_le_mul (tj_lin hM hG hτ hc h5 h6) hθ (norm_nonneg _) (by positivity)
  have t3 : ‖ψt + τ⁻¹ * c₀ * ψy‖ ≤ 2 * (M * G * (M * G)) := tj_lin hM hG hτ hc h9 h10
  have s4 : ‖c₀ * θ⁻¹ - ψc‖ ≤ 2 * (M * G) := by
    have b1 : ‖c₀ * θ⁻¹‖ ≤ G * M := by
      rw [norm_mul]
      exact mul_le_mul hc hθ (norm_nonneg _) hG0
    have b4 : G * M = M * G := mul_comm _ _
    linarith only [norm_sub_le (c₀ * θ⁻¹) ψc, b1, b4, h11]
  have t4 : ‖(ut + τ⁻¹ * c₀ * uy) * (c₀ * θ⁻¹ - ψc)‖ ≤ 2 * (M * G * M) * (2 * (M * G)) := by
    rw [norm_mul]
    exact mul_le_mul (tj_lin hM hG hτ hc h7 h8) s4 (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4).trans ?_
  exact tj_pow hM hG

/-- Taylor's formula for the rational function of the sums, uniformly in the coefficients. -/
private lemma tj_core (k : ℕ) {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∃ e ∈ Ioc (0 : ℝ) 1, ∀ (τ θ τt τy θt θy ut uy ψt ψy ψc : ℕ → ℝ) (c₀ n₂ G : ℝ), 1 ≤ G → |c₀| ≤ G → |n₂| ≤ G →
      m ≤ τ 0 → m ≤ θ 0 →
      (∀ j ∈ Finset.range (k + 1), |τ j| ≤ B) → (∀ j ∈ Finset.range (k + 1), |θ j| ≤ B) →
      (∀ j ∈ Finset.range (k + 1), |τt j| ≤ B) → (∀ j ∈ Finset.range (k + 1), |τy j| ≤ B) →
      (∀ j ∈ Finset.range (k + 1), |θt j| ≤ B) → (∀ j ∈ Finset.range (k + 1), |θy j| ≤ B) →
      (∀ j ∈ Finset.range (k + 1), |ut j| ≤ B) → (∀ j ∈ Finset.range (k + 1), |uy j| ≤ B) →
      (∀ j ∈ Finset.range (k + 1), |ψt j| ≤ B * G) → (∀ j ∈ Finset.range (k + 1), |ψy j| ≤ B * G) →
      (∀ j ∈ Finset.range (k + 1), |ψc j| ≤ B * G) →
      ∀ g : ℝ → ℝ, (∀ x, g x = tjF (tjR (k + 1) τ x) (tjR (k + 1) θ x) (tjR (k + 1) τt x) (tjR (k + 1) τy x) (tjR (k + 1) θt x)
        (tjR (k + 1) θy x) (tjR (k + 1) ut x) (tjR (k + 1) uy x) (x * tjR (k + 1) ψt x) (x * tjR (k + 1) ψy x)
        (x * tjR (k + 1) ψc x) c₀ n₂) →
      ∀ ε ∈ Ioc (0 : ℝ) e, |g ε - ∑ j ∈ Finset.range (k + 1), ε ^ j * coef j g| ≤ C * ε ^ (k + 1) * G ^ 2 := by
  obtain ⟨C₀, hC₀, hJ⟩ := jet_bound (k + 1)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((k + 1 : ℕ) : ℝ) * B := ⟨_, rfl⟩
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_mul_of_one_le_of_one_le hk1 hB
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  obtain ⟨M, hMN, hMm⟩ : ∃ M : ℝ, N ≤ M ∧ (m / 2)⁻¹ ≤ M := ⟨max N (m / 2)⁻¹, le_max_left _ _, le_max_right _ _⟩
  have hM1 : 1 ≤ M := hN1.trans hMN
  obtain ⟨r, hr0, hr1, hrN⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * N ≤ m / 2 := by
    refine ⟨min 1 (m / 2 / N), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
    calc min 1 (m / 2 / N) * N ≤ m / 2 / N * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le
      _ = m / 2 := div_mul_cancel₀ _ hN0.ne'
  have hrk : 0 < r ^ (k + 1) := pow_pos hr0 _
  refine ⟨C₀ * (12 * M ^ 4) / r ^ (k + 1), ?_, r / 2, ⟨by positivity, by linarith only [hr1]⟩, ?_⟩
  · rw [ge_iff_le, le_div_iff₀ hrk, one_mul]
    have h1 : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0.le hr1
    have h2 : 1 ≤ M ^ 4 := one_le_pow₀ hM1
    have h3 : 1 ≤ C₀ * (12 * M ^ 4) := one_le_mul_of_one_le_of_one_le hC₀ (by linarith only [h2])
    exact h1.trans h3
  intro τ θ τt τy θt θy ut uy ψt ψy ψc c₀ n₂ G hG hc hn hτ0 hθ0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 g hg ε hε
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hz1 : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖z‖ ≤ 1 := fun z hz => ((mem_ball_zero_iff.1 hz).le).trans hr1
  have low : ∀ a : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), |a j| ≤ B) → m ≤ a 0 → ∀ z ∈ Metric.ball (0 : ℂ) r,
      m / 2 ≤ ‖tjC (k + 1) a z‖ := by
    intro a ha ha0 z hz
    refine tjC_low ha ha0 (hz1 z hz) ?_
    have h1 : (k : ℝ) * B ≤ N := by
      rw [hN]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hB0
    exact (mul_le_mul (mem_ball_zero_iff.1 hz).le h1 (by positivity) hr0.le).trans hrN
  have ne : ∀ a : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), |a j| ≤ B) → m ≤ a 0 → ∀ z ∈ Metric.ball (0 : ℂ) r, tjC (k + 1) a z ≠ 0 := by
    intro a ha ha0 z hz h0
    have := low a ha ha0 z hz
    rw [h0, norm_zero] at this
    linarith only [this, hm]
  have inv : ∀ a : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), |a j| ≤ B) → m ≤ a 0 → ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖(tjC (k + 1) a z)⁻¹‖ ≤ M := by
    intro a ha ha0 z hz
    rw [norm_inv]
    exact (inv_anti₀ (by positivity) (low a ha ha0 z hz)).trans hMm
  have up : ∀ a : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), |a j| ≤ B) → ∀ z ∈ Metric.ball (0 : ℂ) r, ‖tjC (k + 1) a z‖ ≤ M := by
    intro a ha z hz
    refine (tjC_norm ha (hz1 z hz)).trans ?_
    rw [← hN]
    exact hMN
  have up' : ∀ a : ℕ → ℝ, (∀ j ∈ Finset.range (k + 1), |a j| ≤ B * G) → ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖z * tjC (k + 1) a z‖ ≤ M * G := by
    intro a ha z hz
    rw [norm_mul]
    have h1 := tjC_norm ha (hz1 z hz)
    rw [← mul_assoc, ← hN] at h1
    have h2 : ‖z‖ * ‖tjC (k + 1) a z‖ ≤ 1 * ‖tjC (k + 1) a z‖ := mul_le_mul_of_nonneg_right (hz1 z hz) (norm_nonneg _)
    have h3 : N * G ≤ M * G := mul_le_mul_of_nonneg_right hMN hG0
    linarith only [h1, h2, h3]
  have dz : ∀ (a : ℕ → ℝ) (z : ℂ), DifferentiableAt ℂ (fun z => z * tjC (k + 1) a z) z :=
    fun a z => tj_zmul (tjC_diff (k + 1) a z)
  have J := hJ r (12 * M ^ 4 * G ^ 2) hr0
    (fun z => tjF (tjC (k + 1) τ z) (tjC (k + 1) θ z) (tjC (k + 1) τt z) (tjC (k + 1) τy z) (tjC (k + 1) θt z) (tjC (k + 1) θy z)
      (tjC (k + 1) ut z) (tjC (k + 1) uy z) (z * tjC (k + 1) ψt z) (z * tjC (k + 1) ψy z) (z * tjC (k + 1) ψc z) (c₀ : ℂ) (n₂ : ℂ)) g
    (fun z hz => (tjF_diff (c₀ : ℂ) (n₂ : ℂ) (tjC_diff (k + 1) τ z) (tjC_diff (k + 1) θ z) (tjC_diff (k + 1) τt z)
      (tjC_diff (k + 1) τy z) (tjC_diff (k + 1) θt z) (tjC_diff (k + 1) θy z) (tjC_diff (k + 1) ut z) (tjC_diff (k + 1) uy z)
      (dz ψt z) (dz ψy z) (dz ψc z) (ne τ b1 hτ0 z hz) (ne θ b2 hθ0 z hz)).differentiableWithinAt)
    (fun z hz => tjF_norm hM1 hG (inv τ b1 hτ0 z hz) (inv θ b2 hθ0 z hz) (up τt b3 z hz) (up τy b4 z hz) (up θt b5 z hz)
      (up θy b6 z hz) (up ut b7 z hz) (up uy b8 z hz) (up' ψt b9 z hz) (up' ψy b10 z hz) (up' ψc b11 z hz)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hn))
  have hreal : ∀ x : ℝ, |x| < r → tjF (tjC (k + 1) τ x) (tjC (k + 1) θ x) (tjC (k + 1) τt x) (tjC (k + 1) τy x) (tjC (k + 1) θt x)
      (tjC (k + 1) θy x) (tjC (k + 1) ut x) (tjC (k + 1) uy x) (x * tjC (k + 1) ψt x) (x * tjC (k + 1) ψy x)
      (x * tjC (k + 1) ψc x) (c₀ : ℂ) (n₂ : ℂ) = ((g x : ℝ) : ℂ) := by
    intro x _
    rw [hg x]
    simp only [tjC_ofReal]
    unfold tjF
    first
      | (push_cast; ring)
      | push_cast
  have hεr : |ε| < r := by
    rw [abs_of_pos hε.1]
    linarith only [hε.2, hr0]
  have hgε : |g ε| ≤ 12 * M ^ 4 * G ^ 2 := by
    have hb : (ε : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hεr
    have h1 := tjF_norm hM1 hG (inv τ b1 hτ0 _ hb) (inv θ b2 hθ0 _ hb) (up τt b3 _ hb) (up τy b4 _ hb) (up θt b5 _ hb)
      (up θy b6 _ hb) (up ut b7 _ hb) (up uy b8 _ hb) (up' ψt b9 _ hb) (up' ψy b10 _ hb) (up' ψc b11 _ hb)
      (show ‖(c₀ : ℂ)‖ ≤ G by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc)
      (show ‖(n₂ : ℂ)‖ ≤ G by rw [Complex.norm_real, Real.norm_eq_abs]; exact hn)
    rw [hreal ε hεr, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  refine ((J hreal).2 ε hε.1.le hgε).trans (le_of_eq ?_)
  rw [div_pow]
  ring

/-! ### The derivatives of the sums -/

private lemma tj_sum_deriv {n : ℕ} {f : ℕ → ℝ → ℝ} {x : ℝ} (a : ℕ → ℝ) (h : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (f j) x) :
    deriv (fun s => ∑ j ∈ Finset.range n, a j * f j s) x = ∑ j ∈ Finset.range n, a j * deriv (f j) x := by
  have h1 : HasDerivAt (fun s => ∑ j ∈ Finset.range n, a j * f j s) (∑ j ∈ Finset.range n, a j * deriv (f j) x) x :=
    HasDerivAt.fun_sum fun j hj => (h j hj).hasDerivAt.const_mul (a j)
  exact h1.deriv

private lemma tj_sum_fderiv {n : ℕ} {f : ℕ → Vec3 → ℝ} {x : Vec3} (a : ℕ → ℝ) (h : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (f j) x)
    (v : Vec3) : fderiv ℝ (fun s => ∑ j ∈ Finset.range n, a j * f j s) x v = ∑ j ∈ Finset.range n, a j * fderiv ℝ (f j) x v := by
  have h1 : HasFDerivAt (fun s => ∑ j ∈ Finset.range n, a j * f j s) (∑ j ∈ Finset.range n, a j • fderiv ℝ (f j) x) x :=
    HasFDerivAt.fun_sum fun j hj => (h j hj).hasFDerivAt.const_mul (a j)
  have h2 : ∀ s : Finset ℕ, (∑ j ∈ s, a j • fderiv ℝ (f j) x) v = ∑ j ∈ s, a j * fderiv ℝ (f j) x v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  rw [h1.fderiv]
  exact h2 _

private lemma tj_sec {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    DifferentiableAt ℝ (fun r => k r y) t ∧ DifferentiableAt ℝ (k t) y :=
  mix_sections (h.differentiableAt (by norm_num))

private lemma tj_psi {f : ℝ → ℝ → Vec3 → ℝ} {t y : ℝ} {c : Vec3}
    (h : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) ((t, y), c)) :
    DifferentiableAt ℝ (fun s => f s y c) t ∧ DifferentiableAt ℝ (fun z => f t z c) y ∧ DifferentiableAt ℝ (f t y) c := by
  have hd : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) ((t, y), c) := h.differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact DifferentiableAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun s : ℝ => ((s, y), c)) t hd (by fun_prop)
  · exact DifferentiableAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun s : ℝ => ((t, s), c)) y hd (by fun_prop)
  · exact DifferentiableAt.comp (g := fun z : (ℝ × ℝ) × Vec3 => f z.1.1 z.1.2 z.2) (f := fun s : Vec3 => ((t, y), s)) c hd (by fun_prop)

private lemma tj_transport {X : Series} {k : ℕ} {t y : ℝ} {c : Vec3}
    (hτ : ∀ j ≤ k, ContDiffAt ℝ 2 (Function.uncurry (X.τ j)) (t, y)) (hu : ∀ j ≤ k, ContDiffAt ℝ 2 (Function.uncurry (X.u j)) (t, y))
    (hθ : ∀ j ≤ k, ContDiffAt ℝ 2 (Function.uncurry (X.θ j)) (t, y))
    (hψ : ∀ j ≤ k, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((t, y), c)) (e : ℝ) :
    X.transport k e t y c = tjF (tjR (k + 1) (fun j => X.τ j t y) e) (tjR (k + 1) (fun j => X.θ j t y) e)
      (tjR (k + 1) (fun j => deriv (fun s => X.τ j s y) t) e) (tjR (k + 1) (fun j => deriv (X.τ j t) y) e)
      (tjR (k + 1) (fun j => deriv (fun s => X.θ j s y) t) e) (tjR (k + 1) (fun j => deriv (X.θ j t) y) e)
      (tjR (k + 1) (fun j => deriv (fun s => X.u j s y) t) e) (tjR (k + 1) (fun j => deriv (X.u j t) y) e)
      (e * tjR (k + 1) (fun j => deriv (fun s => X.ψ (j + 1) s y c) t) e)
      (e * tjR (k + 1) (fun j => deriv (fun z => X.ψ (j + 1) t z c) y) e)
      (e * tjR (k + 1) (fun j => fderiv ℝ (X.ψ (j + 1) t y) c e1) e) (c 0) (‖c‖ ^ 2) := by
  have hj : ∀ j ∈ Finset.range (k + 1), j ≤ k := fun j h => Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  have h0 : X.transport k e t y c = tjF (X.τs k e t y) (X.θs k e t y) (deriv (fun s => X.τs k e s y) t) (deriv (X.τs k e t) y)
      (deriv (fun s => X.θs k e s y) t) (deriv (X.θs k e t) y) (deriv (fun s => X.us k e s y) t) (deriv (X.us k e t) y)
      (deriv (fun s => X.ψs (k + 1) e s y c) t) (deriv (fun z => X.ψs (k + 1) e t z c) y) (fderiv ℝ (X.ψs (k + 1) e t y) c e1)
      (c 0) (‖c‖ ^ 2) := rfl
  have a1 : deriv (fun s => X.τs k e s y) t = tjR (k + 1) (fun j => deriv (fun s => X.τ j s y) t) e :=
    tj_sum_deriv (f := fun j s => X.τ j s y) (fun j => e ^ j) fun j h => (tj_sec (hτ j (hj j h))).1
  have a2 : deriv (X.τs k e t) y = tjR (k + 1) (fun j => deriv (X.τ j t) y) e :=
    tj_sum_deriv (f := fun j s => X.τ j t s) (fun j => e ^ j) fun j h => (tj_sec (hτ j (hj j h))).2
  have a3 : deriv (fun s => X.θs k e s y) t = tjR (k + 1) (fun j => deriv (fun s => X.θ j s y) t) e :=
    tj_sum_deriv (f := fun j s => X.θ j s y) (fun j => e ^ j) fun j h => (tj_sec (hθ j (hj j h))).1
  have a4 : deriv (X.θs k e t) y = tjR (k + 1) (fun j => deriv (X.θ j t) y) e :=
    tj_sum_deriv (f := fun j s => X.θ j t s) (fun j => e ^ j) fun j h => (tj_sec (hθ j (hj j h))).2
  have a5 : deriv (fun s => X.us k e s y) t = tjR (k + 1) (fun j => deriv (fun s => X.u j s y) t) e :=
    tj_sum_deriv (f := fun j s => X.u j s y) (fun j => e ^ j) fun j h => (tj_sec (hu j (hj j h))).1
  have a6 : deriv (X.us k e t) y = tjR (k + 1) (fun j => deriv (X.u j t) y) e :=
    tj_sum_deriv (f := fun j s => X.u j t s) (fun j => e ^ j) fun j h => (tj_sec (hu j (hj j h))).2
  have a7 : deriv (fun s => X.ψs (k + 1) e s y c) t = e * tjR (k + 1) (fun j => deriv (fun s => X.ψ (j + 1) s y c) t) e :=
    (tj_sum_deriv (f := fun j s => X.ψ (j + 1) s y c) (fun j => e ^ (j + 1)) fun j h => (tj_psi (hψ j (hj j h))).1).trans
      (tjR_shift _ _ _)
  have a8 : deriv (fun z => X.ψs (k + 1) e t z c) y = e * tjR (k + 1) (fun j => deriv (fun z => X.ψ (j + 1) t z c) y) e :=
    (tj_sum_deriv (f := fun j s => X.ψ (j + 1) t s c) (fun j => e ^ (j + 1)) fun j h => (tj_psi (hψ j (hj j h))).2.1).trans
      (tjR_shift _ _ _)
  have a9 : fderiv ℝ (X.ψs (k + 1) e t y) c e1 = e * tjR (k + 1) (fun j => fderiv ℝ (X.ψ (j + 1) t y) c e1) e :=
    (tj_sum_fderiv (f := fun j s => X.ψ (j + 1) t y s) (fun j => e ^ (j + 1)) (fun j h => (tj_psi (hψ j (hj j h))).2.2) e1).trans
      (tjR_shift _ _ _)
  rw [h0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  all_goals rfl

/-! ### The bounds for the coefficients on the strip -/

/-- The function and its first derivatives are at most `B` on the strip. -/
private def tjBd (T : ℝ) (g : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ y, |g t y| ≤ B ∧ |deriv (fun s => g s y) t| ≤ B ∧ |deriv (g t) y| ≤ B

private lemma tjBd_mono {T B B' : ℝ} {g : ℝ → ℝ → ℝ} (h : tjBd T g B) (hB : B ≤ B') : tjBd T g B' :=
  fun t ht y => ⟨(h t ht y).1.trans hB, (h t ht y).2.1.trans hB, (h t ht y).2.2.trans hB⟩

private lemma tj_high {T L : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ} (hs : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry g) (t, y))
    (h0 : ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → g t y = 0) : ∃ B ≥ (1 : ℝ), tjBd T g B := by
  have hs' : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry g) (t, y) := by
    intro t ht y
    have e2 : ((1 + 1 : ℕ) : WithTop ℕ∞) = 2 := by
      first
        | rfl
        | norm_num
    exact (hs t ht y).of_le (le_of_eq e2)
  obtain ⟨B₁, hB₁, h1⟩ := mix_bounded (fun t ht y => (hs t ht y).continuousAt) h0
  obtain ⟨B₂, hB₂, h2⟩ := mix_bounded (T := T) (L := L) (k := fun r z => deriv (fun r' => g r' z) r)
    (fun t ht y => (mix_partials (n := 1) (hs' t ht y)).1.continuousAt) (fun t ht y hy =>
      mix_time_unique hT ht (tj_sec (hs t ht y)).1 (k := fun _ => 0) (fun r hr => h0 r hr y hy) (hasDerivWithinAt_const _ _ _))
  obtain ⟨B₃, hB₃, h3⟩ := mix_bounded (T := T) (L := L + 1) (k := fun r z => deriv (g r) z)
    (fun t ht y => (mix_partials (n := 1) (hs' t ht y)).2.continuousAt) (fun t ht y hy => by
      have hy' : L < |y| := by linarith only [hy]
      have hU : ∀ᶠ z in 𝓝 y, L < |z| := (continuous_abs.tendsto y).eventually (lt_mem_nhds hy')
      have he : g t =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := hU.mono fun z hz => h0 t ht z (le_of_lt hz)
      show deriv (g t) y = 0
      rw [he.deriv_eq]
      simp)
  refine ⟨B₁ + B₂ + B₃, by linarith only [hB₁, hB₂, hB₃], fun t ht y => ⟨?_, ?_, ?_⟩⟩
  · linarith only [h1 t ht y, hB₂, hB₃]
  · have : |deriv (fun s => g s y) t| ≤ B₂ := h2 t ht y
    linarith only [this, hB₁, hB₃]
  · have : |deriv (g t) y| ≤ B₃ := h3 t ht y
    linarith only [this, hB₁, hB₂]

private lemma tj_fam {T : ℝ} {g : ℕ → ℝ → ℝ → ℝ} (k : ℕ) (h : ∀ j ≤ k, ∃ B ≥ (1 : ℝ), tjBd T (g j) B) :
    ∃ B ≥ (1 : ℝ), ∀ j ≤ k, tjBd T (g j) B := by
  induction k with
  | zero =>
    obtain ⟨B, hB, hb⟩ := h 0 le_rfl
    exact ⟨B, hB, fun j hj => by rw [Nat.le_zero.1 hj]; exact hb⟩
  | succ k ih =>
    obtain ⟨B, hB, hb⟩ := ih fun j hj => h j (hj.trans (Nat.le_succ k))
    obtain ⟨B', hB', hb'⟩ := h (k + 1) le_rfl
    refine ⟨max B B', hB.trans (le_max_left _ _), fun j hj => ?_⟩
    rcases Nat.le_succ_iff.1 hj with h1 | h1
    · exact tjBd_mono (hb j h1) (le_max_left _ _)
    · rw [h1]
      exact tjBd_mono hb' (le_max_right _ _)

private lemma tj_zero {T K : ℝ} (hT : 0 < T) {g f : ℝ → ℝ → ℝ} (hg : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry g) (t, y))
    (hf : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) (he : ∀ t ∈ Icc 0 T, ∀ y, g t y = f t y)
    (hb : tjBd T f K) : tjBd T g K := by
  intro t ht y
  obtain ⟨b1, b2, b3⟩ := hb t ht y
  have h1 : deriv (fun s => g s y) t = deriv (fun s => f s y) t :=
    mix_time_unique hT ht (tj_sec (hg t ht y)).1 (fun r hr => he r hr y) (tj_sec (hf t ht y)).1.hasDerivAt.hasDerivWithinAt
  have h2 : g t = f t := funext fun z => he t ht z
  rw [h1, h2]
  exact ⟨b1, b2, b3⟩

/-- The field of the order zero is the flow in its mass coordinate. -/
private lemma tj_ref {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ (K C₀ : ℝ) (F : Approx), 1 ≤ K ∧ IsFields K C₀ T 1 U F ∧
      ∀ t ∈ Icc 0 T, ∀ y, X.τ 0 t y = F.τ t y ∧ X.u 0 t y = F.u t y ∧ X.θ 0 t y = F.θ t y := by
  obtain ⟨m, b, K, G, Z, hG⟩ := flowUnit_exists hU
  obtain ⟨K₁, hK₁, C₁, _, h⟩ := first_fields hU hG (fun _ => 0) (fun _ => 0)
  refine ⟨K₁, C₁, firstApprox G (fun _ => 0) (fun _ => 0) 1 1, hK₁, h K₁ le_rfl C₁ le_rfl 1 ⟨zero_lt_one, le_rfl⟩ 1, fun t ht y => ?_⟩
  have mono : StrictMono (Z t) := strictMono_of_deriv_pos fun y => by
    rw [(hG.space t ht y).deriv]
    exact hG.m_pos.trans_le (hG.box_τ t ht y).1
  have hY : flowMass U t (Z t y) = y := mono.injective (first_mass hU hG t ht (Z t y)).1
  have h1 := hX.flow t ht (Z t y)
  rw [hY] at h1
  have h2 := h1.trans (hG.state t ht y).symm
  have a1 : (X.τ 0 t y)⁻¹ = (G.τ t y)⁻¹ := (congrArg State.ρ h2).trans (by
    first
      | rfl
      | simp [Ref.state]
      | simp [Ref.state, Ref.ρ])
  have a2 : X.u 0 t y = G.u t y := (congrArg State.u h2).trans (by
    first
      | rfl
      | simp [Ref.state])
  have a3 : X.θ 0 t y = G.θ t y := (congrArg State.θ h2).trans (by
    first
      | rfl
      | simp [Ref.state])
  refine ⟨?_, ?_, ?_⟩
  · show X.τ 0 t y = G.τ (1 * t) (1 * y)
    rw [one_mul, one_mul]
    exact inv_injective a1
  · show X.u 0 t y = G.u (1 * t) (1 * y)
    rw [one_mul, one_mul]
    exact a2
  · show X.θ 0 t y = G.θ (1 * t) (1 * y)
    rw [one_mul, one_mul]
    exact a3

private lemma tj_box {K x : ℝ} (hK : 1 ≤ K) (h : K⁻¹ ≤ x ∧ x ≤ K) : |x| ≤ K := by
  have h0 : 0 < K⁻¹ := inv_pos.2 (zero_lt_one.trans_le hK)
  rw [abs_of_pos (h0.trans_le h.1)]
  exact h.2

/-- All coefficients of the fields and their first derivatives are bounded, and `τ_0`, `θ_0` are at least a positive constant. -/
private lemma tj_coeffs {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ m > (0 : ℝ), ∃ B ≥ (1 : ℝ), (∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τ 0 t y ∧ m ≤ X.θ 0 t y) ∧
      ∀ j ≤ k, tjBd T (X.τ j) B ∧ tjBd T (X.u j) B ∧ tjBd T (X.θ j) B := by
  have hT := hU.T_pos
  obtain ⟨K, C₀, F, hK, hF, he⟩ := tj_ref hU hX
  obtain ⟨L, hL, _⟩ := hX.far
  have ht1 : ∀ t ∈ Icc 0 T, t ∈ Icc 0 (T / 1) := fun t ht => by rwa [div_one]
  have fst : ∀ {a b : ℝ}, |a| ≤ K * 1 ∧ |b| ≤ K * 1 → |a| ≤ K ∧ |b| ≤ K := fun h => by rwa [mul_one] at h
  have z1 : tjBd T (X.τ 0) K := tj_zero hT (hX.smooth_τ 0 (Nat.zero_le k)) (fun t ht y => hF.smooth_τ t (ht1 t ht) y)
    (fun t ht y => (he t ht y).1) fun t ht y => ⟨tj_box hK (hF.box_τ t (ht1 t ht) y), fst (hF.first_τ t (ht1 t ht) y)⟩
  have z2 : tjBd T (X.u 0) K := tj_zero hT (hX.smooth_u 0 (Nat.zero_le k)) (fun t ht y => hF.smooth_u t (ht1 t ht) y)
    (fun t ht y => (he t ht y).2.1) fun t ht y => ⟨hF.box_u t (ht1 t ht) y, fst (hF.first_u t (ht1 t ht) y)⟩
  have z3 : tjBd T (X.θ 0) K := tj_zero hT (hX.smooth_θ 0 (Nat.zero_le k)) (fun t ht y => hF.smooth_θ t (ht1 t ht) y)
    (fun t ht y => (he t ht y).2.2) fun t ht y => ⟨tj_box hK (hF.box_θ t (ht1 t ht) y), fst (hF.first_θ t (ht1 t ht) y)⟩
  obtain ⟨B₁, hB₁, h1⟩ := tj_fam (T := T) (g := X.τ) k fun j hj => by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; exact ⟨K, hK, z1⟩
    · exact tj_high hT (hX.smooth_τ j hj) fun t ht y hy => (hL j h0 hj t ht y hy).1
  obtain ⟨B₂, hB₂, h2⟩ := tj_fam (T := T) (g := X.u) k fun j hj => by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; exact ⟨K, hK, z2⟩
    · exact tj_high hT (hX.smooth_u j hj) fun t ht y hy => (hL j h0 hj t ht y hy).2.1
  obtain ⟨B₃, hB₃, h3⟩ := tj_fam (T := T) (g := X.θ) k fun j hj => by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; exact ⟨K, hK, z3⟩
    · exact tj_high hT (hX.smooth_θ j hj) fun t ht y hy => (hL j h0 hj t ht y hy).2.2
  refine ⟨K⁻¹, inv_pos.2 (zero_lt_one.trans_le hK), B₁ + B₂ + B₃, by linarith only [hB₁, hB₂, hB₃], fun t ht y => ?_, fun j hj => ?_⟩
  · rw [(he t ht y).1, (he t ht y).2.2]
    exact ⟨(hF.box_τ t (ht1 t ht) y).1, (hF.box_θ t (ht1 t ht) y).1⟩
  · exact ⟨tjBd_mono (h1 j hj) (by linarith only [hB₂, hB₃]), tjBd_mono (h2 j hj) (by linarith only [hB₁, hB₃]),
      tjBd_mono (h3 j hj) (by linarith only [hB₁, hB₂])⟩

/-! ### Velocities -/

private lemma tj_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 0 v).trans (angCut_le_ang 0 v)

private lemma tj_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  first
    | exact Real.le_sqrt_of_sq_le (by linarith)
    | (unfold ang; exact Real.le_sqrt_of_sq_le (by linarith))
    | (unfold ang; rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith))
    | (unfold ang; linarith only [norm_nonneg v])

private lemma tj_coord (v : Vec3) : |v 0| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v 0
  rwa [Real.norm_eq_abs] at h

/-- The left side and its Taylor coefficients up to the order `k`. -/
theorem transport_jet {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ C ≥ (1 : ℝ), ∃ q : ℕ, ∃ e ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y c, ∀ ε ∈ Ioc (0 : ℝ) e,
      |X.transport k ε t y c - ∑ j ∈ Finset.range (k + 1), ε ^ j * coef j (fun e => X.transport k e t y c)| ≤ C * ε ^ (k + 1) * ang c ^ q := by
  obtain ⟨m, hm, B₀, hB₀, hlow, hco⟩ := tj_coeffs hU hX
  obtain ⟨A, q, hA⟩ := hX.growth
  obtain ⟨B, hB1, hB2, hB3⟩ : ∃ B : ℝ, B₀ ≤ B ∧ |A| ≤ B ∧ |A| * ‖(e1 : Vec3)‖ ≤ B := by
    have h1 : 0 ≤ |A| := abs_nonneg A
    have h2 : 0 ≤ |A| * ‖(e1 : Vec3)‖ := mul_nonneg h1 (norm_nonneg _)
    have h3 : 0 ≤ B₀ := zero_le_one.trans hB₀
    exact ⟨B₀ + |A| + |A| * ‖(e1 : Vec3)‖, by linarith only [h1, h2], by linarith only [h2, h3], by linarith only [h1, h3]⟩
  have hB : 1 ≤ B := hB₀.trans hB1
  obtain ⟨C, hC, e, he, hcore⟩ := tj_core k hm hB
  refine ⟨C, hC, (q + 2) * 2, e, he, fun t ht y c ε hε => ?_⟩
  have hj : ∀ j ∈ Finset.range (k + 1), j ≤ k := fun j h => Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
  have ha1 : 1 ≤ ang c := tj_one_le_ang c
  have ha0 : 0 ≤ ang c := zero_le_one.trans ha1
  have hcn : ‖c‖ ≤ ang c := tj_norm_le_ang c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ang c ^ (q + 2) := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; exact one_le_pow₀ ha1
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hqG : ang c ^ q ≤ G := by rw [hG]; exact pow_le_pow_right₀ ha1 (Nat.le_add_right _ _)
  have h2G : ang c ^ 2 ≤ G := by rw [hG]; exact pow_le_pow_right₀ ha1 (Nat.le_add_left _ _)
  have h1G : ang c ≤ G := by rw [hG]; exact le_self_pow₀ ha1 (by omega)
  have hc0 : |c 0| ≤ G := (tj_coord c).trans (hcn.trans h1G)
  have hn2 : |‖c‖ ^ 2| ≤ G := by
    rw [abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg c) hcn 2).trans h2G
  have hAG : A * ang c ^ q ≤ |A| * G :=
    (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg ha0 q)).trans (mul_le_mul_of_nonneg_left hqG (abs_nonneg A))
  have hABG : |A| * G ≤ B * G := mul_le_mul_of_nonneg_right hB2 hG0
  have hψ : ∀ j ≤ k, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((t, y), c) ∧
      |X.ψ (j + 1) t y c| + ‖fderiv ℝ (X.ψ (j + 1) t y) c‖ + |deriv (fun s => X.ψ (j + 1) s y c) t|
        + |deriv (fun z => X.ψ (j + 1) t z c) y| ≤ A * ang c ^ q :=
    fun j h => (hA (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_succ h) t ht y).self_of_nhds c
  have cof : ∀ j ∈ Finset.range (k + 1), tjBd T (X.τ j) B ∧ tjBd T (X.u j) B ∧ tjBd T (X.θ j) B := fun j h =>
    ⟨tjBd_mono (hco j (hj j h)).1 hB1, tjBd_mono (hco j (hj j h)).2.1 hB1, tjBd_mono (hco j (hj j h)).2.2 hB1⟩
  have key := hcore (fun j => X.τ j t y) (fun j => X.θ j t y) (fun j => deriv (fun s => X.τ j s y) t) (fun j => deriv (X.τ j t) y)
    (fun j => deriv (fun s => X.θ j s y) t) (fun j => deriv (X.θ j t) y) (fun j => deriv (fun s => X.u j s y) t)
    (fun j => deriv (X.u j t) y) (fun j => deriv (fun s => X.ψ (j + 1) s y c) t) (fun j => deriv (fun z => X.ψ (j + 1) t z c) y)
    (fun j => fderiv ℝ (X.ψ (j + 1) t y) c e1) (c 0) (‖c‖ ^ 2) G hG1 hc0 hn2 (hlow t ht y).1 (hlow t ht y).2
    (fun j h => ((cof j h).1 t ht y).1) (fun j h => ((cof j h).2.2 t ht y).1)
    (fun j h => ((cof j h).1 t ht y).2.1) (fun j h => ((cof j h).1 t ht y).2.2)
    (fun j h => ((cof j h).2.2 t ht y).2.1) (fun j h => ((cof j h).2.2 t ht y).2.2)
    (fun j h => ((cof j h).2.1 t ht y).2.1) (fun j h => ((cof j h).2.1 t ht y).2.2)
    (fun j h => by
      show |deriv (fun s => X.ψ (j + 1) s y c) t| ≤ B * G
      have h1 := (hψ j (hj j h)).2
      linarith only [h1, hAG, hABG, abs_nonneg (X.ψ (j + 1) t y c), norm_nonneg (fderiv ℝ (X.ψ (j + 1) t y) c),
        abs_nonneg (deriv (fun z => X.ψ (j + 1) t z c) y)])
    (fun j h => by
      show |deriv (fun z => X.ψ (j + 1) t z c) y| ≤ B * G
      have h1 := (hψ j (hj j h)).2
      linarith only [h1, hAG, hABG, abs_nonneg (X.ψ (j + 1) t y c), norm_nonneg (fderiv ℝ (X.ψ (j + 1) t y) c),
        abs_nonneg (deriv (fun s => X.ψ (j + 1) s y c) t)])
    (fun j h => by
      show |fderiv ℝ (X.ψ (j + 1) t y) c e1| ≤ B * G
      have h1 := (hψ j (hj j h)).2
      have h2 : ‖fderiv ℝ (X.ψ (j + 1) t y) c‖ ≤ |A| * G := by
        linarith only [h1, hAG, abs_nonneg (X.ψ (j + 1) t y c), abs_nonneg (deriv (fun s => X.ψ (j + 1) s y c) t),
          abs_nonneg (deriv (fun z => X.ψ (j + 1) t z c) y)]
      have h3 := (fderiv ℝ (X.ψ (j + 1) t y) c).le_opNorm e1
      rw [Real.norm_eq_abs] at h3
      calc |fderiv ℝ (X.ψ (j + 1) t y) c e1| ≤ ‖fderiv ℝ (X.ψ (j + 1) t y) c‖ * ‖(e1 : Vec3)‖ := h3
        _ ≤ |A| * G * ‖(e1 : Vec3)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = |A| * ‖(e1 : Vec3)‖ * G := by ring
        _ ≤ B * G := mul_le_mul_of_nonneg_right hB3 hG0)
    (fun e => X.transport k e t y c)
    (fun x => tj_transport (fun j h => hX.smooth_τ j h t ht y) (fun j h => hX.smooth_u j h t ht y) (fun j h => hX.smooth_θ j h t ht y)
      (fun j h => (hψ j h).1) x) ε hε
  rw [hG, ← pow_mul] at key
  exact key

end HilbertExpansion
