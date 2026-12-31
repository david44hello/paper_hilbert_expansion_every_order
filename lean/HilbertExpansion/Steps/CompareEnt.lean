-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Raw

public import HilbertExpansion.Steps.FirstPass

import Mathlib.Tactic

@[expose] public section

/-!
# The entropies relative to two references with the same fields
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### What the definitions say -/

private lemma ce_relEnt (g k : Phase → ℝ) :
    relEnt g k = ∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) (k z)) := by
  first
    | rfl
    | (unfold relEnt; rfl)
    | (simp [relEnt]; done)

private lemma ce_rel_exp {a M s : ℝ} (ha : 0 ≤ a) (hM : 0 < M) :
    relDensity a (M * Real.exp s) = relDensity a M - a * s + M * Real.exp s - M := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    first
      | (simp [relDensity]; done)
      | (simp only [relDensity, zero_div, zero_mul, Real.log_zero, mul_zero]; ring)
      | (simp [relDensity]; ring)
      | (unfold relDensity; simp; ring)
  · have hE : 0 < Real.exp s := Real.exp_pos s
    have h1 : Real.log (a / (M * Real.exp s)) = Real.log a - Real.log M - s := by
      rw [Real.log_div h0.ne' (mul_pos hM hE).ne', Real.log_mul hM.ne' hE.ne', Real.log_exp]
      ring
    have h2 : Real.log (a / M) = Real.log a - Real.log M := Real.log_div h0.ne' hM.ne'
    have h3 : Real.log (M * Real.exp s) = Real.log M + s := by
      rw [Real.log_mul hM.ne' hE.ne', Real.log_exp]
    first
      | (simp only [relDensity, h1, h2, h3]; ring)
      | (unfold relDensity; rw [h1, h2]; ring)
      | (unfold relDensity; rw [h3]; ring)
      | (simp only [relDensity, h0.ne', if_false, h1, h2, h3]; ring)
      | (simp only [relDensity, h1, h2, h3]; field_simp; ring)
      | (simp [relDensity, h1, h2, h3, h0.ne', hM.ne']; ring)

private lemma ce_shift (r u θ : ℝ) (v : Vec3) :
    maxwellian r 0 θ (v - u • e1) = (State.mk r u θ).gas v := by
  first
    | (simp only [State.gas, maxwellian, sub_zero]; done)
    | (simp [State.gas, maxwellian]; done)
    | (unfold State.gas maxwellian; simp; done)
    | (unfold State.gas maxwellian; simp; ring)

private lemma ce_box {m B r u θ : ℝ} (h1 : m ≤ r) (h2 : r ≤ B) (h3 : |u| ≤ B) (h4 : m ≤ θ) (h5 : θ ≤ B) :
    (State.mk r u θ).InBox m B := by
  first
    | exact ⟨h1, h2, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩⟩
    | exact ⟨h1, h2, h4, h5, h3⟩
    | exact ⟨⟨h1, h2⟩, ⟨h4, h5⟩, h3⟩
    | exact ⟨h1, h4, h2, h3, h5⟩
    | exact ⟨h1, h4, h2, h5, h3⟩
    | (constructor <;> first | assumption | exact ⟨h1, h2⟩ | exact ⟨h4, h5⟩)
    | (simp only [State.InBox, Set.mem_Icc]; tauto)

private lemma ce_ang_eq (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | (unfold ang; rfl)
    | (unfold ang; rw [Real.sqrt_eq_rpow])
    | (simp [ang]; done)
    | (simp [ang, Real.sqrt_eq_rpow]; done)

/-! ### Velocities -/

private lemma ce_one_le_ang (v : Vec3) : 1 ≤ ang v := by
  rw [ce_ang_eq]
  exact Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg ‖v‖])

private lemma ce_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  rw [ce_ang_eq]
  exact Real.le_sqrt_of_sq_le (by linarith only [])

private lemma ce_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  rw [ce_ang_eq]
  exact Real.sqrt_le_iff.2 ⟨by linarith only [norm_nonneg v], by nlinarith only [norm_nonneg v]⟩

private lemma ce_ang_shift {K u : ℝ} (hu : |u| ≤ K) (v : Vec3) :
    ang (v - u • e1) ≤ (2 + K * ‖(e1 : Vec3)‖) * ang v := by
  have h1 := ce_ang_le (v - u • e1)
  have h2 : ‖v - u • e1‖ ≤ ‖v‖ + ‖u • (e1 : Vec3)‖ := norm_sub_le _ _
  have h3 : ‖u • (e1 : Vec3)‖ ≤ K * ‖(e1 : Vec3)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have h4 := ce_norm_le_ang v
  have h5 := ce_one_le_ang v
  have h6 : 0 ≤ K * ‖(e1 : Vec3)‖ := (norm_nonneg _).trans h3
  have h7 : K * ‖(e1 : Vec3)‖ * 1 ≤ K * ‖(e1 : Vec3)‖ * ang v := mul_le_mul_of_nonneg_left h5 h6
  linarith only [h1, h2, h3, h4, h5, h7]

/-! ### One velocity -/

private lemma ce_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b := by
  have h := young_rel ha hb (le_refl (0 : ℝ))
  rw [Real.exp_zero] at h
  linarith only [h]

private lemma ce_cosh_pos {s : ℝ} (hs : 0 ≤ s) : Real.exp s + Real.exp (-s) - 2 ≤ s ^ 2 * Real.exp s := by
  have hE : 0 < Real.exp s := Real.exp_pos s
  have h1 : -s + 1 ≤ Real.exp (-s) := Real.add_one_le_exp (-s)
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp s - 1 ≤ s * Real.exp s := by
    have h := mul_le_mul_of_nonneg_left h1 hE.le
    rw [h2] at h
    linarith only [h]
  have h4 : 1 - Real.exp (-s) ≤ s := by linarith only [h1]
  have h5 : 0 ≤ 1 - Real.exp (-s) := by
    have h := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
    linarith only [h]
  have h6 : (Real.exp s - 1) * (1 - Real.exp (-s)) ≤ s * Real.exp s * s :=
    mul_le_mul h3 h4 h5 (mul_nonneg hs hE.le)
  have h7 : (Real.exp s - 1) * (1 - Real.exp (-s)) = Real.exp s + Real.exp (-s) - 2 := by
    have h : (Real.exp s - 1) * (1 - Real.exp (-s)) =
      Real.exp s + Real.exp (-s) - 1 - Real.exp s * Real.exp (-s) := by ring
    rw [h, h2]
    ring
  rw [h7] at h6
  calc Real.exp s + Real.exp (-s) - 2 ≤ s * Real.exp s * s := h6
    _ = s ^ 2 * Real.exp s := by ring

private lemma ce_cosh (d : ℝ) : Real.exp d + Real.exp (-d) - 2 ≤ d ^ 2 * Real.exp |d| := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h]
    exact ce_cosh_pos h
  · rw [abs_of_nonpos h]
    have h1 := ce_cosh_pos (neg_nonneg.2 h)
    rw [neg_neg, neg_sq] at h1
    linarith only [h1]

/-- The two entropies at one velocity. -/
private lemma ce_point {a B d : ℝ} (ha : 0 ≤ a) (hB : 0 < B) :
    relDensity a (B * Real.exp d) ≤ 2 * relDensity a B + B * (d ^ 2 * Real.exp |d|) := by
  have h1 := ce_rel_exp (s := d) ha hB
  have h2 := ce_rel_exp (s := -d) ha hB
  have h3 : 0 ≤ relDensity a (B * Real.exp (-d)) := ce_nonneg ha (mul_pos hB (Real.exp_pos _))
  have h4 := mul_le_mul_of_nonneg_left (ce_cosh d) hB.le
  have h5 : B * (Real.exp d + Real.exp (-d) - 2) = B * Real.exp d + B * Real.exp (-d) - 2 * B := by ring
  have h6 : a * -d = -(a * d) := by ring
  rw [h2, h6] at h3
  rw [h5] at h4
  rw [h1]
  linarith only [h3, h4]

private lemma ce_maxw {F G : Approx} (hτ : F.τ = G.τ) (hθ : F.θ = G.θ) (t y : ℝ) : F.maxw t y = G.maxw t y := by
  unfold Approx.maxw Approx.ρ
  rw [hτ, hθ]

private lemma ce_psi {F G : Approx} (hR : F.Rs = G.Rs) {t y : ℝ} {c : Vec3} {Z : ℝ} (h : |F.ψ₀ t y c - G.ψ₀ t y c| ≤ Z) :
    |F.ψ t y c - G.ψ t y c| ≤ Z := by
  unfold Approx.ψ
  rw [hR, ← mul_sub, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h

private lemma ce_gas {F G : Approx} (hτ : F.τ = G.τ) (hθ : F.θ = G.θ) (t y : ℝ) (c : Vec3) :
    F.gas t y c = G.gas t y c * Real.exp (F.ψ t y c - G.ψ t y c) := by
  unfold Approx.gas
  rw [ce_maxw hτ hθ, mul_assoc, ← Real.exp_add, add_sub_cancel]

/-- The bound for the error at one velocity, as a statement on numbers. -/
private lemma ce_num {K p e x M w s d : ℝ} (hK : 0 ≤ K) (hw : 0 < w) (hs : |s| ≤ K) (hd : |d| ≤ 2 * K)
    (hd' : |d| ≤ K * e * x) (hp : p = e ^ 2) (hM : x ^ 2 * w ≤ M) :
    w * Real.exp s * (d ^ 2 * Real.exp |d|) ≤ Real.exp (3 * K) * K ^ 2 * p * M := by
  subst hp
  have h1 : Real.exp s ≤ Real.exp K := Real.exp_le_exp.2 ((le_abs_self s).trans hs)
  have h2 : Real.exp |d| ≤ Real.exp (2 * K) := Real.exp_le_exp.2 hd
  have h3 : d ^ 2 ≤ (K * e * x) ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg d) hd' 2
  have h4 : w * Real.exp s ≤ w * Real.exp K := mul_le_mul_of_nonneg_left h1 hw.le
  have h5 : d ^ 2 * Real.exp |d| ≤ (K * e * x) ^ 2 * Real.exp (2 * K) :=
    mul_le_mul h3 h2 (Real.exp_pos _).le (sq_nonneg _)
  have h6 : Real.exp (3 * K) = Real.exp K * Real.exp (2 * K) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h7 : 0 ≤ Real.exp (3 * K) * K ^ 2 * e ^ 2 :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
  calc w * Real.exp s * (d ^ 2 * Real.exp |d|)
      ≤ w * Real.exp K * ((K * e * x) ^ 2 * Real.exp (2 * K)) :=
        mul_le_mul h4 h5 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (mul_nonneg hw.le (Real.exp_pos _).le)
    _ = Real.exp (3 * K) * K ^ 2 * e ^ 2 * (x ^ 2 * w) := by
        rw [h6]
        ring
    _ ≤ Real.exp (3 * K) * K ^ 2 * e ^ 2 * M := mul_le_mul_of_nonneg_left hM h7

private lemma ce_local {K ε : ℝ} {q n : ℕ} {F G : Approx} (hK : 0 ≤ K) (hτ : F.τ = G.τ) (hθ : F.θ = G.θ)
    (hR : F.Rs = G.Rs) {t y : ℝ} {c : Vec3} {M a : ℝ} (hw : 0 < G.maxw t y c) (hM : ang c ^ (2 * q) * G.maxw t y c ≤ M)
    (hF : |F.ψ t y c| ≤ K) (hG : |G.ψ t y c| ≤ K) (hd : |F.ψ₀ t y c - G.ψ₀ t y c| ≤ K * ε ^ n * ang c ^ q) (ha : 0 ≤ a) :
    relDensity a (F.gas t y c) ≤ 2 * relDensity a (G.gas t y c) + Real.exp (3 * K) * K ^ 2 * ε ^ (2 * n) * M := by
  have hB : 0 < G.gas t y c := mul_pos hw (Real.exp_pos _)
  have h1 := ce_point (d := F.ψ t y c - G.ψ t y c) ha hB
  rw [← ce_gas hτ hθ] at h1
  have h2 : |F.ψ t y c - G.ψ t y c| ≤ 2 * K := by
    have h3 := abs_le.1 hF
    have h4 := abs_le.1 hG
    exact abs_le.2 ⟨by linarith only [h3.1, h4.2], by linarith only [h3.2, h4.1]⟩
  have h5 : (ang c ^ q) ^ 2 * G.maxw t y c ≤ M := by
    rw [← pow_mul, mul_comm q 2]
    exact hM
  have h6 : ε ^ (2 * n) = (ε ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]
  have h7 := ce_num hK hw hG h2 (ce_psi hR hd) h6 h5
  have h8 : G.gas t y c = G.maxw t y c * Real.exp (G.ψ t y c) := rfl
  rw [← h8] at h7
  exact h1.trans (add_le_add le_rfl h7)

/-- One integrable function that bounds all Maxwellians of the box with a power of the relative velocity. -/
private lemma ce_dom (K : ℝ) (q : ℕ) (hK : 0 < K) : ∃ m : Vec3 → ℝ, Integrable m ∧ ∀ r u θ : ℝ, K⁻¹ ≤ r → r ≤ K → |u| ≤ K →
    K⁻¹ ≤ θ → θ ≤ K → ∀ v : Vec3, 0 < maxwellian r 0 θ (v - u • e1) ∧
      ang (v - u • e1) ^ (2 * q) * maxwellian r 0 θ (v - u • e1) ≤ m v := by
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A, hA, hG⟩ := gauss_bound (m := K⁻¹) (B := K) (inv_pos.2 hK) (2 * q)
  refine ⟨fun v => (2 + K * ‖(e1 : Vec3)‖) ^ (2 * q) * (A * maxwellian 1 0 θ₂ v),
    ((gauss_int hθ₂).const_mul A).const_mul _, ?_⟩
  intro r u θ h1 h2 h3 h4 h5 v
  have hS : (State.mk r u θ).InBox K⁻¹ K := ce_box h1 h2 h3 h4 h5
  rw [ce_shift r u θ v]
  have hpos : 0 < (State.mk r u θ).gas v := gas_nonneg (inv_pos.2 hK) hS v
  refine ⟨hpos, ?_⟩
  have hD : 0 ≤ (2 + K * ‖(e1 : Vec3)‖) ^ (2 * q) :=
    pow_nonneg (add_nonneg zero_le_two (mul_nonneg hK.le (norm_nonneg _))) _
  have hang : 0 ≤ ang v ^ (2 * q) := pow_nonneg (zero_le_one.trans (ce_one_le_ang v)) _
  have h6 : ang (v - u • e1) ^ (2 * q) ≤ ((2 + K * ‖(e1 : Vec3)‖) * ang v) ^ (2 * q) :=
    pow_le_pow_left₀ (zero_le_one.trans (ce_one_le_ang _)) (ce_ang_shift h3 v) _
  have h7 : 1 ≤ Real.exp (s₀ * ang v ^ 2) := Real.one_le_exp (mul_nonneg hs₀.1.le (sq_nonneg _))
  have h8 : ang v ^ (2 * q) * 1 ≤ ang v ^ (2 * q) * Real.exp (s₀ * ang v ^ 2) := mul_le_mul_of_nonneg_left h7 hang
  calc ang (v - u • e1) ^ (2 * q) * (State.mk r u θ).gas v
      ≤ ((2 + K * ‖(e1 : Vec3)‖) * ang v) ^ (2 * q) * (State.mk r u θ).gas v := mul_le_mul_of_nonneg_right h6 hpos.le
    _ = (2 + K * ‖(e1 : Vec3)‖) ^ (2 * q) * (ang v ^ (2 * q) * 1 * (State.mk r u θ).gas v) := by
        rw [mul_pow]
        ring
    _ ≤ (2 + K * ‖(e1 : Vec3)‖) ^ (2 * q) * (ang v ^ (2 * q) * Real.exp (s₀ * ang v ^ 2) * (State.mk r u θ).gas v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 hpos.le) hD
    _ ≤ (2 + K * ‖(e1 : Vec3)‖) ^ (2 * q) * (A * maxwellian 1 0 θ₂ v) := mul_le_mul_of_nonneg_left (hG _ hS v) hD

/-! ### The points `x` and the integral -/

private lemma ce_interval {K L : ℝ} {Y r : ℝ → ℝ} (hK : 0 < K) (hY : ∀ x, HasDerivAt Y (r x) x) (hr : ∀ x, K⁻¹ ≤ r x) :
    ∃ x₀ : ℝ, ∀ x, |Y x| < L → x ∈ Icc (x₀ - 2 * K * L) (x₀ + 2 * K * L) := by
  have hmono : ∀ a b : ℝ, a ≤ b → b - a ≤ K * (Y b - Y a) := by
    intro a b hab
    have h1 : K⁻¹ * (b - a) ≤ Y b - Y a :=
      mul_sub_le_image_sub_of_le_deriv (fun x => (hY x).differentiableAt)
        (fun x => by rw [(hY x).deriv]; exact hr x) hab
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at h2
  by_cases h : ∃ x₀, |Y x₀| < L
  · obtain ⟨x₀, h0⟩ := h
    refine ⟨x₀, fun x hx => ?_⟩
    have h1 := abs_lt.1 h0
    have h2 := abs_lt.1 hx
    have hL : 0 < L := (abs_nonneg _).trans_lt h0
    have hKL : 0 < K * L := mul_pos hK hL
    rcases le_total x x₀ with hle | hle
    · have h3 := hmono x x₀ hle
      have h4 : K * (Y x₀ - Y x) ≤ K * (2 * L) := mul_le_mul_of_nonneg_left (by linarith only [h1.2, h2.1]) hK.le
      exact ⟨by linarith only [h3, h4], by linarith only [hle, hKL]⟩
    · have h3 := hmono x₀ x hle
      have h4 : K * (Y x - Y x₀) ≤ K * (2 * L) := mul_le_mul_of_nonneg_left (by linarith only [h1.1, h2.2]) hK.le
      exact ⟨by linarith only [hle, hKL], by linarith only [h3, h4]⟩
  · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩

private lemma ce_integrate {g k₁ k₂ : Phase → ℝ} {m : Vec3 → ℝ} {P x₀ R : ℝ} (hP : 0 ≤ P) (hm : Integrable m)
    (h1 : ∀ z : Phase, z.1 ∈ Icc (x₀ - R) (x₀ + R) → relDensity (g z) (k₁ z) ≤ 2 * relDensity (g z) (k₂ z) + P * m z.2)
    (h2 : ∀ z : Phase, z.1 ∉ Icc (x₀ - R) (x₀ + R) → relDensity (g z) (k₁ z) ≤ 2 * relDensity (g z) (k₂ z)) :
    relEnt g k₁ ≤ 2 * relEnt g k₂ + ENNReal.ofReal P * (ENNReal.ofReal (2 * R) * ∫⁻ v, ENNReal.ofReal (m v)) := by
  have hI : AEMeasurable ((Icc (x₀ - R) (x₀ + R)).indicator (fun _ => (1 : ℝ≥0∞))) (volume : Measure ℝ) :=
    (measurable_const.indicator measurableSet_Icc).aemeasurable
  have hM : AEMeasurable (fun v : Vec3 => ENNReal.ofReal (m v)) (volume : Measure Vec3) :=
    hm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmeas : AEMeasurable (fun z : ℝ × Vec3 => (Icc (x₀ - R) (x₀ + R)).indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
      ENNReal.ofReal (m z.2)) ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    (AEMeasurable.comp_fst hI).mul (AEMeasurable.comp_snd hM)
  have hprod : (∫⁻ z : ℝ × Vec3, (Icc (x₀ - R) (x₀ + R)).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (m z.2)
      ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) =
      ENNReal.ofReal (2 * R) * ∫⁻ v, ENNReal.ofReal (m v) := by
    have hlen : x₀ + R - (x₀ - R) = 2 * R := by ring
    refine (lintegral_prod_mul hI hM).trans ?_
    rw [lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc, hlen]
  have hpt : ∀ z : ℝ × Vec3, ENNReal.ofReal (relDensity (g z) (k₁ z)) ≤ 2 * ENNReal.ofReal (relDensity (g z) (k₂ z)) +
      ENNReal.ofReal P * ((Icc (x₀ - R) (x₀ + R)).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (m z.2)) := by
    intro z
    have h2' : ENNReal.ofReal (2 * relDensity (g z) (k₂ z)) = 2 * ENNReal.ofReal (relDensity (g z) (k₂ z)) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    by_cases hz : z.1 ∈ Icc (x₀ - R) (x₀ + R)
    · have hi : (Icc (x₀ - R) (x₀ + R)).indicator (fun _ => (1 : ℝ≥0∞)) z.1 = 1 := Set.indicator_of_mem hz _
      rw [hi, one_mul, ← ENNReal.ofReal_mul hP, ← h2']
      exact (ENNReal.ofReal_le_ofReal (h1 z hz)).trans ENNReal.ofReal_add_le
    · rw [← h2']
      exact (ENNReal.ofReal_le_ofReal (h2 z hz)).trans le_self_add
  rw [ce_relEnt, ce_relEnt, ← hprod]
  change (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (relDensity (g z) (k₁ z)) ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) ≤
    2 * (∫⁻ z : ℝ × Vec3, ENNReal.ofReal (relDensity (g z) (k₂ z)) ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) + _
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  refine (lintegral_add_right' _ (hmeas.const_mul (ENNReal.ofReal P))).trans ?_
  exact congrArg₂ (· + ·) (lintegral_const_mul' _ _ ENNReal.ofNat_ne_top) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

private lemma ce_final {E e J : ℝ} (hE : 0 ≤ E) {P S : ℝ} {I X R : ℝ≥0∞} (hI : I = ENNReal.ofReal J)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (h : P * (S * J) = E * e) (hX : X ≤ 2 * R + ENNReal.ofReal P * (ENNReal.ofReal S * I)) :
    X ≤ ENNReal.ofReal (2 + E) * (R + ENNReal.ofReal e) := by
  rw [hI, ← ENNReal.ofReal_mul hS, ← ENNReal.ofReal_mul hP, h, ENNReal.ofReal_mul hE] at hX
  have h1 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + E) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hE])
  have h2 : ENNReal.ofReal E ≤ ENNReal.ofReal (2 + E) := ENNReal.ofReal_le_ofReal (by linarith only [])
  rw [mul_add]
  refine hX.trans (add_le_add ?_ ?_)
  · gcongr
  · gcongr

private lemma ce_powers {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) (D K c J : ℝ) :
    D * ε ^ (2 * n) * (2 * (2 * K * (c / ε)) * J) = D * (4 * K * c * J) * ε ^ (2 * n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have h3 : ε * (c / ε) = c := mul_div_cancel₀ c hε.ne'
  rw [h1, h2, pow_succ ε (2 * k + 1)]
  calc D * (ε ^ (2 * k + 1) * ε) * (2 * (2 * K * (c / ε)) * J)
      = D * ε ^ (2 * k + 1) * (4 * K * (ε * (c / ε)) * J) := by ring
    _ = D * (4 * K * c * J) * ε ^ (2 * k + 1) := by
        rw [h3]
        ring

/-- For `K ≤ 0` both exponents are zero, and the two references are the same function. -/
private lemma ce_trivial {K : ℝ} (hK : ¬ 0 < K) {F G : Approx} (hτ : F.τ = G.τ) (hθ : F.θ = G.θ) {t : ℝ}
    (hF : ∀ y c, |F.ψ t y c| ≤ K) (hG : ∀ y c, |G.ψ t y c| ≤ K) (y : ℝ) (c : Vec3) : F.gas t y c = G.gas t y c := by
  have h1 : F.ψ t y c = 0 := abs_nonpos_iff.1 ((hF y c).trans (not_lt.1 hK))
  have h2 : G.ψ t y c = 0 := abs_nonpos_iff.1 ((hG y c).trans (not_lt.1 hK))
  rw [ce_gas hτ hθ, h1, h2, sub_zero, Real.exp_zero, mul_one]

/-- Two functions `M e^ψ` and `M e^{ψ'}` with the same fields, bounded exponents, and `|ψ - ψ'| ≤ K ε^n ⟨c⟩^q` on an interval of the length `C/ε`: the entropies
relative to them differ at most by a factor and by `C ε^{2n-1}`, in the units of the mean free path. -/
theorem compare_ent (K C₀ : ℝ) (q n : ℕ) (hn : 1 ≤ n) : ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F G : Approx) (Y : ℝ → ℝ),
    F.τ = G.τ → F.u = G.u → F.θ = G.θ → F.Rs = G.Rs → 0 < F.Rs → ∀ t : ℝ,
      (∀ y, K⁻¹ ≤ F.τ t y ∧ F.τ t y ≤ K) → (∀ y, |F.u t y| ≤ K) → (∀ y, K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ K) →
      Continuous (F.τ t) → Continuous (F.u t) → Continuous (F.θ t) →
      Measurable (fun z : ℝ × Vec3 => F.ψ₀ t z.1 z.2) → Measurable (fun z : ℝ × Vec3 => G.ψ₀ t z.1 z.2) →
      (∀ y c, |F.ψ t y c| ≤ K) → (∀ y c, |G.ψ t y c| ≤ K) → (∀ y c, |F.ψ₀ t y c - G.ψ₀ t y c| ≤ K * ε ^ n * ang c ^ q) →
      (∀ y, C₀ / ε ≤ |y| → ∀ c, F.ψ₀ t y c = G.ψ₀ t y c) → (∀ x, HasDerivAt Y (F.ρ t (Y x)) x) →
        ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
          relEnt g (fun z => F.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1)) ≤ ENNReal.ofReal C *
            (relEnt g (fun z => G.gas t (Y z.1) (z.2 - G.u t (Y z.1) • e1)) + ENNReal.ofReal (ε ^ (2 * n - 1))) := by
  by_cases hK : 0 < K
  · obtain ⟨m, hm, hdom⟩ := ce_dom K q hK
    have hD : 0 ≤ Real.exp (3 * K) * K ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    obtain ⟨J, hJ⟩ : ∃ J, J = (∫⁻ v, ENNReal.ofReal (m v)).toReal := ⟨_, rfl⟩
    have hJ0 : 0 ≤ J := by
      rw [hJ]
      exact ENNReal.toReal_nonneg
    have hJ' : (∫⁻ v, ENNReal.ofReal (m v)) = ENNReal.ofReal J := by
      rw [hJ]
      exact (ENNReal.ofReal_toReal hm.lintegral_lt_top.ne).symm
    have hE : 0 ≤ Real.exp (3 * K) * K ^ 2 * (4 * K * |C₀| * J) :=
      mul_nonneg hD (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hK.le) (abs_nonneg _)) hJ0)
    refine ⟨2 + Real.exp (3 * K) * K ^ 2 * (4 * K * |C₀| * J), by linarith only [hE], ?_⟩
    intro ε hε F G Y hτ hu hθ hRs _ t bτ bu bθ _ _ _ _ _ hF hG hd hfar hY g _ hg
    have hε0 : 0 < ε := hε.1
    have hρ : ∀ y, K⁻¹ ≤ F.ρ t y ∧ F.ρ t y ≤ K := by
      intro y
      have h0 : 0 < F.τ t y := (inv_pos.2 hK).trans_le (bτ y).1
      exact ⟨inv_anti₀ h0 (bτ y).2, inv_le_of_inv_le₀ hK (bτ y).1⟩
    have hw : ∀ (y : ℝ) (v : Vec3), 0 < G.maxw t y (v - F.u t y • e1) ∧
        ang (v - F.u t y • e1) ^ (2 * q) * G.maxw t y (v - F.u t y • e1) ≤ m v := by
      intro y v
      rw [← ce_maxw hτ hθ]
      exact hdom _ _ _ (hρ y).1 (hρ y).2 (bu y) (bθ y).1 (bθ y).2 v
    obtain ⟨x₀, hx₀⟩ := ce_interval (L := |C₀| / ε) hK hY (fun x => (hρ _).1)
    have hS : 0 ≤ 2 * (2 * K * (|C₀| / ε)) :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two hK.le) (div_nonneg (abs_nonneg _) hε0.le))
    have hP : 0 ≤ Real.exp (3 * K) * K ^ 2 * ε ^ (2 * n) := mul_nonneg hD (pow_nonneg hε0.le _)
    rw [← hu]
    refine ce_final hE hJ' hP hS (ce_powers hε0 hn _ K |C₀| J) (ce_integrate (x₀ := x₀) hP hm ?_ ?_)
    · intro z _
      exact ce_local hK.le hτ hθ hRs (hw (Y z.1) z.2).1 (hw (Y z.1) z.2).2 (hF _ _) (hG _ _) (hd _ _) (hg z)
    · intro z hz
      have h1 : C₀ / ε ≤ |Y z.1| := by
        have h2 : |C₀| / ε ≤ |Y z.1| := not_lt.1 fun h => hz (hx₀ z.1 h)
        exact (div_le_div_of_nonneg_right (le_abs_self C₀) hε0.le).trans h2
      have h3 : F.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1) = G.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1) := by
        rw [ce_gas hτ hθ]
        unfold Approx.ψ
        rw [hRs, hfar _ h1, sub_self, Real.exp_zero, mul_one]
      have h4 : 0 ≤ relDensity (g z) (G.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1)) :=
        ce_nonneg (hg z) (mul_pos (hw (Y z.1) z.2).1 (Real.exp_pos _))
      change relDensity (g z) (F.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1)) ≤
        2 * relDensity (g z) (G.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1))
      rw [h3]
      linarith only [h4]
  · refine ⟨1, le_rfl, ?_⟩
    intro ε _ F G Y hτ hu hθ _ _ t _ _ _ _ _ _ _ _ hF hG _ _ _ g _ _
    have h1 : (fun z : Phase => F.gas t (Y z.1) (z.2 - F.u t (Y z.1) • e1)) =
        fun z : Phase => G.gas t (Y z.1) (z.2 - G.u t (Y z.1) • e1) := by
      funext z
      rw [ce_trivial hK hτ hθ hF hG, hu]
    rw [h1, ENNReal.ofReal_one, one_mul]
    exact le_self_add

end HilbertExpansion
