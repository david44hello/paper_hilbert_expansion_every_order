-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalAux

public import HilbertExpansion.Steps.LocalDualSol

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.2: the dual function
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The solution of the dual equation -/

/-- `dual_sol_gen` for the parameters of the local family. -/
private lemma ld_sol (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (l : ℕ) (hl : 4 ≤ l) :
    ∃ K ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ → ∀ F : Vec3 → ℝ, Measurable F → (∀ v, |F v| ≤ ang v ^ l) →
      ∃ φ : Vec3 → ℝ, Measurable φ ∧ (∀ v, |φ v| ≤ K * ang v ^ (l - 1)) ∧
        (∃ α β₀ β₁ β₂ γ : ℝ, ∀ v : Vec3, linL (maxwellian a V ϑ) φ v = F v - (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2)) ∧
        (∫ v, ang v * (maxwellian a V ϑ v * φ v ^ 2)) ≤ K * ∫ v, maxwellian a V ϑ v * (F v ^ 2 / ang v) := by
  obtain ⟨K, hK, h⟩ := NearDual.dual_sol_gen H hCb (l - 1) (by omega)
  refine ⟨K, hK, fun a V ϑ hp F hF hFb => h a V ϑ ⟨hp.a_lo, hp.a_hi, hp.V_le, hp.t_lo, hp.t_hi⟩ F hF ?_⟩
  rw [show l - 1 + 1 = l by omega]
  exact hFb

/-! ### Powers of the bracket against the Maxwellian -/

private lemma ld_ang_pos (v : Vec3) : 0 < ang v := by
  first
  | exact lt_of_lt_of_le one_pos (lb_one_le_ang v)

private lemma ld_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
  | rw [lb_ang_eq]
    exact Real.sq_sqrt (by positivity)

private lemma ld_exp_bd (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ A ≥ (1 : ℝ), ∀ v : Vec3, ang v ^ k * Real.exp (-(s * ‖v‖ ^ 2)) ≤ A := by
  first
  | have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    refine ⟨max 1 ((k.factorial : ℝ) * (s ^ k)⁻¹ * Real.exp s), le_max_left _ _, fun v => le_trans ?_ (le_max_right _ _)⟩
    have h1 := lb_one_le_ang v
    have h2 : ang v ^ k ≤ (ang v ^ 2) ^ k :=
      pow_le_pow_left₀ (lb_ang_nonneg v) (by nlinarith only [h1]) k
    have h3 := Real.pow_div_factorial_le_exp (s * ang v ^ 2) (by positivity) k
    have hsk : 0 < s ^ k := pow_pos hs k
    rw [div_le_iff₀ hk, mul_pow] at h3
    have h4 : (ang v ^ 2) ^ k ≤ (k.factorial : ℝ) * (s ^ k)⁻¹ * Real.exp (s * ang v ^ 2) := by
      calc (ang v ^ 2) ^ k = (s ^ k)⁻¹ * (s ^ k * (ang v ^ 2) ^ k) := (inv_mul_cancel_left₀ hsk.ne' _).symm
        _ ≤ (s ^ k)⁻¹ * (Real.exp (s * ang v ^ 2) * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hsk.le)
        _ = (k.factorial : ℝ) * (s ^ k)⁻¹ * Real.exp (s * ang v ^ 2) := by ring1
    have h5 : Real.exp (s * ang v ^ 2) * Real.exp (-(s * ‖v‖ ^ 2)) = Real.exp s := by
      rw [← Real.exp_add, ld_ang_sq]
      congr 1
      ring1
    calc ang v ^ k * Real.exp (-(s * ‖v‖ ^ 2))
        ≤ (k.factorial : ℝ) * (s ^ k)⁻¹ * Real.exp (s * ang v ^ 2) * Real.exp (-(s * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (h2.trans h4) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * (s ^ k)⁻¹ * (Real.exp (s * ang v ^ 2) * Real.exp (-(s * ‖v‖ ^ 2))) := by ring1
      _ = (k.factorial : ℝ) * (s ^ k)⁻¹ * Real.exp s := by rw [h5]

/-- A power of the bracket and a Maxwellian of the box are below one fixed Maxwellian. -/
private lemma ld_dom {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ → ∀ v : Vec3,
      ang v ^ k * maxwellian a V ϑ v ≤ A * maxwellian 1 0 (4 * Cb) v := by
  first
  | have hC0 : 0 < Cb := lt_of_lt_of_le one_pos hCb
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (8 * Cb)⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 < r := by
      rw [hr]
      positivity
    have hrC : r * Cb = 1 / 8 := by
      rw [hr, inv_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * Real.pi * (4 * Cb)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      exact Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨L, hL1, hL⟩ := lb_max hCb
    obtain ⟨A, hA1, hA⟩ := ld_exp_bd k hr0
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
    refine ⟨max 1 (L * Real.exp (Cb / 2) * A / c), le_max_left _ _, fun a V ϑ hp v => ?_⟩
    have hϑ0 : 0 < ϑ := lt_of_lt_of_le (inv_pos.2 hC0) hp.t_lo
    have hp0 : a * (2 * Real.pi * ϑ) ^ (-(3 : ℝ) / 2) ≤ L := by
      have h := ((hL a V ϑ hp).2 V).2.1
      rw [lb_max_eq, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
      exact h
    have hn : ‖v‖ ^ 2 ≤ 2 * ‖v - V‖ ^ 2 + 2 * Cb ^ 2 := by
      have h1 : ‖v‖ ≤ ‖v - V‖ + ‖V‖ := by
        have h := norm_add_le (v - V) V
        rwa [sub_add_cancel] at h
      have h2 : ‖v‖ ≤ ‖v - V‖ + Cb := h1.trans (by linarith only [hp.V_le])
      have h3 : ‖v‖ ^ 2 ≤ (‖v - V‖ + Cb) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith only [h3, sq_nonneg (‖v - V‖ - Cb)]
    have he : -(‖v - V‖ ^ 2) / (2 * ϑ) ≤ Cb / 2 + (-(r * ‖v‖ ^ 2) + -(r * ‖v‖ ^ 2)) := by
      have h1 : ‖v - V‖ ^ 2 / (2 * Cb) ≤ ‖v - V‖ ^ 2 / (2 * ϑ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hp.t_hi])
      have h2 : ‖v - V‖ ^ 2 / (2 * Cb) = 4 * r * ‖v - V‖ ^ 2 := by
        rw [div_eq_iff (by positivity)]
        linear_combination (-(8 * ‖v - V‖ ^ 2)) * hrC
      have h3 := mul_le_mul_of_nonneg_left hn hr0.le
      have h4 : r * Cb ^ 2 = Cb / 8 := by linear_combination Cb * hrC
      rw [neg_div]
      nlinarith only [h1, h2, h3, h4]
    have hX : Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) ≤
        Real.exp (Cb / 2) * (Real.exp (-(r * ‖v‖ ^ 2)) * Real.exp (-(r * ‖v‖ ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 he
    have hm : maxwellian 1 0 (4 * Cb) v = c * Real.exp (-(r * ‖v‖ ^ 2)) := by
      have h1 : -(‖v‖ ^ 2) / (2 * (4 * Cb)) = -(r * ‖v‖ ^ 2) := by
        rw [hr, show (2 : ℝ) * (4 * Cb) = 8 * Cb by ring1, neg_div, div_eq_inv_mul]
      rw [lb_max_eq, sub_zero, one_mul, ← hc, h1]
    have hAv := hA v
    obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = Real.exp (-(r * ‖v‖ ^ 2)) := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      rw [hXd]
      exact Real.exp_pos _
    rw [← hXd] at hX hAv hm
    have hE0 := Real.exp_pos (Cb / 2)
    have h5 : a * (2 * Real.pi * ϑ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) ≤ L * (Real.exp (Cb / 2) * (X * X)) :=
      mul_le_mul hp0 hX (Real.exp_pos _).le hL0.le
    rw [hm, lb_max_eq]
    calc ang v ^ k * (a * (2 * Real.pi * ϑ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)))
        ≤ ang v ^ k * (L * (Real.exp (Cb / 2) * (X * X))) :=
          mul_le_mul_of_nonneg_left h5 (pow_nonneg (lb_ang_nonneg v) k)
      _ = L * Real.exp (Cb / 2) * X * (ang v ^ k * X) := by ring1
      _ ≤ L * Real.exp (Cb / 2) * X * A := mul_le_mul_of_nonneg_left hAv (by positivity)
      _ = L * Real.exp (Cb / 2) * A / c * (c * X) := by
          rw [div_mul_eq_mul_div, eq_div_iff hc0.ne']
          ring1
      _ ≤ max 1 (L * Real.exp (Cb / 2) * A / c) * (c * X) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma ld_mom {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ →
      Integrable (fun v => ang v ^ k * maxwellian a V ϑ v) ∧ (∫ v, ang v ^ k * maxwellian a V ϑ v) ≤ A := by
  first
  | obtain ⟨A, hA1, hA⟩ := ld_dom hCb k
    obtain ⟨L, _, hL⟩ := lb_max hCb
    have hθ : 0 < 4 * Cb := by linarith only [hCb]
    refine ⟨A, hA1, fun a V ϑ hp => ?_⟩
    have hd : Integrable (fun v => A * maxwellian 1 0 (4 * Cb) v) := (gauss_int hθ).const_mul A
    have h0 : ∀ v, 0 ≤ ang v ^ k * maxwellian a V ϑ v :=
      fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) ((hL a V ϑ hp).2 v).1.le
    have hi : Integrable (fun v => ang v ^ k * maxwellian a V ϑ v) := by
      refine hd.mono' ((lb_ang_meas.pow_const k).mul (hL a V ϑ hp).1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (h0 v)]
      exact hA a V ϑ hp v
    refine ⟨hi, ?_⟩
    calc (∫ v, ang v ^ k * maxwellian a V ϑ v) ≤ ∫ v, A * maxwellian 1 0 (4 * Cb) v :=
          integral_mono hi hd (fun v => hA a V ϑ hp v)
      _ = A * ∫ v, maxwellian 1 0 (4 * Cb) v := integral_const_mul _ _
      _ = A := by rw [gauss_mass hθ, mul_one]

private lemma ld_real_bd {μ : Measure Vec3} {f : Vec3 → ℝ} {B : ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (hB : 0 ≤ B)
    (h : (∫⁻ v, ENNReal.ofReal (f v) ∂μ) ≤ ENNReal.ofReal B) : Integrable f μ ∧ (∫ v, f v ∂μ) ≤ B := by
  first
  | have h0' : 0 ≤ᵐ[μ] f := ae_of_all _ h0
    refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal h0']
      exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae h0' hf.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hB h

/-! ### The kernel of the linearized operator -/

private lemma ld_norm_sub (v w : Vec3) : ‖v - w‖ ≤ 2 * (ang v * ang w) := by
  first
  | have h1 := mul_nonneg (lb_ang_nonneg v) (sub_nonneg.2 (lb_one_le_ang w))
    have h2 := mul_nonneg (lb_ang_nonneg w) (sub_nonneg.2 (lb_one_le_ang v))
    have h3 := norm_sub_le v w
    have h4 := lb_norm_le v
    have h5 := lb_norm_le w
    nlinarith only [h1, h2, h3, h4, h5]

private lemma ld_cd (φ : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) :
    collDiff φ v w σ.1 = φ (vPost v w σ.1) + φ (wPost v w σ.1) - φ v - φ w := by
  first
  | rfl
  | (unfold collDiff; ring1)

private lemma ld_cd_swap (φ : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) : collDiff φ w v σ.1 = collDiff φ v w σ.1 := by
  first
  | have h1 : vPost w v σ.1 = vPost v w σ.1 := by
      unfold vPost
      rw [add_comm w v, norm_sub_rev w v]
    have h2 : wPost w v σ.1 = wPost v w σ.1 := by
      unfold wPost
      rw [add_comm w v, norm_sub_rev w v]
    rw [ld_cd, ld_cd, h1, h2]
    ring1
  | have h1 : vPost w v σ.1 = vPost v w σ.1 := by
      simp only [vPost, add_comm, norm_sub_rev]
      done
    have h2 : wPost w v σ.1 = wPost v w σ.1 := by
      simp only [wPost, add_comm, norm_sub_rev]
      done
    rw [ld_cd, ld_cd, h1, h2]
    ring1

private lemma ld_cd_bd {φ : Vec3 → ℝ} {v w : Vec3} {σ : Sphere2} {Z : ℝ} (h1 : |φ (vPost v w σ.1)| ≤ Z)
    (h2 : |φ (wPost v w σ.1)| ≤ Z) (h3 : |φ v| ≤ Z) (h4 : |φ w| ≤ Z) : |collDiff φ v w σ.1| ≤ 4 * Z := by
  first
  | rw [ld_cd, abs_le]
    rw [abs_le] at h1 h2 h3 h4
    constructor
    · linarith only [h1.1, h2.1, h3.2, h4.2]
    · linarith only [h1.2, h2.2, h3.1, h4.1]

private lemma ld_sum_pow (m : ℕ) (v w : Vec3) : (ang v + ang w) ^ m ≤ 2 ^ m * ang v ^ m * ang w ^ m := by
  first
  | have h1 := mul_nonneg (lb_ang_nonneg v) (sub_nonneg.2 (lb_one_le_ang w))
    have h2 := mul_nonneg (lb_ang_nonneg w) (sub_nonneg.2 (lb_one_le_ang v))
    have h3 : ang v + ang w ≤ 2 * (ang v * ang w) := by nlinarith only [h1, h2]
    calc (ang v + ang w) ^ m ≤ (2 * (ang v * ang w)) ^ m :=
          pow_le_pow_left₀ (add_nonneg (lb_ang_nonneg v) (lb_ang_nonneg w)) h3 m
      _ = 2 ^ m * ang v ^ m * ang w ^ m := by
          rw [mul_pow, mul_pow]
          ring1

/-- The difference over a collision for a function with polynomial growth. -/
private lemma ld_cd_gr {z : Vec3 → ℝ} {K : ℝ} {m : ℕ} (hK : 0 ≤ K) (hz : ∀ x, |z x| ≤ K * ang x ^ m) (v w : Vec3) (σ : Sphere2) :
    |collDiff z v w σ.1| ≤ 4 * K * 2 ^ m * ang v ^ m * ang w ^ m := by
  first
  | have key : ∀ x, ang x ≤ ang v + ang w → |z x| ≤ K * (2 ^ m * ang v ^ m * ang w ^ m) := fun x hx =>
      (hz x).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (lb_ang_nonneg x) hx m).trans (ld_sum_pow m v w)) hK)
    have h := ld_cd_bd (key _ (ErrAux.ang_vPost_le v w σ)) (key _ (ErrAux.ang_wPost_le v w σ))
      (key v (le_add_of_nonneg_right (lb_ang_nonneg w))) (key w (le_add_of_nonneg_left (lb_ang_nonneg v)))
    calc |collDiff z v w σ.1| ≤ 4 * (K * (2 ^ m * ang v ^ m * ang w ^ m)) := h
      _ = 4 * K * 2 ^ m * ang v ^ m * ang w ^ m := by ring1

/-- The integrand of `𝓛_M k (v)`. -/
private noncomputable def ldK (M k : Vec3 → ℝ) (v : Vec3) (p : Vec3 × Sphere2) : ℝ :=
  ‖v - p.1‖ * M p.1 * collDiff k v p.1 p.2.1

private lemma ld_ker_meas {M k : Vec3 → ℝ} (hM : Measurable M) (hk : Measurable k) :
    Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * M q.1.2 * collDiff k q.1.1 q.1.2 q.2.1 := by
  first
  | have h1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => q.1.1 := measurable_fst.comp measurable_fst
    have h2 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => q.1.2 := measurable_snd.comp measurable_fst
    have h3 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ := (h1.sub h2).norm
    have h4 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => M q.1.2 := hM.comp h2
    exact (h3.mul h4).mul (ErrAux.measurable_collDiff hk)

private lemma ld_cd_meas1 {k : Vec3 → ℝ} (hk : Measurable k) (v : Vec3) :
    Measurable fun p : Vec3 × Sphere2 => collDiff k v p.1 p.2.1 := by
  have h1 : Measurable fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1 := by unfold vPost; fun_prop
  have h2 : Measurable fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1 := by unfold wPost; fun_prop
  have h3 : Measurable fun p : Vec3 × Sphere2 => k p.1 := hk.comp measurable_fst
  simp only [ld_cd]
  exact (((hk.comp h1).add (hk.comp h2)).sub measurable_const).sub h3

private lemma ld_ker_meas1 {M k : Vec3 → ℝ} (hM : Measurable M) (hk : Measurable k) (v : Vec3) : Measurable (ldK M k v) := by
  have h1 : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖ := (measurable_const.sub measurable_fst).norm
  have h2 : Measurable fun p : Vec3 × Sphere2 => M p.1 := hM.comp measurable_fst
  exact (h1.mul h2).mul (ld_cd_meas1 hk v)

private lemma ld_linL_eq {M k : Vec3 → ℝ} {v : Vec3} (h : Integrable (ldK M k v) ((volume : Measure Vec3).prod sphereProb)) :
    linL M k v = -∫ p, ldK M k v p ∂((volume : Measure Vec3).prod sphereProb) := by
  first
  | have h1 := integral_prod _ h
    have h2 : linL M k v = -∫ w : Vec3, ∫ σ : Sphere2, ldK M k v (w, σ) ∂sphereProb := rfl
    rw [h2, h1]

private lemma ld_ker {M k : Vec3 → ℝ} {v : Vec3} {X : ℝ} {j : ℕ} (hM : Measurable M) (hM0 : ∀ w, 0 ≤ M w) (hk : Measurable k)
    (hX : 0 ≤ X) (hi : Integrable fun w => ang w ^ (j + 1) * M w)
    (hb : ∀ (w : Vec3) (σ : Sphere2), |collDiff k v w σ.1| ≤ X * ang w ^ j) :
    Integrable (ldK M k v) ((volume : Measure Vec3).prod sphereProb) ∧
      |linL M k v| ≤ 2 * X * ang v * ∫ w, ang w ^ (j + 1) * M w := by
  first
  | have hg : Integrable (fun p : Vec3 × Sphere2 => 2 * X * ang v * (ang p.1 ^ (j + 1) * M p.1))
        ((volume : Measure Vec3).prod sphereProb) := (hi.comp_fst sphereProb).const_mul (2 * X * ang v)
    have hle : ∀ p : Vec3 × Sphere2, ‖ldK M k v p‖ ≤ 2 * X * ang v * (ang p.1 ^ (j + 1) * M p.1) := by
      intro p
      have h1 := ld_norm_sub v p.1
      have h2 := hb p.1 p.2
      have h3 := hM0 p.1
      have h4 := lb_ang_nonneg v
      have h5 := lb_ang_nonneg p.1
      have h6 : ‖ldK M k v p‖ = ‖v - p.1‖ * M p.1 * |collDiff k v p.1 p.2.1| := by
        rw [Real.norm_eq_abs, ldK, abs_mul, abs_mul, abs_norm, abs_of_nonneg h3]
      rw [h6]
      calc ‖v - p.1‖ * M p.1 * |collDiff k v p.1 p.2.1| ≤ 2 * (ang v * ang p.1) * M p.1 * (X * ang p.1 ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (abs_nonneg _) (by positivity)
        _ = 2 * X * ang v * (ang p.1 ^ (j + 1) * M p.1) := by ring1
    have hint : Integrable (ldK M k v) ((volume : Measure Vec3).prod sphereProb) :=
      hg.mono' (ld_ker_meas1 hM hk v).aestronglyMeasurable (ae_of_all _ hle)
    refine ⟨hint, ?_⟩
    have h7 : (∫ p : Vec3 × Sphere2, 2 * X * ang v * (ang p.1 ^ (j + 1) * M p.1) ∂((volume : Measure Vec3).prod sphereProb)) =
        sphereProb.real univ • ∫ w : Vec3, 2 * X * ang v * (ang w ^ (j + 1) * M w) :=
      integral_fun_fst (fun w : Vec3 => 2 * X * ang v * (ang w ^ (j + 1) * M w))
    rw [probReal_univ, one_smul] at h7
    have h8 := h7.trans (integral_const_mul (2 * X * ang v) (fun w : Vec3 => ang w ^ (j + 1) * M w))
    rw [ld_linL_eq hint, abs_neg, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hg (ae_of_all _ hle)).trans (le_of_eq h8)

private lemma ld_lin_add {M φ f g : Vec3 → ℝ} {v : Vec3} (hφ : ∀ x, φ x = f x + g x)
    (hf : Integrable (ldK M f v) ((volume : Measure Vec3).prod sphereProb))
    (hg : Integrable (ldK M g v) ((volume : Measure Vec3).prod sphereProb)) : linL M φ v = linL M f v + linL M g v := by
  first
  | have h1 : ∀ p, ldK M φ v p = ldK M f v p + ldK M g v p := by
      intro p
      unfold ldK
      rw [ld_cd φ, ld_cd f, ld_cd g, hφ v, hφ p.1, hφ (vPost v p.1 p.2.1), hφ (wPost v p.1 p.2.1)]
      ring1
    have h2 : Integrable (ldK M φ v) ((volume : Measure Vec3).prod sphereProb) :=
      (hf.add hg).congr (ae_of_all _ fun p => (h1 p).symm)
    have h3 : (∫ p, ldK M φ v p ∂((volume : Measure Vec3).prod sphereProb)) =
        ∫ p, (ldK M f v p + ldK M g v p) ∂((volume : Measure Vec3).prod sphereProb) := integral_congr_ae (ae_of_all _ h1)
    rw [ld_linL_eq h2, ld_linL_eq hf, ld_linL_eq hg, h3, integral_add hf hg]
    ring1

private lemma ld_lin_meas {M k : Vec3 → ℝ} (hM : Measurable M) (hk : Measurable k) : Measurable (linL M k) := by
  first
  | have h1 := (ld_ker_meas hM hk).stronglyMeasurable
    have h2 : StronglyMeasurable (fun q : Vec3 × Vec3 =>
        ∫ σ : Sphere2, ‖q.1 - q.2‖ * M q.2 * collDiff k q.1 q.2 σ.1 ∂sphereProb) := h1.integral_prod_right'
    have h3 : StronglyMeasurable (fun v : Vec3 =>
        ∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * M w * collDiff k v w σ.1 ∂sphereProb) := h2.integral_prod_right'
    exact h3.measurable.neg

/-! ### Slow particles collide with the outside only through fast ones -/

private lemma ld_far {Ct R r : ℝ} {U v x w : Vec3} (hCt : 1 ≤ Ct) (hR : 1 ≤ R) (hU : ‖U‖ ≤ Ct) (hr : Ct⁻¹ ≤ r)
    (hv : ‖v - U‖ < 1 / 2 * R * r) (hx : ang x ≤ ang v + ang w) (hxo : R * r < ‖x - U‖) :
    R ≤ 2 * Ct * (2 + 2 * Ct) * ang w := by
  first
  | have hC0 : 0 < Ct := by linarith only [hCt]
    have h1 := lb_ang_le v
    have h2 := lb_norm_le x
    have h3 : ‖v‖ ≤ ‖v - U‖ + ‖U‖ := by
      have h := norm_add_le (v - U) U
      rwa [sub_add_cancel] at h
    have h4 := norm_sub_le x U
    have h5 := lb_one_le_ang w
    have h6 : 1 ≤ r * Ct := by
      have h := mul_le_mul_of_nonneg_right hr hC0.le
      rwa [inv_mul_cancel₀ hC0.ne'] at h
    have h7 := mul_nonneg hC0.le (sub_nonneg.2 h5)
    have h8 : 1 / 2 * R * r ≤ (2 + 2 * Ct) * ang w := by nlinarith only [h1, h2, h3, h4, h5, h7, hU, hv, hx, hxo]
    have h9 : R ≤ R * (r * Ct) := le_mul_of_one_le_right (by linarith only [hR]) h6
    have h10 := mul_le_mul_of_nonneg_left h8 hC0.le
    nlinarith only [h9, h10]

private lemma ld_farv {Ct R r : ℝ} {U v : Vec3} (hCt : 1 ≤ Ct) (hR : 1 ≤ R) (hU : ‖U‖ ≤ Ct) (hr : Ct⁻¹ ≤ r)
    (hv : 1 / 2 * R * r ≤ ‖v - U‖) : R ≤ 2 * Ct * (2 + 2 * Ct) * ang v := by
  first
  | have hC0 : 0 < Ct := by linarith only [hCt]
    have h2 := lb_norm_le v
    have h4 := norm_sub_le v U
    have h5 := lb_one_le_ang v
    have h6 : 1 ≤ r * Ct := by
      have h := mul_le_mul_of_nonneg_right hr hC0.le
      rwa [inv_mul_cancel₀ hC0.ne'] at h
    have h7 := mul_nonneg hC0.le (sub_nonneg.2 h5)
    have h8 : 1 / 2 * R * r ≤ (2 + 2 * Ct) * ang v := by nlinarith only [h2, h4, h5, h7, hU, hv, hC0]
    have h9 : R ≤ R * (r * Ct) := le_mul_of_one_le_right (by linarith only [hR]) h6
    have h10 := mul_le_mul_of_nonneg_left h8 hC0.le
    nlinarith only [h9, h10]

private lemma ld_rn {R x : ℝ} (n : ℕ) (hR : 1 ≤ R) (hx : R ≤ x) : 1 ≤ x ^ n * (R ^ n)⁻¹ := by
  first
  | have hR0 : 0 < R := by linarith only [hR]
    have hRn : 0 < R ^ n := pow_pos hR0 n
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR0.le hx n) (inv_nonneg.2 hRn.le)
    rwa [mul_inv_cancel₀ hRn.ne'] at h

/-- The operator for a function with polynomial growth; the second bound is for a function that is zero in the ball. -/
private lemma ld_out {Cb Ct : ℝ} (hCb : 1 ≤ Cb) (hCt : 1 ≤ Ct) (m n : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ → ∀ (K : ℝ) (z : Vec3 → ℝ), 0 ≤ K → Measurable z →
      (∀ x, |z x| ≤ K * ang x ^ m) → ∀ v : Vec3,
        Integrable (ldK (maxwellian a V ϑ) z v) ((volume : Measure Vec3).prod sphereProb) ∧
        |linL (maxwellian a V ϑ) z v| ≤ A * K * ang v ^ (m + 1) ∧
        ∀ (R r : ℝ) (U : Vec3), 1 ≤ R → ‖U‖ ≤ Ct → Ct⁻¹ ≤ r → ‖v - U‖ < 1 / 2 * R * r →
          (∀ x ∈ Metric.closedBall U (R * r), z x = 0) →
            |linL (maxwellian a V ϑ) z v| ≤ A * K * (R ^ n)⁻¹ * ang v ^ (m + 1) := by
  first
  | obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * Ct * (2 + 2 * Ct) := ⟨_, rfl⟩
    have hC0 : 0 < Ct := by linarith only [hCt]
    have hD0 : 0 < D := by
      rw [hD]
      positivity
    obtain ⟨A1, hA11, hA1⟩ := ld_mom hCb (m + 1)
    obtain ⟨A2, hA21, hA2⟩ := ld_mom hCb (m + n + 1)
    obtain ⟨L, _, hL⟩ := lb_max hCb
    have hA10 : 0 < A1 := by linarith only [hA11]
    have hA20 : 0 < A2 := by linarith only [hA21]
    obtain ⟨B1, hB1⟩ : ∃ x : ℝ, x = 8 * 2 ^ m * A1 := ⟨_, rfl⟩
    obtain ⟨B2, hB2⟩ : ∃ x : ℝ, x = 8 * 2 ^ m * D ^ n * A2 := ⟨_, rfl⟩
    have hB10 : 0 ≤ B1 := by
      rw [hB1]
      positivity
    have hB20 : 0 ≤ B2 := by
      rw [hB2]
      positivity
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hB11 : 1 ≤ B1 := by
      rw [hB1]
      nlinarith only [mul_nonneg (sub_nonneg.2 h2m) (sub_nonneg.2 hA11), h2m, hA11]
    refine ⟨B1 + B2, by linarith only [hB11, hB20], fun a V ϑ hp K z hK hz hzb v => ?_⟩
    have hMm := (hL a V ϑ hp).1
    have hM0 : ∀ w, 0 ≤ maxwellian a V ϑ w := fun w => ((hL a V ϑ hp).2 w).1.le
    have hav := ld_ang_pos v
    have hX0 : 0 ≤ 4 * K * 2 ^ m * ang v ^ m := by positivity
    obtain ⟨hi1, hI1⟩ := hA1 a V ϑ hp
    obtain ⟨hi2, hI2⟩ := hA2 a V ϑ hp
    obtain ⟨hint, hb1⟩ := ld_ker hMm hM0 hz hX0 hi1 (fun w σ => ld_cd_gr hK hzb v w σ)
    refine ⟨hint, ?_, ?_⟩
    · have hY : 0 ≤ K * ang v ^ (m + 1) := by positivity
      calc |linL (maxwellian a V ϑ) z v|
          ≤ 2 * (4 * K * 2 ^ m * ang v ^ m) * ang v * ∫ w, ang w ^ (m + 1) * maxwellian a V ϑ w := hb1
        _ ≤ 2 * (4 * K * 2 ^ m * ang v ^ m) * ang v * A1 := mul_le_mul_of_nonneg_left hI1 (by positivity)
        _ = B1 * (K * ang v ^ (m + 1)) := by
            rw [hB1]
            ring1
        _ ≤ (B1 + B2) * (K * ang v ^ (m + 1)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB20) hY
        _ = (B1 + B2) * K * ang v ^ (m + 1) := by ring1
    · intro R r U hR hU hr hv hball
      have hR0 : 0 < R := by linarith only [hR]
      have hRn : 0 ≤ (R ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg hR0.le n)
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (R ^ n)⁻¹ := ⟨_, rfl⟩
      rw [← hρ] at hRn
      rw [← hρ]
      have hX1 : 0 ≤ 4 * K * 2 ^ m * ang v ^ m * D ^ n * ρ := by positivity
      have hcd : ∀ (w : Vec3) (σ : Sphere2),
          |collDiff z v w σ.1| ≤ 4 * K * 2 ^ m * ang v ^ m * D ^ n * ρ * ang w ^ (m + n) := by
        intro w σ
        have haw := ld_ang_pos w
        by_cases h : R ≤ D * ang w
        · have h1 := ld_rn n hR h
          rw [← hρ] at h1
          calc |collDiff z v w σ.1| ≤ 4 * K * 2 ^ m * ang v ^ m * ang w ^ m := ld_cd_gr hK hzb v w σ
            _ = 4 * K * 2 ^ m * ang v ^ m * ang w ^ m * 1 := (mul_one _).symm
            _ ≤ 4 * K * 2 ^ m * ang v ^ m * ang w ^ m * ((D * ang w) ^ n * ρ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * K * 2 ^ m * ang v ^ m * D ^ n * ρ * ang w ^ (m + n) := by
                rw [mul_pow, pow_add]
                ring1
        · have hz0 : ∀ x, ang x ≤ ang v + ang w → |z x| ≤ 0 := by
            intro x hx
            have hxin : ‖x - U‖ ≤ R * r := by
              refine not_lt.1 fun hxo => h ?_
              rw [hD]
              exact ld_far hCt hR hU hr hv hx hxo
            rw [hball x (mem_closedBall_iff_norm.2 hxin), abs_zero]
          have h1 := ld_cd_bd (hz0 _ (ErrAux.ang_vPost_le v w σ)) (hz0 _ (ErrAux.ang_wPost_le v w σ))
            (hz0 v (le_add_of_nonneg_right haw.le)) (hz0 w (le_add_of_nonneg_left hav.le))
          rw [mul_zero] at h1
          exact h1.trans (by positivity)
      have hb2 := (ld_ker hMm hM0 hz hX1 hi2 hcd).2
      have hY : 0 ≤ K * ρ * ang v ^ (m + 1) := by positivity
      calc |linL (maxwellian a V ϑ) z v|
          ≤ 2 * (4 * K * 2 ^ m * ang v ^ m * D ^ n * ρ) * ang v * ∫ w, ang w ^ (m + n + 1) * maxwellian a V ϑ w := hb2
        _ ≤ 2 * (4 * K * 2 ^ m * ang v ^ m * D ^ n * ρ) * ang v * A2 := mul_le_mul_of_nonneg_left hI2 (by positivity)
        _ = B2 * (K * ρ * ang v ^ (m + 1)) := by
            rw [hB2]
            ring1
        _ ≤ (B1 + B2) * (K * ρ * ang v ^ (m + 1)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB10) hY
        _ = (B1 + B2) * K * ρ * ang v ^ (m + 1) := by ring1

/-! ### The gas `F_b` and the difference `G` -/

private lemma ld_F (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) (hψ : |P.ψ v| ≤ 1) (hM : 0 < maxwellian a V ϑ v) :
    P.locGas a V ϑ v ≤ 3 * maxwellian a V ϑ v ∧ maxwellian a V ϑ v ≤ 3 * P.locGas a V ϑ v := by
  first
  | have he : P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := rfl
    have h1 := abs_le.1 hψ
    have h2 : Real.exp (P.ψ v) ≤ 3 := (Real.exp_le_exp.2 h1.2).trans Real.exp_one_lt_three.le
    have h3 : 1 ≤ 3 * Real.exp (P.ψ v) := by
      have h4 : (1 : ℝ) ≤ Real.exp (1 + P.ψ v) := Real.one_le_exp (by linarith only [h1.1])
      rw [Real.exp_add] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le)
    have h5 := mul_le_mul_of_nonneg_left h2 hM.le
    have h6 := mul_le_mul_of_nonneg_left h3 hM.le
    rw [he]
    constructor
    · linarith only [h5]
    · linarith only [h6]

private lemma ld_Fmom {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ), Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1) → LbPar Cb a V ϑ →
      Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) ∧ (∫ v, ang v ^ k * P.locGas a V ϑ v) ≤ A := by
  first
  | obtain ⟨A, hA1, hA⟩ := ld_mom hCb k
    obtain ⟨L, _, hL⟩ := lb_max hCb
    obtain ⟨L', _, hL'⟩ := lb_locGas hCb
    refine ⟨3 * A, by linarith only [hA1], fun P a V ϑ hψ hψ1 hp => ?_⟩
    obtain ⟨hi, hI⟩ := hA a V ϑ hp
    obtain ⟨hFm, hF⟩ := hL' P a V ϑ hψ hψ1 hp
    have hd : Integrable (fun v => 3 * (ang v ^ k * maxwellian a V ϑ v)) := hi.const_mul 3
    have h0 : ∀ v, 0 ≤ ang v ^ k * P.locGas a V ϑ v :=
      fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) (hF v).1.le
    have hle : ∀ v, ang v ^ k * P.locGas a V ϑ v ≤ 3 * (ang v ^ k * maxwellian a V ϑ v) := by
      intro v
      have h1 := mul_le_mul_of_nonneg_left (ld_F P a V ϑ v (hψ1 v) ((hL a V ϑ hp).2 v).1).1 (pow_nonneg (lb_ang_nonneg v) k)
      linarith only [h1]
    have hj : Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) := by
      refine hd.mono' ((lb_ang_meas.pow_const k).mul hFm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (h0 v)]
      exact hle v
    refine ⟨hj, ?_⟩
    calc (∫ v, ang v ^ k * P.locGas a V ϑ v) ≤ ∫ v, 3 * (ang v ^ k * maxwellian a V ϑ v) := integral_mono hj hd hle
      _ = 3 * ∫ v, ang v ^ k * maxwellian a V ϑ v := integral_const_mul _ _
      _ ≤ 3 * A := mul_le_mul_of_nonneg_left hI (by norm_num)

private lemma ld_near_ball {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {v : Vec3}
    (hv : ¬ (1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖)) : v ∈ ballB R g := by
  first
  | have h1 := hc.rad_lo
    have h2 := hc.one_le_R
    have h3 : 0 < Ct⁻¹ := inv_pos.2 (by linarith only [hc.two_le])
    have h4 : 0 ≤ R * bulkRadius g := mul_nonneg (by linarith only [h2]) (by linarith only [h1, h3])
    have h5 := not_le.1 hv
    exact mem_closedBall_iff_norm.2 (by linarith only [h4, h5])

private lemma ld_S_meas (c : ℝ) (U : Vec3) : MeasurableSet {v : Vec3 | c ≤ ‖v - U‖} := by
  first
  | exact measurableSet_le measurable_const (measurable_id.sub_const U).norm
  | exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet

/-- `G` is small among the fast particles, and bounded in `L¹`. -/
private lemma ld_G {Cb : ℝ} (hCb : 1 ≤ Cb) {Ct : ℝ} (hCt : 2 ≤ Ct) (q n : ℕ) :
    ∃ E ≥ (1 : ℝ), ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → BallOrth R g (P.locGas a V ϑ) →
        Measurable (lbG P g a V ϑ) ∧ Integrable (fun v => ang v * |lbG P g a V ϑ v|) ∧
        (∫ v in {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖}, ang v * |lbG P g a V ϑ v|) ≤ E * t ∧
        (∫ v in ballB R g, |lbG P g a V ϑ v|) ≤ E := by
  first
  | have hCt1 : 1 ≤ Ct := by linarith only [hCt]
    have hC0 : 0 < Ct := by linarith only [hCt]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * Ct * (2 + 2 * Ct) := ⟨_, rfl⟩
    have hD0 : 0 < D := by
      rw [hD]
      positivity
    obtain ⟨A0, hA01, hA0⟩ := ld_Fmom hCb 0
    obtain ⟨A1, hA11, hA1⟩ := ld_Fmom hCb 1
    obtain ⟨An, hAn1, hAn⟩ := ld_Fmom hCb (n + 1)
    have hAn0 : 0 < An := by linarith only [hAn1]
    have hDA : 0 ≤ D ^ n * An := by positivity
    refine ⟨Ct + D ^ n * An + 2 * A0, by linarith only [hCt, hDA, hA01], ?_⟩
    intro ε R t P g a V ϑ hc hp ho
    obtain ⟨hgm, hg0, hgi⟩ := lb_velfin hc.fin
    obtain ⟨L, _, hL⟩ := lb_locGas hCb
    obtain ⟨hFm, hF⟩ := hL P a V ϑ hc.psi_meas hc.psi_one hp
    have hF0 : ∀ v, 0 ≤ P.locGas a V ϑ v := fun v => (hF v).1.le
    have ht := lb_t_nonneg hc
    have hR0 : 0 < R := by linarith only [hc.one_le_R]
    have hSm : MeasurableSet {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} := ld_S_meas _ _
    have hSi : ∀ v : Vec3, v ∈ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} →
        1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖ := fun v hv => hv
    have hSn : ∀ v : Vec3, v ∈ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖}ᶜ → v ∈ ballB R g :=
      fun v hv => ld_near_ball hc hv
    have htail := hc.tail
    obtain ⟨S, hS⟩ : ∃ S : Set Vec3, S = {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} := ⟨_, rfl⟩
    rw [← hS] at hSm hSi hSn htail
    rw [← hS]
    have hgS : Integrable (fun v => ang v * g v) (volume.restrict S) ∧ (∫ v in S, ang v * g v) ≤ Ct * t :=
      ld_real_bd (lb_ang_meas.mul hgm) (fun v => mul_nonneg (lb_ang_nonneg v) (hg0 v)) (mul_nonneg hC0.le ht) htail
    have hgSc : IntegrableOn (fun v => ang v * g v) Sᶜ := by
      refine ((hgi.const_mul (3 * Ct * R)).integrableOn (s := Sᶜ)).mono' (lb_ang_meas.mul hgm).aestronglyMeasurable ?_
      refine (ae_restrict_mem hSm.compl).mono fun v hv => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (lb_ang_nonneg v) (hg0 v))]
      exact mul_le_mul_of_nonneg_right (lb_ang_ball hc (hSn v hv)) (hg0 v)
    have hgI : Integrable (fun v => ang v * g v) := by
      have h : IntegrableOn (fun v => ang v * g v) (S ∪ Sᶜ) := IntegrableOn.union hgS.1 hgSc
      rwa [union_compl_self, integrableOn_univ] at h
    have hFI : Integrable (fun v => ang v * P.locGas a V ϑ v) := by
      simpa only [pow_one] using (hA1 P a V ϑ hc.psi_meas hc.psi_one hp).1
    have hFi : Integrable (fun v => P.locGas a V ϑ v) := by
      simpa only [pow_zero, one_mul] using (hA0 P a V ϑ hc.psi_meas hc.psi_one hp).1
    have hF1 : (∫ v, P.locGas a V ϑ v) ≤ A0 := by
      simpa only [pow_zero, one_mul] using (hA0 P a V ϑ hc.psi_meas hc.psi_one hp).2
    have hGm : Measurable (lbG P g a V ϑ) := hgm.sub hFm
    have habs : Measurable (fun v => |lbG P g a V ϑ v|) := by
      first
      | exact hGm.abs
      | exact hGm.norm
    have hGle : ∀ v, |lbG P g a V ϑ v| ≤ g v + P.locGas a V ϑ v := by
      intro v
      have h1 := hg0 v
      have h2 := hF0 v
      show |g v - P.locGas a V ϑ v| ≤ g v + P.locGas a V ϑ v
      rw [abs_le]
      constructor
      · linarith only [h1, h2]
      · linarith only [h1, h2]
    have hGle' : ∀ v, ang v * |lbG P g a V ϑ v| ≤ ang v * g v + ang v * P.locGas a V ϑ v := by
      intro v
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hGle v) (lb_ang_nonneg v)
    have hGI : Integrable (fun v => ang v * |lbG P g a V ϑ v|) := by
      refine (hgI.add hFI).mono' (lb_ang_meas.mul habs).aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (lb_ang_nonneg v) (abs_nonneg _))]
      exact hGle' v
    have hGi : Integrable (fun v => |lbG P g a V ϑ v|) := by
      refine (hgi.add hFi).mono' habs.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hGle v
    have hFS : (∫ v in S, ang v * P.locGas a V ϑ v) ≤ D ^ n * An * t := by
      obtain ⟨hmi, hmI⟩ := hAn P a V ϑ hc.psi_meas hc.psi_one hp
      have hRn : 0 ≤ (R ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg hR0.le n)
      have hc0 : 0 ≤ D ^ n * (R ^ n)⁻¹ := mul_nonneg (pow_nonneg hD0.le n) hRn
      have hn0 : ∀ v, 0 ≤ D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v) :=
        fun v => mul_nonneg hc0 (mul_nonneg (pow_nonneg (lb_ang_nonneg v) _) (hF0 v))
      have hmj : Integrable (fun v => D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v)) := hmi.const_mul _
      have hb : ∀ v ∈ S, ang v * P.locGas a V ϑ v ≤ D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v) := by
        intro v hv
        have h1 := ld_farv hCt1 hc.one_le_R hc.center hc.rad_lo (hSi v hv)
        rw [← hD] at h1
        have h2 := ld_rn n hc.one_le_R h1
        calc ang v * P.locGas a V ϑ v = ang v * P.locGas a V ϑ v * 1 := (mul_one _).symm
          _ ≤ ang v * P.locGas a V ϑ v * ((D * ang v) ^ n * (R ^ n)⁻¹) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (lb_ang_nonneg v) (hF0 v))
          _ = D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v) := by
              rw [mul_pow]
              ring1
      calc (∫ v in S, ang v * P.locGas a V ϑ v)
          ≤ ∫ v in S, D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v) :=
            setIntegral_mono_on hFI.integrableOn hmj.integrableOn hSm hb
        _ ≤ ∫ v, D ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * P.locGas a V ϑ v) :=
            setIntegral_le_integral hmj (ae_of_all _ hn0)
        _ = D ^ n * (R ^ n)⁻¹ * ∫ v, ang v ^ (n + 1) * P.locGas a V ϑ v := integral_const_mul _ _
        _ ≤ D ^ n * (R ^ n)⁻¹ * An := mul_le_mul_of_nonneg_left hmI hc0
        _ = D ^ n * An * (R ^ n)⁻¹ := by ring1
        _ ≤ D ^ n * An * t := mul_le_mul_of_nonneg_left hc.t_lo hDA
    refine ⟨hGm, hGI, ?_, ?_⟩
    · have hs1 : Integrable (fun v => ang v * P.locGas a V ϑ v) (volume.restrict S) := hFI.integrableOn
      have hs2 : IntegrableOn (fun v => ang v * g v + ang v * P.locGas a V ϑ v) S := hgS.1.add hs1
      have hA0t : 0 ≤ A0 * t := mul_nonneg (by linarith only [hA01]) ht
      calc (∫ v in S, ang v * |lbG P g a V ϑ v|) ≤ ∫ v in S, (ang v * g v + ang v * P.locGas a V ϑ v) :=
            setIntegral_mono_on hGI.integrableOn hs2 hSm (fun v _ => hGle' v)
        _ = (∫ v in S, ang v * g v) + ∫ v in S, ang v * P.locGas a V ϑ v := integral_add hgS.1 hs1
        _ ≤ Ct * t + D ^ n * An * t := add_le_add hgS.2 hFS
        _ ≤ (Ct + D ^ n * An + 2 * A0) * t := by linarith only [hA0t]
    · have hB := lb_ball_meas R g
      have hb1 : Integrable (fun v => g v) (volume.restrict (ballB R g)) := hgi.integrableOn
      have hb2 : Integrable (fun v => P.locGas a V ϑ v) (volume.restrict (ballB R g)) := hFi.integrableOn
      have hb3 : IntegrableOn (fun v => g v + P.locGas a V ϑ v) (ballB R g) := hb1.add hb2
      have h1 : (∫ v in ballB R g, g v) - ∫ v in ballB R g, P.locGas a V ϑ v = 0 :=
        (integral_sub hb1 hb2).symm.trans ho.1
      have h2 : (∫ v in ballB R g, P.locGas a V ϑ v) ≤ A0 := (setIntegral_le_integral hFi (ae_of_all _ hF0)).trans hF1
      calc (∫ v in ballB R g, |lbG P g a V ϑ v|) ≤ ∫ v in ballB R g, (g v + P.locGas a V ϑ v) :=
            setIntegral_mono_on hGi.integrableOn hb3 hB (fun v _ => hGle v)
        _ = (∫ v in ballB R g, g v) + ∫ v in ballB R g, P.locGas a V ϑ v := integral_add hb1 hb2
        _ ≤ Ct + D ^ n * An + 2 * A0 := by linarith only [h1, h2, hC0, hDA]

/-! ### Orthogonality and the weak form -/

private lemma ld_orth {μ : Measure Vec3} {G : Vec3 → ℝ} {S : ℝ} (hG : Integrable G μ) (hS : ∀ᵐ v ∂μ, ‖v‖ ≤ S)
    (h0 : (∫ v, G v ∂μ) = 0) (h1 : (∫ v, G v • v ∂μ) = 0) (h2 : (∫ v, G v * ‖v‖ ^ 2 ∂μ) = 0) (α β₀ β₁ β₂ γ : ℝ) :
    Integrable (fun v : Vec3 => G v * (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2)) μ ∧
      (∫ v : Vec3, G v * (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2) ∂μ) = 0 := by
  first
  | have hv : Integrable (fun v => G v • v) μ := by
      refine (hG.norm.mul_const S).mono' (hG.aestronglyMeasurable.smul aestronglyMeasurable_id) (hS.mono fun v h => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    have hn : Integrable (fun v => G v * ‖v‖ ^ 2) μ := by
      refine (hG.norm.mul_const (S ^ 2)).mono' (hG.aestronglyMeasurable.mul (measurable_norm.pow_const 2).aestronglyMeasurable)
        (hS.mono fun v h => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) h 2) (norm_nonneg _)
    have hc : ∀ i : Fin 3, Integrable (fun v : Vec3 => G v * v i) μ ∧ (∫ v : Vec3, G v * v i ∂μ) = 0 := by
      intro i
      obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), T x = x i :=
        ⟨EuclideanSpace.proj i, fun x => rfl⟩
      have hL : ∀ v : Vec3, T (G v • v) = G v * v i := by
        intro v
        have h3 : T v = v i := hT v
        rw [map_smul, smul_eq_mul, h3]
      constructor
      · exact (T.integrable_comp hv).congr (ae_of_all _ hL)
      · have h3 := T.integral_comp_comm hv
        rw [h1, map_zero] at h3
        exact (integral_congr_ae (ae_of_all _ fun v => (hL v).symm)).trans h3
    have e : ∀ v : Vec3, G v * (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2) =
        α * G v + β₀ * (G v * v 0) + β₁ * (G v * v 1) + β₂ * (G v * v 2) + γ * (G v * ‖v‖ ^ 2) := by
      intro v
      ring1
    have i0 : Integrable (fun v : Vec3 => α * G v) μ := hG.const_mul α
    have i1 : Integrable (fun v : Vec3 => β₀ * (G v * v 0)) μ := (hc 0).1.const_mul β₀
    have i2 : Integrable (fun v : Vec3 => β₁ * (G v * v 1)) μ := (hc 1).1.const_mul β₁
    have i3 : Integrable (fun v : Vec3 => β₂ * (G v * v 2)) μ := (hc 2).1.const_mul β₂
    have i4 : Integrable (fun v : Vec3 => γ * (G v * ‖v‖ ^ 2)) μ := hn.const_mul γ
    have j1 : Integrable (fun v : Vec3 => α * G v + β₀ * (G v * v 0)) μ := i0.add i1
    have j2 : Integrable (fun v : Vec3 => α * G v + β₀ * (G v * v 0) + β₁ * (G v * v 1)) μ := j1.add i2
    have j3 : Integrable (fun v : Vec3 => α * G v + β₀ * (G v * v 0) + β₁ * (G v * v 1) + β₂ * (G v * v 2)) μ := j2.add i3
    have j4 : Integrable (fun v : Vec3 =>
        α * G v + β₀ * (G v * v 0) + β₁ * (G v * v 1) + β₂ * (G v * v 2) + γ * (G v * ‖v‖ ^ 2)) μ := j3.add i4
    refine ⟨j4.congr (ae_of_all _ fun v => (e v).symm), ?_⟩
    have k0 : (∫ v : Vec3, α * G v ∂μ) = 0 := by rw [integral_const_mul, h0, mul_zero]
    have k1 : (∫ v : Vec3, β₀ * (G v * v 0) ∂μ) = 0 := by rw [integral_const_mul, (hc 0).2, mul_zero]
    have k2 : (∫ v : Vec3, β₁ * (G v * v 1) ∂μ) = 0 := by rw [integral_const_mul, (hc 1).2, mul_zero]
    have k3 : (∫ v : Vec3, β₂ * (G v * v 2) ∂μ) = 0 := by rw [integral_const_mul, (hc 2).2, mul_zero]
    have k4 : (∫ v : Vec3, γ * (G v * ‖v‖ ^ 2) ∂μ) = 0 := by rw [integral_const_mul, h2, mul_zero]
    have l1 := integral_add i0 i1
    have l2 := integral_add j1 i2
    have l3 := integral_add j2 i3
    have l4 := integral_add j3 i4
    refine (integral_congr_ae (ae_of_all _ e)).trans (l4.trans ?_)
    rw [l3, l2, l1, k0, k1, k2, k3, k4]
    ring1

private lemma ld_coll : (collMeasure : Measure ((Vec3 × Vec3) × Sphere2)) =
    ((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb := by
  first
  | rfl
  | (unfold collMeasure; rfl)

/-- The weak form: `∫ G 𝓛_M ζ = -∫ |v - w| M(v) G(w) Δζ`. -/
private lemma ld_weak {M G ζ : Vec3 → ℝ} {Z : ℝ} (hM : Measurable M) (hG : Measurable G) (hζ : Measurable ζ) (hZ0 : 0 ≤ Z)
    (iM : Integrable fun v => ang v * |M v|) (iG : Integrable fun v => ang v * |G v|) (hZ : ∀ v, |ζ v| ≤ Z) :
    Integrable (fun v => G v * linL M ζ v) ∧ (∫ v, G v * linL M ζ v) = -lbI M G (lbD ζ) := by
  first
  | have h1 : ∀ q : (Vec3 × Vec3) × Sphere2, |lbD ζ q| ≤ 2 * Z * ((fun _ : Vec3 => (1 : ℝ)) q.1.1 + (fun _ : Vec3 => (1 : ℝ)) q.1.2) := by
      intro q
      have h := ld_cd_bd (φ := ζ) (v := q.1.1) (w := q.1.2) (σ := q.2) (hZ _) (hZ _) (hZ _) (hZ _)
      show |collDiff ζ q.1.1 q.1.2 q.2.1| ≤ 2 * Z * (1 + 1)
      linarith only [h]
    have iM' : Integrable fun v => ang v * (fun _ : Vec3 => (1 : ℝ)) v * |M v| := by simpa only [mul_one] using iM
    have iG' : Integrable fun v => ang v * (fun _ : Vec3 => (1 : ℝ)) v * |G v| := by simpa only [mul_one] using iG
    have hb := (ErrAux.bilin_bound (a := M) (b := G) (μ := fun _ : Vec3 => (1 : ℝ)) (Ψ := lbD ζ) (S := 2 * Z)
      (by positivity) hM hG (ErrAux.measurable_collDiff hζ) (fun _ => zero_le_one) h1 iM iM' iG iG').1
    rw [ld_coll] at hb
    have e0 : lbI M G (lbD ζ) = ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * G q.1.2) * lbD ζ q
        ∂(((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      rw [← ld_coll]
      rfl
    have hb2 : Integrable (fun z : Vec3 × Vec3 => ∫ σ : Sphere2, ‖z.1 - z.2‖ * (M z.1 * G z.2) * lbD ζ (z, σ) ∂sphereProb)
        ((volume : Measure Vec3).prod (volume : Measure Vec3)) := hb.integral_prod_left
    have e1 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * G q.1.2) * lbD ζ q
        ∂(((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb)) =
        ∫ z : Vec3 × Vec3, ∫ σ : Sphere2, ‖z.1 - z.2‖ * (M z.1 * G z.2) * lbD ζ (z, σ) ∂sphereProb
          ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := integral_prod _ hb
    have e2 : (∫ z : Vec3 × Vec3, ∫ σ : Sphere2, ‖z.1 - z.2‖ * (M z.1 * G z.2) * lbD ζ (z, σ) ∂sphereProb
          ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) =
        ∫ x : Vec3, ∫ y : Vec3, ∫ σ : Sphere2, ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) ∂sphereProb :=
      integral_prod_symm _ hb2
    have h5 : ∀ (x y : Vec3) (σ : Sphere2),
        ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) = G x * (‖x - y‖ * M y * collDiff ζ x y σ.1) := by
      intro x y σ
      show ‖y - x‖ * (M y * G x) * collDiff ζ y x σ.1 = G x * (‖x - y‖ * M y * collDiff ζ x y σ.1)
      rw [ld_cd_swap ζ x y σ, norm_sub_rev y x]
      ring1
    have e3 : ∀ x : Vec3, (∫ y : Vec3, ∫ σ : Sphere2, ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) ∂sphereProb) =
        -(G x * linL M ζ x) := by
      intro x
      have h6 : linL M ζ x = -∫ y : Vec3, ∫ σ : Sphere2, ‖x - y‖ * M y * collDiff ζ x y σ.1 ∂sphereProb := rfl
      have h7 : ∀ y : Vec3, (∫ σ : Sphere2, ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) ∂sphereProb) =
          G x * ∫ σ : Sphere2, ‖x - y‖ * M y * collDiff ζ x y σ.1 ∂sphereProb := by
        intro y
        exact (integral_congr_ae (ae_of_all _ fun σ => h5 x y σ)).trans (integral_const_mul _ _)
      have h8 : (∫ y : Vec3, ∫ σ : Sphere2, ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) ∂sphereProb) =
          G x * ∫ y : Vec3, ∫ σ : Sphere2, ‖x - y‖ * M y * collDiff ζ x y σ.1 ∂sphereProb :=
        (integral_congr_ae (ae_of_all _ h7)).trans (integral_const_mul _ _)
      rw [h8, h6]
      ring1
    have h8 : Integrable (fun x : Vec3 => ∫ y : Vec3, ∫ σ : Sphere2, ‖y - x‖ * (M y * G x) * lbD ζ ((y, x), σ) ∂sphereProb) :=
      hb2.integral_prod_right
    have h9 : Integrable (fun x : Vec3 => -(G x * linL M ζ x)) := h8.congr (ae_of_all _ e3)
    refine ⟨h9.neg.congr (ae_of_all _ fun x => neg_neg (G x * linL M ζ x)), ?_⟩
    have h10 : lbI M G (lbD ζ) = ∫ x : Vec3, -(G x * linL M ζ x) :=
      e0.trans (e1.trans (e2.trans (integral_congr_ae (ae_of_all _ e3))))
    rw [h10, integral_neg, neg_neg]

/-! ### The error of the cut-off -/

private lemma ld_abs_int {G : Vec3 → ℝ} (hG : Measurable G) (iG : Integrable fun v => ang v * |G v|) : Integrable G := by
  first
  | refine iG.mono' hG.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (lb_one_le_ang v)

/-- The part inside of the ball. -/
private lemma ld_b1 {G w : Vec3 → ℝ} {B S : Set Vec3} {A K T R E t ρ : ℝ} {m : ℕ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hR : 1 ≤ R) (hρ : 0 ≤ ρ) (hGm : Measurable G) (hwm : Measurable w) (hBm : MeasurableSet B) (hSm : MeasurableSet S)
    (hBa : ∀ v ∈ B, ang v ≤ T * R) (iG : Integrable fun v => ang v * |G v|) (hGS : (∫ v in S, ang v * |G v|) ≤ E * t)
    (hGB : (∫ v in B, |G v|) ≤ E) (hw1 : ∀ v, |w v| ≤ A * K * ang v ^ (m + 1))
    (hw2 : ∀ v, v ∉ S → |w v| ≤ A * K * ρ * ang v ^ (m + 1)) :
    IntegrableOn (fun v => G v * w v) B ∧
      |∫ v in B, G v * w v| ≤ A * K * (T * R) ^ m * (E * t) + A * K * (T * R) ^ (m + 1) * ρ * E := by
  first
  | have hY0 : 0 ≤ T * R := mul_nonneg hT (by linarith only [hR])
    have iG1 : Integrable (fun v => |G v|) := (ld_abs_int hGm iG).norm
    have iS : Integrable (fun v => S.indicator (fun x => ang x * |G x|) v) := iG.indicator hSm
    have hS0 : ∀ v, 0 ≤ S.indicator (fun x => ang x * |G x|) v :=
      fun v => indicator_nonneg (fun x _ => mul_nonneg (lb_ang_nonneg x) (abs_nonneg _)) v
    have hIS : (∫ v in B, S.indicator (fun x => ang x * |G x|) v) ≤ E * t := by
      refine (setIntegral_le_integral iS (ae_of_all _ hS0)).trans ?_
      rw [integral_indicator hSm]
      exact hGS
    obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = A * K * (T * R) ^ m := ⟨_, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = A * K * (T * R) ^ (m + 1) * ρ := ⟨_, rfl⟩
    have hc10 : 0 ≤ c1 := by
      rw [hc1]
      exact mul_nonneg (mul_nonneg hA hK) (pow_nonneg hY0 _)
    have hc20 : 0 ≤ c2 := by
      rw [hc2]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA hK) (pow_nonneg hY0 _)) hρ
    have i1 : Integrable (fun v => c1 * S.indicator (fun x => ang x * |G x|) v) (volume.restrict B) :=
      (iS.const_mul c1).integrableOn
    have i2 : Integrable (fun v => c2 * |G v|) (volume.restrict B) := (iG1.const_mul c2).integrableOn
    have i3 : Integrable (fun v => c1 * S.indicator (fun x => ang x * |G x|) v + c2 * |G v|) (volume.restrict B) := i1.add i2
    have hle : ∀ v ∈ B, ‖G v * w v‖ ≤ c1 * S.indicator (fun x => ang x * |G x|) v + c2 * |G v| := by
      intro v hv
      have ha := hBa v hv
      have ha0 := lb_ang_nonneg v
      have hG0 := abs_nonneg (G v)
      have hAK := mul_nonneg hA hK
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hs : v ∈ S
      · have h1 : ang v ^ m ≤ (T * R) ^ m := pow_le_pow_left₀ ha0 ha m
        have h2 : 0 ≤ c2 * |G v| := mul_nonneg hc20 hG0
        have h3 : S.indicator (fun x => ang x * |G x|) v = ang v * |G v| := indicator_of_mem hs _
        rw [h3]
        calc |G v| * |w v| ≤ |G v| * (A * K * ang v ^ (m + 1)) := mul_le_mul_of_nonneg_left (hw1 v) hG0
          _ = A * K * (ang v * |G v|) * ang v ^ m := by ring1
          _ ≤ A * K * (ang v * |G v|) * (T * R) ^ m := mul_le_mul_of_nonneg_left h1 (mul_nonneg hAK (mul_nonneg ha0 hG0))
          _ = c1 * (ang v * |G v|) := by
              rw [hc1]
              ring1
          _ ≤ c1 * (ang v * |G v|) + c2 * |G v| := le_add_of_nonneg_right h2
      · have h1 : ang v ^ (m + 1) ≤ (T * R) ^ (m + 1) := pow_le_pow_left₀ ha0 ha (m + 1)
        have h3 : S.indicator (fun x => ang x * |G x|) v = 0 := indicator_of_notMem hs _
        rw [h3]
        calc |G v| * |w v| ≤ |G v| * (A * K * ρ * ang v ^ (m + 1)) := mul_le_mul_of_nonneg_left (hw2 v hs) hG0
          _ ≤ |G v| * (A * K * ρ * (T * R) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (mul_nonneg hAK hρ)) hG0
          _ = c1 * 0 + c2 * |G v| := by
              rw [hc2]
              ring1
    have hae : ∀ᵐ v ∂(volume.restrict B), ‖G v * w v‖ ≤ c1 * S.indicator (fun x => ang x * |G x|) v + c2 * |G v| :=
      (ae_restrict_mem hBm).mono hle
    refine ⟨i3.mono' (hGm.mul hwm).aestronglyMeasurable hae, ?_⟩
    have h4 := norm_integral_le_of_norm_le i3 hae
    rw [Real.norm_eq_abs, integral_add i1 i2, integral_const_mul, integral_const_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left hIS hc10
    have h6 := mul_le_mul_of_nonneg_left hGB hc20
    rw [← hc1, ← hc2]
    linarith only [h4, h5, h6]

/-- The part outside of the ball. -/
private lemma ld_b2 {G u : Vec3 → ℝ} {B S : Set Vec3} {c X : ℝ} (hc : 0 ≤ c) (hBS : ∀ v, v ∉ B → v ∈ S)
    (iG : Integrable fun v => ang v * |G v|) (hGS : (∫ v in S, ang v * |G v|) ≤ X) (hu : ∀ v, |u v| ≤ c * ang v) :
    |∫ v in Bᶜ, G v * u v| ≤ c * X := by
  first
  | have hle : ∀ v, ‖G v * u v‖ ≤ c * (ang v * |G v|) := by
      intro v
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |G v| * |u v| ≤ |G v| * (c * ang v) := mul_le_mul_of_nonneg_left (hu v) (abs_nonneg _)
        _ = c * (ang v * |G v|) := by ring1
    have hn : ∀ v, 0 ≤ ang v * |G v| := fun v => mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)
    have hsub : Bᶜ ⊆ S := fun v hv => hBS v hv
    have h1 : (∫ v in Bᶜ, ang v * |G v|) ≤ ∫ v in S, ang v * |G v| := by
      first
      | exact setIntegral_mono_set iG.integrableOn (ae_of_all _ hn) hsub.eventuallySubset
      | exact setIntegral_mono_set iG.integrableOn (ae_of_all _ hn) hsub.eventuallyLE
    have h2 : Integrable (fun v => c * (ang v * |G v|)) (volume.restrict Bᶜ) := (iG.const_mul c).integrableOn
    have h3 := norm_integral_le_of_norm_le h2 (ae_of_all _ hle)
    rw [Real.norm_eq_abs, integral_const_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (h1.trans hGS) hc)

private lemma ld_ident {G χ p uζ uz : Vec3 → ℝ} {B : Set Vec3} {I : ℝ} (hBm : MeasurableSet B)
    (i1 : Integrable fun v => G v * uζ v) (hw : (∫ v, G v * uζ v) = -I) (i2 : Integrable (fun v => G v * p v) (volume.restrict B))
    (hp : (∫ v in B, G v * p v) = 0) (i3 : IntegrableOn (fun v => G v * uz v) B)
    (hs : ∀ v ∈ B, G v * χ v = G v * uζ v + G v * p v + G v * uz v) :
    (∫ v in B, G v * χ v) + I = (∫ v in B, G v * uz v) - ∫ v in Bᶜ, G v * uζ v := by
  first
  | have j1 : Integrable (fun v => G v * uζ v) (volume.restrict B) := i1.integrableOn
    have j2 : Integrable (fun v => G v * uζ v + G v * p v) (volume.restrict B) := j1.add i2
    have j3 : Integrable (fun v => G v * uz v) (volume.restrict B) := i3
    have e1 : (∫ v in B, G v * χ v) = ∫ v in B, (G v * uζ v + G v * p v + G v * uz v) :=
      integral_congr_ae ((ae_restrict_mem hBm).mono hs)
    have e2 : (∫ v in B, (G v * uζ v + G v * p v + G v * uz v)) =
        (∫ v in B, (G v * uζ v + G v * p v)) + ∫ v in B, G v * uz v := integral_add j2 j3
    have e3 : (∫ v in B, (G v * uζ v + G v * p v)) = (∫ v in B, G v * uζ v) + ∫ v in B, G v * p v := integral_add j1 i2
    have e4 : (∫ v in B, G v * uζ v) + (∫ v in Bᶜ, G v * uζ v) = ∫ v, G v * uζ v := integral_add_compl hBm i1
    linarith only [e1, e2, e3, e4, hw, hp]

private lemma ld_num {A K T R E t N ρ x y : ℝ} {m : ℕ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hE : 0 ≤ E) (hN : 0 ≤ N)
    (hR : 1 ≤ R) (ht : 0 ≤ t) (hρt : ρ ≤ t)
    (hx : x ≤ A * K * (T * R) ^ m * (E * t) + A * K * (T * R) ^ (m + 1) * ρ * E)
    (hy : y ≤ 8 * (K * (T * R) ^ m) * N * (E * t)) :
    x + y ≤ (A * K * T ^ m * E + A * K * T ^ (m + 1) * E + 8 * K * T ^ m * N * E) * (R ^ (m + 1) * t) := by
  first
  | have hR0 : 0 ≤ R := by linarith only [hR]
    have h1 : R ^ m ≤ R ^ (m + 1) := pow_le_pow_right₀ hR (Nat.le_succ m)
    have h1t := mul_le_mul_of_nonneg_right h1 ht
    have h1r := mul_le_mul_of_nonneg_left hρt (pow_nonneg hR0 (m + 1))
    have k1 : 0 ≤ A * K * T ^ m * E := by positivity
    have k2 : 0 ≤ A * K * T ^ (m + 1) * E := by positivity
    have k3 : 0 ≤ 8 * K * T ^ m * N * E := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1t k1
    have h3 := mul_le_mul_of_nonneg_left h1r k2
    have h4 := mul_le_mul_of_nonneg_left h1t k3
    have e1 : A * K * (T * R) ^ m * (E * t) = A * K * T ^ m * E * (R ^ m * t) := by
      rw [mul_pow]
      ring1
    have e2 : A * K * (T * R) ^ (m + 1) * ρ * E = A * K * T ^ (m + 1) * E * (R ^ (m + 1) * ρ) := by
      rw [mul_pow]
      ring1
    have e3 : 8 * (K * (T * R) ^ m) * N * (E * t) = 8 * K * T ^ m * N * E * (R ^ m * t) := by
      rw [mul_pow]
      ring1
    rw [e1, e2] at hx
    rw [e3] at hy
    rw [add_mul, add_mul]
    exact add_le_add (hx.trans (add_le_add h2 h3)) (hy.trans h4)

private lemma ld_ind_bd {φ : Vec3 → ℝ} {K : ℝ} {m : ℕ} (hK : 0 ≤ K) (hφ : ∀ v, |φ v| ≤ K * ang v ^ m) (B : Set Vec3) (v : Vec3) :
    |B.indicator φ v| ≤ K * ang v ^ m := by
  first
  | by_cases hv : v ∈ B
    · rw [indicator_of_mem hv]
      exact hφ v
    · rw [indicator_of_notMem hv, abs_zero]
      exact mul_nonneg hK (pow_nonneg (lb_ang_nonneg v) m)

private lemma ld_core {M G χ φ : Vec3 → ℝ} {B S : Set Vec3} {R t K A E N T ρ α β₀ β₁ β₂ γ : ℝ} {m : ℕ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E) (hN : 0 ≤ N) (hT : 0 ≤ T) (hR : 1 ≤ R) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hρt : ρ ≤ t)
    (hMm : Measurable M) (hM0 : ∀ v, 0 ≤ M v) (hGm : Measurable G) (hφm : Measurable φ)
    (hBm : MeasurableSet B) (hSm : MeasurableSet S) (hBS : ∀ v, v ∉ B → v ∈ S) (hBa : ∀ v ∈ B, ang v ≤ T * R)
    (hφ : ∀ v, |φ v| ≤ K * ang v ^ m)
    (iM : Integrable fun v => ang v ^ 1 * M v) (hMN : (∫ v, ang v ^ 1 * M v) ≤ N)
    (iG : Integrable fun v => ang v * |G v|) (hGS : (∫ v in S, ang v * |G v|) ≤ E * t) (hGB : (∫ v in B, |G v|) ≤ E)
    (h0 : (∫ v in B, G v) = 0) (h1 : (∫ v in B, G v • v) = 0) (h2 : (∫ v in B, G v * ‖v‖ ^ 2) = 0)
    (hsol : ∀ v : Vec3, linL M φ v = B.indicator χ v - (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2))
    (hkζ : ∀ v, Integrable (ldK M (B.indicator φ) v) ((volume : Measure Vec3).prod sphereProb))
    (hkz : ∀ v, Integrable (ldK M (Bᶜ.indicator φ) v) ((volume : Measure Vec3).prod sphereProb))
    (hz1 : ∀ v, |linL M (Bᶜ.indicator φ) v| ≤ A * K * ang v ^ (m + 1))
    (hz2 : ∀ v, v ∉ S → |linL M (Bᶜ.indicator φ) v| ≤ A * K * ρ * ang v ^ (m + 1)) :
    |(∫ v in B, G v * χ v) + lbI M G (lbD (B.indicator φ))| ≤
      (A * K * T ^ m * E + A * K * T ^ (m + 1) * E + 8 * K * T ^ m * N * E) * (R ^ (m + 1) * t) := by
  first
  | have hζm : Measurable (B.indicator φ) := hφm.indicator hBm
    have hzm : Measurable (Bᶜ.indicator φ) := hφm.indicator hBm.compl
    have hY0 : 0 ≤ T * R := mul_nonneg hT (by linarith only [hR])
    have hZ0 : 0 ≤ K * (T * R) ^ m := mul_nonneg hK (pow_nonneg hY0 m)
    have hZ : ∀ x, |B.indicator φ x| ≤ K * (T * R) ^ m := by
      intro x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        exact (hφ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lb_ang_nonneg x) (hBa x hx) m) hK)
      · rw [indicator_of_notMem hx, abs_zero]
        exact hZ0
    have hlin : ∀ v, linL M φ v = linL M (B.indicator φ) v + linL M (Bᶜ.indicator φ) v := fun v =>
      ld_lin_add (fun x => (indicator_self_add_compl_apply B φ x).symm) (hkζ v) (hkz v)
    have iM' : Integrable fun v => ang v * |M v| := by
      refine iM.congr (ae_of_all _ fun v => ?_)
      show ang v ^ 1 * M v = ang v * |M v|
      rw [pow_one, abs_of_nonneg (hM0 v)]
    obtain ⟨iw, hw⟩ := ld_weak hMm hGm hζm hZ0 iM' iG hZ
    obtain ⟨ib, hb⟩ := ld_b1 hA hK hT hR hρ hGm (ld_lin_meas hMm hzm) hBm hSm hBa iG hGS hGB hz1 hz2
    have hu : ∀ v, |linL M (B.indicator φ) v| ≤ 8 * (K * (T * R) ^ m) * N * ang v := by
      intro v
      have hcd : ∀ (w : Vec3) (σ : Sphere2), |collDiff (B.indicator φ) v w σ.1| ≤ 4 * (K * (T * R) ^ m) * ang w ^ 0 := by
        intro w σ
        rw [pow_zero, mul_one]
        exact ld_cd_bd (hZ _) (hZ _) (hZ _) (hZ _)
      have h4 : 0 ≤ 4 * (K * (T * R) ^ m) := mul_nonneg (by norm_num) hZ0
      have h := (ld_ker (j := 0) hMm hM0 hζm h4 iM hcd).2
      have h5 : 0 ≤ 2 * (4 * (K * (T * R) ^ m)) * ang v := mul_nonneg (mul_nonneg (by norm_num) h4) (lb_ang_nonneg v)
      refine h.trans ((mul_le_mul_of_nonneg_left hMN h5).trans (le_of_eq ?_))
      ring1
    have hb2 := ld_b2 (mul_nonneg (mul_nonneg (by norm_num) hZ0) hN) hBS iG hGS hu
    have hae : ∀ᵐ v ∂(volume.restrict B), ‖v‖ ≤ T * R := (ae_restrict_mem hBm).mono fun v hv => (lb_norm_le v).trans (hBa v hv)
    have iG0 : Integrable G (volume.restrict B) := (ld_abs_int hGm iG).integrableOn
    obtain ⟨ip, hp⟩ := ld_orth iG0 hae h0 h1 h2 α β₀ β₁ β₂ γ
    have hs : ∀ v ∈ B, G v * χ v = G v * linL M (B.indicator φ) v +
        G v * (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2) + G v * linL M (Bᶜ.indicator φ) v := by
      intro v hv
      have h3 := hsol v
      rw [indicator_of_mem hv, hlin v] at h3
      linear_combination (-(G v)) * h3
    have hid := ld_ident hBm iw hw ip hp ib hs
    rw [hid]
    have h6 : |(∫ v in B, G v * linL M (Bᶜ.indicator φ) v) - ∫ v in Bᶜ, G v * linL M (B.indicator φ) v| ≤
        |∫ v in B, G v * linL M (Bᶜ.indicator φ) v| + |∫ v in Bᶜ, G v * linL M (B.indicator φ) v| := by
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact norm_sub_le _ _
    exact h6.trans (ld_num hA hK hT hE hN hR ht hρt hb hb2)

/-- The error of the dual equation after the cut-off. -/
private lemma ld_err {Cb Ct : ℝ} (hCb : 1 ≤ Cb) (hCt : 2 ≤ Ct) (m n q : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → BallOrth R g (P.locGas a V ϑ) → ∀ (χ φ : Vec3 → ℝ) (α β₀ β₁ β₂ γ : ℝ), Measurable φ →
        (∀ v, |φ v| ≤ K * ang v ^ m) →
        (∀ v : Vec3, linL (maxwellian a V ϑ) φ v =
          (ballB R g).indicator χ v - (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2)) →
        |(∫ v in ballB R g, lbG P g a V ϑ v * χ v) +
          lbI (maxwellian a V ϑ) (lbG P g a V ϑ) (lbD ((ballB R g).indicator φ))| ≤ C * (R ^ (m + 1) * t) := by
  first
  | have hCt1 : 1 ≤ Ct := by linarith only [hCt]
    have hK0 : 0 ≤ K := by linarith only [hK]
    have hT0 : 0 ≤ 3 * Ct := by linarith only [hCt]
    obtain ⟨A, hA1, hA⟩ := ld_out hCb hCt1 m n
    obtain ⟨E, hE1, hE⟩ := ld_G hCb hCt q n
    obtain ⟨N, hN1, hN⟩ := ld_mom hCb 1
    obtain ⟨L, _, hL⟩ := lb_max hCb
    have hA0 : 0 ≤ A := by linarith only [hA1]
    have hE0 : 0 ≤ E := by linarith only [hE1]
    have hN0 : 0 ≤ N := by linarith only [hN1]
    refine ⟨A * K * (3 * Ct) ^ m * E + A * K * (3 * Ct) ^ (m + 1) * E + 8 * K * (3 * Ct) ^ m * N * E, by positivity, ?_⟩
    intro ε R t P g a V ϑ hc hp ho χ φ α β₀ β₁ β₂ γ hφ hφb hsol
    obtain ⟨hGm, hGI, hGS, hGB⟩ := hE ε R t P g a V ϑ hc hp ho
    obtain ⟨hMm, hMb⟩ := hL a V ϑ hp
    have hM0 : ∀ v, 0 ≤ maxwellian a V ϑ v := fun v => (hMb v).1.le
    have hR0 : 0 ≤ R := by linarith only [hc.one_le_R]
    have hρ : 0 ≤ (R ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg hR0 n)
    have hB := lb_ball_meas R g
    have hζ := hA a V ϑ hp K ((ballB R g).indicator φ) hK0 (hφ.indicator hB) (ld_ind_bd hK0 hφb _)
    have hz := hA a V ϑ hp K ((ballB R g)ᶜ.indicator φ) hK0 (hφ.indicator hB.compl) (ld_ind_bd hK0 hφb _)
    have hBS : ∀ v, v ∉ ballB R g → v ∈ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} := by
      intro v hv
      by_contra hs
      exact hv (ld_near_ball hc hs)
    have hz2 : ∀ v, v ∉ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} →
        |linL (maxwellian a V ϑ) ((ballB R g)ᶜ.indicator φ) v| ≤ A * K * (R ^ n)⁻¹ * ang v ^ (m + 1) := by
      intro v hv
      have hv' : ¬ (1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖) := hv
      refine (hz v).2.2 R (bulkRadius g) (bulkCenter g) hc.one_le_R hc.center hc.rad_lo (not_le.1 hv') ?_
      intro x hx
      exact indicator_of_notMem (s := (ballB R g)ᶜ) (notMem_compl_iff.2 hx) φ
    exact ld_core hK0 hA0 hE0 hN0 hT0 hc.one_le_R (lb_t_nonneg hc) hρ hc.t_lo hMm hM0 hGm hφ hB (ld_S_meas _ _) hBS
      (fun v hv => lb_ang_ball hc hv) hφb (hN a V ϑ hp).1 (hN a V ϑ hp).2 hGI hGS hGB ho.1 ho.2.1 ho.2.2 hsol
      (fun v => (hζ v).1) (fun v => (hz v).1) (fun v => (hz v).2.1) hz2

/-! ### The energy -/

private lemma ld_energy {M F φ χ : Vec3 → ℝ} {B : Set Vec3} {K : ℝ} (hK : 0 ≤ K) (hBm : MeasurableSet B) (hM0 : ∀ v, 0 ≤ M v)
    (hF0 : ∀ v, 0 ≤ F v) (hFM : ∀ v, F v ≤ 3 * M v) (hMF : ∀ v, M v ≤ 3 * F v)
    (iE : Integrable fun v => ang v * (M v * φ v ^ 2)) (iN : IntegrableOn (fun v => F v / ang v * χ v ^ 2) B)
    (hen : (∫ v, ang v * (M v * φ v ^ 2)) ≤ K * ∫ v, M v * (B.indicator χ v ^ 2 / ang v)) :
    (∫ v, ang v * F v * B.indicator φ v ^ 2) ≤ 9 * K * lbN (volume.restrict B) F χ := by
  first
  | have h1 : (∫ v, ang v * F v * B.indicator φ v ^ 2) ≤ ∫ v, 3 * (ang v * (M v * φ v ^ 2)) := by
      have k1 : ∀ v, 0 ≤ ang v * F v * B.indicator φ v ^ 2 :=
        fun v => mul_nonneg (mul_nonneg (lb_ang_nonneg v) (hF0 v)) (sq_nonneg _)
      have k2 : ∀ v, ang v * F v * B.indicator φ v ^ 2 ≤ 3 * (ang v * (M v * φ v ^ 2)) := by
        intro v
        have ha := lb_ang_nonneg v
        have hq : B.indicator φ v ^ 2 ≤ φ v ^ 2 := by
          by_cases hv : v ∈ B
          · exact le_of_eq (by rw [indicator_of_mem hv])
          · rw [indicator_of_notMem hv]
            linarith only [sq_nonneg (φ v)]
        have h3 : 0 ≤ ang v * (3 * M v) := mul_nonneg ha (mul_nonneg (by norm_num) (hM0 v))
        calc ang v * F v * B.indicator φ v ^ 2 ≤ ang v * (3 * M v) * φ v ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hFM v) ha) hq (sq_nonneg _) h3
          _ = 3 * (ang v * (M v * φ v ^ 2)) := by ring1
      exact integral_mono_of_nonneg (ae_of_all _ k1) (iE.const_mul 3) (ae_of_all _ k2)
    have h2 : (∫ v, M v * (B.indicator χ v ^ 2 / ang v)) ≤ 3 * lbN (volume.restrict B) F χ := by
      have k1 : ∀ v, 0 ≤ M v * (B.indicator χ v ^ 2 / ang v) :=
        fun v => mul_nonneg (hM0 v) (div_nonneg (sq_nonneg _) (lb_ang_nonneg v))
      have k2 : ∀ v, M v * (B.indicator χ v ^ 2 / ang v) ≤ B.indicator (fun x => 3 * (F x / ang x * χ x ^ 2)) v := by
        intro v
        by_cases hv : v ∈ B
        · rw [indicator_of_mem hv, indicator_of_mem hv]
          calc M v * (χ v ^ 2 / ang v) ≤ 3 * F v * (χ v ^ 2 / ang v) :=
                mul_le_mul_of_nonneg_right (hMF v) (div_nonneg (sq_nonneg _) (lb_ang_nonneg v))
            _ = 3 * (F v / ang v * χ v ^ 2) := by ring1
        · rw [indicator_of_notMem hv, indicator_of_notMem hv]
          exact le_of_eq (by ring1)
      have i3 : IntegrableOn (fun x => 3 * (F x / ang x * χ x ^ 2)) B := iN.const_mul 3
      have h3 := integral_mono_of_nonneg (ae_of_all _ k1) ((integrable_indicator_iff hBm).2 i3) (ae_of_all _ k2)
      rw [integral_indicator hBm, integral_const_mul] at h3
      exact h3
    rw [integral_const_mul] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 hK
    linarith only [h1, h4, hen]

private lemma ld_sq {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  first
  | rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h 2

private lemma ld_int_E {M φ : Vec3 → ℝ} {K : ℝ} {m : ℕ} (hMm : Measurable M) (hM0 : ∀ v, 0 ≤ M v) (hφ : Measurable φ)
    (hφb : ∀ v, |φ v| ≤ K * ang v ^ m) (hi : Integrable fun v => ang v ^ (2 * m + 1) * M v) :
    Integrable fun v => ang v * (M v * φ v ^ 2) := by
  first
  | refine (hi.const_mul (K ^ 2)).mono' (lb_ang_meas.mul (hMm.mul (hφ.pow_const 2))).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h1 : 0 ≤ ang v * M v := mul_nonneg (lb_ang_nonneg v) (hM0 v)
    rw [Real.norm_of_nonneg (mul_nonneg (lb_ang_nonneg v) (mul_nonneg (hM0 v) (sq_nonneg _)))]
    calc ang v * (M v * φ v ^ 2) = ang v * M v * φ v ^ 2 := by ring1
      _ ≤ ang v * M v * (K * ang v ^ m) ^ 2 := mul_le_mul_of_nonneg_left (ld_sq (hφb v)) h1
      _ = K ^ 2 * (ang v ^ (2 * m + 1) * M v) := by ring1

private lemma ld_int_N {F χ : Vec3 → ℝ} {l : ℕ} (hFm : Measurable F) (hF0 : ∀ v, 0 ≤ F v) (hχ : Measurable χ)
    (hχb : ∀ v, |χ v| ≤ ang v ^ l) (hi : Integrable fun v => ang v ^ (2 * l) * F v) :
    Integrable fun v => F v / ang v * χ v ^ 2 := by
  first
  | refine hi.mono' ((hFm.div lb_ang_meas).mul (hχ.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h1 : 0 ≤ F v / ang v := div_nonneg (hF0 v) (lb_ang_nonneg v)
    rw [Real.norm_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
    calc F v / ang v * χ v ^ 2 ≤ F v * (ang v ^ l) ^ 2 :=
          mul_le_mul (div_le_self (hF0 v) (lb_one_le_ang v)) (ld_sq (hχb v)) (sq_nonneg _) (hF0 v)
      _ = ang v ^ (2 * l) * F v := by ring1

/-! ### The theorem -/

/-- step (A): the solution `ζ` of the dual equation, cut off outside of the ball. The errors come only from the fast particles. -/
theorem lb_dual (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n l : ℕ) (hl : 4 ≤ l) (hlq : l ≤ q + 4) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → BallOrth R g (P.locGas a V ϑ) → ∀ χ : Vec3 → ℝ, Measurable χ → (∀ v, |χ v| ≤ ang v ^ l) →
        ∃ ζ : Vec3 → ℝ, Measurable ζ ∧ (∀ v ∉ ballB R g, ζ v = 0) ∧ (∀ v, |ζ v| ≤ C * ang v ^ (l - 1)) ∧
          (∫ v, ang v * P.locGas a V ϑ v * ζ v ^ 2) ≤ C * lbN (volume.restrict (ballB R g)) (P.locGas a V ϑ) χ ∧
          |(∫ v in ballB R g, lbG P g a V ϑ v * χ v) + lbI (maxwellian a V ϑ) (lbG P g a V ϑ) (lbD ζ)| ≤ C * (R ^ l * t) := by
  first
  | by_cases hCt : 2 ≤ Ct
    swap
    · exact ⟨1, le_refl _, 0, fun ε R t P g a V ϑ hc => absurd hc.two_le hCt⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨K, hK1, hK⟩ := ld_sol H hCb (m + 1) hl
    obtain ⟨C₀, hC₀, hE⟩ := ld_err hCb hCt m n q hK1
    obtain ⟨A2, _, hA2⟩ := ld_mom hCb (2 * m + 1)
    obtain ⟨A3, _, hA3⟩ := ld_Fmom hCb (2 * (m + 1))
    obtain ⟨L, _, hL⟩ := lb_max hCb
    obtain ⟨L', _, hL'⟩ := lb_locGas hCb
    have hK0 : 0 ≤ K := by linarith only [hK1]
    refine ⟨1 + 9 * K + C₀, by linarith only [hK0, hC₀], 0, ?_⟩
    intro ε R t P g a V ϑ hc hp _ ho χ hχ hχb
    obtain ⟨hMm, hMb⟩ := hL a V ϑ hp
    obtain ⟨hFm, hFb⟩ := hL' P a V ϑ hc.psi_meas hc.psi_one hp
    have hB := lb_ball_meas R g
    have hχ0 : ∀ v, |(ballB R g).indicator χ v| ≤ ang v ^ (m + 1) := by
      intro v
      by_cases hv : v ∈ ballB R g
      · rw [indicator_of_mem hv]
        exact hχb v
      · rw [indicator_of_notMem hv, abs_zero]
        exact pow_nonneg (lb_ang_nonneg v) _
    obtain ⟨φ, hφ, hφb, ⟨α, β₀, β₁, β₂, γ, hsol⟩, hen⟩ := hK a V ϑ hp _ (hχ.indicator hB) hχ0
    have hφb' : ∀ v, |φ v| ≤ K * ang v ^ m := hφb
    have hM0 : ∀ v, 0 ≤ maxwellian a V ϑ v := fun v => (hMb v).1.le
    have hF0 : ∀ v, 0 ≤ P.locGas a V ϑ v := fun v => (hFb v).1.le
    have hFM := fun v => ld_F P a V ϑ v (hc.psi_one v) (hMb v).1
    have hR0 : 0 ≤ R := by linarith only [hc.one_le_R]
    have hRt : 0 ≤ R ^ (m + 1) * t := mul_nonneg (pow_nonneg hR0 _) (lb_t_nonneg hc)
    have hr2 := ld_energy hK0 hB hM0 hF0 (fun v => (hFM v).1) (fun v => (hFM v).2)
      (ld_int_E hMm hM0 hφ hφb' (hA2 a V ϑ hp).1)
      (ld_int_N hFm hF0 hχ hχb (hA3 P a V ϑ hc.psi_meas hc.psi_one hp).1).integrableOn hen
    have hr3 := hE ε R t P g a V ϑ hc hp ho χ φ α β₀ β₁ β₂ γ hφ hφb' hsol
    refine ⟨(ballB R g).indicator φ, hφ.indicator hB, fun v hv => indicator_of_notMem hv _, ?_, ?_, ?_⟩
    · intro v
      have h1 : |(ballB R g).indicator φ v| ≤ K * ang v ^ m := ld_ind_bd hK0 hφb' _ v
      have h2 : K * ang v ^ m ≤ (1 + 9 * K + C₀) * ang v ^ m :=
        mul_le_mul_of_nonneg_right (by linarith only [hK0, hC₀]) (pow_nonneg (lb_ang_nonneg v) m)
      exact h1.trans h2
    · exact hr2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) (lb_norm_nonneg _ (fun v => (hFb v).1) χ))
    · exact hr3.trans (mul_le_mul_of_nonneg_right (by linarith only [hK0]) hRt)

end HilbertExpansion
