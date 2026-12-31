-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomentsAux

import Mathlib.Tactic

@[expose] public section

/-!
# The gas near a reference `M̂ e^ψ` at one point (Section 3.1)

Moments of the gas, the comparison of the entropies relative to `M̂ e^ψ` and to `M̂`, and the bulk of the gas for small entropy.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma mo_bound {K b ε m B δ : ℝ} {q : ℕ} (hb : 0 ≤ b) (hε : ε ∈ Ioc (0 : ℝ) 1) {P : Loc} (hP : P.Adm m B K q b δ ε) (v : Vec3) :
    |P.ψ v| ≤ |K| * 2 ^ q * (ε * (ε ^ (-b)) ^ q) := by
  have hR := one_le_R hb hε
  refine (hP.bound v).trans ?_
  calc K * ε * angCut (ε ^ (-b)) v ^ q ≤ |K| * ε * (2 * ε ^ (-b)) ^ q :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε.1.le) (pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_R hR v) q)
          (pow_nonneg (angCut_nonneg _ _) _) (mul_nonneg (abs_nonneg _) hε.1.le)
    _ = _ := by rw [mul_pow]; ring

/-- The functions `ψ` are small: `|ψ| ≤ η` for every `η > 0`, if `b` is small and then `ε` is small, and `|Δψ| ≤ C ε R^q`. -/
theorem psi_small (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (m B δ : ℝ) (P : Loc), P.Adm m B K q b δ ε →
      (∀ v, |P.ψ v| ≤ η) ∧ ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ η := by
  have hA : 0 < |K| * 2 ^ q + 1 := by positivity
  obtain ⟨ε₀, h0, h⟩ := eps_small (a := 1 / 2) (by norm_num) (show 0 < η / (4 * (|K| * 2 ^ q + 1)) by positivity)
  refine ⟨ε₀, h0, fun ε hε m B δ P hP => ?_⟩
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans h0.2.le⟩
  have h1 : ε * (ε ^ (-b)) ^ q ≤ ε ^ (1 / 2 : ℝ) := by
    have h2 := eps_R_pow (b := b) hε.1 1 q
    rw [pow_one] at h2
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε1.2 (by push_cast; linarith)
  have h3 : ∀ v, |P.ψ v| ≤ η / 4 := by
    intro v
    refine (mo_bound hb.le hε1 hP v).trans ?_
    calc |K| * 2 ^ q * (ε * (ε ^ (-b)) ^ q) ≤ (|K| * 2 ^ q + 1) * (η / (4 * (|K| * 2 ^ q + 1))) :=
          mul_le_mul (by linarith) (h1.trans (h ε hε)) (mul_nonneg hε.1.le (pow_nonneg (Real.rpow_nonneg hε.1.le _) _)) hA.le
      _ = η / 4 := by field_simp
  refine ⟨fun v => (h3 v).trans (by linarith), fun v w σ => ?_⟩
  unfold collDiff
  have a1 := abs_le.mp (h3 (vPost v w σ.1))
  have a2 := abs_le.mp (h3 (wPost v w σ.1))
  have a3 := abs_le.mp (h3 v)
  have a4 := abs_le.mp (h3 w)
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The bound (3.3) for `Δψ` with the powers of the velocities before the collision. -/
theorem collDiff_le (K : ℝ) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ b > (0 : ℝ), ∀ (m B δ : ℝ) (P : Loc), P.Adm m B K q b δ ε →
      ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ C * ε * (angCut (ε ^ (-b)) v ^ q + angCut (ε ^ (-b)) w ^ q) ∧
        |collDiff P.ψ v w σ.1| ≤ C * ε * (ε ^ (-b)) ^ q := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * 2 ^ q + 1 := ⟨_, rfl⟩
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hC1 : 1 ≤ (|K| + 1) * A := one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg K]) hA1
  have hC2 : (|K| + 1) * A ≤ (|K| + 1) * A * (2 * 2 ^ q) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨(|K| + 1) * A * (2 * 2 ^ q), hC1.trans hC2, ?_⟩
  intro ε hε b hb m B δ P hP v w σ
  have hε0 := hε.1
  obtain ⟨p1, p2⟩ := angCut_post (ε ^ (-b)) q v w σ
  obtain ⟨x, hx⟩ : ∃ x, x = angCut (ε ^ (-b)) v ^ q := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = angCut (ε ^ (-b)) w ^ q := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact pow_nonneg (angCut_nonneg _ _) _
  have hz0 : 0 ≤ z := by rw [hz]; exact pow_nonneg (angCut_nonneg _ _) _
  have hbd : ∀ u, |P.ψ u| ≤ |K| * ε * angCut (ε ^ (-b)) u ^ q := fun u => (hP.bound u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le) (pow_nonneg (angCut_nonneg _ _) _))
  rw [← hx, ← hz] at p1 p2
  have hKε : 0 ≤ |K| * ε := by positivity
  have b1 := (hbd (vPost v w σ.1)).trans (mul_le_mul_of_nonneg_left p1 hKε)
  have b2 := (hbd (wPost v w σ.1)).trans (mul_le_mul_of_nonneg_left p2 hKε)
  have b3 := hbd v
  have b4 := hbd w
  rw [← hx] at b3
  rw [← hz] at b4
  have h1 : |collDiff P.ψ v w σ.1| ≤ |K| * ε * (A * (x + z)) := by
    unfold collDiff
    have c1 := abs_le.mp b1
    have c2 := abs_le.mp b2
    have c3 := abs_le.mp b3
    have c4 := abs_le.mp b4
    have h5 : |K| * ε * (A * (x + z)) = |K| * ε * (2 ^ q * (x + z)) + |K| * ε * (2 ^ q * (x + z)) + |K| * ε * x + |K| * ε * z := by rw [hA]; ring
    rw [h5, abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]
  have h2 : |K| * ε * (A * (x + z)) ≤ (|K| + 1) * A * ε * (x + z) := by
    have : 0 ≤ A * ε * (x + z) := by positivity
    nlinarith
  rw [← hx, ← hz]
  constructor
  · refine h1.trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hε0.le) (by positivity)
  · refine h1.trans (h2.trans ?_)
    have hR := one_le_R hb.le hε
    have hxR : x ≤ 2 ^ q * (ε ^ (-b)) ^ q := by rw [hx, ← mul_pow]; exact pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_R hR v) q
    have hzR : z ≤ 2 ^ q * (ε ^ (-b)) ^ q := by rw [hz, ← mul_pow]; exact pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_R hR w) q
    calc (|K| + 1) * A * ε * (x + z) ≤ (|K| + 1) * A * ε * (2 ^ q * (ε ^ (-b)) ^ q + 2 ^ q * (ε ^ (-b)) ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add hxR hzR) (by positivity)
      _ = _ := by ring

/-! ### The two references -/

private lemma mo_rel {g M s : ℝ} (hg : 0 ≤ g) (hM : 0 < M) :
    relDensity g (M * Real.exp s) = relDensity g M - g * s + M * Real.exp s - M := by
  unfold relDensity
  rcases eq_or_lt_of_le hg with h0 | h0
  · rw [← h0]; simp
  · rw [← div_div, Real.log_div (div_pos h0 hM).ne' (Real.exp_pos s).ne', Real.log_exp]
    ring

/-- The two entropies at one velocity. -/
private lemma mo_two {g M s : ℝ} (hg : 0 ≤ g) (hM : 0 < M) (hs : |s| ≤ 1) :
    relDensity g M ≤ 2 * relDensity g (M * Real.exp s) + 18 * (M * s ^ 2) ∧
      relDensity g (M * Real.exp s) ≤ 2 * relDensity g M + 18 * (M * s ^ 2) := by
  have he := Real.exp_pos s
  have hG : 0 < M * Real.exp s := mul_pos hM he
  have hr := mo_rel (s := s) hg hM
  have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
  have h1 := young_rel hg hG (abs_nonneg s)
  have h2 := young_rel hg hM (abs_nonneg s)
  have h3 := exp_rem_abs (x := |s|) (by rw [abs_abs]; exact hs)
  have h4 := exp_rem_abs hs
  rw [hs2] at h3
  have h5 := (abs_le.mp h3).2
  obtain ⟨h6, h7⟩ := abs_le.mp h4
  have hexp : Real.exp s ≤ 3 := by
    have := Real.exp_le_exp.mpr ((le_abs_self s).trans hs)
    linarith [Real.exp_one_lt_d9]
  have hMs : 0 ≤ M * s ^ 2 := by positivity
  have h8 : M * (Real.exp |s| - 1 - |s|) ≤ 3 * (M * s ^ 2) := by nlinarith
  have h9 : M * Real.exp s * (Real.exp |s| - 1 - |s|) ≤ 9 * (M * s ^ 2) := by
    have h10 : 0 ≤ Real.exp |s| - 1 - |s| := by linarith [Real.add_one_le_exp |s|]
    calc M * Real.exp s * (Real.exp |s| - 1 - |s|) ≤ M * 3 * (3 * s ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left hexp hM.le) h5 h10 (by positivity)
      _ = _ := by ring
  have c1 : (g - M * Real.exp s) * s ≤ |s| * |g - M * Real.exp s| := by rw [mul_comm]; rw [← abs_mul]; exact le_abs_self _
  have c2 : -((g - M) * s) ≤ |s| * |g - M| := by
    rw [← abs_mul, mul_comm (g - M) s]
    exact neg_le_abs _
  have h11 : M * Real.exp s * s - M * Real.exp s + M ≤ 9 * (M * s ^ 2) := by
    have h12 : Real.exp s * s - Real.exp s + 1 ≤ 9 * s ^ 2 := by
      -- `e^s s - e^s + 1 = s (e^s - 1 - s) + s² - (e^s - 1 - s)`
      have h13 : s * (Real.exp s - 1 - s) ≤ 3 * s ^ 2 := by
        calc s * (Real.exp s - 1 - s) ≤ |s| * |Real.exp s - 1 - s| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ 1 * (3 * s ^ 2) := mul_le_mul hs h4 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      nlinarith [sq_nonneg s]
    calc _ = M * (Real.exp s * s - Real.exp s + 1) := by ring
      _ ≤ M * (9 * s ^ 2) := mul_le_mul_of_nonneg_left h12 hM.le
      _ = _ := by ring
  have h14 : M * (Real.exp s - 1 - s) ≤ 3 * (M * s ^ 2) := by nlinarith
  constructor
  · linarith
  · nlinarith

private lemma mo_sq_int {m B K : ℝ} (hm : 0 < m) (q : ℕ) : ∃ A > (0 : ℝ), ∀ (b δ ε : ℝ) (P : Loc), 0 < ε → P.Adm m B K q b δ ε →
    Integrable (fun v => P.S.gas v * P.ψ v ^ 2) ∧ (∫ v, P.S.gas v * P.ψ v ^ 2) ≤ A * ε ^ 2 := by
  obtain ⟨A, hA, h⟩ := gauss_moment (B := B) hm (2 * q)
  refine ⟨K ^ 2 * A + 1, by positivity, fun b δ ε P hε hP => ?_⟩
  obtain ⟨h1, h2⟩ := h P.S hP.box
  have h3 : ∀ v, P.S.gas v * P.ψ v ^ 2 ≤ K ^ 2 * ε ^ 2 * (ang v ^ (2 * q) * P.S.gas v) := by
    intro v
    have hg := gas_nonneg hm hP.box v
    have h4 : P.ψ v ^ 2 ≤ K ^ 2 * ε ^ 2 * ang v ^ (2 * q) := by
      have h5 : |P.ψ v| ≤ |K| * ε * ang v ^ q := (hP.bound v).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le)
        (pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_ang _ _) q) (pow_nonneg (angCut_nonneg _ _) _) (by positivity))
      calc P.ψ v ^ 2 = |P.ψ v| ^ 2 := (sq_abs _).symm
        _ ≤ (|K| * ε * ang v ^ q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        _ = _ := by rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm q 2]
    calc _ ≤ P.S.gas v * (K ^ 2 * ε ^ 2 * ang v ^ (2 * q)) := mul_le_mul_of_nonneg_left h4 hg.le
      _ = _ := by ring
  have h6 : Integrable fun v => P.S.gas v * P.ψ v ^ 2 := by
    refine (h1.const_mul (K ^ 2 * ε ^ 2)).mono' ((SFlow.gas_meas _).mul (hP.meas.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gas_nonneg hm hP.box v).le (sq_nonneg _))]
    exact h3 v
  refine ⟨h6, (integral_mono h6 (h1.const_mul _) h3).trans ?_⟩
  rw [integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K ^ 2 * ε ^ 2), sq_nonneg ε]

/-- `M̂ e^ψ` is a velocity distribution with a finite norm, and lies between two multiples of `M̂`. -/
theorem loc_gas_facts {m B : ℝ} (hm : 0 < m) {P : Loc} (hS : P.S.InBox m B) (hψm : Measurable P.ψ) (hψ : ∀ v, |P.ψ v| ≤ 1) :
    VelFin P.gas ∧ (∀ v, 0 < P.gas v) ∧ (∀ v, P.gas v ≤ 3 * P.S.gas v) ∧ ∀ v, P.S.gas v ≤ 3 * P.gas v := by
  have hg := gas_nonneg hm hS
  have h1 : ∀ v, Real.exp (P.ψ v) ≤ 3 := fun v => by
    have := Real.exp_le_exp.mpr ((le_abs_self _).trans (hψ v))
    linarith [Real.exp_one_lt_d9]
  have h2 : ∀ v, 1 ≤ 3 * Real.exp (P.ψ v) := fun v => by
    have h3 := Real.exp_le_exp.mpr ((neg_le_abs _).trans (hψ v))
    have h4 : Real.exp (P.ψ v) * Real.exp (-P.ψ v) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 := Real.exp_pos (P.ψ v)
    have h6 : Real.exp (-P.ψ v) ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have h3 : ∀ v, P.gas v ≤ 3 * P.S.gas v := fun v => by
    unfold Loc.gas
    calc _ ≤ P.S.gas v * 3 := mul_le_mul_of_nonneg_left (h1 v) (hg v).le
      _ = _ := mul_comm _ _
  refine ⟨?_, fun v => mul_pos (hg v) (Real.exp_pos _), h3, fun v => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 7 P.S.ρ P.S.θ (P.S.u • e1) (by norm_num) (SFlow.inBox_ρ_pos hm hS) (SFlow.inBox_θ_pos hm hS)
    refine ⟨7, by norm_num, 3 * K, (SFlow.gas_meas _).mul (Real.measurable_exp.comp hψm), fun v => (mul_pos (hg v) (Real.exp_pos _)).le, ?_⟩
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)
    have hpos : 0 < P.gas v := mul_pos (hg v) (Real.exp_pos _)
    rw [abs_of_pos hpos]
    change ang v ^ (7 : ℝ) * (P.S.gas v * Real.exp (P.ψ v)) ≤ 3 * K
    calc ang v ^ (7 : ℝ) * (P.S.gas v * Real.exp (P.ψ v)) ≤ ang v ^ (7 : ℝ) * (3 * P.S.gas v) :=
          mul_le_mul_of_nonneg_left (h3 v) (Real.rpow_nonneg (ang_pos v).le _)
      _ = 3 * (ang v ^ (7 : ℝ) * P.S.gas v) := by ring
      _ ≤ 3 * K := mul_le_mul_of_nonneg_left (hK v) (by norm_num)
  · unfold Loc.gas
    calc P.S.gas v = P.S.gas v * 1 := (mul_one _).symm
      _ ≤ P.S.gas v * (3 * Real.exp (P.ψ v)) := mul_le_mul_of_nonneg_left (h2 v) (hg v).le
      _ = _ := by ring

/-- The entropy relative to `M̂ e^ψ`: integrable, not negative, and the comparison with factors two. -/
theorem loc_entropy {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ A > (0 : ℝ), ∀ (b δ ε : ℝ) (P : Loc), 0 < ε → P.Adm m B K q b δ ε → (∀ v, |P.ψ v| ≤ 1) → ∀ g : Vec3 → ℝ, VelFin g →
      Integrable (fun v => relDensity (g v) (P.gas v)) ∧ 0 ≤ velEnt g P.gas ∧
      velEnt g P.S.gas ≤ 2 * velEnt g P.gas + A * ε ^ 2 ∧ velEnt g P.gas ≤ 2 * velEnt g P.S.gas + A * ε ^ 2 := by
  obtain ⟨A, hA, hsq⟩ := mo_sq_int (B := B) (K := K) hm q
  refine ⟨18 * A, by positivity, fun b δ ε P hε hP hψ g hg => ?_⟩
  obtain ⟨s1, s2⟩ := hsq b δ ε P hε hP
  obtain ⟨f1, f2, -, -⟩ := loc_gas_facts hm hP.box hP.meas hψ
  have hM := gas_nonneg hm hP.box
  obtain ⟨i1, -, -⟩ := velEnt_facts hm hP.box hg
  have hgi : Integrable g := hg.integrable
  have i2 : Integrable fun v => g v * P.ψ v := by
    refine hgi.norm.mono' (hg.meas.mul hP.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hψ v)
  have iM : Integrable P.S.gas := (velFin_gas (SFlow.inBox_ρ_pos hm hP.box) (SFlow.inBox_θ_pos hm hP.box)).integrable
  have i3 : Integrable fun v => relDensity (g v) (P.gas v) := by
    refine (((i1.sub i2).add f1.integrable).sub iM).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold Loc.gas
    rw [mo_rel (hg.nonneg v) (hM v)]
  refine ⟨i3, integral_nonneg fun v => relEntropy_integrand_nonneg (hg.nonneg v) (f2 v), ?_, ?_⟩
  · have h1 : velEnt g P.S.gas ≤ ∫ v, (2 * relDensity (g v) (P.gas v) + 18 * (P.S.gas v * P.ψ v ^ 2)) :=
      integral_mono i1 ((i3.const_mul 2).add (s1.const_mul 18)) fun v => (mo_two (hg.nonneg v) (hM v) (hψ v)).1
    rw [integral_add (i3.const_mul 2) (s1.const_mul 18), integral_const_mul, integral_const_mul] at h1
    unfold velEnt at h1 ⊢
    linarith
  · have h1 : velEnt g P.gas ≤ ∫ v, (2 * relDensity (g v) (P.S.gas v) + 18 * (P.S.gas v * P.ψ v ^ 2)) :=
      integral_mono i3 ((i1.const_mul 2).add (s1.const_mul 18)) fun v => (mo_two (hg.nonneg v) (hM v) (hψ v)).2
    rw [integral_add (i1.const_mul 2) (s1.const_mul 18), integral_const_mul, integral_const_mul] at h1
    unfold velEnt at h1 ⊢
    linarith

/-- (3.2) and the comparison of the two entropies. -/
theorem loc_moments {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, VelFin g →
      Integrable (fun v => relDensity (g v) (P.gas v)) ∧ 0 ≤ velEnt g P.gas ∧
      (∫ v, ang v ^ 2 * |g v - P.gas v|) ≤ C * (velEnt g P.gas + Real.sqrt (velEnt g P.gas)) ∧
      (∫ v, ang v ^ 2 * g v) ≤ C * (1 + velEnt g P.gas) ∧
      (∀ R ≥ (0 : ℝ), (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤ C * velEnt g P.gas + C * Real.exp (-(C⁻¹ * R ^ 2))) ∧
      velEnt g P.S.gas ≤ C * (velEnt g P.gas + ε ^ 2) ∧ velEnt g P.gas ≤ C * (velEnt g P.S.gas + ε ^ 2) := by
  obtain ⟨ε₀, hε₀, hψ⟩ := psi_small K q hb hbq one_pos
  obtain ⟨A₁, hA₁, hent⟩ := loc_entropy (B := B) hm K q
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A₂, hA₂, hgb⟩ := gauss_bound (B := B) hm 4
  obtain ⟨A₃, hA₃, hmo⟩ := gauss_moment (B := B) hm 2
  have hs0 := hs₀.1
  have hsi : 1 < s₀⁻¹ := (one_lt_inv₀ hs0).mpr hs₀.2
  -- the constant in Young's inequality, and the one for the tail
  obtain ⟨Cy, hCy⟩ : ∃ Cy, Cy = s₀⁻¹ + 3 * A₂ := ⟨_, rfl⟩
  have hCy1 : 1 ≤ Cy := by rw [hCy]; linarith
  have hCy0 : 0 < Cy := by linarith
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = 8 * θ₂ := ⟨_, rfl⟩
  have hN : 0 < (2 * Real.pi * θ₂) ^ (-(3 : ℝ) / 2) := by positivity
  have hN' : 0 < (2 * Real.pi * (2 * θ₂)) ^ (-(3 : ℝ) / 2) := by positivity
  obtain ⟨Nq, hNq⟩ : ∃ Nq, Nq = (2 * Real.pi * θ₂) ^ (-(3 : ℝ) / 2) / (2 * Real.pi * (2 * θ₂)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hNq0 : 0 < Nq := by rw [hNq]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * Cy + (6 * Cy + 3 * A₃ + 1) + (s₀⁻¹ + s₀⁻¹ * (3 * A₂ * Nq) + T₀) + (2 + A₁) := ⟨_, rfl⟩
  have hsp : 0 < s₀⁻¹ * (3 * A₂ * Nq) := by positivity
  have hT0 : 0 < T₀ := by rw [hT₀]; positivity
  have c1 : 2 * Cy ≤ C := by rw [hC]; linarith
  have c2 : 6 * Cy + 3 * A₃ + 1 ≤ C := by rw [hC]; linarith
  have c3 : s₀⁻¹ ≤ C := by rw [hC]; linarith
  have c4 : s₀⁻¹ * (3 * A₂ * Nq) ≤ C := by rw [hC]; linarith
  have c5 : T₀ ≤ C := by rw [hC]; linarith
  have c6 : 2 + A₁ ≤ C := by rw [hC]; linarith
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC1, ε₀, hε₀, fun ε hε δ P hP g hg => ?_⟩
  have hψ1 := (hψ ε hε m B δ P hP).1
  obtain ⟨i1, e0, h1, h2⟩ := hent b δ ε P hε.1 hP hψ1 g hg
  obtain ⟨f1, f2, f3, -⟩ := loc_gas_facts hm hP.box hP.meas hψ1
  obtain ⟨e, he⟩ : ∃ e, e = velEnt g P.gas := ⟨_, rfl⟩
  have hM := gas_nonneg hm hP.box
  have hang2 : ∀ v : Vec3, |(fun v => ang v ^ 2) v| ≤ 1 * ang v ^ 2 := fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)]
  have j1 : Integrable fun v => ang v ^ 2 * g v := velFin_int hg (ec_ang_meas.pow_const 2) zero_le_one hang2
  have j2 : Integrable fun v => ang v ^ 2 * P.gas v := velFin_int f1 (ec_ang_meas.pow_const 2) zero_le_one hang2
  have j3 : Integrable fun v => ang v ^ 2 * |g v - P.gas v| := by
    refine ((j1.sub j2).norm).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  -- the Gaussian error in Young's inequality
  have hyg : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ v, P.gas v * (Real.exp (s * ang v ^ 2) - 1 - s * ang v ^ 2) ≤ 3 * A₂ * s ^ 2 * maxwellian 1 0 θ₂ v := by
    intro s hs v
    have ha := sq_nonneg (ang v)
    have h3 := exp_rem_le (mul_nonneg hs.1 ha)
    have h4 : Real.exp (s * ang v ^ 2) ≤ Real.exp (s₀ * ang v ^ 2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 ha)
    calc P.gas v * (Real.exp (s * ang v ^ 2) - 1 - s * ang v ^ 2) ≤ 3 * P.S.gas v * ((s * ang v ^ 2) ^ 2 * Real.exp (s₀ * ang v ^ 2)) := by
          refine mul_le_mul (f3 v) (h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))) ?_ (mul_nonneg (by norm_num) (hM v).le)
          linarith [Real.add_one_le_exp (s * ang v ^ 2)]
      _ = 3 * s ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * P.S.gas v) := by ring
      _ ≤ 3 * s ^ 2 * (A₂ * maxwellian 1 0 θ₂ v) := mul_le_mul_of_nonneg_left (hgb P.S hP.box v) (by positivity)
      _ = _ := by ring
  have hw : (∫ v, ang v ^ 2 * |g v - P.gas v|) ≤ 2 * Cy * (e + Real.sqrt e) := by
    refine young_opt hCy1 (by rw [he]; exact e0) fun s hs => ?_
    have hss : s ≤ s₀ := hs.2.trans (by rw [inv_le_comm₀ hCy0 hs0, hCy]; linarith)
    rw [← integral_const_mul]
    calc (∫ v, s * (ang v ^ 2 * |g v - P.gas v|)) ≤ ∫ v, (relDensity (g v) (P.gas v) + 3 * A₂ * s ^ 2 * maxwellian 1 0 θ₂ v) := by
          refine integral_mono (j3.const_mul s) (i1.add ((gauss_int hθ₂).const_mul _)) fun v => ?_
          have h3 := young_rel (hg.nonneg v) (f2 v) (mul_nonneg hs.1 (sq_nonneg (ang v)))
          have h4 := hyg s ⟨hs.1, hss⟩ v
          change s * (ang v ^ 2 * |g v - P.gas v|) ≤ _
          rw [← mul_assoc]
          linarith
      _ = e + 3 * A₂ * s ^ 2 := by
          rw [integral_add i1 ((gauss_int hθ₂).const_mul _), integral_const_mul, gauss_mass hθ₂, mul_one, he]; rfl
      _ ≤ e + Cy * s ^ 2 := by
          have : 3 * A₂ ≤ Cy := by rw [hCy]; linarith
          linarith [mul_le_mul_of_nonneg_right this (sq_nonneg s)]
  have he0 : 0 ≤ e := by rw [he]; exact e0
  have hq0 := Real.sqrt_nonneg e
  have hq1 : Real.sqrt e ≤ 1 + e := by nlinarith [Real.sq_sqrt he0, sq_nonneg (Real.sqrt e - 1)]
  rw [← he] at h1 h2
  rw [← he]
  refine ⟨i1, he0, hw.trans (mul_le_mul_of_nonneg_right c1 (by positivity)), ?_, ?_, ?_, ?_⟩
  · -- the energy
    have h3 : (∫ v, ang v ^ 2 * g v) ≤ (∫ v, ang v ^ 2 * |g v - P.gas v|) + ∫ v, ang v ^ 2 * P.gas v := by
      rw [← integral_add j3 j2]
      refine integral_mono j1 (j3.add j2) fun v => ?_
      have := le_abs_self (g v - P.gas v)
      change ang v ^ 2 * g v ≤ ang v ^ 2 * |g v - P.gas v| + ang v ^ 2 * P.gas v
      nlinarith [sq_nonneg (ang v)]
    have h4 : (∫ v, ang v ^ 2 * P.gas v) ≤ 3 * A₃ := by
      obtain ⟨k1, k2⟩ := hmo P.S hP.box
      calc (∫ v, ang v ^ 2 * P.gas v) ≤ ∫ v, 3 * (ang v ^ 2 * P.S.gas v) := integral_mono j2 (k1.const_mul 3) fun v => by
              have := mul_le_mul_of_nonneg_left (f3 v) (sq_nonneg (ang v))
              change ang v ^ 2 * P.gas v ≤ 3 * (ang v ^ 2 * P.S.gas v)
              linarith
        _ ≤ 3 * A₃ := by rw [integral_const_mul]; linarith
    have h5 : 2 * Cy * (e + Real.sqrt e) ≤ 2 * Cy * (1 + 2 * e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (6 * Cy + 3 * A₃ + 1) * (1 + e) ≤ C * (1 + e) := mul_le_mul_of_nonneg_right c2 (by linarith)
    nlinarith [mul_nonneg hCy0.le he0, mul_nonneg hA₃.le he0]
  · -- the tail
    intro R hR
    have hset : MeasurableSet {v : Vec3 | R ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
    have h3 : ∀ v ∈ {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v ≤ s₀⁻¹ * relDensity (g v) (P.gas v) +
        s₀⁻¹ * (3 * A₂ * Nq * Real.exp (-(T₀⁻¹ * R ^ 2))) * maxwellian 1 0 (2 * θ₂) v := by
      intro v hv
      have ha : 1 ≤ ang v ^ 2 := one_le_ang_sq v
      have hsa : 0 ≤ s₀ * ang v ^ 2 := by positivity
      have h4 := young_rel (hg.nonneg v) (f2 v) hsa
      have h5 : s₀ * ang v ^ 2 * (g v - P.gas v) ≤ s₀ * ang v ^ 2 * |g v - P.gas v| := mul_le_mul_of_nonneg_left (le_abs_self _) hsa
      have h6 : s₀ * ang v ^ 2 * g v ≤ relDensity (g v) (P.gas v) + P.gas v * Real.exp (s₀ * ang v ^ 2) := by nlinarith [f2 v]
      have h7 : P.gas v * Real.exp (s₀ * ang v ^ 2) ≤ 3 * A₂ * maxwellian 1 0 θ₂ v := by
        have h8 : (1 : ℝ) ≤ ang v ^ 4 := one_le_pow₀ (one_le_ang v)
        calc P.gas v * Real.exp (s₀ * ang v ^ 2) ≤ 3 * P.S.gas v * Real.exp (s₀ * ang v ^ 2) := mul_le_mul_of_nonneg_right (f3 v) (Real.exp_pos _).le
          _ = 3 * (1 * Real.exp (s₀ * ang v ^ 2) * P.S.gas v) := by ring
          _ ≤ 3 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * P.S.gas v) := by
              have := (hM v).le
              gcongr
          _ ≤ 3 * (A₂ * maxwellian 1 0 θ₂ v) := mul_le_mul_of_nonneg_left (hgb P.S hP.box v) (by norm_num)
          _ = _ := by ring
      have h9 : maxwellian 1 0 θ₂ v ≤ Nq * Real.exp (-(T₀⁻¹ * R ^ 2)) * maxwellian 1 0 (2 * θ₂) v := by
        have h10 : maxwellian 1 0 θ₂ v = Nq * Real.exp (-(‖v‖ ^ 2 / (4 * θ₂))) * maxwellian 1 0 (2 * θ₂) v := by
          unfold maxwellian
          rw [hNq, sub_zero, one_mul, one_mul]
          have h11 : Real.exp (-‖v‖ ^ 2 / (2 * θ₂)) = Real.exp (-(‖v‖ ^ 2 / (4 * θ₂))) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * θ₂))) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [h11]
          field_simp
        rw [h10]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNq0.le) (maxwellian_pos one_pos (by positivity) _ _).le
        have h12 : R ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hR hv 2
        rw [neg_le_neg_iff, hT₀, inv_mul_eq_div]
        calc R ^ 2 / (8 * θ₂) ≤ ‖v‖ ^ 2 / (8 * θ₂) := div_le_div_of_nonneg_right h12 (by positivity)
          _ ≤ ‖v‖ ^ 2 / (4 * θ₂) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h13 : ang v ^ 2 * g v = s₀⁻¹ * (s₀ * ang v ^ 2 * g v) := by field_simp
      rw [h13]
      have h14 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add le_rfl (h7.trans (mul_le_mul_of_nonneg_left h9 (by positivity))))) (inv_pos.mpr hs0).le
      refine h14.trans (le_of_eq ?_)
      ring
    have k1 : Integrable fun v => s₀⁻¹ * relDensity (g v) (P.gas v) := i1.const_mul _
    have k2 : Integrable fun v => s₀⁻¹ * (3 * A₂ * Nq * Real.exp (-(T₀⁻¹ * R ^ 2))) * maxwellian 1 0 (2 * θ₂) v := (gauss_int (by positivity)).const_mul _
    have hrel : ∀ v, 0 ≤ relDensity (g v) (P.gas v) := fun v => relEntropy_integrand_nonneg (hg.nonneg v) (f2 v)
    calc (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, (s₀⁻¹ * relDensity (g v) (P.gas v) +
          s₀⁻¹ * (3 * A₂ * Nq * Real.exp (-(T₀⁻¹ * R ^ 2))) * maxwellian 1 0 (2 * θ₂) v) :=
          setIntegral_mono_on j1.integrableOn (k1.add k2).integrableOn hset h3
      _ ≤ ∫ v, (s₀⁻¹ * relDensity (g v) (P.gas v) + s₀⁻¹ * (3 * A₂ * Nq * Real.exp (-(T₀⁻¹ * R ^ 2))) * maxwellian 1 0 (2 * θ₂) v) := by
          refine setIntegral_le_integral (k1.add k2) (Eventually.of_forall fun v => ?_)
          have := (maxwellian_pos one_pos (by positivity : 0 < 2 * θ₂) (0 : Vec3) v).le
          have h15 := hrel v
          change 0 ≤ s₀⁻¹ * relDensity (g v) (P.gas v) + s₀⁻¹ * (3 * A₂ * Nq * Real.exp (-(T₀⁻¹ * R ^ 2))) * maxwellian 1 0 (2 * θ₂) v
          positivity
      _ = s₀⁻¹ * e + s₀⁻¹ * (3 * A₂ * Nq) * Real.exp (-(T₀⁻¹ * R ^ 2)) := by
          rw [integral_add k1 k2, integral_const_mul, integral_const_mul, gauss_mass (by positivity), he]
          unfold velEnt
          ring
      _ ≤ C * e + C * Real.exp (-(C⁻¹ * R ^ 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right c3 he0) (mul_le_mul c4 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hC0.le)
          rw [neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hT0 c5) (sq_nonneg _)
  · nlinarith [mul_nonneg hA₁.le he0, sq_nonneg ε, mul_le_mul_of_nonneg_right c6 (add_nonneg he0 (sq_nonneg ε))]
  · have h3 : 0 ≤ velEnt g P.S.gas := (velEnt_facts hm hP.box hg).2.1
    nlinarith [mul_nonneg hA₁.le h3, sq_nonneg ε, mul_le_mul_of_nonneg_right c6 (add_nonneg h3 (sq_nonneg ε))]

/-- The gas with `𝖾 < κ₀`: density and radius of the bulk lie between two constants, the center of the bulk is bounded, and `ψ = 0` for
`|v - U_b| ≥ ½ R r_b`, if `δ` is small. The numbers `κ₀`, `δ₀` and `Kn` depend only on the box. -/
theorem loc_near {m B : ℝ} (hm : 0 < m) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ Kn ≥ (1 : ℝ), ∀ (K : ℝ) (q : ℕ) (b : ℝ), 0 < b → b * q ≤ 1 / 2 →
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, VelFin g →
        velEnt g P.gas < κ₀ →
          (Kn⁻¹ ≤ dens g ∧ dens g ≤ Kn) ∧ (Kn⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ Kn) ∧ ‖bulkCenter g‖ ≤ Kn ∧
          ∀ v, 1 / 2 * ε ^ (-b) * bulkRadius g ≤ ‖v - bulkCenter g‖ → P.ψ v = 0 := by
  obtain ⟨κ, hκ, Kn, hKn, hnear⟩ := near_params (B := B) hm
  have hKn0 : 0 < Kn := by linarith
  refine ⟨κ / 4, ⟨by linarith [hκ.1], by linarith [hκ.2, hκ.1]⟩, 1 / (8 * Kn), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, Kn, hKn, ?_⟩
  intro K q b hb hbq
  obtain ⟨e₁, he₁, hψ⟩ := psi_small K q hb hbq one_pos
  obtain ⟨A, hA, hent⟩ := loc_entropy (B := B) hm K q
  obtain ⟨e₂, he₂, hsm⟩ := eps_small (a := 2) (by norm_num) (show 0 < κ / (4 * A) by have := hκ.1; positivity)
  obtain ⟨e₃, he₃, hlarge⟩ := R_large hb (4 * Kn * (Kn + |B|))
  refine ⟨min e₁ (min e₂ e₃), ⟨lt_min he₁.1 (lt_min he₂.1 he₃.1), (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε hε δ hδ P hP g hg he
  have hψ1 := (hψ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ m B δ P hP).1
  have h1 := (hent b δ ε P hε.1 hP hψ1 g hg).2.2.1
  have h2 := hsm ε ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  rw [Real.rpow_two] at h2
  have h3 : A * ε ^ 2 ≤ κ / 4 := by
    calc A * ε ^ 2 ≤ A * (κ / (4 * A)) := mul_le_mul_of_nonneg_left h2 hA.le
      _ = κ / 4 := by field_simp
  obtain ⟨n1, n2, n3, -, -⟩ := hnear P.S hP.box g hg (by linarith [hκ.1])
  refine ⟨n1, n2, n3, fun v hv => hP.far v ?_⟩
  have hR := hlarge ε ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hR0 : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε.1 _
  obtain ⟨R, hRd⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRd] at hR hR0 hv ⊢
  have h4 : ‖P.S.u • e1‖ ≤ |B| := by
    rw [norm_smul, EntAux.e1_norm, mul_one, Real.norm_eq_abs]
    exact hP.box.2.2.1.trans (le_abs_self _)
  have h5 : ‖v - bulkCenter g‖ ≤ ‖v - P.S.u • e1‖ + (|B| + Kn) := by
    have h6 : v - bulkCenter g = (v - P.S.u • e1) + (P.S.u • e1 - bulkCenter g) := by abel
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add h4 n3)))
  have h7 : 1 / 2 * R * Kn⁻¹ ≤ 1 / 2 * R * bulkRadius g := mul_le_mul_of_nonneg_left n2.1 (by positivity)
  have h8 : 2 * δ * R ≤ 1 / 4 * R * Kn⁻¹ := by
    calc 2 * δ * R ≤ 2 * (1 / (8 * Kn)) * R := by have := hδ.2; gcongr
      _ = 1 / 4 * R * Kn⁻¹ := by field_simp; ring
  have h9 : Kn + |B| ≤ 1 / 4 * R * Kn⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hKn0]
    linarith
  linarith

end HilbertExpansion
