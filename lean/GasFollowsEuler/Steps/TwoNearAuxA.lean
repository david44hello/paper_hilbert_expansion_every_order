-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.LinInverseAuxF

public import GasFollowsEuler.Steps.CorrLinearAux

public import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

@[expose] public section

/-!
# Near equilibrium: the dual equation

For a Maxwellian with parameters in a box the equation `𝓛_M φ = F` has a solution up to a polynomial in the null space, with bounds
that depend only on the box. The solution is cut off at the ball `|v| ≤ R`.
-/

namespace GasFollowsEuler.NearDual

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.CorrAux GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The change to the units of the Maxwellian -/

lemma ang_map {K : ℝ} (hK : 1 ≤ K) {U : Vec3} {r : ℝ} (hU : ‖U‖ ≤ K) (hr0 : 0 ≤ r) (hr : r ≤ K) (z : Vec3) :
    ang (r • z + U) ≤ 3 * K * ang z := by
  have h1 : ‖r • z + U‖ ≤ K * ‖z‖ + K := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hU)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg z)
  have h2 : ang (r • z + U) ≤ 1 + ‖r • z + U‖ := by
    have := ang_sq (r • z + U)
    nlinarith [norm_nonneg (r • z + U), one_le_ang (r • z + U)]
  have h3 := norm_le_ang z
  have h4 := one_le_ang z
  nlinarith

lemma max_scaled {ρ α θ r : ℝ} (hr : 0 < r) (hθ : 0 < θ) (Uc U z : Vec3) :
    r ^ 3 * maxwellian (ρ * α) (Uc + r • U) (r ^ 2 * θ) (Uc + r • z) = ρ * maxwellian α U θ z := by
  have h1 : Uc + r • z - (Uc + r • U) = r • (z - U) := by rw [smul_sub]; abel
  have h2 : (2 * Real.pi * (r ^ 2 * θ)) ^ (-(3 : ℝ) / 2) = (r ^ 3)⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
    rw [show 2 * Real.pi * (r ^ 2 * θ) = r ^ 2 * (2 * Real.pi * θ) by ring, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le]
    norm_num
  unfold maxwellian
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h3 : -(r * ‖z - U‖) ^ 2 / (2 * (r ^ 2 * θ)) = -‖z - U‖ ^ 2 / (2 * θ) := by field_simp
  first
    | rw [h3]; field_simp
    | (have h4 : -((r * ‖z - U‖) ^ 2 / (2 * (r ^ 2 * θ))) = -(‖z - U‖ ^ 2 / (2 * θ)) := by field_simp
       rw [h4]; field_simp)

lemma max_map (a : ℝ) {lam : ℝ} (hl : 0 < lam) (U z : Vec3) :
    maxwellian a U (lam ^ 2) (lam • z + U) = a / lam ^ 3 * stdGas z := by
  have h := max_scaled (ρ := a) (α := 1) hl one_pos U 0 z
  rw [smul_zero, add_zero, mul_one, mul_one, add_comm U] at h
  have h3 : 0 < lam ^ 3 := by positivity
  change _ = a / lam ^ 3 * maxwellian 1 0 1 z
  rw [div_mul_eq_mul_div, eq_div_iff h3.ne', ← h]
  ring

lemma linL_smul (c : ℝ) (M k : Vec3 → ℝ) (v : Vec3) : linL (fun w => c * M w) k v = c * linL M k v := by
  unfold linL
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  ring

/-- The linear operator of a Maxwellian in the units of this Maxwellian. -/
lemma linL_std (a : ℝ) {lam : ℝ} (hl : 0 < lam) (U : Vec3) (k : Vec3 → ℝ) (z : Vec3) :
    linL (maxwellian a U (lam ^ 2)) k (lam • z + U) = a * lam * linL stdGas (fun w => k (lam • w + U)) z := by
  rw [linL_map _ _ hl]
  have e : (fun w => maxwellian a U (lam ^ 2) (lam • w + U)) = fun w => a / lam ^ 3 * stdGas w := funext fun w => max_map a hl U w
  rw [e, linL_smul]
  field_simp

lemma map_inv {lam : ℝ} (hl : 0 < lam) (U v : Vec3) : lam • (lam⁻¹ • (v - U)) + U = v := by
  rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul, sub_add_cancel]

lemma inv_map {lam : ℝ} (hl : 0 < lam) (U z : Vec3) : lam⁻¹ • (lam • z + U - U) = z := by
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

/-- The parameters of the box in the units of the Maxwellian. -/
lemma box_lam {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : ParBox P a U θ) :
    0 < Real.sqrt θ ∧ Real.sqrt θ ^ 2 = θ ∧ Real.sqrt θ ≤ P ∧ P⁻¹ ≤ Real.sqrt θ ∧ 0 < a := by
  have hP0 : 0 < P := by linarith
  have hθ : 0 < θ := (by positivity : (0 : ℝ) < P⁻¹).trans_le h.θ_ge
  have ha : 0 < a := (by positivity : (0 : ℝ) < P⁻¹).trans_le h.ρ_ge
  refine ⟨Real.sqrt_pos.2 hθ, Real.sq_sqrt hθ.le, ?_, ?_, ha⟩
  · rw [Real.sqrt_le_iff]
    exact ⟨hP0.le, h.θ_le.trans (by nlinarith)⟩
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ h.θ_ge)
    have h1 : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
    have h2 : 0 < P⁻¹ := by positivity
    nlinarith

/-- The inverse of the change of the units. -/
lemma ang_inv_map {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : ParBox P a U θ) (v : Vec3) :
    ang ((Real.sqrt θ)⁻¹ • (v - U)) ≤ 3 * P ^ 2 * ang v := by
  obtain ⟨hl, -, hlP, hPl, -⟩ := box_lam hP h
  have hP0 : 0 < P := by linarith
  have h1 : (Real.sqrt θ)⁻¹ ≤ P := by rw [inv_le_comm₀ hl hP0]; exact hPl
  have e : (Real.sqrt θ)⁻¹ • (v - U) = (Real.sqrt θ)⁻¹ • v + (-((Real.sqrt θ)⁻¹ • U)) := by rw [smul_sub]; abel
  rw [e]
  refine ang_map (K := P ^ 2) (by nlinarith) ?_ (by positivity) (h1.trans (by nlinarith)) v
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (Real.sqrt θ)⁻¹), sq]
  exact mul_le_mul h1 h.U_le (norm_nonneg _) hP0.le

/-! ### The solution -/

/-- A weighted integral against the standard Maxwellian with a growth bound. -/
lemma avg_abs {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) : |avg f| ≤ K * avg (fun v => ang v ^ m) := by
  have h1 : Gr m 1 (fun v : Vec3 => ang v ^ m) := ⟨(CorrAux.continuous_ang_rpow m).measurable, fun v => by
    rw [one_mul, abs_of_pos (wpos m v)]⟩
  unfold avg
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h1.int hm).const_mul K) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGas_pos v)]
  calc stdGas v * |f v| ≤ stdGas v * (K * ang v ^ m) := mul_le_mul_of_nonneg_left (hf.bd v) (stdGas_pos v).le
    _ = _ := by ring

/-- The solution in the units of the Maxwellian, with a constant that depends only on the growth of the source. -/
lemma std_sol (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ B > (0 : ℝ), ∀ ψ : Vec3 → ℝ, Gr 4 B ψ → ∃ χ : Vec3 → ℝ, Gr 3 (C * B) χ ∧
      (∀ v, linL stdGas χ v = ψ v - proj ψ v) ∧
      avg (fun v => ang v * χ v ^ 2) ≤ C * avg (fun v => ψ v ^ 2 / ang v) := by
  obtain ⟨C₁, hC₁, hap⟩ := apriori H (m := 3) (by norm_num)
  obtain ⟨c, hc, hgap⟩ := gap H
  obtain ⟨n, hn, hnu⟩ := nu_lower
  set L : ℝ := avg (fun v : Vec3 => ang v ^ (4 : ℝ)) + avg (fun v : Vec3 => ang v ^ (5 : ℝ)) + avg (fun v : Vec3 => ang v ^ (6 : ℝ)) with hL
  have l4 : 0 ≤ avg (fun v : Vec3 => ang v ^ (4 : ℝ)) := avg_nonneg fun v => (wpos _ v).le
  have l5 : 0 ≤ avg (fun v : Vec3 => ang v ^ (5 : ℝ)) := avg_nonneg fun v => (wpos _ v).le
  have l6 : 0 ≤ avg (fun v : Vec3 => ang v ^ (6 : ℝ)) := avg_nonneg fun v => (wpos _ v).le
  refine ⟨1 + C₁ * (1 + 7 * L) + (c ^ 2 * n ^ 2)⁻¹, by
    have : 0 ≤ C₁ * (1 + 7 * L) := by positivity
    have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ := by positivity
    linarith, fun B hB ψ hψ => ?_⟩
  have g1 (i : Fin 3) : Gr 5 (B * 1) (fun v => ψ v * v i) := by
    have := hψ.mul (gr_coord i); norm_num at this ⊢; exact this
  have g2 : Gr 6 (B * 1) (fun v => ψ v * ‖v‖ ^ 2) := by
    have := hψ.mul gr_sq; norm_num at this ⊢; exact this
  have hpr : Gr 2 (7 * (B * L)) (proj ψ) := by
    refine gr_proj ?_ (fun i => ?_) ?_
    · exact (avg_abs (by norm_num) hψ).trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
    · exact (avg_abs (by norm_num) (g1 i)).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hB.le)
    · exact (avg_abs (by norm_num) g2).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hB.le)
  have h0 : Gr (3 + 1) (B + 7 * (B * L)) (fun v => ψ v - proj ψ v) := by
    have := hψ.sub (hpr.up (show (2 : ℝ) ≤ 4 by norm_num))
    norm_num
    exact this
  have ho : OrthInv stdGas (fun v => ψ v - proj ψ v) := orth_proj (by norm_num) hψ
  obtain ⟨K, χ, hχ, oχ, eχ⟩ := exists_sol H (m := 3) (by norm_num) h0 ho
  have hB2 : 0 < B + 7 * (B * L) := by positivity
  have hχ' := hap K _ χ hχ hB2 oχ (fun v => by rw [eχ]; exact h0.bd v)
  refine ⟨χ, hχ'.mono ?_, eχ, ?_⟩
  · have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ * B := by positivity
    calc C₁ * (B + 7 * (B * L)) = (C₁ * (1 + 7 * L)) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ := by positivity
                                              linarith) hB.le
  · -- the energy
    have e1 := hgap 3 K χ (by norm_num) hχ oχ
    have e2 : avg (fun v => χ v * linL stdGas χ v) = avg (fun v => χ v * ψ v) := by
      rw [avg_congr (g := fun v => χ v * ψ v - χ v * proj ψ v) (fun v => by rw [eχ]; ring),
        avg_sub (hχ.mul hψ) (hχ.mul hpr) (by norm_num) (by norm_num)]
      have := orth_inv (by norm_num) hχ oχ (avg ψ - 3 * cD ψ) (fun i => avg (fun v => ψ v * v i)) (cD ψ)
      change avg (fun v => χ v * proj ψ v) = 0 at this
      rw [this, sub_zero]
    rw [e2] at e1
    have hq : Measurable (fun v : Vec3 => ψ v ^ 2 / ang v) := (hψ.meas.pow_const 2).div CorrAux.continuous_ang.measurable
    have g3 : Gr 8 (B * B) (fun v => ψ v ^ 2 / ang v) := ⟨hq, fun v => by
      have a1 := one_le_ang v
      have a2 := hψ.bd v
      have a3 := wpos 4 v
      rw [abs_div, abs_of_pos (ang_pos v), div_le_iff₀ (ang_pos v), abs_pow]
      calc |ψ v| ^ 2 ≤ (B * ang v ^ (4 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
        _ = B * B * ang v ^ (8 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (ang v ^ (4 : ℝ)) 2, ← Real.rpow_mul (ang_pos v).le,
            show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]; ring
        _ ≤ B * B * ang v ^ (8 : ℝ) * ang v := le_mul_of_one_le_right (by positivity) a1⟩
    have g4 : Gr 7 (1 * (K * K)) (fun v => ang v * χ v ^ 2) := by
      have h1 : Gr 1 1 (fun v : Vec3 => ang v) := ⟨CorrAux.continuous_ang.measurable, fun v => by
        rw [Real.rpow_one, one_mul, abs_of_pos (ang_pos v)]⟩
      have := h1.mul (gr_sq_of hχ)
      norm_num at this ⊢
      exact this
    obtain ⟨Ce, g5⟩ := gr_energy hχ
    -- Young's inequality with the weight `⟨v⟩`
    have y1 : avg (fun v => χ v * ψ v) ≤ c * n / 2 * avg (fun v => ang v * χ v ^ 2) + (2 * (c * n))⁻¹ * avg (fun v => ψ v ^ 2 / ang v) := by
      rw [← avg_smul, ← avg_smul, ← avg_add (g4.smul _) (g3.smul _) (by norm_num) (by norm_num)]
      refine avg_mono_le (hχ.mul hψ) (((g4.smul _).up (show (7 : ℝ) ≤ 8 by norm_num)).add (g3.smul _)) (by norm_num) (by norm_num) fun v => ?_
      have hw := ang_pos v
      have hcn : 0 < c * n := by positivity
      have h1 : 0 ≤ (c * n * ang v * χ v - ψ v) ^ 2 / (2 * (c * n) * ang v) := by positivity
      have h2 : (c * n * ang v * χ v - ψ v) ^ 2 / (2 * (c * n) * ang v) =
          c * n / 2 * (ang v * χ v ^ 2) - χ v * ψ v + (2 * (c * n))⁻¹ * (ψ v ^ 2 / ang v) := by
        field_simp
        ring
      linarith
    have y2 : n * avg (fun v => ang v * χ v ^ 2) ≤ energy χ := by
      rw [← avg_smul]
      refine avg_mono_le (g4.smul _) g5 (by norm_num) (by norm_num) fun v => ?_
      have := mul_le_mul_of_nonneg_right (hnu v) (sq_nonneg (χ v))
      linarith
    set X := avg (fun v => ang v * χ v ^ 2) with hX
    set Y := avg (fun v => ψ v ^ 2 / ang v) with hY
    have hY0 : 0 ≤ Y := avg_nonneg fun v => div_nonneg (sq_nonneg _) (ang_pos v).le
    have y3 : c * n * X ≤ c * n / 2 * X + (2 * (c * n))⁻¹ * Y := by
      have := mul_le_mul_of_nonneg_left y2 hc.le
      linarith
    have y4 : X ≤ (c ^ 2 * n ^ 2)⁻¹ * Y := by
      have h1 : 0 < c * n := by positivity
      have h2 : c * n / 2 * X ≤ (2 * (c * n))⁻¹ * Y := by linarith
      have h3 : (c * n / 2) * ((c ^ 2 * n ^ 2)⁻¹ * Y) = (2 * (c * n))⁻¹ * Y := by field_simp
      rw [← h3] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    refine y4.trans (mul_le_mul_of_nonneg_right ?_ hY0)
    have : 0 ≤ C₁ * (1 + 7 * L) := by positivity
    linarith

/-- **The dual equation.** For a source that grows at most like `⟨v⟩⁴` there is `φ` with `𝓛_M φ = F` up to a polynomial in the null space,
`|φ| ≤ K ⟨v⟩³`, and the bound for the energy. -/
lemma dual_sol (H : CitedInputs) {P : ℝ} (hP : 1 ≤ P) :
    ∃ K ≥ (1 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ → ∀ F : Vec3 → ℝ, Measurable F → (∀ v, |F v| ≤ ang v ^ 4) →
      ∃ φ : Vec3 → ℝ, Measurable φ ∧ (∀ v, |φ v| ≤ K * ang v ^ 3) ∧
        (∃ α β₀ β₁ β₂ γ : ℝ, ∀ v : Vec3, linL (maxwellian a U θ) φ v = F v - (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2)) ∧
        (∫ v, ang v * (maxwellian a U θ v * φ v ^ 2)) ≤ K * ∫ v, maxwellian a U θ v * (F v ^ 2 / ang v) := by
  obtain ⟨C, hC, hsol⟩ := std_sol H
  have hP0 : 0 < P := by linarith
  have hC0 : 0 < C := by linarith
  set B : ℝ := P ^ 2 * (3 * P) ^ 4 with hB
  have hB0 : 0 < B := by positivity
  set K : ℝ := C * B * (3 * P ^ 2) ^ 3 + 9 * C * P ^ 6 with hK
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (3 * P) ^ 4 := one_le_pow₀ (by linarith)
    rw [hB]; nlinarith
  have hK1 : 1 ≤ C * B * (3 * P ^ 2) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (3 * P ^ 2) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ C * B := by nlinarith
    nlinarith
  refine ⟨K, by have : 0 ≤ 9 * C * P ^ 6 := by positivity
                linarith, fun a U θ hb F hF hFb => ?_⟩
  obtain ⟨hl, hlθ, hlP, hPl, ha⟩ := box_lam hP hb
  set lam := Real.sqrt θ with hlam
  have hθe : maxwellian a U θ = maxwellian a U (lam ^ 2) := by rw [hlθ]
  have hal : 0 < a * lam := by positivity
  have hali : (a * lam)⁻¹ ≤ P ^ 2 := by
    rw [mul_inv, sq]
    refine mul_le_mul ?_ ?_ (by positivity) hP0.le
    · rw [inv_le_comm₀ ha hP0]; exact hb.ρ_ge
    · rw [inv_le_comm₀ hl hP0]; exact hPl
  have hmT : Measurable fun z : Vec3 => lam • z + U := by fun_prop
  -- the source in the units of the Maxwellian
  set ψ : Vec3 → ℝ := fun z => (a * lam)⁻¹ * F (lam • z + U) with hψ
  have hψm : Measurable ψ := (hF.comp hmT).const_mul _
  have hangT := fun z => ang_map hP hb.U_le hl.le hlP z
  have hψg : Gr 4 B ψ := ⟨hψm, fun z => by
    have h1 := hFb (lam • z + U)
    have h2 := pow_le_pow_left₀ (ang_pos _).le (hangT z) 4
    have e4 : ang z ^ (4 : ℝ) = ang z ^ 4 := by exact_mod_cast Real.rpow_natCast (ang z) 4
    rw [hψ, abs_mul, abs_of_pos (by positivity : 0 < (a * lam)⁻¹), e4]
    calc (a * lam)⁻¹ * |F (lam • z + U)| ≤ P ^ 2 * (3 * P * ang z) ^ 4 := mul_le_mul hali (h1.trans h2) (abs_nonneg _) (by positivity)
      _ = _ := by rw [hB]; ring⟩
  obtain ⟨χ, hχ, eχ, enχ⟩ := hsol B hB0 ψ hψg
  have hmS : Measurable fun v : Vec3 => lam⁻¹ • (v - U) := by fun_prop
  refine ⟨fun v => χ (lam⁻¹ • (v - U)), hχ.meas.comp hmS, fun v => ?_, ?_, ?_⟩
  · -- the growth
    have h1 := hχ.bd (lam⁻¹ • (v - U))
    have e3 : ang (lam⁻¹ • (v - U)) ^ (3 : ℝ) = ang (lam⁻¹ • (v - U)) ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
    rw [e3] at h1
    have h2 := pow_le_pow_left₀ (ang_pos _).le (ang_inv_map hP hb v) 3
    calc _ ≤ C * B * (3 * P ^ 2 * ang v) ^ 3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C * B * (3 * P ^ 2) ^ 3 * ang v ^ 3 := by ring
      _ ≤ K * ang v ^ 3 := mul_le_mul_of_nonneg_right (by have : 0 ≤ 9 * C * P ^ 6 := by positivity
                                                          linarith) (pow_pos (ang_pos v) 3).le
  · -- the equation
    obtain ⟨α, hα⟩ : ∃ x, x = avg ψ - 3 * cD ψ := ⟨_, rfl⟩
    obtain ⟨b, hbb⟩ : ∃ x : Fin 3 → ℝ, x = fun i => avg (fun v => ψ v * v i) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ x, x = cD ψ := ⟨_, rfl⟩
    refine ⟨a * lam * (α - lam⁻¹ * (b 0 * U 0 + b 1 * U 1 + b 2 * U 2) + d * lam⁻¹ ^ 2 * (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2)),
      a * lam * (lam⁻¹ * b 0 - 2 * d * lam⁻¹ ^ 2 * U 0), a * lam * (lam⁻¹ * b 1 - 2 * d * lam⁻¹ ^ 2 * U 1),
      a * lam * (lam⁻¹ * b 2 - 2 * d * lam⁻¹ ^ 2 * U 2), a * lam * (d * lam⁻¹ ^ 2), fun v => ?_⟩
    have h1 := linL_std a hl U (fun v => χ (lam⁻¹ • (v - U))) (lam⁻¹ • (v - U))
    rw [map_inv hl] at h1
    have e2 : (fun w => χ (lam⁻¹ • (lam • w + U - U))) = χ := funext fun w => by rw [inv_map hl]
    rw [e2, eχ, ← hθe] at h1
    rw [h1]
    have e3 : ψ (lam⁻¹ • (v - U)) = (a * lam)⁻¹ * F v := by rw [hψ]; simp only; rw [map_inv hl]
    have e4 : proj ψ (lam⁻¹ • (v - U)) = α + (b 0 * (lam⁻¹ * (v 0 - U 0)) + b 1 * (lam⁻¹ * (v 1 - U 1)) + b 2 * (lam⁻¹ * (v 2 - U 2))) +
        d * (lam⁻¹ ^ 2 * ((v 0 - U 0) ^ 2 + (v 1 - U 1) ^ 2 + (v 2 - U 2) ^ 2)) := by
      rw [hα, hbb, hd]
      unfold proj LinInv.inv
      rw [norm_sq_vec3]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [e3, e4, norm_sq_vec3, mul_sub, ← mul_assoc (a * lam), mul_inv_cancel₀ hal.ne', one_mul]
    ring
  · -- the energy
    rw [hθe]
    have i1 : (∫ v, ang v * (maxwellian a U (lam ^ 2) v * χ (lam⁻¹ • (v - U)) ^ 2)) = a * avg (fun z => ang (lam • z + U) * χ z ^ 2) := by
      rw [integral_map _ hl U]
      unfold avg
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [max_map a hl, inv_map hl]
      field_simp
    have i2 : (∫ v, maxwellian a U (lam ^ 2) v * (F v ^ 2 / ang v)) = a * avg (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) := by
      rw [integral_map _ hl U]
      unfold avg
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [max_map a hl]
      field_simp
    rw [i1, i2]
    have hang1 : Measurable (ang : Vec3 → ℝ) := CorrAux.continuous_ang.measurable
    have gs := gr_sq_of hχ
    have G1 : Gr 7 (3 * P * (C * B * (C * B))) (fun z => ang (lam • z + U) * χ z ^ 2) := by
      have h1 : Gr 1 (3 * P) (fun z : Vec3 => ang (lam • z + U)) := ⟨hang1.comp hmT, fun z => by
        rw [Real.rpow_one, abs_of_pos (ang_pos _)]; exact hangT z⟩
      have := h1.mul gs
      norm_num at this ⊢
      exact this
    have G2 : Gr 7 (1 * (C * B * (C * B))) (fun z => ang z * χ z ^ 2) := by
      have h1 : Gr 1 1 (fun v : Vec3 => ang v) := ⟨hang1, fun v => by rw [Real.rpow_one, one_mul, abs_of_pos (ang_pos v)]⟩
      have := h1.mul gs
      norm_num at this ⊢
      exact this
    have s1 : avg (fun z => ang (lam • z + U) * χ z ^ 2) ≤ 3 * P * avg (fun z => ang z * χ z ^ 2) := by
      rw [← avg_smul]
      refine avg_mono_le G1 (G2.smul _) (by norm_num) (by norm_num) fun z => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hangT z) (sq_nonneg _)
    have hFq : ∀ z : Vec3, F (lam • z + U) ^ 2 ≤ (3 * P) ^ 8 * ang z ^ 8 := fun z => by
      have h1 := (hFb (lam • z + U)).trans (pow_le_pow_left₀ (ang_pos _).le (hangT z) 4)
      calc F (lam • z + U) ^ 2 = |F (lam • z + U)| ^ 2 := (sq_abs _).symm
        _ ≤ ((3 * P * ang z) ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by ring
    have e8 : ∀ z : Vec3, ang z ^ (8 : ℝ) = ang z ^ 8 := fun z => by exact_mod_cast Real.rpow_natCast (ang z) 8
    have G3 : Gr 8 ((3 * P) ^ 8) (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) :=
      ⟨((hF.comp hmT).pow_const 2).div (hang1.comp hmT), fun z => by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (ang_pos _).le), e8]
        exact (div_le_self (sq_nonneg _) (one_le_ang _)).trans (hFq z)⟩
    have G4 : Gr 8 ((a * lam)⁻¹ ^ 2 * (3 * P) ^ 8) (fun z => ψ z ^ 2 / ang z) :=
      ⟨(hψm.pow_const 2).div hang1, fun z => by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (ang_pos _).le), e8]
        refine (div_le_self (sq_nonneg _) (one_le_ang _)).trans ?_
        rw [hψ]
        simp only
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hFq z) (by positivity)⟩
    have s2 : avg (fun z => ψ z ^ 2 / ang z) ≤ (a * lam)⁻¹ ^ 2 * (3 * P) * avg (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) := by
      rw [← avg_smul]
      refine avg_mono_le G4 (G3.smul _) (by norm_num) (by norm_num) fun z => ?_
      have h1 := ang_pos z
      have h2 := ang_pos (lam • z + U)
      rw [hψ]
      simp only
      rw [mul_pow, mul_div_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
      nlinarith [mul_le_mul_of_nonneg_left (hangT z) (sq_nonneg (F (lam • z + U)))]
    set X := avg (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) with hX
    have hX0 : 0 ≤ X := avg_nonneg fun z => div_nonneg (sq_nonneg _) (ang_pos _).le
    have h5 : (a * lam)⁻¹ ^ 2 ≤ P ^ 4 := by
      calc _ ≤ (P ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hali 2
        _ = _ := by ring
    calc a * avg (fun z => ang (lam • z + U) * χ z ^ 2) ≤ a * (3 * P * (C * ((a * lam)⁻¹ ^ 2 * (3 * P) * X))) := by
          refine mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left (enχ.trans ?_) (by positivity))) ha.le
          exact mul_le_mul_of_nonneg_left s2 hC0.le
      _ ≤ a * (3 * P * (C * (P ^ 4 * (3 * P) * X))) := by gcongr
      _ = (9 * C * P ^ 6) * (a * X) := by ring
      _ ≤ K * (a * X) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ C * B * (3 * P ^ 2) ^ 3 := by positivity
          linarith

/-! ### The cut-off -/

/-- The operator on the parts of `φ` inside and outside of the ball `|v| ≤ R`. -/
lemma cut_bounds {P : ℝ} (hP : 1 ≤ P) :
    ∃ C ≥ (1 : ℝ), ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ → ∀ K > (0 : ℝ), ∀ φ : Vec3 → ℝ, Measurable φ →
      (∀ v, |φ v| ≤ K * ang v ^ 3) → ∀ R : ℝ, 8 * P ^ 3 ≤ R →
        (∀ v, linL (maxwellian a U θ) φ v = linL (maxwellian a U θ) ((Metric.closedBall (0 : Vec3) R).indicator φ) v +
          linL (maxwellian a U θ) ((Metric.closedBall (0 : Vec3) R)ᶜ.indicator φ) v) ∧
        (∀ v, |linL (maxwellian a U θ) ((Metric.closedBall (0 : Vec3) R).indicator φ) v| ≤ C * K * R ^ 3 * ang v) ∧
        (∀ v, |linL (maxwellian a U θ) ((Metric.closedBall (0 : Vec3) R)ᶜ.indicator φ) v| ≤
          C * K * ang v ^ 4 * ((if κ * R ≤ ang v then 1 else 0) + Real.exp (-(κ * R ^ 2)))) := by
  obtain ⟨C₀, hC₀, hL0⟩ := gr_linL (m := 0) le_rfl
  have hP0 : 0 < P := by linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hg4 := gMom_nonneg (3 + 1)
  set C : ℝ := 1 + P * P * (C₀ * 8 * (3 * P ^ 2)) + P * P * (8 * gMom (3 + 1) * (3 * P) ^ 3 * (3 * P ^ 2) ^ 4) with hC
  have c1 : 0 ≤ P * P * (C₀ * 8 * (3 * P ^ 2)) := by positivity
  have c2 : 0 ≤ P * P * (8 * gMom (3 + 1) * (3 * P) ^ 3 * (3 * P ^ 2) ^ 4) := by positivity
  have hκ1 : (64 * P ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨C, by linarith, (64 * P ^ 2)⁻¹, ⟨by positivity, hκ1⟩, fun a U θ hb K hK φ hφ hφb R hR => ?_⟩
  obtain ⟨hl, hlθ, hlP, hPl, ha⟩ := box_lam hP hb
  set lam := Real.sqrt θ with hlam
  have hθe : maxwellian a U θ = maxwellian a U (lam ^ 2) := by rw [hlθ]
  have hal : 0 < a * lam := by positivity
  have halP : a * lam ≤ P * P := mul_le_mul hb.ρ_le hlP hl.le hP0.le
  have hR0 : 0 < R := by nlinarith
  have hR1 : 1 ≤ R := by linarith
  have hmT : Measurable fun z : Vec3 => lam • z + U := by fun_prop
  have hangT := fun z => ang_map hP hb.U_le hl.le hlP z
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  set φi := (Metric.closedBall (0 : Vec3) R).indicator φ with hφi
  set φo := (Metric.closedBall (0 : Vec3) R)ᶜ.indicator φ with hφo
  have mi : Measurable φi := hφ.indicator hBm
  have mo : Measurable φo := hφ.indicator hBm.compl
  have e3 : ∀ z : Vec3, ang z ^ (3 : ℝ) = ang z ^ 3 := fun z => by exact_mod_cast Real.rpow_natCast (ang z) 3
  have hsum : ∀ v, φ v = φi v + φo v := fun v => by
    rw [hφi, hφo]; exact (congrFun (indicator_self_add_compl (Metric.closedBall (0 : Vec3) R) φ) v).symm
  have habs : ∀ (s : Set Vec3) (v : Vec3), |s.indicator φ v| ≤ K * ang v ^ 3 := fun s v => by
    by_cases hv : v ∈ s
    · rw [indicator_of_mem hv]; exact hφb v
    · rw [indicator_of_notMem hv, abs_zero]; exact mul_nonneg hK.le (pow_pos (ang_pos v) 3).le
  have hT3 : ∀ (s : Set Vec3) (z : Vec3), |s.indicator φ (lam • z + U)| ≤ K * (3 * P) ^ 3 * ang z ^ (3 : ℝ) := fun s z => by
    rw [e3]
    calc _ ≤ K * ang (lam • z + U) ^ 3 := habs s _
      _ ≤ K * (3 * P * ang z) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ang_pos _).le (hangT z) 3) hK.le
      _ = _ := by ring
  have hS := fun v => ang_inv_map hP hb v
  have hpoint : ∀ (k : Vec3 → ℝ) (v : Vec3), linL (maxwellian a U θ) k v =
      a * lam * linL stdGas (fun w => k (lam • w + U)) (lam⁻¹ • (v - U)) := fun k v => by
    have h1 := linL_std a hl U k (lam⁻¹ • (v - U))
    rwa [map_inv hl, ← hθe] at h1
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hpoint, hpoint, hpoint, ← mul_add]
    congr 1
    have h1 := linL_comb (m := 3) (by norm_num) (mi.comp hmT) (mo.comp hmT) (hT3 _) (hT3 _) 1 1 (lam⁻¹ • (v - U))
    rw [one_mul, one_mul] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext z
    change φ (lam • z + U) = 1 * φi (lam • z + U) + 1 * φo (lam • z + U)
    rw [one_mul, one_mul]; exact hsum _
  · rw [hpoint, abs_mul, abs_of_pos hal]
    have hg : Gr 0 (K * (8 * R ^ 3)) (fun z => φi (lam • z + U)) := ⟨mi.comp hmT, fun z => by
      rw [Real.rpow_zero, mul_one]
      by_cases hv : lam • z + U ∈ Metric.closedBall (0 : Vec3) R
      · have h1 : ang (lam • z + U) ≤ 2 * R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hv
          have := ang_sq (lam • z + U)
          nlinarith [norm_nonneg (lam • z + U), one_le_ang (lam • z + U)]
        calc _ ≤ K * ang (lam • z + U) ^ 3 := habs _ _
          _ ≤ K * (2 * R) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ang_pos _).le h1 3) hK.le
          _ = _ := by ring
      · rw [hφi, indicator_of_notMem hv, abs_zero]; positivity⟩
    have h2 := (hL0 _ _ hg).bd (lam⁻¹ • (v - U))
    rw [zero_add, Real.rpow_one] at h2
    calc _ ≤ P * P * (C₀ * (K * (8 * R ^ 3)) * (3 * P ^ 2 * ang v)) := by
          refine mul_le_mul halP (h2.trans (mul_le_mul_of_nonneg_left (hS v) (by positivity))) (abs_nonneg _) (by positivity)
      _ = P * P * (C₀ * 8 * (3 * P ^ 2)) * (K * R ^ 3 * ang v) := by ring
      _ ≤ C * (K * R ^ 3 * ang v) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          have := ang_pos v
          positivity
      _ = _ := by ring
  · rw [hpoint, abs_mul, abs_of_pos hal]
    set ρ := R / (2 * P) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hb0 : ∀ z : Vec3, |φo (lam • z + U)| ≤ if ρ ≤ ‖z‖ then K * (3 * P) ^ 3 * ang z ^ (3 : ℝ) else 0 := fun z => by
      split_ifs with h
      · exact hT3 _ z
      · rw [not_le] at h
        have h1 : ‖lam • z + U‖ ≤ R := by
          calc ‖lam • z + U‖ ≤ ‖lam • z‖ + ‖U‖ := norm_add_le _ _
            _ ≤ P * ρ + P := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
                exact add_le_add (mul_le_mul hlP h.le (norm_nonneg _) hP0.le) hb.U_le
            _ = R / 2 + P := by rw [hρ]; field_simp
            _ ≤ R := by nlinarith
        have h2 : lam • z + U ∉ (Metric.closedBall (0 : Vec3) R)ᶜ := by
          rw [notMem_compl_iff, Metric.mem_closedBall, dist_zero_right]; exact h1
        rw [hφo, indicator_of_notMem h2, abs_zero]
    have h1 := linL_tail (m := 3) (by norm_num) (by positivity) hρ0.le (mo.comp hmT) hb0 (lam⁻¹ • (v - U))
    have hx4 : ang (lam⁻¹ • (v - U)) ^ ((3 : ℝ) + 1) ≤ (3 * P ^ 2) ^ 4 * ang v ^ 4 := by
      have e4 : ang (lam⁻¹ • (v - U)) ^ ((3 : ℝ) + 1) = ang (lam⁻¹ • (v - U)) ^ 4 := by
        rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e4, ← mul_pow]
      exact pow_le_pow_left₀ (ang_pos _).le (hS v) 4
    have hexp : Real.exp (-(ρ ^ 2 / 16)) ≤ Real.exp (-((64 * P ^ 2)⁻¹ * R ^ 2)) := by
      refine Real.exp_le_exp.2 (le_of_eq ?_)
      rw [hρ]; field_simp; ring
    have hind : (if ρ / 2 ≤ ‖lam⁻¹ • (v - U)‖ then (1 : ℝ) else 0) ≤ if (64 * P ^ 2)⁻¹ * R ≤ ang v then 1 else 0 := by
      split_ifs with q1 q2 q2
      · exact le_rfl
      · exfalso
        apply q2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < lam⁻¹)] at q1
        have k1 : lam⁻¹ ≤ P := by rw [inv_le_comm₀ hl hP0]; exact hPl
        have k2 : ρ / 2 ≤ P * ‖v - U‖ := q1.trans (mul_le_mul_of_nonneg_right k1 (norm_nonneg _))
        have k3 : ‖v - U‖ ≤ ang v + P := (norm_sub_le _ _).trans (add_le_add (norm_le_ang v) hb.U_le)
        have k4 : R / (4 * P) ≤ P * (ang v + P) := by
          calc R / (4 * P) = ρ / 2 := by rw [hρ]; field_simp; ring
            _ ≤ _ := k2.trans (mul_le_mul_of_nonneg_left k3 hP0.le)
        rw [div_le_iff₀ (by positivity)] at k4
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [one_le_ang v, mul_pos hP0 (ang_pos v)]
      · exact zero_le_one
      · exact le_rfl
    have hpos : 0 ≤ (if (64 * P ^ 2)⁻¹ * R ≤ ang v then (1 : ℝ) else 0) + Real.exp (-((64 * P ^ 2)⁻¹ * R ^ 2)) := by
      have := Real.exp_pos (-((64 * P ^ 2)⁻¹ * R ^ 2))
      split_ifs <;> linarith
    have hv4 : 0 < ang v ^ 4 := pow_pos (ang_pos v) 4
    calc _ ≤ P * P * (8 * gMom (3 + 1) * (K * (3 * P) ^ 3) * ((3 * P ^ 2) ^ 4 * ang v ^ 4) *
          ((if (64 * P ^ 2)⁻¹ * R ≤ ang v then 1 else 0) + Real.exp (-((64 * P ^ 2)⁻¹ * R ^ 2)))) := by
          refine mul_le_mul halP (h1.trans ?_) (abs_nonneg _) (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hx4 (by positivity)) (add_le_add hind hexp) ?_ (by positivity)
          have := Real.exp_pos (-(ρ ^ 2 / 16))
          split_ifs <;> linarith
      _ = P * P * (8 * gMom (3 + 1) * (3 * P) ^ 3 * (3 * P ^ 2) ^ 4) * (K * ang v ^ 4 *
          ((if (64 * P ^ 2)⁻¹ * R ≤ ang v then 1 else 0) + Real.exp (-((64 * P ^ 2)⁻¹ * R ^ 2)))) := by ring
      _ ≤ C * (K * ang v ^ 4 * ((if (64 * P ^ 2)⁻¹ * R ≤ ang v then 1 else 0) + Real.exp (-((64 * P ^ 2)⁻¹ * R ^ 2)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hpos)
      _ = _ := by ring

end GasFollowsEuler.NearDual
