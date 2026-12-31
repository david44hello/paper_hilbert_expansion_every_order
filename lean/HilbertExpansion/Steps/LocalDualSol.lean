-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoNearAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The dual equation for a source with any growth

`std_sol_gen` and `dual_sol_gen` are `std_sol` and `dual_sol` of the file TwoNearAuxA with the growth `j + 1` of the source and `j` of
the solution, `j ≥ 3`, in place of 4 and 3. Lemma 3.2 needs them for the growth `q + 4`.
-/

namespace GasFollowsEuler.NearDual

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.CorrAux GasFollowsEuler.LinInv GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-- The solution in the units of the Maxwellian, with a constant that depends only on the growth of the source. -/
lemma std_sol_gen (H : CitedInputs) {m : ℝ} (hm : 3 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ B > (0 : ℝ), ∀ ψ : Vec3 → ℝ, Gr (m + 1) B ψ → ∃ χ : Vec3 → ℝ, Gr m (C * B) χ ∧
      (∀ v, linL stdGas χ v = ψ v - proj ψ v) ∧
      avg (fun v => ang v * χ v ^ 2) ≤ C * avg (fun v => ψ v ^ 2 / ang v) := by
  obtain ⟨C₁, hC₁, hap⟩ := apriori H (m := m) (by linarith)
  obtain ⟨c, hc, hgap⟩ := gap H
  obtain ⟨n, hn, hnu⟩ := nu_lower
  set L : ℝ := avg (fun v : Vec3 => ang v ^ (m + 1)) + avg (fun v : Vec3 => ang v ^ (m + 2)) + avg (fun v : Vec3 => ang v ^ (m + 3)) with hL
  have l4 : 0 ≤ avg (fun v : Vec3 => ang v ^ (m + 1)) := avg_nonneg fun v => (wpos _ v).le
  have l5 : 0 ≤ avg (fun v : Vec3 => ang v ^ (m + 2)) := avg_nonneg fun v => (wpos _ v).le
  have l6 : 0 ≤ avg (fun v : Vec3 => ang v ^ (m + 3)) := avg_nonneg fun v => (wpos _ v).le
  refine ⟨1 + C₁ * (1 + 7 * L) + (c ^ 2 * n ^ 2)⁻¹, by
    have : 0 ≤ C₁ * (1 + 7 * L) := by positivity
    have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ := by positivity
    linarith, fun B hB ψ hψ => ?_⟩
  have g1 (i : Fin 3) : Gr (m + 2) (B * 1) (fun v => ψ v * v i) := by
    have h := hψ.mul (gr_coord i); rwa [show m + 1 + 1 = m + 2 by ring] at h
  have g2 : Gr (m + 3) (B * 1) (fun v => ψ v * ‖v‖ ^ 2) := by
    have h := hψ.mul gr_sq; rwa [show m + 1 + 2 = m + 3 by ring] at h
  have hpr : Gr 2 (7 * (B * L)) (proj ψ) := by
    refine gr_proj ?_ (fun i => ?_) ?_
    · exact (avg_abs (by linarith) hψ).trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
    · exact (avg_abs (by linarith) (g1 i)).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hB.le)
    · exact (avg_abs (by linarith) g2).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hB.le)
  have h0 : Gr (m + 1) (B + 7 * (B * L)) (fun v => ψ v - proj ψ v) := by
    exact hψ.sub (hpr.up (show (2 : ℝ) ≤ m + 1 by linarith))
  have ho : OrthInv stdGas (fun v => ψ v - proj ψ v) := orth_proj (by linarith) hψ
  obtain ⟨K, χ, hχ, oχ, eχ⟩ := exists_sol H (m := m) (by linarith) h0 ho
  have hB2 : 0 < B + 7 * (B * L) := by positivity
  have hχ' := hap K _ χ hχ hB2 oχ (fun v => by rw [eχ]; exact h0.bd v)
  refine ⟨χ, hχ'.mono ?_, eχ, ?_⟩
  · have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ * B := by positivity
    calc C₁ * (B + 7 * (B * L)) = (C₁ * (1 + 7 * L)) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ (c ^ 2 * n ^ 2)⁻¹ := by positivity
                                              linarith) hB.le
  · -- the energy
    have e1 := hgap m K χ (by linarith) hχ oχ
    have e2 : avg (fun v => χ v * linL stdGas χ v) = avg (fun v => χ v * ψ v) := by
      rw [avg_congr (g := fun v => χ v * ψ v - χ v * proj ψ v) (fun v => by rw [eχ]; ring),
        avg_sub (hχ.mul hψ) (hχ.mul hpr) (by linarith) (by linarith)]
      have := orth_inv (by linarith) hχ oχ (avg ψ - 3 * cD ψ) (fun i => avg (fun v => ψ v * v i)) (cD ψ)
      change avg (fun v => χ v * proj ψ v) = 0 at this
      rw [this, sub_zero]
    rw [e2] at e1
    have hq : Measurable (fun v : Vec3 => ψ v ^ 2 / ang v) := (hψ.meas.pow_const 2).div CorrAux.continuous_ang.measurable
    have g3 : Gr (2 * m + 2) (B * B) (fun v => ψ v ^ 2 / ang v) := ⟨hq, fun v => by
      have a1 := one_le_ang v
      have a2 := hψ.bd v
      have a3 := wpos (2 * m + 2) v
      rw [abs_div, abs_of_pos (ang_pos v), div_le_iff₀ (ang_pos v), abs_pow]
      calc |ψ v| ^ 2 ≤ (B * ang v ^ (m + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
        _ = B * B * ang v ^ (2 * m + 2) := by
          rw [mul_pow, ← Real.rpow_natCast (ang v ^ (m + 1)) 2, ← Real.rpow_mul (ang_pos v).le,
            show (m + 1) * ((2 : ℕ) : ℝ) = 2 * m + 2 by push_cast; ring]; ring
        _ ≤ B * B * ang v ^ (2 * m + 2) * ang v := le_mul_of_one_le_right (by positivity) a1⟩
    have g4 : Gr (2 * m + 1) (1 * (K * K)) (fun v => ang v * χ v ^ 2) := by
      have h1 : Gr 1 1 (fun v : Vec3 => ang v) := ⟨CorrAux.continuous_ang.measurable, fun v => by
        rw [Real.rpow_one, one_mul, abs_of_pos (ang_pos v)]⟩
      have h := h1.mul (gr_sq_of hχ)
      rwa [show 1 + (m + m) = 2 * m + 1 by ring] at h
    obtain ⟨Ce, g5⟩ := gr_energy hχ
    -- Young's inequality with the weight `⟨v⟩`
    have y1 : avg (fun v => χ v * ψ v) ≤ c * n / 2 * avg (fun v => ang v * χ v ^ 2) + (2 * (c * n))⁻¹ * avg (fun v => ψ v ^ 2 / ang v) := by
      rw [← avg_smul, ← avg_smul, ← avg_add (g4.smul _) (g3.smul _) (by linarith) (by linarith)]
      refine avg_mono_le (hχ.mul hψ) (((g4.smul _).up (show 2 * m + 1 ≤ 2 * m + 2 by linarith)).add (g3.smul _)) (by linarith) (by linarith) fun v => ?_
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
      refine avg_mono_le (g4.smul _) g5 (by linarith) (by linarith) fun v => ?_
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

/-- **The dual equation.** For a source that grows at most like `⟨v⟩^(j+1)`, `j ≥ 3`, there is `φ` with `𝓛_M φ = F` up to a polynomial in the null space,
`|φ| ≤ K ⟨v⟩^j`, and the bound for the energy. -/
lemma dual_sol_gen (H : CitedInputs) {P : ℝ} (hP : 1 ≤ P) (j : ℕ) (hj : 3 ≤ j) :
    ∃ K ≥ (1 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ → ∀ F : Vec3 → ℝ, Measurable F → (∀ v, |F v| ≤ ang v ^ (j + 1)) →
      ∃ φ : Vec3 → ℝ, Measurable φ ∧ (∀ v, |φ v| ≤ K * ang v ^ j) ∧
        (∃ α β₀ β₁ β₂ γ : ℝ, ∀ v : Vec3, linL (maxwellian a U θ) φ v = F v - (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2)) ∧
        (∫ v, ang v * (maxwellian a U θ v * φ v ^ 2)) ≤ K * ∫ v, maxwellian a U θ v * (F v ^ 2 / ang v) := by
  have hjr : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  obtain ⟨C, hC, hsol⟩ := std_sol_gen H hjr
  have hP0 : 0 < P := by linarith
  have hC0 : 0 < C := by linarith
  set B : ℝ := P ^ 2 * (3 * P) ^ (j + 1) with hB
  have hB0 : 0 < B := by positivity
  set K : ℝ := C * B * (3 * P ^ 2) ^ j + 9 * C * P ^ 6 with hK
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (3 * P) ^ (j + 1) := one_le_pow₀ (by linarith)
    rw [hB]; nlinarith
  have hK1 : 1 ≤ C * B * (3 * P ^ 2) ^ j := by
    have h1 : (1 : ℝ) ≤ (3 * P ^ 2) ^ j := one_le_pow₀ (by linarith)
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
  have hψg : Gr ((j : ℝ) + 1) B ψ := ⟨hψm, fun z => by
    have h1 := hFb (lam • z + U)
    have h2 := pow_le_pow_left₀ (ang_pos _).le (hangT z) (j + 1)
    have e4 : ang z ^ ((j : ℝ) + 1) = ang z ^ (j + 1) := by exact_mod_cast Real.rpow_natCast (ang z) (j + 1)
    rw [hψ, abs_mul, abs_of_pos (by positivity : 0 < (a * lam)⁻¹), e4]
    calc (a * lam)⁻¹ * |F (lam • z + U)| ≤ P ^ 2 * (3 * P * ang z) ^ (j + 1) := mul_le_mul hali (h1.trans h2) (abs_nonneg _) (by positivity)
      _ = _ := by rw [hB, mul_pow (3 * P) (ang z)]; ring⟩
  obtain ⟨χ, hχ, eχ, enχ⟩ := hsol B hB0 ψ hψg
  have hmS : Measurable fun v : Vec3 => lam⁻¹ • (v - U) := by fun_prop
  refine ⟨fun v => χ (lam⁻¹ • (v - U)), hχ.meas.comp hmS, fun v => ?_, ?_, ?_⟩
  · -- the growth
    have h1 := hχ.bd (lam⁻¹ • (v - U))
    have e3 : ang (lam⁻¹ • (v - U)) ^ (j : ℝ) = ang (lam⁻¹ • (v - U)) ^ j := Real.rpow_natCast _ j
    rw [e3] at h1
    have h2 := pow_le_pow_left₀ (ang_pos _).le (ang_inv_map hP hb v) j
    calc _ ≤ C * B * (3 * P ^ 2 * ang v) ^ j := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C * B * (3 * P ^ 2) ^ j * ang v ^ j := by rw [mul_pow (3 * P ^ 2) (ang v)]; ring
      _ ≤ K * ang v ^ j := mul_le_mul_of_nonneg_right (by have : 0 ≤ 9 * C * P ^ 6 := by positivity
                                                          linarith) (pow_pos (ang_pos v) j).le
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
    have G1 : Gr (1 + ((j : ℝ) + j)) (3 * P * (C * B * (C * B))) (fun z => ang (lam • z + U) * χ z ^ 2) := by
      have h1 : Gr 1 (3 * P) (fun z : Vec3 => ang (lam • z + U)) := ⟨hang1.comp hmT, fun z => by
        rw [Real.rpow_one, abs_of_pos (ang_pos _)]; exact hangT z⟩
      exact h1.mul gs
    have G2 : Gr (1 + ((j : ℝ) + j)) (1 * (C * B * (C * B))) (fun z => ang z * χ z ^ 2) := by
      have h1 : Gr 1 1 (fun v : Vec3 => ang v) := ⟨hang1, fun v => by rw [Real.rpow_one, one_mul, abs_of_pos (ang_pos v)]⟩
      exact h1.mul gs
    have s1 : avg (fun z => ang (lam • z + U) * χ z ^ 2) ≤ 3 * P * avg (fun z => ang z * χ z ^ 2) := by
      rw [← avg_smul]
      refine avg_mono_le G1 (G2.smul _) (by positivity) (by positivity) fun z => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hangT z) (sq_nonneg _)
    have hFq : ∀ z : Vec3, F (lam • z + U) ^ 2 ≤ (3 * P) ^ (2 * (j + 1)) * ang z ^ (2 * (j + 1)) := fun z => by
      have h1 := (hFb (lam • z + U)).trans (pow_le_pow_left₀ (ang_pos _).le (hangT z) (j + 1))
      calc F (lam • z + U) ^ 2 = |F (lam • z + U)| ^ 2 := (sq_abs _).symm
        _ ≤ ((3 * P * ang z) ^ (j + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by rw [← pow_mul, mul_pow (3 * P) (ang z), mul_comm (j + 1) 2]
    have e8 : ∀ z : Vec3, ang z ^ ((2 * (j + 1) : ℕ) : ℝ) = ang z ^ (2 * (j + 1)) := fun z => Real.rpow_natCast (ang z) _
    have G3 : Gr ((2 * (j + 1) : ℕ) : ℝ) ((3 * P) ^ (2 * (j + 1))) (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) :=
      ⟨((hF.comp hmT).pow_const 2).div (hang1.comp hmT), fun z => by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (ang_pos _).le), e8]
        exact (div_le_self (sq_nonneg _) (one_le_ang _)).trans (hFq z)⟩
    have G4 : Gr ((2 * (j + 1) : ℕ) : ℝ) ((a * lam)⁻¹ ^ 2 * (3 * P) ^ (2 * (j + 1))) (fun z => ψ z ^ 2 / ang z) :=
      ⟨(hψm.pow_const 2).div hang1, fun z => by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (ang_pos _).le), e8]
        refine (div_le_self (sq_nonneg _) (one_le_ang _)).trans ?_
        rw [hψ]
        simp only
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hFq z) (by positivity)⟩
    have s2 : avg (fun z => ψ z ^ 2 / ang z) ≤ (a * lam)⁻¹ ^ 2 * (3 * P) * avg (fun z => F (lam • z + U) ^ 2 / ang (lam • z + U)) := by
      rw [← avg_smul]
      refine avg_mono_le G4 (G3.smul _) (by positivity) (by positivity) fun z => ?_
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
          have : 0 ≤ C * B * (3 * P ^ 2) ^ j := by positivity
          linarith

end GasFollowsEuler.NearDual
