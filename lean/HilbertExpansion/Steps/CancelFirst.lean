-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelBd

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the first integral in (3.12)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The first integral in (3.12). -/
theorem cn_first {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) (Cb Kn C2 C4 : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ),
      CnData Cb Kn C2 C4 q b ε N P g a V ϑ →
        |∫ z, cnE P.ψ g (P.locGas a V ϑ) (ballB (ε ^ (-b)) g) z ∂collMeasure| ≤
          C * (ε * (ε ^ (-b)) ^ (2 * q + 7)) * P.tt ε N g := by
  by_cases hCb : 1 ≤ Cb
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Cb hCb⟩
  by_cases hKn : 1 ≤ Kn
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Kn hKn⟩
  obtain ⟨L, hL, hmain⟩ := bd_main hCb hKn q C2 C4 hb N
  obtain ⟨C₁, hC₁, hdiff⟩ := collDiff_le K q
  have hCL : 1 ≤ C₁ * L ^ 2 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hL)
  refine ⟨24 * (C₁ * L ^ 2), by linarith, fun ε hε δ P hP g a V ϑ D => ?_⟩
  have hgas : ∀ v, 0 ≤ P.gas v := fun v => (mul_pos (gas_nonneg hm hP.box v) (Real.exp_pos _)).le
  obtain ⟨iF, iG, iG1, eF, eG1, eG⟩ := hmain ε hε P g a V ϑ hP.meas hgas D
  have hCb0 : 0 < Cb⁻¹ := by positivity
  have hFm := (cn_fine_loc (P := P) V (hCb0.trans_le D.a_lo) (hCb0.trans_le D.t_lo) hP.meas D.psi).meas
  have hgm := D.fin.meas
  have hR1 := one_le_R hb.le hε
  have hS : MeasurableSet (ballB (ε ^ (-b)) g) := lb_ball_meas _ _
  have ht0 : 0 ≤ P.tt ε N g := lb_tt_nonneg hε.1.le N g
  have hd : ∀ z : (Vec3 × Vec3) × Sphere2, |Real.exp (cnD P.ψ z) - 1| ≤ 2 * (C₁ * ε * (ε ^ (-b)) ^ q) := fun z => by
    have h1 := D.half z.1.1 z.1.2 z.2
    have h2 := (hdiff ε hε b hb m B δ P hP z.1.1 z.1.2 z.2).2
    exact (Real.abs_exp_sub_one_le (h1.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have mΨ : Measurable fun z => Real.exp (cnD P.ψ z) - 1 :=
    (Real.measurable_exp.comp (ErrAux.measurable_collDiff hP.meas)).sub measurable_const
  obtain ⟨F, hF⟩ : ∃ F, F = P.locGas a V ϑ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = ballB (ε ^ (-b)) g := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = P.tt ε N g := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * (C₁ * ε * (ε ^ (-b)) ^ q) := ⟨_, rfl⟩
  rw [← hs] at hd
  rw [← hF, ← hSd, ← ht] at eG1
  rw [← hF, ← ht] at eG
  rw [← hF] at iF iG iG1 eF hFm
  rw [← hSd] at iG1 hS
  rw [← ht] at ht0
  rw [← hF, ← hSd, ← hR, ← ht]
  rw [← hR] at hs hR1
  clear hF hSd hR ht
  have mG : Measurable fun v => g v - F v := hgm.sub hFm
  have mG1 := mG.indicator hS.compl
  obtain ⟨j1, b1⟩ := bd_bilin hFm mG1 mΨ hd iF iG1
  obtain ⟨j2, b2⟩ := bd_bilin mG1 hFm mΨ hd iG1 iF
  obtain ⟨j3, b3⟩ := bd_bilin mG mG mΨ hd iG iG
  have hpt : ∀ z, cnE P.ψ g F S z =
      ‖z.1.1 - z.1.2‖ * (F z.1.1 * Sᶜ.indicator (fun v => g v - F v) z.1.2) * (Real.exp (cnD P.ψ z) - 1) +
      ‖z.1.1 - z.1.2‖ * (Sᶜ.indicator (fun v => g v - F v) z.1.1 * F z.1.2) * (Real.exp (cnD P.ψ z) - 1) +
      ‖z.1.1 - z.1.2‖ * ((g z.1.1 - F z.1.1) * (g z.1.2 - F z.1.2)) * (Real.exp (cnD P.ψ z) - 1) := by
    intro z
    have k1 : S.indicator (fun v => g v - F v) z.1.1 + Sᶜ.indicator (fun v => g v - F v) z.1.1 = g z.1.1 - F z.1.1 :=
      congrFun (Set.indicator_self_add_compl S (fun v => g v - F v)) z.1.1
    have k2 : S.indicator (fun v => g v - F v) z.1.2 + Sᶜ.indicator (fun v => g v - F v) z.1.2 = g z.1.2 - F z.1.2 :=
      congrFun (Set.indicator_self_add_compl S (fun v => g v - F v)) z.1.2
    unfold cnE cnT cnX cnR
    linear_combination (‖z.1.1 - z.1.2‖ * (Real.exp (cnD P.ψ z) - 1)) * (-(F z.1.2) * k1 - F z.1.1 * k2)
  have hsum : (∫ z, cnE P.ψ g F S z ∂collMeasure) =
      (∫ z : (Vec3 × Vec3) × Sphere2, ‖z.1.1 - z.1.2‖ * (F z.1.1 * Sᶜ.indicator (fun v => g v - F v) z.1.2) * (Real.exp (cnD P.ψ z) - 1) ∂collMeasure) +
      (∫ z : (Vec3 × Vec3) × Sphere2, ‖z.1.1 - z.1.2‖ * (Sᶜ.indicator (fun v => g v - F v) z.1.1 * F z.1.2) * (Real.exp (cnD P.ψ z) - 1) ∂collMeasure) +
      (∫ z : (Vec3 × Vec3) × Sphere2, ‖z.1.1 - z.1.2‖ * ((g z.1.1 - F z.1.1) * (g z.1.2 - F z.1.2)) * (Real.exp (cnD P.ψ z) - 1) ∂collMeasure) :=
    cn_split_three j1 j2 j3 hpt
  rw [hsum]
  have hs0 : 0 ≤ s := by rw [hs]; have := hε.1; positivity
  have n1 : 0 ≤ ∫ v, ang v * |F v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have n2 : 0 ≤ ∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have n3 : 0 ≤ ∫ v, ang v * |g v - F v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have p1 := mul_le_mul eF eG1 n2 (by linarith)
  have p3 := mul_le_mul eG eG n3 (mul_nonneg (by linarith) (Real.sqrt_nonneg t))
  have p3' : L * Real.sqrt t * (L * Real.sqrt t) = L ^ 2 * t := by
    have := Real.mul_self_sqrt ht0
    linear_combination L ^ 2 * this
  rw [p3'] at p3
  have q1 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ 4 * s)
  have q3 := mul_le_mul_of_nonneg_left p3 (by linarith : 0 ≤ 4 * s)
  rw [mul_comm (∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v|)] at b2
  refine (abs_add_three _ _ _).trans ?_
  have hpow : R ^ q ≤ R ^ (2 * q + 7) := pow_le_pow_right₀ hR1 (by omega)
  have hfin : 12 * s * (L ^ 2 * t) ≤ 24 * (C₁ * L ^ 2) * (ε * R ^ (2 * q + 7)) * t := by
    have r1 : 0 ≤ 24 * (C₁ * L ^ 2) * ε * t := mul_nonneg (mul_nonneg (by linarith) hε.1.le) ht0
    have r2 := mul_le_mul_of_nonneg_left hpow r1
    rw [hs]
    linarith only [r2]
  linarith only [b1, b2, b3, q1, q3, hfin]

end HilbertExpansion
