-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelQuot

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: from the local family to the reference, the linear part
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The distance of two functions `M e^ψ` in the weighted norm. -/
private lemma ct_dist {Λ : ℝ} (hΛ : 1 ≤ Λ) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (P : Loc) (a : ℝ) (V : Vec3) (ϑ a' : ℝ) (V' : Vec3) (ϑ' : ℝ), Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1 / 2) →
      ErrDenseAux.ParBox Λ a V ϑ → ErrDenseAux.ParBox Λ a' V' ϑ' →
        Integrable (fun v => ang v ^ n * |P.locGas a V ϑ v - P.locGas a' V' ϑ' v|) ∧
        (∫ v, ang v ^ n * |P.locGas a V ϑ v - P.locGas a' V' ϑ' v|) ≤ C * ErrDenseAux.parDist a V ϑ a' V' ϑ' := by
  obtain ⟨C, hC, h⟩ := ErrDenseAux.wInt_maxwellian_sub_le hΛ (k := (n : ℝ)) (Nat.cast_nonneg n)
  obtain ⟨L, hL, hmom⟩ := NearDual.max_moments hΛ n
  refine ⟨2 * C, by linarith, fun P a V ϑ a' V' ϑ' hψ hb hp hp' => ?_⟩
  have h1 := h a V ϑ a' V' ϑ' hp hp'
  have mM := (ErrDenseAux.measurable_maxwellian a V ϑ).sub (ErrDenseAux.measurable_maxwellian a' V' ϑ')
  have mang := ErrDenseAux.measurable_ang.pow_const n
  have i1 : Integrable fun v => ang v ^ n * |maxwellian a V ϑ v - maxwellian a' V' ϑ' v| := by
    refine ((hmom a V ϑ hp).1.add (hmom a' V' ϑ' hp').1).mono' (mang.mul (continuous_abs.measurable.comp mM)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have k0 := pow_nonneg (ang_pos v).le n
    have k1 := mul_le_mul_of_nonneg_left (abs_sub (maxwellian a V ϑ v) (maxwellian a' V' ϑ' v)) k0
    rw [abs_of_pos (NearDual.box_max_pos hΛ hp v), abs_of_pos (NearDual.box_max_pos hΛ hp' v)] at k1
    show ‖ang v ^ n * |maxwellian a V ϑ v - maxwellian a' V' ϑ' v|‖ ≤ ang v ^ n * maxwellian a V ϑ v + ang v ^ n * maxwellian a' V' ϑ' v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg k0 (abs_nonneg _))]
    linarith only [k1]
  have hle : ∀ v, ang v ^ n * |P.locGas a V ϑ v - P.locGas a' V' ϑ' v| ≤ 2 * (ang v ^ n * |maxwellian a V ϑ v - maxwellian a' V' ϑ' v|) := fun v => by
    have k0 := pow_nonneg (ang_pos v).le n
    have k1 : P.locGas a V ϑ v - P.locGas a' V' ϑ' v = (maxwellian a V ϑ v - maxwellian a' V' ϑ' v) * Real.exp (P.ψ v) := (sub_mul _ _ _).symm
    have k2 : Real.exp (P.ψ v) ≤ 2 := by linarith [(abs_le.1 (cf_exp (hb v))).2]
    rw [k1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have k3 := mul_le_mul_of_nonneg_left k2 (mul_nonneg k0 (abs_nonneg (maxwellian a V ϑ v - maxwellian a' V' ϑ' v)))
    linarith only [k3]
  have mL : Measurable fun v => P.locGas a V ϑ v - P.locGas a' V' ϑ' v :=
    ((ErrDenseAux.measurable_maxwellian a V ϑ).mul (Real.measurable_exp.comp hψ)).sub
      ((ErrDenseAux.measurable_maxwellian a' V' ϑ').mul (Real.measurable_exp.comp hψ))
  have i2 : Integrable fun v => ang v ^ n * |P.locGas a V ϑ v - P.locGas a' V' ϑ' v| := by
    refine (i1.const_mul 2).mono' (mang.mul (continuous_abs.measurable.comp mL)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le n) (abs_nonneg _))]
    exact hle v
  refine ⟨i2, (integral_mono i2 (i1.const_mul 2) hle).trans ?_⟩
  have h2 : (∫ v, ang v ^ n * |maxwellian a V ϑ v - maxwellian a' V' ϑ' v|) =
      wInt (n : ℝ) (fun v => maxwellian a V ϑ v - maxwellian a' V' ϑ' v) := by
    unfold wInt
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by simp only [Real.rpow_natCast])
  rw [integral_const_mul, h2]
  linarith only [h1]

/-- From `F_b` to `F̂`, the part that is linear in `G`. -/
theorem cn_third {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) (Cb Kn C2 C4 : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ),
      CnData Cb Kn C2 C4 q b ε N P g a V ϑ →
        Integrable (fun v => (g v - P.locGas a V ϑ v) * (Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v))
          (volume.restrict (ballB (ε ^ (-b)) g)) ∧
        |∫ v in ballB (ε ^ (-b)) g,
            (g v - P.locGas a V ϑ v) * (Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v)| ≤
          C * ε * (Real.sqrt (velEnt g P.gas) * Real.sqrt (P.tt ε N g)) := by
  by_cases hCb : 1 ≤ Cb
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Cb hCb⟩
  obtain ⟨Λ, hΛ, hbox1, hbox2⟩ := cq_box hm B hCb
  obtain ⟨C₁, hC₁, hdiff⟩ := cq_diff K q
  obtain ⟨C₃, hC₃, hdist⟩ := ct_dist hΛ (q + 1)
  obtain ⟨L, hL, hmom⟩ := bd_F hΛ (q + 1)
  refine ⟨8 * C₁ * C₃ * Cb * |C2| + 1, by have := abs_nonneg C2; have : 0 ≤ 8 * C₁ * C₃ * Cb * |C2| := by positivity
                                          linarith, fun ε hε δ P hP g a V ϑ D => ?_⟩
  have hd : ∀ z, |cnD P.ψ z| ≤ 1 / 2 := fun z => D.half z.1.1 z.1.2 z.2
  have hb1 := hdiff ε hε b hb m B δ P hP
  have hp : ErrDenseAux.ParBox Λ a V ϑ := hbox2 a V ϑ ⟨D.a_lo, D.a_hi, D.V_le, D.t_lo, D.t_hi⟩
  have hp' := hbox1 P.S hP.box
  have hΛ0 : 0 < Λ⁻¹ := by positivity
  have ha := hΛ0.trans_le hp.ρ_ge
  have hϑ := hΛ0.trans_le hp.θ_ge
  have ha' := hΛ0.trans_le hp'.ρ_ge
  have hϑ' := hΛ0.trans_le hp'.θ_ge
  have hD0 : 0 ≤ C₁ * ε := mul_nonneg (by linarith) hε.1.le
  have q1 := cq_quot hP.meas D.psi hd V ha hϑ
  have q2 := cq_quot hP.meas D.psi hd (P.S.u • e1) ha' hϑ'
  rw [← cq_gas P] at q2
  have fF := cn_fine_loc (P := P) V ha hϑ hP.meas D.psi
  have fH := cn_fine_loc (P := P) (P.S.u • e1) ha' hϑ' hP.meas D.psi
  rw [← cq_gas P] at fH
  have hF0 := cn_loc_pos P V ha hϑ
  have hH0 := cn_loc_pos P (P.S.u • e1) ha' hϑ'
  rw [← cq_gas P] at hH0
  obtain ⟨iu, eu⟩ := hdist P P.S.ρ (P.S.u • e1) P.S.θ a V ϑ hP.meas D.psi hp' hp
  have iF := (hmom P a V ϑ hp hP.meas D.psi).1
  have iH := (hmom P P.S.ρ (P.S.u • e1) P.S.θ hp' hP.meas D.psi).1
  rw [← cq_gas P] at iu eu iH
  have hpar := D.par
  have hmomG := D.mom
  have fg := cn_fine_of_fin D.fin
  have mu : Measurable fun v => P.gas v - P.locGas a V ϑ v := fH.meas.sub fF.meas
  -- the difference of the two quotients
  have key : ∀ v, |Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v| ≤
      8 * C₁ * C₃ * Cb * ε * Real.sqrt (velEnt g P.gas) * ang v ^ (q + 1) := by
    intro v
    have iF' : Integrable fun v => ang v ^ (q + 1) * |P.locGas a V ϑ v| :=
      iF.congr (Filter.Eventually.of_forall fun v => by simp only [abs_of_pos (hF0 v)])
    have iH' : Integrable fun v => ang v ^ (q + 1) * |P.gas v| :=
      iH.congr (Filter.Eventually.of_forall fun v => by simp only [abs_of_pos (hH0 v)])
    have j1 := (cq_kernel hP.meas hd fF.meas hD0 hb1 iF' v).1
    have j2 := (cq_kernel hP.meas hd fH.meas hD0 hb1 iH' v).1
    have j3 := (cq_kernel hP.meas hd mu hD0 hb1 iu v).2
    have e : cfK P.ψ P.gas v - cfK P.ψ (P.locGas a V ϑ) v = cfK P.ψ (fun v => P.gas v - P.locGas a V ϑ v) v := by
      unfold cfK
      rw [← integral_sub j2 j1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
    rw [q1, q2, e]
    refine j3.trans ?_
    have hdistle : ErrDenseAux.parDist P.S.ρ (P.S.u • e1) P.S.θ a V ϑ ≤ Cb * Real.sqrt (velEnt g P.gas) := by
      unfold ErrDenseAux.parDist
      rw [abs_sub_comm, norm_sub_rev, abs_sub_comm P.S.θ]
      exact hpar
    have k1 := eu.trans (mul_le_mul_of_nonneg_left hdistle (by linarith : 0 ≤ C₃))
    have k2 : 0 ≤ 8 * (C₁ * ε) * ang v ^ (q + 1) := mul_nonneg (by linarith) (pow_nonneg (ang_pos v).le _)
    have k3 := mul_le_mul_of_nonneg_left k1 k2
    linarith only [k3]
  obtain ⟨W, hW⟩ : ∃ W, W = 8 * C₁ * C₃ * Cb * ε * Real.sqrt (velEnt g P.gas) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; have := hε.1.le; positivity
  rw [← hW] at key
  have mG : Measurable fun v => g v - P.locGas a V ϑ v := fg.meas.sub fF.meas
  have iG : Integrable fun v => ang v * |g v - P.locGas a V ϑ v| := by
    refine (fg.int.add fF.int).mono' (ErrDenseAux.measurable_ang.mul (continuous_abs.measurable.comp mG)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have := mul_le_mul_of_nonneg_left (abs_sub (g v) (P.locGas a V ϑ v)) (ang_pos v).le
    show ‖ang v * |g v - P.locGas a V ϑ v|‖ ≤ ang v * |g v| + ang v * |P.locGas a V ϑ v|
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _))]
    linarith only [this]
  have iS : IntegrableOn (fun v => W * (ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|)) (ballB (ε ^ (-b)) g) :=
    (cq_ball_int mG iG (q + 4) (ε ^ (-b)) g).const_mul W
  have hle : ∀ v, ‖(g v - P.locGas a V ϑ v) * (Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v)‖ ≤
      W * (ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) := fun v => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 := mul_le_mul_of_nonneg_left (key v) (abs_nonneg (g v - P.locGas a V ϑ v))
    have k2 : ang v ^ (q + 1) ≤ ang v ^ (q + 4) := pow_le_pow_right₀ (one_le_ang v) (by omega)
    have k3 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hW0 (abs_nonneg (g v - P.locGas a V ϑ v)))
    linarith only [k1, k3]
  have mQ : Measurable fun v => (g v - P.locGas a V ϑ v) * (Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v) :=
    mG.mul (((ec_Q_meas_vel fH.meas).div fH.meas).sub ((ec_Q_meas_vel fF.meas).div fF.meas))
  refine ⟨Integrable.mono' iS mQ.aestronglyMeasurable (Filter.Eventually.of_forall hle), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le iS (Filter.Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul]
  have s1 := Real.sqrt_nonneg (P.tt ε N g)
  have k1 := mul_le_mul_of_nonneg_left (hmomG.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) s1)) hW0
  refine k1.trans ?_
  have k2 : 0 ≤ ε * (Real.sqrt (velEnt g P.gas) * Real.sqrt (P.tt ε N g)) := by have := hε.1.le; positivity
  rw [hW]
  linarith only [k2]

end HilbertExpansion
