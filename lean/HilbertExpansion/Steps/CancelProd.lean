-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the entropy production and the test with `ψ`, (3.10)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Measurability and the passage from `ℝ≥0∞` to real numbers -/

theorem cp_meas_logMean {α : Type*} [MeasurableSpace α] {y z : α → ℝ} (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun x => logMean (y x) (z x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold logMean
  refine Measurable.ite (measurableSet_eq_fun hy hz) hy ?_
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
  · exact (hz.sub hy).div ((Real.measurable_log.comp hz).sub (Real.measurable_log.comp hy))

private lemma cp_meas_dissip {α : Type*} [MeasurableSpace α] {y z : α → ℝ} (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun x => dissipTerm (y x) (z x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold dissipTerm
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_eq_fun hy h0).inter (measurableSet_eq_fun hz h0)
  · refine Measurable.ite ?_ measurable_const ?_
    · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
    · exact ((hy.sub hz).mul (Real.measurable_log.comp (hy.div hz))).ennreal_ofReal

theorem cp_meas_sq {α : Type*} [MeasurableSpace α] {y z d : α → ℝ} (hy : Measurable y) (hz : Measurable z)
    (hd : Measurable d) : Measurable (fun x => sqTerm (y x) (z x) (d x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  have hl := cp_meas_logMean hy hz
  unfold sqTerm
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_eq_fun hy h0).inter (measurableSet_eq_fun hz h0)
  · refine Measurable.ite ?_ measurable_const ?_
    · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
    · exact ((((hz.sub hy).sub (hl.mul hd)).pow_const 2).div hl).ennreal_ofReal

theorem cp_fubini (F : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q ∂collMeasure) = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ, F (p, σ) ∂sphereProb) := hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

private lemma cp_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ≥0∞} (hm : Measurable F)
    (hf : (∫⁻ x, F x ∂μ) ≠ ⊤) :
    (∀ᵐ x ∂μ, F x ≠ ⊤) ∧ Integrable (fun x => (F x).toReal) μ ∧ (∫ x, (F x).toReal ∂μ) = (∫⁻ x, F x ∂μ).toReal :=
  ⟨(ae_lt_top hm hf).mono fun _ h => h.ne, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    integral_toReal hm.aemeasurable (ae_lt_top hm hf)⟩

/-! ### The identity at one collision -/

private lemma cp_point {r x y d : ℝ} (hr : 0 ≤ r) (hf : ENNReal.ofReal r * dissipTerm x y ≠ ⊤) :
    ENNReal.ofReal r * sqTerm x y d ≠ ⊤ ∧
      (ENNReal.ofReal r * sqTerm x y d).toReal + r * (d * (y - x - logMean x y * d)) =
        (ENNReal.ofReal r * dissipTerm x y).toReal + r * (-d) * (y - x) := by
  rcases hr.eq_or_lt with h | hr'
  · rw [← h]
    simp
  by_cases hv : x = 0 ∧ y = 0
  · obtain ⟨h1, h2⟩ := hv
    rw [h1, h2, logMean_self]
    simp [sqTerm, dissipTerm]
  by_cases hb : x ≤ 0 ∨ y ≤ 0
  · rw [dissipTerm, ite_eq_right hv, ite_eq_left hb, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr').ne'] at hf
    exact (hf rfl).elim
  have hx : 0 < x := lt_of_not_ge fun h => hb (Or.inl h)
  have hy : 0 < y := lt_of_not_ge fun h => hb (Or.inr h)
  have hL := logMean_pos hx hy
  have h3 := logMean_mul_log hx hy
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log y - Real.log x := ⟨_, rfl⟩
  have e1 : (x - y) * Real.log (x / y) = logMean x y * l ^ 2 := by
    rw [Real.log_div hx.ne' hy.ne', hl]
    linear_combination (-(Real.log y - Real.log x)) * h3
  rw [← hl] at h3
  rw [sqTerm_pos hx hy, dissipTerm, ite_eq_right hv, ite_eq_right hb, e1, ← hl]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (mul_nonneg hL.le (sq_nonneg _)), ENNReal.toReal_ofReal (mul_nonneg hL.le (sq_nonneg _))]
  linear_combination (-2 * r * d) * h3

private lemma cp_bound {r x y d L : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : |d| ≤ 2) (hL : 0 ≤ L) (hL1 : L ≤ x + y) :
    |r * (d * (y - x - L * d))| ≤ 6 * (r * x + r * y) := by
  have h1 : |y - x - L * d| ≤ 3 * (x + y) := by
    have a1 : |y - x| ≤ x + y := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |L * d| ≤ (x + y) * 2 := by
      rw [abs_mul, abs_of_nonneg hL]
      exact mul_le_mul hL1 hd (abs_nonneg _) (by linarith)
    have a3 := abs_sub (y - x) (L * d)
    linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hr]
  calc r * (|d| * |y - x - L * d|) ≤ r * (2 * (3 * (x + y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hd h1 (abs_nonneg _) (by norm_num)) hr
    _ = 6 * (r * x + r * y) := by ring

/-! ### The weak form -/

private lemma cp_weak {g ψ : Vec3 → ℝ} (hg : VelFin g) (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1 / 2) :
    Integrable (fun q => cnR q * (-(cnD ψ q)) * (cnY g q - cnX g q)) collMeasure ∧
      (∫ v, Q g v * ψ v) = 1 / 4 * ∫ q, cnR q * (-(cnD ψ q)) * (cnY g q - cnX g q) ∂collMeasure := by
  obtain ⟨p, hp, W, hW, hadm⟩ := hg.adm
  have hb' : ∀ v, |ψ v| ≤ 1 / 2 * ang v ^ 2 := fun v =>
    (hb v).trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_le_ang v)))
  obtain ⟨_, hi, he⟩ := integral_mul_Q_eq_quarter hp (zero_le_one.trans hW) (by norm_num) hadm.meas hψ hadm.nonneg hadm.bound hb'
  have hfun : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ *
      (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) *
      (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2)) =
      fun q => cnR q * (-(cnD ψ q)) * (cnY g q - cnX g q) := by
    funext q
    unfold cnR cnD cnY cnX collDiff
    ring
  rw [hfun] at hi he
  refine ⟨hi, ?_⟩
  rw [← he]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)

private lemma cp_delta {ψ : Vec3 → ℝ} (hb : ∀ v, |ψ v| ≤ 1 / 2) (q : (Vec3 × Vec3) × Sphere2) : |cnD ψ q| ≤ 2 := by
  have h1 := abs_le.1 (hb q.1.1)
  have h2 := abs_le.1 (hb q.1.2)
  have h3 := abs_le.1 (hb (vPost q.1.1 q.1.2 q.2.1))
  have h4 := abs_le.1 (hb (wPost q.1.1 q.1.2 q.2.1))
  rw [cn_diff]
  exact abs_le.2 ⟨by linarith [h1.2, h2.2, h3.1, h4.1], by linarith [h1.1, h2.1, h3.2, h4.2]⟩

private lemma cp_int_Y {g : Vec3 → ℝ} (hg : CnFine g) : Integrable (fun q => cnR q * cnY g q) collMeasure := by
  have hm : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => g z.1.1 * g z.1.2 :=
    (hg.meas.comp (measurable_fst.comp measurable_fst)).mul (hg.meas.comp (measurable_snd.comp measurable_fst))
  exact (cn_exchange (fun v w _ _ => g v * g w) hm (cn_int_X hg)).1

/-- (3.10), `𝔇 + ∫ Q ψ = 𝔇_ψ + 𝖶₁`. -/
theorem cn_production {g ψ : Vec3 → ℝ} (hg : VelFin g) (hD : entProd g ≠ ⊤) (hψ : Measurable ψ)
    (hb : ∀ v, |ψ v| ≤ 1 / 2) :
    Integrable (cnW ψ g) collMeasure ∧
      (entProd g).toReal + (∫ v, Q g v * ψ v) = (prodψ ψ g).toReal + 1 / 4 * (∫ q, cnW ψ g q ∂collMeasure) := by
  have hf := cn_fine_of_fin hg
  have mR := cn_meas_R
  have mX := cn_meas_X hg.meas
  have mY : Measurable (cnY g) := (hg.meas.comp measurable_vPost_triple).mul (hg.meas.comp measurable_wPost_triple)
  have mD : Measurable (cnD ψ) := ErrAux.measurable_collDiff hψ
  have mdis : Measurable fun q => ENNReal.ofReal (cnR q) * dissipTerm (cnX g q) (cnY g q) :=
    mR.ennreal_ofReal.mul (cp_meas_dissip mX mY)
  have msq : Measurable fun q => ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) :=
    mR.ennreal_ofReal.mul (cp_meas_sq mX mY mD)
  have hprod : entProd g = (1 / 4 : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (cnR q) * dissipTerm (cnX g q) (cnY g q) ∂collMeasure := by
    rw [cp_fubini _ mdis]
    rfl
  have hcorr : prodψ ψ g = (1 / 4 : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) ∂collMeasure := by
    rw [cp_fubini _ msq]
    unfold prodψ entProdCorr
    simp only [div_one]
    rfl
  have hq0 : (1 / 4 : ℝ≥0∞) ≠ 0 := by simp
  have hq : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
    rw [ENNReal.toReal_div]
    norm_num
  have hdf : (∫⁻ q, ENNReal.ofReal (cnR q) * dissipTerm (cnX g q) (cnY g q) ∂collMeasure) ≠ ⊤ := by
    intro h
    apply hD
    rw [hprod, h, ENNReal.mul_top hq0]
  obtain ⟨ad, iD, eD⟩ := cp_real mdis hdf
  obtain ⟨iB, hweak⟩ := cp_weak hg hψ hb
  have mW : Measurable (cnW ψ g) := mR.mul (mD.mul ((mY.sub mX).sub ((cp_meas_logMean mX mY).mul mD)))
  have iW : Integrable (cnW ψ g) collMeasure := by
    refine (((cn_int_X hf).add (cp_int_Y hf)).const_mul 6).mono' mW.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have hx : 0 ≤ cnX g q := mul_nonneg (hg.nonneg _) (hg.nonneg _)
    have hy : 0 ≤ cnY g q := mul_nonneg (hg.nonneg _) (hg.nonneg _)
    exact cp_bound (norm_nonneg _) hx hy (cp_delta hb q) (logMean_nonneg hx hy)
      ((logMean_le_max hx hy).trans (max_le_add_of_nonneg hx hy))
  have hgood := ad.mono fun q hq => cp_point (d := cnD ψ q) (norm_nonneg (q.1.1 - q.1.2)) hq
  have hsum : ∀ᵐ q ∂collMeasure, (ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q)).toReal =
      (ENNReal.ofReal (cnR q) * dissipTerm (cnX g q) (cnY g q)).toReal + cnR q * (-(cnD ψ q)) * (cnY g q - cnX g q) - cnW ψ g q :=
    hgood.mono fun q h => eq_sub_of_add_eq h.2
  have iS : Integrable (fun q => (ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q)).toReal) collMeasure :=
    ((iD.add iB).sub iW).congr (hsum.mono fun q h => h.symm)
  have hsf : (∫⁻ q, ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) ∂collMeasure) =
      ENNReal.ofReal (∫ q, (ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q)).toReal ∂collMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal iS (Filter.Eventually.of_forall fun q => ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hgood.mono fun q h => (ENNReal.ofReal_toReal h.1).symm)
  have eS : (∫⁻ q, ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q) ∂collMeasure).toReal =
      ∫ q, (ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q)).toReal ∂collMeasure := by
    rw [hsf, ENNReal.toReal_ofReal (integral_nonneg fun q => ENNReal.toReal_nonneg)]
  have eI : (∫ q, (ENNReal.ofReal (cnR q) * sqTerm (cnX g q) (cnY g q) (cnD ψ q)).toReal ∂collMeasure) =
      (∫ q, (ENNReal.ofReal (cnR q) * dissipTerm (cnX g q) (cnY g q)).toReal ∂collMeasure) +
        (∫ q, cnR q * (-(cnD ψ q)) * (cnY g q - cnX g q) ∂collMeasure) - ∫ q, cnW ψ g q ∂collMeasure := by
    rw [integral_congr_ae hsum]
    exact (integral_sub (iD.add iB) iW).trans (congrArg (fun z => z - ∫ q, cnW ψ g q ∂collMeasure) (integral_add iD iB))
  refine ⟨iW, ?_⟩
  rw [hprod, hcorr, hweak, ENNReal.toReal_mul, ENNReal.toReal_mul, hq, eS, eI, ← eD]
  ring

end HilbertExpansion
