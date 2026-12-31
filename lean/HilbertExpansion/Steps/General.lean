-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Gronwall

public import HilbertExpansion.Steps.FirstPass

public import GasFollowsEuler.Steps.TwoUnits

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 2.1
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The entropy relative to `F^A` in the two units. -/
private lemma gen_ent {ε : ℝ} (hε : 0 < ε) (F : Approx) (Y : ℝ → ℝ → ℝ) (g : Phase → ℝ) (t : ℝ) :
    relEnt g (F.fieldEps Y ε t) = ENNReal.ofReal ε * relEnt (mfpAt ε g) (F.field Y (t / ε)) := by
  have h1 : mfpAt ε (F.fieldEps Y ε t) = F.field Y (t / ε) := by
    funext z
    simp only [mfpAt, Approx.fieldEps]
    rw [mul_div_cancel_left₀ _ hε.ne']
  rw [← h1, relEnt_mfpAt hε]

private lemma gen_cancel {ε a : ℝ} (hε : 0 < ε) {X : ℝ≥0∞} (h : ENNReal.ofReal ε * X ≤ ENNReal.ofReal (ε * a)) :
    X ≤ ENNReal.ofReal a := by
  rw [ENNReal.ofReal_mul hε.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).mp h

private lemma gen_sol_mono {ε p T T' : ℝ} (h : T' ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p 0 (Icc 0 T) f f₀) : IsSolution ε p 0 (Icc 0 T') f f₀ where
  meas := hf.meas
  nonneg := fun t ht z => hf.nonneg t ⟨ht.1, ht.2.trans h⟩ z
  bounded := fun t ht => hf.bounded t ⟨ht.1, ht.2.trans h⟩
  init := hf.init
  mild := hf.mild.mono fun z hz t ht => hz t ⟨ht.1, ht.2.trans h⟩

private lemma gen_coord_mono {T T' : ℝ} (h : T' ≤ T) {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hy : IsMassCoord 0 0 (Icc 0 T) f y) : IsMassCoord 0 0 (Icc 0 T') f y where
  base := hy.base
  space := fun t ht => hy.space t ⟨ht.1, ht.2.trans h⟩
  time := hy.time.mono fun x hx t ht => hx t ⟨ht.1, ht.2.trans h⟩
  cont := hy.cont.mono (prod_mono_left (Icc_subset_Icc_right h))

/-- `𝗋 ≥ e^{K₀} T` if `ε ≥ e`. -/
private lemma gen_error_lower {k : Consts} {T ε e : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r)
    (he : 0 < e) (heε : e ≤ ε) : e ^ k.K₀ * T ≤ ∫ s in (0 : ℝ)..(T / ε), r s := by
  have hT := hF.T_pos
  have hε := hF.ε_pos
  have hTe : 0 ≤ T / ε := by positivity
  have h1 : (∫ _ in (0 : ℝ)..(T / ε), ε ^ k.K₀) ≤ ∫ s in (0 : ℝ)..(T / ε), r s :=
    intervalIntegral.integral_mono_on hTe intervalIntegrable_const hF.r_int hF.r_lower
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  refine le_trans ?_ h1
  have h2 : e ^ k.K₀ ≤ ε ^ k.K₀ := pow_le_pow_left₀ he.le heε _
  have h3 : T ≤ T / ε := by rw [le_div_iff₀ hε]; nlinarith [hF.ε_le]
  calc e ^ k.K₀ * T ≤ ε ^ k.K₀ * (T / ε) := mul_le_mul h2 h3 hT.le (by positivity)
    _ = _ := mul_comm _ _

/-- **Proposition 2.1.** Let `F` be an approximate solution with the error `r` near a smooth flow of Euler, and `𝗋 = ∫ r dt ≤ 1`. Then in the original
units `H(f(t) | F^A(t)) ≤ C (H(f₀ | F^A(0)) + 𝗋²)` for all `ε ∈ (0, 1]` and all data. The constant `C` does not depend on `ε` and on the gas.
The number `b` in the cut-off at the velocity `δ ε^{-b}` and the number `δ` have to be small. -/
theorem proposition_2_1 (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ C ≥ (1 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ), IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → IsMassMap F (T / ε) Y →
        (∫ s in (0 : ℝ)..(T / ε), r s) ≤ 1 →
        ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
          relEnt f₀ (F.fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
            relEnt (f t) (F.fieldEps Y ε t) ≤
              ENNReal.ofReal C * (relEnt f₀ (F.fieldEps Y ε 0) + ENNReal.ofReal ((∫ s in (0 : ℝ)..(T / ε), r s) ^ 2)) := by
  obtain ⟨b₁, hb₁, δ₁, hδ₁, hgr⟩ := gronwall H K c C₀ q K₀
  refine ⟨min b₁ (1 / (2 * (q + 1))), lt_min hb₁ (by positivity), δ₁, hδ₁, ?_⟩
  intro b hb δ hδ
  by_cases hk : (Consts.mk K c C₀ q K₀ b δ).Good
  swap
  · exact ⟨1, le_rfl, fun ε _ F r Y hF => absurd hF.good hk⟩
  have hbq : b * q ≤ 1 / 2 := by
    have h1 : b ≤ 1 / (2 * (q + 1)) := hb.2.trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc b * q ≤ 1 / (2 * (q + 1)) * (q + 1) := mul_le_mul h1 (by linarith) h2 (by positivity)
      _ = 1 / 2 := by field_simp
  have hT := hU.T_pos
  obtain ⟨C₁, hC₁, hfp⟩ := first_pass H hU ⟨K, c, C₀, q, K₀, b, δ⟩ hk hbq
  obtain ⟨C₂, hC₂, e₂, he₂, hback⟩ := lemma_5_2_back ⟨K, c, C₀, q, K₀, b, δ⟩ hk T
  obtain ⟨C₄, hC₄, e₄, he₄, hfwd⟩ := lemma_5_2 ⟨K, c, C₀, q, K₀, b, δ⟩ hk T
  obtain ⟨C₃, hC₃, e₃, he₃, hG⟩ := hgr b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ δ hδ T (C₂ * (2 * C₁))
  have hC10 : 0 < C₁ := by linarith
  have hC20 : 0 < C₂ := by linarith
  have hC30 : 0 < C₃ := by linarith
  have hC40 : 0 < C₄ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = min e₂ (min e₃ e₄) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min he₂.1 (lt_min he₃.1 he₄.1)
  have hee₂ : e ≤ e₂ := by rw [he]; exact min_le_left _ _
  have hee₃ : e ≤ e₃ := by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hee₄ : e ≤ e₄ := by rw [he]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w, hw⟩ : ∃ w, w = e ^ K₀ * T := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * C₁ + C₁ * (w ^ 2)⁻¹ + C₄ * C₃ * C₂ := ⟨_, rfl⟩
  have hCa : 0 < C₁ * (w ^ 2)⁻¹ := by positivity
  have hCb : 0 < C₄ * C₃ * C₂ := by positivity
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, by linarith, ?_⟩
  intro ε hε F r Y hF hY hr1 p hp f f₀ hm h0 hn hfin hf t ht
  have hε0 := hε.1
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = ∫ s in (0 : ℝ)..(T / ε), r s := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (relEnt f₀ (F.fieldEps Y ε 0)).toReal := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hh]; exact ENNReal.toReal_nonneg
  have hHh : relEnt f₀ (F.fieldEps Y ε 0) = ENNReal.ofReal h := by rw [hh, ENNReal.ofReal_toReal hfin.ne]
  have hfirst : ∀ t ∈ Icc 0 T, relEnt (f t) (F.fieldEps Y ε t) ≤ ENNReal.ofReal (C₁ * (h + ε)) := by
    intro t ht
    have h1 := hfp ε hε F r Y hF hY p hp f f₀ hm h0 hn hf t ht
    rwa [hHh, ← ENNReal.ofReal_add hh0 hε0.le, ← ENNReal.ofReal_mul hC10.le] at h1
  rw [hHh, ← hrr, ← ENNReal.ofReal_add hh0 (sq_nonneg _), ← ENNReal.ofReal_mul hC0.le]
  rcases le_or_gt ε h with hc1 | hc1
  · -- a large disturbance
    refine (hfirst t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * (h + ε) ≤ C₁ * (h + h) := by gcongr
      _ = 2 * C₁ * h := by ring
      _ ≤ C * (h + rr ^ 2) := mul_le_mul (by linarith) (by linarith [sq_nonneg rr]) hh0 hC0.le
  rcases le_or_gt ε e with hc2 | hc2
  swap
  · -- a mean free path that is not small
    refine (hfirst t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : w ≤ rr := by rw [hw, hrr]; exact gen_error_lower hF he0 hc2.le
    have h2 : 1 ≤ (w ^ 2)⁻¹ * rr ^ 2 := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hw0.le h1 2
    calc C₁ * (h + ε) ≤ C₁ * (h + (w ^ 2)⁻¹ * rr ^ 2) := by gcongr; exact hε.2.trans h2
      _ = C₁ * h + C₁ * (w ^ 2)⁻¹ * rr ^ 2 := by ring
      _ ≤ C * h + C * rr ^ 2 := add_le_add (mul_le_mul_of_nonneg_right (by linarith) hh0)
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      _ = C * (h + rr ^ 2) := by ring
  -- the main case, in the units of the mean free path
  have hTe : 0 ≤ T / ε := by positivity
  have hsol : IsSolution 1 p 0 (Icc 0 (T / ε)) (mfp ε f) (mfpAt ε f₀) := (isSolution_mfp hε0).mp hf
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hTe hsol
  have hmem : ∀ s ∈ Icc 0 (T / ε), ε * s ∈ Icc 0 T := by
    intro s hs
    refine ⟨mul_nonneg hε0.le hs.1, ?_⟩
    have h1 := (le_div_iff₀ hε0).mp hs.2
    linarith
  have hunit : ∀ s, ENNReal.ofReal ε * relEnt (mfp ε f s) (F.field Y s) = relEnt (f (ε * s)) (F.fieldEps Y ε (ε * s)) := by
    intro s
    rw [gen_ent hε0, mul_div_cancel_left₀ _ hε0.ne', mfp_eq]
  have hS : Setting ⟨K, c, C₀, q, K₀, b, δ⟩ T ε p (T / ε) U F r Y (mfp ε f) (mfpAt ε f₀) y :=
    ⟨hF, hY, hp, ⟨hTe, le_rfl⟩, hsol, hy⟩
  have hS0 : Setting ⟨K, c, C₀, q, K₀, b, δ⟩ T ε p 0 U F r Y (mfp ε f) (mfpAt ε f₀) y :=
    ⟨hF, hY, hp, ⟨le_rfl, hTe⟩, gen_sol_mono hTe hsol, gen_coord_mono hTe hy⟩
  have hbound : ∀ s ∈ Icc 0 (T / ε), relEnt (mfp ε f s) (F.field Y s) ≤ ENNReal.ofReal (2 * C₁) := by
    intro s hs
    refine gen_cancel hε0 ?_
    rw [hunit]
    refine (hfirst _ (hmem s hs)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * (h + ε) ≤ C₁ * (ε + ε) := by gcongr
      _ = ε * (2 * C₁) := by ring
  have hE₀ : ∀ s ∈ Icc 0 (T / ε), F.ent Y y (mfp ε f) s ≤ ENNReal.ofReal (C₂ * (2 * C₁)) := fun s hs =>
    (hback ε ⟨hε0, hc2.trans hee₂⟩ p (T / ε) U F r Y (mfp ε f) (mfpAt ε f₀) y hbq hS (2 * C₁) (by positivity) hbound s hs).2
  have hstart : F.ent Y y (mfp ε f) 0 ≤ ENNReal.ofReal (C₂ * (h / ε)) := by
    refine (hback ε ⟨hε0, hc2.trans hee₂⟩ p 0 U F r Y (mfp ε f) (mfpAt ε f₀) y hbq hS0 (h / ε) (by positivity) ?_ 0 ⟨le_rfl, le_rfl⟩).2
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    refine gen_cancel hε0 ?_
    rw [hunit, mul_zero, SFlow.relEnt_congr hf.init, hHh, mul_div_cancel₀ _ hε0.ne']
  obtain ⟨E, hE⟩ : ∃ E, E = C₃ * (C₂ * (h / ε) + rr ^ 2 / ε) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hsup : ∀ s ∈ Icc 0 (T / ε), F.ent Y y (mfp ε f) s ≤ ENNReal.ofReal E := by
    intro s hs
    have h1 := hG ε ⟨hε0, hc2.trans hee₃⟩ p U F r Y (mfp ε f) (mfpAt ε f₀) y hS hE₀ hr1 s hs
    rw [← hrr] at h1
    refine (le_add_right le_rfl).trans (h1.trans ?_)
    rw [hE, ENNReal.ofReal_mul hC30.le, ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
  have hs : t / ε ∈ Icc 0 (T / ε) := ⟨div_nonneg ht.1 hε0.le, div_le_div_of_nonneg_right ht.2 hε0.le⟩
  have hlast := (hfwd ε ⟨hε0, hc2.trans hee₄⟩ p (T / ε) U F r Y (mfp ε f) (mfpAt ε f₀) y hbq hS E hE0 hsup (t / ε) hs).2.2
  have h2 := hunit (t / ε)
  rw [mul_div_cancel₀ _ hε0.ne'] at h2
  rw [← h2]
  refine (mul_le_mul_right hlast _).trans ?_
  rw [← ENNReal.ofReal_mul hε0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ε * (C₄ * E) = C₄ * C₃ * C₂ * h + C₄ * C₃ * rr ^ 2 := by rw [hE]; field_simp
  have h4 : C₄ * C₃ ≤ C₄ * C₃ * C₂ := le_mul_of_one_le_right (by positivity) hC₂
  rw [h3]
  calc C₄ * C₃ * C₂ * h + C₄ * C₃ * rr ^ 2 ≤ C * h + C * rr ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) hh0) (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    _ = C * (h + rr ^ 2) := by ring

end HilbertExpansion
