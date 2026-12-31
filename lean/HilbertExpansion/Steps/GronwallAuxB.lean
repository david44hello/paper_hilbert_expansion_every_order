-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointOut

public import HilbertExpansion.Steps.PointFar

public import HilbertExpansion.Steps.PointGood

public import HilbertExpansion.Steps.GronwallAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 4.2, all cases together
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

open Classical in
/-- The right side of **Proposition 4.2** without the dissipation. -/
noncomputable def pointRhs (k : Consts) (κ₀ T ε t x y' : ℝ) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (P : Loc) (g : Vec3 → ℝ) : ℝ :=
  k.γ ε t * velEnt g P.gas + k.γ ε t * (if MixNear (k.C₁ T) ε x y' then Approx.z Y ε t x y' ^ 2 else 0)
    + ε ^ 2 * k.R ε ^ (2 * k.q + 1) * (if κ₀ ≤ velEnt g P.gas then dens g ^ 2 * bulkRadius g else 0)
    + (if MixNear (k.C₁ T) ε x y' then r t * Real.sqrt (velEnt g P.gas) + r t ^ 2 else 0)

open Classical in
/-- **Proposition 4.2.** -/
theorem point_bound (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → IsMassMap F (T / ε) Y → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g →
          entProd g ≠ ⊤ → prodψ (F.hat Y t x y').ψ g ≠ ⊤ ∧ 0 ≤ velEnt g (F.hat Y t x y').gas ∧
            F.iRate Y t x y' g + c₁ * (prodψ (F.hat Y t x y').ψ g).toReal ≤
              C * pointRhs ⟨K, c, C₀, q, K₀, b, δ⟩ κ₀ T ε t x y' r Y (F.hat Y t x y') g := by
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨κg, hκg, δg, hδg, A, hA⟩ := point_good H K c C₀ q K₀
  obtain ⟨bg, hbg, hgood⟩ := hA A le_rfl
  obtain ⟨κm, hκm, δm, hδm, hA'⟩ := point_much H K c C₀ q K₀
  obtain ⟨bm, hbm, hmuch⟩ := hA' A
  refine ⟨min bg (min bm (1 / (2 * (4 * q + 4)))), lt_min hbg (lt_min hbm (by positivity)), min δg δm,
    ⟨lt_min hδg.1 hδm.1, (min_le_left _ _).trans_lt hδg.2⟩, ?_⟩
  intro b hb δ hδ
  have hb1 : b ≤ bg := hb.2.trans (min_le_left _ _)
  have hb2 : b ≤ bm := hb.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb3 : b ≤ 1 / (2 * (4 * q + 4)) := hb.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hbq4 : b * (4 * q + 4) ≤ 1 / 2 := by
    calc b * (4 * q + 4) ≤ 1 / (2 * (4 * q + 4)) * (4 * q + 4) := mul_le_mul_of_nonneg_right hb3 (by positivity)
      _ = 1 / 2 := by field_simp
  have hbq : b * q ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by linarith) hb.1.le).trans hbq4
  have hδg' : δ ∈ Ioc 0 δg := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδm' : δ ∈ Ioc 0 δm := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hδ1 : δ ∈ Ioc 0 1 := ⟨hδ.1, hδg'.2.trans hδg.2.le⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = min κg κm := ⟨_, rfl⟩
  have hκ : κ₀ ∈ Ioo (0 : ℝ) 1 := by rw [hκ₀]; exact ⟨lt_min hκg.1 hκm.1, (min_le_left _ _).trans_lt hκg.2⟩
  obtain ⟨cg, hcg, Cg, hCg, eg, heg, hgood⟩ := hgood b ⟨hb.1, hb1⟩ δ hδg'
  obtain ⟨cm, hcm, em, hem, hmuch⟩ := hmuch b ⟨hb.1, hb2⟩ δ hδm'
  obtain ⟨cf, hcf, Cf, hCf, ef, hef, hfar⟩ := point_far H K c C₀ q K₀ hκ hb.1 hbq4 hδ1
  obtain ⟨_, _, el, hel, hmom⟩ := loc_moments (B := B) hm K' q hb.1 hbq
  obtain ⟨_, _, hcmp⟩ := prod_compare (B := B) hm K' q hb.1 hbq
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = min cg (min cm (min cf (max K 1)⁻¹)) := ⟨_, rfl⟩
  have hK1 : (0 : ℝ) < max K 1 := lt_max_of_lt_right one_pos
  have h1g : c₁ ≤ cg := by rw [hc₁]; exact min_le_left _ _
  have h1m : c₁ ≤ cm := by rw [hc₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h1f : c₁ ≤ cf := by rw [hc₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1K : c₁ ≤ (max K 1)⁻¹ := by rw [hc₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h10 : 0 < c₁ := by rw [hc₁]; exact lt_min hcg (lt_min hcm (lt_min hcf (inv_pos.mpr hK1)))
  refine ⟨κ₀, hκ, c₁, h10, Cg + Cf, by linarith, min eg (min em (min ef el)),
    ⟨lt_min heg.1 (lt_min hem.1 (lt_min hef.1 hel.1)), (min_le_left _ _).trans_lt heg.2⟩, ?_⟩
  intro ε hε T U F r Y hF hY t ht x y' g hg hgD
  have he1 : ε ∈ Ioc 0 eg := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have he2 : ε ∈ Ioc 0 em := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have he3 : ε ∈ Ioc 0 ef := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have he4 : ε ∈ Ioc 0 el := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hP := hadm b δ T ε U F r Y hF t ht x y'
  have hfin := (hcmp ε ⟨hε.1, hF.ε_le⟩ δ _ hP g hg hgD).1
  have he := (hmom ε he4 δ _ hP g hg).2.1
  refine ⟨hfin, he, ?_⟩
  obtain ⟨e, hee⟩ : ∃ e, e = velEnt g (F.hat Y t x y').gas := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (prodψ (F.hat Y t x y').ψ g).toReal := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact ENNReal.toReal_nonneg
  have hR0 : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε.1 _
  have hr0 : 0 ≤ r t := (pow_nonneg hε.1.le _).trans (hF.r_lower t ht)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; have := hε.1; positivity
  have hrad : 0 ≤ dens g ^ 2 * bulkRadius g :=
    mul_nonneg (sq_nonneg _) (Real.sInf_nonneg fun s hs => hs.1)
  -- the terms of the right side
  have hform : pointRhs ⟨K, c, C₀, q, K₀, b, δ⟩ κ₀ T ε t x y' r Y (F.hat Y t x y') g =
      γ * e + γ * (if MixNear (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε x y' then Approx.z Y ε t x y' ^ 2 else 0)
      + ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * (if κ₀ ≤ e then dens g ^ 2 * bulkRadius g else 0)
      + (if MixNear (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε x y' then r t * Real.sqrt e + r t ^ 2 else 0) := by
    unfold pointRhs
    rw [← hee, hγ]
    rfl
  rw [hform, ← hD]
  rw [← hee] at he
  have hsum : ∀ C' ≥ (1 : ℝ), C' ≤ Cg + Cf → ∀ z₁ z₂ z₃ : ℝ, 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ z₃ →
      C' * γ * e + C' * z₁ + C' * z₂ + C' * z₃ ≤ (Cg + Cf) * (γ * e + z₁ + z₂ + z₃) := by
    intro C' hC' hC'' z₁ z₂ z₃ h1 h2 h3
    calc C' * γ * e + C' * z₁ + C' * z₂ + C' * z₃ = C' * (γ * e + z₁ + z₂ + z₃) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC'' (by positivity)
  by_cases hS : MixNear (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε x y'
  swap
  · -- outside of `S`
    obtain ⟨h1, h2⟩ := point_out hF hY ht hS g
    have h3 : D = (entProd g).toReal := by rw [hD, h2, prodψ_zero]
    have h4 : c₁ ≤ F.θ t y' := by
      refine h1K.trans (le_trans ?_ (hF.box_θ t ht y').1)
      exact inv_anti₀ (by linarith [hF.good.one_le_K]) (le_max_left _ _)
    rw [h1, h3, ite_eq_right hS, ite_eq_right hS]
    have h5 : -(F.θ t y' * (entProd g).toReal) + c₁ * (entProd g).toReal ≤ 0 := by
      have := mul_le_mul_of_nonneg_right h4 (ENNReal.toReal_nonneg (a := entProd g))
      linarith
    refine h5.trans (mul_nonneg (by linarith) ?_)
    have h6 : 0 ≤ (if κ₀ ≤ e then dens g ^ 2 * bulkRadius g else 0) := by split_ifs <;> [exact hrad; exact le_rfl]
    have := hε.1
    positivity
  rw [ite_eq_left hS, ite_eq_left hS]
  have hz : 0 ≤ γ * Approx.z Y ε t x y' ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
  have hrr : 0 ≤ r t * Real.sqrt e + r t ^ 2 := by positivity
  rcases le_or_gt κ₀ e with hc | hc
  · -- far gas
    have h1 := hfar ε he3 T U F r Y hF t ht x y' g hg hgD (by rw [← hee]; exact hc)
    rw [← hee, ← hD, ← hγ] at h1
    rw [ite_eq_left hc]
    have h2 : 0 ≤ ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * (dens g ^ 2 * bulkRadius g) := by
      have := hε.1
      positivity
    have h3 := hsum Cf hCf (by linarith) _ _ _ hz h2 hrr
    have h4 : c₁ * D ≤ cf * D := mul_le_mul_of_nonneg_right h1f hD0
    have h5 : 0 ≤ Cf * (γ * Approx.z Y ε t x y' ^ 2) := mul_nonneg (by linarith) hz
    have h6 : 0 ≤ Cf * (r t * Real.sqrt e + r t ^ 2) := mul_nonneg (by linarith) hrr
    refine le_trans ?_ h3
    calc F.iRate Y t x y' g + c₁ * D ≤ (-(cf * D) + Cf * γ * e + Cf * ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * (dens g ^ 2 * bulkRadius g)) + cf * D :=
          add_le_add h1 h4
      _ = Cf * γ * e + Cf * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * (dens g ^ 2 * bulkRadius g)) := by ring
      _ ≤ _ := by linarith
  rw [ite_eq_right (not_le.mpr hc), mul_zero]
  rcases le_or_gt (entProd (bulkScale g)) (ENNReal.ofReal ((ε ^ (-b)) ^ A)⁻¹) with hs | hs
  · -- the points of `𝒢`
    have h1 := hgood ε he1 T U F r Y hF t ht x y' g hgD
      ⟨hg, by rw [← hee]; exact hc.trans_le (by rw [hκ₀]; exact min_le_left _ _), hs⟩
    rw [← hee, ← hD, ← hγ] at h1
    have h3 := hsum Cg hCg (by linarith) _ 0 _ hz le_rfl hrr
    have h4 : c₁ * D ≤ cg * D := mul_le_mul_of_nonneg_right h1g hD0
    refine le_trans ?_ h3
    calc F.iRate Y t x y' g + c₁ * D ≤ (-(cg * D) + Cg * γ * (e + Approx.z Y ε t x y' ^ 2) + Cg * (r t * Real.sqrt e + r t ^ 2)) + cg * D :=
          add_le_add h1 h4
      _ = _ := by ring
  · -- much dissipation
    have h1 := hmuch ε he2 T U F r Y hF t ht x y' g hg hgD (by rw [← hee]; exact hc.trans_le (by rw [hκ₀]; exact min_le_right _ _)) hs.le
    rw [← hD] at h1
    have h4 : c₁ * D ≤ cm * D := mul_le_mul_of_nonneg_right h1m hD0
    have h5 : 0 ≤ (Cg + Cf) * (γ * e + γ * Approx.z Y ε t x y' ^ 2 + 0 + (r t * Real.sqrt e + r t ^ 2)) := mul_nonneg (by linarith) (by positivity)
    linarith

end HilbertExpansion
