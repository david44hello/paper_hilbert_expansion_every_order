-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import GasFollowsEuler.Steps.TwoDispAux

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import HilbertExpansion.Steps.DisplaceMap

public import HilbertExpansion.Steps.DisplaceAux

import Mathlib.Tactic

@[expose] public section

/-!
# The displacement (Lemma 5.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The set `S(t)` with the constant `C₁`. For an approximate solution `C₁ = k.C₁ T`. -/
def nearSet (C₁ ε : ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ := {x : ℝ | MixNear C₁ ε x (y t x)}

private lemma di_sqrt {K E l : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E) (hl : 0 ≤ l) : K * E + Real.sqrt (K * E * l) ≤ K * (E + Real.sqrt (E * l)) := by
  have h1 : Real.sqrt (K * E * l) ≤ K * Real.sqrt (E * l) := by
    rw [mul_assoc, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) (by positivity)
  rw [mul_add]
  linarith

/-- **Lemma 5.2**, the first two claims and the first half of the display. Here `E` is a bound for `𝓔` on `[0, T']`. -/
theorem lemma_5_2 (k : Consts) (hk : k.Good) (T : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (p T' : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), k.b * k.q ≤ 1 / 2 → Setting k T ε p T' U F r Y f f₀ y → ∀ E ≥ (0 : ℝ),
        (∀ t ∈ Icc 0 T', F.ent Y y f t ≤ ENNReal.ofReal E) → ∀ t ∈ Icc 0 T',
          (∫⁻ x in nearSet (k.C₁ T) ε y t, ENNReal.ofReal (Approx.z Y ε t x (y t x) ^ 2)) ≤ ENNReal.ofReal (C * E) ∧
          (∀ x ∈ nearSet (k.C₁ T) ε y t, |x| ≤ C * (1 / ε + E)) ∧
          relEnt (f t) (F.field Y t) ≤ ENNReal.ofReal (C * E) := by
  have hK1 := hk.one_le_K
  have hK : 0 < k.K := by linarith
  have hC₁ : 0 < k.C₁ T := by
    have := hk.C₀_pos
    unfold Consts.C₁; positivity
  obtain ⟨A, hA, hdist⟩ := hat_dist_le k hk
  obtain ⟨N, hN, hnear⟩ := DispCore.near_square (m := k.K⁻¹) (B := k.K) (A := A * k.K) (L₀ := k.K ^ 3) (T := max T 0) (C₀ := k.C₁ T) (inv_pos.mpr hK) hK1
    (one_le_mul_of_one_le_of_one_le hA hK1) (by positivity) (le_max_right _ _) hC₁
  obtain ⟨C, hC, hch⟩ := hat_change k hk
  have hp : 0 ≤ C * (k.K + N) := by positivity
  refine ⟨N + C * (k.K + N), by linarith, 1 / 2, by norm_num, ?_⟩
  intro ε _ p T' U F r Y f f₀ y hbq hS E hE hent t ht
  have hF := hS.approx
  have hε0 := hF.ε_pos
  rw [max_eq_left hF.T_pos.le] at hnear
  have hrel : ∀ s ∈ Icc 0 T', relEnt (f s) (fun z => (F.hat Y s z.1 (y s z.1)).gas z.2) ≤ ENNReal.ofReal (k.K * E) := fun s hs => by
    rw [ENNReal.ofReal_mul hK.le]
    exact (ent_weight hS hbq hs).1.trans (mul_le_mul' le_rfl (hent s hs))
  have hD : DispCore.DistLe (A * k.K) E T' F.ρ (fun t x => F.u t (Y t x)) f y := by
    intro s hs a b hab
    refine (hdist ε T p T' U F r Y f f₀ y hbq hS s hs y (setting_cy hS hs) (k.K * E) (by positivity) (hrel s hs) a b hab).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (di_sqrt hK1 hE (sub_nonneg.mpr hab)) (by linarith)
  obtain ⟨h1, h2⟩ := hnear ε p T' F.ρ (fun t x => F.u t (Y t x)) Y f f₀ y y hε0 (approx_massFlow hF hS.map) hS.hp hS.hT' hS.sol hS.coord
    hS.coord.cont (fun _ _ _ => le_rfl) E hE hD t ht
  refine ⟨?_, fun x hx => (h1 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  · refine le_trans h2 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hE))
  · rw [field_eq]
    refine (hch ε T p T' U F r Y f f₀ y hbq hS t ht (y t) (Y t) (setting_cy hS ht) (setting_cY hS ht) (Or.inl ⟨rfl, rfl⟩) (k.K * E) (by positivity)
      (N * E) (by positivity) (hrel t ht) h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ N * E := by positivity
    calc C * (k.K * E + N * E) = C * (k.K + N) * E := by ring
      _ ≤ _ := by rw [add_mul]; linarith

/-- **Lemma 5.2**, the second half of the display and the claim for `s = 0` (take `T' = 0`): the entropy relative to `F^A` bounds the one relative to the mixed
reference, and the displacement. -/
theorem lemma_5_2_back (k : Consts) (hk : k.Good) (T : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (p T' : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), k.b * k.q ≤ 1 / 2 → Setting k T ε p T' U F r Y f f₀ y → ∀ E ≥ (0 : ℝ),
        (∀ t ∈ Icc 0 T', relEnt (f t) (F.field Y t) ≤ ENNReal.ofReal E) → ∀ t ∈ Icc 0 T',
          (∫⁻ x in nearSet (k.C₁ T) ε y t, ENNReal.ofReal (Approx.z Y ε t x (y t x) ^ 2)) ≤ ENNReal.ofReal (C * E) ∧
          F.ent Y y f t ≤ ENNReal.ofReal (C * E) := by
  have hK1 := hk.one_le_K
  have hK : 0 < k.K := by linarith
  have hC₁ : 0 < k.C₁ T := by
    have := hk.C₀_pos
    unfold Consts.C₁; positivity
  obtain ⟨A, hA, hdist⟩ := hat_dist_le k hk
  obtain ⟨N, hN, hnear⟩ := DispCore.near_square (m := k.K⁻¹) (B := k.K) (A := A) (L₀ := k.K ^ 3) (T := max T 0) (C₀ := k.C₁ T) (inv_pos.mpr hK) hK1
    hA (by positivity) (le_max_right _ _) hC₁
  obtain ⟨C, hC, hch⟩ := hat_change k hk
  have hp : 0 ≤ k.K * (C * (1 + N)) := by positivity
  refine ⟨N + k.K * (C * (1 + N)), by linarith, 1 / 2, by norm_num, ?_⟩
  intro ε _ p T' U F r Y f f₀ y hbq hS E hE hent t ht
  have hF := hS.approx
  have hε0 := hF.ε_pos
  rw [max_eq_left hF.T_pos.le] at hnear
  simp only [field_eq] at hent
  have hD : DispCore.DistLe A E T' F.ρ (fun t x => F.u t (Y t x)) f Y := fun s hs a b hab =>
    hdist ε T p T' U F r Y f f₀ y hbq hS s hs Y (setting_cY hS hs) E hE (hent s hs) a b hab
  obtain ⟨-, h2⟩ := hnear ε p T' F.ρ (fun t x => F.u t (Y t x)) Y f f₀ y Y hε0 (approx_massFlow hF hS.map) hS.hp hS.hT' hS.sol hS.coord
    ((massMap_continuousOn hF hS.map).mono (prod_mono (Icc_subset_Icc le_rfl hS.hT'.2) le_rfl))
    (fun _ _ _ => by rw [sub_self, abs_zero]; exact abs_nonneg _) E hE hD t ht
  refine ⟨le_trans h2 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hE)), ?_⟩
  have h3 := hch ε T p T' U F r Y f f₀ y hbq hS t ht (Y t) (y t) (setting_cY hS ht) (setting_cy hS ht) (Or.inr ⟨rfl, rfl⟩) E hE
      (N * E) (by positivity) (hent t ht) h2
  refine (ent_weight hS hbq ht).2.trans ((mul_le_mul' le_rfl h3).trans ?_)
  rw [← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ N * E := by positivity
  calc k.K * (C * (E + N * E)) = k.K * (C * (1 + N)) * E := by ring
    _ ≤ _ := by rw [add_mul]; linarith

end HilbertExpansion
