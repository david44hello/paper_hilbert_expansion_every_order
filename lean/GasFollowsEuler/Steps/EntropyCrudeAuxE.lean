-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.EntropyCrudeAuxD

public import GasFollowsEuler.Steps.EntropyCrudeAuxN

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the inequality with a cut-off function in extended numbers
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The inequality with a cut-off function. -/
lemma cut_ineq {c : RefConst} (hc : c.Good) {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ {t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
      {y : ℝ → ℝ → ℝ}, Ctx c p W t₀ T x₀ F A r f f₀ y → ∀ {Cχ L : ℝ} {χ : ℝ → ℝ}, IsCut Cχ L χ →
      ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → t ≤ T → ∀ {Y : ℝ → ℝ≥0∞},
        (∀ q ∈ Icc s t, (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤ Y q) →
        entW F y f (wt χ) t +
            (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) ≤
          entW F y f (wt χ) s + (∫⁻ q in Icc s t, ENNReal.ofReal K * (1 + entW F y f (wt χ) q)) +
            ∫⁻ q in Icc s t, Y q := by
  obtain ⟨K₁, hK₁, h₁⟩ := balance_bound hc hp hW
  have hlo := lo_pos hc
  have hC := hc.one_le_C
  have hCl := hc.Cl_nonneg 1
  set a₁ : ℝ := 4 / lo c * c.Cl 1 with ha₁
  set a₂ : ℝ := c.C * (4 / lo c * (lo c)⁻¹) with ha₂
  have ha₁0 : 0 ≤ a₁ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  refine ⟨K₁ * (a₁ + a₂) + 1, by nlinarith, ?_⟩
  intro t₀ T x₀ F A r f f₀ y h Cχ L χ hχ s t hs hst ht Y hY
  have hsI : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hsub : ∀ q ∈ Icc s t, q ∈ Icc t₀ T := fun q hq => ⟨hs.trans hq.1, hq.2.trans ht⟩
  have h1 := entropy_cutoff hc hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg hs hst ht
  have h2 := entropy_cutoff_nonneg hc hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg hs hst ht
  obtain ⟨-, hs0, hsE⟩ := entW_real h hχ hsI
  obtain ⟨-, ht0, htE⟩ := entW_real h hχ htI
  have hX : ENNReal.ofReal (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v))) ≤
      ∫⁻ q in Icc s t, ENNReal.ofReal (K₁ * (a₁ + a₂) + 1) * (1 + entW F y f (wt χ) q) := by
    refine ofReal_interval_le hst fun q hq => ?_
    have hqI := hsub q hq
    have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal (χ x * balance F q (y q x) (fun v => f q (x, v))) ≤
        ENNReal.ofReal K₁ * (wt χ x * ENNReal.ofReal (A q (y q x))) := by
      filter_upwards [slice_adm h hqI] with x hx
      have h3 := (h₁ t₀ T F A r h.ref q hqI (y q x) _ hx).1
      rw [ENNReal.ofReal_mul (hχ.nonneg x), mul_left_comm, ← ENNReal.ofReal_mul (p := K₁) (by linarith)]
      unfold wt
      gcongr
      exact (le_abs_self _).trans h3
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h4 := A_space h hqI (wt_meas hχ) (wt_le hχ)
    calc _ ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal a₁ + ENNReal.ofReal a₂ * entW F y f (wt χ) q) := by gcongr
      _ ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal (a₁ + a₂) * 1 + ENNReal.ofReal (a₁ + a₂) * entW F y f (wt χ) q) := by
          rw [mul_one]; gcongr <;> linarith
      _ = ENNReal.ofReal (K₁ * (a₁ + a₂)) * (1 + entW F y f (wt χ) q) := by
          rw [ENNReal.ofReal_mul (p := K₁) (by linarith)]; ring
      _ ≤ _ := by gcongr; linarith
  have hYY : ENNReal.ofReal (∫ q in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) ≤
      ∫⁻ q in Icc s t, Y q := ofReal_interval_le hst hY
  calc _ ≤ ENNReal.ofReal (∫ z : Phase, χ z.1 * wEnt F y f t z) + _ := add_le_add (le_of_eq htE.symm) h1
    _ = ENNReal.ofReal ((∫ z : Phase, χ z.1 * wEnt F y f s z)
        + (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v)))
        + ∫ q in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) := by
        rw [← ENNReal.ofReal_add ht0 h2]; congr 1; ring
    _ ≤ ENNReal.ofReal (∫ z : Phase, χ z.1 * wEnt F y f s z)
        + ENNReal.ofReal (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v)))
        + ENNReal.ofReal (∫ q in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) :=
        ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
    _ ≤ _ := by rw [hsE]; gcongr

end EntAux

end GasFollowsEuler
