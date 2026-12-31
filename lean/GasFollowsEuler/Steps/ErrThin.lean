-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.CorrBounds

public import GasFollowsEuler.Steps.Pressure

public import GasFollowsEuler.Steps.ErrThinAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `|𝖱₂| ≤ C A ρ^{1/2}` for `ρ ≤ 1`. -/
private lemma err₂_small {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution (growthExp p) zeta₁ χ₁) (h₄ : IsLinSolution (growthExp p) zeta₄ χ₄) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
      dens g ≤ 1 → |err₂ F χ₁ χ₄ β t₀ t y g| ≤ C * A t y * √(dens g) := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  obtain ⟨C1, hC1, H1⟩ := ErrAux.thin_means hp hW
  obtain ⟨C2, hC2, κ, hκ, H2⟩ := corr_bounds hc hm2 hm3 h₁ h₄
  obtain ⟨C3, hC3, H3⟩ := ErrAux.adm_moment_unif (p := p) (k := growthExp p + 1) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  obtain ⟨C4, hC4, H4⟩ := ErrAux.thin_moment hp hW
  obtain ⟨C5, hC5, H5⟩ := ErrAux.thin_entFlux hp hW
  have hC := hc.one_le_C
  have hsum : 0 ≤ 258 * C2 * (C3 * C4) + c.C * C1 + c.C * C5 := by positivity
  refine ⟨1 + 258 * C2 * (C3 * C4) + c.C * C1 + c.C * C5, by linarith, fun β γ t₀ T t y F A r g h hρ1 => ?_⟩
  have hR := h.one_le_cut
  have hA := h.ref.A_nonneg t h.t_mem y
  have hs := h.ref.slopes t h.t_mem y
  obtain ⟨i3, b3⟩ := H3 g h.adm
  obtain ⟨-, i4, -, hρ0, b4, -⟩ := H4 g h.adm
  have hr := Real.sqrt_nonneg (dens g)
  have ha : |F.a t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.b t y); linarith
  have hb : |F.b t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.a t y); linarith
  -- the collision term
  have e1 : |∫ v, Q g v * corr F χ₁ χ₄ β t₀ t y v| ≤ 258 * (C2 * A t y) * (C3 * (C4 * √(dens g))) := by
    refine (ErrAux.collision_bound hp (by linarith) (by positivity) hR (by linarith) (by linarith) h.adm
      (ErrAux.continuous_corr h₁ h₄ F β t₀ t y).measurable
      (fun v => (H2 β t₀ T F A r h.β_pos h.β_le h.t₀_ge h.ref t h.t_mem y v).2.1) i4 i3).trans ?_
    have n1 : 0 ≤ ∫ v, ang v * g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (h.adm.nonneg v)
    gcongr
  -- the other two terms
  have e2 : |dens g * F.a t y * stress g| ≤ (c.C * A t y) * (C1 * √(dens g)) ∧
      |dens g * F.b t y * entFlux g| ≤ (c.C * A t y) * (C5 * √(dens g)) := by
    rcases eq_or_lt_of_le hρ0 with h0 | hρ
    · rw [← h0]; simp
    · obtain ⟨t0, t1, -, t3⟩ := H1 g h.adm hρ
      have h5 : dens g ≤ √(dens g) := by
        calc dens g = √(dens g) * √(dens g) := (Real.mul_self_sqrt hρ.le).symm
          _ ≤ √(dens g) * 1 := by gcongr; exact Real.sqrt_le_one.mpr hρ1
          _ = _ := mul_one _
      have h6 : |stress g| ≤ C1 := by
        have n1 : 0 ≤ ∫ v, (v 0 - velU g) ^ 2 * g v := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (h.adm.nonneg v)
        have n2 : 0 ≤ dens g * tempV g := by positivity
        unfold stress
        rw [abs_le]; constructor <;> linarith
      constructor
      · rw [abs_mul, abs_mul, abs_of_pos hρ]
        calc dens g * |F.a t y| * |stress g| ≤ √(dens g) * (c.C * A t y) * C1 := by gcongr
          _ = _ := by ring
      · rw [abs_mul, abs_mul, abs_of_pos hρ]
        calc dens g * |F.b t y| * |entFlux g| = |F.b t y| * (dens g * |entFlux g|) := by ring
          _ ≤ _ := mul_le_mul hb (H5 g h.adm hρ hρ1) (by positivity) (by positivity)
  have e3 : |err₂ F χ₁ χ₄ β t₀ t y g| ≤ 258 * (C2 * A t y) * (C3 * (C4 * √(dens g))) + (c.C * A t y) * (C1 * √(dens g)) +
      (c.C * A t y) * (C5 * √(dens g)) := by
    unfold err₂
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2.1)) e2.2)
  have n3 : 0 ≤ A t y * √(dens g) := by positivity
  refine e3.trans ?_
  linear_combination n3

/-- The quadratic errors where the density is small. There `𝖾` and `𝖯` are at least a constant `κ` that does not depend on
the bound `W` for the norm, and `𝖱₂` is at most `(κ/2) A`. -/
theorem thin_errors {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ κ > (0 : ℝ), ∀ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution (growthExp p) zeta₁ χ₁ → IsLinSolution (growthExp p) zeta₄ χ₄ →
      ∀ W ≥ (1 : ℝ), ∃ ρ₀ ∈ Ioo (0 : ℝ) 1,
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        dens g ≤ ρ₀ → κ ≤ velEnt g (F.gas t y) ∧ κ ≤ macroP (F.τ t y) (F.ent t y) g ∧
          |err₂ F χ₁ χ₄ β t₀ t y g| ≤ κ / 2 * A t y := by
  have hm := hc.m_pos
  have hm1 := hc.m_le
  have hB := hc.one_le_B
  have hB0 : 0 < c.B := by linarith
  set κ : ℝ := c.m / (4 * c.B ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκm : c.m / c.B ^ 2 = 4 * κ := by rw [hκ]; field_simp
  have hκB : 4 * κ ≤ c.B⁻¹ := by
    rw [← hκm, ← one_div, div_le_div_iff₀ (by positivity) hB0]; nlinarith
  have hκ1 : κ ≤ 1 / 4 := by
    have : c.B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    linarith
  refine ⟨κ, hκ0, fun χ₁ χ₄ h₁ h₄ W hW => ?_⟩
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨C1, hC1, H1⟩ := err₂_small hc hp h₁ h₄ hW
  obtain ⟨C2, hC2, H2⟩ := ErrAux.macroP_lower hp hm hm1 hB hW
  obtain ⟨C3, hC3, H3⟩ := ErrAux.velEnt_bounds hp hK hW
  obtain ⟨C4, hC4, H4⟩ := ErrAux.thin_moment hp hW
  obtain ⟨C5, hC5, H5⟩ := ErrAux.gas_moment 0 hK
  set s : ℝ := κ / (2 * (C1 + C2)) with hs
  have hs0 : 0 < s := by positivity
  have hsC : (C1 + C2) * s = κ / 2 := by rw [hs]; field_simp
  have hs1 : s ≤ κ / 2 := by nlinarith
  refine ⟨s ^ 2, ⟨by positivity, by nlinarith⟩, fun β γ t₀ T t y F A r g h hρ => ?_⟩
  have hM := h.gasBd hKb y
  have hA := h.ref.A_nonneg t h.t_mem y
  have hτ := h.ref.box_τ t h.t_mem y
  have hθ := h.ref.box_θ t h.t_mem y
  obtain ⟨i0, -, -, hρ0, -, -⟩ := H4 g h.adm
  have hr : √(dens g) ≤ s := Real.sqrt_le_iff.mpr ⟨hs0.le, hρ⟩
  have hr0 := Real.sqrt_nonneg (dens g)
  have hρs : dens g ≤ κ / 2 := by nlinarith
  have hρ1 : dens g ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i5, -⟩ := H5 _ hM
    simp only [Real.rpow_zero, one_mul] at i5
    have h6 := ErrAux.velEnt_lower i0 h.adm.nonneg i5 hM.pos (H3 g _ h.adm hM).1
    have hθ0 : 0 < F.θ t y := by linarith
    have h7 : dens (F.gas t y) = (F.τ t y)⁻¹ := ErrAux.dens_gas hθ0
    have h8 : c.B⁻¹ ≤ (F.τ t y)⁻¹ := inv_anti₀ (by linarith) hτ.2
    rw [h7] at h6
    linarith
  · have h6 := H2 (F.τ t y) (F.θ t y) g hτ.1 hτ.2 hθ.1 hθ.2 h.adm hρ1
    have h7 : C2 * √(dens g) ≤ κ / 2 := by
      rw [← hsC]; nlinarith
    rw [hκm] at h6
    change κ ≤ macroP (F.τ t y) (Real.log (F.τ t y) + 3 / 2 * Real.log (F.θ t y)) g
    linarith
  · refine (H1 β γ t₀ T t y F A r g h hρ1).trans ?_
    have h7 : C1 * √(dens g) ≤ κ / 2 := by
      rw [← hsC]; nlinarith
    calc C1 * A t y * √(dens g) = (C1 * √(dens g)) * A t y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 hA

end GasFollowsEuler
