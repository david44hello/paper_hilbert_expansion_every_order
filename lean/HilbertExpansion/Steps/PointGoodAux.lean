-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointForms

public import HilbertExpansion.Steps.Cancel

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Proposition 4.2 at the points of `𝒢`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A point of `𝒢` for the constant `κ` is one for each larger constant. -/
theorem pg_near_mono {P : Loc} {κ κ' R : ℝ} {A : ℕ} {g : Vec3 → ℝ} (hκ : κ ≤ κ') (h : P.Near κ A R g) : P.Near κ' A R g := by
  first
    | (cases h; constructor <;> first | assumption | exact lt_of_lt_of_le (by assumption) hκ | exact le_trans (by assumption) hκ)
    | (cases h; refine ⟨?_, ?_, ?_⟩ <;> first | assumption | exact lt_of_lt_of_le (by assumption) hκ | exact le_trans (by assumption) hκ)
    | (cases h; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | assumption | exact lt_of_lt_of_le (by assumption) hκ | exact le_trans (by assumption) hκ)

/-- The gas at a point of `𝒢` has a finite norm. -/
theorem pg_near_fin {P : Loc} {κ R : ℝ} {A : ℕ} {g : Vec3 → ℝ} (h : P.Near κ A R g) : VelFin g := by
  first
    | exact h.1
    | exact h.2.1
    | exact h.2.2
    | exact h.2.2.1

theorem pg_ball_meas (R : ℝ) (g : Vec3 → ℝ) : MeasurableSet (ballB R g) := by
  first
    | exact measurableSet_closedBall
    | exact measurableSet_ball
    | (unfold ballB; exact measurableSet_closedBall)
    | (unfold ballB; exact measurableSet_ball)
    | (unfold ballB; exact measurableSet_le (by fun_prop) (by fun_prop))
    | (unfold ballB; exact measurableSet_lt (by fun_prop) (by fun_prop))

/-- The definition of `𝖨`, see (4.2). -/
theorem pg_iRate (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (g : Vec3 → ℝ) :
    F.iRate Y t x y' g = -(F.θ t y' * ((entProd g).toReal + ∫ v, Q g v * (F.hat Y t x y').ψ v)) + ∫ v, F.jRate Y t x y' g v := by
  first
    | with_reducible rfl
    | (unfold Approx.iRate; ring1)
    | (unfold Approx.iRate; simp only [Approx.hat]; ring1)

/-- The definition of `𝖩`, see (4.2). -/
theorem pg_jRate (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (g : Vec3 → ℝ) (v : Vec3) :
    F.jRate Y t x y' g v =
      (deriv (fun s => F.θ s y') t + (v 0 * dens g - massFlux g) * deriv (F.θ t) y') * relDensity (g v) ((F.hat Y t x y').gas v)
        - F.θ t y' * ((g v - (F.hat Y t x y').gas v) * F.logRate Y t x y' g v) := by
  first
    | with_reducible rfl
    | (unfold Approx.jRate; ring1)
    | (unfold Approx.jRate; simp only [Approx.hat]; ring1)

/-- The temperature of the reference lies between two positive constants. -/
theorem pg_theta (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ m > (0 : ℝ), ∃ B : ℝ, ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ x y' : ℝ, m ≤ F.θ t y' ∧ F.θ t y' ≤ B := by
  obtain ⟨m, hm, B, K', h⟩ := hat_adm K c C₀ q K₀
  refine ⟨m, hm, B, fun b δ T ε U F r Y hF t ht x y' => ?_⟩
  have h0 := h b δ T ε U F r Y hF t ht x y'
  first
    | exact ⟨h0.1.2.2.2.1, h0.1.2.2.2.2⟩
    | exact ⟨h0.1.2.2.1, h0.1.2.2.2.2⟩
    | exact ⟨h0.1.2.2.2.2.1, h0.1.2.2.2.2.2⟩
    | exact ⟨h0.1.2.2.1.1, h0.1.2.2.1.2⟩
    | exact ⟨h0.1.2.2.1, h0.1.2.2.2⟩

/-- The Maxwellian of Lemma 3.2 together with its bounds: `local_exists` and `local_bounds` with the same constant. -/
theorem pg_local (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ Cb ≥ (1 : ℝ), ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N ≥ 1,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε →
        ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
          ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), Cb⁻¹ ≤ a ∧ a ≤ Cb ∧ ‖V‖ ≤ Cb ∧ Cb⁻¹ ≤ ϑ ∧ ϑ ≤ Cb ∧
            |a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ| ≤ Cb * Real.sqrt (velEnt g P.gas) ∧
            (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ C * Real.sqrt (P.tt ε N g) ∧
            (∫ v in ballB (ε ^ (-b)) g, ang v * relDensity (g v) (P.locGas a V ϑ v)) ≤ C * (ε ^ (-b)) ^ 7 * P.tt ε N g := by
  obtain ⟨Cb, hCb, κa, hκa, δa, hδa, Aa, h1⟩ := local_exists H (B := B) hm K q
  obtain ⟨κb, hκb, δb, hδb, Ab, h2⟩ := local_bounds H (B := B) hm K q Cb
  refine ⟨Cb, hCb, min κa κb, ⟨lt_min hκa.1 hκb.1, (min_le_left _ _).trans_lt hκa.2⟩, min δa δb,
    ⟨lt_min hδa.1 hδb.1, (min_le_left _ _).trans_lt hδa.2⟩, max Aa Ab, fun A hA => ?_⟩
  obtain ⟨ba, hba, h1⟩ := h1 A ((le_max_left _ _).trans hA)
  obtain ⟨bb, hbb, h2⟩ := h2 A ((le_max_right _ _).trans hA)
  refine ⟨min ba bb, lt_min hba hbb, fun b hb N hN => ?_⟩
  obtain ⟨εa, hεa, h1⟩ := h1 b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩
  obtain ⟨C, hC, εb, hεb, h2⟩ := h2 b ⟨hb.1, hb.2.trans (min_le_right _ _)⟩ N hN
  refine ⟨C, hC, min εa εb, ⟨lt_min hεa.1 hεb.1, (min_le_left _ _).trans_lt hεa.2⟩, fun ε hε δ hδ P hP g hg => ?_⟩
  obtain ⟨a, V, ϑ, p1, p2, p3, p4, p5, p6, p7, p8⟩ := h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ
    ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ P hP g (pg_near_mono (min_le_left _ _) hg)
  obtain ⟨s1, s2⟩ := h2 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ P hP g
    (pg_near_mono (min_le_right _ _) hg) a V ϑ p1 p2 p3 p4 p5 p7 p8
  exact ⟨a, V, ϑ, p1, p2, p3, p4, p5, p6, s1, s2⟩

end HilbertExpansion
