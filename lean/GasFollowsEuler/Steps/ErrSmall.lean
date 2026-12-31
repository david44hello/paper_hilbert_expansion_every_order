-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.CorrBounds

public import GasFollowsEuler.Steps.ErrSmallAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The correction is small. -/
theorem corr_small {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {c : RefConst}, c.Good → ∀ α ∈ Ioc (0 : ℝ) α₀, ∀ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution (growthExp p) zeta₁ χ₁ →
      IsLinSolution (growthExp p) zeta₄ χ₄ → ∀ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        |∫ v, g v * corr F χ₁ χ₄ β t₀ t y v| ≤
          C * A t y * (velEnt g (F.gas t y) ^ α + cutRadius β t₀ t ^ (-α)) ∧
        0 ≤ quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g ∧
        quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g ≤ C * t₀ ^ (8 * β) * A t y ^ 2 := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  obtain ⟨α₀, hα₀, H⟩ := moment_errors hp hp13
  refine ⟨α₀, hα₀, fun {c} hc α hα χ₁ χ₄ h₁ h₄ W hW => ?_⟩
  obtain ⟨C1, hC1, H1⟩ := H hc α hα W hW 1 one_pos
  obtain ⟨C2, hC2, κ, hκ, H2⟩ := corr_bounds hc hm2 hm3 h₁ h₄
  obtain ⟨C3, hC3, H3⟩ := ErrAux.gas_corr_small hc h₁ h₄ hα.1.le
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨C4, hC4, H4⟩ := ErrAux.moment_diff (p := p) (k := growthExp p + 1) (by linarith) hK hW
  obtain ⟨C5, hC5, H5⟩ := ErrAux.gas_moment (growthExp p) hK
  obtain ⟨C6, hC6, H6⟩ := ErrAux.cut_moment hp hW
  obtain ⟨C7, hC7, H7⟩ := ErrAux.adm_moment_unif (p := p) (k := 1) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  have hm := hc.m_pos
  set S0 : ℝ := 33282 * C2 ^ 2 with hS0
  have hS00 : 0 ≤ S0 := by positivity
  set Cq : ℝ := (4 * c.m)⁻¹ * (4 * S0 * (C6 * C7)) with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  refine ⟨C2 * C1 + C3 + Cq, by nlinarith, fun β γ t₀ T t y F A r g h => ?_⟩
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  obtain ⟨e0, -, -, b1, -, -⟩ := H1 β γ t₀ T t y F A r g h
  have hφ := fun v => (H2 β t₀ T F A r h.β_pos h.β_le h.t₀_ge h.ref t h.t_mem y v).2.1
  have hφc := ErrAux.continuous_corr h₁ h₄ F β t₀ t y
  have hA := h.ref.A_nonneg t h.t_mem y
  have hθ := h.ref.box_θ t h.t_mem y
  have hT : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow h.t₀_ge (by linarith [h.β_pos])
  have b3 := H3 β t₀ T t y F A r h.ref h.t_mem hR
  obtain ⟨i4, -⟩ := H4 g _ h.adm hM
  obtain ⟨i5, -⟩ := H5 _ hM
  obtain ⟨i6, b6⟩ := H6 β γ t₀ t g h.β_pos h.β_γ h.t₀_ge h.t_mem.1 h.adm.meas h.adm.nonneg h.split (2 * growthExp p)
    ⟨by linarith, by linarith⟩
  obtain ⟨i7, b7⟩ := H7 g h.adm
  simp only [Real.rpow_one] at i7 b7
  set φ := corr F χ₁ χ₄ β t₀ t y with hφdef
  set Rc := cutRadius β t₀ t with hRc
  set M := F.gas t y with hMdef
  set e := velEnt g M with he
  have hea : 0 ≤ e ^ α := Real.rpow_nonneg e0 _
  have hRa : 0 ≤ Rc ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hφ2 : ∀ v, |φ v| ≤ C2 * A t y * ang v ^ growthExp p := fun v => (hφ v).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [ErrAux.one_le_min_ang hR v]) (min_le_left _ _) (by linarith))
      (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · -- the integral of `g φ`
    have iM : Integrable (fun v => M v * φ v) := by
      refine (i5.const_mul (C2 * A t y)).mono' (hM.meas.mul hφc.measurable).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hM.pos v).le, Real.norm_eq_abs]
      calc M v * |φ v| ≤ M v * (C2 * A t y * ang v ^ growthExp p) := mul_le_mul_of_nonneg_left (hφ2 v) (hM.pos v).le
        _ = _ := by ring
    have hpt : ∀ v, ‖(g v - M v) * φ v‖ ≤ C2 * A t y * (ang v ^ (growthExp p + 1) * |g v - M v|) := fun v => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |g v - M v| * |φ v| ≤ |g v - M v| * (C2 * A t y * ang v ^ (growthExp p + 1)) := by
            refine mul_le_mul_of_nonneg_left ((hφ2 v).trans ?_) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (ErrAux.ang_rpow_mono v (by linarith)) (by positivity)
        _ = _ := by ring
    have iD : Integrable (fun v => (g v - M v) * φ v) :=
      (i4.const_mul (C2 * A t y)).mono' ((h.adm.meas.sub hM.meas).mul hφc.measurable).aestronglyMeasurable (Eventually.of_forall hpt)
    have heq : (∫ v, g v * φ v) = (∫ v, (g v - M v) * φ v) + ∫ v, M v * φ v := by
      rw [← integral_add iD iM]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      ring
    have b8 : |∫ v, (g v - M v) * φ v| ≤ C2 * A t y * (C1 * e ^ α) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (i4.const_mul (C2 * A t y)) (Eventually.of_forall hpt)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left b1 (by positivity)
    rw [heq]
    calc _ ≤ C2 * A t y * (C1 * e ^ α) + C3 * A t y * Rc ^ (-α) := (abs_add_le _ _).trans (add_le_add b8 b3)
      _ ≤ (C2 * C1 + C3 + Cq) * A t y * e ^ α + (C2 * C1 + C3 + Cq) * A t y * Rc ^ (-α) := by
        have n1 : 0 ≤ (C3 + Cq) * (A t y * e ^ α) := by positivity
        have n2 : 0 ≤ (C2 * C1 + Cq) * (A t y * Rc ^ (-α)) := by positivity
        linarith
      _ = _ := by ring
  · unfold quadForm
    refine mul_nonneg (by have : 0 < F.θ t y := by linarith
                          positivity) (integral_nonneg fun q => ?_)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (h.adm.nonneg _) (h.adm.nonneg _))) (sq_nonneg _)
  · have hS : 0 ≤ S0 * A t y ^ 2 := by positivity
    have habs : ∀ v, |g v| = g v := fun v => abs_of_nonneg (h.adm.nonneg v)
    obtain ⟨-, b9⟩ := ErrAux.bilin_bound (a := g) (b := g) (μ := fun v => min (ang v) Rc ^ (2 * growthExp p))
      (Ψ := fun q => collDiff φ q.1.1 q.1.2 q.2.1 ^ 2) hS h.adm.meas h.adm.meas
      ((ErrAux.measurable_collDiff hφc.measurable).pow_const 2)
      (fun v => Real.rpow_nonneg (by linarith [ErrAux.one_le_min_ang hR v]) _)
      (fun q => by
        rw [abs_of_nonneg (sq_nonneg _)]
        refine (ErrAux.collDiff_sq_le (by positivity) hR (by linarith) (by linarith) hφ q.1.1 q.1.2 q.2).trans (le_of_eq ?_)
        rw [hS0]; ring)
      (by simpa only [habs] using i7) (by simpa only [habs] using i6)
      (by simpa only [habs] using i7) (by simpa only [habs] using i6)
    simp only [habs] at b9
    have n6 : 0 ≤ ∫ v, ang v * min (ang v) Rc ^ (2 * growthExp p) * g v := integral_nonneg fun v =>
      mul_nonneg (mul_nonneg (ang_pos v).le (Real.rpow_nonneg (by linarith [ErrAux.one_le_min_ang hR v]) _)) (h.adm.nonneg v)
    have n7 : 0 ≤ ∫ v, ang v * g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (h.adm.nonneg v)
    have b10 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure) ≤
        2 * (S0 * A t y ^ 2) * ((C6 * t₀ ^ (8 * β)) * C7 + C7 * (C6 * t₀ ^ (8 * β))) := by
      refine ((le_abs_self _).trans b9).trans ?_
      gcongr
    unfold quadForm
    have hθi : (4 * F.θ t y)⁻¹ ≤ (4 * c.m)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc _ ≤ (4 * F.θ t y)⁻¹ * (2 * (S0 * A t y ^ 2) * ((C6 * t₀ ^ (8 * β)) * C7 + C7 * (C6 * t₀ ^ (8 * β)))) := by
          have : 0 < F.θ t y := by linarith
          gcongr
      _ ≤ (4 * c.m)⁻¹ * (2 * (S0 * A t y ^ 2) * ((C6 * t₀ ^ (8 * β)) * C7 + C7 * (C6 * t₀ ^ (8 * β)))) := by gcongr
      _ = Cq * t₀ ^ (8 * β) * A t y ^ 2 := by rw [hCq]; ring
      _ ≤ _ := by
        have : 0 ≤ C2 * C1 + C3 := by positivity
        gcongr; linarith

end GasFollowsEuler
