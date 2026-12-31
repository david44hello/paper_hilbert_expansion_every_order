-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import GasFollowsEuler.Steps.TwoFlowDense

public import GasFollowsEuler.Steps.EntropyBalanceAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The mixed reference as a measurable function

For the integrals over `(t, x)` the times are cut off at the ends of the interval. Then all functions are continuous or measurable everywhere.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The time `t`, cut off at the ends of the interval `[0, a]`. -/
noncomputable def clampT (a t : ℝ) : ℝ := max 0 (min a t)

theorem clampT_mem {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : clampT a t ∈ Icc 0 a := ⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩

theorem clampT_eq {a t : ℝ} (ht : t ∈ Icc 0 a) : clampT a t = t := by
  unfold clampT
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem clampT_continuous (a : ℝ) : Continuous (clampT a) := by unfold clampT; fun_prop

/-- The mass coordinate `y^A` is continuous in both variables. -/
theorem massMap_continuousOn {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) : ContinuousOn (Function.uncurry Y) (Icc 0 (T / ε) ×ˢ univ) := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hlip : ∀ t ∈ Icc 0 (T / ε), ∀ x x', |Y t x - Y t x'| ≤ k.K * |x - x'| := by
    intro t ht x x'
    have h1 : ∀ z ∈ (univ : Set ℝ), ‖deriv (Y t) z‖ ≤ k.K := by
      intro z _
      rw [(hY.space t ht z).deriv, Real.norm_eq_abs]
      obtain ⟨h2, _⟩ := hF.box_τ t ht (Y t z)
      have h3 : 0 < F.τ t (Y t z) := (inv_pos.mpr hK).trans_le h2
      unfold Approx.ρ
      rw [abs_of_pos (inv_pos.mpr h3)]
      exact (inv_anti₀ (inv_pos.mpr hK) h2).trans (le_of_eq (inv_inv _))
    have h4 := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hY.space t ht z).differentiableAt) h1
      (mem_univ x') (mem_univ x)
    simpa only [Real.norm_eq_abs] using h4
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hc : ContinuousWithinAt (fun s => Y s x) (Icc 0 (T / ε)) t := (hY.time t ht x).continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at hc ⊢
  intro e he
  obtain ⟨d, hd, h⟩ := hc (e / 2) (half_pos he)
  refine ⟨min d (e / (2 * k.K)), lt_min hd (by positivity), ?_⟩
  rintro ⟨s, z⟩ ⟨hs, -⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 := h hs (hdist.1.trans_le (min_le_left _ _))
  have h2 := hlip s hs z x
  have h3 : |z - x| < e / (2 * k.K) := hdist.2.trans_le (min_le_right _ _)
  have h4 : k.K * |z - x| < e / 2 := by
    calc k.K * |z - x| < k.K * (e / (2 * k.K)) := mul_lt_mul_of_pos_left h3 hK
      _ = e / 2 := by field_simp
  rw [Real.dist_eq] at h1 ⊢
  simp only [Function.uncurry]
  calc |Y s z - Y t x| = |(Y s z - Y s x) + (Y s x - Y t x)| := by ring_nf
    _ ≤ |Y s z - Y s x| + |Y s x - Y t x| := abs_add_le _ _
    _ < e := by linarith

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The mass coordinate of the gas and the one of the approximate solution, with the time cut off. -/
theorem clamp_coord (hS : Setting k T ε p T' U F r Y f f₀ y) :
    Continuous (fun q : ℝ × ℝ => y (clampT T' q.1) q.2) ∧ Continuous (fun q : ℝ × ℝ => Y (clampT T' q.1) q.2) := by
  have h1 : Continuous fun q : ℝ × ℝ => (clampT T' q.1, q.2) := ((clampT_continuous T').comp continuous_fst).prodMk continuous_snd
  have h2 : ∀ q : ℝ × ℝ, clampT T' q.1 ∈ Icc 0 T' := fun q => clampT_mem hS.hT'.1 _
  exact ⟨hS.coord.cont.comp_continuous h1 fun q => ⟨h2 q, mem_univ _⟩,
    (massMap_continuousOn hS.approx hS.map).comp_continuous h1 fun q => ⟨⟨(h2 q).1, (h2 q).2.trans hS.hT'.2⟩, mem_univ _⟩⟩

/-- A function of `(t, y')` that is continuous on the strip, taken at the mass coordinate of the gas or of the approximate solution. -/
theorem clamp_comp (hS : Setting k T ε p T' U F r Y f f₀ y) {g : ℝ → ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 (T / ε), ∀ z, ContinuousAt (Function.uncurry g) (t, z)) {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    Continuous fun q : ℝ × ℝ => g (clampT T' q.1) (w q) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h2 : clampT T' q.1 ∈ Icc 0 (T / ε) := ⟨(clampT_mem hS.hT'.1 _).1, (clampT_mem hS.hT'.1 _).2.trans hS.hT'.2⟩
  have h3 : ContinuousAt (fun q : ℝ × ℝ => (clampT T' q.1, w q)) q :=
    (((clampT_continuous T').comp continuous_fst).prodMk hw).continuousAt
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (clampT T' q.1, w q)) (g := Function.uncurry g) (hg _ h2 _) h3

/-- The mixed reference with the time cut off. -/
noncomputable def clampHat (F : Approx) (Y y : ℝ → ℝ → ℝ) (T' t x : ℝ) : Loc := F.hat Y (clampT T' t) x (y (clampT T' t) x)

theorem clampHat_eq {t : ℝ} (ht : t ∈ Icc 0 T') (x : ℝ) : clampHat F Y y T' t x = F.hat Y t x (y t x) := by
  unfold clampHat
  rw [clampT_eq ht]

theorem approx_contAt (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) :
    ContinuousAt (Function.uncurry F.ρ) (t, z) ∧ ContinuousAt (Function.uncurry F.u) (t, z) ∧ ContinuousAt (Function.uncurry F.θ) (t, z) := by
  refine ⟨?_, (hF.smooth_u t ht z).continuousAt, (hF.smooth_θ t ht z).continuousAt⟩
  have h1 : F.τ t z ≠ 0 := ((inv_pos.mpr (by linarith [hF.good.one_le_K])).trans_le (hF.box_τ t ht z).1).ne'
  exact (hF.smooth_τ t ht z).continuousAt.inv₀ h1

/-- The parameters and the functions of the mixed reference are measurable. -/
theorem clampHat_meas (hS : Setting k T ε p T' U F r Y f f₀ y) :
    Continuous (fun q : ℝ × ℝ => (clampHat F Y y T' q.1 q.2).S.ρ) ∧ Continuous (fun q : ℝ × ℝ => (clampHat F Y y T' q.1 q.2).S.u) ∧
      Continuous (fun q : ℝ × ℝ => (clampHat F Y y T' q.1 q.2).S.θ) ∧
      Continuous (fun q : (ℝ × ℝ) × Vec3 => (clampHat F Y y T' q.1.1 q.1.2).ψ q.2) := by
  obtain ⟨hy, hYc⟩ := clamp_coord hS
  have hu : Continuous fun q : ℝ × ℝ => F.u (clampT T' q.1) (Y (clampT T' q.1) q.2) :=
    clamp_comp hS (g := F.u) (fun t ht z => (approx_contAt hS.approx ht z).2.1) hYc
  refine ⟨clamp_comp hS (g := F.ρ) (fun t ht z => (approx_contAt hS.approx ht z).1) hy, hu,
    clamp_comp hS (g := F.θ) (fun t ht z => (approx_contAt hS.approx ht z).2.2) hy, ?_⟩
  rw [continuous_iff_continuousAt]
  intro q
  have h2 : clampT T' q.1.1 ∈ Icc 0 (T / ε) := ⟨(clampT_mem hS.hT'.1 _).1, (clampT_mem hS.hT'.1 _).2.trans hS.hT'.2⟩
  have hc : Continuous fun q : (ℝ × ℝ) × Vec3 => q.2 - F.u (clampT T' q.1.1) (Y (clampT T' q.1.1) q.1.2) • e1 :=
    continuous_snd.sub ((hu.comp continuous_fst).smul continuous_const)
  have h3 : ContinuousAt (fun q : (ℝ × ℝ) × Vec3 => ((clampT T' q.1.1, y (clampT T' q.1.1) q.1.2),
      q.2 - F.u (clampT T' q.1.1) (Y (clampT T' q.1.1) q.1.2) • e1)) q :=
    ((((clampT_continuous T').comp (continuous_fst.comp continuous_fst)).prodMk (hy.comp continuous_fst)).prodMk hc).continuousAt
  have h4 : ContinuousAt (fun q : (ℝ × ℝ) × Vec3 => F.ψ₀ (clampT T' q.1.1) (y (clampT T' q.1.1) q.1.2)
      (q.2 - F.u (clampT T' q.1.1) (Y (clampT T' q.1.1) q.1.2) • e1)) q :=
    ContinuousAt.comp (f := fun q : (ℝ × ℝ) × Vec3 => ((clampT T' q.1.1, y (clampT T' q.1.1) q.1.2),
      q.2 - F.u (clampT T' q.1.1) (Y (clampT T' q.1.1) q.1.2) • e1)) (g := fun q : (ℝ × ℝ) × Vec3 => F.ψ₀ q.1.1 q.1.2 q.2)
      (hS.approx.smooth_ψ _ h2 _ _).continuousAt h3
  have h5 : Continuous fun q : (ℝ × ℝ) × Vec3 =>
      Real.smoothTransition (2 - ‖q.2 - F.u (clampT T' q.1.1) (Y (clampT T' q.1.1) q.1.2) • e1‖ / F.Rs) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (hc.norm.div_const _))
  exact h5.continuousAt.mul h4

/-- `M̂ e^ψ` with the time cut off is measurable. -/
theorem clampHat_gas_meas (hS : Setting k T ε p T' U F r Y f f₀ y) :
    Measurable (fun q : (ℝ × ℝ) × Vec3 => (clampHat F Y y T' q.1.1 q.1.2).gas q.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := clampHat_meas hS
  have h1' : Measurable fun q : (ℝ × ℝ) × Vec3 => (clampHat F Y y T' q.1.1 q.1.2).S.ρ := (h1.comp continuous_fst).measurable
  have h2' : Measurable fun q : (ℝ × ℝ) × Vec3 => (clampHat F Y y T' q.1.1 q.1.2).S.u := (h2.comp continuous_fst).measurable
  have h3' : Measurable fun q : (ℝ × ℝ) × Vec3 => (clampHat F Y y T' q.1.1 q.1.2).S.θ := (h3.comp continuous_fst).measurable
  unfold Loc.gas State.gas maxwellian
  refine Measurable.mul (Measurable.mul (h1'.mul ((h3'.const_mul (2 * Real.pi)).pow_const _)) ?_) (Real.measurable_exp.comp h4.measurable)
  refine Real.measurable_exp.comp (Measurable.div ?_ (h3'.const_mul 2))
  exact ((((measurable_snd.sub (h2'.smul_const e1)).norm).pow_const 2)).neg

/-- The entropy at one point as a measurable function of `(t, x)`. -/
theorem clamp_velEnt_meas (hS : Setting k T ε p T' U F r Y f f₀ y) :
    Measurable fun q : ℝ × ℝ => velEnt (fun v => f q.1 (q.2, v)) (clampHat F Y y T' q.1 q.2).gas := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
    hS.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
  have h2 := clampHat_gas_meas hS
  have h3 : Measurable fun q : (ℝ × ℝ) × Vec3 => relDensity (f q.1.1 (q.1.2, q.2)) ((clampHat F Y y T' q.1.1 q.1.2).gas q.2) := by
    unfold relDensity
    exact ((h1.mul (Real.measurable_log.comp (h1.div h2))).sub h1).add h2
  exact h3.stronglyMeasurable.integral_prod_right.measurable

/-- `𝔇_ψ` as a measurable function of `(t, x)`. -/
theorem clamp_prod_meas (hS : Setting k T ε p T' U F r Y f f₀ y) :
    Measurable fun q : ℝ × ℝ => prodψ (clampHat F Y y T' q.1 q.2).ψ (fun v => f q.1 (q.2, v)) :=
  EntAux.entProdCorr_joint hS.sol.meas measurable_const (φ := fun q => (clampHat F Y y T' q.1 q.2).ψ) (clampHat_meas hS).2.2.2.measurable

/-- Almost every point has a gas with a finite norm. -/
theorem ae_velFin (hS : Setting k T ε p T' U F r Y f f₀ y) :
    ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)), VelFin fun v => f q.1 (q.2, v) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hS.hT'.1 hS.sol
  filter_upwards [ec_ae_velAdm_prod (s := 0) (t := T') hS.sol.meas (fun r hr => hS.sol.nonneg r hr) (fun r hr => hb r hr)] with q hq
  exact ⟨p, hS.hp, W, hq.2⟩

/-- Almost every point has a finite entropy production, if the total one is finite. -/
theorem ae_entProd (hS : Setting k T ε p T' U F r Y f f₀ y) (hD : totalProd f 0 T' < ⊤) :
    ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)), entProd (fun v => f q.1 (q.2, v)) ≠ ⊤ := by
  have h1 : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
    ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v)) 
      (hS.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
  have h2 : ∫⁻ q, entProd (fun v => f q.1 (q.2, v)) ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) ≠ ⊤ := by
    rw [lintegral_prod _ h1.aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hD)
    unfold totalProd
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_lt_top h1 h2] with q hq using hq.ne

end

/-- For `ψ = 0` the modified production is the entropy production. -/
theorem prodψ_zero (g : Vec3 → ℝ) : prodψ 0 g = entProd g := by
  have key : ∀ a b : ℝ, sqTerm a b 0 = dissipTerm a b := by
    intro a b
    unfold sqTerm dissipTerm
    by_cases h1 : a = 0 ∧ b = 0
    · rw [ite_eq_left h1, ite_eq_left h1]
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : a ≤ 0 ∨ b ≤ 0
    · rw [ite_eq_left h2, ite_eq_left h2]
    · have h2' := h2
      rw [not_or, not_le, not_le] at h2
      rw [ite_eq_right h2', ite_eq_right h2']
      congr 1
      unfold logMean
      rw [mul_zero, sub_zero]
      by_cases h3 : a = b
      · rw [h3]; simp
      · have h4 : Real.log b - Real.log a ≠ 0 := by
          intro h5
          exact h3 (Real.log_injOn_pos (mem_Ioi.mpr h2.1) (mem_Ioi.mpr h2.2) (by linarith))
        have h6 : b - a ≠ 0 := fun h => h3 (by linarith)
        rw [ite_eq_right h3, ite_eq_right h2', Real.log_div h2.1.ne' h2.2.ne']
        field_simp
        ring
  unfold prodψ entProdCorr entProd
  simp only [collDiff, Pi.zero_apply, add_zero, sub_zero, zero_div, key]

end HilbertExpansion
