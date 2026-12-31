-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.GronwallAuxA

public import HilbertExpansion.Steps.Displace

public import HilbertExpansion.Steps.Moments

import Mathlib.MeasureTheory.Order.Group.Lattice

import Mathlib.Tactic

@[expose] public section

/-!
# Integrals of the pointwise bound over `(t, x)`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- An integrated inequality `I + c p ≤ G` with an integrable function `I` of any sign and a production `p ≥ 0`. -/
theorem int_step {α : Type*} [MeasurableSpace α] {μ : Measure α} {I G : α → ℝ} {p : α → ℝ≥0∞} (hI : Integrable I μ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ q ∂μ, p q ≠ ⊤ ∧ I q + c * (p q).toReal ≤ G q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a + ∫ q, I q ∂μ) :
    ENNReal.ofReal b + ENNReal.ofReal c * ∫⁻ q, p q ∂μ ≤ ENNReal.ofReal a + ∫⁻ q, ENNReal.ofReal (G q) ∂μ := by
  have hAm : AEMeasurable (fun q => ENNReal.ofReal (I q)) μ := hI.1.aemeasurable.ennreal_ofReal
  have hNm : AEMeasurable (fun q => ENNReal.ofReal (-I q)) μ := hI.1.aemeasurable.neg.ennreal_ofReal
  have hfin : ∀ J : α → ℝ, Integrable J μ → ∫⁻ q, ENNReal.ofReal (J q) ∂μ ≠ ⊤ := fun J hJ =>
    (lt_of_le_of_lt (lintegral_mono fun q => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)) hJ.2).ne
  have hA : ∫⁻ q, ENNReal.ofReal (I q) ∂μ ≠ ⊤ := hfin I hI
  have hN : ∫⁻ q, ENNReal.ofReal (-I q) ∂μ ≠ ⊤ := hfin _ hI.neg
  have h1 : ENNReal.ofReal c * (∫⁻ q, p q ∂μ) + ∫⁻ q, ENNReal.ofReal (I q) ∂μ ≤
      (∫⁻ q, ENNReal.ofReal (G q) ∂μ) + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right' _ hAm, ← lintegral_add_right' _ hNm]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with q hq
    obtain ⟨h2, h3⟩ := hq
    have h4 : ENNReal.ofReal c * p q = ENNReal.ofReal (c * (p q).toReal) := by
      rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal h2]
    rw [h4]
    have h5 : 0 ≤ c * (p q).toReal := mul_nonneg hc.le ENNReal.toReal_nonneg
    rcases le_total 0 (I q) with h6 | h6
    · rw [← ENNReal.ofReal_add h5 h6]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_add_right le_rfl)
    · rw [ENNReal.ofReal_of_nonpos h6, add_zero]
      refine le_trans (ENNReal.ofReal_le_ofReal (by linarith : c * (p q).toReal ≤ G q + -I q)) ?_
      exact ENNReal.ofReal_add_le
  have h2 : ENNReal.ofReal b + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ ≤ ENNReal.ofReal a + ∫⁻ q, ENNReal.ofReal (I q) ∂μ := by
    have h3 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI
    rw [h3] at hab
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_add hb ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add ha ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hAN : (∫⁻ q, ENNReal.ofReal (I q) ∂μ) + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA, hN⟩
  refine (ENNReal.add_le_add_iff_right hAN).mp ?_
  calc ENNReal.ofReal b + ENNReal.ofReal c * (∫⁻ q, p q ∂μ) + ((∫⁻ q, ENNReal.ofReal (I q) ∂μ) + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ)
      = (ENNReal.ofReal b + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ) + (ENNReal.ofReal c * (∫⁻ q, p q ∂μ) + ∫⁻ q, ENNReal.ofReal (I q) ∂μ) := by ring
    _ ≤ (ENNReal.ofReal a + ∫⁻ q, ENNReal.ofReal (I q) ∂μ) + ((∫⁻ q, ENNReal.ofReal (G q) ∂μ) + ∫⁻ q, ENNReal.ofReal (-I q) ∂μ) :=
        add_le_add h2 h1
    _ = _ := by ring

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The setting on a shorter time interval. -/
theorem setting_mono (hS : Setting k T ε p T' U F r Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : Setting k T ε p t U F r Y f f₀ y where
  approx := hS.approx
  map := hS.map
  hp := hS.hp
  hT' := ⟨ht.1, ht.2.trans hS.hT'.2⟩
  sol := ⟨hS.sol.meas, fun s hs z => hS.sol.nonneg s ⟨hs.1, hs.2.trans ht.2⟩ z, fun s hs => hS.sol.bounded s ⟨hs.1, hs.2.trans ht.2⟩,
    hS.sol.init, hS.sol.mild.mono fun z hz s hs => hz s ⟨hs.1, hs.2.trans ht.2⟩⟩
  coord := ⟨hS.coord.base, fun s hs => hS.coord.space s ⟨hs.1, hs.2.trans ht.2⟩,
    hS.coord.time.mono fun x hx s hs => hx s ⟨hs.1, hs.2.trans ht.2⟩, hS.coord.cont.mono (prod_mono_left (Icc_subset_Icc_right ht.2))⟩

theorem approx_state_pos (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) : 0 < F.ρ t z ∧ 0 < F.θ t z := by
  have hK : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hF.good.one_le_K])
  exact ⟨inv_pos.mpr (hK.trans_le (hF.box_τ t ht z).1), hK.trans_le (hF.box_θ t ht z).1⟩

/-- The density of the entropy relative to the mixed reference is not negative. -/
theorem hat_rel_nonneg (hS : Setting k T ε p T' U F r Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') (x y' : ℝ) {a : ℝ} (ha : 0 ≤ a) (v : Vec3) :
    0 ≤ relDensity a ((F.hat Y t x y').gas v) := by
  have h1 := approx_state_pos hS.approx ⟨ht.1, ht.2.trans hS.hT'.2⟩ y'
  exact relEntropy_integrand_nonneg ha (mul_pos (maxwellian_pos h1.1 h1.2 _ _) (Real.exp_pos _))

/-- The integral over `x` of the entropy at one point is at most `K 𝓔`. -/
theorem slice_ent (hS : Setting k T ε p T' U F r Y f f₀ y)
    (hint : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → Integrable (fun v => relDensity (g v) ((F.hat Y t x (y t x)).gas v)))
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    (∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (F.hat Y t x (y t x)).gas)) ≤ ENNReal.ofReal k.K * F.ent Y y f t := by
  have hK : 0 < k.K := by linarith [hS.approx.good.one_le_K]
  have hts : t ∈ Icc 0 (T / ε) := ⟨ht.1, ht.2.trans hS.hT'.2⟩
  have hvf := (sol_dens hS.hp hS.hT'.1 hS.sol ht).2.2.2
  have h1 : ∀ᵐ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (F.hat Y t x (y t x)).gas) ≤
      ENNReal.ofReal k.K * ∫⁻ v, ENNReal.ofReal (F.θ t (y t x) * relDensity (f t (x, v)) ((F.hat Y t x (y t x)).gas v)) := by
    filter_upwards [hvf] with x hx
    have h2 : ∀ v, 0 ≤ relDensity (f t (x, v)) ((F.hat Y t x (y t x)).gas v) := fun v => hat_rel_nonneg hS ht x _ (hS.sol.nonneg t ht _) v
    unfold velEnt
    rw [ofReal_integral_eq_lintegral_ofReal (hint t ht x _ hx) (Eventually.of_forall h2), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 1 ≤ k.K * F.θ t (y t x) := by
      calc (1 : ℝ) = k.K * k.K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hS.approx.box_θ t hts _).1 hK.le
    calc relDensity (f t (x, v)) ((F.hat Y t x (y t x)).gas v)
        ≤ k.K * F.θ t (y t x) * relDensity (f t (x, v)) ((F.hat Y t x (y t x)).gas v) := le_mul_of_one_le_left (h2 v) h3
      _ = _ := by ring
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (le_of_eq ?_) _
  unfold Approx.ent
  have hm : Measurable fun z : Phase => ENNReal.ofReal (F.θ t (y t z.1) * relDensity (f t z) ((F.hat Y t z.1 (y t z.1)).gas z.2)) := by
    have hg := clampHat_gas_meas hS
    have hθ := (clampHat_meas hS).2.2.1
    have g1 : Measurable fun z : Phase => (F.hat Y t z.1 (y t z.1)).gas z.2 := by
      have := hg.comp (by fun_prop : Measurable fun z : Phase => ((t, z.1), z.2))
      simpa only [Function.comp_def, clampHat_eq ht] using this
    have g2 : Measurable fun z : Phase => F.θ t (y t z.1) := by
      have := hθ.measurable.comp (by fun_prop : Measurable fun z : Phase => (t, z.1))
      simpa only [Function.comp_def, clampHat_eq ht, Approx.hat] using this
    have g3 : Measurable (f t) := hS.sol.meas.comp (by fun_prop : Measurable fun z : Phase => (t, z))
    refine (g2.mul ?_).ennreal_ofReal
    unfold relDensity
    exact ((g3.mul (Real.measurable_log.comp (g3.div g1))).sub g3).add g1
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]

/-- The set `S` is measurable in `(t, x)`. -/
theorem near_meas (hS : Setting k T ε p T' U F r Y f f₀ y) (C₁ : ℝ) :
    MeasurableSet {q : ℝ × ℝ | MixNear C₁ ε q.2 (y (clampT T' q.1) q.2)} := by
  have h1 := (clamp_coord hS).1.measurable
  unfold MixNear
  refine (measurableSet_le measurable_snd.abs measurable_const).union (((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le h1 measurable_const)).union ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_le measurable_const h1)))

/-- The length of `S(t)`. -/
theorem near_volume {C₁ C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hε : 0 < ε) {t : ℝ}
    (h : ∀ x ∈ nearSet C₁ ε y t, |x| ≤ C * (1 / ε + E)) : volume (nearSet C₁ ε y t) ≤ ENNReal.ofReal (2 * C * (1 / ε + E)) := by
  have h1 : nearSet C₁ ε y t ⊆ Icc (-(C * (1 / ε + E))) (C * (1 / ε + E)) := fun x hx => abs_le.mp (h x hx)
  refine (measure_mono h1).trans (le_of_eq ?_)
  rw [Real.volume_Icc]
  congr 1
  ring

end

end HilbertExpansion
