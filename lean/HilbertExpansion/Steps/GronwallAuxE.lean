-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.GronwallAuxD

public import HilbertExpansion.Steps.DenseFar

public import HilbertExpansion.Steps.Identity

import Mathlib.Tactic

@[expose] public section

/-!
# The integral of `𝔇_ψ` is finite, and one step of the inequality of Gronwall
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The integral of `𝔇_ψ` over the time and over `x`. -/
noncomputable def prodInt (F : Approx) (Y y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 t, ∫⁻ x : ℝ, prodψ (F.hat Y s x (y s x)).ψ (fun v => f s (x, v))

set_option maxHeartbeats 1000000 in
/-- The integral of `𝔇_ψ` is finite. The bound depends on the solution. -/
theorem prod_finite (hS : Setting k T ε p T' U F r Y f f₀ y) (hD : totalProd f 0 T' < ⊤) {L Eb a w Kr Cm m B : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hEb : ∀ s ∈ Icc 0 T', F.ent Y y f s ≤ ENNReal.ofReal Eb)
    (hint : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → Integrable (fun v => relDensity (g v) ((F.hat Y t x (y t x)).gas v)))
    (hnn : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → 0 ≤ velEnt g (F.hat Y t x (y t x)).gas)
    (hKr : 0 ≤ Kr) (hrad : ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g → dens g * bulkRadius g ≤ Kr * (1 + velEnt g S.gas))
    (hCm : 0 ≤ Cm) (hbox : ∀ t ∈ Icc 0 T', ∀ x : ℝ, (F.hat Y t x (y t x)).S.InBox m B)
    (hcmp : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g →
      velEnt g (F.hat Y t x (y t x)).S.gas ≤ Cm * (velEnt g (F.hat Y t x (y t x)).gas + 1))
    (hprod : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → entProd g ≠ ⊤ → prodψ (F.hat Y t x (y t x)).ψ g ≠ ⊤ ∧
      (prodψ (F.hat Y t x (y t x)).ψ g).toReal ≤ a * (entProd g).toReal + w * (dens g ^ 2 * bulkRadius g))
    (hvol : ∀ s ∈ Icc 0 T', volume (nearSet (k.C₁ T) ε y s) ≤ ENNReal.ofReal L) : prodInt F Y y f T' < ⊤ := by
  obtain ⟨W, hW, hWb⟩ := ec_sol_bound hS.hT'.1 hS.sol
  have hvC : 0 ≤ SFlow.velConst := SFlow.velConst_nonneg
  obtain ⟨w', hw'⟩ : ∃ w', w' = w * (W * SFlow.velConst * (Kr * (1 + Cm))) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w' := by rw [hw']; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ENNReal.ofReal w' * (ENNReal.ofReal L + ENNReal.ofReal k.K * ENNReal.ofReal Eb) := ⟨_, rfl⟩
  have hMt : M ≠ ⊤ := by
    rw [hM]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
  have key : ∀ s ∈ Icc 0 T', (∫⁻ x : ℝ, prodψ (F.hat Y s x (y s x)).ψ (fun v => f s (x, v))) ≤
      ENNReal.ofReal (a + 1) * (∫⁻ x : ℝ, entProd (fun v => f s (x, v))) + M := by
    intro s hs
    have hsm : Measurable (f s) := hS.sol.meas.comp measurable_prodMk_left
    have hvf := (sol_dens hS.hp hS.hT'.1 hS.sol hs).2.2.2
    have hdb : ∀ᵐ x : ℝ, dens (fun v => f s (x, v)) ≤ W * SFlow.velConst := by
      filter_upwards [SFlow.phase_slice hW (hWb s hs)] with x hx
      exact (le_abs_self _).trans (SFlow.vel_bounds hS.hp hW (hsm.comp measurable_prodMk_left) hx).2.2.1
    let e : ℝ → ℝ := fun x => velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas
    have hem : Measurable e := by
      have h1 := (clamp_velEnt_meas hS).comp (measurable_prodMk_left (x := s))
      simpa only [Function.comp_def, clampHat_eq hs] using h1
    have hNm : MeasurableSet (nearSet (k.C₁ T) ε y s) := by
      have h1 : nearSet (k.C₁ T) ε y s = (fun x : ℝ => (s, x)) ⁻¹' {q : ℝ × ℝ | MixNear (k.C₁ T) ε q.2 (y (clampT T' q.1) q.2)} := by
        ext x
        simp only [nearSet, mem_preimage, mem_setOf_eq, clampT_eq hs]
      rw [h1]
      exact measurable_prodMk_left (near_meas hS (k.C₁ T))
    let A : ℝ → ℝ≥0∞ := (nearSet (k.C₁ T) ε y s).indicator fun x => ENNReal.ofReal w' * (1 + ENNReal.ofReal (e x))
    have hAm : Measurable A := (measurable_const.mul (measurable_const.add hem.ennreal_ofReal)).indicator hNm
    have hAi : ∫⁻ x, A x ≤ M := by
      rw [lintegral_indicator hNm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hM]
      refine mul_le_mul_right ?_ _
      rw [lintegral_add_left measurable_const, setLIntegral_one]
      refine add_le_add (hvol s hs) ((setLIntegral_le_lintegral _ _).trans ?_)
      exact (slice_ent hS hint hs).trans (mul_le_mul_right (hEb s hs) _)
    have hpt : ∀ᵐ x : ℝ, prodψ (F.hat Y s x (y s x)).ψ (fun v => f s (x, v)) ≤
        ENNReal.ofReal (a + 1) * entProd (fun v => f s (x, v)) + A x := by
      filter_upwards [hvf, hdb] with x hx hd
      by_cases hN : x ∈ nearSet (k.C₁ T) ε y s
      swap
      · have h1 := (point_out hS.approx hS.map ⟨hs.1, hs.2.trans hS.hT'.2⟩ hN (fun v => f s (x, v))).2
        rw [h1, prodψ_zero]
        refine le_trans ?_ (le_add_right le_rfl)
        refine le_mul_of_one_le_left zero_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      by_cases hP : entProd (fun v => f s (x, v)) = ⊤
      · rw [hP, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne', top_add]
        exact le_top
      obtain ⟨h1, h2⟩ := hprod s hs x _ hx hP
      have he0 : 0 ≤ e x := hnn s hs x _ hx
      have hr0 : 0 ≤ bulkRadius (fun v => f s (x, v)) := Real.sInf_nonneg fun _ h => h.1
      have hd0 : 0 ≤ dens (fun v => f s (x, v)) := integral_nonneg fun v => hS.sol.nonneg s hs _
      have h3 : dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)) ≤ W * SFlow.velConst * (Kr * (1 + Cm)) * (1 + e x) := by
        have h4 := hrad _ (hbox s hs x) _ hx
        have h5 := hcmp s hs x _ hx
        have h6 : Kr * (1 + velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).S.gas) ≤ Kr * ((1 + Cm) * (1 + e x)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKr
          change _ ≤ Cm * (e x + 1) at h5
          linarith
        calc dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))
            = dens (fun v => f s (x, v)) * (dens (fun v => f s (x, v)) * bulkRadius (fun v => f s (x, v))) := by ring
          _ ≤ W * SFlow.velConst * (Kr * ((1 + Cm) * (1 + e x))) := mul_le_mul hd (h4.trans h6) (by positivity) (by positivity)
          _ = _ := by ring
      rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal hP]
      have h7 : A x = ENNReal.ofReal (w' * (1 + e x)) := by
        simp only [A, indicator_of_mem hN]
        rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_add zero_le_one he0, ENNReal.ofReal_one]
      rw [h7, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (h2.trans (add_le_add ?_ ?_))
      · exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      · calc w * (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)))
            ≤ w * (W * SFlow.velConst * (Kr * (1 + Cm)) * (1 + e x)) := mul_le_mul_of_nonneg_left h3 hw
          _ = w' * (1 + e x) := by rw [hw']; ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_right _ hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add le_rfl hAi
  unfold prodInt
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc key) ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD, ENNReal.mul_lt_top hMt.lt_top measure_Icc_lt_top⟩

open Classical in
set_option maxHeartbeats 1000000 in
/-- One step: the balance of the entropy with the integral of the right side of Proposition 4.2. -/
theorem ent_step (hS : Setting k T ε p T' U F r Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) (hE : F.ent Y y f 0 < ⊤) {κ₀ c₁ Cp : ℝ} (hc₁ : 0 < c₁)
    (hpoint : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → entProd g ≠ ⊤ → prodψ (F.hat Y t x (y t x)).ψ g ≠ ⊤ ∧
      F.iRate Y t x (y t x) g + c₁ * (prodψ (F.hat Y t x (y t x)).ψ g).toReal ≤ Cp * pointRhs k κ₀ T ε t x (y t x) r Y (F.hat Y t x (y t x)) g)
    (hCp : 0 ≤ Cp) :
    F.ent Y y f T' + ENNReal.ofReal c₁ * prodInt F Y y f T' ≤ F.ent Y y f 0 + ENNReal.ofReal Cp *
      ∫⁻ q, ENNReal.ofReal (pointRhs k κ₀ T ε q.1 q.2 (y q.1 q.2) r Y (F.hat Y q.1 q.2 (y q.1 q.2)) (fun v => f q.1 (q.2, v)))
        ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) := by
  obtain ⟨hfin, hD, hI, hbal⟩ := lemma_4_1 hS hbq hE
  have hT0 := hS.hT'.1
  have hTm : T' ∈ Icc 0 T' := ⟨hT0, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have hI' : Integrable (fun q : ℝ × ℝ => F.iRate Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc 0 T')).prod volume) := by
    have h1 : (volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ) = (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 T' ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    exact hI.mono_set (prod_mono_left Ioc_subset_Icc_self)
  have hb := hbal 0 T' le_rfl hT0 le_rfl
  have hb' : (∫ w in (0 : ℝ)..T', ∫ x : ℝ, F.iRate Y w x (y w x) (fun v => f w (x, v))) =
      ∫ q, F.iRate Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)) ∂((volume.restrict (Ioc 0 T')).prod volume) := by
    rw [intervalIntegral.integral_of_le hT0, integral_prod _ hI']
  rw [hb'] at hb
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)), q.1 ∈ Ioc 0 T' :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hstep := int_step (p := fun q : ℝ × ℝ => prodψ (F.hat Y q.1 q.2 (y q.1 q.2)).ψ (fun v => f q.1 (q.2, v)))
    (G := fun q => Cp * pointRhs k κ₀ T ε q.1 q.2 (y q.1 q.2) r Y (F.hat Y q.1 q.2 (y q.1 q.2)) (fun v => f q.1 (q.2, v))) hI' hc₁ (by
      filter_upwards [hmem, ae_velFin hS, ae_entProd hS hD] with q h1 h2 h3
      exact hpoint q.1 (Ioc_subset_Icc_self h1) q.2 _ h2 h3) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hb
  rw [ENNReal.ofReal_toReal (hfin T' hTm).ne, ENNReal.ofReal_toReal hE.ne] at hstep
  have h4 : (∫⁻ q, prodψ (F.hat Y q.1 q.2 (y q.1 q.2)).ψ (fun v => f q.1 (q.2, v)) ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ))) =
      prodInt F Y y f T' := by
    have h5 : ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)),
        prodψ (F.hat Y q.1 q.2 (y q.1 q.2)).ψ (fun v => f q.1 (q.2, v)) = prodψ (clampHat F Y y T' q.1 q.2).ψ (fun v => f q.1 (q.2, v)) := by
      filter_upwards [hmem] with q hq
      rw [clampHat_eq (Ioc_subset_Icc_self hq)]
    rw [lintegral_congr_ae h5, lintegral_prod _ (clamp_prod_meas hS).aemeasurable]
    unfold prodInt
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [clampHat_eq (Ioc_subset_Icc_self hs)]
  rw [h4] at hstep
  refine hstep.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun q => ENNReal.ofReal_mul hCp

end

end HilbertExpansion
