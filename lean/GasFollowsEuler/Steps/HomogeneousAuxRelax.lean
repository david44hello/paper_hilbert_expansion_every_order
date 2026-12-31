-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAuxScale

public import GasFollowsEuler.Steps.HomogeneousAuxLin

public import GasFollowsEuler.Steps.Close

import Mathlib.Tactic

@[expose] public section

/-! # Uniform convergence of normalized homogeneous solutions -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma HomSol.slice_meas {p t₀ : ℝ} {I : Set ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p t₀ I φ g₀) (t : ℝ) :
    Measurable (φ t) := h.meas.comp (by fun_prop : Measurable fun w : Vec3 => (t, w))

lemma torus_ae {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) : ∀ᵐ z : Torus1 × Vec3, P z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

lemma torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Vec3 → E) :
    ∫ z : Torus1 × Vec3, F z.2 = ∫ v, F v := by
  rw [Measure.volume_eq_prod, integral_fun_snd]
  simp [Measure.real, volume_torus1_univ]

/-- A homogeneous solution is a solution on the circle. -/
lemma HomSol.torus {p : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀) :
    IsMildPlanarSol p fun t (z : Torus1 × Vec3) => φ t z.2 := by
  refine ⟨h.meas.comp (by fun_prop : Measurable fun q : ℝ × (Torus1 × Vec3) => (q.1, q.2.2)),
    fun t ht z => h.nonneg t ht z.2, fun T hT => ?_, ?_⟩
  · obtain ⟨W, hW, hWb⟩ := h.bounded T hT
    refine ⟨W, hW, fun t ht => essSup_le_of_ae_le _ ?_⟩
    filter_upwards [torus_ae (hWb t ht)] with z hz
    exact ENNReal.ofReal_le_ofReal hz
  · filter_upwards [torus_ae h.mild] with z hz t ht
    exact hz t ht

lemma HomSol.datum {p : ℝ} (hp : 6 < p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀)
    (h1 : dens g₀ = 1) (h2 : meanV g₀ = 0) (h3 : tempV g₀ = 1) :
    PlanarDatum p (fun z : Torus1 × Vec3 => φ 0 z.2) 1 0 1 := by
  have hm0 := h.slice_meas 0
  refine ⟨hp, hm0.comp measurable_snd, fun z => h.nonneg 0 (mem_Ici.mpr le_rfl) z.2, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, hWb⟩ := h.bounded 0 (mem_Ici.mpr le_rfl)
    refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal W) ?_) ENNReal.ofReal_lt_top
    filter_upwards [torus_ae (hWb 0 ⟨le_rfl, le_rfl⟩)] with z hz
    exact ENNReal.ofReal_le_ofReal hz
  · change ∫ z : Torus1 × Vec3, φ 0 z.2 = 1
    rw [torus_integral (φ 0), integral_congr_ae h.init]; exact h1
  · change ∫ z : Torus1 × Vec3, φ 0 z.2 • z.2 = _
    rw [torus_integral (fun v => φ 0 v • v)]
    have : ∫ v, φ 0 v • v = ∫ v, g₀ v • v := integral_congr_ae (by
      filter_upwards [h.init] with v hv; rw [hv])
    rw [this, smul_zero]
    unfold meanV at h2
    rw [h1, inv_one, one_smul] at h2
    exact h2
  · change ∫ z : Torus1 × Vec3, ‖z.2‖ ^ 2 * φ 0 z.2 = _
    rw [torus_integral (fun v => ‖v‖ ^ 2 * φ 0 v)]
    have : ∫ v, ‖v‖ ^ 2 * φ 0 v = ∫ v, ‖v‖ ^ 2 * g₀ v := integral_congr_ae (by
      filter_upwards [h.init] with v hv; rw [hv])
    rw [this]
    unfold tempV at h3
    rw [h1, h2] at h3
    simp only [sub_zero] at h3
    rw [norm_zero]; linarith

/-- Conservation of density, mean velocity and temperature, and the bound for the entropy production. -/
lemma HomSol.balance (H : CitedInputs) {p : ℝ} (hp : 6 < p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ}
    (h : HomSol p 0 (Ici 0) φ g₀) (h1 : dens g₀ = 1) (h2 : meanV g₀ = 0) (h3 : tempV g₀ = 1) :
    (∀ t ≥ 0, dens (φ t) = 1 ∧ meanV (φ t) = 0 ∧ tempV (φ t) = 1) ∧
    ∀ T ≥ 0, ∫⁻ s in Icc 0 T, entProd (φ s) ≤
      ENNReal.ofReal (∫ v, (φ 0 v * Real.log (φ 0 v / stdGas v) - φ 0 v + stdGas v)) := by
  obtain ⟨hc, hd⟩ := lem_H H.gainLoss h.torus (h.datum hp h1 h2 h3)
  constructor
  · intro t ht
    obtain ⟨c1, c2, c3, _⟩ := hc t ht
    have d1 : dens (φ t) = 1 := (torus_integral (φ t)).symm.trans c1
    have d2 : meanV (φ t) = 0 := by
      have : ∫ v, φ t v • v = 0 :=
        ((torus_integral (fun v => φ t v • v)).symm.trans c2).trans (smul_zero _)
      unfold meanV; rw [this, smul_zero]
    refine ⟨d1, d2, ?_⟩
    have : ∫ v, ‖v‖ ^ 2 * φ t v = 3 := by
      refine ((torus_integral (fun v => ‖v‖ ^ 2 * φ t v)).symm.trans c3).trans ?_
      rw [norm_zero]; norm_num
    unfold tempV
    rw [d1, d2]
    simp only [sub_zero]
    rw [this]; norm_num
  · intro T hT
    have h4 := hd 0 T le_rfl hT
    have h5 : ∀ s, dissipation1D (fun z : Torus1 × Vec3 => φ s z.2) = entProd (φ s) := by
      intro s
      unfold dissipation1D entProd
      simp only [lintegral_const, volume_torus1_univ, mul_one]
    simp only [h5] at h4
    refine (le_add_self.trans h4).trans (le_of_eq ?_)
    congr 1
    exact torus_integral (fun v => φ 0 v * Real.log (φ 0 v / stdGas v) - φ 0 v + stdGas v)

/-- The distance `∫ ang |φ(t) - M|`. -/
noncomputable def m1 (φ : ℝ → Vec3 → ℝ) (t : ℝ) : ℝ := ∫ w, ang w * |φ t w - stdGas w|

end GasFollowsEuler.HomAux
