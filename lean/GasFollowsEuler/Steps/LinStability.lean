-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStabilityAux

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Free paths -/

/-- The free transport `(x, v) ↦ (x + r v₁, v)`. -/
private def shiftP (r : ℝ) (z : Phase) : Phase := (z.1 + r * z.2 0, z.2)

private lemma shiftP_meas : Measurable fun p : ℝ × Phase => shiftP p.1 p.2 := by
  unfold shiftP; fun_prop

private lemma shiftP_mp (r : ℝ) : MeasurePreserving (shiftP r) volume volume := by
  have hm : Measurable (shiftP r) := shiftP_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change ((volume : Measure ℝ).prod (volume : Measure Vec3)) (shiftP r ⁻¹' S) =
    ((volume : Measure ℝ).prod (volume : Measure Vec3)) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v => ?_
  have hslice : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure ℝ) (r * v 0)).measure_preimage
    hslice.nullMeasurableSet

private lemma ae_shift {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) (r : ℝ) :
    ∀ᵐ z : Phase, P (shiftP r z) :=
  (shiftP_mp r).quasiMeasurePreserving.ae h

private lemma ae_path {a s₀ e : ℝ} {P : ℝ × Phase → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, P (s, z)) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Icc s₀ e), P (s, shiftP (s - a) z) := by
  have hm : Measurable fun p : ℝ × Phase => (p.1, shiftP (p.1 - a) p.2) := by
    unfold shiftP; fun_prop
  have hS : MeasurableSet {p : ℝ × Phase | P (p.1, shiftP (p.1 - a) p.2)} := hm hP
  refine (Measure.ae_ae_comm (p := fun s z => P (s, shiftP (s - a) z)) hS).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ae_shift (h s hs) (s - a)

/-! ### The equation along a path -/

end GasFollowsEuler
