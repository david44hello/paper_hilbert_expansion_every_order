-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import GasFollowsEuler.Steps.LocalExistenceAuxG

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Local solutions** ([G2, Section 8.1], on the whole line): for each bound for the norm of the datum there is a
solution on a time interval of a fixed length. -/
theorem local_existence {p : ℝ} (hp : 6 < p) :
    ∃ C₄ ≥ (1 : ℝ), ∀ P ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ (t₀ : ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ ≤ ENNReal.ofReal P →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ (t₀ + δ)) f f₀ ∧
          ∀ t ∈ Icc t₀ (t₀ + δ), phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * P) := by
  obtain ⟨C₄, hC₄, hloc⟩ := LocalAux.local_zero hp
  refine ⟨C₄, hC₄, fun P hP => ?_⟩
  obtain ⟨τ, hτ, hloc'⟩ := hloc P hP
  refine ⟨τ, hτ, fun t₀ f₀ hf₀ hf₀n hf₀b => ?_⟩
  obtain ⟨f, hf, hf0, hmild⟩ := hloc' f₀ hf₀ hf₀n hf₀b
  have hmem : ∀ {t : ℝ}, t ∈ Icc t₀ (t₀ + τ) → t - t₀ ∈ Icc (0 : ℝ) τ := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbd : ∀ t ∈ Icc t₀ (t₀ + τ), phaseNorm p (f (t - t₀)) ≤ ENNReal.ofReal (C₄ * P) := fun t ht =>
    hf.bound _ (hmem ht)
  refine ⟨fun t => f (t - t₀), ⟨?_, fun t _ z => hf.nonneg _ z, fun T hT => ⟨C₄ * P, fun t ht => ?_⟩, ?_, ?_⟩, hbd⟩
  · have h1 := hf.meas.comp ((measurable_fst.sub_const t₀).prodMk measurable_snd :
      Measurable fun q : ℝ × Phase => (q.1 - t₀, q.2))
    exact h1
  · exact hbd t ⟨ht.1, ht.2.trans hT.2⟩
  · refine Eventually.of_forall fun z => ?_
    simp only [sub_self]
    exact hf0 z
  · filter_upwards [hmild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz (t - t₀) (hmem ht)
    constructor
    · have h3 := h1.comp_sub_right t₀
      rw [zero_add, sub_add_cancel] at h3
      exact h3
    · have h4 := intervalIntegral.integral_comp_sub_right (a := t₀) (b := t)
        (fun s => LocalAux.QF f s (LocalAux.tr s z)) t₀
      rw [sub_self] at h4
      rw [sub_self, hf0, inv_one, one_mul]
      refine h2.trans ?_
      rw [← h4]
      rfl

end GasFollowsEuler
