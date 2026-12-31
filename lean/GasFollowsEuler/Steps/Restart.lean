-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The free transport `(x, v) ↦ (x + a v₁, v)` preserves the measure. -/
private lemma restart_shift_mp (a : ℝ) :
    MeasurePreserving (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) volume volume := by
  have hmeas : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmeas hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-- Two solutions, the second one with the last value of the first as its datum, can be joined. -/
theorem solution_glue {p t₀ t₁ T : ℝ} (hp : 6 < p) (h₀ : t₀ ≤ t₁) (h₁ : t₁ ≤ T) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ t₁) f f₀) (hg : IsSolution 1 p t₁ (Icc t₁ T) g (f t₁)) :
    IsSolution 1 p t₀ (Icc t₀ T) (fun t => if t ≤ t₁ then f t else g t) f₀ := by
  have hle : ∀ {t : ℝ}, t ≤ t₁ → (if t ≤ t₁ then f t else g t) = f t := fun h => if_pos h
  have hgt : ∀ {t : ℝ}, t₁ < t → (if t ≤ t₁ then f t else g t) = g t := fun h => if_neg (not_le.mpr h)
  refine ⟨?_, fun t ht z => ?_, fun T' hT' => ?_, ?_, ?_⟩
  · have hset : MeasurableSet {q : ℝ × Phase | q.1 ≤ t₁} := measurableSet_le measurable_fst measurable_const
    have heq : Function.uncurry (fun t => if t ≤ t₁ then f t else g t) =
        fun q : ℝ × Phase => if q.1 ≤ t₁ then Function.uncurry f q else Function.uncurry g q := by
      ext q
      simp only [Function.uncurry]
      split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hset hf.meas hg.meas
  · rcases le_or_gt t t₁ with h | h
    · simp only [hle h]; exact hf.nonneg t ⟨ht.1, h⟩ z
    · simp only [hgt h]; exact hg.nonneg t ⟨h.le, ht.2⟩ z
  · obtain ⟨W₁, hW₁⟩ := hf.bounded t₁ ⟨h₀, le_rfl⟩
    obtain ⟨W₂, hW₂⟩ := hg.bounded T ⟨h₁, le_rfl⟩
    refine ⟨max W₁ W₂, fun t ht => ?_⟩
    rcases le_or_gt t t₁ with h | h
    · simp only [hle h]
      exact (hW₁ t ⟨ht.1, h⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · simp only [hgt h]
      exact (hW₂ t ⟨h.le, ht.2.trans hT'.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · simp only [hle h₀]; exact hf.init
  · have hmp := (restart_shift_mp (t₁ - t₀)).quasiMeasurePreserving
    filter_upwards [hf.mild, hmp.ae hg.mild, hmp.ae hg.init] with z hzf hzg hz₁ t ht
    have hx : ∀ s : ℝ, z.1 + (t₁ - t₀) * z.2 0 + (s - t₁) * z.2 0 = z.1 + (s - t₀) * z.2 0 := fun s => by ring
    simp only [hx] at hzg
    -- the integrands agree on the two pieces
    have hint₁ : ∀ t' ∈ Icc t₀ t₁, IntervalIntegrable (fun s =>
          Q (fun w => (if s ≤ t₁ then f s else g s) (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t' ∧
        (∫ s in t₀..t', Q (fun w => (if s ≤ t₁ then f s else g s) (z.1 + (s - t₀) * z.2 0, w)) z.2) =
          ∫ s in t₀..t', Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
      intro t' ht'
      have heq : ∀ s ∈ uIoc t₀ t', Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 =
          Q (fun w => (if s ≤ t₁ then f s else g s) (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
        intro s hs
        rw [uIoc_of_le ht'.1] at hs
        simp only [hle (hs.2.trans ht'.2)]
      exact ⟨(hzf t' ht').1.congr heq,
        (intervalIntegral.integral_congr_ae (Eventually.of_forall heq)).symm⟩
    rcases le_or_gt t t₁ with h | h
    · obtain ⟨hi, he⟩ := hint₁ t ⟨ht.1, h⟩
      refine ⟨hi, ?_⟩
      simp only [he, hle h, hle h₀]
      exact (hzf t ⟨ht.1, h⟩).2
    · obtain ⟨hi, he⟩ := hint₁ t₁ ⟨h₀, le_rfl⟩
      obtain ⟨hgi, hge⟩ := hzg t ⟨h.le, ht.2⟩
      have heq : ∀ s ∈ uIoc t₁ t, Q (fun w => g s (z.1 + (s - t₀) * z.2 0, w)) z.2 =
          Q (fun w => (if s ≤ t₁ then f s else g s) (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
        intro s hs
        rw [uIoc_of_le h.le] at hs
        simp only [hgt hs.1]
      have hi₂ := hgi.congr heq
      refine ⟨hi.trans hi₂, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi hi₂, he,
        ← intervalIntegral.integral_congr_ae (Eventually.of_forall heq)]
      simp only [hgt h, hle h₀]
      have hf₁ := (hzf t₁ ⟨h₀, le_rfl⟩).2
      rw [hge, hz₁, hf₁]
      ring

end GasFollowsEuler
