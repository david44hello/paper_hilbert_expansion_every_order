-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.FluxAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The inequality for every path, with the supremum of the mass in the strip. -/
private theorem flux_path_sup {t₀ T ℓ : ℝ} (hℓ : 1 ≤ ℓ) {F q : ℝ → Phase → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q)) (hF0 : ∀ t z, 0 ≤ F t z)
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => q s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
      F t (z.1 + (t - t₀) * z.2 0, z.2) = F t₀ z + ∫ s in t₀..t, q s (z.1 + (s - t₀) * z.2 0, z.2))
    (b a s t : ℝ) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      let near := fun r => Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ)
      let flux := ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * F r (a + b * (r - t₀), w))
      let mean := ENNReal.ofReal (1 / (2 * ℓ)) *
        ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z)
      let err := 2 * (⨆ r ∈ Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z)) +
        ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z|
      flux ≤ mean + err ∧ mean ≤ flux + err := by
  intro near flux mean err
  obtain ⟨h1, h2⟩ := FluxTools.flux_every_path (L := 2 * ℓ) (by linarith) hFm hqm (fun t _ z => hF0 t z) hmild
    b a s t hs hst htT
  have hsup : ∀ r ∈ Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z) ≤
      ⨆ r ∈ Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z) := fun r hr =>
    le_iSup₂ (f := fun r (_ : r ∈ Icc s t) => ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (F r z)) r hr
  have herr : (∫⁻ z in near s ×ˢ (univ : Set Vec3), ENNReal.ofReal (F s z)) +
      (∫⁻ z in near t ×ˢ (univ : Set Vec3), ENNReal.ofReal (F t z)) +
      ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z| ≤ err := by
    simp only [err]
    rw [two_mul]
    gcongr
    · exact hsup s ⟨le_rfl, hst⟩
    · exact hsup t ⟨hst, le_rfl⟩
  exact ⟨h1.trans (add_le_add le_rfl herr), h2.trans (add_le_add le_rfl herr)⟩

/-- The same for functions that depend measurably on a velocity `v`, with `b = v₁`: the inequality holds for almost every
`(a, v)`. In this form it is used along the free paths. -/
theorem flux_along_free_paths {t₀ T ℓ : ℝ} (hT : t₀ ≤ T) (hℓ : 1 ≤ ℓ) {F q : Vec3 → ℝ → Phase → ℝ}
    (hFm : Measurable fun k : Vec3 × ℝ × Phase => F k.1 k.2.1 k.2.2)
    (hqm : Measurable fun k : Vec3 × ℝ × Phase => q k.1 k.2.1 k.2.2) (hF0 : ∀ v t z, 0 ≤ F v t z)
    {A : Vec3 → ℝ} (hFA : ∀ v, ∀ t ∈ Icc t₀ T, ∀ a,
      (∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 * F v t z)) ≤ ENNReal.ofReal (A v))
    (hqi : ∀ v a, (∫⁻ t in Icc t₀ T, ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q v t z|) < ⊤)
    (hmild : ∀ v, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => q v s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
      F v t (z.1 + (t - t₀) * z.2 0, z.2) = F v t₀ z + ∫ s in t₀..t, q v s (z.1 + (s - t₀) * z.2 0, z.2)) :
    ∀ᵐ z : Phase ∂volume, ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
      let near := fun r => Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * ℓ)
      let flux := ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * F z.2 r (z.1 + z.2 0 * (r - t₀), w))
      let mean := ENNReal.ofReal (1 / (2 * ℓ)) *
        ∫⁻ r in Icc s t, ∫⁻ z' in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z'.2 0 - z.2 0| * F z.2 r z')
      let err := 2 * (⨆ r ∈ Icc s t, ∫⁻ z' in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (F z.2 r z')) +
        ∫⁻ r in Icc s t, ∫⁻ z' in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal |q z.2 r z'|
      flux ≤ mean + err ∧ mean ≤ flux + err := by
  refine Eventually.of_forall fun z => fun s t hs hst htT => ?_
  exact flux_path_sup (F := F z.2) (q := q z.2) hℓ (hFm.comp (measurable_prodMk_left (x := z.2)))
    (hqm.comp (measurable_prodMk_left (x := z.2))) (hF0 z.2) (hmild z.2)
    (z.2 0) z.1 s t hs hst htT

end GasFollowsEuler
