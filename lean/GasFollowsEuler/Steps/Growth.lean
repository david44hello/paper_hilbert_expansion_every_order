-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Strip

public import GasFollowsEuler.Steps.Flux

import GasFollowsEuler.Steps.GrowthAux

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open PacketAux

open scoped ENNReal Topology

/-- The step for one bound `A` of the norm in the time interval. -/
private lemma growth_step (H : CitedInputs) {p m B H₁ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ C₂ ≥ (1 : ℝ), ∃ c > (0 : ℝ),
      ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), 0 < κ → κ ≤ 1 → t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
          ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + δ →
            (∀ W : ℝ, 0 ≤ W → phaseNorm p (f s) ≤ ENNReal.ofReal W → c ≤ W) ∧
            ∀ A M : ℝ, 0 ≤ A → 0 ≤ M → (∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal A) →
              phaseNorm p (f s) ≤ ENNReal.ofReal M →
              phaseNorm p (f t) ≤ ENNReal.ofReal (max M ((1 - η) * A) + (η / 4 * A + C₂)) := by
  obtain ⟨η, Cp, hη, hη', hCp, hZ⟩ := H.gainLoss p hp
  obtain ⟨ℓ, hℓ, C, hC, hgas⟩ := gas_in_interval hm hB hH
  obtain ⟨d, hd, ε, hε, hbudget⟩ := budget_parameters hη hCp le_rfl
  obtain ⟨R, hR, L, hL, hparam⟩ := packet_parameters hη hC hd
  obtain ⟨δ, hδ, hstrip⟩ := strip_short (ℓ := ℓ) hp hm hB hH hℓ (d / 2) (by linarith)
  obtain ⟨K, hK, hgain⟩ :=
    gain_packet_estimate (L := L) H.carleman hp hη' hCp hZ hB hR (hC.trans hL) hε
  obtain ⟨C₂, hC₂, hbudget'⟩ := hbudget K hK
  obtain ⟨c, hc, hlow⟩ := norm_lower (C := C) hp hℓ hC
  refine ⟨η, ⟨hη, hη'⟩, δ, ⟨hδ.1, hδ.2.le⟩, C₂, hC₂, c, hc, ?_⟩
  intro κ t₀ T f f₀ S hκ hκ' hT hf hent a t ha hat ht' hlen'
  have ha' : a ∈ Icc t₀ T := ⟨ha, hat.trans ht'⟩
  have hfa : Measurable (f a) := hf.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hlow (f a) (hf.nonneg a ha') ((hgas (f a) (S a) hfa (hf.nonneg a ha')
    (hent.meas.comp (measurable_const.prodMk measurable_id)) (hent.box a ha') (hent.ent a ha')).2.1 0), ?_⟩
  intro A M hA hM hbound hMb
  have hlen : t - a ≤ 1 := by linarith [hδ.2]
  obtain ⟨he, htail⟩ := gas_time_bounds hf hent hL hgas
  have himb (x u : ℝ) : stripImbalance ℓ t₀ f a t x u ≤ ENNReal.ofReal d := by
    have h := hstrip κ t₀ T f f₀ S hκ hκ' hT hf hent a t x u ha hat ht' hlen'
    refine (imbalance_le_coll hf.meas fun r hr => hf.nonneg r ⟨ha.trans hr.1, hr.2.trans ht'⟩).trans ?_
    calc 2 * stripColl ℓ t₀ f a t x u ≤ 2 * ENNReal.ofReal (d / 2) := by gcongr
      _ = ENNReal.ofReal d := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  have hfl := packet_flux_bound hp hℓ hC hd le_rfl hparam hT hf ha hat ht' hlen he htail himb
  have hgp := gain_along_paths hf ha ht' hbound (hgain A hA)
  have hstart := (transport_mp (a - t₀)).quasiMeasurePreserving.ae (phase_bound_ae hM hMb)
  have hU : 0 ≤ (1 + 3) * d := mul_nonneg (by linarith) hd.le
  apply phase_bound_of_transport (r := t - t₀)
  filter_upwards [hfl, hgp, hstart, hf.mild] with z hzflux hzgain hzstart hzmild
  exact growth_on_path (p := p) (η := η) (Cp := Cp) (R := R) (B := B)
    (L := L) (ε := ε) (K := K) (A := A) (M := M) (U := (1 + 3) * d)
    (D := 1) (C₂ := C₂) (t₀ := t₀) (a := a) (b := t)
    hCp hε hK hA hU ha hat hlen (hbudget' A hA) hf.meas
    (fun s hs => hf.nonneg s ⟨hs.1, hs.2.trans ht'⟩) z hzstart
    (fun s hs => hzmild s ⟨hs.1, hs.2.trans ht'⟩) hzflux hzgain

/-- **Growth** of the norm in short times. -/
theorem growth_short (H : CitedInputs) {p m B H₁ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ),
      ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), 0 < κ → κ ≤ 1 → t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
          ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + δ →
            phaseNorm p (f t) ≤ ENNReal.ofReal C * phaseNorm p (f s) := by
  obtain ⟨η, hη, δ, hδ, C₂, hC₂, c, hc, hstep⟩ := growth_step H hp hm hB hH
  have hη0 := hη.1
  have hη1 := hη.2
  have hC2 : 0 < C₂ := by linarith
  refine ⟨δ, hδ, 2 + 4 * C₂ / (η * c), ?_, ?_⟩
  · have : 0 ≤ 4 * C₂ / (η * c) := by positivity
    linarith
  intro κ t₀ T f f₀ S hκ hκ' hT hf hent s t hs hst ht hlen
  obtain ⟨W₀, hW₀⟩ := hf.bounded T ⟨hT, le_rfl⟩
  have hfin : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W₀ := fun r hr =>
    hW₀ r ⟨hs.trans hr.1, hr.2.trans ht⟩
  let U : ℝ≥0∞ := ⨆ r ∈ Icc s t, phaseNorm p (f r)
  have hU : U ≤ ENNReal.ofReal W₀ := iSup₂_le hfin
  have hUt : U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  let A := U.toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hAU : ENNReal.ofReal A = U := ENNReal.ofReal_toReal hUt
  have hbd : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal A := fun r hr => by
    rw [hAU]; exact le_iSup₂ (f := fun r (_ : r ∈ Icc s t) => phaseNorm p (f r)) r hr
  let M := (phaseNorm p (f s)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMt : phaseNorm p (f s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin s ⟨le_rfl, hst⟩)
  have hMe : ENNReal.ofReal M = phaseNorm p (f s) := ENNReal.ofReal_toReal hMt
  have hcM : c ≤ M := (hstep κ t₀ T f f₀ S hκ hκ' hT hf hent s t hs hst ht hlen).1 M hM hMe.ge
  let X := max M ((1 - η) * A) + (η / 4 * A + C₂)
  have hX : 0 ≤ X := by
    have h1 : 0 ≤ max M ((1 - η) * A) := hM.trans (le_max_left _ _)
    positivity
  have hAX : A ≤ X := by
    have h1 : U ≤ ENNReal.ofReal X := iSup₂_le fun r hr =>
      (hstep κ t₀ T f f₀ S hκ hκ' hT hf hent s r hs hr.1 (hr.2.trans ht) (hr.2.trans hlen)).2 A M hA hM
        (fun r' hr' => hbd r' ⟨hr'.1, hr'.2.trans hr.2⟩) hMe.ge
    rw [← hAU] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hX).mp h1
  have hq : 4 * C₂ / η ≤ 4 * C₂ / (η * c) * M := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hη0 (by positivity)]
    have : 0 ≤ 4 * C₂ * η := by positivity
    nlinarith
  have hq' : 4 * C₂ ≤ 4 * C₂ / η := by
    rw [le_div_iff₀ hη0]; nlinarith
  have hfinal : A ≤ (2 + 4 * C₂ / (η * c)) * M := by
    rcases le_total M ((1 - η) * A) with h | h
    · simp only [X, max_eq_right h] at hAX
      have h2 : A ≤ 4 * C₂ / η := by
        rw [le_div_iff₀ hη0]; nlinarith
      nlinarith
    · simp only [X, max_eq_left h] at hAX
      nlinarith
  calc phaseNorm p (f t) ≤ ENNReal.ofReal A := hbd t ⟨hst, le_rfl⟩
    _ ≤ ENNReal.ofReal ((2 + 4 * C₂ / (η * c)) * M) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hMe]

end GasFollowsEuler
