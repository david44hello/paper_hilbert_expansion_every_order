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

/-- **Contraction** of the norm in time intervals with little entropy production. -/
theorem contraction (H : CitedInputs) {p m B H₁ c₃ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁)
    (hc₃ : 0 < c₃) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ T₀ ≥ (1 : ℝ), ∃ T₁ ≥ T₀, ∃ δ > (0 : ℝ), ∃ C₂ ≥ (1 : ℝ),
      ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), 0 < κ → κ ≤ 1 → t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
        (∀ᵐ z : Phase ∂volume, ∀ s t, t₀ ≤ s → s + T₀ ≤ t → t ≤ T →
          c₃ * ang z.2 * (t - s) ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2) →
          ∀ t, t₀ + T₁ ≤ t → t ≤ T → totalProd f (t - T₁) t ≤ ENNReal.ofReal δ →
            ∀ A : ℝ, 0 ≤ A → (∀ s ∈ Icc (t - T₁) t, phaseNorm p (f s) ≤ ENNReal.ofReal A) →
              phaseNorm p (f t) ≤ ENNReal.ofReal ((1 - η / 2) * A + C₂) := by
  obtain ⟨η, Cp, hη, hη', hCp, hZ⟩ := H.gainLoss p hp
  refine ⟨η, ⟨hη, hη'⟩, ?_⟩
  intro T₀ hT₀
  obtain ⟨D, hDT, hD, hDloss⟩ := loss_time hc₃ hT₀
  obtain ⟨ℓ, hℓ, C, hC, hgas⟩ := gas_in_interval hm hB hH
  obtain ⟨J, hJ, hstrip⟩ := strip_bounds hp hm hB hH hℓ
  obtain ⟨d, hd, ε, hε, hbudget⟩ := budget_parameters hη hCp hD
  obtain ⟨R, hR, L, hL, hparam⟩ := packet_parameters hη hC hd
  obtain ⟨δ, hδ, hδsmall⟩ := small_imbalance_parameters hJ hD hd
  obtain ⟨K, hK, hgain⟩ :=
    gain_packet_estimate (L := L) H.carleman hp hη' hCp hZ hB hR (hC.trans hL) hε
  obtain ⟨C₂, hC₂, hbudget'⟩ := hbudget K hK
  refine ⟨D, hDT, δ, hδ, C₂, hC₂, ?_⟩
  intro κ t₀ T f f₀ S hκ hκ' hT hf hent hloss t ht ht' hprod A hA hbound
  let a := t - D
  have ha : t₀ ≤ a := by unfold a; linarith
  have hat : a ≤ t := by unfold a; linarith
  have hlen : t - a = D := by unfold a; ring
  have haT : a + T₀ ≤ t := by unfold a; linarith
  obtain ⟨he, htail⟩ := gas_time_bounds hf hent hL hgas
  have himb (x u : ℝ) : stripImbalance ℓ t₀ f a t x u ≤ ENNReal.ofReal d := by
    have h := (hstrip κ t₀ T f f₀ S hκ hκ' hT hf hent a t x u ha hat ht').2
    rw [hlen] at h
    exact h.trans (hδsmall _ hprod)
  have hfl := packet_flux_bound hp hℓ hC hd hD hparam hT hf ha hat ht' hlen.le he htail himb
  have hgp := gain_along_paths hf ha ht' hbound (hgain A hA)
  have hstart := (transport_mp (a - t₀)).quasiMeasurePreserving.ae
    (phase_bound_ae hA (hbound a ⟨le_rfl, hat⟩))
  have hU : 0 ≤ (D + 3) * d := mul_nonneg (by linarith) hd.le
  apply phase_bound_of_transport (r := t - t₀)
  filter_upwards [hfl, hgp, hstart, hf.mild, hloss] with z hzflux hzgain hzstart hzmild hzloss
  have hzN :
      3 ≤ ∫ s in a..t, nu (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
    have h := hzloss a t ha haT ht'
    rw [hlen] at h
    exact (hDloss z.2).trans h
  exact contraction_on_path (p := p) (η := η) (Cp := Cp) (R := R) (B := B)
    (L := L) (ε := ε) (K := K) (A := A) (U := (D + 3) * d)
    (D := D) (C₂ := C₂) (t₀ := t₀) (a := a) (b := t)
    hη hCp hε hK hA hU hC₂ ha hat hlen.le (hbudget' A hA) hf.meas
    (fun s hs => hf.nonneg s ⟨hs.1, hs.2.trans ht'⟩) z hzstart
    (fun s hs => hzmild s ⟨hs.1, hs.2.trans ht'⟩) hzN hzflux hzgain

end GasFollowsEuler
