-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

public import GasFollowsEuler.Steps.GlobalAux

import Mathlib.Tactic

@[expose] public section

/-!
# Existence without smallness

A solution on `[t₀, T]` exists as soon as the entropy relative to Maxwellians with parameters in a fixed box and the total entropy production
are bounded a priori, for every datum with a finite norm. No smallness of `ε`, of the entropy or of the norm enters, and `t₀` is any
real number (Part I needs `t₀ ≥ 1` only for the reference). This is Step 2 in Section 8.5. Sections 10 to 12 use it too.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The a-priori bound for the entropy at the times `[t₀, T]`: there are Maxwellians with parameters in the box, which may depend on `(t, x)` and on
the solution `f`, such that the entropy relative to them is at most `H₁` at all times and the total production is at most `H₁`. -/
def EntBdd (m B H₁ t₀ T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∃ S : ℝ → ℝ → State, Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) ∧
    (∀ t ∈ Icc t₀ T, ∀ x, (S t x).InBox m B) ∧
    (∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal H₁) ∧
    totalProd f t₀ T ≤ ENNReal.ofReal H₁

/-- **The norm of a solution with bounded entropy.** The bound `W` depends only on `p`, the box, `H₁` and the norm `P` of the datum, not on
the length of the time interval. (Proposition 4.3; the number of the time intervals with much production is at most a constant times `H₁`.) -/
theorem norm_le_of_entBdd (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (H₁ P : ℝ) :
    ∃ W ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), t₀ ≤ T → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      EntBdd m B H₁ t₀ T f → phaseNorm p f₀ ≤ ENNReal.ofReal P → ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  obtain ⟨κ, hκ, δ, hδ, T₁, hT₁, Γ, hΓ, hNB⟩ := norm_bound H (m := m) (B := max 1 B) (H₁ := max 1 H₁) hp hm (le_max_left _ _)
    (le_max_left _ _)
  have hH0 : (0 : ℝ) ≤ max 1 H₁ := zero_le_one.trans (le_max_left _ _)
  have hT₁0 : 0 < T₁ := by linarith
  set n := ⌈2 * max 1 H₁ / δ⌉₊ with hn
  refine ⟨max 1 (Γ ^ (n + 2) * (max 1 P + 1)), le_max_left _ _, ?_⟩
  rintro t₀ T f f₀ hT hf ⟨S, hS, hbox, hent, hprod⟩ hP t ht
  have hprod' : totalProd f t₀ T ≤ ENNReal.ofReal (max 1 H₁) := hprod.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hyp : EntropyHyp m (max 1 B) (max 1 H₁) κ t₀ T f S :=
    { meas := hS
      box := fun s hs x => by
        obtain ⟨b1, b2, b3, b4, b5⟩ := hbox s hs x
        have hB : B ≤ max 1 B := le_max_right _ _
        exact ⟨b1, b2.trans hB, b3.trans hB, b4, b5.trans hB⟩
      ent := fun s hs => (hent s hs).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      prod := fun s s' h1 h2 h3 => by
        have h4 : totalProd f s s' ≤ totalProd f t₀ T := lintegral_mono_set (Icc_subset_Icc h1 h3)
        refine (h4.trans hprod').trans (ENNReal.ofReal_le_ofReal ?_)
        have : 0 ≤ κ * (s' - s) := mul_nonneg hκ.1.le (by linarith)
        linarith }
  obtain ⟨-, hmain⟩ := hNB t₀ T f f₀ S hT hf hyp
  classical
  let J : Finset ℕ := (Finset.range (⌈(T - t₀) / T₁⌉₊ + 1)).filter fun k =>
    ENNReal.ofReal δ ≤ totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁))
  have hJ : J.card ≤ n := by
    have h1 := Global.card_mul_le (g := fun r => ∫⁻ x : ℝ, entProd (fun v => f r (x, v))) (t₀ := t₀) (T := T) hT₁0 J
      (ε := ENNReal.ofReal δ) fun k hk => (Finset.mem_filter.1 hk).2
    have h2 : (J.card : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal (2 * max 1 H₁) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact mul_le_mul_right hprod' _
    have h3 : (J.card : ℝ) * δ ≤ 2 * max 1 H₁ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have h4 : (J.card : ℝ) ≤ n := ((le_div_iff₀ hδ.1).2 h3).trans (Nat.le_ceil _)
    exact_mod_cast h4
  have hsmall : ∀ k : ℕ, k ∉ J → t₀ + k * T₁ ≤ T →
      totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)) ≤ ENNReal.ofReal δ := by
    intro k hk hkT
    by_contra hcon
    refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, (not_le.1 hcon).le⟩)
    have h1 : (k : ℝ) ≤ (T - t₀) / T₁ := by rw [le_div_iff₀ hT₁0]; linarith
    have h2 : (k : ℝ) ≤ ⌈(T - t₀) / T₁⌉₊ := h1.trans (Nat.le_ceil _)
    have h3 : k ≤ ⌈(T - t₀) / T₁⌉₊ := by exact_mod_cast h2
    omega
  exact (hmain n J hJ hsmall (max 1 P) (le_max_left _ _) (hP.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) t ht).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **Existence up to the time `T`**, if every solution on a shorter interval has bounded entropy, with one bound `H₁`. -/
theorem exists_solution_of_entBdd (H : CitedInputs) {p m B H₁ t₀ T : ℝ} (hp : 6 < p) (hm : 0 < m) (hT : t₀ ≤ T)
    {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (hap : ∀ T' ∈ Icc t₀ T, ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ T') f f₀ → EntBdd m B H₁ t₀ T' f) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ T) f f₀ := by
  obtain ⟨W, hW, hnorm⟩ := norm_le_of_entBdd H (B := B) hp hm H₁ (phaseNorm p f₀).toReal
  have hP : phaseNorm p f₀ ≤ ENNReal.ofReal (phaseNorm p f₀).toReal := (ENNReal.ofReal_toReal hn.ne).ge
  obtain ⟨C₄, -, hloc⟩ := local_existence hp
  obtain ⟨τ, hτ, hloc⟩ := hloc (max W (phaseNorm p f₀).toReal) (hW.trans (le_max_left _ _))
  obtain ⟨f, hf, -⟩ := SFlow.exists_upto hp hτ hT hf₀ h0 (hP.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hloc
    fun T' hT' f hf _ t ht => (hnorm t₀ T' f f₀ hT'.1 hf (hap T' hT' f hf) hP t ht).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact ⟨f, hf⟩

end GasFollowsEuler
