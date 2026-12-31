-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.General

public import HilbertExpansion.Steps.OrderZero

public import HilbertExpansion.Steps.LowerZero

public import HilbertExpansion.Steps.UpperEvery

public import HilbertExpansion.Steps.ExpansionZero

public import GasFollowsEuler.Steps.Cited

@[expose] public section

/-!
# The main results

The theorems have no hypotheses besides the ones that they state: the results of others that the paper cites are proved in this library too.
-/

namespace HilbertExpansion.Results

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- **Proposition 2.1.** Let `F` be an approximate solution with the error `r` near a smooth flow of Euler on `[0, T]`, and let `𝗋 = ∫ r dt ≤ 1`, the integral over `[0, T/ε]` in the
units of the mean free path. Let the data `f₀ ≥ 0` be measurable, with a finite norm `phaseNorm p f₀` for some `p > 6` and a finite entropy relative to `F^A(0)`. Then each solution
`f` on `[0, T]` with these data satisfies `H(f(t) | F^A(t)) ≤ C (H(f₀ | F^A(0)) + 𝗋²)` for `0 ≤ t ≤ T`, in the original units, for all `ε ∈ (0, 1]`. The constant `C` depends on the
flow, on `T`, on the constants in the conditions (A1) to (A4) and on `b` and `δ`, but not on `ε`, `F` and the gas. The numbers `b > 0` and `δ > 0` in the cut-off at the velocity
`δ ε^{-b}` have to be small. Here `Y` is the mass coordinate that belongs to `F`, and it exists. -/
theorem proposition_2_1 {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ C ≥ (1 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F : Approx) (r : ℝ → ℝ), IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → (∫ s in (0 : ℝ)..(T / ε), r s) ≤ 1 →
        (∃ Y, IsMassMap F (T / ε) Y) ∧ ∀ Y, IsMassMap F (T / ε) Y → ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
          relEnt f₀ (F.fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
            relEnt (f t) (F.fieldEps Y ε t) ≤
              ENNReal.ofReal C * (relEnt f₀ (F.fieldEps Y ε 0) + ENNReal.ofReal ((∫ s in (0 : ℝ)..(T / ε), r s) ^ 2)) :=
  let ⟨b₀, hb₀, δ₀, hδ₀, h⟩ := HilbertExpansion.proposition_2_1 citedInputs hU K c C₀ q K₀
  ⟨b₀, hb₀, δ₀, hδ₀, fun b hb δ hδ =>
    let ⟨C, hC, h⟩ := h b hb δ hδ
    ⟨C, hC, fun ε hε F r hF hr => ⟨exists_massMap hF, fun Y hY => h ε hε F r Y hF hY hr⟩⟩⟩

/-- **Theorem 1.1, the upper bound for `k = 0`.** For every smooth flow of Euler on `[0, T]` there is `C` such that the following holds for all `ε ∈ (0, 1]` and all measurable data
`f₀ ≥ 0` with a finite norm `phaseNorm p f₀`, `p > 6`, and a finite entropy `H₀` relative to the local Maxwellian of the flow at the time zero. There is a solution on `[0, T]`, at
each time it is unique up to a set of measure zero, and for `0 ≤ t ≤ T` its entropy relative to the local Maxwellian of the flow is at most `C (H₀ + ε²)`. -/
theorem theorem_1_1_upper_zero {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C : ℝ, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      relEnt f₀ (flowGas U 0) < ⊤ →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧ (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g f₀ → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t) ∧
          ∀ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) :=
  HilbertExpansion.theorem_1_1_upper_zero citedInputs hU

/-- **Theorem 1.1, the lower bound for `k = 0`.** For every smooth flow of Euler on `[0, T]` that is not constant there are `c > 0` and `ε₀ > 0` such that for all `ε ∈ (0, ε₀]`, for all
measurable data `f₀ ≥ 0` with a finite norm `phaseNorm p f₀`, `p > 6`, and a finite entropy `H₀` relative to the local Maxwellian of the flow at the time zero, and for each solution on
`[0, T]` with these data, the supremum over `[0, T]` of its entropy relative to the local Maxwellian of the flow is at least `c (H₀ + ε²)`. -/
theorem theorem_1_1_lower_zero {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (hne : ¬ ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x, U t x = S) :
    ∃ c > (0 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      relEnt f₀ (flowGas U 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ →
        ENNReal.ofReal c * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) ≤ ⨆ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) :=
  HilbertExpansion.rate_lower_sum citedInputs hU hne

/-- **Theorem 1.1, the upper bound for every `k`,** for every expansion `X` up to the order `k` at the smooth flow `U` on `[0, T]`, in the sense of `IsExpansion`. Let
`F_k = X.approx k k ε (δ ε^{-b})` with small numbers `b > 0` and `δ > 0` in the cut-off. Let `0 < ε₁ ≤ 1`, and let the specific volume and the temperature of the truncated series be at
least `m > 0` for `0 < ε ≤ ε₁`. Then there is `C` such that `H(f(t) | F_k(t)) ≤ C (H(f₀ | F_k(0)) + ε^{2k+2})` for `0 ≤ t ≤ T`, for all `ε ∈ (0, ε₁]`, for all measurable data `f₀ ≥ 0`
with a finite norm `phaseNorm p f₀`, `p > 6`, and a finite entropy relative to `F_k(0)`, and for each solution `f` on `[0, T]` with these data. Here `Y` is the mass coordinate that
belongs to the truncated series, and it exists. -/
theorem theorem_1_1_upper {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ ε₁ ∈ Ioc (0 : ℝ) 1,
      (∃ m > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τs k ε t y ∧ m ≤ X.θs k ε t y) →
        ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₁, (∃ Y, IsMassMap (X.approx k k ε (δ * ε ^ (-b))) (T / ε) Y) ∧ ∀ Y, IsMassMap (X.approx k k ε (δ * ε ^ (-b))) (T / ε) Y →
          ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
            relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
              relEnt (f t) ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε t) ≤
                ENNReal.ofReal C * (relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) + ENNReal.ofReal (ε ^ (2 * k + 2))) :=
  let ⟨b₀, hb₀, δ₀, hδ₀, h⟩ := HilbertExpansion.theorem_1_1_upper citedInputs hU hX
  let ⟨_, _, _, hpre⟩ := exp_pre hU hX
  ⟨b₀, hb₀, δ₀, hδ₀, fun b hb δ hδ ε₁ hε₁ hbox =>
    let ⟨m, hm, hbox'⟩ := hbox
    let ⟨_, hK, hF⟩ := hpre m hm ε₁ hε₁ hbox'
    let ⟨C, h⟩ := h b hb δ hδ ε₁ hε₁ hbox
    ⟨C, fun ε hε => ⟨exists_massMap_fields hK hU.T_pos.le hε.1 (hF ε hε (δ * ε ^ (-b)) k (Nat.le_succ k)).1, h ε hε⟩⟩⟩

/-- **An expansion of the order zero exists** for every smooth flow of Euler: the first step of Lemma 2.2. So the condition `IsExpansion` can be satisfied for `k = 0`. -/
theorem expansion_zero {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) : ∃ X : Series, IsExpansion T U X 0 :=
  HilbertExpansion.expansion_zero citedInputs hU

end HilbertExpansion.Results
