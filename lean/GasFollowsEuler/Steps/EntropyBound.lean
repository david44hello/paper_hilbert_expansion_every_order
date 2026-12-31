-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalance

public import GasFollowsEuler.Steps.EntropyCrude

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open EntAux in
/-- For an expanding reference the part without a sign vanishes. -/
private lemma signDefect_zero {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} (h : Ctx c p W t₀ T x₀ F F.a r f f₀ y) (C₀ : ℝ) {q : ℝ} (hq : q ∈ Icc t₀ T) :
    signDefect C₀ F F.a y f q = 0 := by
  unfold signDefect
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [slice_adm h hq] with x hx
  have hτ : 0 < F.τ q (y q x) := h.good.m_pos.trans_le (h.ref.box_τ q hq _).1
  have hP := macroP_nonneg (sb := F.ent q (y q x)) h.hp hτ hx
  have hA := h.ref.A_nonneg q hq (y q x)
  apply ENNReal.ofReal_of_nonpos
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (macroP (F.τ q (y q x)) (F.ent q (y q x)) fun v => f q (x, v))
    (C₀ * velEnt (fun v => f q (x, v)) (F.gas q (y q x)))) (by linarith : 0 ≤ F.a q (y q x) / 2)
  have h2 := mul_nonneg hA hP
  linarith

open EntAux in
/-- Gronwall's inequality with an integrable coefficient whose integral is small. -/
private lemma gronwall_small {s T : ℝ} {u Φ g : ℝ → ℝ≥0∞} {E₀ : ℝ≥0∞} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    {M : ℝ} (hM : ∀ t ∈ Icc s T, u t ≤ ENNReal.ofReal M) (hg : (∫⁻ q in Icc s T, g q) ≤ ENNReal.ofReal d)
    (h : ∀ t ∈ Icc s T, u t + Φ t ≤ ENNReal.ofReal (1 + d) * E₀ + ENNReal.ofReal d + ∫⁻ q in Icc s t, g q * (1 + u q)) :
    ∀ t ∈ Icc s T, u t + Φ t ≤ ENNReal.ofReal (1 + 4 * d) * E₀ + ENNReal.ofReal (4 * d) := by
  set S : ℝ≥0∞ := ⨆ t ∈ Icc s T, u t with hS
  have hSu : ∀ t ∈ Icc s T, u t ≤ S := fun t ht => le_iSup₂ (f := fun t _ => u t) t ht
  have hSf : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup₂_le hM)
  have hI : ∀ t ∈ Icc s T, (∫⁻ q in Icc s t, g q * (1 + u q)) ≤ ENNReal.ofReal d * (1 + S) := by
    intro t ht
    calc _ ≤ ∫⁻ q in Icc s t, g q * (1 + S) :=
          setLIntegral_mono' measurableSet_Icc fun q hq =>
            mul_le_mul' le_rfl (add_le_add le_rfl (hSu q ⟨hq.1, hq.2.trans ht.2⟩))
      _ = (∫⁻ q in Icc s t, g q) * (1 + S) :=
          lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hSf⟩)
      _ ≤ _ := mul_le_mul' ((lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans hg) le_rfl
  have h1 : S ≤ (ENNReal.ofReal (1 + d) * E₀ + ENNReal.ofReal (2 * d)) + ENNReal.ofReal d * S := by
    refine iSup₂_le fun t ht => ?_
    refine (le_self_add.trans (h t ht)).trans ((add_le_add le_rfl (hI t ht)).trans (le_of_eq ?_))
    rw [two_mul d, ENNReal.ofReal_add hd0 hd0]; ring
  have h2 := absorb hd0 hd1 hSf le_rfl h1
  have h3 : S ≤ ENNReal.ofReal 3 * E₀ + ENNReal.ofReal 2 := by
    refine h2.trans ?_
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl) (ENNReal.ofReal_le_ofReal (by nlinarith))
  intro t ht
  refine (h t ht).trans ((add_le_add le_rfl ((hI t ht).trans (mul_le_mul' le_rfl (add_le_add le_rfl h3)))).trans (le_of_eq ?_))
  have e1 : ENNReal.ofReal (1 + 4 * d) = ENNReal.ofReal (1 + d) + ENNReal.ofReal d * ENNReal.ofReal 3 := by
    rw [← ENNReal.ofReal_mul hd0, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have e2 : ENNReal.ofReal (4 * d) = ENNReal.ofReal d + (ENNReal.ofReal d * 1 + ENNReal.ofReal d * ENNReal.ofReal 2) := by
    rw [mul_one, ← ENNReal.ofReal_mul hd0, ← ENNReal.ofReal_add hd0 (by linarith), ← ENNReal.ofReal_add hd0 (by linarith)]
    congr 1; ring
  rw [e1, e2]; ring

/-- **Proposition 2.6:** for an expanding reference the entropy grows at most by the factor `1 + C t₀^{-α}` and the summand
`C t₀^{-α}`. Here `C` and the smallest `t₀` depend on the bound `W` for the norm. The macroscopic term of the print is left out. -/
theorem entropy_bound (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∀ χ₁ χ₄ : Vec3 → ℝ,
      IsLinSolution (growthExp (min p 13)) zeta₁ χ₁ → IsLinSolution (growthExp (min p 13)) zeta₄ χ₄ →
      ∀ W ≥ (1 : ℝ), ∀ γ ∈ Ioc (0 : ℝ) 1,
        ∃ C ≥ (1 : ℝ), ∃ ts ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1, ∃ β ∈ Ioo (0 : ℝ) 1,
          ∀ (t₀ T x₀ : ℝ) (F : Ref) (r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
            ts ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F F.a r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
            (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) → TailSplit p 13 W γ t₀ T f →
            IsMassCoord t₀ x₀ (Icc t₀ T) f y → weightedEnt F y f t₀ < ⊤ →
              (∀ t ∈ Icc t₀ T, weightedEnt F y f t + ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ t ≤
                ENNReal.ofReal (1 + C * t₀ ^ (-α)) * weightedEnt F y f t₀ + ENNReal.ofReal (C * t₀ ^ (-α))) ∧
              (∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
                ENNReal.ofReal C * ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + weightedEnt F y f q)) := by
  obtain ⟨l₁, hl₁, hbal⟩ := entropy_balance H hp
  refine ⟨l₁, hl₁, fun c hc hl χ₁ χ₄ h₁ h₄ W hW γ hγ => ?_⟩
  obtain ⟨C₀, -, hbal⟩ := hbal c hc hl
  obtain ⟨C, hC, ts, hts, α, hα, β, hβ, hbal⟩ := hbal χ₁ χ₄ h₁ h₄ W hW γ hγ
  refine ⟨4 * C, by linarith, max ts ((2 * C) ^ (1 / α)), hts.trans (le_max_left _ _), α, hα, β, hβ, ?_⟩
  intro t₀ T x₀ F r f f₀ y ht₀ hT hF hf hb hs hy hE
  have hts0 : ts ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht₀1 : 1 ≤ t₀ := le_trans hts hts0
  have ht₀0 : 0 < t₀ := by linarith
  have hctx : EntAux.Ctx c p W t₀ T x₀ F F.a r f f₀ y := ⟨hc, hp, hW, ht₀1, hT, hF, hf, hb, hy⟩
  obtain ⟨⟨g, -, hgi, hfirst⟩, hsecond⟩ := hbal t₀ T x₀ F F.a r f f₀ y hts0 hT hF hf hb hs hy hE
  obtain ⟨⟨M, -, hM⟩, -⟩ := EntAux.prod_finite hctx hE
  refine ⟨?_, fun s t hst0 hst ht => (hsecond s t hst0 hst ht).trans
    (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl))⟩
  set d : ℝ := C * t₀ ^ (-α) with hd
  have hτ0 : 0 < t₀ ^ (-α) := Real.rpow_pos_of_pos ht₀0 _
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 / 2 := by
    have e1 : 2 * C ≤ t₀ ^ α := by
      calc 2 * C = ((2 * C) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht₀) hα.1.le
    have e2 : t₀ ^ (-α) * t₀ ^ α = 1 := by rw [← Real.rpow_add ht₀0]; simp
    have e3 : t₀ ^ (-α) * (2 * C) ≤ 1 := (mul_le_mul_of_nonneg_left e1 hτ0.le).trans e2.le
    rw [hd]; linarith
  have hgr := gronwall_small (u := weightedEnt F y f)
    (Φ := fun t => ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ t) (E₀ := weightedEnt F y f t₀)
    hd0 hd1 hM hgi (fun t ht => by
      have h1 := hfirst t ht
      have h2 : (∫⁻ q in Icc t₀ t, signDefect C₀ F F.a y f q) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Icc
          (fun q hq => signDefect_zero hctx C₀ (⟨hq.1, hq.2.trans ht.2⟩ : q ∈ Icc t₀ T))]
        simp
      rw [h2, mul_zero, add_zero] at h1
      exact h1)
  intro t ht
  have h3 := hgr t ht
  rw [mul_assoc 4 C]
  exact h3

end GasFollowsEuler
