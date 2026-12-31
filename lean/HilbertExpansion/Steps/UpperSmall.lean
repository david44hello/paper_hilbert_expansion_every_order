-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.General

public import HilbertExpansion.Steps.NormApprox

public import HilbertExpansion.Steps.CompareEnt

import Mathlib.Tactic

@[expose] public section

/-!
# The upper bound for a truncated series and small `ε` (Section 6.1)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `G` has the same fields as `F` and an exponent that differs from the one of `F` at most by `K ε^n ⟨c⟩^q`, in the units of the mean free path: `G` is the
series that is truncated one order earlier. -/
structure IsTrunc (K C₀ T ε : ℝ) (q n : ℕ) (F G : Approx) : Prop where
  τ : G.τ = F.τ
  u : G.u = F.u
  θ : G.θ = F.θ
  Rs : G.Rs = F.Rs
  meas : ∀ t ∈ Icc 0 (T / ε), Measurable fun z : ℝ × Vec3 => G.ψ₀ t z.1 z.2
  bound : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |G.ψ₀ t y c| ≤ K * ε * ang c ^ q
  diff : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |F.ψ₀ t y c - G.ψ₀ t y c| ≤ K * ε ^ n * ang c ^ q
  far : ∀ t ∈ Icc 0 (T / ε), ∀ y, C₀ / ε ≤ |y| → ∀ c, G.ψ₀ t y c = 0

private lemma us_psi {K ε b δ Rs : ℝ} {q : ℕ} (hK : 0 ≤ K) (hε : ε ∈ Ioc (0 : ℝ) 1) (hb : 0 < b) (hbq : b * q ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hRs : Rs = δ * ε ^ (-b)) {x : ℝ} {c : Vec3} (h0 : |x| ≤ K * ε * ang c ^ q) : |Real.smoothTransition (2 - ‖c‖ / Rs) * x| ≤ K * 3 ^ q := by
  have hang : 1 ≤ ang c := one_le_ang c
  have hσ0 := Real.smoothTransition.nonneg (2 - ‖c‖ / Rs)
  have hσ1 := Real.smoothTransition.le_one (2 - ‖c‖ / Rs)
  rw [abs_mul, abs_of_nonneg hσ0]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ε ^ (-b) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_R hb.le hε
  rw [← hR] at hRs
  have hRs0 : 0 < Rs := by rw [hRs]; exact mul_pos hδ (by linarith only [hR1])
  by_cases hc : 2 * Rs ≤ ‖c‖
  · have h3 : 2 ≤ ‖c‖ / Rs := (le_div_iff₀ hRs0).2 hc
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h3]), zero_mul]
    positivity
  · have hc' : ‖c‖ < 2 * Rs := not_le.1 hc
    have hRs1 : Rs ≤ R := by rw [hRs]; exact mul_le_of_le_one_left (by linarith only [hR1]) hδ1
    have ha : ang c ≤ 3 * R := by
      have h4 : ang c ≤ 1 + ‖c‖ := by
        have h5 := ang_sq c
        nlinarith only [h5, norm_nonneg c, hang]
      linarith only [h4, hc', hRs1, hR1]
    have hp : ang c ^ q ≤ (3 * R) ^ q := pow_le_pow_left₀ (by linarith only [hang]) ha _
    have hz : ε ^ 1 * R ^ q ≤ 1 := by
      rw [hR, eps_R_pow hε.1 1 q]
      exact Real.rpow_le_one hε.1.le hε.2 (by push_cast; linarith only [hbq])
    calc Real.smoothTransition (2 - ‖c‖ / Rs) * |x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg _) hσ1
      _ ≤ K * ε * ang c ^ q := h0
      _ ≤ K * ε * (3 * R) ^ q := mul_le_mul_of_nonneg_left hp (mul_nonneg hK hε.1.le)
      _ = K * 3 ^ q * (ε ^ 1 * R ^ q) := by rw [mul_pow]; ring
      _ ≤ K * 3 ^ q * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = K * 3 ^ q := mul_one _

private lemma us_field_units (F : Approx) (Y : ℝ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    mfpAt ε (F.fieldEps Y ε t) = F.field Y (t / ε) := by
  funext z
  have h : ε * z.1 / ε = z.1 := mul_div_cancel_left₀ _ hε.ne'
  exact congrArg (fun x : ℝ => F.field Y (t / ε) (x, z.2)) h

/-- From the units of the mean free path to the original ones. -/
private lemma us_rescale {C ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {g k₁ k₂ : Phase → ℝ}
    (h : relEnt (mfpAt ε g) (mfpAt ε k₁) ≤ ENNReal.ofReal C * (relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal (ε ^ (2 * n - 1)))) :
    relEnt g k₁ ≤ ENNReal.ofReal C * (relEnt g k₂ + ENNReal.ofReal (ε ^ (2 * n))) := by
  have e : ENNReal.ofReal ε * ENNReal.ofReal (ε ^ (2 * n - 1)) = ENNReal.ofReal (ε ^ (2 * n)) := by
    rw [← ENNReal.ofReal_mul hε.le, ← pow_succ']
    congr 2
    omega
  calc relEnt g k₁ = ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k₁) := (relEnt_mfpAt hε g k₁).symm
    _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal C * (relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal (ε ^ (2 * n - 1)))) := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal C * (ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal ε * ENNReal.ofReal (ε ^ (2 * n - 1))) := by ring
    _ = _ := by rw [relEnt_mfpAt hε, e]

private lemma us_chain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {X₀ X₁ X₂ X₃ e : ℝ≥0∞} (h1 : X₁ ≤ ENNReal.ofReal a * (X₀ + e))
    (h2 : X₂ ≤ ENNReal.ofReal b * (X₁ + e)) (h3 : X₃ ≤ ENNReal.ofReal a * (X₂ + e)) :
    X₃ ≤ ENNReal.ofReal (a * (b * (a + 1) + 1)) * (X₀ + e) := by
  have he : e ≤ X₀ + e := le_add_self
  have hc : ENNReal.ofReal (a * (b * (a + 1) + 1)) = ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) := by
    have n1 : 0 ≤ b * (a + 1) := mul_nonneg hb (by linarith only [ha])
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add n1 zero_le_one, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add ha zero_le_one, ENNReal.ofReal_one]
  have s1 : X₁ + e ≤ (ENNReal.ofReal a + 1) * (X₀ + e) := by
    calc X₁ + e ≤ ENNReal.ofReal a * (X₀ + e) + (X₀ + e) := add_le_add h1 he
      _ = (ENNReal.ofReal a + 1) * (X₀ + e) := by ring
  have s2 : X₂ + e ≤ (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e) := by
    calc X₂ + e ≤ ENNReal.ofReal b * ((ENNReal.ofReal a + 1) * (X₀ + e)) + (X₀ + e) :=
          add_le_add (h2.trans (mul_le_mul' le_rfl s1)) he
      _ = (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e) := by ring
  calc X₃ ≤ ENNReal.ofReal a * ((ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e)) := h3.trans (mul_le_mul' le_rfl s2)
    _ = ENNReal.ofReal (a * (b * (a + 1) + 1)) * (X₀ + e) := by rw [hc]; ring

/-- The two comparisons (6.1), in the original units: the entropies relative to the normalized function and to the truncated series. -/
private lemma us_compare {K' C₀ T : ℝ} {q n : ℕ} (hK' : 1 ≤ K') (hn : 1 ≤ n) : ∃ C ≥ (1 : ℝ), ∀ (K₀ : ℕ) (b δ ε : ℝ) (U : ℝ → ℝ → State) (A G : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
    b * q ≤ 1 / 2 → IsApprox ⟨K', 1, C₀, q, K₀, b, δ⟩ T ε U A r → IsTrunc K' C₀ T ε q n A G → IsMassMap A (T / ε) Y → ∀ s ∈ Icc 0 T,
      ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
        relEnt g (G.fieldEps Y ε s) ≤ ENNReal.ofReal C * (relEnt g (A.fieldEps Y ε s) + ENNReal.ofReal (ε ^ (2 * n))) ∧
        relEnt g (A.fieldEps Y ε s) ≤ ENNReal.ofReal C * (relEnt g (G.fieldEps Y ε s) + ENNReal.ofReal (ε ^ (2 * n))) := by
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = K' * 3 ^ q := ⟨_, rfl⟩
  have hK0 : 0 < K' := by linarith only [hK']
  have h3 : (1 : ℝ) ≤ 3 ^ q := one_le_pow₀ (by norm_num)
  have hKK : K' ≤ Km := by rw [hKm]; exact le_mul_of_one_le_right hK0.le h3
  obtain ⟨C, hC, hcmp⟩ := compare_ent Km C₀ q n hn
  refine ⟨C, hC, ?_⟩
  intro K₀ b δ ε U A G r Y hbq hA hG hY s hs g hg hg0
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hA.ε_pos, hA.ε_le⟩
  have hs' : s / ε ∈ Icc 0 (T / ε) := ⟨div_nonneg hs.1 hε.1.le, div_le_div_of_nonneg_right hs.2 hε.1.le⟩
  have hrad : A.Rs = δ * ε ^ (-b) := hA.radius
  have hRs : 0 < A.Rs := by rw [hrad]; exact mul_pos hA.good.δ_pos (Real.rpow_pos_of_pos hε.1 _)
  have bτ : ∀ y, Km⁻¹ ≤ A.τ (s / ε) y ∧ A.τ (s / ε) y ≤ Km := fun y =>
    ⟨(inv_anti₀ hK0 hKK).trans (hA.box_τ _ hs' y).1, (hA.box_τ _ hs' y).2.trans hKK⟩
  have bθ : ∀ y, Km⁻¹ ≤ A.θ (s / ε) y ∧ A.θ (s / ε) y ≤ Km := fun y =>
    ⟨(inv_anti₀ hK0 hKK).trans (hA.box_θ _ hs' y).1, (hA.box_θ _ hs' y).2.trans hKK⟩
  have bu : ∀ y, |A.u (s / ε) y| ≤ Km := fun y => (hA.box_u _ hs' y).trans hKK
  have sec : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) → Continuous (k (s / ε)) := by
    intro k hk
    refine continuous_iff_continuousAt.2 fun y => ?_
    have h4 : ContinuousAt (Function.uncurry k) (s / ε, y) := (hk _ hs' y).continuousAt
    exact h4.comp (f := fun y => (s / ε, y)) (by fun_prop)
  have cτ := sec hA.smooth_τ
  have cu := sec hA.smooth_u
  have cθ := sec hA.smooth_θ
  have mA : Measurable fun z : ℝ × Vec3 => A.ψ₀ (s / ε) z.1 z.2 := by
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun z => ?_)
    have h4 := (hA.smooth_ψ _ hs' z.1 z.2).continuousAt
    exact h4.comp (f := fun z : ℝ × Vec3 => ((s / ε, z.1), z.2)) (by fun_prop)
  have mG := hG.meas _ hs'
  have h0A : ∀ y c, |A.ψ₀ (s / ε) y c| ≤ K' * ε * ang c ^ q := fun y c => by
    have h4 := hA.ψ_le _ hs' y c
    have h5 := norm_nonneg (fderiv ℝ (A.ψ₀ (s / ε) y) c)
    exact le_trans (by linarith only [h5]) h4
  have pA : ∀ y c, |A.ψ (s / ε) y c| ≤ Km := fun y c => by
    rw [hKm]; exact us_psi hK0.le hε hA.good.b_pos hbq hA.good.δ_pos hA.good.δ_le hrad (h0A y c)
  have pG : ∀ y c, |G.ψ (s / ε) y c| ≤ Km := fun y c => by
    rw [hKm]; exact us_psi hK0.le hε hA.good.b_pos hbq hA.good.δ_pos hA.good.δ_le (hG.Rs.trans hrad) (hG.bound _ hs' y c)
  have hd : ∀ y c, |A.ψ₀ (s / ε) y c - G.ψ₀ (s / ε) y c| ≤ Km * ε ^ n * ang c ^ q := fun y c =>
    (hG.diff _ hs' y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK (pow_nonneg hε.1.le _))
      (pow_nonneg (by have := one_le_ang c; linarith only [this]) _))
  have hfar : ∀ y, C₀ / ε ≤ |y| → ∀ c, A.ψ₀ (s / ε) y c = G.ψ₀ (s / ε) y c := fun y hy c =>
    (hA.ψ_far _ hs' y hy c).trans (hG.far _ hs' y hy c).symm
  have hYd : ∀ x, HasDerivAt (Y (s / ε)) (A.ρ (s / ε) (Y (s / ε) x)) x := fun x => hY.space _ hs' x
  have eρ : G.ρ = A.ρ := by unfold Approx.ρ; rw [hG.τ]
  have mg : Measurable (mfpAt ε g) := measurable_mfpAt hg
  constructor
  · have h5 := hcmp ε hε G A (Y (s / ε)) hG.τ hG.u hG.θ hG.Rs (by rw [hG.Rs]; exact hRs) (s / ε) (by rw [hG.τ]; exact bτ) (by rw [hG.u]; exact bu)
      (by rw [hG.θ]; exact bθ) (by rw [hG.τ]; exact cτ) (by rw [hG.u]; exact cu) (by rw [hG.θ]; exact cθ) mG mA pG pA
      (fun y c => by rw [abs_sub_comm]; exact hd y c) (fun y hy c => (hfar y hy c).symm) (by rw [eρ]; exact hYd) (mfpAt ε g) mg (fun z => hg0 _)
    refine us_rescale hε.1 hn ?_
    rw [us_field_units G Y hε.1 s, us_field_units A Y hε.1 s]
    exact h5
  · have h5 := hcmp ε hε A G (Y (s / ε)) hG.τ.symm hG.u.symm hG.θ.symm hG.Rs.symm hRs (s / ε) bτ bu bθ cτ cu cθ mA mG pA pG hd hfar hYd
      (mfpAt ε g) mg (fun z => hg0 _)
    refine us_rescale hε.1 hn ?_
    rw [us_field_units G Y hε.1 s, us_field_units A Y hε.1 s]
    exact h5

/-- **The upper bound for a truncated series and small `ε`** (Section 6.1). Let `F` satisfy (A1), (A2), and (A3), (A4) up to `ε^{n+1}`, and let `G` be the function with
the same fields whose exponent differs from the one of `F` at the order `ε^n`. Then `H(f(t) | G(t)) ≤ C (H(f₀ | G(0)) + ε^{2n})` in the original units. -/
theorem upper_small (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (K C₀ : ℝ) {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ (F G : Approx) (Y : ℝ → ℝ → ℝ), IsRaw ⟨K, 1, C₀, q, n + 1, b, δ⟩ (n + 1) T ε U F → IsTrunc K C₀ T ε q n F G → IsMassMap F (T / ε) Y →
        ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
          relEnt f₀ (G.fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
            relEnt (f t) (G.fieldEps Y ε t) ≤ ENNReal.ofReal C * (relEnt f₀ (G.fieldEps Y ε 0) + ENNReal.ofReal (ε ^ (2 * n))) := by
  have hT := hU.T_pos
  obtain ⟨K₁, hK₁, hnorm⟩ := norm_approx K C₀ hq (N := n + 1) (by omega) hT
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, one_pos, 1 / 2, by norm_num, fun b _ δ _ => ⟨1, le_rfl, 1 / 2, by norm_num, fun ε _ F G Y hF => absurd hF.good.one_le_K hK⟩⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = K₁ + K := ⟨_, rfl⟩
  have hK10 : 0 ≤ K₁ := by linarith only [hK, hK₁]
  have hK'1 : 1 ≤ K' := by linarith only [hK', hK, hK10]
  obtain ⟨b₀, hb₀, δ₀, hδ₀, hprop⟩ := proposition_2_1 H hU K₁ 1 C₀ q (n + 1)
  obtain ⟨Cm, hCm, hcmp⟩ := us_compare (K' := K') (C₀ := C₀) (T := T) (q := q) (n := n) hK'1 hn
  refine ⟨min b₀ (1 / (2 * (q + 1))), lt_min hb₀ (by positivity), δ₀, hδ₀, ?_⟩
  intro b hb δ hδ
  have hbq : b * q ≤ 1 / 2 := by
    have h1 : b ≤ 1 / (2 * (q + 1)) := hb.2.trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc b * q ≤ 1 / (2 * (q + 1)) * (q + 1) := mul_le_mul h1 (by linarith only) h2 (by positivity)
      _ = 1 / 2 := by field_simp
  obtain ⟨Cp, hCp, hprop⟩ := hprop b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ δ hδ
  obtain ⟨e₁, he₁, hnorm⟩ := hnorm ⟨K, 1, C₀, q, n + 1, b, δ⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = max 1 (T ^ 2) := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact le_max_left _ _
  have hwT : T ^ 2 ≤ w := by rw [hw]; exact le_max_right _ _
  have hCp0 : 0 ≤ Cp := by linarith only [hCp]
  have hCm0 : 0 ≤ Cm := by linarith only [hCm]
  have hCw : 0 ≤ Cp * w := mul_nonneg hCp0 (by linarith only [hw1])
  refine ⟨Cm * (Cp * w * (Cm + 1) + 1), hCm.trans (le_mul_of_one_le_right hCm0 (by linarith only [mul_nonneg hCw (by linarith only [hCm0] : (0 : ℝ) ≤ Cm + 1)])),
    min e₁ (1 / (T + 1)), ⟨lt_min he₁.1 (by positivity), (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε hε F G Y hF hG hY p hp f f₀ hm h0 hn0 hfin hf t ht
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := (hε.2.trans (min_le_left _ _)).trans he₁.2.le
  obtain ⟨hA, hAF⟩ := hnorm ε U F (hε.2.trans (min_le_left _ _)) hF
  have hTr : IsTrunc K' C₀ T ε q n F.norm G := by
    have kk : K ≤ K' := by linarith only [hK', hK10]
    have hang : ∀ c : Vec3, (1 : ℝ) ≤ ang c ^ q := fun c => one_le_pow₀ (one_le_ang c)
    refine ⟨hG.τ, hG.u, hG.θ, hG.Rs, hG.meas, fun s hs y c => (hG.bound s hs y c).trans ?_, fun s hs y c => ?_, hG.far⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kk hε0.le) (by linarith only [hang c])
    · have h1 := hAF s hs y c
      have h2 := hG.diff s hs y c
      have h3 : ε ^ (n + 1) ≤ ε ^ n := pow_le_pow_of_le_one hε0.le hε1 (Nat.le_succ n)
      have h4 : (0 : ℝ) ≤ ε ^ n := pow_nonneg hε0.le n
      have h5 : K₁ * ε ^ (n + 1) ≤ K₁ * ε ^ n * ang c ^ q := by
        calc K₁ * ε ^ (n + 1) ≤ K₁ * ε ^ n := mul_le_mul_of_nonneg_left h3 hK10
          _ ≤ K₁ * ε ^ n * ang c ^ q := le_mul_of_one_le_right (mul_nonneg hK10 h4) (hang c)
      calc |F.norm.ψ₀ s y c - G.ψ₀ s y c| = |(F.norm.ψ₀ s y c - F.ψ₀ s y c) + (F.ψ₀ s y c - G.ψ₀ s y c)| := by ring_nf
        _ ≤ |F.norm.ψ₀ s y c - F.ψ₀ s y c| + |F.ψ₀ s y c - G.ψ₀ s y c| := abs_add_le _ _
        _ ≤ K₁ * ε ^ n * ang c ^ q + K * ε ^ n * ang c ^ q := add_le_add (h1.trans h5) h2
        _ = K' * ε ^ n * ang c ^ q := by rw [hK']; ring
  have hYA : IsMassMap F.norm (T / ε) Y := ⟨hY.zero, hY.space, hY.time⟩
  have hA' : IsApprox ⟨K', 1, C₀, q, n + 1, b, δ⟩ T ε U F.norm (fun _ => ε ^ (n + 1)) := by
    have k1 : K₁ ≤ K' := by linarith only [hK', hK]
    have hK1p : 0 < K₁ := by linarith only [hK, hK₁]
    have hN0 : (0 : ℝ) ≤ ε ^ (n + 1) := pow_nonneg hε0.le _
    have up : ∀ {x z : ℝ}, x ≤ K₁ * z → 0 ≤ z → x ≤ K' * z := fun h hz => h.trans (mul_le_mul_of_nonneg_right k1 hz)
    have hang : ∀ c : Vec3, (0 : ℝ) ≤ ang c ^ q := fun c => pow_nonneg (by have := one_le_ang c; linarith only [this]) q
    exact
      { good := ⟨hK'1, one_pos, hA.good.C₀_pos, hA.good.b_pos, hA.good.δ_pos, hA.good.δ_le⟩
        T_pos := hT, ε_pos := hε0, ε_le := hε1, radius := hA.radius, smooth_τ := hA.smooth_τ, smooth_u := hA.smooth_u, smooth_θ := hA.smooth_θ
        smooth_ψ := hA.smooth_ψ, mass := hA.mass
        box_τ := fun t ht y => ⟨(inv_anti₀ hK1p k1).trans (hA.box_τ t ht y).1, (hA.box_τ t ht y).2.trans k1⟩
        box_u := fun t ht y => (hA.box_u t ht y).trans k1
        box_θ := fun t ht y => ⟨(inv_anti₀ hK1p k1).trans (hA.box_θ t ht y).1, (hA.box_θ t ht y).2.trans k1⟩
        near := fun t ht x => ⟨up (hA.near t ht x).1 hε0.le, up (hA.near t ht x).2.1 hε0.le, up (hA.near t ht x).2.2 hε0.le⟩
        first_τ := fun t ht y => ⟨up (hA.first_τ t ht y).1 hε0.le, up (hA.first_τ t ht y).2 hε0.le⟩
        first_u := fun t ht y => ⟨up (hA.first_u t ht y).1 hε0.le, up (hA.first_u t ht y).2 hε0.le⟩
        first_θ := fun t ht y => ⟨up (hA.first_θ t ht y).1 hε0.le, up (hA.first_θ t ht y).2 hε0.le⟩
        second := fun t ht y => ⟨up (hA.second t ht y).1 (sq_nonneg _), up (hA.second t ht y).2.1 (sq_nonneg _), up (hA.second t ht y).2.2 (sq_nonneg _)⟩
        left := hA.left, right := hA.right
        ψ_le := fun t ht y c => (hA.ψ_le t ht y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hε0.le) (hang c))
        ψ_y := fun t ht y c => (hA.ψ_y t ht y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (sq_nonneg _)) (hang c))
        ψ_t := fun t ht y c => (hA.ψ_t t ht y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right k1 hε0.le) (add_nonneg hε0.le (Real.exp_pos _).le)) (hang c))
        ψ_far := hA.ψ_far, dens_eq := hA.dens_eq, mom_eq := hA.mom_eq
        error := fun t ht y c => (hA.error t ht y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right k1 (by split_ifs <;> linarith only [hN0, hε0])) (hang c)) (by
            have h6 : 0 < F.norm.τ t y := (inv_pos.2 hK1p).trans_le (hA.box_τ t ht y).1
            have h7 : 0 < F.norm.θ t y := (inv_pos.2 hK1p).trans_le (hA.box_θ t ht y).1
            have h8 : 0 < (F.norm.τ t y)⁻¹ := inv_pos.2 h6
            unfold Approx.gas Approx.maxw Approx.ρ maxwellian
            positivity))
        r_int := hA.r_int, r_lower := hA.r_lower
        r_upper := fun t ht => up (hA.r_upper t ht) (by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; positivity) }
  have hcmp := hcmp (n + 1) b δ ε U F.norm G _ Y hbq hA' hTr hYA
  have hint : (∫ _ in (0 : ℝ)..(T / ε), ε ^ (n + 1)) = T * ε ^ n := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, pow_succ]; field_simp
  have hTε : T * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (T + 1) := hε.2.trans (min_le_right _ _)
    calc T * ε ≤ (T + 1) * (1 / (T + 1)) := mul_le_mul (by linarith only) h1 hε0.le (by linarith only [hT])
      _ = 1 := by field_simp
  have hr1 : (∫ _ in (0 : ℝ)..(T / ε), ε ^ (n + 1)) ≤ 1 := by
    rw [hint]
    have h2 : ε ^ n ≤ ε := by
      calc ε ^ n ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 hn
        _ = ε := pow_one ε
    exact (mul_le_mul_of_nonneg_left h2 hT.le).trans hTε
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have a1 := (hcmp 0 hT0 f₀ hm h0).2
  have hfinA : relEnt f₀ (F.norm.fieldEps Y ε 0) < ⊤ :=
    lt_of_le_of_lt a1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩))
  have a2 := hprop ε ⟨hε0, hε1⟩ F.norm _ Y hA hYA hr1 p hp f f₀ hm h0 hn0 hfinA hf t ht
  have hft : Measurable (f t) ∧ ∀ z, 0 ≤ f t z := ⟨hf.meas.comp (measurable_prodMk_left (x := t)), hf.nonneg t ht⟩
  have a3 := (hcmp t ht (f t) hft.1 hft.2).1
  have a2' : relEnt (f t) (F.norm.fieldEps Y ε t) ≤ ENNReal.ofReal (Cp * w) * (relEnt f₀ (F.norm.fieldEps Y ε 0) + ENNReal.ofReal (ε ^ (2 * n))) := by
    refine a2.trans ?_
    rw [hint, ENNReal.ofReal_mul hCp0, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hE : (0 : ℝ) ≤ ε ^ (2 * n) := pow_nonneg hε0.le _
    have b1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal w := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw1
    have b2 : ENNReal.ofReal ((T * ε ^ n) ^ 2) ≤ ENNReal.ofReal w * ENNReal.ofReal (ε ^ (2 * n)) := by
      rw [← ENNReal.ofReal_mul (by linarith only [hw1])]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (T * ε ^ n) ^ 2 = T ^ 2 * ε ^ (2 * n) := by ring
        _ ≤ w * ε ^ (2 * n) := mul_le_mul_of_nonneg_right hwT hE
    rw [mul_add]
    refine add_le_add ?_ b2
    calc relEnt f₀ (F.norm.fieldEps Y ε 0) = 1 * relEnt f₀ (F.norm.fieldEps Y ε 0) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' b1 le_rfl
  exact us_chain hCm0 hCw a1 a2' a3

end HilbertExpansion
