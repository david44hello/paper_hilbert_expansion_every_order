-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.EntropyBalance

public import GasFollowsEuler.Steps.MacroUpper

public import GasFollowsEuler.Steps.Pressure

public import GasFollowsEuler.Steps.ScaledFlowAux1

public import GasFollowsEuler.Steps.ScaledFlowAuxTime

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

public import GasFollowsEuler.Steps.ScaledFlowAuxFrame

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Theorem 1.2: bad times and the balance of the entropy without a sign
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Intervals of the length `2 T` with starting points `a + j T`, in each of which the integral is at least `δ`. -/
theorem card_mul_le_real {k : ℝ → ℝ≥0∞} {a b T δ Φ : ℝ} (hT : 0 < T) (hΦ0 : 0 ≤ Φ)
    (hΦ : ∫⁻ q in Icc a b, k q ≤ ENNReal.ofReal Φ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, ENNReal.ofReal δ ≤ ∫⁻ q in Icc (a + j * T) (min b (a + (j + 2) * T)), k q) :
    (J.card : ℝ) * δ ≤ 2 * Φ := by
  have h1 := (card_mul_le hT J hJ).trans (mul_le_mul_right hΦ 2)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- The bad times: the first interval of the length `τ` and all times before which much entropy is produced. Their measure is
bounded by the total production. -/
theorem exists_bad {k : ℝ → ℝ≥0∞} {a b τ δ Φ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hΦ0 : 0 ≤ Φ)
    (hΦ : ∫⁻ q in Icc a b, k q ≤ ENNReal.ofReal Φ) (P : ℝ → Prop)
    (hP : ∀ t ∈ Icc (a + τ) b, P t → ENNReal.ofReal δ ≤ ∫⁻ q in Icc (t - τ) t, k q) :
    ∃ Bad : Set ℝ, MeasurableSet Bad ∧ volume Bad ≤ ENNReal.ofReal (τ * (1 + 2 * Φ / δ)) ∧
      ∀ t ∈ Icc a b, t ∉ Bad → a + τ ≤ t ∧ ¬ P t := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / τ)
  rw [div_le_iff₀ hτ] at hN
  let cell : ℕ → Set ℝ := fun i => Icc (a + (i + 1) * τ) (a + (i + 2) * τ)
  let J : Finset ℕ := (Finset.range N).filter fun i => ∃ t ∈ cell i, t ∈ Icc (a + τ) b ∧ P t
  have hJ : (J.card : ℝ) * δ ≤ 2 * Φ := by
    refine card_mul_le_real hτ hΦ0 hΦ J fun j hj => ?_
    obtain ⟨-, t, ht, htI, hPt⟩ := Finset.mem_filter.1 hj
    refine (hP t htI hPt).trans (lintegral_mono_set (Icc_subset_Icc ?_ (le_min htI.2 ht.2)))
    have := ht.1
    linarith
  refine ⟨Icc a (a + τ) ∪ ⋃ i ∈ J, cell i, measurableSet_Icc.union
    (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc), ?_, ?_⟩
  · have hcell : ∀ i : ℕ, volume (cell i) = ENNReal.ofReal τ := fun i => by
      simp only [cell, Real.volume_Icc]
      congr 1; ring
    calc _ ≤ volume (Icc a (a + τ)) + volume (⋃ i ∈ J, cell i) := measure_union_le _ _
      _ ≤ ENNReal.ofReal τ + ∑ i ∈ J, volume (cell i) := by
          gcongr
          · rw [Real.volume_Icc]; simp
          · exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (τ + J.card * τ) := by
          simp only [hcell, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_add hτ.le (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (J.card : ℝ) ≤ 2 * Φ / δ := by rwa [le_div_iff₀ hδ]
          nlinarith
  · intro t ht htB
    simp only [mem_union, not_or, mem_iUnion, not_exists] at htB
    obtain ⟨h1, h2⟩ := htB
    have h3 : a + τ < t := by
      by_contra h
      exact h1 ⟨ht.1, not_lt.1 h⟩
    refine ⟨h3.le, fun hPt => ?_⟩
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (n : ℝ) * τ ≤ t - a ∧ t - a < (n + 1) * τ := by
      refine ⟨⌊(t - a) / τ⌋₊, ?_, ?_⟩
      · rw [← le_div_iff₀ hτ]
        exact Nat.floor_le (div_nonneg (by linarith) hτ.le)
      · rw [← div_lt_iff₀ hτ]
        exact Nat.lt_floor_add_one _
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn2
      linarith
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    push_cast at hn1 hn2
    have hcell : t ∈ cell i := ⟨by linarith, by linarith⟩
    refine h2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, t, hcell, ⟨h3.le, ht.2⟩, hPt⟩) hcell
    have h4 : ((i : ℝ) + 1) * τ ≤ N * τ := by linarith [ht.2]
    have h5 : (i : ℝ) + 1 ≤ N := le_of_mul_le_mul_right h4 hτ
    exact_mod_cast h5

/-- The factor that Gronwall's inequality gives. -/
noncomputable def growFactor (Λ : ℝ) : ℝ := 2 * Real.exp (4 * Λ) + 4 * Λ * Real.exp (4 * Λ) + 1

theorem growFactor_ge {Λ : ℝ} (hΛ : 0 ≤ Λ) : 1 ≤ growFactor Λ := by
  unfold growFactor
  have := Real.exp_pos (4 * Λ)
  have : 0 ≤ 4 * Λ * Real.exp (4 * Λ) := by positivity
  linarith

private theorem close_alg {x lam u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) {I : ℝ≥0∞} :
    ENNReal.ofReal u + ENNReal.ofReal 2 * (ENNReal.ofReal x + ENNReal.ofReal lam * I) =
      ENNReal.ofReal (u + 2 * x) + ENNReal.ofReal (2 * lam) * I := by
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← add_assoc,
    ← ENNReal.ofReal_add hu (by positivity)]

/-- The end of the balance: at the good times the defect is at most `lam E`, at the bad ones at most `s₁`, and the measure of the
bad times is bounded by the production. -/
theorem close_balance {E SD k : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {a b μ ε M e₁ s₁ lam Λ τ δ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M) (he₁ : 0 ≤ e₁) (hs₁ : 0 ≤ s₁) (hlam : 0 < lam) (hΛ : lam * (b - a) ≤ Λ)
    (hτ : 0 < τ) (hδ : 0 < δ)
    (h0 : ∀ t ∈ Icc a b, E t + ENNReal.ofReal μ * ∫⁻ q in Icc a t, k q ≤
      ENNReal.ofReal (1 + ε) * E a + ENNReal.ofReal ε + ENNReal.ofReal (1 + ε) * (∫⁻ q in Icc a t, SD q) +
        ∫⁻ q in Icc a t, ENNReal.ofReal (g q) * (1 + E q))
    (hE : ∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal M) (hEa : E a ≤ ENNReal.ofReal e₁)
    (hg : (∫⁻ q in Icc a b, ENNReal.ofReal (g q)) ≤ ENNReal.ofReal ε)
    (hall : ∀ q ∈ Icc a b, SD q ≤ ENNReal.ofReal s₁)
    (hbad : ∀ Φ ≥ (0 : ℝ), (∫⁻ q in Icc a b, k q) ≤ ENNReal.ofReal Φ → ∃ Bad : Set ℝ, MeasurableSet Bad ∧
      volume Bad ≤ ENNReal.ofReal (τ * (1 + 2 * Φ / δ)) ∧ ∀ q ∈ Icc a b, q ∉ Bad → SD q ≤ ENNReal.ofReal lam * E q)
    (hsmall : growFactor Λ * (4 * s₁ * τ / δ) ≤ μ / 2) :
    (∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal (2 * growFactor Λ * (2 * e₁ + (ε * (2 + M) + 2 * s₁ * τ)))) ∧
      (∫⁻ q in Icc a b, k q) ≤ ENNReal.ofReal (2 / μ * growFactor Λ * (2 * e₁ + (ε * (2 + M) + 2 * s₁ * τ))) := by
  have hΛ0 : 0 ≤ Λ := (mul_nonneg hlam.le (by linarith)).trans hΛ
  have hG := growFactor_ge hΛ0
  set G := growFactor Λ with hGdef
  have h2e : ENNReal.ofReal (1 + ε) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
  -- the terms without the defect
  have hbase : ∀ t ∈ Icc a b, ENNReal.ofReal (1 + ε) * E a + ENNReal.ofReal ε +
      (∫⁻ q in Icc a t, ENNReal.ofReal (g q) * (1 + E q)) ≤ ENNReal.ofReal (2 * e₁ + ε * (2 + M)) := by
    intro t ht
    have h1 : (∫⁻ q in Icc a t, ENNReal.ofReal (g q) * (1 + E q)) ≤ ENNReal.ofReal ε * ENNReal.ofReal (1 + M) := by
      calc _ ≤ ∫⁻ q in Icc a t, ENNReal.ofReal (g q) * ENNReal.ofReal (1 + M) := by
            refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
            gcongr
            rw [ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
            gcongr
            exact hE q ⟨hq.1, hq.2.trans ht.2⟩
        _ = (∫⁻ q in Icc a t, ENNReal.ofReal (g q)) * ENNReal.ofReal (1 + M) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            gcongr
            exact (lintegral_mono_set (Icc_subset_Icc_right ht.2)).trans hg
    calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal e₁ + ENNReal.ofReal ε + ENNReal.ofReal ε * ENNReal.ofReal (1 + M) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_add (by positivity) hε0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have h0' : ∀ t ∈ Icc a b, E t + ENNReal.ofReal μ * ∫⁻ q in Icc a t, k q ≤
      ENNReal.ofReal (2 * e₁ + ε * (2 + M)) + ENNReal.ofReal 2 * ∫⁻ q in Icc a t, SD q := by
    intro t ht
    refine (h0 t ht).trans ?_
    rw [add_right_comm]
    exact add_le_add (hbase t ht) (mul_le_mul' h2e le_rfl)
  -- the production is finite
  have hfin : (∫⁻ q in Icc a b, k q) ≠ ⊤ := by
    have h1 : (∫⁻ q in Icc a b, SD q) ≤ ENNReal.ofReal s₁ * ENNReal.ofReal (b - a) := by
      calc _ ≤ ∫⁻ _q in Icc a b, ENNReal.ofReal s₁ := setLIntegral_mono' measurableSet_Icc hall
        _ = _ := by rw [setLIntegral_const, Real.volume_Icc]
    have h2 : ENNReal.ofReal μ * (∫⁻ q in Icc a b, k q) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (le_add_self.trans (h0' b ⟨hab, le_rfl⟩))
      refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
    intro h3
    rw [h3, ENNReal.mul_top (by simpa using hμ)] at h2
    exact h2 rfl
  set Φ := (∫⁻ q in Icc a b, k q).toReal with hΦ
  have hΦ0 : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΦe : (∫⁻ q in Icc a b, k q) = ENNReal.ofReal Φ := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨Bad, hBm, hBv, hBg⟩ := hbad Φ hΦ0 hΦe.le
  set s := ε * (2 + M) + 2 * s₁ * τ with hs
  have hs0 : 0 ≤ s := by positivity
  set A' := 2 * e₁ + s + 4 * s₁ * τ / δ * Φ with hA'
  have hA0 : 0 ≤ A' := by positivity
  -- the inequality for Gronwall
  have h1 : ∀ t ∈ Icc a b, E t + ENNReal.ofReal μ * ∫⁻ q in Icc a t, k q ≤
      ENNReal.ofReal A' + ENNReal.ofReal (2 * lam) * ∫⁻ q in Icc a t, E q := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h2 : (∫⁻ q in Icc a t, SD q) ≤ ENNReal.ofReal (s₁ * (τ * (1 + 2 * Φ / δ))) +
        ENNReal.ofReal lam * ∫⁻ q in Icc a t, E q := by
      rw [← lintegral_inter_add_sdiff SD (Icc a t) hBm]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∫⁻ _q in Icc a t ∩ Bad, ENNReal.ofReal s₁ :=
              setLIntegral_mono' (measurableSet_Icc.inter hBm) fun q hq => hall q (hsub hq.1)
          _ = ENNReal.ofReal s₁ * volume (Icc a t ∩ Bad) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal s₁ * ENNReal.ofReal (τ * (1 + 2 * Φ / δ)) := by
              gcongr
              exact (measure_mono inter_subset_right).trans hBv
          _ = _ := (ENNReal.ofReal_mul hs₁).symm
      · calc _ ≤ ∫⁻ q in Icc a t \ Bad, ENNReal.ofReal lam * E q :=
              setLIntegral_mono' (measurableSet_Icc.diff hBm) fun q hq => hBg q (hsub hq.1) hq.2
          _ ≤ ∫⁻ q in Icc a t, ENNReal.ofReal lam * E q := lintegral_mono_set sdiff_subset
          _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc _ ≤ ENNReal.ofReal (2 * e₁ + ε * (2 + M)) + ENNReal.ofReal 2 * (ENNReal.ofReal (s₁ * (τ * (1 + 2 * Φ / δ))) +
          ENNReal.ofReal lam * ∫⁻ q in Icc a t, E q) := (h0' t ht).trans (by gcongr)
      _ = _ := by
          rw [close_alg (by positivity) (by positivity)]
          congr 2
          rw [hA', hs]
          field_simp
          ring
  have hgr := sf_gronwall (E := E) (a := a) (b := b) (M := M) (A := A') (lam := 2 * lam) hA0 (by positivity) hE
    (fun t ht => le_self_add.trans (h1 t ht))
  have hexp : ∀ t ∈ Icc a b, 2 * A' * Real.exp (2 * (2 * lam) * (t - a)) ≤ 2 * A' * Real.exp (4 * Λ) := by
    intro t ht
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : lam * (t - a) ≤ lam * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hlam.le
    linarith
  have hE' : ∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal (2 * A' * Real.exp (4 * Λ)) := fun t ht =>
    (hgr t ht).trans (ENNReal.ofReal_le_ofReal (hexp t ht))
  have hEint : ENNReal.ofReal (2 * lam) * (∫⁻ q in Icc a b, E q) ≤ ENNReal.ofReal (4 * Λ * A' * Real.exp (4 * Λ)) := by
    calc _ ≤ ENNReal.ofReal (2 * lam) * ∫⁻ _q in Icc a b, ENNReal.ofReal (2 * A' * Real.exp (4 * Λ)) := by
          gcongr ENNReal.ofReal (2 * lam) * ?_
          exact setLIntegral_mono' measurableSet_Icc hE'
      _ = ENNReal.ofReal (4 * (lam * (b - a)) * A' * Real.exp (4 * Λ)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  have hμΦ : μ * Φ ≤ G * A' := by
    have h2 := (le_add_self.trans (h1 b ⟨hab, le_rfl⟩)).trans (add_le_add le_rfl hEint)
    rw [hΦe, ← ENNReal.ofReal_mul hμ.le, ← ENNReal.ofReal_add hA0 (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans ?_
    rw [hGdef]
    unfold growFactor
    have : 0 ≤ 2 * Real.exp (4 * Λ) * A' := by positivity
    linarith
  have hx0 : 0 ≤ 2 * e₁ + s := by positivity
  have hx1 : G * (4 * s₁ * τ / δ) * Φ ≤ μ / 2 * Φ := mul_le_mul_of_nonneg_right hsmall hΦ0
  have hΦle : μ * Φ ≤ 2 * (G * (2 * e₁ + s)) := by
    have : G * A' = G * (2 * e₁ + s) + G * (4 * s₁ * τ / δ) * Φ := by rw [hA']; ring
    linarith
  have hGA : G * A' ≤ 2 * G * (2 * e₁ + s) := by
    have : G * A' = G * (2 * e₁ + s) + G * (4 * s₁ * τ / δ) * Φ := by rw [hA']; ring
    linarith
  constructor
  · intro t ht
    refine (hE' t ht).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hGA))
    rw [hGdef]
    unfold growFactor
    have : 0 ≤ 4 * Λ * Real.exp (4 * Λ) * A' := by positivity
    linarith
  · rw [hΦe]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Φ = μ⁻¹ * (μ * Φ) := by field_simp
      _ ≤ μ⁻¹ * (2 * (G * (2 * e₁ + s))) := by gcongr
      _ = _ := by ring

/-! ### The defect at one time -/

theorem ofReal_integral_le {φ : Vec3 → ℝ} (hφ : Measurable φ) (h0 : ∀ v, 0 ≤ φ v) :
    ENNReal.ofReal (∫ v, φ v) ≤ ∫⁻ v, ENNReal.ofReal (φ v) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hφ.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

theorem velAdm_slice {p W : ℝ} (hW : 0 ≤ W) {g : Phase → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (h : phaseNorm p g ≤ ENNReal.ofReal W) : ∀ᵐ x : ℝ, VelAdm p W (fun v => g (x, v)) := by
  filter_upwards [phase_slice hW h] with x hx
  refine ⟨hg.comp measurable_prodMk_left, fun v => hg0 _, ?_⟩
  unfold weightedSupENNVel
  exact essSup_le_of_ae_le _ (hx.mono fun v hv => ENNReal.ofReal_le_ofReal hv)

theorem relEnt_le_weightedEnt {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) :
    relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := by
  have hm := hF.good.m_pos
  unfold relEnt weightedEnt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) ≤ _
  set k := relDensity (f t z) (refGas F y t z)
  rcases le_total k 0 with hk | hk
  · rw [ENNReal.ofReal_of_nonpos hk]
    exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hF.ref₀.box_θ t ht (y t z.1)).1
    calc k = c.m⁻¹ * (c.m * k) := by field_simp
      _ ≤ c.m⁻¹ * (F.θ t (y t z.1) * k) := by gcongr

/-- If `𝖯 ≤ Cp 𝖾` at almost every point, the defect is at most a constant times `𝓔 / t₀`. -/
theorem signDefect_le {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {p W C₀ Cp : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp)
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (hf : Measurable (f t))
    (hf0 : ∀ z, 0 ≤ f t z) (hfW : phaseNorm p (f t) ≤ ENNReal.ofReal W) (hy : Measurable (y t))
    (h : ∀ᵐ x : ℝ, macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)) ≤
      Cp * velEnt (fun v => f t (x, v)) (F.gas t (y t x))) :
    signDefect C₀ F A y f t ≤ ENNReal.ofReal ((C₀ / 2 + c.C * Cp) * K * c.m⁻¹ / t₀) * weightedEnt F y f t := by
  have hm := hF.good.m_pos
  have ht0 : 0 < t₀ := by have := hF.t₀_ge; linarith
  have hK : 0 ≤ K := by have := hF.K_ge; linarith
  have hCC : 0 ≤ c.C := by have := hF.good.one_le_C; linarith
  set D := (C₀ / 2 + c.C * Cp) * (K / t₀) with hD
  have hD0 : 0 ≤ D := by positivity
  have hrd : ∀ x v, 0 ≤ relDensity (f t (x, v)) ((F.state t (y t x)).gas v) := fun x v =>
    relEntropy_integrand_nonneg (hf0 _) (box_gas_pos (lt_min hm (inv_pos.2 (zero_lt_one.trans_le hF.good.one_le_B)))
      (hF.box ht _) v)
  unfold signDefect
  calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal D * ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((F.state t (y t x)).gas v)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h, velAdm_slice hW hf hf0 hfW] with x hx hadm
        have he0 : 0 ≤ velEnt (fun v => f t (x, v)) (F.gas t (y t x)) := integral_nonneg fun v => hrd x v
        have hP0 : 0 ≤ macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)) :=
          macroP_nonneg hp (hm.trans_le (hF.ref₀.box_τ t ht _).1) hadm
        have hle : ENNReal.ofReal (velEnt (fun v => f t (x, v)) (F.gas t (y t x))) ≤
            ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((F.state t (y t x)).gas v)) := by
          refine ofReal_integral_le ?_ (hrd x)
          have h1 : Measurable fun v => f t (x, v) := hf.comp measurable_prodMk_left
          have h2 : Measurable (F.gas t (y t x)) := gas_meas _
          unfold relDensity
          exact ((h1.mul (Real.measurable_log.comp (h1.div h2))).sub h1).add h2
        refine le_trans ?_ (mul_le_mul_right hle (ENNReal.ofReal D))
        rw [← ENNReal.ofReal_mul hD0]
        refine ENNReal.ofReal_le_ofReal ?_
        set e := velEnt (fun v => f t (x, v)) (F.gas t (y t x)) with he
        set P := macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)) with hP
        have hA0 := hF.ref₀.A_nonneg t ht (y t x)
        have hAK := hF.A_le t ht (y t x)
        have ha : -F.a t (y t x) ≤ c.C * (K / t₀) := by
          have h1 := hF.ref₀.slopes t ht (y t x)
          have h2 := neg_abs_le (F.a t (y t x))
          have h3 : c.C * A t (y t x) ≤ c.C * (K / t₀) := by gcongr
          linarith [abs_nonneg (deriv (F.τ t) (y t x)), abs_nonneg (F.b t (y t x))]
        have h4 : A t (y t x) / 2 * min P (C₀ * e) ≤ K / t₀ / 2 * (C₀ * e) := by
          refine mul_le_mul (by linarith) (min_le_right _ _) (le_min hP0 (by positivity)) (by positivity)
        have h5 : -F.a t (y t x) * P ≤ c.C * (K / t₀) * (Cp * e) :=
          mul_le_mul ha hx hP0 (by positivity)
        calc _ = A t (y t x) / 2 * min P (C₀ * e) + -F.a t (y t x) * P := by ring
          _ ≤ K / t₀ / 2 * (C₀ * e) + c.C * (K / t₀) * (Cp * e) := add_le_add h4 h5
          _ = D * e := by rw [hD]; ring
    _ = ENNReal.ofReal D * relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, relEnt_eq (hF.state_meas hy) hf]
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t) := by
        gcongr
        exact relEnt_le_weightedEnt hF y f ht
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hD0]
        congr 2
        rw [hD]; ring

/-- The weighted integral over the velocity of a function with a small norm. -/
theorem wInt_two_le {p κ : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (h : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ κ) :
    wInt 2 g ≤ κ * ∫ v : Vec3, ang v ^ (-(p - 2)) := by
  have hi : Integrable fun v : Vec3 => κ * ang v ^ (-(p - 2)) :=
    (integrable_ang_rpow_neg (α := p - 2) (by linarith)).const_mul κ
  have h1 : ∀ᵐ v : Vec3, ang v ^ (2 : ℝ) * |g v| ≤ κ * ang v ^ (-(p - 2)) := by
    filter_upwards [h] with v hv
    have ha := ang_pos v
    calc ang v ^ (2 : ℝ) * |g v| = ang v ^ (-(p - 2)) * (ang v ^ p * |g v|) := by
          rw [← mul_assoc, ← Real.rpow_add ha]; congr 2; ring
      _ ≤ ang v ^ (-(p - 2)) * κ := by gcongr
      _ = _ := mul_comm _ _
  unfold wInt
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.mono' ?_ ?_) hi h1
  · exact ((measurable_ang.pow_const _).mul (continuous_abs.measurable.comp hg)).aestronglyMeasurable
  · filter_upwards [h1] with v hv
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _))]

/-- The constant for a bounded norm and the one near the reference in `𝖯 ≤ C 𝖾`, at almost every point. -/
theorem macro_ae {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {p W κ₀ κg C₅ C₆ : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hκg : 0 ≤ κg)
    (hκ : κg * ∫ v : Vec3, ang v ^ (-(p - 2)) ≤ κ₀)
    (h5 : ∀ (W τ u θ : ℝ) (g : Vec3 → ℝ), c.m ≤ τ → τ ≤ c.B → |u| ≤ c.B → c.m ≤ θ → θ ≤ c.B → VelAdm p W g →
      wInt 2 (fun v => g v - (⟨τ⁻¹, u, θ⟩ : State).gas v) ≤ κ₀ →
        macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ C₅ * velEnt g (⟨τ⁻¹, u, θ⟩ : State).gas)
    (h6 : ∀ (τ u θ : ℝ) (g : Vec3 → ℝ), c.m ≤ τ → τ ≤ c.B → |u| ≤ c.B → c.m ≤ θ → θ ≤ c.B →
      VelAdm p W g → macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ C₆ * velEnt g (⟨τ⁻¹, u, θ⟩ : State).gas)
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (hf : Measurable (f t))
    (hf0 : ∀ z, 0 ≤ f t z) (hfW : phaseNorm p (f t) ≤ ENNReal.ofReal W) :
    (∀ᵐ x : ℝ, macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)) ≤
      C₆ * velEnt (fun v => f t (x, v)) (F.gas t (y t x))) ∧
    (phaseNorm p (fun z => f t z - refGas F y t z) ≤ ENNReal.ofReal κg →
      ∀ᵐ x : ℝ, macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)) ≤
        C₅ * velEnt (fun v => f t (x, v)) (F.gas t (y t x))) := by
  have hbox := fun x => hF.ref₀.box_τ t ht (y t x)
  have hboxu := fun x => hF.ref₀.box_u t ht (y t x)
  have hboxθ := fun x => hF.ref₀.box_θ t ht (y t x)
  constructor
  · filter_upwards [velAdm_slice hW hf hf0 hfW] with x hx
    exact h6 _ _ _ _ (hbox x).1 (hbox x).2 (hboxu x) (hboxθ x).1 (hboxθ x).2 hx
  · intro hn
    filter_upwards [velAdm_slice hW hf hf0 hfW, phase_slice hκg hn] with x hx hxκ
    refine h5 W _ _ _ _ (hbox x).1 (hbox x).2 (hboxu x) (hboxθ x).1 (hboxθ x).2 hx ?_
    refine (wInt_two_le hp ?_ hxκ).trans hκ
    have h2 : Measurable (F.gas t (y t x)) := gas_meas _
    exact (hf.comp measurable_prodMk_left).sub h2

end SFlow

end GasFollowsEuler
