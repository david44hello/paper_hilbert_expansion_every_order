-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoDispGas

public import GasFollowsEuler.Steps.TwoMixed

import Mathlib.Tactic

@[expose] public section

/-!
# The set `S(t)` and the integral of `𝗓²` for a reference with slopes of the order `ε`
-/

namespace GasFollowsEuler.DispCore

open MeasureTheory Set Filter BoltzmannRelaxation SFlow

open scoped ENNReal Topology

/-! ### Elementary inequalities -/

private lemma ds_sqrt_mul {k z : ℝ} (hk : 1 ≤ k) (hz : 0 ≤ z) : Real.sqrt (k * z) ≤ k * Real.sqrt z := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hz]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk two_ne_zero) hz

private lemma ds_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

private lemma ds_young {A m E l : ℝ} (hA : 0 ≤ A) (hm : 0 < m) (hE : 0 ≤ E) (hl : 0 ≤ l) :
    A * Real.sqrt (E * l) ≤ m / 2 * l + A ^ 2 / (2 * m) * E := by
  have h1 : A * Real.sqrt (E * l) = Real.sqrt (m * l * (A ^ 2 / m * E)) := by
    rw [show m * l * (A ^ 2 / m * E) = A ^ 2 * (E * l) by field_simp, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
  rw [h1]
  refine (ds_sqrt_add (by positivity) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- A bound for all numbers larger than `E` holds for `E` itself. -/
theorem limit_e {a : ℝ≥0∞} {C E l : ℝ} (h : ∀ e > E, a ≤ ENNReal.ofReal (C * (e + Real.sqrt (e * l)))) :
    a ≤ ENNReal.ofReal (C * (E + Real.sqrt (E * l))) := by
  have hc : Continuous fun e : ℝ => ENNReal.ofReal (C * (e + Real.sqrt (e * l))) := ENNReal.continuous_ofReal.comp (by fun_prop)
  exact ge_of_tendsto (hc.continuousAt.mono_left (nhdsWithin_le_nhds (s := Ioi E))) (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono h)

/-! ### One time -/

/-- The set `S(t)` is bounded, if the mass of the gas over an interval is about the one of the reference. -/
theorem near_one {m A C₀ Z ε E : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hC₀ : 0 < C₀) (hZ : 0 ≤ Z) (hε : 0 < ε) (hE : 0 ≤ E) {g : ℝ → ℝ}
    (hg : ∀ a b, a ≤ b → m * (b - a) ≤ g b - g a + A * (E + Real.sqrt (E * (b - a)))) (h0 : |g 0| ≤ Z * (1 / ε + E)) {x : ℝ}
    (hx : MixNear C₀ ε x (g x)) : |x| ≤ (C₀ + 2 / m * (C₀ + Z + A + A ^ 2 / (2 * m))) * (1 / ε + E) := by
  have hi : 0 < 1 / ε := by positivity
  have hq : 0 < A ^ 2 / (2 * m) + 1 := by positivity
  have hq0 : 0 ≤ A ^ 2 / (2 * m) := by positivity
  have key : ∀ a b, a ≤ b → m / 2 * (b - a) ≤ g b - g a + (A + A ^ 2 / (2 * m)) * E := by
    intro a b hab
    have h1 := hg a b hab
    have h2 := ds_young hA hm hE (sub_nonneg.mpr hab)
    linarith
  have hCε : C₀ / ε = C₀ * (1 / ε) := by ring
  have fin : ∀ l : ℝ, m / 2 * l ≤ C₀ / ε + Z * (1 / ε + E) + (A + A ^ 2 / (2 * m)) * E →
      l ≤ (C₀ + 2 / m * (C₀ + Z + A + A ^ 2 / (2 * m))) * (1 / ε + E) := by
    intro l hl
    have h1 : C₀ / ε + Z * (1 / ε + E) + (A + A ^ 2 / (2 * m)) * E ≤ (C₀ + Z + A + A ^ 2 / (2 * m)) * (1 / ε + E) := by
      rw [hCε]
      have e1 : 0 ≤ C₀ * E := by positivity
      have e2 : 0 ≤ (A + A ^ 2 / (2 * m)) * (1 / ε) := by positivity
      linarith
    have h2 : l = 2 / m * (m / 2 * l) := by field_simp
    have h3 : 0 ≤ C₀ * (1 / ε + E) := by positivity
    calc l = 2 / m * (m / 2 * l) := h2
      _ ≤ 2 / m * ((C₀ + Z + A + A ^ 2 / (2 * m)) * (1 / ε + E)) := mul_le_mul_of_nonneg_left (hl.trans h1) (by positivity)
      _ ≤ _ := by linarith
  have h0' := abs_le.mp h0
  rcases hx with hx | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine hx.trans ?_
    rw [hCε]
    have e1 : 0 ≤ C₀ * E := by positivity
    have e2 : 0 ≤ 2 / m * (C₀ + Z + A + A ^ 2 / (2 * m)) * (1 / ε + E) := by positivity
    linarith
  · rw [abs_of_pos hx]
    have h1 := key 0 x hx.le
    rw [sub_zero] at h1
    exact fin x (by linarith [h0'.1])
  · rw [abs_of_neg hx]
    have h1 := key x 0 hx.le
    rw [zero_sub] at h1
    exact fin (-x) (by linarith [h0'.2])

/-- The integral of `𝗓²` over the set `S(t)`. -/
theorem square_one {C₀ N K₁ ε E : ℝ} (hN : 1 ≤ N) (hK₁ : 0 ≤ K₁) (hε : 0 < ε) (hE : 0 ≤ E) {g d : ℝ → ℝ}
    (hs : ∀ x, MixNear C₀ ε x (g x) → |x| ≤ N * (1 / ε + E)) (hd : ∀ x, |x| ≤ 2 * N / ε → |d x| ≤ K₁ * (E + Real.sqrt (E / ε))) :
    (∫⁻ x in {x : ℝ | MixNear C₀ ε x (g x)}, ENNReal.ofReal (min 1 (ε * |d x|) ^ 2)) ≤ ENNReal.ofReal ((4 * N + 16 * K₁ ^ 2 * N) * E) := by
  have hN0 : 0 < N := by linarith
  have hz0 : ∀ x, 0 ≤ min 1 (ε * |d x|) := fun x => le_min zero_le_one (by positivity)
  rcases le_total 1 (ε * E) with h1 | h1
  · have h2 : 1 / ε ≤ E := by rw [div_le_iff₀ hε]; linarith
    have hsub : {x : ℝ | MixNear C₀ ε x (g x)} ⊆ Icc (-(2 * N * E)) (2 * N * E) := fun x hx => by
      have h3 := hs x hx
      have h4 : N * (1 / ε + E) ≤ 2 * N * E := by nlinarith
      exact abs_le.mp (h3.trans h4)
    calc _ ≤ ∫⁻ x in Icc (-(2 * N * E)) (2 * N * E), ENNReal.ofReal (min 1 (ε * |d x|) ^ 2) := lintegral_mono_set hsub
      _ ≤ ∫⁻ _x in Icc (-(2 * N * E)) (2 * N * E), 1 := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (hz0 x) (min_le_left _ _))
      _ = ENNReal.ofReal (4 * N * E) := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ 16 * K₁ ^ 2 * N * E := by positivity
          linarith)
  · have h2 : E ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hsub : {x : ℝ | MixNear C₀ ε x (g x)} ⊆ Icc (-(2 * N / ε)) (2 * N / ε) := fun x hx => by
      have h3 := hs x hx
      have h4 : N * (1 / ε + E) ≤ 2 * N / ε := by
        calc N * (1 / ε + E) ≤ N * (1 / ε + 1 / ε) := by gcongr
          _ = _ := by ring
      exact abs_le.mp (h3.trans h4)
    have hpt : ∀ x ∈ Icc (-(2 * N / ε)) (2 * N / ε), ENNReal.ofReal (min 1 (ε * |d x|) ^ 2) ≤ ENNReal.ofReal (4 * K₁ ^ 2 * (ε * E)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := hd x (abs_le.mpr hx)
      have h4 : min 1 (ε * |d x|) ≤ ε * (K₁ * (E + Real.sqrt (E / ε))) := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left h3 hε.le)
      have h5 : Real.sqrt (E / ε) ^ 2 = E / ε := Real.sq_sqrt (by positivity)
      have h6 : (E + Real.sqrt (E / ε)) ^ 2 ≤ 2 * (E ^ 2 + E / ε) := by nlinarith [sq_nonneg (E - Real.sqrt (E / ε))]
      have h7 : ε ^ 2 * (E ^ 2 + E / ε) ≤ 2 * (ε * E) := by
        have e1 : ε ^ 2 * (E ^ 2 + E / ε) = (ε * E) * (ε * E) + ε * E := by field_simp
        rw [e1]
        nlinarith [mul_nonneg hε.le hE]
      calc min 1 (ε * |d x|) ^ 2 ≤ (ε * (K₁ * (E + Real.sqrt (E / ε)))) ^ 2 := pow_le_pow_left₀ (hz0 x) h4 2
        _ = K₁ ^ 2 * ε ^ 2 * (E + Real.sqrt (E / ε)) ^ 2 := by ring
        _ ≤ K₁ ^ 2 * ε ^ 2 * (2 * (E ^ 2 + E / ε)) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 2 * K₁ ^ 2 * (ε ^ 2 * (E ^ 2 + E / ε)) := by ring
        _ ≤ 2 * K₁ ^ 2 * (2 * (ε * E)) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring
    calc _ ≤ ∫⁻ x in Icc (-(2 * N / ε)) (2 * N / ε), ENNReal.ofReal (min 1 (ε * |d x|) ^ 2) := lintegral_mono_set hsub
      _ ≤ ∫⁻ _x in Icc (-(2 * N / ε)) (2 * N / ε), ENNReal.ofReal (4 * K₁ ^ 2 * (ε * E)) := setLIntegral_mono' measurableSet_Icc hpt
      _ = ENNReal.ofReal (16 * K₁ ^ 2 * N * E) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have : 0 ≤ 4 * N * E := by positivity
          linarith)

/-! ### All times -/

/-- The distance of the gas from the reference over intervals is at most `A (E + (E |B|)^{1/2})` at each time. -/
def DistLe (A E T' : ℝ) (R V : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T', ∀ a b : ℝ, a ≤ b → ∫⁻ x in Icc a b, gasDist R V f y t x ≤ ENNReal.ofReal (A * (E + Real.sqrt (E * (b - a))))

/-- (8.12) for `|x| ≤ K'/ε`. -/
theorem disp_bound {m B A L₀ T K' : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hA : 1 ≤ A) (hL₀ : 0 < L₀) (hT : 0 ≤ T) (hK' : 1 ≤ K') :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (R V Y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y y₁ : ℝ → ℝ → ℝ), 0 < ε →
      MassFlow m B (L₀ * ε) (T / ε) R V Y → 6 < p → T' ∈ Icc 0 (T / ε) → IsSolution 1 p 0 (Icc 0 T') f f₀ → IsMassCoord 0 0 (Icc 0 T') f y →
      ContinuousOn (Function.uncurry y₁) (Icc 0 T' ×ˢ univ) → (∀ t ∈ Icc 0 T', ∀ x, |y₁ t x - Y t x| ≤ |y t x - Y t x|) →
      ∀ E ≥ (0 : ℝ), DistLe A E T' R V f y₁ → ∀ t ∈ Icc 0 T', ∀ x, |x| ≤ K' / ε → |y t x - Y t x| ≤ K * (E + Real.sqrt (E / ε)) := by
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (4 * L₀ * B * K') := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * G * (2 * (2 * G + T) * Real.exp (2 * L₀ * B * T) + 1) := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hG1 : 1 ≤ G := by rw [hG]; exact Real.one_le_exp (by positivity)
  have hP1 : 1 ≤ P := by
    rw [hP]
    have : 0 ≤ 2 * (2 * G + T) * Real.exp (2 * L₀ * B * T) := by positivity
    nlinarith
  refine ⟨P * (2 * K' * A), one_le_mul_of_one_le_of_one_le hP1 (by nlinarith), ?_⟩
  intro ε p T' R V Y f f₀ y y₁ hε h hp hT' hf hy hc₁ hy₁ E hE hI t ht x hx
  have hKε : 0 < K' / ε := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A * (E + Real.sqrt (E * (K' / ε - -(K' / ε)))) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := gas_disp hm hB (by positivity) h hp hT' hf hy hc₁ hy₁ hQ0 (c := -(K' / ε)) (d := K' / ε) (by linarith) hKε.le (by linarith)
    (fun s hs => by rw [hQ]; exact hI s hs _ _ (by linarith)) t ht x (abs_le.mp hx)
  have e1 : 2 * (L₀ * ε * B) * (K' / ε - -(K' / ε)) = 4 * L₀ * B * K' := by field_simp; ring
  rw [e1, ← hG] at h1
  have e2 : T' / (K' / ε - -(K' / ε)) ≤ T := by
    rw [div_le_iff₀ (by linarith)]
    refine hT'.2.trans ?_
    calc T / ε = T * (1 / ε) := by ring
      _ ≤ T * (K' / ε - -(K' / ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ hT
          have : 1 / ε ≤ K' / ε := by gcongr
          linarith
  have e3 : Real.exp (2 * (L₀ * ε * B) * T') ≤ Real.exp (2 * L₀ * B * T) := by
    refine Real.exp_le_exp.mpr ?_
    have : T' * ε ≤ T := by rw [← le_div_iff₀ hε]; exact hT'.2
    calc 2 * (L₀ * ε * B) * T' = 2 * L₀ * B * (T' * ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have e4 : 0 ≤ T' / (K' / ε - -(K' / ε)) := div_nonneg hT'.1 (by linarith)
  have e5 : 2 * G * (2 * (2 * G + T' / (K' / ε - -(K' / ε))) * Real.exp (2 * (L₀ * ε * B) * T') + 1) ≤ P := by
    rw [hP]; gcongr
  have e6 : Q ≤ 2 * K' * A * (E + Real.sqrt (E / ε)) := by
    have a1 : E * (K' / ε - -(K' / ε)) = 2 * K' * (E / ε) := by ring
    have a2 := ds_sqrt_mul (show 1 ≤ 2 * K' by linarith) (show 0 ≤ E / ε by positivity)
    have a3 : E ≤ 2 * K' * E := le_mul_of_one_le_left hE (by linarith)
    rw [hQ, a1]
    calc _ ≤ A * (2 * K' * E + 2 * K' * Real.sqrt (E / ε)) := mul_le_mul_of_nonneg_left (add_le_add a3 a2) (by linarith)
      _ = _ := by ring
  calc _ ≤ _ := h1
    _ ≤ P * Q := mul_le_mul_of_nonneg_right e5 hQ0
    _ ≤ P * (2 * K' * A * (E + Real.sqrt (E / ε))) := mul_le_mul_of_nonneg_left e6 (by linarith)
    _ = _ := by ring

/-- The mass of the gas over an interval. -/
theorem mass_ge {m B L A E p T' T₁ : ℝ} {R V Y : ℝ → ℝ → ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (h : MassFlow m B L T₁ R V Y) (hp : 6 < p)
    (hT' : T' ∈ Icc 0 T₁) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    (hy : IsMassCoord 0 0 (Icc 0 T') f y) {y₁ : ℝ → ℝ → ℝ} (hc₁ : ContinuousOn (Function.uncurry y₁) (Icc 0 T' ×ˢ univ))
    (hI : DistLe A E T' R V f y₁) {t : ℝ} (ht : t ∈ Icc 0 T') {a b : ℝ} (hab : a ≤ b) :
    m * (b - a) ≤ y t b - y t a + A * (E + Real.sqrt (E * (b - a))) := by
  have htT : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.trans hT'.2⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨hT'.1, le_rfl⟩
  have i1 : IntervalIntegrable (fun s => dens (fun v => f t (s, v))) volume a b :=
    dens_intervalIntegrable hp (le_max_right W₀ 0) (hf.meas.comp measurable_prodMk_left)
      ((hW₀ t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) a b
  have cy : Continuous (y₁ t) := hc₁.comp_continuous (by fun_prop : Continuous fun x : ℝ => (t, x)) fun x => ⟨ht, mem_univ _⟩
  have cR : Continuous fun s => R t (y₁ t s) := h.cR.comp_continuous (continuous_const.prodMk cy) fun x => ⟨htT, mem_univ _⟩
  have h1 : |∫ s in a..b, (dens (fun v => f t (s, v)) - R t (y₁ t s))| ≤ A * (E + Real.sqrt (E * (b - a))) := by
    have h2 := ofReal_abs_integral_le (fun s => dens (fun v => f t (s, v)) - R t (y₁ t s)) a b
    rw [min_eq_left hab, max_eq_right hab] at h2
    have h3 := h2.trans ((lintegral_mono fun s => le_add_of_nonneg_right zero_le).trans (hI t ht a b hab))
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [intervalIntegral.integral_sub i1 (cR.intervalIntegrable _ _), ← hy.space t ht a b] at h1
  have h4 : m * (b - a) ≤ ∫ s in a..b, R t (y₁ t s) := by
    calc m * (b - a) = ∫ _s in a..b, m := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on hab (by simp) (cR.intervalIntegrable _ _) fun s _ => (h.R_box t htT _).1
  linarith [(abs_le.mp h1).1]

/-- The set `S(t)` is bounded, and the integral of `𝗓²` over it is at most `C E`. -/
theorem near_square {m B A L₀ T C₀ : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hA : 1 ≤ A) (hL₀ : 0 < L₀) (hT : 0 ≤ T) (hC₀ : 0 < C₀) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (R V Y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y y₁ : ℝ → ℝ → ℝ), 0 < ε →
      MassFlow m B (L₀ * ε) (T / ε) R V Y → 6 < p → T' ∈ Icc 0 (T / ε) → IsSolution 1 p 0 (Icc 0 T') f f₀ → IsMassCoord 0 0 (Icc 0 T') f y →
      ContinuousOn (Function.uncurry y₁) (Icc 0 T' ×ˢ univ) → (∀ t ∈ Icc 0 T', ∀ x, |y₁ t x - Y t x| ≤ |y t x - Y t x|) →
      ∀ E ≥ (0 : ℝ), DistLe A E T' R V f y₁ → ∀ t ∈ Icc 0 T',
        (∀ x, MixNear C₀ ε x (y t x) → |x| ≤ K * (1 / ε + E)) ∧
        (∫⁻ x in {x : ℝ | MixNear C₀ ε x (y t x)}, ENNReal.ofReal (min 1 (ε * |y t x - Y t x|) ^ 2)) ≤ ENNReal.ofReal (K * E) := by
  obtain ⟨K₁, hK₁, h1⟩ := disp_bound hm hB hA hL₀ hT (le_refl (1 : ℝ))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * K₁ + B * B * T := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + (C₀ + 2 / m * (C₀ + Z + A + A ^ 2 / (2 * m))) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : 0 ≤ C₀ + 2 / m * (C₀ + Z + A + A ^ 2 / (2 * m)) := by positivity
    linarith
  obtain ⟨K₂, hK₂, h2⟩ := disp_bound hm hB hA hL₀ hT (show 1 ≤ 2 * N by linarith)
  have hp2 : 0 ≤ 16 * K₂ ^ 2 * N := by positivity
  refine ⟨4 * N + 16 * K₂ ^ 2 * N, by linarith, ?_⟩
  intro ε p T' R V Y f f₀ y y₁ hε h hp hT' hf hy hc₁ hy₁ E hE hI t ht
  have hi : 0 < 1 / ε := by positivity
  have htT : t ∈ Icc 0 (T / ε) := ⟨ht.1, ht.2.trans hT'.2⟩
  have hn : ∀ x, MixNear C₀ ε x (y t x) → |x| ≤ N * (1 / ε + E) := by
    intro x hx
    have h0 : |y t 0| ≤ Z * (1 / ε + E) := by
      have a1 := h1 ε p T' R V Y f f₀ y y₁ hε h hp hT' hf hy hc₁ hy₁ E hE hI t ht 0 (by rw [abs_zero]; positivity)
      have a2 := h.Y_time hm (t := 0) (t' := t) ⟨le_rfl, htT.1.trans htT.2⟩ htT 0
      rw [h.Y00, sub_zero, sub_zero, abs_of_nonneg ht.1] at a2
      have a3 : B * B * t ≤ B * B * T * (1 / ε) := by
        calc B * B * t ≤ B * B * (T / ε) := mul_le_mul_of_nonneg_left htT.2 (mul_self_nonneg B)
          _ = _ := by ring
      have a4 : Real.sqrt (E / ε) ≤ (E + 1 / ε) / 2 := by rw [div_eq_mul_one_div]; exact ds_sqrt_add hE hi.le
      have a5 : |y t 0| ≤ |y t 0 - Y t 0| + |Y t 0| := by
        have := abs_add_le (y t 0 - Y t 0) (Y t 0)
        rwa [sub_add_cancel] at this
      have a6 : K₁ * (E + Real.sqrt (E / ε)) ≤ K₁ * (2 * (1 / ε + E)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a7 : 0 ≤ B * B * T * E := mul_nonneg (mul_nonneg (mul_self_nonneg B) hT) hE
      rw [hZ]
      calc |y t 0| ≤ K₁ * (2 * (1 / ε + E)) + B * B * T * (1 / ε) := by linarith
        _ ≤ _ := by linarith
    have a8 := near_one hm (by linarith) hC₀ hZ0 hε hE (g := y t) (fun a b hab => mass_ge (by linarith) hE h hp hT' hf hy hc₁ hI ht hab) h0 hx
    refine a8.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hN]; linarith
  refine ⟨fun x hx => (hn x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  exact square_one hN1 (by linarith) hε hE hn fun x hx => h2 ε p T' R V Y f f₀ y y₁ hε h hp hT' hf hy hc₁ hy₁ E hE hI t ht x hx

/-- The time zero: here the gas is compared with the reference at the mass coordinate of the reference itself. -/
theorem start_square {m A C₀ : ℝ} (hm : 0 < m) (hA : 1 ≤ A) (hC₀ : 0 < C₀) :
    ∃ K ≥ (1 : ℝ), ∀ (ε E : ℝ) (ρf ρE g G : ℝ → ℝ), 0 < ε → 0 ≤ E → (∀ a b, IntervalIntegrable ρf volume a b) → Continuous ρE → (∀ x, m ≤ ρE x) →
      g 0 = 0 → G 0 = 0 → (∀ x x', g x' - g x = ∫ s in x..x', ρf s) → (∀ x, HasDerivAt G (ρE x) x) →
      (∀ a b, a ≤ b → ∫⁻ x in Icc a b, ENNReal.ofReal |ρf x - ρE x| ≤ ENNReal.ofReal (A * (E + Real.sqrt (E * (b - a))))) →
        (∫⁻ x in {x : ℝ | MixNear C₀ ε x (g x)}, ENNReal.ofReal (min 1 (ε * |g x - G x|) ^ 2)) ≤ ENNReal.ofReal (K * E) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + (C₀ + 2 / m * (C₀ + 0 + A + A ^ 2 / (2 * m))) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : 0 ≤ C₀ + 2 / m * (C₀ + 0 + A + A ^ 2 / (2 * m)) := by positivity
    linarith
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 2 * N * A := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hp2 : 0 ≤ 16 * K₂ ^ 2 * N := by positivity
  refine ⟨4 * N + 16 * K₂ ^ 2 * N, by linarith, ?_⟩
  intro ε E ρf ρE g G hε hE hi hρc hρ hg0 hG0 hg hG hI
  have key : ∀ a b, a ≤ b → |(g b - g a) - (G b - G a)| ≤ A * (E + Real.sqrt (E * (b - a))) := by
    intro a b hab
    have h1 : (g b - g a) - (G b - G a) = ∫ s in a..b, (ρf s - ρE s) := by
      rw [intervalIntegral.integral_sub (hi a b) (hρc.intervalIntegrable _ _), hg a b,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (hρc.intervalIntegrable _ _)]
    have h2 := ofReal_abs_integral_le (fun s => ρf s - ρE s) a b
    rw [min_eq_left hab, max_eq_right hab] at h2
    have h3 := h2.trans (hI a b hab)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rwa [h1]
  have hgrow : ∀ a b, a ≤ b → m * (b - a) ≤ G b - G a := fun a b hab =>
    mul_sub_le_image_sub_of_le_deriv (fun x => (hG x).differentiableAt) (fun x => by rw [(hG x).deriv]; exact hρ x) hab
  have hn : ∀ x, MixNear C₀ ε x (g x) → |x| ≤ N * (1 / ε + E) := by
    intro x hx
    have a8 := near_one (A := A) (Z := 0) (E := E) hm (by linarith) hC₀ le_rfl hε hE (g := g) (fun a b hab => by
      have h1 := key a b hab
      have h2 := hgrow a b hab
      linarith [(abs_le.mp h1).1]) (by rw [hg0, abs_zero, zero_mul]) hx
    refine a8.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hN]; linarith
  refine square_one hN1 hK₂0 hε hE hn fun x hx => ?_
  have h1 : |g x - G x| ≤ A * (E + Real.sqrt (E * |x|)) := by
    rcases le_total 0 x with h | h
    · have := key 0 x h
      rw [hg0, hG0, sub_zero, sub_zero, sub_zero] at this
      rwa [abs_of_nonneg h]
    · have := key x 0 h
      rw [hg0, hG0, zero_sub, zero_sub, zero_sub] at this
      rw [abs_of_nonpos h]
      rwa [show -g x - -G x = -(g x - G x) by ring, abs_neg] at this
  refine h1.trans ?_
  have h2 : Real.sqrt (E * |x|) ≤ 2 * N * Real.sqrt (E / ε) := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (ds_sqrt_mul (show 1 ≤ 2 * N by linarith) (show 0 ≤ E / ε by positivity))
    calc E * |x| ≤ E * (2 * N / ε) := mul_le_mul_of_nonneg_left hx hE
      _ = _ := by ring
  have h3 : E ≤ 2 * N * E := le_mul_of_one_le_left hE (by linarith)
  calc _ ≤ A * (2 * N * E + 2 * N * Real.sqrt (E / ε)) := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by linarith)
    _ = _ := by rw [hK₂]; ring

/-! ### From the entropy to the distance -/

/-- The relative entropy bounds the distance between the gas and the reference over intervals. -/
theorem dist_of_ent {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ A ≥ (1 : ℝ), ∀ (p E W : ℝ) (R V : ℝ → ℝ → ℝ) (Θ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ), 6 < p → 0 ≤ E → 0 ≤ W →
      StateMeas (fun x => ⟨R t (y t x), V t x, Θ x⟩) → (∀ x, (⟨R t (y t x), V t x, Θ x⟩ : State).InBox m B) → Measurable (f t) → (∀ z, 0 ≤ f t z) →
      phaseNorm p (f t) ≤ ENNReal.ofReal W → relEnt (f t) (fun z => (⟨R t (y t z.1), V t z.1, Θ z.1⟩ : State).gas z.2) ≤ ENNReal.ofReal E →
        ∀ a b : ℝ, a ≤ b → ∫⁻ x in Icc a b, gasDist R V f y t x ≤ ENNReal.ofReal (A * (E + Real.sqrt (E * (b - a)))) := by
  obtain ⟨C, hC, h⟩ := young_interval hm hB
  refine ⟨2 * C, by linarith, ?_⟩
  intro p E W R V Θ f y t hp hE hW hS hb hg hg0 hgW hent a b hab
  refine limit_e fun e he => ?_
  have h1 := h (fun x => ⟨R t (y t x), V t x, Θ x⟩) (f t) hS hb hg hg0 e (hE.trans_lt he) (hent.trans (ENNReal.ofReal_le_ofReal he.le)) a b hab
  have h2 : ∫⁻ x in Icc a b, gasDist R V f y t x ≤
      ∫⁻ x in Icc a b, 2 * ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (⟨R t (y t x), V t x, Θ x⟩ : State).gas v|) := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [slice_moments hp hW hg hgW] with x hx
    obtain ⟨g1, g2⟩ := moment_diff hm hB (hb x) hx.1 hx.2.1
    rw [two_mul]
    exact add_le_add g1 g2
  refine h2.trans ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  calc _ ≤ 2 * ENNReal.ofReal (C * (e + Real.sqrt (e * (b - a)))) := mul_le_mul_right h1 2
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end GasFollowsEuler.DispCore
