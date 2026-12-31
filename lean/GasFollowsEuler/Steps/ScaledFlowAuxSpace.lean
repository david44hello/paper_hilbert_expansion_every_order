-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ScaledFlowAux1

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

public import GasFollowsEuler.Steps.ScaledFlowAuxFrame

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Theorem 1.2: from the mass coordinate of the gas to the coordinate `x`
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The bound for the displacement `X(t, y(t, x)) - x`. -/
noncomputable def dispBound (e t₀ x : ℝ) : ℝ := e + Real.sqrt (e * (t₀ + |x|))

theorem sqrt_scale {e k a b : ℝ} (he : 0 ≤ e) (hk : 1 ≤ k) (hb : 0 ≤ b) (h : a ≤ k * b) :
    Real.sqrt (e * a) ≤ k * Real.sqrt (e * b) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : e * a ≤ e * (k * b) := mul_le_mul_of_nonneg_left h he
  have h2 : k ≤ k ^ 2 := by nlinarith
  have h3 : 0 ≤ e * b := by positivity
  nlinarith

/-- Small displacements give a small distance of the states, pointwise and in the mean square. -/
theorem dist_of_disp {c : RefConst} (hc : c.Good) (T : ℝ) {L K C₁ E : ℝ} (hC₁ : 1 ≤ C₁) (hE : 0 ≤ E) :
    ∃ C ≥ (1 : ℝ), ∀ (t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ), FlowFrame c T L K t₀ U F A r X →
      ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ (Y : ℝ → ℝ) (e : ℝ), 0 < e → e ≤ E →
        (∀ x, |X t (Y x) - x| ≤ C₁ * dispBound e t₀ x) →
          (∀ x, stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) ^ 2 ≤ C * e / t₀) ∧
          (∫⁻ x, ENNReal.ofReal (stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) ^ 2)) ≤ ENNReal.ofReal (C * e) := by
  have hm := hc.m_pos
  set Cd := (c.m⁻¹ ^ 2 + 2) * (c.C * K) * c.m⁻¹ with hCd
  set Rr := 2 * |L| + 4 * C₁ * E + 32 * E * C₁ ^ 2 with hRr
  have hR0 : 0 ≤ Rr := by positivity
  set C₂ := Cd ^ 2 * (2 * C₁ ^ 2 * (E + 1 + Rr)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨1 + C₂ + 2 * Rr * C₂, by nlinarith [mul_nonneg hR0 hC₂0], ?_⟩
  intro t₀ U F A r X hF t ht Y e he heE hZ
  have ht1 := hF.t₀_ge
  have ht0 : 0 < t₀ := by linarith
  have hL := hF.L_ge
  have hK := hF.K_ge
  have hCC := hc.one_le_C
  have hCd0 : 0 ≤ Cd := by positivity
  have hLa : |L| = L := abs_of_nonneg (by linarith)
  rw [hLa] at hRr
  -- far away
  have hfar : ∀ x, Rr * t₀ < |x| → stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) = 0 := by
    intro x hx
    have h0 : 0 ≤ 4 * C₁ * E + 32 * E * C₁ ^ 2 := by positivity
    have hRt : Rr ≤ Rr * t₀ := le_mul_of_one_le_right hR0 ht1
    have h1 : t₀ ≤ |x| := by nlinarith
    refine hF.dist_flow_zero ht (by nlinarith) ((hZ x).trans ?_)
    have hx0 : 0 < |x| := by linarith
    have h2 : 4 * C₁ * E ≤ |x| := by nlinarith [mul_nonneg hE (sq_nonneg C₁)]
    have h3 : 32 * E * C₁ ^ 2 ≤ |x| := by nlinarith [mul_nonneg (by linarith : 0 ≤ C₁) hE]
    have h4 : Real.sqrt (e * (t₀ + |x|)) ≤ |x| / (4 * C₁) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h5 : e * (t₀ + |x|) ≤ E * (2 * |x|) := mul_le_mul heE (by linarith) (by positivity) hE
      calc e * (t₀ + |x|) * (4 * C₁) ^ 2 ≤ E * (2 * |x|) * (4 * C₁) ^ 2 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = 32 * E * C₁ ^ 2 * |x| := by ring
        _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right h3 hx0.le
        _ = |x| ^ 2 := by ring
    calc C₁ * dispBound e t₀ x ≤ C₁ * (E + |x| / (4 * C₁)) := by unfold dispBound; gcongr
      _ = C₁ * E + |x| / 4 := by field_simp
      _ ≤ |x| / 2 := by linarith
  have hnear : ∀ x, |x| ≤ Rr * t₀ → stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) ^ 2 ≤ C₂ * e / t₀ := by
    intro x hx
    have h1 := hF.dist_flow ht x (Y x)
    have h2 : 0 ≤ stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) := by unfold stateDist; positivity
    have h3 : dispBound e t₀ x ^ 2 ≤ 2 * (e * (E + 1 + Rr) * t₀) := by
      have h4 : Real.sqrt (e * (t₀ + |x|)) ^ 2 = e * (t₀ + |x|) := Real.sq_sqrt (by positivity)
      have h5 : dispBound e t₀ x ^ 2 ≤ 2 * (e ^ 2 + Real.sqrt (e * (t₀ + |x|)) ^ 2) := by
        unfold dispBound; nlinarith [sq_nonneg (e - Real.sqrt (e * (t₀ + |x|)))]
      rw [h4] at h5
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h6 : e * (t₀ + |x|) ≤ e * (t₀ + Rr * t₀) := by gcongr
      have h7 : e ^ 2 ≤ e * E * t₀ := by
        calc e ^ 2 = e * e * 1 := by ring
          _ ≤ e * E * t₀ := by gcongr
      calc _ ≤ e * E * t₀ + e * (t₀ + Rr * t₀) := add_le_add h7 h6
        _ = _ := by ring
    calc stateDist (F.state t (Y x)) (U (t / t₀ - 1) (x / t₀)) ^ 2 ≤ (Cd / t₀ * (C₁ * dispBound e t₀ x)) ^ 2 := by
          refine pow_le_pow_left₀ h2 (h1.trans ?_) 2
          exact mul_le_mul_of_nonneg_left (hZ x) (by positivity)
      _ = Cd ^ 2 / t₀ ^ 2 * (C₁ ^ 2 * dispBound e t₀ x ^ 2) := by ring
      _ ≤ Cd ^ 2 / t₀ ^ 2 * (C₁ ^ 2 * (2 * (e * (E + 1 + Rr) * t₀))) := by gcongr
      _ = C₂ * e / t₀ := by rw [hC₂]; field_simp
  constructor
  · intro x
    have h1 : C₂ * e / t₀ ≤ (1 + C₂ + 2 * Rr * C₂) * e / t₀ := by
      gcongr
      nlinarith [mul_nonneg hR0 hC₂0]
    rcases le_or_gt |x| (Rr * t₀) with hx | hx
    · exact (hnear x hx).trans h1
    · rw [hfar x hx, zero_pow two_ne_zero]
      positivity
  · calc _ ≤ ∫⁻ x, (Icc (-(Rr * t₀)) (Rr * t₀)).indicator (fun _ => ENNReal.ofReal (C₂ * e / t₀)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Icc (-(Rr * t₀)) (Rr * t₀)
          · rw [indicator_of_mem hx]
            exact ENNReal.ofReal_le_ofReal (hnear x (abs_le.2 hx))
          · rw [indicator_of_notMem hx]
            have : Rr * t₀ < |x| := by
              by_contra h1
              exact hx (abs_le.1 (not_lt.1 h1))
            beta_reduce
            rw [hfar x this, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (C₂ * e / t₀) * ENNReal.ofReal (2 * (Rr * t₀)) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          congr 2; ring
      _ = ENNReal.ofReal (2 * Rr * C₂ * e) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ (1 + C₂) * e := by positivity
          nlinarith

/-- The integrals over the velocity exist at almost every point. -/
theorem slice_moments {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Phase → ℝ} (hg : Measurable g)
    (h : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ, Integrable (fun v => g (x, v)) ∧ Integrable (fun v : Vec3 => v 0 * g (x, v)) ∧
      |dens (fun v => g (x, v))| ≤ W * velConst ∧ |massFlux (fun v => g (x, v))| ≤ W * velConst := by
  filter_upwards [phase_slice hW h] with x hx
  exact vel_bounds hp hW (hg.comp measurable_prodMk_left) hx

theorem box_m_pos {c : RefConst} (hc : c.Good) : 0 < min c.m c.B⁻¹ :=
  lt_min hc.m_pos (inv_pos.2 (zero_lt_one.trans_le hc.one_le_B))

theorem box_B_ge {c : RefConst} (hc : c.Good) : 1 ≤ max c.B c.m⁻¹ := hc.one_le_B.trans (le_max_left _ _)

/-- The conclusion of `young_interval` for a box. -/
def YoungBound (m B C : ℝ) : Prop :=
  ∀ (S : ℝ → State) (g : Phase → ℝ), StateMeas S → (∀ x, (S x).InBox m B) → Measurable g →
      (∀ z, 0 ≤ g z) → ∀ e : ℝ, 0 < e → relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e →
      ∀ a b : ℝ, a ≤ b → (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|)) ≤
        ENNReal.ofReal (C * (e + Real.sqrt (e * (b - a))))

theorem ofReal_abs_integral_le (φ : ℝ → ℝ) (a b : ℝ) :
    ENNReal.ofReal |∫ x in a..b, φ x| ≤ ∫⁻ x in Icc (min a b) (max a b), ENNReal.ofReal |φ x| := by
  have h1 : |∫ x in a..b, φ x| = ‖∫ x in uIoc a b, φ x‖ := by
    rw [← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq]
  rw [h1]
  have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (uIoc a b)) φ
  rw [Real.norm_eq_abs, ← Real.eNorm_eq_ofReal_abs]
  refine h2.trans ?_
  simp only [Real.eNorm_eq_ofReal_abs]
  exact lintegral_mono_set Ioc_subset_Icc_self

/-- The difference of the densities, integrated over an interval. -/
theorem dens_diff_integral {m B C p W e : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hY : YoungBound m B C) (hp : 6 < p) (hW : 0 ≤ W)
    {S : ℝ → State} {g : Phase → ℝ} (hS : StateMeas S) (hb : ∀ x, (S x).InBox m B) (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgW : phaseNorm p g ≤ ENNReal.ofReal W) (he : 0 < e)
    (h : relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ x in Icc a b, ENNReal.ofReal |dens (fun v => g (x, v)) - (S x).ρ|) ≤
      ENNReal.ofReal (C * (e + Real.sqrt (e * (b - a)))) := by
  refine le_trans ?_ (hY S g hS hb hg hg0 e he h a b hab)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (slice_moments hp hW hg hgW)] with x hx
  exact (moment_diff hm hB (hb x) hx.1 hx.2.1).1

theorem dens_intervalIntegrable {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Phase → ℝ} (hg : Measurable g)
    (hgW : phaseNorm p g ≤ ENNReal.ofReal W) (a b : ℝ) :
    IntervalIntegrable (fun x => dens (fun v => g (x, v))) volume a b := by
  have hm : Measurable fun x : ℝ => dens (fun v => g (x, v)) := by
    have h : StronglyMeasurable (fun q : ℝ × Vec3 => g q) := hg.stronglyMeasurable
    exact h.integral_prod_right.measurable
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp [uIoc]⟩
  refine Integrable.of_bound hm.aestronglyMeasurable (W * velConst) (ae_restrict_of_ae ?_)
  filter_upwards [slice_moments hp hW hg hgW] with x hx
  exact hx.2.2.1

theorem X_zero_le {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) : |X t 0| ≤ c.B * T * t₀ := by
  have hT := hF.T_pos
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => X s 0) (f' := fun s => F.u s 0)
    (s := Icc t₀ ((1 + T) * t₀)) (C := c.B) (fun s hs => hF.X_t s hs 0) (fun s hs => hF.ref₀.box_u s hs 0)
    (convex_Icc _ _) (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  rw [hF.X_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
  have hB : 0 ≤ c.B := by have := hF.good.one_le_B; linarith
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB

theorem flow_meas {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) :
    StateMeas fun x => U (t / t₀ - 1) (x / t₀) := by
  obtain ⟨Y, -, -, hY, -, hs⟩ := hF.exists_inverse ht
  have h1 := hF.state_meas (t := t) hY.measurable
  simp only [hs] at h1
  exact h1

/-- The entropy relative to the flow at the time `t₁` bounds the displacement and the entropy relative to the reference. -/
theorem start_bound {c : RefConst} (hc : c.Good) {p T L K E : ℝ} (hp : 6 < p) (hT : 0 < T) (hE : 0 ≤ E) :
    ∃ C₁ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ),
      FlowFrame c T L K t₀ U F A r X → ∀ t₁ ∈ Icc t₀ ((1 + T) * t₀), ∀ (g : Phase → ℝ) (Y : ℝ → ℝ) (W e : ℝ),
        Measurable g → (∀ z, 0 ≤ g z) → 0 ≤ W → phaseNorm p g ≤ ENNReal.ofReal W → Measurable Y → Y (X t₁ 0) = 0 →
        (∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) → 0 < e → e ≤ E →
        relEnt g (fun z => (U (t₁ / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal e →
          (∀ x, |X t₁ (Y x) - x| ≤ C₁ * dispBound e t₀ x) ∧
          (∫⁻ z : Phase, ENNReal.ofReal (F.θ t₁ (Y z.1) * relDensity (g z) (F.gas t₁ (Y z.1) z.2))) ≤
            ENNReal.ofReal (C * e) := by
  have hm := box_m_pos hc
  have hB := box_B_ge hc
  have hcB := hc.one_le_B
  obtain ⟨Cy, hCy, hYB⟩ : ∃ C ≥ (1 : ℝ), YoungBound (min c.m c.B⁻¹) (max c.B c.m⁻¹) C := young_interval hm hB
  obtain ⟨Cr, hCr, hRE⟩ := relEnt_change hm hB
  have hk1 : 1 ≤ 1 + c.B * T := by nlinarith
  have hC₁ : 1 ≤ c.B * (Cy * (1 + c.B * T)) :=
    one_le_mul_of_one_le_of_one_le hcB (one_le_mul_of_one_le_of_one_le hCy hk1)
  obtain ⟨Cd, hCd, hdist⟩ := dist_of_disp hc T (L := L) (K := K) hC₁ hE
  refine ⟨c.B * (Cy * (1 + c.B * T)), hC₁, c.B * (Cr + Cr * Cd),
    one_le_mul_of_one_le_of_one_le hcB (by nlinarith), ?_⟩
  intro t₀ U F A r X hF t₁ ht₁ g Y W e hg hg0 hW hgW hYm hY0 hY he heE hent
  have ht0 : 0 < t₀ := by have := hF.t₀_ge; linarith
  obtain ⟨Yi, hYi1, hYi2, hYic, hYid, hYis⟩ := hF.exists_inverse ht₁
  have hSm := flow_meas hF ht₁
  have hSb := hF.flow_box ht₁
  have hYi0 : Yi (X t₁ 0) = 0 := hYi2 0
  have hτc : Continuous (F.τ t₁) := continuous_iff_continuousAt.2 fun y =>
    ((hF.ref₀.smooth_τ t₁ ht₁ y).continuousAt).comp (f := fun y : ℝ => (t₁, y)) (by fun_prop)
  have hτi : Continuous fun x => (F.τ t₁ (Yi x))⁻¹ :=
    (hτc.comp hYic).inv₀ fun x => (hc.m_pos.trans_le (hF.ref₀.box_τ t₁ ht₁ _).1).ne'
  -- the mass coordinates of the gas and of the flow
  have hdiff : ∀ x, |Y x - Yi x| ≤ Cy * (e + Real.sqrt (e * |x - X t₁ 0|)) := by
    intro x
    have h1 : Yi x - Yi (X t₁ 0) = ∫ s in (X t₁ 0)..x, (F.τ t₁ (Yi s))⁻¹ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hYid s) (hτi.intervalIntegrable _ _)).symm
    have h2 := hY (X t₁ 0) x
    rw [hY0, sub_zero] at h2
    rw [hYi0, sub_zero] at h1
    have h3 : Y x - Yi x = ∫ s in (X t₁ 0)..x, (dens (fun v => g (s, v)) - (U (t₁ / t₀ - 1) (s / t₀)).ρ) := by
      rw [h1, h2, ← intervalIntegral.integral_sub (dens_intervalIntegrable hp hW hg hgW _ _)
        (hτi.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← hYis s]
      rfl
    have h4 := (ofReal_abs_integral_le (fun s => dens (fun v => g (s, v)) - (U (t₁ / t₀ - 1) (s / t₀)).ρ) (X t₁ 0) x).trans
      (dens_diff_integral hm hB hYB hp hW hSm hSb hg hg0 hgW he hent min_le_max)
    rw [← h3, max_sub_min_eq_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    exact h4
  have hdisp : ∀ x, |X t₁ (Y x) - x| ≤ c.B * (Cy * (1 + c.B * T)) * dispBound e t₀ x := by
    intro x
    have h1 := (hF.X_dist ht₁ (Y x) (Yi x)).2
    rw [hYi1] at h1
    have h2 : |x - X t₁ 0| ≤ (1 + c.B * T) * (t₀ + |x|) := by
      have h3 := X_zero_le hF ht₁
      have h4 := abs_sub x (X t₁ 0)
      have h5 : 0 ≤ c.B * T * |x| := by positivity
      nlinarith
    have h3 := sqrt_scale he.le hk1 (by positivity : 0 ≤ t₀ + |x|) h2
    calc |X t₁ (Y x) - x| ≤ c.B * |Y x - Yi x| := h1
      _ ≤ c.B * (Cy * (e + Real.sqrt (e * |x - X t₁ 0|))) := by gcongr; exact hdiff x
      _ ≤ c.B * (Cy * ((1 + c.B * T) * e + (1 + c.B * T) * Real.sqrt (e * (t₀ + |x|)))) := by
          gcongr
          exact le_mul_of_one_le_left he.le hk1
      _ = _ := by unfold dispBound; ring
  refine ⟨hdisp, ?_⟩
  have hd := (hdist t₀ U F A r X hF t₁ ht₁ Y e he heE hdisp).2
  have h1 := hRE (fun x => U (t₁ / t₀ - 1) (x / t₀)) (fun x => F.state t₁ (Y x)) g hSm (hF.state_meas hYm) hSb
    (fun x => hF.box ht₁ _) hg hg0 e (Cd * e) he.le (by positivity) hent (by
      refine le_trans (le_of_eq ?_) hd
      refine lintegral_congr fun x => ?_
      have : ∀ S S' : State, stateDist S S' = stateDist S' S := fun S S' => by
        unfold stateDist; rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]
      rw [this])
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal c.B * ENNReal.ofReal (relDensity (g z) (F.gas t₁ (Y z.1) z.2)) := by
        refine lintegral_mono fun z => ?_
        obtain ⟨hθ1, hθ2⟩ := hF.ref₀.box_θ t₁ ht₁ (Y z.1)
        rw [ENNReal.ofReal_mul (hc.m_pos.le.trans hθ1)]
        gcongr
    _ = ENNReal.ofReal c.B * relEnt g (fun z => (F.state t₁ (Y z.1)).gas z.2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ ENNReal.ofReal c.B * ENNReal.ofReal (Cr * e + Cr * (Cd * e)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-- The displacement at one time: the difference between two points. -/
theorem disp_space {c : RefConst} (hc : c.Good) {C p W e : ℝ} (hC : 0 ≤ C)
    (hYB : YoungBound (min c.m c.B⁻¹) (max c.B c.m⁻¹) C) (hp : 6 < p) (hW : 0 ≤ W)
    {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) {g : Phase → ℝ} {Y : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgW : phaseNorm p g ≤ ENNReal.ofReal W) (hYm : Measurable Y)
    (hY : ∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) (he : 0 < e)
    (hent : relEnt g (fun z => (F.state t (Y z.1)).gas z.2) ≤ ENNReal.ofReal e) {a b : ℝ} (hab : a ≤ b) :
    |(X t (Y b) - b) - (X t (Y a) - a)| ≤ c.B * (C * (e + Real.sqrt (e * (b - a)))) := by
  have hcB := hc.one_le_B
  have hv := velConst_nonneg
  have hS := hF.state_meas (t := t) hYm
  have hdm : Measurable fun x : ℝ => dens (fun v => g (x, v)) := by
    have h : StronglyMeasurable (fun q : ℝ × Vec3 => g q) := hg.stronglyMeasurable
    exact h.integral_prod_right.measurable
  have h1 := sf_comp (a := a) (b := b) (M := c.B + W * velConst) hab (by positivity)
    (G := fun s y => X t y - s) (Gs := fun _ _ => -1) (Gy := fun _ y => F.τ t y) (Y := Y)
    (k := fun x => dens (fun v => g (x, v)))
    (fun s _ y => (hF.X_y t ht y).sub_const s)
    (fun s _ y => ((hasDerivAt_id s).const_sub (X t y)).hasDerivWithinAt)
    (by
      refine Continuous.continuousOn ?_
      have hτc : Continuous (F.τ t) := continuous_iff_continuousAt.2 fun y =>
        ((hF.ref₀.smooth_τ t ht y).continuousAt).comp (f := fun y : ℝ => (t, y)) (by fun_prop)
      exact hτc.comp continuous_snd)
    (fun s _ y => by
      obtain ⟨g1, g2⟩ := hF.ref₀.box_τ t ht y
      rw [abs_of_nonneg (hc.m_pos.le.trans g1)]
      nlinarith [mul_nonneg hW hv])
    (fun s _ y => by rw [abs_neg, abs_one]; nlinarith [mul_nonneg hW hv])
    hdm.aestronglyMeasurable
    (by
      refine ae_restrict_of_ae ?_
      filter_upwards [slice_moments hp hW hg hgW] with x hx
      linarith [hx.2.2.1])
    (fun s _ => hY a s)
  have h2 : (∫⁻ s in Icc a b, ENNReal.ofReal |(-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v))|) ≤
      ENNReal.ofReal c.B * ∫⁻ s in Icc a b, ENNReal.ofReal |dens (fun v => g (s, v)) - (F.state t (Y s)).ρ| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    obtain ⟨g1, g2⟩ := hF.ref₀.box_τ t ht (Y s)
    have g3 : 0 < F.τ t (Y s) := hc.m_pos.trans_le g1
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g4 : (-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v)) =
        F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.state t (Y s)).ρ) := by
      change _ = F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.τ t (Y s))⁻¹)
      rw [mul_sub, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_mul, abs_of_pos g3]
    exact mul_le_mul_of_nonneg_right g2 (abs_nonneg _)
  have h3 := dens_diff_integral (box_m_pos hc) (box_B_ge hc) hYB hp hW hS (fun x => hF.box ht _) hg hg0 hgW he hent hab
  have h4 := (h1.trans h2).trans (mul_le_mul_right h3 (ENNReal.ofReal c.B))
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

/-- The displacement changes little in time, at some point near the origin. -/
theorem disp_time {c : RefConst} (hc : c.Good) {C p e : ℝ} (hC : 0 ≤ C)
    (hYB : YoungBound (min c.m c.B⁻¹) (max c.B c.m⁻¹) C) (hp : 6 < p)
    {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {t₁ T' x₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hf : IsSolution 1 p t₁ (Icc t₁ T') f f₀) (hy : IsMassCoord t₁ x₀ (Icc t₁ T') f y) (hym : Measurable (Function.uncurry y))
    (ht₁ : t₀ ≤ t₁) (hT' : T' ≤ (1 + T) * t₀) (he : 0 < e)
    (hent : ∀ t ∈ Icc t₁ T', relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal e) {t : ℝ} (ht : t ∈ Icc t₁ T') :
    ∃ x' ∈ Icc 0 t₀, |X t (y t x') - X t₁ (y t₁ x')| ≤ c.B * C * T * (e + Real.sqrt (e * t₀)) := by
  have hm := box_m_pos hc
  have hB := box_B_ge hc
  have hcB := hc.one_le_B
  have hv := velConst_nonneg
  have hT := hF.T_pos
  have ht0 : 0 < t₀ := by have := hF.t₀_ge; linarith
  have hIcc : ∀ s ∈ Icc t₁ t, s ∈ Icc t₀ ((1 + T) * t₀) := fun s hs => ⟨ht₁.trans hs.1, (hs.2.trans ht.2).trans hT'⟩
  have hIcc' : ∀ s ∈ Icc t₁ t, s ∈ Icc t₁ T' := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨ht.1.trans ht.2, le_rfl⟩
  set W := max W₀ 0 with hW
  have hW0 : 0 ≤ W := le_max_right _ _
  have hfW : ∀ s ∈ Icc t₁ t, phaseNorm p (f s) ≤ ENNReal.ofReal W := fun s hs =>
    (hW₀ s (hIcc' s hs)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfm : ∀ s, Measurable (f s) := fun s => hf.meas.comp measurable_prodMk_left
  have hym' : ∀ s, Measurable (y s) := fun s => hym.comp measurable_prodMk_left
  have hmf := measurable_massFlux hf.meas
  -- the distance of the velocity distributions
  let D : ℝ → ℝ → ℝ≥0∞ := fun s x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f s (x, v) - (F.state s (y s x)).gas v|)
  have hyp : Measurable fun q : ℝ × ℝ => (q.1, y q.1 q.2) := measurable_fst.prodMk hym
  have hgasm : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).ρ :=
      ((hF.meas_τ.comp hyp).inv).comp measurable_fst
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).u :=
      (hF.meas_u.comp hyp).comp measurable_fst
    have h3 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).θ :=
      (hF.meas_θ.comp hyp).comp measurable_fst
    have h5 : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖q.2 - (F.state q.1.1 (y q.1.1 q.1.2)).u • e1‖ ^ 2 :=
      ((measurable_snd.sub (h2.smul_const e1)).norm).pow_const 2
    unfold State.gas maxwellian
    exact (h1.mul ((h3.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
      (Real.measurable_exp.comp (h5.neg.div (h3.const_mul 2)))
  have hDm : Measurable (Function.uncurry D) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 =>
        ENNReal.ofReal (ang q.2 ^ 2 * |f q.1.1 (q.1.2, q.2) - (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2|) := by
      refine Measurable.ennreal_ofReal ?_
      refine ((measurable_ang.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp ?_)
      exact (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).sub hgasm
    exact h1.lintegral_prod_right'
  have hDs : ∀ s ∈ Icc t₁ t, (∫⁻ x in Icc 0 t₀, D s x) ≤ ENNReal.ofReal (C * (e + Real.sqrt (e * t₀))) := by
    intro s hs
    have h1 := hYB (fun x => F.state s (y s x)) (f s) (hF.state_meas (hym' s)) (fun x => hF.box (hIcc s hs) _) (hfm s)
      (hf.nonneg s (hIcc' s hs)) e he (hent s (hIcc' s hs)) 0 t₀ ht0.le
    rwa [sub_zero] at h1
  -- the change along the time at almost every point
  have hbd : ∀ᵐ x : ℝ, ∀ᵐ s ∂(volume.restrict (Icc t₁ t)), Integrable (fun v => f s (x, v)) ∧
      Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧ |massFlux (fun v => f s (x, v))| ≤ W * velConst := by
    have hset : MeasurableSet {q : ℝ × ℝ | Integrable (fun v => f q.1 (q.2, v)) ∧
        Integrable (fun v : Vec3 => v 0 * f q.1 (q.2, v)) ∧ |massFlux (fun v => f q.1 (q.2, v))| ≤ W * velConst} := by
      have a1 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) :=
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).stronglyMeasurable
      have a2 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => q.2 0 * f q.1.1 (q.1.2, q.2)) :=
        ((by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0).mul a1.measurable).stronglyMeasurable
      exact (measurableSet_integrable a1).inter ((measurableSet_integrable a2).inter
        (measurableSet_le (continuous_abs.measurable.comp hmf) measurable_const))
    refine (Measure.ae_ae_comm (μ := volume.restrict (Icc t₁ t)) (ν := (volume : Measure ℝ)) (p := fun s x =>
      Integrable (fun v => f s (x, v)) ∧ Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧
        |massFlux (fun v => f s (x, v))| ≤ W * velConst) hset).1 ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs => ?_
    filter_upwards [slice_moments hp hW0 (hfm s) (hfW s hs)] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hae : ∀ᵐ x : ℝ, ENNReal.ofReal |X t (y t x) - X t₁ (y t₁ x)| ≤ ENNReal.ofReal c.B * ∫⁻ s in Icc t₁ t, D s x := by
    filter_upwards [hbd, hy.time] with x hx hxt
    have h1 := sf_comp (a := t₁) (b := t) (M := c.B + W * velConst) ht.1 (by positivity)
      (G := X) (Gs := F.u) (Gy := F.τ) (Y := fun s => y s x) (k := fun s => -massFlux (fun v => f s (x, v)))
      (fun s hs => hF.X_y s (hIcc s hs))
      (fun s hs y' => (hF.X_t s (hIcc s hs) y').mono hIcc)
      (fun q hq => (hF.ref₀.smooth_τ q.1 (hIcc _ hq.1) q.2).continuousAt.continuousWithinAt)
      (fun s hs y' => by
        obtain ⟨g1, g2⟩ := hF.ref₀.box_τ s (hIcc s hs) y'
        rw [abs_of_nonneg (hc.m_pos.le.trans g1)]
        nlinarith [mul_nonneg hW0 hv])
      (fun s hs y' => by
        have := hF.ref₀.box_u s (hIcc s hs) y'
        nlinarith [mul_nonneg hW0 hv])
      ((hmf.comp (measurable_id.prodMk measurable_const)).neg.aestronglyMeasurable)
      (by
        filter_upwards [hx] with s hs
        rw [abs_neg]
        linarith [hs.2.2])
      (fun s hs => by
        rw [hxt s (hIcc' s hs), intervalIntegral.integral_neg])
    refine h1.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hx, ae_restrict_mem measurableSet_Icc] with s hs hsI
    obtain ⟨g1, g2⟩ := hF.ref₀.box_τ s (hIcc s hsI) (y s x)
    have g3 : 0 < F.τ s (y s x) := hc.m_pos.trans_le g1
    have g4 : F.u s (y s x) + F.τ s (y s x) * -massFlux (fun v => f s (x, v)) =
        -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.state s (y s x)).ρ * (F.state s (y s x)).u)) := by
      change _ = -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.τ s (y s x))⁻¹ * F.u s (y s x)))
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_neg, abs_mul, abs_of_pos g3, ENNReal.ofReal_mul g3.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal g2)
      (moment_diff hm hB (hF.box (hIcc s hsI) _) hs.1 hs.2.1).2
  -- the mean over the points in `[0, t₀]`
  set N := C * (e + Real.sqrt (e * t₀)) with hN
  have hN0 : 0 ≤ N := by positivity
  have hint : (∫⁻ x in Icc 0 t₀, ENNReal.ofReal |X t (y t x) - X t₁ (y t₁ x)|) ≤ ENNReal.ofReal (c.B * N * (T * t₀)) := by
    calc _ ≤ ∫⁻ x in Icc 0 t₀, ENNReal.ofReal c.B * ∫⁻ s in Icc t₁ t, D s x := lintegral_mono_ae (ae_restrict_of_ae hae)
      _ = ENNReal.ofReal c.B * ∫⁻ x in Icc 0 t₀, ∫⁻ s in Icc t₁ t, D s x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal c.B * ∫⁻ s in Icc t₁ t, ∫⁻ x in Icc 0 t₀, D s x := by
          congr 1
          have hsw : Measurable (Function.uncurry fun x s => D s x) := hDm.comp measurable_swap
          exact lintegral_lintegral_swap (f := fun x s => D s x) hsw.aemeasurable
      _ ≤ ENNReal.ofReal c.B * ∫⁻ _s in Icc t₁ t, ENNReal.ofReal N := by
          gcongr ENNReal.ofReal c.B * ?_
          exact setLIntegral_mono' measurableSet_Icc hDs
      _ = ENNReal.ofReal (c.B * N * (t - t₁)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have h1 := (hIcc t ⟨ht.1, le_rfl⟩).2
          linarith
  have hcont : Measurable fun x => ENNReal.ofReal |X t (y t x) - X t₁ (y t₁ x)| := by
    refine Measurable.ennreal_ofReal (continuous_abs.measurable.comp ?_)
    exact ((hF.X_continuous (hIcc t ⟨ht.1, le_rfl⟩)).measurable.comp (hym' t)).sub
      ((hF.X_continuous (hIcc t₁ ⟨le_rfl, ht.1⟩)).measurable.comp (hym' t₁))
  obtain ⟨x', hx', hle⟩ := exists_le_setLAverage (μ := volume) (s := Icc 0 t₀) (by simp [ht0]) (by simp)
    hcont.aemeasurable
  refine ⟨x', hx', ?_⟩
  rw [setLAverage_eq, Real.volume_Icc, sub_zero] at hle
  have h1 : ENNReal.ofReal |X t (y t x') - X t₁ (y t₁ x')| ≤ ENNReal.ofReal (c.B * N * T) := by
    refine hle.trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine hint.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1.trans (le_of_eq (by rw [hN]; ring))

/-- As long as the entropy relative to the reference is at most `e`, the displacement stays bounded as at the beginning. -/
theorem disp_bound {c : RefConst} (hc : c.Good) {p T L K C₁ : ℝ} (hp : 6 < p) (hT : 0 < T) (hC₁ : 1 ≤ C₁) :
    ∃ C ≥ (1 : ℝ), ∀ (t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ), FlowFrame c T L K t₀ U F A r X →
      ∀ (t₁ T' x₀ e : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), t₀ ≤ t₁ → t₁ ≤ T' → T' ≤ (1 + T) * t₀ →
        IsSolution 1 p t₁ (Icc t₁ T') f f₀ → IsMassCoord t₁ x₀ (Icc t₁ T') f y → Measurable (Function.uncurry y) → 0 < e →
        (∀ t ∈ Icc t₁ T', relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal e) →
        (∀ x, |X t₁ (y t₁ x) - x| ≤ C₁ * dispBound e t₀ x) →
          ∀ t ∈ Icc t₁ T', ∀ x, |X t (y t x) - x| ≤ C * dispBound e t₀ x := by
  have hm := box_m_pos hc
  have hB := box_B_ge hc
  have hcB := hc.one_le_B
  obtain ⟨Cy, hCy, hYB⟩ : ∃ C ≥ (1 : ℝ), YoungBound (min c.m c.B⁻¹) (max c.B c.m⁻¹) C := young_interval hm hB
  refine ⟨c.B * Cy * (1 + T) + 2 * C₁, by nlinarith [one_le_mul_of_one_le_of_one_le hcB hCy], ?_⟩
  intro t₀ U F A r X hF t₁ T' x₀ e f f₀ y ht₁ hT₁ hT' hf hy hym he hent hZ₁ t ht x
  have ht0 : 0 < t₀ := by have := hF.t₀_ge; linarith
  obtain ⟨x', hx', hstep⟩ := disp_time hc (zero_le_one.trans hCy) hYB hp hF hf hy hym ht₁ hT' he hent ht
  obtain ⟨W, hW⟩ := hf.bounded T' ⟨hT₁, le_rfl⟩
  have hW' : phaseNorm p (f t) ≤ ENNReal.ofReal (max W 0) := (hW t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have htI : t ∈ Icc t₀ ((1 + T) * t₀) := ⟨ht₁.trans ht.1, ht.2.trans hT'⟩
  have hfm : Measurable (f t) := hf.meas.comp measurable_prodMk_left
  have hyt : Measurable (y t) := hym.comp measurable_prodMk_left
  have hsp : ∀ a b : ℝ, a ≤ b → |(X t (y t b) - b) - (X t (y t a) - a)| ≤ c.B * (Cy * (e + Real.sqrt (e * (b - a)))) :=
    fun a b hab => disp_space hc (zero_le_one.trans hCy) hYB hp (le_max_right _ _) hF htI hfm (hf.nonneg t ht) hW' hyt
      (hy.space t ht) he (hent t ht) hab
  have hx'a : |x'| ≤ t₀ := abs_le.2 ⟨by linarith [hx'.1], hx'.2⟩
  have h1 : |(X t (y t x) - x) - (X t (y t x') - x')| ≤ c.B * (Cy * dispBound e t₀ x) := by
    have h2 : |x - x'| ≤ t₀ + |x| := (abs_sub _ _).trans (by linarith)
    have h3 : ∀ d : ℝ, d ≤ t₀ + |x| → c.B * (Cy * (e + Real.sqrt (e * d))) ≤ c.B * (Cy * dispBound e t₀ x) := by
      intro d hd
      unfold dispBound
      gcongr
    rcases le_total x' x with h | h
    · refine (hsp x' x h).trans (h3 _ ?_)
      rwa [abs_of_nonneg (by linarith)] at h2
    · rw [abs_sub_comm]
      refine (hsp x x' h).trans (h3 _ ?_)
      rwa [abs_of_nonpos (by linarith), neg_sub] at h2
  have h4 : dispBound e t₀ x' ≤ 2 * dispBound e t₀ x := by
    have h5 := sqrt_scale he.le one_le_two (by positivity : 0 ≤ t₀ + |x|)
      (by have := abs_nonneg x; linarith : t₀ + |x'| ≤ 2 * (t₀ + |x|))
    unfold dispBound
    linarith
  have h6 : e + Real.sqrt (e * t₀) ≤ dispBound e t₀ x := by
    unfold dispBound
    gcongr
    linarith [abs_nonneg x]
  have h7 : |X t (y t x') - X t₁ (y t₁ x')| ≤ c.B * Cy * T * dispBound e t₀ x :=
    hstep.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  have h8 := (hZ₁ x').trans (mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hC₁))
  have h9 : X t (y t x) - x = ((X t (y t x) - x) - (X t (y t x') - x')) + (X t (y t x') - X t₁ (y t₁ x')) +
      (X t₁ (y t₁ x') - x') := by ring
  rw [h9]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ c.B * (Cy * dispBound e t₀ x) + c.B * Cy * T * dispBound e t₀ x + C₁ * (2 * dispBound e t₀ x) :=
        add_le_add (add_le_add h1 h7) h8
    _ = _ := by ring

/-- The entropy relative to the flow. -/
theorem flow_entropy {c : RefConst} (hc : c.Good) (T : ℝ) {L K C₁ E : ℝ} (hC₁ : 1 ≤ C₁) (hE : 0 ≤ E) :
    ∃ C ≥ (1 : ℝ), ∀ (t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ), FlowFrame c T L K t₀ U F A r X →
      ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ (g : Phase → ℝ) (Y : ℝ → ℝ) (e : ℝ), Measurable g → (∀ z, 0 ≤ g z) → Measurable Y →
        0 < e → e ≤ E → (∀ x, |X t (Y x) - x| ≤ C₁ * dispBound e t₀ x) →
        relEnt g (fun z => (F.state t (Y z.1)).gas z.2) ≤ ENNReal.ofReal e →
          relEnt g (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal (C * e) := by
  obtain ⟨Cr, hCr, hRE⟩ := relEnt_change (box_m_pos hc) (box_B_ge hc)
  obtain ⟨Cd, hCd, hdist⟩ := dist_of_disp hc T (L := L) (K := K) hC₁ hE
  refine ⟨Cr + Cr * Cd, by nlinarith, ?_⟩
  intro t₀ U F A r X hF t ht g Y e hg hg0 hYm he heE hdisp hent
  have h1 := hRE (fun x => F.state t (Y x)) (fun x => U (t / t₀ - 1) (x / t₀)) g (hF.state_meas hYm) (flow_meas hF ht)
    (fun x => hF.box ht _) (hF.flow_box ht) hg hg0 e (Cd * e) he.le (by positivity) hent
    (hdist t₀ U F A r X hF t ht Y e he heE hdisp).2
  exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith))

end SFlow

end GasFollowsEuler
