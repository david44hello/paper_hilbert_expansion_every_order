-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GasInterval

public import GasFollowsEuler.Steps.StripAuxC

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `N(𝓢) = ∫_𝓢 ∫ |v - w| f f_*` for the strip `𝓢 = {s ≤ q ≤ t, 0 < x - a - b (q - t₀) < 2ℓ}`. -/
noncomputable def stripColl (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Icc s t, ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), ∫⁻ v : Vec3, ∫⁻ w : Vec3,
    ENNReal.ofReal (‖v - w‖ * (f q (x, v) * f q (x, w)))

/-- `K(𝓢) = ∫_𝓢 ∫ |v - w| |f'f'_* - f f_*|`. -/
noncomputable def stripImbalance (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Icc s t, ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * |f q (x, vPost v w σ.1) * f q (x, wPost v w σ.1) - f q (x, v) * f q (x, w)|) ∂sphereProb

/-! ### The setting for a solution -/

open StripTools

private theorem tail_measurable (B lam : ℝ) : Measurable (tailGauss B lam) := by unfold tailGauss; fun_prop

private theorem tail_nonneg (B lam : ℝ) (v : Vec3) : 0 ≤ tailGauss B lam v := by unfold tailGauss; positivity

private theorem tail_cons (B lam : ℝ) (v w : Vec3) (σ : Sphere2) :
    tailGauss B lam (vPost v w σ.1) * tailGauss B lam (wPost v w σ.1) = tailGauss B lam v * tailGauss B lam w := by
  have h := norm_sq_vPost_add_wPost v w σ
  unfold tailGauss
  simp only [← Real.exp_add]
  congr 1
  have h2 : ‖vPost v w σ.1‖ ^ 2 / (8 * B) + ‖wPost v w σ.1‖ ^ 2 / (8 * B) = ‖v‖ ^ 2 / (8 * B) + ‖w‖ ^ 2 / (8 * B) := by
    rw [← add_div, ← add_div, h]
  linarith

private theorem tail_moment {B : ℝ} (hB : 1 ≤ B) (lam : ℝ) : gM (tailGauss B lam) ≠ ⊤ := by
  set a : ℝ := 1 / (8 * B) with ha
  have ha0 : 0 < a := by positivity
  have h1 : ∀ v : Vec3, ang v * (2 * tailGauss B lam v) ≤ 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) := by
    intro v
    have h2 : ang v ≤ 1 + ‖v‖ ^ 2 := by
      have h3 := ang_sq v
      have h4 := one_le_ang v
      nlinarith
    have h5 : 1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2) := by
      have h6 := Real.add_one_le_exp (a / 2 * ‖v‖ ^ 2)
      calc 1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) := by
            have h7 : (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) = 1 + ‖v‖ ^ 2 + (a / 2 * ‖v‖ ^ 2 + 2 / a) := by
              field_simp; ring
            rw [h7]; have : 0 ≤ a / 2 * ‖v‖ ^ 2 + 2 / a := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : tailGauss B lam v = Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by
      unfold tailGauss
      rw [← Real.exp_add (-(a / 2) * ‖v‖ ^ 2)]; congr 2; rw [ha]; ring
    have h9 : Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [h8]
    calc ang v * (2 * (Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)))) ≤
        ((1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2)) *
          (2 * (Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_right (h2.trans h5) (by positivity)
      _ = 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) *
          (Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by ring
      _ = _ := by rw [h9, mul_one]
  have hint : Integrable (fun v : Vec3 => 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < a / 2)).const_mul _
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ v : Vec3, 2 * Real.exp lam * (1 + 2 / a) *
    Real.exp (-(a / 2) * ‖v‖ ^ 2))) ENNReal.ofReal_ne_top ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun v => by positivity)]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (h1 v)

/-- For every solution with the hypotheses on the entropy the constants of the setting are the same. -/
private theorem ctx_exists {p m B H₁ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ g : Vec3 → ℝ, ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State),
      κ ≤ 1 → t₀ ≤ T → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
        Ctx g C H₁ p t₀ T f f₀ := by
  obtain ⟨ℓ, -, C, hC, hgas⟩ := gas_in_interval hm hB hH
  refine ⟨C, hC, tailGauss B C, fun κ t₀ T f f₀ S hκ hT hsol hent => ?_⟩
  refine ⟨tail_measurable B C, tail_nonneg B C, tail_cons B C, tail_moment hB C, hp, hT, hsol, hC, hH, ?_, ?_⟩
  · intro r hr
    have hfm : Measurable (f r) := hsol.meas.comp measurable_prodMk_left
    have h1 := (hgas (f r) (S r) hfm (hsol.nonneg r hr) (hent.meas.comp measurable_prodMk_left) (hent.box r hr)
      (hent.ent r hr)).2.2 C le_rfl
    refine le_trans ?_ h1
    have hang : Measurable ang := measurable_ang
    have hgm := tail_measurable B C
    have hm2 : Measurable fun z : Phase => ENNReal.ofReal ((C + ‖z.2‖ ^ 2) * max (f r z - tailGauss B C z.2) 0) := by
      fun_prop
    rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
    refine lintegral_mono fun x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
    rw [ang_sq]; linarith
  · intro s t hs hst htT
    refine (hent.prod s t hs hst htT).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith

/-! ### Integrals over a strip -/

/-- The integral over the strip. -/
private noncomputable def overStrip (ℓ t₀ s t a b : ℝ) (Φ : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q in Icc s t, ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x)

private theorem strip_measurable (ℓ t₀ a b : ℝ) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun q : ℝ => ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc (a + b * (q.1 - t₀)) (a + b * (q.1 - t₀) + 2 * ℓ)} :=
    (measurableSet_le (by fun_prop : Measurable fun q : ℝ × ℝ => a + b * (q.1 - t₀)) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop : Measurable fun q : ℝ × ℝ => a + b * (q.1 - t₀) + 2 * ℓ))
  have h1 := (hΦ.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have h2 : (fun q : ℝ => ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x)) = fun q : ℝ =>
      ∫⁻ x, {q : ℝ × ℝ | q.2 ∈ Icc (a + b * (q.1 - t₀)) (a + b * (q.1 - t₀) + 2 * ℓ)}.indicator Φ (q, x) := by
    ext q
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  rw [h2]; exact h1

private theorem overStrip_lin (ℓ t₀ s t a b : ℝ) {Φ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ≥0∞} {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤)
    (h₁ : Measurable Ψ₁) (h : ∀ q, q.1 ∈ Icc s t → Φ q ≤ α * Ψ₁ q + β * Ψ₂ q) :
    overStrip ℓ t₀ s t a b Φ ≤ α * overStrip ℓ t₀ s t a b Ψ₁ + β * overStrip ℓ t₀ s t a b Ψ₂ := by
  unfold overStrip
  calc _ ≤ ∫⁻ q in Icc s t, (α * (∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Ψ₁ (q, x)) +
        β * ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Ψ₂ (q, x)) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun q hq => ?_)
        beta_reduce
        rw [← lintegral_const_mul' _ _ hα, ← lintegral_const_mul' _ _ hβ,
          ← lintegral_add_left (f := fun x => α * Ψ₁ (q, x)) (by fun_prop)]
        exact lintegral_mono fun x => h (q, x) hq
    _ = _ := by
        rw [lintegral_add_left ((strip_measurable ℓ t₀ a b h₁).const_mul α), lintegral_const_mul' _ _ hα,
          lintegral_const_mul' _ _ hβ]

private theorem overStrip_le (ℓ t₀ s t a b : ℝ) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    overStrip ℓ t₀ s t a b Φ ≤ ∫⁻ q, Φ q ∂(slab s t) := by
  rw [slab_eq hΦ]
  exact lintegral_mono fun q => setLIntegral_le_lintegral _ _

private theorem overStrip_const (ℓ t₀ s t a b : ℝ) (hℓ : 0 ≤ ℓ) (k : ℝ≥0∞) :
    overStrip ℓ t₀ s t a b (fun _ => k) = k * ENNReal.ofReal (2 * ℓ * (t - s)) := by
  unfold overStrip
  simp only [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- The parts with a Gaussian factor contribute at most a constant times the length of the time interval. -/
private theorem overStrip_split {g : Vec3 → ℝ} {C H₁ p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (c : Ctx g C H₁ p t₀ T f f₀) {ℓ s t : ℝ} (hℓ : 1 ≤ ℓ) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) (a b : ℝ)
    {Φ Ψ : ℝ × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ)
    (h : ∀ q, q.1 ∈ Icc s t → Φ q ≤ Ψ q + 4 * (exMass g (sl f q) * gM g) + 2 * gM g ^ 2) :
    overStrip ℓ t₀ s t a b Φ ≤ (∫⁻ q, Ψ q ∂(slab s t)) +
      ENNReal.ofReal ((4 * C * (gM g).toReal + 4 * (gM g).toReal ^ 2 * ℓ) * (t - s)) := by
  have hC := c.hC
  have hδ : 0 ≤ t - s := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hG4 : 4 * gM g ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) c.gfin
  have hG2 : 2 * gM g ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top c.gfin)
  have m1 : Measurable fun q => exMass g (sl f q) := meas_exMass c.hg c.slices'
  have h1 := overStrip_lin ℓ t₀ s t a b (Φ := Φ) (Ψ₁ := Ψ)
    (Ψ₂ := fun q => 4 * gM g * exMass g (sl f q) + 2 * gM g ^ 2 * 1) ENNReal.one_ne_top ENNReal.one_ne_top hΨ
    (fun q hq => (h q hq).trans (le_of_eq (by ring)))
  have h2 := overStrip_lin ℓ t₀ s t a b (Φ := fun q => 4 * gM g * exMass g (sl f q) + 2 * gM g ^ 2 * 1)
    (Ψ₁ := fun q => exMass g (sl f q)) (Ψ₂ := fun _ => 1) hG4 hG2 m1 (fun q _ => le_rfl)
  rw [overStrip_const ℓ t₀ s t a b hℓ0, one_mul] at h2
  rw [one_mul, one_mul] at h1
  have h3 := (overStrip_le ℓ t₀ s t a b m1).trans (c.exMass_slab hs hst htT)
  refine h1.trans (add_le_add (overStrip_le ℓ t₀ s t a b hΨ) (h2.trans ?_))
  set Γ := (gM g).toReal with hΓ
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  have hGΓ : gM g = ENNReal.ofReal Γ := (ENNReal.ofReal_toReal c.gfin).symm
  calc _ ≤ 4 * gM g * ENNReal.ofReal (C * (t - s)) + 2 * gM g ^ 2 * ENNReal.ofReal (2 * ℓ * (t - s)) := by gcongr
    _ = ENNReal.ofReal (4 * Γ * (C * (t - s))) + ENNReal.ofReal (2 * Γ ^ 2 * (2 * ℓ * (t - s))) := by
        rw [hGΓ, ENNReal.ofReal_mul (p := 4 * Γ) (by positivity), ENNReal.ofReal_mul (p := 4) (by norm_num),
          ENNReal.ofReal_mul (p := 2 * Γ ^ 2) (by positivity), ENNReal.ofReal_mul (p := 2) (q := Γ ^ 2) (by norm_num),
          ENNReal.ofReal_pow hΓ0, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem opt {S N D : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (h : ∀ lam > 0, S ≤ lam / 2 * N + 2 / lam * D) :
    S ≤ 2 * Real.sqrt (N * D) := by
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hS
    push Not at hS
    have h1 := h (S / N) (by positivity)
    rw [← h0, mul_zero, add_zero] at h1
    have h2 : S / N / 2 * N = S / 2 := by field_simp
    linarith
  · have hr : 0 < Real.sqrt (N * D) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (N * D) ^ 2 = N * D := Real.sq_sqrt (by positivity)
    have h1 := h (2 * Real.sqrt (N * D) / N) (by positivity)
    have h2 : 2 * Real.sqrt (N * D) / N / 2 * N = Real.sqrt (N * D) := by field_simp
    have h3 : 2 / (2 * Real.sqrt (N * D) / N) * D = Real.sqrt (N * D) := by
      field_simp; linarith
    linarith

private theorem stripColl_eq (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) :
    stripColl ℓ t₀ f s t a b = overStrip ℓ t₀ s t a b (fun q => collN (sl f q)) := rfl

private theorem stripImbalance_eq (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) :
    stripImbalance ℓ t₀ f s t a b = overStrip ℓ t₀ s t a b (fun q => imb (sl f q)) := rfl

/-- **Collisions in a strip.** The constant depends only on `p`, the box, `H₁` and `ℓ`, and not on a bound for
the norm of the solution. -/
theorem strip_bounds {p m B H₁ ℓ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) (hℓ : 1 ≤ ℓ) :
    ∃ C ≥ (1 : ℝ), ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), 0 < κ → κ ≤ 1 → t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
        ∀ s t a b, t₀ ≤ s → s ≤ t → t ≤ T →
          stripColl ℓ t₀ f s t a b ≤ ENNReal.ofReal (C * (1 + (t - s))) ∧
          stripImbalance ℓ t₀ f s t a b ≤
            ENNReal.ofReal C * (ENNReal.ofReal (1 + (t - s)) * totalProd f s t) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, g, hctx⟩ := ctx_exists hp hm hB hH
  set Γ := (gM g).toReal with hΓ
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  set CK := 2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H₁ with hCK
  set CA := (2 + 4 * C) * CK + 2 * C ^ 2 + 16 * C * Γ with hCA
  set C₁ := CA + (4 * C * Γ + 4 * Γ ^ 2 * ℓ) with hC₁
  have hC0 : 0 ≤ C := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hCK0 : 0 ≤ CK := by positivity
  have hG0 : 0 ≤ 4 * C * Γ + 4 * Γ ^ 2 * ℓ := by positivity
  have hCA1 : 1 ≤ CA := by
    have h1 : 0 ≤ (2 + 4 * C) * CK := by positivity
    have h2 : 0 ≤ 16 * C * Γ := by positivity
    nlinarith
  have hC₁1 : 1 ≤ C₁ := by linarith
  refine ⟨C₁ + 2 * Real.sqrt C₁, by linarith [Real.sqrt_nonneg C₁],
    fun κ t₀ T f f₀ S _ hκ hT hsol hent s t a b hs hst htT => ?_⟩
  have c := hctx κ t₀ T f f₀ S hκ hT hsol hent
  have hδ : 0 ≤ t - s := by linarith
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hN : stripColl ℓ t₀ f s t a b ≤ ENNReal.ofReal (C₁ * (1 + (t - s))) := by
    rw [stripColl_eq]
    refine (overStrip_split c hℓ hs hst htT a b (Ψ := fun q => collN (pos g (sl f q)))
      (meas_collN (meas_pos c.hg c.slices')) (fun q hq => collN_le c.hg (c.slice_meas q.1 q.2) c.hg0
        (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _))).trans ?_
    refine (add_le_add (c.global hs hst htT hCK hCA).2 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC₁]; nlinarith
  refine ⟨hN.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have := Real.sqrt_nonneg C₁
    nlinarith
  have hDle := c.prod s t hs hst htT
  have hDf : totalProd f s t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDle
  set D := (totalProd f s t).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDe : totalProd f s t = ENNReal.ofReal D := (ENNReal.ofReal_toReal hDf).symm
  have hI : ∀ lam > (0 : ℝ), stripImbalance ℓ t₀ f s t a b ≤ ENNReal.ofReal (lam / 2 * (C₁ * (1 + (t - s))) + 2 / lam * D) := by
    intro lam hlam
    rw [stripImbalance_eq]
    refine (overStrip_lin ℓ t₀ s t a b (Ψ₁ := fun q => collN (sl f q)) (Ψ₂ := fun q => entProd (sl f q))
      (α := ENNReal.ofReal (lam / 2)) (β := ENNReal.ofReal (2 / lam)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (meas_collN c.slices') (fun q hq => imb_le (c.slice_meas q.1 q.2)
        (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _) hlam)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := lam / 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 / lam) (by positivity), ← hDe]
    have h1 := (overStrip_le ℓ t₀ s t a b (meas_entProd c.slices')).trans (c.entProd_slab s t).le
    exact add_le_add (mul_le_mul_right hN _) (mul_le_mul_right h1 _)
  have hIf : stripImbalance ℓ t₀ f s t a b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hI 1 one_pos)
  have hopt := opt (S := (stripImbalance ℓ t₀ f s t a b).toReal) (N := C₁ * (1 + (t - s))) (D := D) (by positivity) hD0
    (fun lam hlam => ENNReal.toReal_le_of_le_ofReal (by positivity) (hI lam hlam))
  rw [hDe, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hIf]
  refine ENNReal.ofReal_le_ofReal (hopt.trans ?_)
  rw [mul_assoc, Real.sqrt_mul (by positivity)]
  have h1 := Real.sqrt_nonneg ((1 + (t - s)) * D)
  have h2 := Real.sqrt_nonneg C₁
  nlinarith

/-- In short time intervals there are few collisions. -/
theorem strip_short {p m B H₁ ℓ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) (hℓ : 1 ≤ ℓ) :
    ∀ ϑ > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State),
      0 < κ → κ ≤ 1 → t₀ ≤ T → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
        ∀ s t a b, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + δ → stripColl ℓ t₀ f s t a b ≤ ENNReal.ofReal ϑ := by
  intro ϑ hϑ
  obtain ⟨C, hC, g, hctx⟩ := ctx_exists hp hm hB hH
  set Γ := (gM g).toReal with hΓ
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  set CK := 2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H₁ with hCK
  have hC0 : 0 ≤ C := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hCK0 : 0 ≤ CK := by positivity
  -- the constant in the comparison of the products before and after a collision
  set A := Real.exp (64 * H₁ / ϑ + 1) with hA
  have hA2 : 2 ≤ A := by
    have h1 := Real.add_one_le_exp (64 * H₁ / ϑ + 1)
    have h2 : 0 ≤ 64 * H₁ / ϑ := by positivity
    linarith
  have hlogA : Real.log A = 64 * H₁ / ϑ + 1 := Real.log_exp _
  have hA0 : 0 < A := by linarith
  have hlast : 16 / Real.log A * (2 * H₁) ≤ ϑ / 2 := by
    rw [hlogA, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : ϑ / 2 * (64 * H₁ / ϑ + 1) = 32 * H₁ + ϑ / 2 := by field_simp; ring
    rw [h1]; linarith
  -- the mass in short intervals
  set κ₁ := ϑ / (16 * A * (C + 4 * CK)) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  obtain ⟨R₁, -, κs, hκs, hsmall⟩ := small_masses hm hB hH hℓ κ₁ hκ₁0
  have hκs0 := hκs.1
  set G := 4 * C * Γ + 4 * Γ ^ 2 * ℓ with hG
  have hG0 : 0 ≤ G := by positivity
  set δ₀ := min (1 / 2) (ϑ / (16 * A * (4 * C ^ 2 / κs + G + 1))) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨δ₀, ⟨hδ₀0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
    fun κ t₀ T f f₀ S _ hκ hT hsol hent s t a b hs hst htT hδt => ?_⟩
  have c := hctx κ t₀ T f f₀ S hκ hT hsol hent
  have hδ : 0 ≤ t - s := by linarith
  have hδ1 : t - s ≤ 1 := by
    have := min_le_left (1 / 2) (ϑ / (16 * A * (4 * C ^ 2 / κs + G + 1)))
    linarith
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hball : ∀ r ∈ Icc s t, ∀ x : ℝ, ∫⁻ y : Phase, {y : Phase | 2 / κs * |x - y.1| ≤ 1}.indicator
      (fun y => ENNReal.ofReal (top g f r y)) y ≤ ENNReal.ofReal κ₁ := by
    intro r hr x
    have hr' := hmem r hr
    have h1 := (hsmall (f r) (S r) (hsol.meas.comp measurable_prodMk_left) (hsol.nonneg r hr')
      (hent.meas.comp measurable_prodMk_left) (hent.box r hr') (hent.ent r hr')).2 (x - κs / 2)
    refine le_trans ?_ h1
    rw [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
    refine lintegral_mono fun y => ?_
    by_cases h : 2 / κs * |x - y.1| ≤ 1
    · have h2 : |x - y.1| ≤ κs / 2 := by
        rw [div_mul_eq_mul_div, div_le_one hκs0] at h; linarith
      obtain ⟨h3, h4⟩ := abs_le.mp h2
      rw [indicator_of_mem (show y ∈ {y : Phase | 2 / κs * |x - y.1| ≤ 1} from h),
        indicator_of_mem (show y ∈ Icc (x - κs / 2) (x - κs / 2 + κs) ×ˢ (univ : Set Vec3) from
          ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)]
      exact ENNReal.ofReal_le_ofReal (pos_le c.hg0 (fun v => hsol.nonneg r hr' _) _)
    · rw [indicator_of_notMem (show y ∉ {y : Phase | 2 / κs * |x - y.1| ≤ 1} from h)]; exact zero_le
  have hK := (c.global hs hst htT hCK rfl).1
  have hJ : Ctx.qJ g f s t ≤ ENNReal.ofReal (κ₁ * (C + 4 * CK) + 4 * C ^ 2 / κs * (t - s)) := by
    refine (c.qJ_le (ε := 2 / κs) (by positivity) hs hst htT hball).trans ?_
    calc _ ≤ ENNReal.ofReal κ₁ * ENNReal.ofReal C + ENNReal.ofReal (2 / κs * (2 * C ^ 2) * (t - s)) +
          ENNReal.ofReal 2 * (ENNReal.ofReal κ₁ * ENNReal.ofReal (CK * (1 + (t - s)))) := by
          rw [ENNReal.ofReal_ofNat]; gcongr
      _ = ENNReal.ofReal (κ₁ * C + 2 / κs * (2 * C ^ 2) * (t - s) + 2 * (κ₁ * (CK * (1 + (t - s))))) := by
          rw [← ENNReal.ofReal_mul hκ₁0.le, ← ENNReal.ofReal_mul hκ₁0.le, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : κ₁ * (CK * (1 + (t - s))) ≤ κ₁ * (CK * 2) := by gcongr; linarith
          have h2 : 2 / κs * (2 * C ^ 2) * (t - s) = 4 * C ^ 2 / κs * (t - s) := by ring
          rw [h2]; linarith
  have h1S : overStrip ℓ t₀ s t a b (fun q => coll1 (sl f q)) ≤
      ENNReal.ofReal (κ₁ * (C + 4 * CK) + (4 * C ^ 2 / κs + G) * (t - s)) := by
    refine (overStrip_split c hℓ hs hst htT a b (Ψ := fun q => coll1 (pos g (sl f q)))
      (meas_coll1 (meas_pos c.hg c.slices')) (fun q hq => coll1_le c.hg (c.slice_meas q.1 q.2) c.hg0
        (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _))).trans ?_
    refine (add_le_add hJ le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hG]; ring
  have hDle : totalProd f s t ≤ ENNReal.ofReal (2 * H₁) :=
    (c.prod s t hs hst htT).trans (ENNReal.ofReal_le_ofReal (by linarith))
  rw [stripColl_eq]
  refine (overStrip_lin ℓ t₀ s t a b (Ψ₁ := fun q => coll1 (sl f q)) (Ψ₂ := fun q => entProd (sl f q))
    (α := ENNReal.ofReal (2 * A)) (β := ENNReal.ofReal (16 / Real.log A)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (meas_coll1 c.slices') (fun q hq => collN_le_ratio (c.slice_meas q.1 q.2)
      (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _) hA2)).trans ?_
  have h2S := (overStrip_le ℓ t₀ s t a b (meas_entProd c.slices')).trans ((c.entProd_slab s t).le.trans hDle)
  have hlog0 : 0 < Real.log A := by rw [hlogA]; positivity
  refine (add_le_add (mul_le_mul_right h1S _) (mul_le_mul_right h2S _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 2 * A * (κ₁ * (C + 4 * CK)) = ϑ / 8 := by rw [hκ₁]; field_simp; norm_num
  have e2 : 2 * A * ((4 * C ^ 2 / κs + G) * (t - s)) ≤ ϑ / 8 := by
    have h3 : t - s ≤ ϑ / (16 * A * (4 * C ^ 2 / κs + G + 1)) := by
      have := min_le_right (1 / 2) (ϑ / (16 * A * (4 * C ^ 2 / κs + G + 1)))
      linarith
    have hP : 0 ≤ 4 * C ^ 2 / κs := by positivity
    calc 2 * A * ((4 * C ^ 2 / κs + G) * (t - s)) ≤
        2 * A * ((4 * C ^ 2 / κs + G + 1) * (ϑ / (16 * A * (4 * C ^ 2 / κs + G + 1)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h3 hδ (by linarith)) (by positivity)
      _ = ϑ / 8 := by
          have h4 : 4 * C ^ 2 / κs + G + 1 ≠ 0 := by positivity
          generalize 4 * C ^ 2 / κs + G + 1 = P at h4 ⊢
          field_simp; norm_num
  have e3 : 2 * A * (κ₁ * (C + 4 * CK) + (4 * C ^ 2 / κs + G) * (t - s)) =
      2 * A * (κ₁ * (C + 4 * CK)) + 2 * A * ((4 * C ^ 2 / κs + G) * (t - s)) := by ring
  rw [e3, e1]
  linarith

end GasFollowsEuler
