-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrSmallAux

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# Auxiliary lemmas for the linear errors

The mass and the momentum of the reference, the derivatives of the correction as functions of the velocity, the difference of
the two quadratic forms and the difference of the two transport terms.
-/

namespace GasFollowsEuler.ErrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma abs_coord_le (v : Vec3) (i : Fin 3) : |v i| ≤ ang v := by
  have h := PiLp.norm_apply_le v i
  rw [Real.norm_eq_abs] at h
  exact h.trans (norm_le_ang v)

lemma measurable_coord (i : Fin 3) : Measurable fun v : Vec3 => v i := by fun_prop

/-- `v₁ G` is integrable if `⟨v⟩ |G|` is. -/
lemma integrable_coord {G : Vec3 → ℝ} (hG : Measurable G) (i : Integrable fun v => ang v * |G v|) :
    Integrable fun v : Vec3 => v 0 * G v := by
  refine i.mono' ((measurable_coord 0).mul hG).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_coord_le v 0) (abs_nonneg _)

lemma integrable_of_ang {G : Vec3 → ℝ} (hG : Measurable G) (i : Integrable fun v => ang v * |G v|) : Integrable G := by
  refine i.mono' hG.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  have := one_le_ang v
  have := abs_nonneg (G v)
  nlinarith

lemma dens_gas {ρ u θ : ℝ} (hθ : 0 < θ) : dens (maxwellian ρ (u • e1) θ) = ρ := integral_maxwellian hθ _

lemma massFlux_gas {ρ u θ K : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) (hM : GasBd K (maxwellian ρ (u • e1) θ)) :
    massFlux (maxwellian ρ (u • e1) θ) = ρ * u := by
  have h := integral_maxwellian_smul (ρ := ρ) hθ (u • e1)
  obtain ⟨C, -, hC⟩ := gas_moment 1 hK
  have i1 := (hC _ hM).1
  simp only [Real.rpow_one] at i1
  have hi : Integrable (fun v : Vec3 => maxwellian ρ (u • e1) θ v • v) := by
    refine i1.mono' (hM.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hM.pos v).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (hM.pos v).le
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hi
  rw [h] at h2
  have h3 : (ρ • u • e1 : Vec3) 0 = ρ * u := by
    simp [e1, stdBasis_apply]
  have h4 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (ρ • u • e1 : Vec3) = ρ * u := h3
  rw [h4] at h2
  rw [← h2]
  unfold massFlux
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [EuclideanSpace.proj, mul_comm]

/-! ### The derivatives of the correction -/

lemma measurable_deriv_param {f : ℝ → Vec3 → ℝ} {t : ℝ} (hf : ∀ s, Measurable (f s))
    (hd : ∀ v, DifferentiableAt ℝ (fun s => f s v) t) : Measurable fun v => deriv (fun s => f s v) t := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact this.ne'⟩
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) v => ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ • (f (t + 1 / ((n : ℝ) + 1)) v - f t v)) (fun n => ?_) ?_
  · simp only [smul_eq_mul]
    exact ((hf _).sub (hf _)).const_mul _
  · rw [tendsto_pi_nhds]
    intro v
    exact (hd v).hasDerivAt.tendsto_slope_zero.comp hlim

/-- The tail of a moment. -/
lemma tail_moment {G : Vec3 → ℝ} {κ Rc α k : ℝ} (hκ : 0 < κ) (hR : 0 < Rc) (hα : 0 ≤ α) (hG : ∀ v, 0 ≤ G v)
    (hi : Integrable fun v => ang v ^ (k + α) * G v) :
    (∫ v in {v | κ * Rc ≤ ang v}, ang v ^ k * G v) ≤ κ ^ (-α) * Rc ^ (-α) * ∫ v, ang v ^ (k + α) * G v := by
  have hset : MeasurableSet {v : Vec3 | κ * Rc ≤ ang v} := measurableSet_le measurable_const measurable_ang
  have hκR : 0 < κ * Rc := by positivity
  rw [← integral_indicator hset, ← Real.mul_rpow hκ.le hR.le, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => indicator_nonneg
    (fun v _ => mul_nonneg (ang_rpow_pos v _).le (hG v)) v) (hi.const_mul _) (Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ {v : Vec3 | κ * Rc ≤ ang v}
  · rw [indicator_of_mem hv]
    have h5 : (κ * Rc) ^ α ≤ ang v ^ α := Real.rpow_le_rpow hκR.le hv hα
    have h6 : 1 ≤ (κ * Rc) ^ (-α) * ang v ^ α := by
      rw [Real.rpow_neg hκR.le, inv_mul_eq_div, one_le_div (by positivity)]; exact h5
    dsimp only
    rw [Real.rpow_add (ang_pos v) k α]
    calc _ = 1 * (ang v ^ k * G v) := (one_mul _).symm
      _ ≤ ((κ * Rc) ^ (-α) * ang v ^ α) * (ang v ^ k * G v) :=
        mul_le_mul_of_nonneg_right h6 (mul_nonneg (ang_rpow_pos v _).le (hG v))
      _ = _ := by ring
  · rw [indicator_of_notMem hv]
    exact mul_nonneg (by positivity) (mul_nonneg (ang_rpow_pos v _).le (hG v))

/-- An integral of `⟨v⟩ G` against the bound for the derivatives of the correction. -/
lemma integral_deriv_weight {G Ψ : Vec3 → ℝ} {κ Rc α m L r A : ℝ} (hκ : 0 < κ) (hR : 1 ≤ Rc) (hα : 0 ≤ α) (hm : 0 ≤ m)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hA : 0 ≤ A) (hG0 : ∀ v, 0 ≤ G v) (hG : Measurable G) (hΨ : Measurable Ψ) (hΨ0 : ∀ v, 0 ≤ Ψ v)
    (hΨb : ∀ v, Ψ v ≤ L * r * min (ang v) Rc ^ m + (if κ * Rc ≤ ang v then L * A * min (ang v) Rc ^ m else 0))
    (i1 : Integrable fun v => ang v ^ (m + 1) * G v) (i2 : Integrable fun v => ang v ^ (m + 1 + α) * G v) :
    Integrable (fun v => ang v * G v * Ψ v) ∧ (∫ v, ang v * G v * Ψ v) ≤
      L * r * (∫ v, ang v ^ (m + 1) * G v) + L * A * (κ ^ (-α) * Rc ^ (-α) * ∫ v, ang v ^ (m + 1 + α) * G v) := by
  have hset : MeasurableSet {v : Vec3 | κ * Rc ≤ ang v} := measurableSet_le measurable_const measurable_ang
  have i3 : Integrable ({v : Vec3 | κ * Rc ≤ ang v}.indicator fun v => ang v ^ (m + 1) * G v) := i1.indicator hset
  have hpt : ∀ v, ang v * G v * Ψ v ≤ L * r * (ang v ^ (m + 1) * G v) +
      L * A * {v : Vec3 | κ * Rc ≤ ang v}.indicator (fun v => ang v ^ (m + 1) * G v) v := fun v => by
    have hv := (ang_pos v).le
    have h1 := hG0 v
    have h2 : min (ang v) Rc ^ m ≤ ang v ^ m :=
      Real.rpow_le_rpow (by linarith [one_le_min_ang hR v]) (min_le_left _ _) hm
    have h3 : ang v ^ (m + 1) = ang v ^ m * ang v := by rw [Real.rpow_add (ang_pos v), Real.rpow_one]
    have h4 : 0 ≤ ang v * G v := by positivity
    by_cases hc : κ * Rc ≤ ang v
    · rw [indicator_of_mem (by exact hc), h3]
      have h5 := hΨb v
      rw [ite_eq_left hc] at h5
      calc _ ≤ ang v * G v * (L * r * ang v ^ m + L * A * ang v ^ m) := by
            refine mul_le_mul_of_nonneg_left (h5.trans ?_) h4
            gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem (by exact hc), h3]
      have h5 := hΨb v
      rw [ite_eq_right hc] at h5
      calc _ ≤ ang v * G v * (L * r * ang v ^ m + 0) := by
            refine mul_le_mul_of_nonneg_left (h5.trans ?_) h4
            gcongr
        _ = _ := by ring
  have i4 := (i1.const_mul (L * r)).add (i3.const_mul (L * A))
  have hi : Integrable (fun v => ang v * G v * Ψ v) := by
    refine i4.mono' ((measurable_ang.mul hG).mul hΨ).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ang_pos v).le (hG0 v)) (hΨ0 v))]
    exact hpt v
  refine ⟨hi, (integral_mono hi i4 hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, integral_indicator hset]
  have := tail_moment (k := m + 1) hκ (by linarith : 0 < Rc) hα hG0 i2
  gcongr

lemma integrable_abs_sub {w g M : Vec3 → ℝ} (hw : ∀ v, 0 ≤ w v) (i1 : Integrable fun v => w v * g v)
    (i2 : Integrable fun v => w v * M v) : Integrable fun v => w v * |g v - M v| := by
  refine (i1.sub i2).norm.congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply]
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw v), Real.norm_eq_abs]

/-! ### The difference of the quadratic forms -/

lemma quad_diff {g M μ : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S : ℝ} (hS : 0 ≤ S) (hg : Measurable g) (hM : Measurable M)
    (hΨ : Measurable Ψ) (hμ : ∀ v, 0 ≤ μ v) (hΨb : ∀ q, |Ψ q| ≤ S * (μ q.1.1 + μ q.1.2)) (hg0 : ∀ v, 0 ≤ g v) (hM0 : ∀ v, 0 ≤ M v)
    (ig : Integrable fun v => ang v * g v) (igμ : Integrable fun v => ang v * μ v * g v)
    (iM : Integrable fun v => ang v * M v) (iMμ : Integrable fun v => ang v * μ v * M v) :
    |(∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * Ψ q ∂collMeasure) -
        ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * Ψ q ∂collMeasure| ≤
      2 * S * (((∫ v, ang v * μ v * |g v - M v|) * (∫ v, ang v * g v) + (∫ v, ang v * |g v - M v|) * ∫ v, ang v * μ v * g v) +
        ((∫ v, ang v * μ v * M v) * (∫ v, ang v * |g v - M v|) + (∫ v, ang v * M v) * ∫ v, ang v * μ v * |g v - M v|)) := by
  have hag : ∀ v, |g v| = g v := fun v => abs_of_nonneg (hg0 v)
  have haM : ∀ v, |M v| = M v := fun v => abs_of_nonneg (hM0 v)
  have hwn : ∀ v, 0 ≤ ang v * μ v := fun v => mul_nonneg (ang_pos v).le (hμ v)
  have iD := integrable_abs_sub (fun v => (ang_pos v).le) ig iM
  have iDμ := integrable_abs_sub hwn igμ iMμ
  have hD : Measurable fun v => g v - M v := hg.sub hM
  obtain ⟨j1, -⟩ := bilin_bound hS hg hg hΨ hμ hΨb (by simpa only [hag] using ig) (by simpa only [hag] using igμ)
    (by simpa only [hag] using ig) (by simpa only [hag] using igμ)
  obtain ⟨j2, -⟩ := bilin_bound hS hM hM hΨ hμ hΨb (by simpa only [haM] using iM) (by simpa only [haM] using iMμ)
    (by simpa only [haM] using iM) (by simpa only [haM] using iMμ)
  obtain ⟨j3, b3⟩ := bilin_bound hS hD hg hΨ hμ hΨb iD iDμ (by simpa only [hag] using ig) (by simpa only [hag] using igμ)
  obtain ⟨j4, b4⟩ := bilin_bound hS hM hD hΨ hμ hΨb (by simpa only [haM] using iM) (by simpa only [haM] using iMμ) iD iDμ
  simp only [hag] at b3
  simp only [haM] at b4
  rw [← integral_sub j1 j2]
  have heq : (∫ q : (Vec3 × Vec3) × Sphere2, (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * Ψ q -
      ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * Ψ q) ∂collMeasure) =
      (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * ((g q.1.1 - M q.1.1) * g q.1.2) * Ψ q ∂collMeasure) +
      ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * (g q.1.2 - M q.1.2)) * Ψ q ∂collMeasure := by
    rw [← integral_add j3 j4]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add b3 b4).trans (le_of_eq ?_))
  ring

/-! ### The difference of the transport terms -/

/-- The integrals of `G (φ₁ + V φ₂)`. -/
lemma integrable_transport {G φ₁ φ₂ V Ψ : Vec3 → ℝ} {L : ℝ} (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v) (h1 : Measurable φ₁)
    (h2 : Measurable φ₂) (hV : Measurable V) (hVb : ∀ v, |V v| ≤ L * ang v) (hΨ : ∀ v, |φ₁ v| + |φ₂ v| ≤ Ψ v)
    (i : Integrable fun v => ang v * G v * Ψ v) : Integrable fun v => G v * (φ₁ v + V v * φ₂ v) := by
  refine (i.const_mul (1 + L)).mono' (hG.mul (h1.add (hV.mul h2))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hG0 v), Real.norm_eq_abs]
  have a1 := one_le_ang v
  have a2 := abs_nonneg (φ₁ v)
  have a3 := abs_nonneg (φ₂ v)
  have a4 := hΨ v
  have hL : 0 ≤ L * ang v := (abs_nonneg _).trans (hVb v)
  have a5 : |φ₁ v + V v * φ₂ v| ≤ (1 + L) * ang v * Ψ v := by
    calc |φ₁ v + V v * φ₂ v| ≤ |φ₁ v| + |V v| * |φ₂ v| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ang v * Ψ v + (L * ang v) * Ψ v := by
        have b1 : |φ₁ v| ≤ ang v * Ψ v := by nlinarith
        have b2 : |V v| * |φ₂ v| ≤ (L * ang v) * Ψ v := by
          refine mul_le_mul (hVb v) (by linarith) a3 hL
        linarith
      _ = _ := by ring
  calc G v * |φ₁ v + V v * φ₂ v| ≤ G v * ((1 + L) * ang v * Ψ v) := mul_le_mul_of_nonneg_left a5 (hG0 v)
    _ = _ := by ring

lemma transport_diff {g M φ₁ φ₂ V V' Ψ : Vec3 → ℝ} {L L' δ : ℝ} (hg : Measurable g) (hM : Measurable M) (hg0 : ∀ v, 0 ≤ g v)
    (hM0 : ∀ v, 0 ≤ M v) (h1 : Measurable φ₁) (h2 : Measurable φ₂) (hV : Measurable V) (hV' : Measurable V')
    (hVb : ∀ v, |V v| ≤ L * ang v) (hVb' : ∀ v, |V' v| ≤ L' * ang v) (hδ : ∀ v, |V v - V' v| ≤ δ * ang v)
    (hΨ : ∀ v, |φ₁ v| + |φ₂ v| ≤ Ψ v) (ig : Integrable fun v => ang v * g v * Ψ v) (iM : Integrable fun v => ang v * M v * Ψ v)
    (iD : Integrable fun v => ang v * |g v - M v| * Ψ v) :
    |-(∫ v, g v * (φ₁ v + V v * φ₂ v)) + ∫ v, M v * (φ₁ v + V' v * φ₂ v)| ≤
      (1 + L) * (∫ v, ang v * |g v - M v| * Ψ v) + δ * ∫ v, ang v * M v * Ψ v := by
  have j1 := integrable_transport hg hg0 h1 h2 hV hVb hΨ ig
  have j2 := integrable_transport hM hM0 h1 h2 hV' hVb' hΨ iM
  have j3 := (iD.const_mul (1 + L)).add (iM.const_mul δ)
  have j1' : Integrable (fun v => -(g v * (φ₁ v + V v * φ₂ v))) := j1.neg
  rw [← integral_neg, ← integral_add j1' j2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le j3 (Eventually.of_forall fun v => ?_)).trans (le_of_eq ?_)
  · simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, show -(g v * (φ₁ v + V v * φ₂ v)) + M v * (φ₁ v + V' v * φ₂ v) =
      -((g v - M v) * φ₁ v + (g v - M v) * (V v * φ₂ v) + M v * ((V v - V' v) * φ₂ v)) by ring, abs_neg]
    have a1 := one_le_ang v
    have a2 := abs_nonneg (φ₁ v)
    have a3 := abs_nonneg (φ₂ v)
    have a4 := hΨ v
    have a5 := abs_nonneg (g v - M v)
    have hL : 0 ≤ L * ang v := (abs_nonneg _).trans (hVb v)
    have hδ0 : 0 ≤ δ * ang v := (abs_nonneg _).trans (hδ v)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hM0 v)]
    have b1 : |φ₁ v| ≤ ang v * Ψ v := by nlinarith
    have b2 : |V v| * |φ₂ v| ≤ (L * ang v) * Ψ v := mul_le_mul (hVb v) (by linarith) a3 hL
    have b3 : |V v - V' v| * |φ₂ v| ≤ (δ * ang v) * Ψ v := mul_le_mul (hδ v) (by linarith) a3 hδ0
    calc _ ≤ |g v - M v| * (ang v * Ψ v) + |g v - M v| * ((L * ang v) * Ψ v) + M v * ((δ * ang v) * Ψ v) := by
          have := hM0 v
          gcongr
      _ = _ := by ring
  · simp only [Pi.add_apply]
    rw [integral_add (iD.const_mul _) (iM.const_mul _), integral_const_mul, integral_const_mul]

end GasFollowsEuler.ErrAux
