-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.Barrier

public import BoltzmannRelaxation.Proofs.PartA_Main

@[expose] public section

/-!
# Tools for Gronwall estimates and for the formula of Duhamel

Measurability of integrals with a parameter, bounds for the collision operator in weighted `L¹`, and the lemma of Gronwall.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal Topology

/-! ### 1. Gronwall zero lemma and `IsMildPlanarSol` monotonicity in `p` -/

/-- If `E : ℝ → ℝ` is measurable, satisfies `0 ≤ E t ≤ B` on `[0, T]`, and
`E t ≤ L * ∫ s in (0 : ℝ)..t, E s` for all `t ∈ [0, T]` with `L ≥ 0`, then `E t = 0` on `[0, T]`. -/
lemma gronwall_zero_of_le_integral {T B L : ℝ} (_hT : 0 ≤ T) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    {E : ℝ → ℝ} (hE_meas : Measurable E)
    (hE_bd : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ E t ∧ E t ≤ B)
    (hE_gron : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ L * ∫ s in (0 : ℝ)..t, E s) :
    ∀ t ∈ Icc (0 : ℝ) T, E t = 0 := by
  have hE_int : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable E volume 0 t := by
    intro t ht
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      hE_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbd := hE_bd s ⟨hs.1, le_trans hs.2 ht.2⟩
    rw [Real.norm_of_nonneg hbd.1]
    exact hbd.2
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      E t ≤ B * (L * t) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simpa using (hE_bd t ht).2
    | succ n ih =>
      intro t ht
      have hmono : (∫ s in (0 : ℝ)..t, E s) ≤
          ∫ s in (0 : ℝ)..t, B * (L * s) ^ n / (Nat.factorial n : ℝ) := by
        refine intervalIntegral.integral_mono_on ht.1 (hE_int t ht) ?_ fun s hs =>
          ih s ⟨hs.1, le_trans hs.2 ht.2⟩
        exact ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _).intervalIntegrable _ _
      have heval : (∫ s in (0 : ℝ)..t, B * (L * s) ^ n / (Nat.factorial n : ℝ)) =
          (B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1)) := by
        have hrew : (fun s : ℝ => B * (L * s) ^ n / (Nat.factorial n : ℝ)) =
            fun s => (B * L ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have hstep : E t ≤ L * ((B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1))) :=
        le_trans (hE_gron t ht) (mul_le_mul_of_nonneg_left (hmono.trans_eq heval) hL)
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hrhs : L * ((B * L ^ n / (Nat.factorial n : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1))) =
          B * (L * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [hfac, mul_pow, pow_succ, pow_succ]
        field_simp
      linarith
  intro t ht
  have htend : Tendsto (fun n : ℕ => B * (L * t) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (L * t) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero
    have h2 := h1.const_mul B
    simpa [mul_div_assoc] using h2
  have hle0 : E t ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun n => hiter n t ht)
  exact le_antisymm hle0 (hE_bd t ht).1

/-! ### 2. `∫ ⟨v⟩² Q⁺(A, B)` identity, `Q⁺` a.e. monotonicity, and `L¹(⟨v⟩²)` uniqueness -/

/-- Antipodal map on `𝕊²` preserves `sphereProb`. -/
lemma sphereProb_neg_mp :
    MeasurePreserving (fun σ : Sphere2 => (⟨-σ.1, by simp [Sphere2]⟩ : Sphere2))
      sphereProb sphereProb := by
  have hmp_area := sphereArea_isometry_invariant (LinearIsometryEquiv.neg ℝ (E := Vec3))
  refine ⟨hmp_area.measurable, ?_⟩
  unfold sphereProb
  rw [Measure.map_smul]
  · congr 1; exact hmp_area.map_eq
  · exact hmp_area.measurable.aemeasurable

/-- Sphere average of `⟨v'⟩²` equals `(⟨v⟩² + ⟨w⟩²) / 2` by antipodal symmetry `σ ↦ -σ`
and collision energy conservation. -/
lemma integral_ang_vPost_sq (v w : Vec3) :
    (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) =
      (1 / 2 : ℝ) * (ang v ^ 2 + ang w ^ 2) := by
  have hcont_v : Continuous (fun σ : Sphere2 => ang (vPost v w σ.1) ^ 2) := by
    unfold ang angR vPost; fun_prop
  have hcont_w : Continuous (fun σ : Sphere2 => ang (wPost v w σ.1) ^ 2) := by
    unfold ang angR wPost; fun_prop
  have hint_v : Integrable (fun σ : Sphere2 => ang (vPost v w σ.1) ^ 2) sphereProb :=
    hcont_v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_w : Integrable (fun σ : Sphere2 => ang (wPost v w σ.1) ^ 2) sphereProb :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap : (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) =
      ∫ σ : Sphere2, ang (wPost v w σ.1) ^ 2 ∂sphereProb := by
    let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
    have hfNeg_emb : MeasurableEmbedding fNeg :=
      (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
        ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
        ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
    rw [← sphereProb_neg_mp.integral_comp hfNeg_emb]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only
    have hv' : vPost v w (-σ.1) = wPost v w σ.1 := by
      simp [vPost, wPost, smul_neg, sub_eq_add_neg]
    rw [hv']
  have hsum : (∫ σ : Sphere2, ang (vPost v w σ.1) ^ 2 ∂sphereProb) +
      (∫ σ : Sphere2, ang (wPost v w σ.1) ^ 2 ∂sphereProb) = ang v ^ 2 + ang w ^ 2 := by
    rw [← integral_add hint_v hint_w]
    have hpt : ∀ σ : Sphere2, ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
        ang v ^ 2 + ang w ^ 2 := fun σ => by
      rw [ang_sq, ang_sq, ang_sq, ang_sq]
      have he := norm_sq_vPost_add_wPost v w σ
      linarith
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  linarith

/-- Exact energy-weighted gain identity: for nonnegative measurable `A, B : ℝ³ → ℝ` with finite
`‖·‖_p` (`p > 6`),
`∫ v, ⟨v⟩² Q⁺(A, B)(v) = (1/2) ∫ v, ⟨v⟩² A(v) ν_B(v) + (1/2) ∫ v, ⟨v⟩² B(v) ν_A(v)`. -/
lemma integral_ang_sq_mul_Qplus
    {p MA MB : ℝ} (hp : 6 < p) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {A B : Vec3 → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_nn : ∀ v, 0 ≤ A v) (hB_nn : ∀ v, 0 ≤ B v)
    (hA_bd : weightedSupENNVel p A ≤ ENNReal.ofReal MA)
    (hB_bd : weightedSupENNVel p B ≤ ENNReal.ofReal MB) :
    (∫ v : Vec3, ang v ^ 2 * Qplus A B v) =
      (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) +
      (1 / 2 : ℝ) * (∫ v : Vec3, ang v ^ 2 * (B v * nu A v)) := by
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_meas : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨hg_int, hlAB_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMA hMB zero_le_one hA_meas hB_meas hψ_meas hA_nn hB_nn hA_bd hB_bd hψ_bd
  obtain ⟨_, hlBA_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMB hMA zero_le_one hB_meas hA_meas hψ_meas hB_nn hA_nn hB_bd hA_bd hψ_bd
  have habs_ψ : ∀ v : Vec3, |ψ v| = ang v ^ 2 := fun v => abs_of_nonneg (sq_nonneg (ang v))
  have hg_int' : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 * (A (vPost q.1.1 q.1.2 q.2.1) * B (wPost q.1.1 q.1.2 q.2.1)))) collMeasure := by
    convert hg_int using 1; ext q; rw [habs_ψ]; ring
  have hlhs_coll : (∫ v : Vec3, ang v ^ 2 * Qplus A B v) =
      ∫ q : (Vec3 × Vec3) × Sphere2,
        ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 * (A (vPost q.1.1 q.1.2 q.2.1) * B (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure := by
    rw [integral_prod _ hg_int', integral_prod _ hg_int'.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold Qplus; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => by dsimp only; ring)
  have hexch := collision_exchange_integral
    (fun v _ v' w' => ang v ^ 2 * (A v' * B w'))
    (((measurable_ang.comp (measurable_fst.comp measurable_fst)).pow_const 2).mul
      ((hA_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hB_meas.comp (measurable_snd.comp measurable_snd))))
    hg_int'
  have hAB_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlAB_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (A vw.1 * B vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) := by
      ext vw; simp [habs_ψ]
    rwa [hrew] at h1
  have hBA_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlBA_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (B vw.1 * A vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (B vw.1 * A vw.2) := by
      ext vw; simp [habs_ψ]
    rw [hrew] at h1
    have hswap := h1.swap
    convert hswap using 1
    ext vw; simp only [Function.comp, Prod.swap, norm_sub_rev]; ring
  have hpost_int : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))) collMeasure := by
    have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))) := by
      have hv : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
        unfold vPost; fun_prop
      exact ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        (((measurable_ang.comp hv).pow_const 2).mul
          ((hA_meas.comp (measurable_fst.comp measurable_fst)).mul
            (hB_meas.comp (measurable_snd.comp measurable_fst)))))
    have hdom : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) * (A q.1.1 * B q.1.2)) collMeasure := by
      have hvw : Integrable (fun vw : Vec3 × Vec3 =>
          ‖vw.1 - vw.2‖ * (ang vw.1 ^ 2 + ang vw.2 ^ 2) * (A vw.1 * B vw.2)) (volume.prod volume) := by
        have hsum := hAB_vw_int.add hBA_vw_int
        convert hsum using 1; ext vw; dsimp only [Pi.add_apply]; ring
      simpa using hvw.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Sphere2 => (1 : ℝ)) sphereProb)
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hnn : 0 ≤ ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (hA_nn _) (hB_nn _)))
    rw [Real.norm_of_nonneg hnn]
    have hle : ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 ≤ ang q.1.1 ^ 2 + ang q.1.2 ^ 2 := by
      rw [ang_sq, ang_sq, ang_sq]
      have he := norm_sq_vPost_add_wPost q.1.1 q.1.2 q.2
      nlinarith [sq_nonneg ‖wPost q.1.1 q.1.2 q.2.1‖]
    have hfac : 0 ≤ ‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (hA_nn _) (hB_nn _))
    calc ‖q.1.1 - q.1.2‖ * (ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 * (A q.1.1 * B q.1.2))
        = (‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2)) * ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 := by ring
      _ ≤ (‖q.1.1 - q.1.2‖ * (A q.1.1 * B q.1.2)) * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hle hfac
      _ = ‖q.1.1 - q.1.2‖ * (ang q.1.1 ^ 2 + ang q.1.2 ^ 2) * (A q.1.1 * B q.1.2) := by ring
  rw [hlhs_coll, hexch, integral_prod _ hpost_int]
  have hinner : ∀ vw : Vec3 × Vec3,
      (∫ σ : Sphere2, ‖vw.1 - vw.2‖ * (ang (vPost vw.1 vw.2 σ.1) ^ 2 * (A vw.1 * B vw.2)) ∂sphereProb) =
      (1 / 2 : ℝ) * (‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) +
      (1 / 2 : ℝ) * (‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2)) := by
    intro vw
    have hpull : (fun σ : Sphere2 =>
        ‖vw.1 - vw.2‖ * (ang (vPost vw.1 vw.2 σ.1) ^ 2 * (A vw.1 * B vw.2))) =
        fun σ => (‖vw.1 - vw.2‖ * (A vw.1 * B vw.2)) * ang (vPost vw.1 vw.2 σ.1) ^ 2 := by
      ext σ; ring
    rw [hpull, integral_const_mul, integral_ang_vPost_sq vw.1 vw.2]; ring
  simp_rw [hinner]
  rw [integral_add (hAB_vw_int.const_mul _) (hBA_vw_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have heq1 : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) =
      ∫ v : Vec3, ang v ^ 2 * (A v * nu B v) := by
    rw [integral_prod _ hAB_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  have heq2 : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.2 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) =
      ∫ v : Vec3, ang v ^ 2 * (B v * nu A v) := by
    rw [integral_prod_symm _ hBA_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev]; ring)
  rw [heq1, heq2]

/-- If `A` has `weightedSupENNVel p ≤ MA` (`p > 6`) and `0 ≤ B` is measurable with `weightedSupENNVel p ≤ MB`,
then `∫ v, ⟨v⟩² A(v) ν_B(v) ≤ (2 * MA * ∫ ⟨v⟩^{-(p-3)}) * ∫ w, ⟨w⟩² B(w)`. -/
lemma integral_ang_sq_mul_nu_le
    {p MA MB : ℝ} (hp : 6 < p) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    {A B : Vec3 → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_nn : ∀ v, 0 ≤ A v) (hB_nn : ∀ v, 0 ≤ B v)
    (hA_bd : weightedSupENNVel p A ≤ ENNReal.ofReal MA)
    (hB_bd : weightedSupENNVel p B ≤ ENNReal.ofReal MB) :
    (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) ≤
      (2 * MA * (∫ v : Vec3, ang v ^ (-(p - 3)))) * (∫ w : Vec3, ang w ^ 2 * B w) := by
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_meas : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨_, hlAB_int, _, _⟩ :=
    integrable_mul_Qplus_and_loss hp hMA hMB zero_le_one hA_meas hB_meas hψ_meas hA_nn hB_nn hA_bd hB_bd hψ_bd
  have hAB_vw_int : Integrable (fun vw : Vec3 × Vec3 =>
      ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)) (volume.prod volume) := by
    have h1 := hlAB_int.integral_prod_left
    have hrew : (fun vw : Vec3 × Vec3 => ∫ _σ : Sphere2,
        ‖vw.1 - vw.2‖ * |ψ vw.1| * (A vw.1 * B vw.2) ∂sphereProb) =
        fun vw => ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) := by
      ext vw; simp [ψ, abs_of_nonneg (sq_nonneg (ang vw.1))]
    rwa [hrew] at h1
  have hB_int : Integrable (fun w : Vec3 => ang w ^ 2 * B w) volume := by
    have hB_ae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * B w ≤ MB := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |B w|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hB_nn w)] at hw
      exact (ENNReal.ofReal_le_ofReal_iff hMB).mp (le_trans hw hB_bd)
    refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul MB).mono'
      ((measurable_ang.pow_const 2).mul hB_meas).aestronglyMeasurable ?_
    filter_upwards [hB_ae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hB_nn w))]
    have hBw : B w ≤ MB * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hw
    have hang2 : ang w ^ 2 * ang w ^ (-p) = ang w ^ (-(p - 2)) := by
      rw [← Real.rpow_natCast (ang w) 2, ← Real.rpow_add (ang_pos w)]; ring_nf
    calc ang w ^ 2 * B w ≤ ang w ^ 2 * (MB * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hBw (sq_nonneg _)
      _ = MB * (ang w ^ 2 * ang w ^ (-p)) := by ring
      _ = MB * ang w ^ (-(p - 2)) := by rw [hang2]
  have hA_ae : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * A v ≤ MA := by
    filter_upwards [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |A v|)) (μ := volume)]
      with v hv
    rw [abs_of_nonneg (hA_nn v)] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hMA).mp (le_trans hv hA_bd)
  have hrhs_int : Integrable (fun vw : Vec3 × Vec3 =>
      (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2)) (volume.prod volume) :=
    ((integrable_ang_rpow_neg (by linarith : 3 < p - 3)).const_mul (2 * MA)).mul_prod hB_int
  have hlhs_eq : (∫ v : Vec3, ang v ^ 2 * (A v * nu B v)) =
      ∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume) := by
    rw [integral_prod _ hAB_vw_int]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only; unfold nu; rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  rw [hlhs_eq]
  have hmono : (∫ vw : Vec3 × Vec3, ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2) ∂(volume.prod volume)) ≤
      ∫ vw : Vec3 × Vec3, (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2) ∂(volume.prod volume) := by
    refine integral_mono_ae hAB_vw_int hrhs_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA_ae] with vw hv
    have hAv : A vw.1 ≤ MA * ang vw.1 ^ (-p) := by
      have hpos : 0 < ang vw.1 ^ p := Real.rpow_pos_of_pos (ang_pos vw.1) p
      rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hv
    have hang3 : ang vw.1 * ang vw.1 ^ 2 * ang vw.1 ^ (-p) = ang vw.1 ^ (-(p - 3)) := by
      have h1 : ang vw.1 * ang vw.1 ^ 2 = ang vw.1 ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      rw [h1, ← Real.rpow_add (ang_pos vw.1)]; ring_nf
    have hang_w : ang vw.2 ≤ ang vw.2 ^ 2 := by nlinarith [one_le_ang vw.2]
    have hvw := norm_sub_le_two_ang_mul vw.1 vw.2
    calc ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 * (A vw.1 * B vw.2)
        ≤ (2 * ang vw.1 * ang vw.2) * ang vw.1 ^ 2 * ((MA * ang vw.1 ^ (-p)) * B vw.2) := by
          have h1 : ‖vw.1 - vw.2‖ * ang vw.1 ^ 2 ≤ (2 * ang vw.1 * ang vw.2) * ang vw.1 ^ 2 :=
            mul_le_mul_of_nonneg_right hvw (sq_nonneg _)
          have h2 : A vw.1 * B vw.2 ≤ (MA * ang vw.1 ^ (-p)) * B vw.2 :=
            mul_le_mul_of_nonneg_right hAv (hB_nn _)
          exact mul_le_mul h1 h2 (mul_nonneg (hA_nn _) (hB_nn _))
            (by have := ang_pos vw.1; have := ang_pos vw.2; positivity)
      _ = (2 * MA * (ang vw.1 * ang vw.1 ^ 2 * ang vw.1 ^ (-p))) * (ang vw.2 * B vw.2) := by ring
      _ = (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 * B vw.2) := by rw [hang3]
      _ ≤ (2 * MA * ang vw.1 ^ (-(p - 3))) * (ang vw.2 ^ 2 * B vw.2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hang_w (hB_nn _)) ?_
          have := ang_pos vw.1; positivity
  refine le_trans hmono ?_
  rw [integral_prod_mul (f := fun v : Vec3 => 2 * MA * ang v ^ (-(p - 3)))
      (g := fun w : Vec3 => ang w ^ 2 * B w), integral_const_mul]

/-- A.e. monotonicity of `QplusENN`: if `0 ≤ g1 ≤ g2` a.e. on `ℝ³`, then `QplusENN g1 g1 v ≤ QplusENN g2 g2 v`
for a.e. `v ∈ ℝ³`. -/
lemma QplusENN_mono_ae {g1 g2 : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hle : ∀ᵐ v : Vec3 ∂volume, g1 v ≤ g2 v) :
    ∀ᵐ v : Vec3 ∂volume, QplusENN g1 g1 v ≤ QplusENN g2 g2 v := by
  let Bad : Set Vec3 := {u : Vec3 | ¬ (g1 u ≤ g2 u)}
  have hBad_m : MeasurableSet Bad := (measurableSet_le hg1_meas hg2_meas).compl
  let indBad : Vec3 → ℝ≥0∞ := Bad.indicator (fun _ => (1 : ℝ≥0∞))
  have hind_m : Measurable indBad := measurable_const.indicator hBad_m
  let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ v' w' => indBad v' + indBad w'
  have hF_m : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2) :=
    (hind_m.comp (measurable_fst.comp measurable_snd)).add (hind_m.comp (measurable_snd.comp measurable_snd))
  have hexch := collision_exchange_lintegral F hF_m
  have hzero_rhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) = 0 := by
    have h1 : ∀ v w : Vec3,
        (∫⁻ _ : Sphere2, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) ∂sphereProb) =
        ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w) := fun v w => by
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [h1]
    have hinner : ∀ᵐ v : Vec3 ∂volume,
        (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * (indBad v + indBad w)) = 0 := by
      filter_upwards [hle] with v hv
      have hv_not : v ∉ Bad := fun hb => hb hv
      have hv0 : indBad v = 0 := Set.indicator_of_notMem hv_not _
      simp_rw [hv0, zero_add]
      have hmw : Measurable (fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * indBad w) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm)).mul hind_m
      rw [lintegral_eq_zero_iff hmw]
      filter_upwards [hle] with w hw
      have hw_not : w ∉ Bad := fun hb => hb hw
      simp [indBad, Set.indicator_of_notMem hw_not]
    rw [lintegral_eq_zero_iff']
    · exact hinner
    · have hm : Measurable (fun p : Vec3 × Vec3 => ENNReal.ofReal ‖p.1 - p.2‖ * (indBad p.1 + indBad p.2)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).norm)).mul
          ((hind_m.comp measurable_fst).add (hind_m.comp measurable_snd))
      exact (hm.lintegral_prod_right' (ν := volume)).aemeasurable
  have hzero_lhs : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) = 0 :=
    hexch.trans hzero_rhs
  have hm_out : Measurable (fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) := by
    have hjoint : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (indBad (vPost q.1.1 q.1.2 q.2.1) + indBad (wPost q.1.1 q.1.2 q.2.1))) := by
      have hv' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    exact (hjoint.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  filter_upwards [(lintegral_eq_zero_iff hm_out).mp hzero_lhs] with v hv
  unfold QplusENN
  have hm_w : Measurable (fun w : Vec3 => ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1)) ∂sphereProb) := by
    have hjoint : Measurable (fun p : Vec3 × Sphere2 =>
        ENNReal.ofReal ‖v - p.1‖ * (indBad (vPost v p.1 p.2.1) + indBad (wPost v p.1 p.2.1))) := by
      have hv' : Measurable (fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1) := by unfold vPost; fun_prop
      have hw' : Measurable (fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1) := by unfold wPost; fun_prop
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hind_m.comp hv').add (hind_m.comp hw'))
    exact hjoint.lintegral_prod_right' (ν := sphereProb)
  refine lintegral_mono_ae ?_
  filter_upwards [(lintegral_eq_zero_iff hm_w).mp hv] with w hw
  have hm_σ : Measurable (fun σ : Sphere2 =>
      ENNReal.ofReal ‖v - w‖ * (indBad (vPost v w σ.1) + indBad (wPost v w σ.1))) := by
    have hv' : Measurable (fun σ : Sphere2 => vPost v w σ.1) := by unfold vPost; fun_prop
    have hw' : Measurable (fun σ : Sphere2 => wPost v w σ.1) := by unfold wPost; fun_prop
    exact measurable_const.mul ((hind_m.comp hv').add (hind_m.comp hw'))
  refine lintegral_mono_ae ?_
  filter_upwards [(lintegral_eq_zero_iff hm_σ).mp hw] with σ hσ
  by_cases hvw : ‖v - w‖ = 0
  · simp [hvw]
  · have hpos : ENNReal.ofReal ‖v - w‖ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvw))).ne'
    have hsum0 : indBad (vPost v w σ.1) + indBad (wPost v w σ.1) = 0 :=
      (mul_eq_zero.mp hσ).resolve_left hpos
    have h1 : indBad (vPost v w σ.1) = 0 := (add_eq_zero.mp hsum0).1
    have h2 : indBad (wPost v w σ.1) = 0 := (add_eq_zero.mp hsum0).2
    have hle1 : g1 (vPost v w σ.1) ≤ g2 (vPost v w σ.1) := by
      by_contra hbad
      have hmem : vPost v w σ.1 ∈ Bad := hbad
      simp [indBad, Set.indicator_of_mem hmem] at h1
    have hle2 : g1 (wPost v w σ.1) ≤ g2 (wPost v w σ.1) := by
      by_contra hbad
      have hmem : wPost v w σ.1 ∈ Bad := hbad
      simp [indBad, Set.indicator_of_mem hmem] at h2
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul hle1 hle2 (hg1_nn _) (hg2_nn _)) (norm_nonneg _))

/-- A.e. monotonicity of Bochner `Qplus` for nonnegative `g1 ≤ᵐ g2` with finite `‖·‖_p`. -/
lemma Qplus_mono_ae {p : ℝ} (hp : 6 < p) {g1 g2 : Vec3 → ℝ}
    (hg1_meas : Measurable g1) (hg2_meas : Measurable g2)
    (hg1_nn : ∀ v, 0 ≤ g1 v) (hg2_nn : ∀ v, 0 ≤ g2 v)
    (hg1_bd : weightedSupENNVel p g1 < ⊤) (hg2_bd : weightedSupENNVel p g2 < ⊤)
    (hle : ∀ᵐ v : Vec3 ∂volume, g1 v ≤ g2 v) :
    ∀ᵐ v : Vec3 ∂volume, Qplus g1 g1 v ≤ Qplus g2 g2 v := by
  have hm_Q : ∀ (a : Vec3 → ℝ), Measurable a → Measurable (QplusENN a a) := by
    intro a ha
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a (vPost q.1.1 q.1.2 q.2.1) * a (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((ha.comp (by fun_prop)).mul (ha.comp (by fun_prop))))
    exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have h1_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN g1 g1 v < ⊤ :=
    ae_lt_top (hm_Q g1 hg1_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hg1_meas hg1_meas hg1_nn hg1_nn hg1_bd hg1_bd).ne
  have h2_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN g2 g2 v < ⊤ :=
    ae_lt_top (hm_Q g2 hg2_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hg2_meas hg2_meas hg2_nn hg2_nn hg2_bd hg2_bd).ne
  filter_upwards [QplusENN_mono_ae hg1_meas hg2_meas hg1_nn hg2_nn hle, h1_fin, h2_fin] with v hv h1 h2
  rw [Qplus_eq_toReal_QplusENN hg1_meas hg1_meas hg1_nn hg1_nn h1,
      Qplus_eq_toReal_QplusENN hg2_meas hg2_meas hg2_nn hg2_nn h2]
  exact ENNReal.toReal_mono h2.ne hv

/-- Symmetric sign function `sgn0(z) = 1` (`z > 0`), `0` (`z = 0`), `-1` (`z < 0`). -/
noncomputable def sgn0 (z : ℝ) : ℝ :=
  posPartDeriv 0 z - posPartDeriv 0 (-z)

lemma sgn0_mul_self (z : ℝ) : sgn0 z * z = |z| := by
  unfold sgn0 posPartDeriv
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < z) := not_lt.mpr hlt.le
    have h2 : z ≠ 0 := hlt.ne
    have h3 : 0 < -z := neg_pos.mpr hlt
    simp [h1, h2, h3, abs_of_neg hlt]
  · simp
  · have h1 : ¬ (0 < -z) := by linarith
    have h2 : -z ≠ 0 := by linarith
    simp [hgt, h1, h2, abs_of_pos hgt]

lemma abs_sgn0_le_one (z : ℝ) : |sgn0 z| ≤ 1 := by
  unfold sgn0 posPartDeriv
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < z) := not_lt.mpr hlt.le
    have h2 : z ≠ 0 := hlt.ne
    have h3 : 0 < -z := neg_pos.mpr hlt
    simp [h1, h2, h3]
  · simp
  · have h1 : ¬ (0 < -z) := by linarith
    have h2 : -z ≠ 0 := by linarith
    simp [hgt, h1, h2]

lemma measurable_sgn0 : Measurable sgn0 := by
  unfold sgn0 posPartDeriv
  have hm1 : Measurable (fun z : ℝ => if (0 : ℝ) < z then (1 : ℝ) else if z = 0 then (1 / 2 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const)
  exact hm1.sub (hm1.comp measurable_neg)

/-- Pointwise a.e. collision difference inequality: for nonnegative measurable `a, b : ℝ³ → ℝ`
with `weightedSupENNVel p ≤ M` (`p > 6`), letting `δ = |a - b|` and `σ = a + b`, for a.e. `v ∈ ℝ³`,
`sgn0 (a v - b v) * (Q a v - Q b v) ≤ Qplus δ σ v - (1/2) δ v ν_σ(v) + (1/2) σ v ν_δ(v)`. -/
lemma sgn0_mul_Q_sub_le_ae
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {a b : Vec3 → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    let δ : Vec3 → ℝ := fun v => |a v - b v|
    let σ : Vec3 → ℝ := fun v => a v + b v
    ∀ᵐ v : Vec3 ∂volume,
      sgn0 (a v - b v) * (Q a v - Q b v) ≤
        Qplus δ σ v - (1 / 2 : ℝ) * (δ v * nu σ v) + (1 / 2 : ℝ) * (σ v * nu δ v) := by
  intro δ σ
  have hδ_meas : Measurable δ := continuous_abs.measurable.comp (ha_meas.sub hb_meas)
  have hσ_meas : Measurable σ := ha_meas.add hb_meas
  have hδ_nn : ∀ v, 0 ≤ δ v := fun v => abs_nonneg _
  have hσ_nn : ∀ v, 0 ≤ σ v := fun v => add_nonneg (ha_nn v) (hb_nn v)
  have hσ_bd : weightedSupENNVel p σ ≤ ENNReal.ofReal (2 * M) := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards
      [ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |a v|)) (μ := volume),
       ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |b v|)) (μ := volume)]
      with v hva hvb
    have ha1 : ang v ^ p * a v ≤ M := by
      rw [abs_of_nonneg (ha_nn v)] at hva
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hva ha_bd)
    have hb1 : ang v ^ p * b v ≤ M := by
      rw [abs_of_nonneg (hb_nn v)] at hvb
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp (le_trans hvb hb_bd)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hσ_nn v)]
    dsimp [σ]; linarith
  have hδ_bd : weightedSupENNVel p δ ≤ ENNReal.ofReal (2 * M) := by
    refine le_trans (essSup_mono_ae (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)) hσ_bd
    rw [abs_of_nonneg (hδ_nn v), abs_of_nonneg (hσ_nn v)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ang_pos v).le p)
    dsimp [δ, σ]
    exact abs_le.mpr ⟨by linarith [ha_nn v, hb_nn v], by linarith [ha_nn v, hb_nn v]⟩
  have hm_Q : ∀ (u1 u2 : Vec3 → ℝ), Measurable u1 → Measurable u2 → Measurable (QplusENN u1 u2) := by
    intro u1 u2 h1 h2
    have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (u1 (vPost q.1.1 q.1.2 q.2.1) * u2 (wPost q.1.1 q.1.2 q.2.1)))) := by
      unfold vPost wPost
      exact ENNReal.measurable_ofReal.comp
        ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
          ((h1.comp (by fun_prop)).mul (h2.comp (by fun_prop))))
    exact (hm1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := volume)
  have ha_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN a a v < ⊤ :=
    ae_lt_top (hm_Q a a ha_meas ha_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp ha_meas ha_meas ha_nn ha_nn
        (lt_of_le_of_lt ha_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt ha_bd ENNReal.ofReal_lt_top)).ne
  have hb_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN b b v < ⊤ :=
    ae_lt_top (hm_Q b b hb_meas hb_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hb_meas hb_meas hb_nn hb_nn
        (lt_of_le_of_lt hb_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt hb_bd ENNReal.ofReal_lt_top)).ne
  have hδσ_fin : ∀ᵐ v : Vec3 ∂volume, QplusENN δ σ v < ⊤ :=
    ae_lt_top (hm_Q δ σ hδ_meas hσ_meas)
      (lintegral_QplusENN_lt_top_of_weightedSup hp hδ_meas hσ_meas hδ_nn hσ_nn
        (lt_of_le_of_lt hδ_bd ENNReal.ofReal_lt_top) (lt_of_le_of_lt hσ_bd ENNReal.ofReal_lt_top)).ne
  have hnu_int : ∀ (u : Vec3 → ℝ) (Mu : ℝ), 0 ≤ Mu → Measurable u → (∀ w, 0 ≤ u w) →
      weightedSupENNVel p u ≤ ENNReal.ofReal Mu → ∀ v : Vec3,
      Integrable (fun w : Vec3 => ‖v - w‖ * u w) volume := by
    intro u Mu hMu hu_m hu_nn hu_bd v
    have hu_ae : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * u w ≤ Mu := by
      filter_upwards [ae_le_essSup (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |u w|)) (μ := volume)]
        with w hw
      rw [abs_of_nonneg (hu_nn w)] at hw
      exact (ENNReal.ofReal_le_ofReal_iff hMu).mp (le_trans hw hu_bd)
    refine ((integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul (2 * ang v * Mu)).mono'
      (((measurable_const.sub measurable_id).norm).mul hu_m).aestronglyMeasurable ?_
    filter_upwards [hu_ae] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu_nn w))]
    have huw : u w ≤ Mu * ang w ^ (-p) := by
      have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact hw
    have hang1 : ang w * ang w ^ (-p) = ang w ^ (-(p - 1)) := by
      rw [← Real.rpow_one_add' (ang_pos w).le (by linarith : (1 : ℝ) + -p ≠ 0)]; ring_nf
    calc ‖v - w‖ * u w ≤ (2 * ang v * ang w) * (Mu * ang w ^ (-p)) :=
          mul_le_mul (norm_sub_le_two_ang_mul v w) huw (hu_nn w)
            (by have := ang_pos v; have := ang_pos w; positivity)
      _ = (2 * ang v * Mu) * (ang w * ang w ^ (-p)) := by ring
      _ = (2 * ang v * Mu) * ang w ^ (-(p - 1)) := by rw [hang1]
  filter_upwards [ha_fin, hb_fin, hδσ_fin] with v hva hvb hvδσ
  have hgain_bound : |Qplus a a v - Qplus b b v| ≤ Qplus δ σ v := by
    let mkF : (Vec3 → ℝ) → (Vec3 → ℝ) → Vec3 × Sphere2 → ℝ := fun u1 u2 q =>
      ‖v - q.1‖ * (u1 (vPost v q.1 q.2.1) * u2 (wPost v q.1 q.2.1))
    have hmk_int : ∀ (u1 u2 : Vec3 → ℝ), Measurable u1 → Measurable u2 →
        (∀ w, 0 ≤ u1 w) → (∀ w, 0 ≤ u2 w) → QplusENN u1 u2 v < ⊤ →
        Integrable (mkF u1 u2) ((volume : Measure Vec3).prod sphereProb) := by
      intro u1 u2 h1 h2 hn1 hn2 hfin
      have hm : Measurable (mkF u1 u2) := by
        dsimp only [mkF]; unfold vPost wPost
        exact (by fun_prop : Measurable fun q : Vec3 × Sphere2 => ‖v - q.1‖).mul
          ((h1.comp (by fun_prop)).mul (h2.comp (by fun_prop)))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hnorm : ∀ q : Vec3 × Sphere2, ‖mkF u1 u2 q‖ₑ = ENNReal.ofReal (mkF u1 u2 q) := fun q =>
        Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (mul_nonneg (hn1 _) (hn2 _)))
      simp_rw [hnorm]
      rw [MeasureTheory.lintegral_prod (fun q : Vec3 × Sphere2 => ENNReal.ofReal (mkF u1 u2 q))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      exact hfin
    have hFaa := hmk_int a a ha_meas ha_meas ha_nn ha_nn hva
    have hFbb := hmk_int b b hb_meas hb_meas hb_nn hb_nn hvb
    have hFδσ := hmk_int δ σ hδ_meas hσ_meas hδ_nn hσ_nn hvδσ
    have hvσδ : QplusENN σ δ v < ⊤ := by rwa [QplusENN_symm δ σ v]
    have hFσδ := hmk_int σ δ hσ_meas hδ_meas hσ_nn hδ_nn hvσδ
    have hQeq : ∀ (u1 u2 : Vec3 → ℝ), Integrable (mkF u1 u2) ((volume : Measure Vec3).prod sphereProb) →
        Qplus u1 u2 v = ∫ q : Vec3 × Sphere2, mkF u1 u2 q ∂((volume : Measure Vec3).prod sphereProb) :=
      fun u1 u2 hint => (integral_prod _ hint).symm
    rw [hQeq a a hFaa, hQeq b b hFbb, ← integral_sub hFaa hFbb]
    have hsymm : Qplus σ δ v = Qplus δ σ v := by
      rw [Qplus_eq_toReal_QplusENN hσ_meas hδ_meas hσ_nn hδ_nn hvσδ,
          Qplus_eq_toReal_QplusENN hδ_meas hσ_meas hδ_nn hσ_nn hvδσ,
          QplusENN_symm δ σ v]
    have hrhs_eq : Qplus δ σ v =
        ∫ q : Vec3 × Sphere2, ((1 / 2 : ℝ) * mkF δ σ q + (1 / 2 : ℝ) * mkF σ δ q)
          ∂((volume : Measure Vec3).prod sphereProb) := by
      rw [integral_add (hFδσ.const_mul _) (hFσδ.const_mul _),
          integral_const_mul, integral_const_mul,
          ← hQeq δ σ hFδσ, ← hQeq σ δ hFσδ, hsymm]
      ring
    rw [hrhs_eq]
    calc |∫ q : Vec3 × Sphere2, (mkF a a q - mkF b b q) ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ q : Vec3 × Sphere2, |mkF a a q - mkF b b q| ∂((volume : Measure Vec3).prod sphereProb) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q : Vec3 × Sphere2, ((1 / 2 : ℝ) * mkF δ σ q + (1 / 2 : ℝ) * mkF σ δ q)
            ∂((volume : Measure Vec3).prod sphereProb) := by
          refine integral_mono (hFaa.sub hFbb).abs ((hFδσ.const_mul _).add (hFσδ.const_mul _)) fun q => ?_
          dsimp only [mkF, δ, σ]
          have hid : a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1) -
              b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1) =
              (1 / 2 : ℝ) * ((a (vPost v q.1 q.2.1) - b (vPost v q.1 q.2.1)) *
                  (a (wPost v q.1 q.2.1) + b (wPost v q.1 q.2.1)) +
                (a (vPost v q.1 q.2.1) + b (vPost v q.1 q.2.1)) *
                  (a (wPost v q.1 q.2.1) - b (wPost v q.1 q.2.1))) := by ring
          have hfact : ‖v - q.1‖ * (a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1)) -
              ‖v - q.1‖ * (b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1)) =
              ‖v - q.1‖ * (a (vPost v q.1 q.2.1) * a (wPost v q.1 q.2.1) -
                b (vPost v q.1 q.2.1) * b (wPost v q.1 q.2.1)) := by ring
          rw [hfact, abs_mul, abs_of_nonneg (norm_nonneg _), hid, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have htri := abs_add_le
            ((a (vPost v q.1 q.2.1) - b (vPost v q.1 q.2.1)) * (a (wPost v q.1 q.2.1) + b (wPost v q.1 q.2.1)))
            ((a (vPost v q.1 q.2.1) + b (vPost v q.1 q.2.1)) * (a (wPost v q.1 q.2.1) - b (wPost v q.1 q.2.1)))
          rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (ha_nn _) (hb_nn _)),
              abs_of_nonneg (add_nonneg (ha_nn _) (hb_nn _))] at htri
          nlinarith [norm_nonneg (v - q.1)]
  have hnu_a := hnu_int a M hM ha_meas ha_nn ha_bd v
  have hnu_b := hnu_int b M hM hb_meas hb_nn hb_bd v
  have hnu_add : nu σ v = nu a v + nu b v := by
    unfold nu; dsimp [σ]
    have hrew : (fun w : Vec3 => ‖v - w‖ * (a w + b w)) = fun w => ‖v - w‖ * a w + ‖v - w‖ * b w := by
      ext w; ring
    rw [hrew, integral_add hnu_a hnu_b]
  have hnu_sub_abs : |nu a v - nu b v| ≤ nu δ v := by
    unfold nu; dsimp [δ]
    rw [← integral_sub hnu_a hnu_b]
    calc |∫ w : Vec3, (‖v - w‖ * a w - ‖v - w‖ * b w)|
        ≤ ∫ w : Vec3, |‖v - w‖ * a w - ‖v - w‖ * b w| := abs_integral_le_integral_abs
      _ = ∫ w : Vec3, ‖v - w‖ * |a w - b w| := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
  have hloss_id : a v * nu a v - b v * nu b v =
      (1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v)) := by
    rw [hnu_add]; dsimp [σ]; ring
  have hgain_term : sgn0 (a v - b v) * (Qplus a a v - Qplus b b v) ≤ Qplus δ σ v := by
    calc sgn0 (a v - b v) * (Qplus a a v - Qplus b b v)
        ≤ |sgn0 (a v - b v) * (Qplus a a v - Qplus b b v)| := le_abs_self _
      _ = |sgn0 (a v - b v)| * |Qplus a a v - Qplus b b v| := abs_mul _ _
      _ ≤ 1 * Qplus δ σ v :=
          mul_le_mul (abs_sgn0_le_one _) hgain_bound (abs_nonneg _) zero_le_one
      _ = Qplus δ σ v := one_mul _
  have hloss_term : -(sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) ≤ σ v * nu δ v := by
    calc -(sgn0 (a v - b v) * (σ v * (nu a v - nu b v)))
        ≤ |-(sgn0 (a v - b v) * (σ v * (nu a v - nu b v)))| := le_abs_self _
      _ = |sgn0 (a v - b v)| * (σ v * |nu a v - nu b v|) := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hσ_nn v)]
      _ ≤ 1 * (σ v * nu δ v) :=
          mul_le_mul (abs_sgn0_le_one _) (mul_le_mul_of_nonneg_left hnu_sub_abs (hσ_nn v))
            (mul_nonneg (hσ_nn v) (abs_nonneg _)) zero_le_one
      _ = σ v * nu δ v := one_mul _
  have hQ_sub : Q a v - Q b v = (Qplus a a v - Qplus b b v) - (a v * nu a v - b v * nu b v) := by
    unfold Q; ring
  rw [hQ_sub, mul_sub, hloss_id]
  have hsgn_mul : sgn0 (a v - b v) * ((1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v))) =
      (1 / 2 : ℝ) * (δ v * nu σ v) + (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by
    have h1 := sgn0_mul_self (a v - b v)
    dsimp [δ]
    calc sgn0 (a v - b v) * ((1 / 2 : ℝ) * ((a v - b v) * nu σ v + σ v * (nu a v - nu b v)))
        = (1 / 2 : ℝ) * ((sgn0 (a v - b v) * (a v - b v)) * nu σ v) +
          (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by ring
      _ = (1 / 2 : ℝ) * (|a v - b v| * nu σ v) +
          (1 / 2 : ℝ) * (sgn0 (a v - b v) * (σ v * (nu a v - nu b v))) := by rw [h1]
  linarith

/-- Helper: four-term `lintegral` sum bound on `Vec3` from `integrable_mul_Qplus_and_loss`. -/
lemma lintegral_ang_sq_Q_majorant_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {a b : Vec3 → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_bd : weightedSupENNVel p a ≤ ENNReal.ofReal M)
    (hb_bd : weightedSupENNVel p b ≤ ENNReal.ofReal M) :
    let Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v))) ≤
      4 * (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) := by
  intro Ip
  let ψ : Vec3 → ℝ := fun v => ang v ^ 2
  have hψ_m : Measurable ψ := measurable_ang.pow_const 2
  have hψ_bd : ∀ v, |ψ v| ≤ 1 * ang v ^ 2 := fun v => by
    dsimp [ψ]; rw [abs_of_nonneg (sq_nonneg (ang v)), one_mul]
  obtain ⟨_, _, hfg, hfl⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    ha_meas ha_meas hψ_m ha_nn ha_nn ha_bd ha_bd hψ_bd
  obtain ⟨_, _, hgg, hgl⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    hb_meas hb_meas hψ_m hb_nn hb_nn hb_bd hb_bd hψ_bd
  let f1 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * Qplus a a v)
  let f2 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * (a v * nu a v))
  let f3 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * Qplus b b v)
  let f4 : Vec3 → ℝ≥0∞ := fun v => ENNReal.ofReal (|ψ v| * (b v * nu b v))
  have hmQ : ∀ (u : Vec3 → ℝ), Measurable u → Measurable (fun v => Qplus u u v) := fun u hu => by
    have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (u (vPost q.1.1 q.1.2 q.2.1) * u (wPost q.1.1 q.1.2 q.2.1))) := by
      unfold vPost wPost
      exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((hu.comp (by fun_prop)).mul (hu.comp (by fun_prop)))
    exact h1.stronglyMeasurable.integral_prod_right.integral_prod_right.measurable
  have hmnu : ∀ (u : Vec3 → ℝ), Measurable u → Measurable (fun v => nu u v) := fun u hu => by
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * u q.2) :=
      ((measurable_fst.sub measurable_snd).norm).mul (hu.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right.measurable
  have ha1 : Measurable f1 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hmQ a ha_meas))
  have ha2 : Measurable f2 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (ha_meas.mul (hmnu a ha_meas)))
  have ha3 : Measurable f3 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hmQ b hb_meas))
  have ha4 : Measurable f4 := ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hψ_m).mul (hb_meas.mul (hmnu b hb_meas)))
  have hpt : ∀ v : Vec3,
      ENNReal.ofReal (ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v)) =
      ((f1 v + f2 v) + f3 v) + f4 v := by
    intro v
    have h1 : 0 ≤ ang v ^ 2 * Qplus a a v :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (ha_nn _) (ha_nn _)))
    have h2 : 0 ≤ ang v ^ 2 * (a v * nu a v) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (ha_nn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (ha_nn _)))
    have h3 : 0 ≤ ang v ^ 2 * Qplus b b v :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun w => integral_nonneg fun σ =>
        mul_nonneg (norm_nonneg _) (mul_nonneg (hb_nn _) (hb_nn _)))
    have h4 : 0 ≤ ang v ^ 2 * (b v * nu b v) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hb_nn _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hb_nn _)))
    dsimp only [f1, f2, f3, f4, ψ]
    simp only [abs_of_nonneg (sq_nonneg (ang v))]
    rw [show ang v ^ 2 * (Qplus a a v + a v * nu a v + Qplus b b v + b v * nu b v) =
        ((ang v ^ 2 * Qplus a a v + ang v ^ 2 * (a v * nu a v)) + ang v ^ 2 * Qplus b b v) +
        ang v ^ 2 * (b v * nu b v) by ring]
    rw [ENNReal.ofReal_add (by linarith) h4, ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add h1 h2]
  simp_rw [hpt]
  have ha12 : Measurable (fun v => f1 v + f2 v) := ha1.add ha2
  have ha123 : Measurable (fun v => f1 v + f2 v + f3 v) := ha12.add ha3
  rw [lintegral_add_left ha123, lintegral_add_left ha12, lintegral_add_left ha1]
  have hsum := add_le_add (add_le_add (add_le_add hfg hfl) hgg) hgl
  calc ((∫⁻ v, f1 v) + ∫⁻ v, f2 v) + (∫⁻ v, f3 v) + ∫⁻ v, f4 v
      ≤ (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip + ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) +
          ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip + ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip := hsum
    _ = 4 * (ENNReal.ofReal (2 * 1 * M * M) * Ip * Ip) := by ring

/-! ### 3. Exact Duhamel equivalence along characteristics and Gaussian/barrier algebra -/

/-- If `g` satisfies the Duhamel integral identity on `[0, t]`
with `N ≥ 0` and `N, P` interval-integrable on `[0, t]`, then `g` satisfies the mild equation
`g t = g0 + ∫_0^t (P s - N s * g s) ds`. -/
theorem ac_of_duhamel_eq {t g0 : ℝ} (ht : 0 ≤ t)
    {g P N : ℝ → ℝ}
    (hN_nn : ∀ τ ∈ Icc (0 : ℝ) t, 0 ≤ N τ)
    (hN_int : IntervalIntegrable N volume 0 t)
    (hP_int : IntervalIntegrable P volume 0 t)
    (hg : ∀ s ∈ Icc (0 : ℝ) t,
      g s = g0 * Real.exp (-(∫ τ in Icc (0 : ℝ) s, N τ)) +
        ∫ r in Icc (0 : ℝ) s, Real.exp (-(∫ τ in Icc r s, N τ)) * P r) :
    IntervalIntegrable (fun s => N s * g s) volume 0 t ∧
    g t = g0 + ∫ s in (0 : ℝ)..t, (P s - N s * g s) := by
  let E : ℝ → ℝ := fun s => ∫ τ in (0 : ℝ)..s, N τ
  let u : ℝ → ℝ := fun s => Real.exp (-E s)
  let z : ℝ → ℝ := fun s => g0 + ∫ r in (0 : ℝ)..s, Real.exp (E r) * P r
  have hE_nn : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ E s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun τ hτ => hN_nn τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
  have hE_split : ∀ r s : ℝ, r ∈ Icc (0 : ℝ) s → s ∈ Icc (0 : ℝ) t → E s - E r = ∫ τ in Icc r s, N τ := by
    intro r s hr hs
    have h1 : IntervalIntegrable N volume 0 r :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.1]; exact Icc_subset_Icc_right (le_trans hr.2 hs.2))
    have h2 : IntervalIntegrable N volume r s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.2]; exact Icc_subset_Icc hr.1 hs.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le hr.2, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hadd
    dsimp [E]; linarith
  have hE_le : ∀ s ∈ Icc (0 : ℝ) t, E s ≤ E t := fun s hs => by
    have hsub := hE_split s t ⟨hs.1, hs.2⟩ ⟨ht, le_rfl⟩
    have hnn : 0 ≤ ∫ τ in Icc s t, N τ :=
      setIntegral_nonneg measurableSet_Icc fun τ hτ => hN_nn τ ⟨le_trans hs.1 hτ.1, hτ.2⟩
    linarith
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) t) := by
    have hN_on : IntegrableOn N (uIcc (0 : ℝ) t) volume := by
      rwa [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have := intervalIntegral.continuousOn_primitive_interval hN_on
    rwa [uIcc_of_le ht] at this
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) t) :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn hE_cont
  have hz'_int : IntervalIntegrable (fun r => Real.exp (E r) * P r) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hP_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hP_int
    refine (hP_on.norm.const_mul (Real.exp (E t))).mono'
      (((Real.continuous_exp.comp_continuousOn hE_cont).aestronglyMeasurable measurableSet_Icc).mul
        hP_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hE_le r hr)) (norm_nonneg _)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) t, u s = u 0 + ∫ τ in (0 : ℝ)..s, -(N τ * u τ) := by
    intro s hs
    have hE_s_int : IntervalIntegrable N volume 0 s :=
      hN_int.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hcomp := ac_comp_sub_eq_integral (a := 0) (t := s) (c := 1) (B := E t + 1)
      hs.1 zero_lt_one (by linarith [hE_nn t ⟨ht, le_rfl⟩])
      (g := fun r => E r + 1) (q := N)
      (Ψ := fun w => Real.exp (-(w - 1))) (Ψ' := fun w => -Real.exp (-(w - 1)))
      hE_s_int (fun r _ => by dsimp [E]; simp [add_comm])
      (fun r hr => ⟨by linarith [hE_nn r ⟨hr.1, le_trans hr.2 hs.2⟩],
                    by linarith [hE_le r ⟨hr.1, le_trans hr.2 hs.2⟩]⟩)
      (fun w _ => by
        have h1 : HasDerivAt (fun x : ℝ => -(x - 1)) (-1) w := ((hasDerivAt_id w).sub_const 1).neg
        simpa [mul_neg, mul_one] using h1.exp)
      ((Real.continuous_exp.comp (continuous_neg.comp (continuous_id.sub continuous_const))).neg).continuousOn
    have hrew : (fun τ => -Real.exp (-(E τ + 1 - 1)) * N τ) = fun τ => -(N τ * u τ) := by
      ext τ; simp [u, mul_comm]
    rw [hrew] at hcomp; simp only [add_sub_cancel_right] at hcomp
    change u s - Real.exp (-E 0) = ∫ τ in (0 : ℝ)..s, -(N τ * u τ) at hcomp
    linarith
  have hu'_int : IntervalIntegrable (fun τ => -(N τ * u τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
    refine (hN_on.norm.const_mul 1).mono'
      ((hN_on.aestronglyMeasurable.mul (hu_cont.aestronglyMeasurable measurableSet_Icc)).neg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    have hle1 : Real.exp (-E τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hE_nn τ hτ])
    nlinarith [norm_nonneg (N τ)]
  have hg_eq_zu : ∀ s ∈ Icc (0 : ℝ) t, g s = z s * u s := by
    intro s hs
    rw [hg s hs]
    have hEs_Icc : E s = ∫ τ in Icc (0 : ℝ) s, N τ := by
      dsimp [E]; rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    dsimp only [z, u]
    rw [add_mul, hEs_Icc, intervalIntegral.integral_of_le hs.1,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [← hEs_Icc, mul_right_comm, ← Real.exp_add, show E r + -E s = -(E s - E r) by ring,
        hE_split r s hr hs]
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) t) := by
    have hz'_on : IntegrableOn (fun r => Real.exp (E r) * P r) (uIcc (0 : ℝ) t) volume := by
      rwa [uIcc_of_le ht, ← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hprim := intervalIntegral.continuousOn_primitive_interval hz'_on
    rw [uIcc_of_le ht] at hprim
    exact continuousOn_const.add hprim
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) t) :=
    (hz_cont.mul hu_cont).congr fun s hs => hg_eq_zu s hs
  have hNg_int : IntervalIntegrable (fun s => N s * g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    have hN_on := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hN_int
    refine (hN_on.norm.const_mul (max Mg 0)).mono'
      (hN_on.aestronglyMeasurable.mul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (hMg s hs) (le_max_left _ _)) (norm_nonneg _)
  have hz_eq : ∀ s ∈ Icc (0 : ℝ) t, z s = z 0 + ∫ r in (0 : ℝ)..s, Real.exp (E r) * P r := fun s _ => by
    simp [z]
  have hprod := ac_prod_sub_eq_integral ht hz'_int hu'_int hz_eq hu_eq
  have hz0 : z 0 = g0 := by simp [z]
  have hu0 : u 0 = 1 := by simp [u, E]
  rw [hz0, hu0, mul_one, ← hg_eq_zu t ⟨ht, le_rfl⟩] at hprod
  have hcongr : EqOn (fun s => Real.exp (E s) * P s * u s + z s * -(N s * u s))
      (fun s => P s - N s * g s) (uIcc (0 : ℝ) t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    have hexp : Real.exp (E s) * u s = 1 := by
      change Real.exp (E s) * Real.exp (-E s) = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hg_eq_zu s hs]
    calc Real.exp (E s) * P s * u s + z s * -(N s * u s)
        = (Real.exp (E s) * u s) * P s - N s * (z s * u s) := by ring
      _ = P s - N s * (z s * u s) := by rw [hexp, one_mul]
  rw [intervalIntegral.integral_congr hcongr] at hprod
  exact ⟨hNg_int, by linarith⟩

/-! ### 4. Integrals with a parameter -/

/-- Measurability of a parameter-dependent set integral over `Icc (a x) (b x)`. -/
lemma measurable_setIntegral_Icc {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} {F : α × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hF : Measurable F) :
    Measurable (fun x : α => ∫ τ in Icc (a x) (b x), F (x, τ)) := by
  have hrew : (fun x : α => ∫ τ in Icc (a x) (b x), F (x, τ)) =
      fun x => ∫ τ : ℝ, ({p : α × ℝ | a p.1 ≤ p.2 ∧ p.2 ≤ b p.1}).indicator F (x, τ) := by
    ext x
    rw [← integral_indicator measurableSet_Icc]
    congr 1
  rw [hrew]
  have hS : MeasurableSet {p : α × ℝ | a p.1 ≤ p.2 ∧ p.2 ≤ b p.1} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  exact (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

end BoltzmannRelaxation
