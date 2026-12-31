-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the quadratic errors where the density is bounded from below

Weighted integrals of functions with a finite norm, the bilinear collision integral tested with a function that grows
like `⟨v⟩^m`, the moments of a Maxwellian and its dependence on the parameters.
-/

namespace GasFollowsEuler.ErrDenseAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Functions with a finite norm -/

/-- `|h| ≤ K ⟨v⟩^{-p}` almost everywhere. -/
structure PBd (p K : ℝ) (h : Vec3 → ℝ) : Prop where
  meas : Measurable h
  bd : ∀ᵐ v : Vec3 ∂volume, |h v| ≤ K * ang v ^ (-p)

lemma measurable_ang : Measurable ang := by unfold ang angR; fun_prop

lemma continuous_ang : Continuous ang := by unfold ang angR; fun_prop

lemma ang_rpow_nonneg (v : Vec3) (k : ℝ) : 0 ≤ ang v ^ k := Real.rpow_nonneg (ang_pos v).le k

lemma PBd.of_adm {p W : ℝ} {g : Vec3 → ℝ} (hW : 0 ≤ W) (hg : VelAdm p W g) : PBd p W g := by
  refine ⟨hg.meas, ?_⟩
  have hess : ∀ᵐ v : Vec3 ∂volume, ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    exact ae_le_essSup (by isBoundedDefault)
  filter_upwards [hess] with v hv
  have h1 := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  have ha : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha]
  linarith

lemma PBd.mono {p K K' : ℝ} {g : Vec3 → ℝ} (h : PBd p K g) (hK : K ≤ K') : PBd p K' g := by
  refine ⟨h.meas, ?_⟩
  filter_upwards [h.bd] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right hK (ang_rpow_nonneg v _))

lemma PBd.sup_lt_top {p K : ℝ} {g : Vec3 → ℝ} (h : PBd p K g) : weightedSupENNVel p g < ⊤ := by
  unfold weightedSupENNVel
  refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal K) ?_) ENNReal.ofReal_lt_top
  filter_upwards [h.bd] with v hv
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha] at hv
  linarith

lemma PBd.add {p K K' : ℝ} {g h : Vec3 → ℝ} (hg : PBd p K g) (hh : PBd p K' h) :
    PBd p (K + K') (fun v => g v + h v) := by
  refine ⟨hg.meas.add hh.meas, ?_⟩
  filter_upwards [hg.bd, hh.bd] with v h1 h2
  calc |g v + h v| ≤ |g v| + |h v| := abs_add_le _ _
    _ ≤ K * ang v ^ (-p) + K' * ang v ^ (-p) := add_le_add h1 h2
    _ = _ := by ring

lemma PBd.sub {p K K' : ℝ} {g h : Vec3 → ℝ} (hg : PBd p K g) (hh : PBd p K' h) :
    PBd p (K + K') (fun v => g v - h v) := by
  refine ⟨hg.meas.sub hh.meas, ?_⟩
  filter_upwards [hg.bd, hh.bd] with v h1 h2
  calc |g v - h v| ≤ |g v| + |h v| := abs_sub _ _
    _ ≤ K * ang v ^ (-p) + K' * ang v ^ (-p) := add_le_add h1 h2
    _ = _ := by ring

lemma PBd.weighted_le {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ k * |g v| ≤ K * ang v ^ (-(p - k)) := by
  filter_upwards [hg.bd] with v hv
  calc ang v ^ k * |g v| ≤ ang v ^ k * (K * ang v ^ (-p)) :=
        mul_le_mul_of_nonneg_left hv (ang_rpow_nonneg v k)
    _ = K * (ang v ^ k * ang v ^ (-p)) := by ring
    _ = K * ang v ^ (-(p - k)) := by
        rw [← Real.rpow_add (ang_pos v)]; congr 2; ring

lemma PBd.integrable {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) :
    Integrable (fun v => ang v ^ k * |g v|) volume := by
  refine ((integrable_ang_rpow_neg (α := p - k) (by linarith)).const_mul K).mono' ?_ ?_
  · exact ((measurable_ang.pow_const k).mul (continuous_abs.measurable.comp hg.meas)).aestronglyMeasurable
  · filter_upwards [hg.weighted_le (k := k)] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (ang_rpow_nonneg v k) (abs_nonneg _))]
    exact hv

lemma PBd.wInt_le {p K k : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) :
    wInt k g ≤ K * ∫ v : Vec3, ang v ^ (-(p - k)) := by
  unfold wInt
  rw [← integral_const_mul]
  exact integral_mono_ae (hg.integrable hk)
    ((integrable_ang_rpow_neg (α := p - k) (by linarith)).const_mul K) hg.weighted_le

lemma wInt_nonneg (k : ℝ) (g : Vec3 → ℝ) : 0 ≤ wInt k g :=
  integral_nonneg fun v => mul_nonneg (ang_rpow_nonneg v k) (abs_nonneg _)

lemma PBd.wInt_mono {p K k k' : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hk : k' < p - 3) (hkk : k ≤ k') :
    wInt k g ≤ wInt k' g := by
  unfold wInt
  refine integral_mono (hg.integrable (lt_of_le_of_lt hkk hk)) (hg.integrable hk) fun v => ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hkk) (abs_nonneg _)

/-- A function with a finite norm times a function that grows at most like `⟨v⟩^k`. -/
lemma PBd.integrable_mul {p K k Φ : ℝ} {g P : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3) (hP : Measurable P)
    (hPb : ∀ v, |P v| ≤ Φ * ang v ^ k) : Integrable (fun v => g v * P v) volume := by
  refine ((hg.integrable hk).const_mul Φ).mono' (hg.meas.mul hP).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |g v| * |P v| ≤ |g v| * (Φ * ang v ^ k) := mul_le_mul_of_nonneg_left (hPb v) (abs_nonneg _)
    _ = _ := by ring

lemma PBd.abs_integral_mul_le {p K k Φ : ℝ} {g P : Vec3 → ℝ} (hg : PBd p K g) (hk : k < p - 3)
    (hPb : ∀ v, |P v| ≤ Φ * ang v ^ k) : |∫ v, g v * P v| ≤ Φ * wInt k g := by
  unfold wInt
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hg.integrable hk).const_mul Φ) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |g v| * |P v| ≤ |g v| * (Φ * ang v ^ k) := mul_le_mul_of_nonneg_left (hPb v) (abs_nonneg _)
    _ = _ := by ring

/-! ### The bilinear collision integral -/

/-- The exchange of the velocities before and after the collision, on the product measure. -/
lemma exchange_collMeasure (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞)
    (hF : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2)) :
    (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) ∂collMeasure) =
      ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        F (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2 ∂collMeasure := by
  have h0 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖) := by fun_prop
  have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1)) := by
    have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ((q.1.1, q.1.2), (vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1))) := by
      unfold vPost wPost; fun_prop
    exact h0.mul (hF.comp h2)
  have h1' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
        F (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2) := by
    have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ((vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1), (q.1.1, q.1.2))) := by
      unfold vPost wPost; fun_prop
    exact h0.mul (hF.comp h2)
  unfold collMeasure
  rw [lintegral_prod _ h1.aemeasurable, lintegral_prod _ h1'.aemeasurable,
    lintegral_prod _ h1.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ h1'.lintegral_prod_right'.aemeasurable]
  exact collision_exchange_lintegral F hF

/-- The loss part of the collision integral, tested with `ψ`. -/
noncomputable def lossI (ψ h k : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * ψ q.1.1

/-- The gain part of the collision integral, tested with `ψ`. -/
noncomputable def gainI (ψ h k : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * k (wPost q.1.1 q.1.2 q.2.1)) * ψ q.1.1

lemma ang_vPost_le (v w : Vec3) (σ : Sphere2) : ang (vPost v w σ.1) ≤ ang v * ang w := by
  have h := ang_vPost_sq_le v w σ
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg (ang_pos v).le (ang_pos w).le)
where
  le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
    exact abs_le_of_sq_le_sq' h hb |>.2

lemma lossW_integrable {p K₁ K₂ m Ψ : ℝ} {h k : Vec3 → ℝ} (hh : PBd p K₁ h) (hk : PBd p K₂ k)
    (hm : m + 1 < p - 3) (Θ : (Vec3 × Vec3) × Sphere2 → ℝ) (hΘ : Measurable Θ)
    (hΘb : ∀ q, |Θ q| ≤ Ψ * (ang q.1.1 ^ m * ang q.1.2 ^ m)) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * Θ q) collMeasure ∧
      (∫ q : (Vec3 × Vec3) × Sphere2, ‖‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * Θ q‖ ∂collMeasure) ≤
        2 * Ψ * (wInt (m + 1) h * wInt (m + 1) k) := by
  have hdom : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      2 * Ψ * ((ang q.1.1 ^ (m + 1) * |h q.1.1|) * (ang q.1.2 ^ (m + 1) * |k q.1.2|))) collMeasure :=
    (((hh.integrable hm).mul_prod (hk.integrable hm)).comp_fst sphereProb).const_mul _
  have hle : ∀ q : (Vec3 × Vec3) × Sphere2, ‖‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * Θ q‖ ≤
      2 * Ψ * ((ang q.1.1 ^ (m + 1) * |h q.1.1|) * (ang q.1.2 ^ (m + 1) * |k q.1.2|)) := by
    intro q
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have h1 := norm_sub_le_two_ang_mul q.1.1 q.1.2
    have h2 := hΘb q
    have ha := (ang_pos q.1.1).le
    have hb := (ang_pos q.1.2).le
    calc ‖q.1.1 - q.1.2‖ * (|h q.1.1| * |k q.1.2|) * |Θ q| ≤
          (2 * ang q.1.1 * ang q.1.2) * (|h q.1.1| * |k q.1.2|) *
            (Ψ * (ang q.1.1 ^ m * ang q.1.2 ^ m)) := by gcongr
      _ = _ := by
        rw [Real.rpow_add (ang_pos _), Real.rpow_add (ang_pos _), Real.rpow_one, Real.rpow_one]; ring
  have hmeas : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * Θ q) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      ((hh.meas.comp (measurable_fst.comp measurable_fst)).mul
        (hk.meas.comp (measurable_snd.comp measurable_fst)))).mul hΘ
  have hint := hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hint, (integral_mono hint.norm hdom hle).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  unfold collMeasure
  rw [integral_prod _ (((hh.integrable hm).mul_prod (hk.integrable hm)).comp_fst sphereProb)]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_prod_mul (fun v => ang v ^ (m + 1) * |h v|) (fun v => ang v ^ (m + 1) * |k v|)

section Collision

variable {p K₁ K₂ m Ψ : ℝ} {h k ψ : Vec3 → ℝ}

lemma lossI_integrable (hh : PBd p K₁ h) (hk : PBd p K₂ k) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    Integrable (lossI ψ h k) collMeasure ∧
      (∫ q, ‖lossI ψ h k q‖ ∂collMeasure) ≤ 2 * Ψ * (wInt (m + 1) h * wInt (m + 1) k) := by
  refine lossW_integrable hh hk hm (fun q => ψ q.1.1) (hψ.comp (measurable_fst.comp measurable_fst)) ?_
  intro q
  refine (hψb _).trans (mul_le_mul_of_nonneg_left ?_ hΨ)
  exact le_mul_of_one_le_right (ang_rpow_nonneg _ _) (Real.one_le_rpow (one_le_ang _) hm0)

lemma gainI_integrable (hh : PBd p K₁ h) (hk : PBd p K₂ k) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    Integrable (gainI ψ h k) collMeasure ∧
      (∫ q, ‖gainI ψ h k q‖ ∂collMeasure) ≤ 2 * Ψ * (wInt (m + 1) h * wInt (m + 1) k) := by
  have hvP : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
    unfold vPost; fun_prop
  have hwP : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by
    unfold wPost; fun_prop
  obtain ⟨hI, hB⟩ := lossW_integrable hh hk hm (fun q => ψ (vPost q.1.1 q.1.2 q.2.1)) (hψ.comp hvP) (by
    intro q
    refine (hψb _).trans (mul_le_mul_of_nonneg_left ?_ hΨ)
    rw [← Real.mul_rpow (ang_pos _).le (ang_pos _).le]
    exact Real.rpow_le_rpow (ang_pos _).le (ang_vPost_le _ _ _) hm0)
  have hmeas : Measurable (gainI ψ h k) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      ((hh.meas.comp hvP).mul (hk.meas.comp hwP))).mul (hψ.comp (measurable_fst.comp measurable_fst))
  have hex : (∫⁻ q, ENNReal.ofReal ‖gainI ψ h k q‖ ∂collMeasure) =
      ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal
        ‖‖q.1.1 - q.1.2‖ * (h q.1.1 * k q.1.2) * ψ (vPost q.1.1 q.1.2 q.2.1)‖ ∂collMeasure := by
    have h1 := exchange_collMeasure (fun v _ v' w' => ENNReal.ofReal |h v' * k w' * ψ v|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((hh.meas.comp (measurable_fst.comp measurable_snd)).mul
          (hk.meas.comp (measurable_snd.comp measurable_snd))).mul
            (hψ.comp (measurable_fst.comp measurable_fst)))))
    calc _ = ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
          ENNReal.ofReal |h (vPost q.1.1 q.1.2 q.2.1) * k (wPost q.1.1 q.1.2 q.2.1) * ψ q.1.1| ∂collMeasure := by
          congr 1; ext q
          unfold gainI
          rw [mul_assoc, norm_mul, norm_norm, ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
      _ = _ := h1
      _ = _ := by
          congr 1; ext q
          rw [mul_assoc ‖q.1.1 - q.1.2‖, norm_mul, norm_norm, ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
  have hGI : Integrable (gainI ψ h k) collMeasure := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, hex, ← hasFiniteIntegral_iff_norm]
    exact hI.hasFiniteIntegral
  refine ⟨hGI, le_trans (le_of_eq ?_) hB⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hGI.norm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hI.norm.aestronglyMeasurable, hex]

lemma integral_lossI (hI : Integrable (lossI ψ h k) collMeasure) :
    Integrable (fun v => h v * nu k v * ψ v) volume ∧
      (∫ v, h v * nu k v * ψ v) = ∫ q, lossI ψ h k q ∂collMeasure := by
  have h1 := hI.integral_prod_left
  have h2 := h1.integral_prod_left
  have he : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, lossI ψ h k ((v, w), σ) ∂sphereProb) =
      fun v => h v * nu k v * ψ v := by
    ext v
    unfold lossI nu
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_const_mul, ← integral_mul_const]
    congr 1; ext w; ring
  rw [← he]
  refine ⟨h2, ?_⟩
  rw [← integral_prod _ h1, ← integral_prod _ hI]

lemma integral_gainI (hI : Integrable (gainI ψ h k) collMeasure) :
    Integrable (fun v => Qplus h k v * ψ v) volume ∧
      (∫ v, Qplus h k v * ψ v) = ∫ q, gainI ψ h k q ∂collMeasure := by
  have h1 := hI.integral_prod_left
  have h2 := h1.integral_prod_left
  have he : (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, gainI ψ h k ((v, w), σ) ∂sphereProb) =
      fun v => Qplus h k v * ψ v := by
    ext v
    unfold gainI Qplus
    rw [← integral_mul_const]
    congr 1; ext w
    rw [← integral_mul_const]
  rw [← he]
  refine ⟨h2, ?_⟩
  rw [← integral_prod _ h1, ← integral_prod _ hI]

/-- The bilinear collision integral, tested with `ψ`. -/
noncomputable def collB (ψ h k : Vec3 → ℝ) : ℝ := ∫ v, Qbilin h k v * ψ v

lemma collB_symm (ψ h k : Vec3 → ℝ) : collB ψ h k = collB ψ k h := by
  unfold collB
  congr 1; ext v
  unfold Qbilin; ring

lemma collB_self (ψ g : Vec3 → ℝ) : (∫ v, Q g v * ψ v) = collB ψ g g := by
  unfold collB
  congr 1; ext v
  unfold Qbilin Q; ring

lemma collB_eq (hh : PBd p K₁ h) (hk : PBd p K₂ k) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    collB ψ h k = 1 / 2 * ((∫ q, gainI ψ h k q ∂collMeasure) + (∫ q, gainI ψ k h q ∂collMeasure)
      - (∫ q, lossI ψ h k q ∂collMeasure) - ∫ q, lossI ψ k h q ∂collMeasure) := by
  obtain ⟨i1, e1⟩ := integral_gainI (gainI_integrable hh hk hm0 hm hΨ hψ hψb).1
  obtain ⟨i2, e2⟩ := integral_gainI (gainI_integrable hk hh hm0 hm hΨ hψ hψb).1
  obtain ⟨i3, e3⟩ := integral_lossI (lossI_integrable hh hk hm0 hm hΨ hψ hψb).1
  obtain ⟨i4, e4⟩ := integral_lossI (lossI_integrable hk hh hm0 hm hΨ hψ hψb).1
  have i12 : Integrable (fun v => Qplus h k v * ψ v + Qplus k h v * ψ v) volume := i1.add i2
  have i123 : Integrable (fun v => Qplus h k v * ψ v + Qplus k h v * ψ v - h v * nu k v * ψ v) volume := i12.sub i3
  rw [← e1, ← e2, ← e3, ← e4, ← integral_add i1 i2, ← integral_sub i12 i3,
    ← integral_sub i123 i4, ← integral_const_mul]
  unfold collB
  congr 1; ext v
  unfold Qbilin; ring

/-- The bilinear collision integral is bounded by the norms with the weight `⟨v⟩^{m+1}`. -/
lemma abs_collB_le (hh : PBd p K₁ h) (hk : PBd p K₂ k) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    |collB ψ h k| ≤ 4 * Ψ * (wInt (m + 1) h * wInt (m + 1) k) := by
  rw [collB_eq hh hk hm0 hm hΨ hψ hψb]
  have e : ∀ {f : (Vec3 × Vec3) × Sphere2 → ℝ}, |∫ q, f q ∂collMeasure| ≤ ∫ q, ‖f q‖ ∂collMeasure := by
    intro f; rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have h1 := e.trans (gainI_integrable hh hk hm0 hm hΨ hψ hψb).2
  have h2 := e.trans (gainI_integrable hk hh hm0 hm hΨ hψ hψb).2
  have h3 := e.trans (lossI_integrable hh hk hm0 hm hΨ hψ hψb).2
  have h4 := e.trans (lossI_integrable hk hh hm0 hm hΨ hψ hψb).2
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

lemma collB_add_left {K₃ : ℝ} {h' : Vec3 → ℝ} (hh : PBd p K₁ h) (hh' : PBd p K₃ h') (hk : PBd p K₂ k) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    collB ψ (fun v => h v + h' v) k = collB ψ h k + collB ψ h' k := by
  rw [collB_eq (hh.add hh') hk hm0 hm hΨ hψ hψb, collB_eq hh hk hm0 hm hΨ hψ hψb,
    collB_eq hh' hk hm0 hm hΨ hψ hψb]
  have e1 : (∫ q, gainI ψ (fun v => h v + h' v) k q ∂collMeasure) =
      (∫ q, gainI ψ h k q ∂collMeasure) + ∫ q, gainI ψ h' k q ∂collMeasure := by
    rw [← integral_add (gainI_integrable hh hk hm0 hm hΨ hψ hψb).1 (gainI_integrable hh' hk hm0 hm hΨ hψ hψb).1]
    congr 1; ext q; unfold gainI; ring
  have e2 : (∫ q, gainI ψ k (fun v => h v + h' v) q ∂collMeasure) =
      (∫ q, gainI ψ k h q ∂collMeasure) + ∫ q, gainI ψ k h' q ∂collMeasure := by
    rw [← integral_add (gainI_integrable hk hh hm0 hm hΨ hψ hψb).1 (gainI_integrable hk hh' hm0 hm hΨ hψ hψb).1]
    congr 1; ext q; unfold gainI; ring
  have e3 : (∫ q, lossI ψ (fun v => h v + h' v) k q ∂collMeasure) =
      (∫ q, lossI ψ h k q ∂collMeasure) + ∫ q, lossI ψ h' k q ∂collMeasure := by
    rw [← integral_add (lossI_integrable hh hk hm0 hm hΨ hψ hψb).1 (lossI_integrable hh' hk hm0 hm hΨ hψ hψb).1]
    congr 1; ext q; unfold lossI; ring
  have e4 : (∫ q, lossI ψ k (fun v => h v + h' v) q ∂collMeasure) =
      (∫ q, lossI ψ k h q ∂collMeasure) + ∫ q, lossI ψ k h' q ∂collMeasure := by
    rw [← integral_add (lossI_integrable hk hh hm0 hm hΨ hψ hψb).1 (lossI_integrable hk hh' hm0 hm hΨ hψ hψb).1]
    congr 1; ext q; unfold lossI; ring
  rw [e1, e2, e3, e4]; ring

/-- The expansion of `∫ Q(M + G, M + G) ψ` around the Maxwellian `M'`, when `Q(M, M) = 0`. -/
lemma collision_expansion {K₃ : ℝ} {M M' G : Vec3 → ℝ} (hM : PBd p K₁ M) (hM' : PBd p K₃ M') (hG : PBd p K₂ G)
    (hQ : ∀ v, Q M v = 0) (hm0 : 0 ≤ m)
    (hm : m + 1 < p - 3) (hΨ : 0 ≤ Ψ) (hψ : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ Ψ * ang v ^ m) :
    (∫ v, Q (fun v => M v + G v) v * ψ v) =
      2 * (∫ v, Qbilin M' G v * ψ v) + 2 * collB ψ (fun v => M v - M' v) G + collB ψ G G := by
  have h0 : collB ψ M M = 0 := by
    rw [← collB_self]; simp [hQ]
  have h1 := collB_add_left hM hG (hM.add hG) hm0 hm hΨ hψ hψb
  have h2 := collB_add_left hM hG hM hm0 hm hΨ hψ hψb
  have h3 := collB_add_left hM hG hG hm0 hm hΨ hψ hψb
  have h4 := collB_add_left hM' (hM.sub hM') hG hm0 hm hΨ hψ hψb
  have e4 : (fun v => M' v + (M v - M' v)) = M := by ext v; ring
  rw [e4] at h4
  have s1 := collB_symm ψ M (fun v => M v + G v)
  have s2 := collB_symm ψ G (fun v => M v + G v)
  have s3 := collB_symm ψ G M
  rw [collB_self]
  change _ = 2 * collB ψ M' G + _ + _
  linarith

end Collision

/-! ### Maxwellians with parameters in a box -/

/-- The parameters of a Maxwellian lie in a compact set. -/
structure ParBox (P ρ : ℝ) (U : Vec3) (θ : ℝ) : Prop where
  ρ_ge : P⁻¹ ≤ ρ
  ρ_le : ρ ≤ P
  U_le : ‖U‖ ≤ P
  θ_ge : P⁻¹ ≤ θ
  θ_le : θ ≤ P

lemma ParBox.mono {P P' ρ θ : ℝ} {U : Vec3} (h : ParBox P ρ U θ) (hP : 0 < P) (hPP : P ≤ P') : ParBox P' ρ U θ :=
  ⟨(inv_anti₀ hP hPP).trans h.ρ_ge, h.ρ_le.trans hPP, h.U_le.trans hPP, (inv_anti₀ hP hPP).trans h.θ_ge,
    h.θ_le.trans hPP⟩

lemma measurable_maxwellian (ρ : ℝ) (U : Vec3) (θ : ℝ) : Measurable (maxwellian ρ U θ) := by
  unfold maxwellian; fun_prop

lemma norm_sub_le_ang {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) : ‖v - U‖ ≤ (1 + P) * ang v := by
  have h1 := norm_sub_le v U
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  have h4 : 0 ≤ P := (norm_nonneg U).trans hU
  nlinarith

lemma maxwellian_le_ang {P : ℝ} (hP : 1 ≤ P) {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (1 : ℝ), ∀ (ρ : ℝ) (U : Vec3) (θ : ℝ), ParBox P ρ U θ → ∀ v,
      maxwellian ρ U θ v ≤ K * ang v ^ (-q) := by
  have hP0 : 0 < P := by linarith
  obtain ⟨K₀, hK₀, hb⟩ := maxwellian_weighted_bound q 1 (2 * P) 0 hq one_pos (by positivity)
  set c₀ : ℝ := (2 * Real.pi * (2 * P)) ^ (-(3 : ℝ) / 2) with hc₀
  have hc₀' : 0 < c₀ := by positivity
  set c₁ : ℝ := P * (2 * Real.pi * P⁻¹) ^ (-(3 : ℝ) / 2) * Real.exp (P ^ 3 / 2) with hc₁
  have hc₁' : 0 < c₁ := by positivity
  refine ⟨max 1 (c₁ * (K₀ / c₀)), le_max_left _ _, ?_⟩
  intro ρ U θ h v
  have hθ : 0 < θ := (inv_pos.mpr hP0).trans_le h.θ_ge
  have hρ : 0 < ρ := (inv_pos.mpr hP0).trans_le h.ρ_ge
  have ha : 0 < ang v ^ q := Real.rpow_pos_of_pos (ang_pos v) q
  have h1 : Real.exp (-‖v - U‖ ^ 2 / (2 * θ)) ≤ Real.exp (P ^ 3 / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * P))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : ‖v‖ ^ 2 ≤ 2 * ‖v - U‖ ^ 2 + 2 * P ^ 2 := by
      have h2 : ‖v‖ ≤ ‖v - U‖ + ‖U‖ := by
        calc ‖v‖ = ‖(v - U) + U‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h3 := h.U_le
      nlinarith [norm_nonneg v, norm_nonneg U, norm_nonneg (v - U), sq_nonneg (‖v - U‖ - ‖U‖),
        pow_le_pow_left₀ (norm_nonneg v) h2 2, pow_le_pow_left₀ (norm_nonneg U) h3 2]
    have h4 : 1 / (2 * θ) ≤ P / 2 := by
      have := inv_anti₀ (inv_pos.mpr hP0) h.θ_ge
      rw [inv_inv] at this
      calc 1 / (2 * θ) = θ⁻¹ / 2 := by field_simp
        _ ≤ P / 2 := by linarith
    have h5 : 1 / (2 * P) ≤ 1 / (2 * θ) := by
      apply one_div_le_one_div_of_le (by positivity); linarith [h.θ_le]
    have e2 : -‖v - U‖ ^ 2 / (2 * θ) ≤ (P ^ 2 - ‖v‖ ^ 2 / 2) * (1 / (2 * θ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e3 : P ^ 2 * (1 / (2 * θ)) ≤ P ^ 2 * (P / 2) := by gcongr
    have e4 : ‖v‖ ^ 2 / 2 * (1 / (2 * P)) ≤ ‖v‖ ^ 2 / 2 * (1 / (2 * θ)) := by gcongr
    have e5 : -‖v‖ ^ 2 / (2 * (2 * P)) = -(‖v‖ ^ 2 / 2 * (1 / (2 * P))) := by field_simp
    rw [e5]
    calc _ ≤ _ := e2
      _ = P ^ 2 * (1 / (2 * θ)) - ‖v‖ ^ 2 / 2 * (1 / (2 * θ)) := by ring
      _ ≤ P ^ 2 * (P / 2) - ‖v‖ ^ 2 / 2 * (1 / (2 * P)) := by linarith
      _ = _ := by ring
  have h2 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * P⁻¹) ^ (-(3 : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have := h.θ_ge
    gcongr
  have h3 : ang v ^ q * (c₀ * Real.exp (-‖v‖ ^ 2 / (2 * (2 * P)))) ≤ K₀ := by
    have := hb v
    unfold maxwellian at this
    simpa using this
  have h4 : Real.exp (-‖v‖ ^ 2 / (2 * (2 * P))) ≤ K₀ / c₀ * ang v ^ (-q) := by
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha, le_div_iff₀ hc₀']
    linarith
  calc maxwellian ρ U θ v = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - U‖ ^ 2 / (2 * θ)) := rfl
    _ ≤ P * (2 * Real.pi * P⁻¹) ^ (-(3 : ℝ) / 2) *
          (Real.exp (P ^ 3 / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * P)))) := by
        have := h.ρ_le
        gcongr
    _ = c₁ * Real.exp (-‖v‖ ^ 2 / (2 * (2 * P))) := by rw [hc₁]; ring
    _ ≤ c₁ * (K₀ / c₀ * ang v ^ (-q)) := by gcongr
    _ = c₁ * (K₀ / c₀) * ang v ^ (-q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (ang_rpow_nonneg v _)

lemma maxwellian_pbd {P : ℝ} (hP : 1 ≤ P) {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (1 : ℝ), ∀ (ρ : ℝ) (U : Vec3) (θ : ℝ), ParBox P ρ U θ → PBd q K (maxwellian ρ U θ) := by
  obtain ⟨K, hK, h⟩ := maxwellian_le_ang hP hq
  refine ⟨K, hK, fun ρ U θ hb => ⟨measurable_maxwellian _ _ _, Eventually.of_forall fun v => ?_⟩⟩
  have hP0 : 0 < P⁻¹ := inv_pos.mpr (by linarith)
  rw [abs_of_pos (maxwellian_pos (hP0.trans_le hb.ρ_ge) (hP0.trans_le hb.θ_ge) U v)]
  exact h ρ U θ hb v

lemma abs_exp_sub_exp_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y, add_comm]
    exact this y x (le_of_not_ge h)
  have h1 : Real.exp x * (1 - (x - y)) ≤ Real.exp y := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x - y))) (Real.exp_pos x).le
    rw [← Real.exp_add] at this
    calc _ = Real.exp x * (-(x - y) + 1) := by ring
      _ ≤ _ := this
      _ = _ := by congr 1; ring
  rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - y) (Real.exp_pos y).le]

lemma abs_log_sub_log_le {P x y : ℝ} (hP : 0 < P) (hx : P⁻¹ ≤ x) (hy : P⁻¹ ≤ y) :
    |Real.log x - Real.log y| ≤ P * |x - y| := by
  have key : ∀ a b : ℝ, P⁻¹ ≤ a → P⁻¹ ≤ b → Real.log a - Real.log b ≤ P * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := (inv_pos.mpr hP).trans_le ha
    have hb0 : 0 < b := (inv_pos.mpr hP).trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = b⁻¹ * (a - b) := by field_simp
    have h3 : b⁻¹ ≤ P := by
      have := inv_anti₀ (inv_pos.mpr hP) hb
      rwa [inv_inv] at this
    calc _ ≤ _ := h1
      _ = b⁻¹ * (a - b) := h2
      _ ≤ b⁻¹ * |a - b| := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [abs_le]
  constructor
  · have := key y x hy hx
    rw [abs_sub_comm] at this
    linarith
  · exact key x y hx hy

/-- The distance of the parameters of two Maxwellians. -/
noncomputable def parDist (ρ : ℝ) (U : Vec3) (θ ρ' : ℝ) (U' : Vec3) (θ' : ℝ) : ℝ :=
  |ρ - ρ'| + ‖U - U'‖ + |θ - θ'|

lemma parDist_nonneg (ρ : ℝ) (U : Vec3) (θ ρ' : ℝ) (U' : Vec3) (θ' : ℝ) : 0 ≤ parDist ρ U θ ρ' U' θ' := by
  unfold parDist; positivity

/-- The logarithm of a Maxwellian. -/
noncomputable def logM (ρ : ℝ) (U : Vec3) (θ : ℝ) (v : Vec3) : ℝ :=
  Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ)

lemma exp_logM {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    maxwellian ρ U θ v = Real.exp (logM ρ U θ v) := by
  unfold maxwellian logM
  rw [Real.rpow_def_of_pos (by positivity)]
  nth_rewrite 1 [← Real.exp_log hρ]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma logM_sub_le {P : ℝ} (hP : 1 ≤ P) {ρ θ ρ' θ' : ℝ} {U U' : Vec3} (h : ParBox P ρ U θ) (h' : ParBox P ρ' U' θ')
    (v : Vec3) : |logM ρ U θ v - logM ρ' U' θ' v| ≤ 9 * P ^ 4 * parDist ρ U θ ρ' U' θ' * ang v ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hθ : 0 < θ := (inv_pos.mpr hP0).trans_le h.θ_ge
  have hθ' : 0 < θ' := (inv_pos.mpr hP0).trans_le h'.θ_ge
  have hiθ : θ⁻¹ ≤ P := by
    have := inv_anti₀ (inv_pos.mpr hP0) h.θ_ge
    rwa [inv_inv] at this
  have hiθ' : θ'⁻¹ ≤ P := by
    have := inv_anti₀ (inv_pos.mpr hP0) h'.θ_ge
    rwa [inv_inv] at this
  have h1 := abs_log_sub_log_le hP0 h.ρ_ge h'.ρ_ge
  have h2 := abs_log_sub_log_le hP0 h.θ_ge h'.θ_ge
  have hav := one_le_ang v
  have hu : ‖v - U‖ ≤ 2 * P * ang v := (norm_sub_le_ang h.U_le v).trans (by nlinarith)
  have hu' : ‖v - U'‖ ≤ 2 * P * ang v := (norm_sub_le_ang h'.U_le v).trans (by nlinarith)
  have h3 : |‖v - U‖ ^ 2 - ‖v - U'‖ ^ 2| ≤ 4 * P * ang v * ‖U - U'‖ := by
    have e1 : ‖v - U‖ ^ 2 - ‖v - U'‖ ^ 2 = (‖v - U‖ - ‖v - U'‖) * (‖v - U‖ + ‖v - U'‖) := by ring
    have e2 : |‖v - U‖ - ‖v - U'‖| ≤ ‖U - U'‖ := by
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [show v - U - (v - U') = -(U - U') by abel, norm_neg]
    rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - U‖ + ‖v - U'‖)]
    calc _ ≤ ‖U - U'‖ * (2 * P * ang v + 2 * P * ang v) := by gcongr
      _ = _ := by ring
  have h4 : |θ⁻¹ - θ'⁻¹| ≤ P ^ 2 * |θ - θ'| := by
    have : θ⁻¹ - θ'⁻¹ = θ⁻¹ * θ'⁻¹ * (θ' - θ) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < θ⁻¹ * θ'⁻¹), abs_sub_comm θ' θ]
    have : θ⁻¹ * θ'⁻¹ ≤ P * P := by gcongr
    calc _ ≤ P * P * |θ - θ'| := by gcongr
      _ = _ := by ring
  have h5 : |‖v - U‖ ^ 2 / (2 * θ) - ‖v - U'‖ ^ 2 / (2 * θ')| ≤
      2 * P ^ 2 * ang v * ‖U - U'‖ + 2 * P ^ 4 * ang v ^ 2 * |θ - θ'| := by
    have e1 : ‖v - U‖ ^ 2 / (2 * θ) - ‖v - U'‖ ^ 2 / (2 * θ') =
        (‖v - U‖ ^ 2 - ‖v - U'‖ ^ 2) * (θ⁻¹ / 2) + ‖v - U'‖ ^ 2 * ((θ⁻¹ - θ'⁻¹) / 2) := by
      field_simp; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < θ⁻¹ / 2)]
      calc _ ≤ 4 * P * ang v * ‖U - U'‖ * (P / 2) := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖v - U'‖), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ (2 * P * ang v) ^ 2 * (P ^ 2 * |θ - θ'| / 2) := by gcongr
        _ = _ := by ring
  have hl : Real.log (2 * Real.pi * θ) - Real.log (2 * Real.pi * θ') = Real.log θ - Real.log θ' := by
    rw [Real.log_mul (by positivity) hθ.ne', Real.log_mul (by positivity) hθ'.ne']; ring
  have h6 : |logM ρ U θ v - logM ρ' U' θ' v| ≤ P * |ρ - ρ'| + 3 / 2 * (P * |θ - θ'|) +
      (2 * P ^ 2 * ang v * ‖U - U'‖ + 2 * P ^ 4 * ang v ^ 2 * |θ - θ'|) := by
    have e1 : logM ρ U θ v - logM ρ' U' θ' v = (Real.log ρ - Real.log ρ') - 3 / 2 * (Real.log θ - Real.log θ') -
        (‖v - U‖ ^ 2 / (2 * θ) - ‖v - U'‖ ^ 2 / (2 * θ')) := by
      unfold logM; rw [← hl]; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) h5)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    gcongr
  refine h6.trans ?_
  have hP2 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
  have hP3 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
  have ha1 : ang v ≤ ang v ^ 2 := by nlinarith
  have ha2 : 1 ≤ ang v ^ 2 := by nlinarith
  have hP4 : 0 ≤ P ^ 4 := by positivity
  have x1 : P * |ρ - ρ'| ≤ P ^ 4 * ang v ^ 2 * |ρ - ρ'| := by
    gcongr
    nlinarith
  have x2 : P * |θ - θ'| ≤ P ^ 4 * ang v ^ 2 * |θ - θ'| := by
    gcongr
    nlinarith
  have x3 : P ^ 2 * ang v * ‖U - U'‖ ≤ P ^ 4 * ang v ^ 2 * ‖U - U'‖ := by gcongr
  have y1 : 0 ≤ P ^ 4 * ang v ^ 2 * |ρ - ρ'| := by positivity
  have y2 : 0 ≤ P ^ 4 * ang v ^ 2 * |θ - θ'| := by positivity
  have y3 : 0 ≤ P ^ 4 * ang v ^ 2 * ‖U - U'‖ := by positivity
  have e : 9 * P ^ 4 * parDist ρ U θ ρ' U' θ' * ang v ^ 2 = 9 * (P ^ 4 * ang v ^ 2 * |ρ - ρ'|) +
      9 * (P ^ 4 * ang v ^ 2 * ‖U - U'‖) + 9 * (P ^ 4 * ang v ^ 2 * |θ - θ'|) := by
    unfold parDist; ring
  rw [e]
  linarith

/-- The weighted distance of two Maxwellians is at most the distance of the parameters. -/
lemma wInt_maxwellian_sub_le {P : ℝ} (hP : 1 ≤ P) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C ≥ (1 : ℝ), ∀ (ρ : ℝ) (U : Vec3) (θ ρ' : ℝ) (U' : Vec3) (θ' : ℝ), ParBox P ρ U θ → ParBox P ρ' U' θ' →
      wInt k (fun v => maxwellian ρ U θ v - maxwellian ρ' U' θ' v) ≤ C * parDist ρ U θ ρ' U' θ' := by
  obtain ⟨K, hK, hb⟩ := maxwellian_le_ang hP (q := k + 2 + 4) (by linarith)
  set J : ℝ := ∫ v : Vec3, ang v ^ (-(4 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => ang_rpow_nonneg v _
  have hP0 : 0 < P := by linarith
  refine ⟨9 * P ^ 4 * (2 * K) * J + 1, ?_, ?_⟩
  · have : 0 ≤ 9 * P ^ 4 * (2 * K) * J := by positivity
    linarith
  intro ρ U θ ρ' U' θ' h h'
  have hd := parDist_nonneg ρ U θ ρ' U' θ'
  have hi : (0 : ℝ) < P⁻¹ := inv_pos.mpr hP0
  have hpt : ∀ v : Vec3, ang v ^ k * |maxwellian ρ U θ v - maxwellian ρ' U' θ' v| ≤
      9 * P ^ 4 * (2 * K) * parDist ρ U θ ρ' U' θ' * ang v ^ (-(4 : ℝ)) := by
    intro v
    have h1 := hb ρ U θ h v
    have h2 := hb ρ' U' θ' h' v
    have h3 := abs_exp_sub_exp_le (logM ρ U θ v) (logM ρ' U' θ' v)
    rw [← exp_logM (hi.trans_le h.ρ_ge) (hi.trans_le h.θ_ge), ← exp_logM (hi.trans_le h'.ρ_ge) (hi.trans_le h'.θ_ge)]
      at h3
    have h4 := logM_sub_le hP h h' v
    have hM : 0 ≤ maxwellian ρ U θ v + maxwellian ρ' U' θ' v :=
      (add_pos (maxwellian_pos (hi.trans_le h.ρ_ge) (hi.trans_le h.θ_ge) U v)
        (maxwellian_pos (hi.trans_le h'.ρ_ge) (hi.trans_le h'.θ_ge) U' v)).le
    calc ang v ^ k * |maxwellian ρ U θ v - maxwellian ρ' U' θ' v| ≤
          ang v ^ k * (9 * P ^ 4 * parDist ρ U θ ρ' U' θ' * ang v ^ 2 *
            (K * ang v ^ (-(k + 2 + 4)) + K * ang v ^ (-(k + 2 + 4)))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (ang_rpow_nonneg v k)
          exact mul_le_mul h4 (add_le_add h1 h2) hM (by positivity)
      _ = 9 * P ^ 4 * (2 * K) * parDist ρ U θ ρ' U' θ' *
            (ang v ^ k * ang v ^ (2 : ℝ) * ang v ^ (-(k + 2 + 4))) := by
          rw [Real.rpow_two]; ring
      _ = _ := by
          rw [← Real.rpow_add (ang_pos v), ← Real.rpow_add (ang_pos v)]
          congr 2; ring
  unfold wInt
  calc _ ≤ ∫ v : Vec3, 9 * P ^ 4 * (2 * K) * parDist ρ U θ ρ' U' θ' * ang v ^ (-(4 : ℝ)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (ang_rpow_nonneg v k) (abs_nonneg _))
          ((integrable_ang_rpow_neg (by norm_num)).const_mul _) (Eventually.of_forall hpt)
    _ = 9 * P ^ 4 * (2 * K) * J * parDist ρ U θ ρ' U' θ' := by rw [integral_const_mul]; ring
    _ ≤ _ := by nlinarith

/-! ### The moments of a Maxwellian -/

lemma integral_maxwellian_odd (ρ : ℝ) (U : Vec3) (θ : ℝ) :
    ∫ v : Vec3, maxwellian ρ U θ v * ((v 0 - U 0) * ‖v - U‖ ^ 2) = 0 := by
  have h := integral_sub_left_eq_self (μ := (volume : Measure Vec3))
    (fun v : Vec3 => maxwellian ρ U θ v * ((v 0 - U 0) * ‖v - U‖ ^ 2)) (U + U)
  have he : (fun v : Vec3 => maxwellian ρ U θ (U + U - v) *
        (((U + U - v) 0 - U 0) * ‖U + U - v - U‖ ^ 2)) =
      fun v => -(maxwellian ρ U θ v * ((v 0 - U 0) * ‖v - U‖ ^ 2)) := by
    ext v
    have h1 : U + U - v - U = -(v - U) := by abel
    have h2 : (U + U - v) 0 - U 0 = -(v 0 - U 0) := by
      have := congrArg (fun x : Vec3 => x 0) h1
      simpa using this
    unfold maxwellian
    rw [h1, h2, norm_neg]; ring
  rw [he, integral_neg] at h
  linarith

lemma integral_maxwellian_coord_sq {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U : Vec3) :
    ∫ v : Vec3, maxwellian ρ U θ v * (v 0 - U 0) ^ 2 = ρ * θ := by
  have hint : ∀ i : Fin 3, Integrable (fun v : Vec3 => maxwellian ρ 0 θ v * (v i) ^ 2) volume := by
    intro i
    obtain ⟨K, _, hK⟩ := maxwellian_weighted_bound 6 ρ θ 0 (by norm_num) hρ hθ
    refine ((integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul K).mono'
      ((measurable_maxwellian _ _ _).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have h0 := (maxwellian_pos hρ hθ 0 v).le
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    have h1 : (v i) ^ 2 ≤ ang v ^ 2 := by
      have h2 : |v i| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v i
      have := h2.trans (norm_le_ang v)
      calc (v i) ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
    calc _ ≤ maxwellian ρ 0 θ v * ang v ^ 2 := mul_le_mul_of_nonneg_left h1 h0
      _ = (ang v ^ (6 : ℝ) * maxwellian ρ 0 θ v) * ang v ^ (-(4 : ℝ)) := by
        have : ang v ^ 2 = ang v ^ (6 : ℝ) * ang v ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_add (ang_pos v), ← Real.rpow_two]; norm_num
        rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK v) (ang_rpow_nonneg v _)
  have hsw : ∀ i : Fin 3, (∫ v : Vec3, maxwellian ρ 0 θ v * (v i) ^ 2) =
      ∫ v : Vec3, maxwellian ρ 0 θ v * (v 0) ^ 2 := by
    intro i
    let L : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)
    have h1 := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      (fun v : Vec3 => maxwellian ρ 0 θ v * (v i) ^ 2)
    rw [← h1]
    congr 1; ext v
    have h2 : (L v) i = v 0 := by
      simp [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    have h3 : maxwellian ρ 0 θ (L v) = maxwellian ρ 0 θ v := by
      unfold maxwellian; rw [sub_zero, sub_zero, L.norm_map]
    rw [h2, h3]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
    (fun v : Vec3 => maxwellian ρ 0 θ v * (v 0) ^ 2) U
  have heq : (fun v : Vec3 => maxwellian ρ U θ v * (v 0 - U 0) ^ 2) =
      fun v : Vec3 => maxwellian ρ 0 θ (v - U) * ((v - U) 0) ^ 2 := by
    ext v; unfold maxwellian; simp
  rw [heq, hshift]
  have htot := integral_maxwellian_norm_sub_sq (ρ := ρ) hθ 0
  have hsum : (fun v : Vec3 => ‖v - 0‖ ^ 2 * maxwellian ρ 0 θ v) = fun v : Vec3 =>
      maxwellian ρ 0 θ v * (v 0) ^ 2 + maxwellian ρ 0 θ v * (v 1) ^ 2 + maxwellian ρ 0 θ v * (v 2) ^ 2 := by
    ext v; rw [sub_zero, norm_sq_vec3]; ring
  have h01 : Integrable (fun v : Vec3 => maxwellian ρ 0 θ v * (v 0) ^ 2 + maxwellian ρ 0 θ v * (v 1) ^ 2) volume :=
    (hint 0).add (hint 1)
  rw [hsum, integral_add h01 (hint 2), integral_add (hint 0) (hint 1), hsw 1, hsw 2] at htot
  linarith

/-! ### The parameters of the local Maxwellian -/

lemma abs_apply_le_ang (v : Vec3) (i : Fin 3) : |v i| ≤ ang v := by
  have h2 : |v i| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v i
  exact h2.trans (norm_le_ang v)

lemma PBd.integrable_self {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) : Integrable g volume := by
  have h := hg.integrable_mul (k := 0) (Φ := 1) (P := fun _ => 1) (by linarith) measurable_const
    (fun v => by simp)
  simpa using h

lemma PBd.integrable_apply {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) (i : Fin 3) :
    Integrable (fun v => g v * v i) volume := by
  refine hg.integrable_mul (k := 1) (Φ := 1) (by linarith) (by fun_prop) (fun v => ?_)
  rw [Real.rpow_one, one_mul]; exact abs_apply_le_ang v i

lemma PBd.integrable_norm_sq {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) :
    Integrable (fun v => g v * ‖v‖ ^ 2) volume := by
  refine hg.integrable_mul (k := 2) (Φ := 1) (by linarith) (by fun_prop) (fun v => ?_)
  rw [Real.rpow_two, one_mul, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_ang v) 2

lemma PBd.integrable_smul {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) :
    Integrable (fun v : Vec3 => g v • v) volume := by
  refine (hg.integrable (k := 1) (by linarith)).mono' (hg.meas.smul measurable_id).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)

lemma integral_smul_apply {g : Vec3 → ℝ} (hg : Integrable (fun v : Vec3 => g v • v) volume) (i : Fin 3) :
    (∫ v : Vec3, g v • v) i = ∫ v : Vec3, g v * v i := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hg
  simpa [EuclideanSpace.proj, smul_eq_mul] using hproj.symm

lemma wInt_zero_eq {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) : wInt 0 g = dens g := by
  unfold wInt dens
  congr 1; ext v
  rw [Real.rpow_zero, one_mul, abs_of_nonneg (h0 v)]

lemma norm_integral_smul_le {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) :
    ‖∫ v : Vec3, g v • v‖ ≤ wInt 1 g := by
  unfold wInt
  refine norm_integral_le_of_norm_le (hg.integrable (k := 1) (by linarith)) ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)

lemma integral_smul_eq {g : Vec3 → ℝ} (hd : dens g ≠ 0) : ∫ v : Vec3, g v • v = dens g • meanV g := by
  unfold meanV
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul]

lemma integral_apply_eq {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) (hd : dens g ≠ 0) (i : Fin 3) :
    ∫ v : Vec3, g v * v i = dens g * meanV g i := by
  rw [← integral_smul_apply (hg.integrable_smul hp), integral_smul_eq hd]
  simp

lemma massFlux_eq {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) (hd : dens g ≠ 0) :
    massFlux g = dens g * meanV g 0 := by
  rw [← integral_apply_eq hg hp hd]
  unfold massFlux
  congr 1; ext v; ring

lemma velU_eq {p K : ℝ} {g : Vec3 → ℝ} (hg : PBd p K g) (hp : 6 < p) (hd : dens g ≠ 0) :
    velU g = meanV g 0 := by
  unfold velU
  rw [massFlux_eq hg hp hd, mul_div_cancel_left₀ _ hd]

lemma integral_sub_sq_eq {g : Vec3 → ℝ} (hd : dens g ≠ 0) :
    ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 = 3 * dens g * tempV g := by
  unfold tempV
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hd), one_mul]
  congr 1; ext v; ring

lemma sub_sq_le_ang {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) :
    |‖v - U‖ ^ 2| ≤ (1 + P) ^ 2 * ang v ^ (2 : ℝ) := by
  rw [abs_of_nonneg (sq_nonneg _), Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_ang hU v) 2

/-- The temperature is bounded from below, since `g` is bounded. -/
lemma lower_sub_sq {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ c > (0 : ℝ), ∀ (g : Vec3 → ℝ) (U : Vec3), PBd p W g → (∀ v, 0 ≤ g v) → ρ₀ ≤ dens g →
      c ≤ ∫ v : Vec3, g v * ‖v - U‖ ^ 2 := by
  set b : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hW0 : 0 < W := by linarith
  set δ : ℝ := min 1 (ρ₀ / (2 * W * (b + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : W * (δ ^ 3 * b) ≤ ρ₀ / 2 := by
    have h1 : δ ^ 3 ≤ δ := by
      calc δ ^ 3 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        _ = δ := pow_one δ
    have h2 : δ * (2 * W * (b + 1)) ≤ ρ₀ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h3 : W * (δ ^ 3 * b) ≤ W * (δ * (b + 1)) := by gcongr; linarith
    linarith
  refine ⟨δ ^ 2 * (ρ₀ / 2), by positivity, ?_⟩
  intro g U hg h0 hd
  set S : Set Vec3 := Metric.ball U δ with hS
  have hSm : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSv : volume.real S = δ ^ 3 * b := by
    unfold Measure.real
    rw [hS, Measure.addHaar_ball _ _ hδ0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [hb]
  have hSfin : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have hind : Integrable (S.indicator fun _ => W) volume :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSfin)
  have hle : ∀ᵐ v : Vec3 ∂volume, δ ^ 2 * (g v - S.indicator (fun _ => W) v) ≤ g v * ‖v - U‖ ^ 2 := by
    filter_upwards [hg.bd] with v hv
    by_cases hvS : v ∈ S
    · rw [indicator_of_mem hvS]
      have h1 : ang v ^ (-p) ≤ 1 := by
        calc ang v ^ (-p) ≤ ang v ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
          _ = 1 := Real.rpow_zero _
      have h2 : g v ≤ W := by
        rw [abs_of_nonneg (h0 v)] at hv
        nlinarith
      have h3 : 0 ≤ g v * ‖v - U‖ ^ 2 := mul_nonneg (h0 v) (sq_nonneg _)
      nlinarith [sq_nonneg δ]
    · rw [indicator_of_notMem hvS, sub_zero, mul_comm]
      have h1 : δ ≤ ‖v - U‖ := by
        rw [hS, Metric.mem_ball, not_lt, dist_eq_norm] at hvS
        exact hvS
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le h1 2) (h0 v)
  have hgi := hg.integrable_self hp
  have hr : Integrable (fun v => g v * ‖v - U‖ ^ 2) volume :=
    hg.integrable_mul (k := 2) (by linarith) (by fun_prop) (sub_sq_le_ang le_rfl)
  calc δ ^ 2 * (ρ₀ / 2) ≤ δ ^ 2 * (dens g - W * (δ ^ 3 * b)) := by
        gcongr; linarith
    _ = ∫ v : Vec3, δ ^ 2 * (g v - S.indicator (fun _ => W) v) := by
        rw [integral_const_mul, integral_sub hgi hind, integral_indicator_const _ hSm, hSv]
        simp only [smul_eq_mul]
        unfold dens; ring
    _ ≤ _ := integral_mono_ae ((hgi.sub hind).const_mul _) hr hle

lemma parBox_of_adm {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ P ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g → ParBox P (dens g) (meanV g) (tempV g) := by
  obtain ⟨c, hc, hlow⟩ := lower_sub_sq hp hW hρ
  have hW0 : 0 ≤ W := by linarith
  set J : ℝ → ℝ := fun k => ∫ v : Vec3, ang v ^ (-(p - k)) with hJ
  have hJ0 : ∀ k, 0 ≤ J k := fun k => integral_nonneg fun v => ang_rpow_nonneg v _
  set R0 : ℝ := W * J 0 with hR0
  set R1 : ℝ := ρ₀⁻¹ * (W * J 1) with hR1
  set R2 : ℝ := (3 * ρ₀)⁻¹ * ((1 + R1) ^ 2 * (W * J 2)) with hR2
  set L : ℝ := (3 * (R0 + 1))⁻¹ * c with hL
  have h0 : 0 ≤ R0 := mul_nonneg hW0 (hJ0 0)
  have h1 : 0 ≤ R1 := mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg hW0 (hJ0 1))
  have h2 : 0 ≤ R2 := by have := hJ0 2; positivity
  have hL0 : 0 < L := by positivity
  have hρi : 0 < ρ₀⁻¹ := inv_pos.mpr hρ
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL0
  refine ⟨1 + R0 + R1 + R2 + ρ₀⁻¹ + L⁻¹, by linarith, ?_⟩
  intro g hg hd
  have hgb := PBd.of_adm hW0 hg
  have hd0 : 0 < dens g := hρ.trans_le hd
  have hdR : dens g ≤ R0 := by
    rw [← wInt_zero_eq hg.nonneg]
    exact hgb.wInt_le (by linarith)
  have hU : ‖meanV g‖ ≤ R1 := by
    unfold meanV
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le]
    have h3 := (norm_integral_smul_le hgb hp).trans (hgb.wInt_le (by linarith))
    calc _ ≤ ρ₀⁻¹ * (W * J 1) := by gcongr
      _ = _ := rfl
  have hint := integral_sub_sq_eq hd0.ne'
  have hT : tempV g = (3 * dens g)⁻¹ * ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 := by
    rw [hint]; field_simp
  have hup : ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 ≤ (1 + R1) ^ 2 * (W * J 2) := by
    refine (le_abs_self _).trans ((hgb.abs_integral_mul_le (k := 2) (by linarith) (sub_sq_le_ang hU)).trans ?_)
    gcongr
    exact hgb.wInt_le (by linarith)
  have hlo := hlow g (meanV g) hgb hg.nonneg hd
  have hTup : tempV g ≤ R2 := by
    rw [hT, hR2]
    have hnn : 0 ≤ ∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2 := hc.le.trans hlo
    gcongr
  have hTlo : L ≤ tempV g := by
    rw [hT, hL]
    gcongr
    linarith
  have hinv : ∀ {x y : ℝ}, 0 < x → x⁻¹ ≤ y → y⁻¹ ≤ x := by
    intro x y hx hxy
    have := inv_anti₀ (inv_pos.mpr hx) hxy
    rwa [inv_inv] at this
  exact ⟨(hinv hρ (by linarith)).trans hd, by linarith, by linarith, (hinv hL0 (by linarith)).trans hTlo, by linarith⟩

/-- The distance of the parameters is at most the weighted distance of the functions. -/
lemma parDist_le {P N : ℝ} (hP : 1 ≤ P) (hN : 0 ≤ N) :
    ∃ C ≥ (1 : ℝ), ∀ (p K K' : ℝ) (g : Vec3 → ℝ) (ρ' : ℝ) (U' : Vec3) (θ' : ℝ), 6 < p → PBd p K g →
      (∀ v, 0 ≤ g v) → PBd p K' (maxwellian ρ' U' θ') → ParBox P (dens g) (meanV g) (tempV g) →
      ParBox P ρ' U' θ' → wInt 1 g ≤ N →
        parDist (dens g) (meanV g) (tempV g) ρ' U' θ' ≤ C * wInt 2 (fun v => g v - maxwellian ρ' U' θ' v) := by
  have hP0 : 0 < P := by linarith
  refine ⟨1 + 2 * P ^ 2 + P * ((1 + P) ^ 2 + 2 * (1 + P) * N * (2 * P ^ 2) + 3 * P), ?_, ?_⟩
  · have : 0 ≤ 2 * P ^ 2 + P * ((1 + P) ^ 2 + 2 * (1 + P) * N * (2 * P ^ 2) + 3 * P) := by positivity
    linarith
  intro p K K' g ρ' U' θ' hp hg h0 hM hb hb' hgN
  set M' := maxwellian ρ' U' θ' with hM'
  set F : Vec3 → ℝ := fun v => g v - M' v with hF
  have hFb : PBd p (K + K') F := hg.sub hM
  set w := wInt 2 F with hw
  have hw0 : 0 ≤ w := wInt_nonneg _ _
  have hi : (0 : ℝ) < P⁻¹ := inv_pos.mpr hP0
  have hd0 : 0 < dens g := hi.trans_le hb.ρ_ge
  have hρ'0 : 0 < ρ' := hi.trans_le hb'.ρ_ge
  have hθ'0 : 0 < θ' := hi.trans_le hb'.θ_ge
  have hdi : (dens g)⁻¹ ≤ P := by
    have := inv_anti₀ hi hb.ρ_ge
    rwa [inv_inv] at this
  -- the density
  have h1 : |dens g - ρ'| ≤ w := by
    have e : dens g - ρ' = ∫ v, F v * 1 := by
      rw [hF]
      simp only [mul_one]
      rw [integral_sub (hg.integrable_self hp) (hM.integrable_self hp), hM', integral_maxwellian hθ'0]
      rfl
    rw [e]
    refine (hFb.abs_integral_mul_le (k := 0) (Φ := 1) (by linarith) (fun v => by simp)).trans ?_
    rw [one_mul]
    exact hFb.wInt_mono (by linarith) (by norm_num)
  -- the velocity
  have h2 : ‖dens g • meanV g - ρ' • U'‖ ≤ w := by
    have e : dens g • meanV g - ρ' • U' = ∫ v : Vec3, F v • v := by
      rw [← integral_smul_eq hd0.ne', ← integral_maxwellian_smul hθ'0 U',
        ← integral_sub (hg.integrable_smul hp) (hM.integrable_smul hp)]
      congr 1; ext1 v; rw [hF]; simp only [sub_smul]
    rw [e]
    exact (norm_integral_smul_le hFb hp).trans (hFb.wInt_mono (by linarith) (by norm_num))
  have h3 : ‖meanV g - U'‖ ≤ 2 * P ^ 2 * w := by
    have e : meanV g - U' = (dens g)⁻¹ • ((dens g • meanV g - ρ' • U') - (dens g - ρ') • U') := by
      have e1 : (dens g • meanV g - ρ' • U') - (dens g - ρ') • U' = dens g • (meanV g - U') := by
        rw [sub_smul, smul_sub]; abel
      rw [e1, smul_smul, inv_mul_cancel₀ hd0.ne', one_smul]
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hd0.le]
    have h4 : ‖(dens g • meanV g - ρ' • U') - (dens g - ρ') • U'‖ ≤ w + w * P := by
      refine (norm_sub_le _ _).trans (add_le_add h2 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h1 hb'.U_le (norm_nonneg _) hw0
    calc _ ≤ P * (w + w * P) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ P - 1)]
  -- the temperature
  have h5 : |3 * dens g * tempV g - 3 * ρ' * θ'| ≤ (1 + P) ^ 2 * w + 2 * (1 + P) * N * (2 * P ^ 2 * w) := by
    have i1 : Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume :=
      hg.integrable_mul (k := 2) (by linarith) (by fun_prop) (sub_sq_le_ang hb.U_le)
    have i2 : Integrable (fun v => g v * ‖v - U'‖ ^ 2) volume :=
      hg.integrable_mul (k := 2) (by linarith) (by fun_prop) (sub_sq_le_ang hb'.U_le)
    have i3 : Integrable (fun v => M' v * ‖v - U'‖ ^ 2) volume :=
      hM.integrable_mul (k := 2) (by linarith) (by fun_prop) (sub_sq_le_ang hb'.U_le)
    have e3 : ∫ v : Vec3, M' v * ‖v - U'‖ ^ 2 = 3 * ρ' * θ' := by
      rw [← integral_maxwellian_norm_sub_sq hθ'0 U']
      congr 1; ext v; rw [hM']; ring
    have e : 3 * dens g * tempV g - 3 * ρ' * θ' = (∫ v : Vec3, F v * ‖v - U'‖ ^ 2) +
        ∫ v : Vec3, g v * (‖v - meanV g‖ ^ 2 - ‖v - U'‖ ^ 2) := by
      have e4 : ∫ v : Vec3, F v * ‖v - U'‖ ^ 2 = (∫ v : Vec3, g v * ‖v - U'‖ ^ 2) - ∫ v : Vec3, M' v * ‖v - U'‖ ^ 2 := by
        rw [← integral_sub i2 i3]; congr 1; ext v; rw [hF]; ring
      have e5 : ∫ v : Vec3, g v * (‖v - meanV g‖ ^ 2 - ‖v - U'‖ ^ 2) =
          (∫ v : Vec3, g v * ‖v - meanV g‖ ^ 2) - ∫ v : Vec3, g v * ‖v - U'‖ ^ 2 := by
        rw [← integral_sub i1 i2]; congr 1; ext v; ring
      rw [e4, e5, e3, integral_sub_sq_eq hd0.ne']; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact hFb.abs_integral_mul_le (k := 2) (by linarith) (sub_sq_le_ang hb'.U_le)
    · have h6 : ∀ v : Vec3, |‖v - meanV g‖ ^ 2 - ‖v - U'‖ ^ 2| ≤
          (2 * (1 + P) * ‖meanV g - U'‖) * ang v ^ (1 : ℝ) := by
        intro v
        have e1 : ‖v - meanV g‖ ^ 2 - ‖v - U'‖ ^ 2 =
            (‖v - meanV g‖ - ‖v - U'‖) * (‖v - meanV g‖ + ‖v - U'‖) := by ring
        have e2 : |‖v - meanV g‖ - ‖v - U'‖| ≤ ‖meanV g - U'‖ := by
          refine (abs_norm_sub_norm_le _ _).trans_eq ?_
          rw [show v - meanV g - (v - U') = -(meanV g - U') by abel, norm_neg]
        have u1 := norm_sub_le_ang hb.U_le v
        have u2 := norm_sub_le_ang hb'.U_le v
        rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v - meanV g‖ + ‖v - U'‖), Real.rpow_one]
        calc _ ≤ ‖meanV g - U'‖ * ((1 + P) * ang v + (1 + P) * ang v) := by gcongr
          _ = _ := by ring
      refine (hg.abs_integral_mul_le (k := 1) (by linarith) h6).trans ?_
      calc 2 * (1 + P) * ‖meanV g - U'‖ * wInt 1 g ≤ 2 * (1 + P) * (2 * P ^ 2 * w) * N := by
            have := wInt_nonneg 1 g
            gcongr
        _ = _ := by ring
  have h7 : |tempV g - θ'| ≤ P * ((1 + P) ^ 2 + 2 * (1 + P) * N * (2 * P ^ 2) + 3 * P) * w := by
    have e : tempV g - θ' = (dens g)⁻¹ * (((3 * dens g * tempV g - 3 * ρ' * θ') - 3 * ((dens g - ρ') * θ')) / 3) := by
      field_simp
      try ring
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hd0), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h8 : |(3 * dens g * tempV g - 3 * ρ' * θ') - 3 * ((dens g - ρ') * θ')| ≤
        ((1 + P) ^ 2 * w + 2 * (1 + P) * N * (2 * P ^ 2 * w)) + 3 * (w * P) := by
      refine (abs_sub _ _).trans (add_le_add h5 ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hθ'0]
      gcongr
      exact hb'.θ_le
    have h9 : 0 ≤ ((1 + P) ^ 2 * w + 2 * (1 + P) * N * (2 * P ^ 2 * w)) + 3 * (w * P) := by positivity
    calc _ ≤ P * ((((1 + P) ^ 2 * w + 2 * (1 + P) * N * (2 * P ^ 2 * w)) + 3 * (w * P)) / 1) := by
          gcongr
          norm_num
      _ = _ := by ring
  unfold parDist
  linarith

/-! ### The local Maxwellian has the same moments -/

/-- The hypotheses on `g` and its local Maxwellian that are used for the moments. -/
structure LocData (p P K : ℝ) (g : Vec3 → ℝ) : Prop where
  hp : 6 < p
  hP : 1 ≤ P
  nonneg : ∀ v, 0 ≤ g v
  bd : PBd p K g
  bdM : PBd p K (locMax g)
  box : ParBox P (dens g) (meanV g) (tempV g)

namespace LocData

variable {p P K : ℝ} {g : Vec3 → ℝ}

lemma dens_pos (h : LocData p P K g) : 0 < dens g :=
  (inv_pos.mpr (by linarith [h.hP] : 0 < P)).trans_le h.box.ρ_ge

lemma temp_pos (h : LocData p P K g) : 0 < tempV g :=
  (inv_pos.mpr (by linarith [h.hP] : 0 < P)).trans_le h.box.θ_ge

lemma bdG (h : LocData p P K g) : PBd p (K + K) (fun v => g v - locMax g v) := h.bd.sub h.bdM

lemma locMax_pos (h : LocData p P K g) (v : Vec3) : 0 < locMax g v :=
  maxwellian_pos h.dens_pos h.temp_pos _ v

lemma orth_zero (h : LocData p P K g) : ∫ v, (g v - locMax g v) = 0 := by
  rw [integral_sub (h.bd.integrable_self h.hp) (h.bdM.integrable_self h.hp)]
  unfold locMax
  rw [integral_maxwellian h.temp_pos]
  exact sub_self _

lemma orth_apply (h : LocData p P K g) (i : Fin 3) : ∫ v, (g v - locMax g v) * v i = 0 := by
  have e : (fun v : Vec3 => (g v - locMax g v) * v i) = fun v => g v * v i - locMax g v * v i := by
    ext v; ring
  rw [e, integral_sub (h.bd.integrable_apply h.hp i) (h.bdM.integrable_apply h.hp i),
    integral_apply_eq h.bd h.hp h.dens_pos.ne', ← integral_smul_apply (h.bdM.integrable_smul h.hp)]
  unfold locMax
  rw [integral_maxwellian_smul h.temp_pos]
  simp

lemma orth_sub_sq (h : LocData p P K g) : ∫ v, (g v - locMax g v) * ‖v - meanV g‖ ^ 2 = 0 := by
  have i1 : Integrable (fun v => g v * ‖v - meanV g‖ ^ 2) volume :=
    h.bd.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) (sub_sq_le_ang h.box.U_le)
  have i2 : Integrable (fun v => locMax g v * ‖v - meanV g‖ ^ 2) volume :=
    h.bdM.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) (sub_sq_le_ang h.box.U_le)
  have e : (fun v : Vec3 => (g v - locMax g v) * ‖v - meanV g‖ ^ 2) =
      fun v => g v * ‖v - meanV g‖ ^ 2 - locMax g v * ‖v - meanV g‖ ^ 2 := by ext v; ring
  have e2 : ∫ v : Vec3, locMax g v * ‖v - meanV g‖ ^ 2 = 3 * dens g * tempV g := by
    rw [← integral_maxwellian_norm_sub_sq h.temp_pos (meanV g)]
    congr 1; ext v; unfold locMax; ring
  rw [e, integral_sub i1 i2, integral_sub_sq_eq h.dens_pos.ne', e2, sub_self]

/-- `g - M_g` is orthogonal to the collision invariants. -/
lemma orth_poly (h : LocData p P K g) (a b0 b1 b2 c : ℝ) :
    ∫ v, (g v - locMax g v) * (a + b0 * v 0 + b1 * v 1 + b2 * v 2 + c * ‖v‖ ^ 2) = 0 := by
  have hG := h.bdG
  have j0 := hG.integrable_self h.hp
  have j1 := fun i => hG.integrable_apply h.hp i
  have j2 : Integrable (fun v => (g v - locMax g v) * ‖v - meanV g‖ ^ 2) volume :=
    hG.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) (sub_sq_le_ang h.box.U_le)
  set U := meanV g
  have e : (fun v : Vec3 => (g v - locMax g v) * (a + b0 * v 0 + b1 * v 1 + b2 * v 2 + c * ‖v‖ ^ 2)) =
      fun v => (((((a - c * ‖U‖ ^ 2) * (g v - locMax g v)) + (b0 + 2 * c * U 0) * ((g v - locMax g v) * v 0)) +
        (b1 + 2 * c * U 1) * ((g v - locMax g v) * v 1)) + (b2 + 2 * c * U 2) * ((g v - locMax g v) * v 2)) +
          c * ((g v - locMax g v) * ‖v - U‖ ^ 2) := by
    ext v
    rw [norm_sq_vec3 (v - U), norm_sq_vec3 v, norm_sq_vec3 U]
    simp only [PiLp.sub_apply]
    ring
  have k0 := j0.const_mul (a - c * ‖U‖ ^ 2)
  have k1 := k0.add ((j1 0).const_mul (b0 + 2 * c * U 0))
  have k2 := k1.add ((j1 1).const_mul (b1 + 2 * c * U 1))
  have k3 := k2.add ((j1 2).const_mul (b2 + 2 * c * U 2))
  rw [e]
  have s4 := integral_add k3 (j2.const_mul c)
  have s3 := integral_add k2 ((j1 2).const_mul (b2 + 2 * c * U 2))
  have s2 := integral_add k1 ((j1 1).const_mul (b1 + 2 * c * U 1))
  have s1 := integral_add k0 ((j1 0).const_mul (b0 + 2 * c * U 0))
  simp only [Pi.add_apply] at s1 s2 s3 s4
  rw [s4, s3, s2, s1]
  simp only [integral_const_mul]
  rw [h.orth_zero, h.orth_apply, h.orth_apply, h.orth_apply, h.orth_sub_sq]
  ring

/-- The stress is a moment of `g - M_g`. -/
lemma stress_eq (h : LocData p P K g) : stress g = ∫ v, (g v - locMax g v) * (v 0) ^ 2 := by
  have hv : velU g = meanV g 0 := velU_eq h.bd h.hp h.dens_pos.ne'
  set U := meanV g with hU
  have hq : ∀ v : Vec3, |(v 0 - U 0) ^ 2| ≤ (1 + P) ^ 2 * ang v ^ (2 : ℝ) := by
    intro v
    refine le_trans ?_ (sub_sq_le_ang h.box.U_le v)
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), norm_sq_vec3]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (v 1 - U 1), sq_nonneg (v 2 - U 2)]
  have i1 : Integrable (fun v => g v * (v 0 - U 0) ^ 2) volume :=
    h.bd.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) hq
  have i2 : Integrable (fun v => locMax g v * (v 0 - U 0) ^ 2) volume :=
    h.bdM.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) hq
  have i3 : Integrable (fun v => (g v - locMax g v) * (v 0 - U 0) ^ 2) volume :=
    h.bdG.integrable_mul (k := 2) (by linarith [h.hp]) (by fun_prop) hq
  have e2 : ∫ v : Vec3, locMax g v * (v 0 - U 0) ^ 2 = dens g * tempV g :=
    integral_maxwellian_coord_sq h.dens_pos h.temp_pos U
  have e3 := h.orth_poly (-(U 0) ^ 2) (2 * U 0) 0 0 0
  have i4 : Integrable (fun v => (g v - locMax g v) *
      (-(U 0) ^ 2 + 2 * U 0 * v 0 + 0 * v 1 + 0 * v 2 + 0 * ‖v‖ ^ 2)) volume := by
    have := ((h.bdG.integrable_self h.hp).const_mul (-(U 0) ^ 2)).add
      ((h.bdG.integrable_apply h.hp 0).const_mul (2 * U 0))
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; ring
  unfold stress
  rw [hv, ← e2]
  have e4 : (fun v : Vec3 => (v 0 - U 0) ^ 2 * g v) = fun v => g v * (v 0 - U 0) ^ 2 := by ext v; ring
  rw [e4, ← integral_sub i1 i2]
  have e5 : (fun v : Vec3 => (g v - locMax g v) * (v 0) ^ 2) = fun v =>
      (g v - locMax g v) * (v 0 - U 0) ^ 2 + (g v - locMax g v) *
        (-(U 0) ^ 2 + 2 * U 0 * v 0 + 0 * v 1 + 0 * v 2 + 0 * ‖v‖ ^ 2) := by ext v; ring
  rw [e5, integral_add i3 i4, e3, add_zero]
  congr 1; ext v; ring

end LocData

/-! ### The entropy relative to the local Maxwellian -/

lemma measurable_logM (ρ : ℝ) (U : Vec3) (θ : ℝ) : Measurable (logM ρ U θ) := by
  unfold logM; fun_prop

lemma relDensity_exp {x : ℝ} (hx : 0 ≤ x) (l : ℝ) :
    relDensity x (Real.exp l) = x * Real.log x - x * l - x + Real.exp l := by
  unfold relDensity
  rcases eq_or_lt_of_le hx with rfl | h
  · simp
  · rw [Real.log_div h.ne' (Real.exp_pos l).ne', Real.log_exp]; ring

lemma logM_sub_poly {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') (ρ ρ' : ℝ) (U U' : Vec3) :
    ∃ a b0 b1 b2 c : ℝ, ∀ v, logM ρ U θ v - logM ρ' U' θ' v = a + b0 * v 0 + b1 * v 1 + b2 * v 2 + c * ‖v‖ ^ 2 := by
  refine ⟨(Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖U‖ ^ 2 / (2 * θ)) -
    (Real.log ρ' - 3 / 2 * Real.log (2 * Real.pi * θ') - ‖U'‖ ^ 2 / (2 * θ')),
    U 0 / θ - U' 0 / θ', U 1 / θ - U' 1 / θ', U 2 / θ - U' 2 / θ', 1 / (2 * θ') - 1 / (2 * θ), fun v => ?_⟩
  unfold logM
  have e : ∀ V : Vec3, ‖v - V‖ ^ 2 = ‖v‖ ^ 2 - 2 * (V 0 * v 0 + V 1 * v 1 + V 2 * v 2) + ‖V‖ ^ 2 := by
    intro V
    rw [norm_sq_vec3 (v - V), norm_sq_vec3 v, norm_sq_vec3 V]
    simp only [PiLp.sub_apply]; ring
  rw [e U, e U']
  field_simp
  ring

/-- `(v₁ - U₁) |v - U|²`. -/
noncomputable def third (U v : Vec3) : ℝ := (v 0 - U 0) * ‖v - U‖ ^ 2

lemma measurable_third (U : Vec3) : Measurable (third U) := by unfold third; fun_prop

lemma abs_sub_apply_le {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) : |v 0 - U 0| ≤ (1 + P) * ang v := by
  have h2 : |(v - U) 0| ≤ ‖v - U‖ := by simpa using PiLp.norm_apply_le (v - U) 0
  exact h2.trans (norm_sub_le_ang hU v)

lemma abs_third_le {P : ℝ} {U : Vec3} (hU : ‖U‖ ≤ P) (v : Vec3) : |third U v| ≤ (1 + P) ^ 3 * ang v ^ (3 : ℝ) := by
  have h1 := abs_sub_apply_le hU v
  have h2 := norm_sub_le_ang hU v
  have h3 : ang v ^ (3 : ℝ) = ang v ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold third
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - U‖), h3]
  have h4 : 0 ≤ (1 + P) * ang v := (norm_nonneg _).trans h2
  calc _ ≤ ((1 + P) * ang v) * ((1 + P) * ang v) ^ 2 := by gcongr
    _ = _ := by ring

namespace LocData

variable {p P K : ℝ} {g : Vec3 → ℝ}

lemma locMax_eq_exp (h : LocData p P K g) (v : Vec3) :
    locMax g v = Real.exp (logM (dens g) (meanV g) (tempV g) v) := exp_logM h.dens_pos h.temp_pos _ v

lemma rel_nonneg (h : LocData p P K g) (v : Vec3) : 0 ≤ relDensity (g v) (locMax g v) :=
  relEntropy_integrand_nonneg (h.nonneg v) (h.locMax_pos v)

lemma measurable_rel (h : LocData p P K g) : Measurable (fun v => relDensity (g v) (locMax g v)) := by
  have h1 := h.bd.meas
  have h2 := h.bdM.meas
  unfold relDensity
  exact ((h1.mul (Real.measurable_log.comp (h1.div h2))).sub h1).add h2

/-- The Maxwellian with the moments of `g` minimizes the relative entropy. -/
lemma rel_le_velEnt (h : LocData p P K g) {ρ' θ' K' : ℝ} {U' : Vec3} (hb' : ParBox P ρ' U' θ')
    (hM' : PBd p K' (maxwellian ρ' U' θ')) (hi : Integrable (fun v => relDensity (g v) (locMax g v)) volume) :
    (∫ v, relDensity (g v) (locMax g v)) ≤ velEnt g (maxwellian ρ' U' θ') := by
  have hP0 : (0 : ℝ) < P⁻¹ := inv_pos.mpr (by linarith [h.hP])
  have hρ' : 0 < ρ' := hP0.trans_le hb'.ρ_ge
  have hθ' : 0 < θ' := hP0.trans_le hb'.θ_ge
  have hp2 : (2 : ℝ) < p - 3 := by linarith [h.hp]
  set l : Vec3 → ℝ := logM (dens g) (meanV g) (tempV g) with hl
  set l' : Vec3 → ℝ := logM ρ' U' θ' with hl'
  have hlm : Measurable (fun v => l v - l' v) := (measurable_logM _ _ _).sub (measurable_logM _ _ _)
  have hlb : ∀ v, |l v - l' v| ≤
      9 * P ^ 4 * parDist (dens g) (meanV g) (tempV g) ρ' U' θ' * ang v ^ (2 : ℝ) := by
    intro v; rw [Real.rpow_two]; exact logM_sub_le h.hP h.box hb' v
  have i1 := h.bdG.integrable_mul hp2 hlm hlb
  have i2 := h.bdM.integrable_mul hp2 hlm hlb
  have z1 : ∫ v, (g v - locMax g v) * (l v - l' v) = 0 := by
    obtain ⟨a, b0, b1, b2, c, hpol⟩ := logM_sub_poly h.temp_pos hθ' (dens g) ρ' (meanV g) U'
    rw [← h.orth_poly a b0 b1 b2 c]
    congr 1; ext v; rw [← hpol v]
  have e2 : ∀ v, relDensity (locMax g v) (maxwellian ρ' U' θ' v) =
      locMax g v * (l v - l' v) - locMax g v + maxwellian ρ' U' θ' v := by
    intro v
    rw [exp_logM hρ' hθ', relDensity_exp (h.locMax_pos v).le]
    nth_rewrite 2 [h.locMax_eq_exp v]
    rw [Real.log_exp]; ring
  have i3 : Integrable (fun v => relDensity (locMax g v) (maxwellian ρ' U' θ' v)) volume := by
    simp_rw [e2]
    exact (i2.sub (h.bdM.integrable_self h.hp)).add (hM'.integrable_self h.hp)
  have n3 : 0 ≤ ∫ v, relDensity (locMax g v) (maxwellian ρ' U' θ' v) :=
    integral_nonneg fun v => relEntropy_integrand_nonneg (h.locMax_pos v).le (maxwellian_pos hρ' hθ' _ v)
  have i12 : Integrable (fun v => relDensity (g v) (locMax g v) + (g v - locMax g v) * (l v - l' v)) volume := hi.add i1
  have e : ∀ v, relDensity (g v) (maxwellian ρ' U' θ' v) =
      (relDensity (g v) (locMax g v) + (g v - locMax g v) * (l v - l' v)) +
        relDensity (locMax g v) (maxwellian ρ' U' θ' v) := by
    intro v
    rw [e2 v, exp_logM hρ' hθ', relDensity_exp (h.nonneg v)]
    have e3 : relDensity (g v) (locMax g v) = g v * Real.log (g v) - g v * l v - g v + locMax g v := by
      rw [h.locMax_eq_exp v, relDensity_exp (h.nonneg v)]
    rw [e3]; ring
  unfold velEnt
  simp_rw [e]
  rw [integral_add i12 i3, integral_add hi i1, z1]
  linarith

lemma neg_logM_le (h : LocData p P K g) (v : Vec3) :
    -logM (dens g) (meanV g) (tempV g) v ≤ (P + 3 * Real.pi * P + (1 + P) ^ 2 * P) * ang v ^ 2 := by
  have hP := h.hP
  have hP0 : 0 < P := by linarith
  have hd := h.dens_pos
  have ht := h.temp_pos
  have hinv : ∀ {x : ℝ}, P⁻¹ ≤ x → x⁻¹ ≤ P := by
    intro x hx
    have := inv_anti₀ (inv_pos.mpr hP0) hx
    rwa [inv_inv] at this
  have h1 : -Real.log (dens g) ≤ P := by
    rw [← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    linarith [hinv h.box.ρ_ge]
  have h2 : 3 / 2 * Real.log (2 * Real.pi * tempV g) ≤ 3 * Real.pi * P := by
    have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi * tempV g)
    have h4 : 2 * Real.pi * tempV g ≤ 2 * Real.pi * P := by
      have := h.box.θ_le
      gcongr
    linarith
  have h3 : ‖v - meanV g‖ ^ 2 / (2 * tempV g) ≤ (1 + P) ^ 2 * P * ang v ^ 2 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_ang h.box.U_le v) 2
    have h5 : ‖v - meanV g‖ ^ 2 / (2 * tempV g) = ‖v - meanV g‖ ^ 2 * ((tempV g)⁻¹ / 2) := by field_simp
    have h6 := hinv h.box.θ_ge
    have h7 : 0 < (tempV g)⁻¹ := inv_pos.mpr ht
    rw [h5]
    calc _ ≤ ((1 + P) * ang v) ^ 2 * P := by gcongr; linarith
      _ = _ := by ring
  have ha : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
  have hpi := Real.pi_pos
  have h8 : 0 ≤ P + 3 * Real.pi * P := by positivity
  unfold logM
  nlinarith [mul_le_mul_of_nonneg_left ha h8]

lemma rel_le (h : LocData p P K g) {W : ℝ} (hW : 1 ≤ W) {v : Vec3} (hv : g v ≤ W) :
    relDensity (g v) (locMax g v) ≤
      (W + (P + 3 * Real.pi * P + (1 + P) ^ 2 * P)) * (ang v ^ 2 * |g v|) + |locMax g v| := by
  have h0 := h.nonneg v
  have h1 := h.neg_logM_le v
  set C := P + 3 * Real.pi * P + (1 + P) ^ 2 * P
  have e : relDensity (g v) (locMax g v) = g v * Real.log (g v) - g v * logM (dens g) (meanV g) (tempV g) v
      - g v + locMax g v := by
    rw [h.locMax_eq_exp v, relDensity_exp h0]
  have h2 : g v * Real.log (g v) ≤ g v * W := by
    rcases eq_or_lt_of_le h0 with h3 | h3
    · rw [← h3]; simp
    · have := Real.log_le_sub_one_of_pos h3
      exact mul_le_mul_of_nonneg_left (by linarith) h0
  have h3 := mul_le_mul_of_nonneg_left h1 h0
  have ha : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
  have h4 : g v * W ≤ W * (ang v ^ 2 * g v) := by
    have : g v ≤ ang v ^ 2 * g v := le_mul_of_one_le_left h0 ha
    nlinarith
  rw [e, abs_of_nonneg h0, abs_of_pos (h.locMax_pos v)]
  nlinarith

/-- The relative entropy with a larger weight is bounded. -/
lemma rel_weight (h : LocData p P K g) {W δ : ℝ} (hW : 1 ≤ W) (hδp : 3 + δ < p - 3)
    (hgW : ∀ᵐ v : Vec3 ∂volume, g v ≤ W) :
    Integrable (fun v => ang v ^ (1 + δ) * relDensity (g v) (locMax g v)) volume ∧
      (∫ v, ang v ^ (1 + δ) * relDensity (g v) (locMax g v)) ≤
        (W + (P + 3 * Real.pi * P + (1 + P) ^ 2 * P)) * (K * ∫ v : Vec3, ang v ^ (-(p - (3 + δ)))) +
          K * ∫ v : Vec3, ang v ^ (-(p - (1 + δ))) := by
  set C := W + (P + 3 * Real.pi * P + (1 + P) ^ 2 * P) with hC
  have hP := h.hP
  have hC0 : 0 ≤ C := by have := Real.pi_pos; positivity
  have i1 := (h.bd.integrable hδp).const_mul C
  have i2 := h.bdM.integrable (k := 1 + δ) (by linarith)
  have hle : ∀ᵐ v : Vec3 ∂volume, ang v ^ (1 + δ) * relDensity (g v) (locMax g v) ≤
      C * (ang v ^ (3 + δ) * |g v|) + ang v ^ (1 + δ) * |locMax g v| := by
    filter_upwards [hgW] with v hv
    have h1 := mul_le_mul_of_nonneg_left (h.rel_le hW hv) (ang_rpow_nonneg v (1 + δ))
    have h2 : ang v ^ (3 + δ) = ang v ^ (1 + δ) * ang v ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add (ang_pos v)]; congr 1; ring
    calc _ ≤ _ := h1
      _ = _ := by rw [h2]; ring
  have hm : Measurable (fun v => ang v ^ (1 + δ) * relDensity (g v) (locMax g v)) :=
    (measurable_ang.pow_const _).mul h.measurable_rel
  have i : Integrable (fun v => ang v ^ (1 + δ) * relDensity (g v) (locMax g v)) volume := by
    refine (i1.add i2).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hle] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (ang_rpow_nonneg v _) (h.rel_nonneg v))]
    exact hv
  refine ⟨i, (integral_mono_ae i (i1.add i2) hle).trans ?_⟩
  have e := integral_add i1 i2
  simp only [Pi.add_apply] at e ⊢
  rw [e, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.bd.wInt_le hδp) hC0) (h.bdM.wInt_le (by linarith))

/-- `∫ (v₁ - u) g log g` in terms of `h[g | M_g]` and of a moment of `g - M_g`. -/
lemma entFlux_eq (h : LocData p P K g) (hi : Integrable (fun v => ang v * relDensity (g v) (locMax g v)) volume) :
    Integrable (fun v => (v 0 - meanV g 0) * relDensity (g v) (locMax g v)) volume ∧
    entFlux g = (∫ v, (v 0 - meanV g 0) * relDensity (g v) (locMax g v)) -
      (2 * tempV g)⁻¹ * ∫ v, (g v - locMax g v) * third (meanV g) v := by
  have hv : velU g = meanV g 0 := velU_eq h.bd h.hp h.dens_pos.ne'
  set U := meanV g with hU
  have hUP : ‖U‖ ≤ P := h.box.U_le
  have hp := h.hp
  have j1 : Integrable (fun v => (v 0 - U 0) * relDensity (g v) (locMax g v)) volume := by
    refine (hi.const_mul (1 + P)).mono' ((by fun_prop : Measurable fun v : Vec3 => v 0 - U 0).mul
      h.measurable_rel).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.rel_nonneg v)]
    calc _ ≤ (1 + P) * ang v * relDensity (g v) (locMax g v) :=
          mul_le_mul_of_nonneg_right (abs_sub_apply_le hUP v) (h.rel_nonneg v)
      _ = _ := by ring
  refine ⟨j1, ?_⟩
  have q1 : ∀ v : Vec3, |v 0 - U 0| ≤ (1 + P) * ang v ^ (1 : ℝ) := by
    intro v; rw [Real.rpow_one]; exact abs_sub_apply_le hUP v
  have j2 : Integrable (fun v => g v * (v 0 - U 0)) volume :=
    h.bd.integrable_mul (k := 1) (by linarith) (by fun_prop) q1
  have j3 : Integrable (fun v => (g v - locMax g v) * (v 0 - U 0)) volume :=
    h.bdG.integrable_mul (k := 1) (by linarith) (by fun_prop) q1
  have j4 : Integrable (fun v => g v * third U v) volume :=
    h.bd.integrable_mul (k := 3) (by linarith) (measurable_third U) (abs_third_le hUP)
  have j5 : Integrable (fun v => locMax g v * third U v) volume :=
    h.bdM.integrable_mul (k := 3) (by linarith) (measurable_third U) (abs_third_le hUP)
  have z2 : ∫ v, g v * (v 0 - U 0) = 0 := by
    have e : (fun v : Vec3 => g v * (v 0 - U 0)) = fun v => g v * v 0 - U 0 * g v := by ext v; ring
    rw [e, integral_sub (h.bd.integrable_apply hp 0) ((h.bd.integrable_self hp).const_mul _), integral_const_mul,
      integral_apply_eq h.bd hp h.dens_pos.ne']
    unfold dens; ring
  have z3 : ∫ v, (g v - locMax g v) * (v 0 - U 0) = 0 := by
    rw [← h.orth_poly (-(U 0)) 1 0 0 0]
    congr 1; ext v; ring
  have z5 : ∫ v, locMax g v * third U v = 0 := integral_maxwellian_odd _ _ _
  have z4 : ∫ v, g v * third U v = ∫ v, (g v - locMax g v) * third U v := by
    have e : (fun v : Vec3 => (g v - locMax g v) * third U v) = fun v => g v * third U v - locMax g v * third U v := by
      ext v; ring
    rw [e, integral_sub j4 j5, z5, sub_zero]
  set c₀ := Real.log (dens g) - 3 / 2 * Real.log (2 * Real.pi * tempV g) with hc₀
  have e : ∀ v : Vec3, (v 0 - U 0) * (g v * Real.log (g v)) =
      (((v 0 - U 0) * relDensity (g v) (locMax g v) + c₀ * (g v * (v 0 - U 0))) -
        (2 * tempV g)⁻¹ * (g v * third U v)) + (g v - locMax g v) * (v 0 - U 0) := by
    intro v
    have e3 : relDensity (g v) (locMax g v) = g v * Real.log (g v) -
        g v * logM (dens g) U (tempV g) v - g v + locMax g v := by
      rw [h.locMax_eq_exp v, relDensity_exp (h.nonneg v)]
    have e4 : logM (dens g) U (tempV g) v = c₀ - (2 * tempV g)⁻¹ * ‖v - U‖ ^ 2 := by
      unfold logM; rw [hc₀]; ring
    rw [e3, e4]; unfold third; ring
  have k1 : Integrable (fun v => (v 0 - U 0) * relDensity (g v) (locMax g v) + c₀ * (g v * (v 0 - U 0))) volume :=
    j1.add (j2.const_mul c₀)
  have k2 : Integrable (fun v => ((v 0 - U 0) * relDensity (g v) (locMax g v) + c₀ * (g v * (v 0 - U 0))) -
      (2 * tempV g)⁻¹ * (g v * third U v)) volume := k1.sub (j4.const_mul _)
  unfold entFlux
  rw [hv]
  simp_rw [e]
  rw [integral_add k2 j3, integral_sub k1 (j4.const_mul _), integral_add j1 (j2.const_mul c₀), integral_const_mul,
    integral_const_mul, z2, z3, z4]
  ring

/-- The third moment of `g - M_g` changes little with the center. -/
lemma third_diff (h : LocData p P K g) {U U' : Vec3} (hU : ‖U‖ ≤ P) (hU' : ‖U'‖ ≤ P) :
    |(∫ v, (g v - locMax g v) * third U' v) - ∫ v, (g v - locMax g v) * third U v| ≤
      2 * ‖U - U'‖ * wInt 2 (fun v => g v - locMax g v) := by
  have hp := h.hp
  have j1 : Integrable (fun v => (g v - locMax g v) * third U v) volume :=
    h.bdG.integrable_mul (k := 3) (by linarith) (measurable_third U) (abs_third_le hU)
  have j2 : Integrable (fun v => (g v - locMax g v) * third U' v) volume :=
    h.bdG.integrable_mul (k := 3) (by linarith) (measurable_third U') (abs_third_le hU')
  set V := U - U' with hV
  have hq : ∀ v : Vec3, |2 * v 0 * inner ℝ V v| ≤ 2 * ‖V‖ * ang v ^ (2 : ℝ) := by
    intro v
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    have h1 := abs_apply_le_ang v 0
    have h2 := (abs_real_inner_le_norm V v).trans (mul_le_mul_of_nonneg_left (norm_le_ang v) (norm_nonneg V))
    have h3 := (ang_pos v).le
    calc _ ≤ 2 * ang v * (‖V‖ * ang v) := by gcongr
      _ = _ := by ring
  have j3 : Integrable (fun v => (g v - locMax g v) * (2 * v 0 * inner ℝ V v)) volume :=
    h.bdG.integrable_mul (k := 2) (by linarith) (by fun_prop) hq
  have hpol := h.orth_poly (-(U' 0) * ‖U'‖ ^ 2 + U 0 * ‖U‖ ^ 2)
    (‖U'‖ ^ 2 - ‖U‖ ^ 2 + 2 * U' 0 * U' 0 - 2 * U 0 * U 0) (2 * U' 0 * U' 1 - 2 * U 0 * U 1)
    (2 * U' 0 * U' 2 - 2 * U 0 * U 2) (U 0 - U' 0)
  have e1 : (fun v : Vec3 => (g v - locMax g v) * third U' v - (g v - locMax g v) * third U v) = fun v =>
      (g v - locMax g v) * (2 * v 0 * inner ℝ V v) + (g v - locMax g v) *
        (-(U' 0) * ‖U'‖ ^ 2 + U 0 * ‖U‖ ^ 2 +
          (‖U'‖ ^ 2 - ‖U‖ ^ 2 + 2 * U' 0 * U' 0 - 2 * U 0 * U 0) * v 0 + (2 * U' 0 * U' 1 - 2 * U 0 * U 1) * v 1 +
          (2 * U' 0 * U' 2 - 2 * U 0 * U 2) * v 2 + (U 0 - U' 0) * ‖v‖ ^ 2) := by
    ext v
    unfold third
    rw [inner_vec3, norm_sq_vec3 (v - U), norm_sq_vec3 (v - U'), norm_sq_vec3 v, norm_sq_vec3 U, norm_sq_vec3 U', hV]
    simp only [PiLp.sub_apply]
    ring
  have j4 : Integrable (fun v => (g v - locMax g v) *
        (-(U' 0) * ‖U'‖ ^ 2 + U 0 * ‖U‖ ^ 2 +
          (‖U'‖ ^ 2 - ‖U‖ ^ 2 + 2 * U' 0 * U' 0 - 2 * U 0 * U 0) * v 0 + (2 * U' 0 * U' 1 - 2 * U 0 * U 1) * v 1 +
          (2 * U' 0 * U' 2 - 2 * U 0 * U 2) * v 2 + (U 0 - U' 0) * ‖v‖ ^ 2)) volume := by
    refine ((j2.sub j1).sub j3).congr (Eventually.of_forall fun v => ?_)
    have := congrFun e1 v
    simp only [Pi.sub_apply] at this ⊢
    linarith
  rw [← integral_sub j2 j1, e1, integral_add j3 j4, hpol, add_zero]
  exact h.bdG.abs_integral_mul_le (k := 2) (by linarith) hq

end LocData

/-- Interpolation between the entropy and the entropy with a larger weight. -/
lemma interp_ang {δ α E₀ K₂ : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hαδ : 2 * α ≤ δ / (1 + δ)) (hE₀ : 0 ≤ E₀) (hK₂ : 0 ≤ K₂)
    {h : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ h v) (hi : Integrable h volume)
    (hi1 : Integrable (fun v => ang v * h v) volume) (hi2 : Integrable (fun v => ang v ^ (1 + δ) * h v) volume)
    (hK : (∫ v, ang v ^ (1 + δ) * h v) ≤ K₂) {e : ℝ} (he : (∫ v, h v) ≤ e) (heE : e ≤ E₀) :
    (∫ v, ang v * h v) ≤ (1 + E₀ + K₂) * e ^ (2 * α) := by
  have hE : 0 ≤ ∫ v, h v := integral_nonneg h0
  have he0 : 0 ≤ e := hE.trans he
  have key : ∀ R : ℝ, 1 ≤ R → (∫ v, ang v * h v) ≤ R * e + R ^ (-δ) * K₂ := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hpt : ∀ v, ang v * h v ≤ R * h v + R ^ (-δ) * (ang v ^ (1 + δ) * h v) := by
      intro v
      have hn : 0 ≤ R ^ (-δ) * ang v ^ (1 + δ) := mul_nonneg (Real.rpow_nonneg hR0.le _) (ang_rpow_nonneg v _)
      have : ang v ≤ R + R ^ (-δ) * ang v ^ (1 + δ) := by
        rcases le_total (ang v) R with h1 | h1
        · linarith
        · have h2 : R ^ (-δ) * ang v ^ (1 + δ) = ang v * (ang v ^ δ / R ^ δ) := by
            rw [Real.rpow_add (ang_pos v), Real.rpow_one, Real.rpow_neg hR0.le]; ring
          have h3 : 1 ≤ ang v ^ δ / R ^ δ := by
            rw [one_le_div (Real.rpow_pos_of_pos hR0 δ)]
            exact Real.rpow_le_rpow hR0.le h1 hδ.le
          rw [h2]
          nlinarith [ang_pos v]
      calc _ ≤ (R + R ^ (-δ) * ang v ^ (1 + δ)) * h v := mul_le_mul_of_nonneg_right this (h0 v)
        _ = _ := by ring
    have hR' : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
    calc _ ≤ ∫ v, (R * h v + R ^ (-δ) * (ang v ^ (1 + δ) * h v)) :=
          integral_mono hi1 ((hi.const_mul R).add (hi2.const_mul _)) hpt
      _ = R * (∫ v, h v) + R ^ (-δ) * ∫ v, ang v ^ (1 + δ) * h v := by
          rw [integral_add (hi.const_mul R) (hi2.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := by gcongr
  have hC : 0 ≤ 1 + E₀ + K₂ := by linarith
  rcases eq_or_lt_of_le he0 with h1 | h1
  · have h2 : ∫ v, h v = 0 := le_antisymm (by rw [h1]; exact he) hE
    have h3 := (integral_eq_zero_iff_of_nonneg h0 hi).mp h2
    have h4 : ∫ v, ang v * h v = 0 := by
      rw [← integral_zero Vec3 ℝ (μ := volume)]
      refine integral_congr_ae ?_
      filter_upwards [h3] with v hv
      simp only [Pi.zero_apply] at hv
      rw [hv, mul_zero]
    rw [h4]
    exact mul_nonneg hC (Real.rpow_nonneg he0 _)
  rcases le_total e 1 with h2 | h2
  · have hd : 0 < 1 + δ := by linarith
    have hR : 1 ≤ e ^ (-(1 / (1 + δ))) := by
      rw [Real.rpow_neg he0]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos h1 _)).mpr (Real.rpow_le_one he0 h2 (by positivity))
    have h3 := key _ hR
    have e1 : e ^ (-(1 / (1 + δ))) * e = e ^ (δ / (1 + δ)) := by
      nth_rewrite 2 [← Real.rpow_one e]
      rw [← Real.rpow_add h1]; congr 1; field_simp; ring
    have e2 : (e ^ (-(1 / (1 + δ)))) ^ (-δ) = e ^ (δ / (1 + δ)) := by
      rw [← Real.rpow_mul he0]; congr 1; field_simp
    rw [e1, e2] at h3
    have h4 : e ^ (δ / (1 + δ)) ≤ e ^ (2 * α) := Real.rpow_le_rpow_of_exponent_ge h1 h2 hαδ
    have h5 : 0 ≤ e ^ (2 * α) := Real.rpow_nonneg he0 _
    calc _ ≤ _ := h3
      _ = (1 + K₂) * e ^ (δ / (1 + δ)) := by ring
      _ ≤ (1 + K₂) * e ^ (2 * α) := by gcongr
      _ ≤ _ := by nlinarith
  · have h3 := key 1 le_rfl
    rw [Real.one_rpow] at h3
    have h4 : 1 ≤ e ^ (2 * α) := Real.one_le_rpow h2 (by linarith)
    nlinarith

end GasFollowsEuler.ErrDenseAux
