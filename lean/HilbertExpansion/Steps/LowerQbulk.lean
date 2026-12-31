-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The tested collision term of any gas
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- A gas with a finite norm has a finite mass and a finite first moment. -/
private lemma lqb_int {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable g ∧ ∀ U : Vec3, Integrable (fun v : Vec3 => ‖v - U‖ * g v) := by
  first
    | refine ⟨hg.integrable, fun U => ?_⟩
      refine velFin_int hg (by fun_prop) (C := 1 + ‖U‖) (by positivity) fun v => ?_
      rw [abs_of_nonneg (norm_nonneg _)]
      have h1 := norm_sub_le v U
      have h2 := norm_le_ang v
      have h3 := one_le_ang_sq v
      have h4 : ang v ≤ ang v ^ 2 := le_self_pow₀ (one_le_ang v) (by norm_num)
      have h5 : ‖U‖ * 1 ≤ ‖U‖ * ang v ^ 2 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      linarith

private lemma lqb_dens (g : Vec3 → ℝ) : dens g = ∫ v : Vec3, g v := by
  first
    | rfl
    | simp [dens]

/-! ### Collisions preserve the measure -/

/-- Polar coordinates for functions with values in `[0, ∞]`. -/
private lemma lqb_polar {H : Vec3 → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z : Vec3, H z) =
      ∫⁻ r : Ioi (0 : ℝ), ∫⁻ σ : Sphere2, H (r.1 • σ.1) ∂((volume : Measure Vec3).toSphere)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1)) := by
  first
    | haveI : Nontrivial Vec3 := by
        first
          | infer_instance
          | exact Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
      have h0 : MeasurableSet ({(0 : Vec3)}ᶜ : Set Vec3) := (measurableSet_singleton _).compl
      have hp := (volume : Measure Vec3).measurePreserving_homeomorphUnitSphereProd
      have hk : Measurable fun q : Sphere2 × Ioi (0 : ℝ) => (q.2.1 • q.1.1 : Vec3) := by
        first
          | fun_prop
          | exact Continuous.measurable (by fun_prop)
      have hF : Measurable fun q : Sphere2 × Ioi (0 : ℝ) => H (q.2.1 • q.1.1) := hH.comp hk
      have e1 : (∫⁻ z : Vec3, H z) =
          ∫⁻ z : ({(0 : Vec3)}ᶜ : Set Vec3), H z.1 ∂((volume : Measure Vec3).comap Subtype.val) := by
        have h := lintegral_subtype_comap (μ := (volume : Measure Vec3)) h0 H
        first
          | rw [Measure.restrict_compl_singleton] at h
          | rw [restrict_compl_singleton] at h
        exact h.symm
      have e2 : (∫⁻ z : ({(0 : Vec3)}ᶜ : Set Vec3), H z.1 ∂((volume : Measure Vec3).comap Subtype.val)) =
          ∫⁻ q : Sphere2 × Ioi (0 : ℝ), H (q.2.1 • q.1.1)
            ∂((volume : Measure Vec3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1))) := by
        refine Eq.trans ?_ (hp.lintegral_comp' hF.aemeasurable)
        refine lintegral_congr fun z => ?_
        have h : (homeomorphUnitSphereProd Vec3 z).2.1 • (homeomorphUnitSphereProd Vec3 z).1.1 = z.1 :=
          congrArg Subtype.val ((homeomorphUnitSphereProd Vec3).symm_apply_apply z)
        exact (congrArg H h).symm
      exact (e1.trans e2).trans (lintegral_prod_symm' _ hF)

/-- The mean over the directions does not change the integral. -/
private lemma lqb_rot {G : Vec3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z : Vec3, ∫⁻ σ : Sphere2, G (‖z‖ • σ.1) ∂sphereProb) = ∫⁻ z : Vec3, G z := by
  first
    | obtain ⟨S, hS⟩ : ∃ S : Measure Sphere2, S = (volume : Measure Vec3).toSphere := ⟨_, rfl⟩
      haveI : IsFiniteMeasure S := by rw [hS]; infer_instance
      have hd : sphereProb = (S univ)⁻¹ • S := by rw [hS]; rfl
      have hc : (S univ)⁻¹ * S univ = 1 := by
        have h : sphereProb univ = 1 := measure_univ
        rw [hd, Measure.smul_apply, smul_eq_mul] at h
        exact h
      have hs : ∀ F : Sphere2 → ℝ≥0∞, (∫⁻ σ, F σ ∂sphereProb) = (S univ)⁻¹ * ∫⁻ σ, F σ ∂S := by
        intro F
        rw [hd, lintegral_smul_measure, smul_eq_mul] <;> fail
      have hk : Measurable fun q : ℝ × Sphere2 => (q.1 • q.2.1 : Vec3) := by
        first
          | fun_prop
          | exact Continuous.measurable (by fun_prop)
      have hGk : Measurable fun q : ℝ × Sphere2 => G (q.1 • q.2.1) := hG.comp hk
      have hK : Measurable fun r : ℝ => ∫⁻ σ : Sphere2, G (r • σ.1) ∂S := hGk.lintegral_prod_right'
      have hKn : Measurable fun z : Vec3 => ∫⁻ σ : Sphere2, G (‖z‖ • σ.1) ∂S := hK.comp measurable_norm
      have hH : Measurable fun z : Vec3 => ∫⁻ σ : Sphere2, G (‖z‖ • σ.1) ∂sphereProb := by
        have h : (fun z : Vec3 => ∫⁻ σ : Sphere2, G (‖z‖ • σ.1) ∂sphereProb) =
            fun z : Vec3 => (S univ)⁻¹ * ∫⁻ σ : Sphere2, G (‖z‖ • σ.1) ∂S :=
          funext fun z => hs fun σ => G (‖z‖ • σ.1)
        rw [h]
        exact hKn.const_mul _
      have p1 := lqb_polar hH
      have p2 := lqb_polar hG
      rw [← hS] at p1 p2
      refine p1.trans (Eq.trans ?_ p2.symm)
      refine lintegral_congr fun r => ?_
      have hr : (0 : ℝ) < r.1 := r.2
      have e : ∀ σ : Sphere2, (∫⁻ τ : Sphere2, G (‖r.1 • σ.1‖ • τ.1) ∂sphereProb) =
          (S univ)⁻¹ * ∫⁻ τ : Sphere2, G (r.1 • τ.1) ∂S := by
        intro σ
        have hσ : ‖σ.1‖ = 1 := norm_eq_of_mem_sphere σ
        have h1 : ‖r.1 • σ.1‖ = r.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hσ, mul_one] <;> fail
        rw [h1]
        exact hs fun τ => G (r.1 • τ.1)
      refine (lintegral_congr e).trans ?_
      rw [lintegral_const, mul_right_comm, hc, one_mul] <;> fail

/-- The center `c` and the difference `z` of two velocities as coordinates. -/
private lemma lqb_center {F : Vec3 × Vec3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, F (v, w)) =
      ∫⁻ c : Vec3, ∫⁻ z : Vec3, F (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) := by
  first
    | have k1 : Measurable fun q : Vec3 × Vec3 => ((q.1, q.1 - q.2) : Vec3 × Vec3) := by fun_prop
      have k2 : Measurable fun q : Vec3 × Vec3 =>
          ((q.2 + (1 / 2 : ℝ) • q.1, q.2 - (1 / 2 : ℝ) • q.1) : Vec3 × Vec3) := by fun_prop
      have m1 : Measurable fun q : Vec3 × Vec3 => F (q.1, q.1 - q.2) := hF.comp k1
      have m2 : Measurable fun q : Vec3 × Vec3 =>
          F (q.2 + (1 / 2 : ℝ) • q.1, q.2 - (1 / 2 : ℝ) • q.1) := hF.comp k2
      have e1 : ∀ v : Vec3, (∫⁻ w : Vec3, F (v, w)) = ∫⁻ z : Vec3, F (v, v - z) := fun v =>
        (lintegral_sub_left_eq_self (fun w : Vec3 => F (v, w)) v).symm
      have e2 : ∀ z : Vec3, (∫⁻ v : Vec3, F (v, v - z)) =
          ∫⁻ c : Vec3, F (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) := by
        intro z
        refine (lintegral_add_right_eq_self (fun v : Vec3 => F (v, v - z)) ((1 / 2 : ℝ) • z)).symm.trans ?_
        refine lintegral_congr fun c => ?_
        have h : c + (1 / 2 : ℝ) • z - z = c - (1 / 2 : ℝ) • z := by module
        exact congrArg (fun a : Vec3 => F (c + (1 / 2 : ℝ) • z, a)) h
      calc (∫⁻ v : Vec3, ∫⁻ w : Vec3, F (v, w)) = ∫⁻ v : Vec3, ∫⁻ z : Vec3, F (v, v - z) :=
            lintegral_congr e1
        _ = ∫⁻ z : Vec3, ∫⁻ v : Vec3, F (v, v - z) :=
            lintegral_lintegral_swap (f := fun v z : Vec3 => F (v, v - z)) m1.aemeasurable
        _ = ∫⁻ z : Vec3, ∫⁻ c : Vec3, F (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) :=
            lintegral_congr e2
        _ = ∫⁻ c : Vec3, ∫⁻ z : Vec3, F (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z) :=
            lintegral_lintegral_swap
              (f := fun z c : Vec3 => F (c + (1 / 2 : ℝ) • z, c - (1 / 2 : ℝ) • z)) m2.aemeasurable

/-- The velocities after a collision, in the coordinates of `lqb_center`. -/
private lemma lqb_post (c z s : Vec3) :
    vPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) s = c + (1 / 2 : ℝ) • (‖z‖ • s) ∧
      wPost (c + (1 / 2 : ℝ) • z) (c - (1 / 2 : ℝ) • z) s = c - (1 / 2 : ℝ) • (‖z‖ • s) := by
  first
    | have hz : (c + (1 / 2 : ℝ) • z) - (c - (1 / 2 : ℝ) • z) = z := by module
      have hs : (c + (1 / 2 : ℝ) • z) + (c - (1 / 2 : ℝ) • z) = (2 : ℝ) • c := by module
      constructor
      · unfold vPost
        rw [hz, hs]
        module
      · unfold wPost
        rw [hz, hs]
        module

private lemma lqb_post_meas :
    Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ((vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1) : Vec3 × Vec3) := by
  first
    | unfold vPost wPost
      fun_prop
    | unfold vPost wPost
      exact Continuous.measurable (by fun_prop)

/-- The change of variables `(v, w) ↦ (v', w')`. -/
private lemma lqb_coll {F : Vec3 × Vec3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F (vPost v w σ.1, wPost v w σ.1) ∂sphereProb) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, F (v, w) := by
  first
    | have m : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
          F (vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1) := hF.comp lqb_post_meas
      have hI : Measurable fun p : Vec3 × Vec3 =>
          ∫⁻ σ : Sphere2, F (vPost p.1 p.2 σ.1, wPost p.1 p.2 σ.1) ∂sphereProb := m.lintegral_prod_right'
      refine (lqb_center hI).trans (Eq.trans ?_ (lqb_center hF).symm)
      refine lintegral_congr fun c => ?_
      have k : Measurable fun y : Vec3 =>
          ((c + (1 / 2 : ℝ) • y, c - (1 / 2 : ℝ) • y) : Vec3 × Vec3) := by fun_prop
      have hG : Measurable fun y : Vec3 => F (c + (1 / 2 : ℝ) • y, c - (1 / 2 : ℝ) • y) := hF.comp k
      refine Eq.trans ?_ (lqb_rot hG)
      refine lintegral_congr fun z => ?_
      refine lintegral_congr fun σ => ?_
      exact congrArg₂ (fun a b : Vec3 => F (a, b)) (lqb_post c z σ.1).1 (lqb_post c z σ.1).2

/-- The relative speed does not change in a collision. -/
private lemma lqb_speed (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1 - wPost v w σ.1‖ = ‖v - w‖ := by
  first
    | have h : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by
        unfold vPost wPost
        module
      have hσ : ‖σ.1‖ = 1 := norm_eq_of_mem_sphere σ
      rw [h, norm_smul, hσ, mul_one, norm_norm] <;> fail

/-! ### The mass of the collision term -/

/-- The modulus of an integral, for any function. -/
private lemma lqb_abs_int {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ENNReal.ofReal |∫ a, f a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |f a| ∂μ := by
  first
    | simpa only [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm (μ := μ) f
    | simpa only [Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm (μ := μ) f

/-- A measurable function above the gas that is equal to it almost everywhere. -/
private lemma lqb_major {g : Vec3 → ℝ} (hi : Integrable g) :
    ∃ f : Vec3 → ℝ≥0∞, Measurable f ∧ (∀ v, ENNReal.ofReal (g v) ≤ f v) ∧
      ∀ᵐ v : Vec3, f v = ENNReal.ofReal (g v) := by
  first
    | have hm : AEMeasurable (fun v : Vec3 => ENNReal.ofReal (g v)) volume := hi.aemeasurable.ennreal_ofReal
      obtain ⟨k, hk, he⟩ := hm
      have he' : ∀ᵐ v : Vec3, ENNReal.ofReal (g v) = k v := he
      obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 he')
      have hNa : ∀ᵐ v : Vec3, v ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
      refine ⟨fun v => k v + N.indicator (fun _ => (⊤ : ℝ≥0∞)) v,
        hk.add (measurable_const.indicator hNm), fun v => ?_, ?_⟩
      · change ENNReal.ofReal (g v) ≤ k v + N.indicator (fun _ => (⊤ : ℝ≥0∞)) v
        by_cases hv : v ∈ N
        · rw [indicator_of_mem hv, add_top]
          exact le_top
        · have h : ENNReal.ofReal (g v) = k v := by
            by_contra hne
            exact hv (hN hne)
          rw [h]
          exact le_self_add
      · filter_upwards [he', hNa] with v h1 h2
        change k v + N.indicator (fun _ => (⊤ : ℝ≥0∞)) v = ENNReal.ofReal (g v)
        rw [indicator_of_notMem h2, add_zero, h1] <;> fail

/-- The number of collisions of two velocities. -/
private noncomputable def lqbF (f : Vec3 → ℝ≥0∞) (p : Vec3 × Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal ‖p.1 - p.2‖ * (f p.1 * f p.2)

private lemma lqbF_meas {f : Vec3 → ℝ≥0∞} (hf : Measurable f) : Measurable (lqbF f) := by
  first
    | have h1 : Measurable fun p : Vec3 × Vec3 => ENNReal.ofReal ‖p.1 - p.2‖ :=
        ((measurable_fst.sub measurable_snd).norm).ennreal_ofReal
      exact h1.mul ((hf.comp measurable_fst).mul (hf.comp measurable_snd))

private lemma lqb_mul_le {a b c d : ℝ≥0∞} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  first
    | exact mul_le_mul' h1 h2
    | gcongr

private lemma lqbF_point {g : Vec3 → ℝ} {f : Vec3 → ℝ≥0∞} (h0 : ∀ v, 0 ≤ g v)
    (hf : ∀ v, ENNReal.ofReal (g v) ≤ f v) (a b : Vec3) :
    ENNReal.ofReal |‖a - b‖ * (g a * g b)| ≤ lqbF f (a, b) := by
  first
    | have h : 0 ≤ ‖a - b‖ * (g a * g b) := mul_nonneg (norm_nonneg _) (mul_nonneg (h0 a) (h0 b))
      rw [abs_of_nonneg h, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (h0 a)]
      exact lqb_mul_le le_rfl (lqb_mul_le (hf a) (hf b))

/-- The gain term at one velocity. -/
private lemma lqb_gain {g : Vec3 → ℝ} {f : Vec3 → ℝ≥0∞} (h0 : ∀ v, 0 ≤ g v)
    (hf : ∀ v, ENNReal.ofReal (g v) ≤ f v) (v : Vec3) :
    ENNReal.ofReal |Qplus g g v| ≤
      ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, lqbF f (vPost v w σ.1, wPost v w σ.1) ∂sphereProb := by
  first
    | unfold Qplus
      refine (lqb_abs_int volume _).trans (lintegral_mono fun w => ?_)
      refine (lqb_abs_int sphereProb _).trans (lintegral_mono fun σ => ?_)
      have h := lqbF_point h0 hf (vPost v w σ.1) (wPost v w σ.1)
      rw [lqb_speed v w σ] at h
      exact h

/-- The loss term at one velocity. -/
private lemma lqb_loss {g : Vec3 → ℝ} {f : Vec3 → ℝ≥0∞} (h0 : ∀ v, 0 ≤ g v)
    (hf : ∀ v, ENNReal.ofReal (g v) ≤ f v) (v : Vec3) :
    ENNReal.ofReal |g v * nu g v| ≤ ∫⁻ w : Vec3, lqbF f (v, w) := by
  first
    | have e : g v * nu g v = ∫ w : Vec3, ‖v - w‖ * (g v * g w) := by
        unfold nu
        refine (integral_const_mul (g v) (fun w : Vec3 => ‖v - w‖ * g w)).symm.trans ?_
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        change g v * (‖v - w‖ * g w) = ‖v - w‖ * (g v * g w)
        ring1
      rw [e]
      exact (lqb_abs_int volume _).trans (lintegral_mono fun w => lqbF_point h0 hf v w)

/-- The number of collisions is at most twice the mass times the first moment about any center. -/
private lemma lqb_count {f : Vec3 → ℝ≥0∞} (hf : Measurable f) (U : Vec3) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, lqbF f (v, w)) ≤
      2 * ((∫⁻ v : Vec3, f v) * ∫⁻ v : Vec3, ENNReal.ofReal ‖v - U‖ * f v) := by
  first
    | have hn : Measurable fun v : Vec3 => ENNReal.ofReal ‖v - U‖ :=
        ((measurable_id.sub measurable_const).norm).ennreal_ofReal
      have hj : Measurable fun v : Vec3 => ENNReal.ofReal ‖v - U‖ * f v := hn.mul hf
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ∫⁻ v : Vec3, f v := ⟨_, rfl⟩
      obtain ⟨J, hJ⟩ : ∃ J : ℝ≥0∞, J = ∫⁻ v : Vec3, ENNReal.ofReal ‖v - U‖ * f v := ⟨_, rfl⟩
      rw [← hM, ← hJ]
      have hp : ∀ v w : Vec3, lqbF f (v, w) ≤
          (ENNReal.ofReal ‖v - U‖ * f v) * f w + f v * (ENNReal.ofReal ‖w - U‖ * f w) := by
        intro v w
        have ht : ‖v - w‖ ≤ ‖v - U‖ + ‖w - U‖ := by
          have h := norm_sub_le (v - U) (w - U)
          rwa [sub_sub_sub_cancel_right] at h
        have ht' : ENNReal.ofReal ‖v - w‖ ≤ ENNReal.ofReal ‖v - U‖ + ENNReal.ofReal ‖w - U‖ :=
          (ENNReal.ofReal_le_ofReal ht).trans ENNReal.ofReal_add_le
        calc lqbF f (v, w) = ENNReal.ofReal ‖v - w‖ * (f v * f w) := rfl
          _ ≤ (ENNReal.ofReal ‖v - U‖ + ENNReal.ofReal ‖w - U‖) * (f v * f w) := lqb_mul_le ht' le_rfl
          _ = (ENNReal.ofReal ‖v - U‖ * f v) * f w + f v * (ENNReal.ofReal ‖w - U‖ * f w) := by ring1
      have hin : ∀ v : Vec3, (∫⁻ w : Vec3, lqbF f (v, w)) ≤
          (ENNReal.ofReal ‖v - U‖ * f v) * M + f v * J := by
        intro v
        refine (lintegral_mono fun w => hp v w).trans (le_of_eq ?_)
        rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul _ hf, lintegral_const_mul _ hj,
          ← hM, ← hJ] <;> fail
      refine (lintegral_mono fun v => hin v).trans (le_of_eq ?_)
      rw [lintegral_add_left (hj.mul_const _), lintegral_mul_const _ hj, lintegral_mul_const _ hf,
        ← hM, ← hJ]
      ring1

/-- The mass of the collision term. -/
private lemma lqb_Q_mass {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (hi : Integrable g) (U : Vec3)
    (h1 : Integrable (fun v : Vec3 => ‖v - U‖ * g v)) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ENNReal.ofReal (4 * ((∫ v : Vec3, g v) * ∫ v : Vec3, ‖v - U‖ * g v)) := by
  first
    | obtain ⟨f, hfm, hf, hfe⟩ := lqb_major hi
      have hF := lqbF_meas hfm
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∫ v : Vec3, g v := ⟨_, rfl⟩
      obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ v : Vec3, ‖v - U‖ * g v := ⟨_, rfl⟩
      have hR0 : 0 ≤ R := by
        rw [hR]
        exact integral_nonneg fun v => h0 v
      have hJ0 : 0 ≤ J := by
        rw [hJ]
        exact integral_nonneg fun v => mul_nonneg (norm_nonneg _) (h0 v)
      have eM : (∫⁻ v : Vec3, f v) = ENNReal.ofReal R := by
        rw [hR, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => h0 v)]
        exact lintegral_congr_ae hfe
      have eJ : (∫⁻ v : Vec3, ENNReal.ofReal ‖v - U‖ * f v) = ENNReal.ofReal J := by
        rw [hJ, ofReal_integral_eq_lintegral_ofReal h1
          (Eventually.of_forall fun v => mul_nonneg (norm_nonneg _) (h0 v))]
        refine lintegral_congr_ae ?_
        filter_upwards [hfe] with v hv
        rw [hv, ENNReal.ofReal_mul (norm_nonneg _)] <;> fail
      have hD := lqb_count hfm U
      rw [eM, eJ, ← ENNReal.ofReal_mul hR0] at hD
      have hpt : ∀ v : Vec3, ENNReal.ofReal |Q g v| ≤
          (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, lqbF f (vPost v w σ.1, wPost v w σ.1) ∂sphereProb) +
            ∫⁻ w : Vec3, lqbF f (v, w) := by
        intro v
        have h : |Q g v| ≤ |Qplus g g v| + |g v * nu g v| := by
          unfold Q
          have h := norm_sub_le (Qplus g g v) (g v * nu g v)
          simpa only [Real.norm_eq_abs] using h
        exact ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le).trans
          (add_le_add (lqb_gain h0 hf v) (lqb_loss h0 hf v))
      have hB : Measurable fun v : Vec3 => ∫⁻ w : Vec3, lqbF f (v, w) := hF.lintegral_prod_right'
      have hx : 0 ≤ R * J := mul_nonneg hR0 hJ0
      have h4 : ENNReal.ofReal (4 * (R * J)) =
          2 * ENNReal.ofReal (R * J) + 2 * ENNReal.ofReal (R * J) := by
        have h : 4 * (R * J) = (R * J + R * J) + (R * J + R * J) := by ring1
        rw [h, ENNReal.ofReal_add (add_nonneg hx hx) (add_nonneg hx hx), ENNReal.ofReal_add hx hx,
          two_mul] <;> fail
      rw [← hR, ← hJ, h4]
      refine (lintegral_mono fun v => hpt v).trans ?_
      rw [lintegral_add_right _ hB, lqb_coll hF]
      exact add_le_add hD hD

/-- The integral of the collision term against a bounded function. -/
private lemma lqb_weak {ψ : Vec3 → ℝ} {b : ℝ} (hb : ∀ v, |ψ v| ≤ b) {g : Vec3 → ℝ}
    (h0 : ∀ v, 0 ≤ g v) (hi : Integrable g) (U : Vec3)
    (h1 : Integrable (fun v : Vec3 => ‖v - U‖ * g v)) :
    |∫ v, Q g v * ψ v| ≤ 4 * b * ((∫ v : Vec3, g v) * ∫ v : Vec3, ‖v - U‖ * g v) := by
  first
    | have hb0 : 0 ≤ b := (abs_nonneg (ψ 0)).trans (hb 0)
      have hQ := lqb_Q_mass h0 hi U h1
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (∫ v : Vec3, g v) * ∫ v : Vec3, ‖v - U‖ * g v := ⟨_, rfl⟩
      rw [← hX] at hQ ⊢
      have hX0 : 0 ≤ X := by
        rw [hX]
        exact mul_nonneg (integral_nonneg fun v => h0 v)
          (integral_nonneg fun v => mul_nonneg (norm_nonneg _) (h0 v))
      have hp : ∀ v : Vec3, ENNReal.ofReal |Q g v * ψ v| ≤ ENNReal.ofReal b * ENNReal.ofReal |Q g v| := by
        intro v
        rw [← ENNReal.ofReal_mul hb0, abs_mul, mul_comm b]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _))
      have h2 : ENNReal.ofReal |∫ v, Q g v * ψ v| ≤ ENNReal.ofReal (b * (4 * X)) := by
        refine (lqb_abs_int volume _).trans ((lintegral_mono fun v => hp v).trans ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hb0]
        exact lqb_mul_le le_rfl hQ
      have h3 : 0 ≤ b * (4 * X) := mul_nonneg hb0 (mul_nonneg (by norm_num) hX0)
      have h4 := (ENNReal.ofReal_le_ofReal_iff h3).1 h2
      calc |∫ v, Q g v * ψ v| ≤ b * (4 * X) := h4
        _ = 4 * b * X := by ring1

/-- From the bound by real numbers to the bound in `[0, ∞]`. No sign of `X` is needed. -/
private lemma lqb_lift {I A X : ℝ} {P : ℝ≥0∞} (hA : 0 ≤ A) (hP : P ≠ ⊤)
    (h : I ≤ A * (X + P.toReal)) :
    ENNReal.ofReal I ≤ ENNReal.ofReal (1 + A) * (ENNReal.ofReal X + P) := by
  have h1 : ENNReal.ofReal A ≤ ENNReal.ofReal (1 + A) := ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal (X + P.toReal) ≤ ENNReal.ofReal X + P := by
    calc ENNReal.ofReal (X + P.toReal) ≤ ENNReal.ofReal X + ENNReal.ofReal P.toReal :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal X + P := by rw [ENNReal.ofReal_toReal hP]
  calc ENNReal.ofReal I ≤ ENNReal.ofReal (A * (X + P.toReal)) := ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal A * ENNReal.ofReal (X + P.toReal) := ENNReal.ofReal_mul hA
    _ ≤ ENNReal.ofReal (1 + A) * (ENNReal.ofReal X + P) := by
        first
          | exact mul_le_mul' h1 h2
          | exact mul_le_mul h1 h2 (by simp) (by simp)
          | gcongr

/-- The tested collision term of any gas is bounded by `ρ² r_b` and the entropy production. -/
theorem lower_Q_bulk {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψs : HasCompactSupport ψ) :
    ∃ L ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelFin g →
      ENNReal.ofReal |∫ v, Q g v * ψ v| ≤
        ENNReal.ofReal L * (ENNReal.ofReal (dens g ^ 2 * bulkRadius g) + entProd g) := by
  have hbd : ∃ b : ℝ, ∀ v, ‖ψ v‖ ≤ b := by
    first
      | exact hψs.exists_bound_of_continuous hψ.continuous
      | exact hψ.continuous.bounded_above_of_compact_support hψs
  obtain ⟨b, hb⟩ := hbd
  have hb' : ∀ v, |ψ v| ≤ b := by
    intro v
    rw [← Real.norm_eq_abs]
    exact hb v
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * b := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := (abs_nonneg (ψ 0)).trans (hb' 0)
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg zero_le_two hb0
  obtain ⟨K, hK1, hK⟩ := pc_first
  have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one hK1
  have hA : (0 : ℝ) ≤ 2 * C * K := mul_nonneg (mul_nonneg zero_le_two hC0) hK0
  have hL : (1 : ℝ) ≤ 1 + 2 * C * K := by linarith only [hA]
  refine ⟨1 + 2 * C * K, hL, ?_⟩
  intro g hg
  by_cases ht : entProd g = ⊤
  · have hne : ENNReal.ofReal (1 + 2 * C * K) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (lt_of_lt_of_le zero_lt_one hL)).ne'
    have htop : ENNReal.ofReal (1 + 2 * C * K) *
        (ENNReal.ofReal (dens g ^ 2 * bulkRadius g) + entProd g) = ⊤ := by
      rw [ht, add_top, ENNReal.mul_top hne]
    rw [htop]
    exact le_top
  · have h1 := lqb_weak hb' (fun v => hg.nonneg v) (lqb_int hg).1 (bulkCenter g)
      ((lqb_int hg).2 (bulkCenter g))
    rw [← lqb_dens g] at h1
    have h3 := hK g hg ht
    have h4 : 2 * (dens g * ∫ v, ‖v - bulkCenter g‖ * g v) ≤
        2 * (K * (dens g ^ 2 * bulkRadius g + (entProd g).toReal)) :=
      mul_le_mul_of_nonneg_left h3 zero_le_two
    refine lqb_lift hA ht ?_
    calc |∫ v, Q g v * ψ v| ≤ 4 * b * (dens g * ∫ v, ‖v - bulkCenter g‖ * g v) := h1
      _ = C * (2 * (dens g * ∫ v, ‖v - bulkCenter g‖ * g v)) := by rw [hC]; ring
      _ ≤ C * (2 * (K * (dens g ^ 2 * bulkRadius g + (entProd g).toReal))) :=
          mul_le_mul_of_nonneg_left h4 hC0
      _ = 2 * C * K * (dens g ^ 2 * bulkRadius g + (entProd g).toReal) := by ring

end HilbertExpansion
