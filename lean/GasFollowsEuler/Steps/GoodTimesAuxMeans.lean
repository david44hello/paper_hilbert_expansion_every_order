-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Strip

public import GasFollowsEuler.Steps.GoodTimesAuxState

public import GasFollowsEuler.Steps.GoodTimesAuxSeq

public import BoltzmannRelaxation.Proofs.PartA_Flux_Loss

@[expose] public section

/-!
# The means

If little entropy is produced in a time interval of the length one, the solution is near the reference in the mean on bounded
intervals at the end of the time interval, if `t₀` is large.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma prodAssoc_symm_coll_mp :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3,
      ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) =
        (Prod.mk v ⁻¹' s) ×ˢ u := by ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

lemma lintegral_abs_Q_slice_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|)
        ∂sphereProb := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hg_meas hg_meas measurable_const hg_nn hg_nn hg_bd hg_bd (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 =>
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1)))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (g v * g ws.1))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  refine lintegral_mono_ae ?_
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus g g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : g v * nu g v =
      ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have habs_le : |Q g v| ≤
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [hQ_eq]
    calc |∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
            ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ ws : Vec3 × Sphere2,
            |‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)|
            ∂((volume : Measure Vec3).prod sphereProb) := abs_integral_le_integral_abs
      _ = ∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
            ∂((volume : Measure Vec3).prod sphereProb) := by
          congr 1; ext ws; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h_abs_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
      ((volume : Measure Vec3).prod sphereProb) :=
    hdiff_int.abs.congr (Eventually.of_forall fun ws => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)])
  have h_ofReal : ENNReal.ofReal |Q g v| ≤
      ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ *
          |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int
      (Eventually.of_forall fun ws => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hvp_meas : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) :=
    (by unfold vPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1).measurable
  have hwp_meas : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) :=
    (by unfold wPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1).measurable
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ *
        |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).norm).mul
        (continuous_abs.measurable.comp
          (((hg_meas.comp hvp_meas).mul (hg_meas.comp hwp_meas)).sub
            (measurable_const.mul (hg_meas.comp measurable_fst)))))
  rw [MeasureTheory.lintegral_prod _ hmeas_ws.aemeasurable] at h_ofReal
  exact h_ofReal

/-! ### Translation in space and time -/

/-- Translation in space. -/
def tr (a : ℝ) (z : Phase) : Phase := (a + z.1, z.2)

lemma tr_mp (a : ℝ) : MeasurePreserving (tr a) (volume : Measure Phase) volume :=
  (measurePreserving_add_left (volume : Measure ℝ) a).prod (MeasurePreserving.id (volume : Measure Vec3))

lemma time_shift (σ : ℝ) {F : ℝ → ℝ≥0∞} : (∫⁻ s in Icc (0 : ℝ) 1, F (σ + s)) = ∫⁻ q in Icc σ (σ + 1), F q := by
  have h := lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun q => (Icc σ (σ + 1)).indicator F q) σ
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← h]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have hs' : σ + s ∈ Icc σ (σ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [indicator_of_mem hs, indicator_of_mem hs']
  · have hs' : σ + s ∉ Icc σ (σ + 1) := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hs, indicator_of_notMem hs']

lemma slab_shift (a L : ℝ) {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), F (tr a z)) = ∫⁻ z in Icc (a - L) (a + L) ×ˢ (univ : Set Vec3), F z := by
  have hm : MeasurableSet (Icc (a - L) (a + L) ×ˢ (univ : Set Vec3)) := measurableSet_Icc.prod MeasurableSet.univ
  have h := (tr_mp a).setLIntegral_comp_preimage hm hF
  have h1 : tr a ⁻¹' (Icc (a - L) (a + L) ×ˢ (univ : Set Vec3)) = Icc (-L) L ×ˢ univ := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Icc, mem_univ, and_true, tr]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h1] at h
  exact h

/-- The solution, seen from the point `(σ, a)`. -/
noncomputable def shf (f : ℝ → Phase → ℝ) (σ a : ℝ) (t : ℝ) (z : Phase) : ℝ := max (f (σ + t) (tr a z)) 0

lemma shf_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (σ a : ℝ) :
    Measurable (Function.uncurry (shf f σ a)) := by
  have h1 : Measurable (fun q : ℝ × Phase => (σ + q.1, tr a q.2)) :=
    (measurable_fst.const_add σ).prodMk ((tr_mp a).measurable.comp measurable_snd)
  exact (hf.comp h1).max measurable_const

section OneSolution

variable {p W t₀ T σ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma shf_eq (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) (a : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : shf f σ a t = fun z => f (σ + t) (tr a z) := by
  ext z
  exact max_eq_left (hf.nonneg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ _)

lemma shf_bound (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T)
    (hw : ∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * shf f σ a t z ≤ W := by
  rw [shf_eq hf hσ hσT a ht]
  exact (tr_mp a).quasiMeasurePreserving.ae (hw (σ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)

lemma shf_mild (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) (a : ℝ) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => Qat (shf f σ a) s (sh s z)) volume t t' ∧
      shf f σ a t' (sh t' z) - shf f σ a t (sh t z) = ∫ s in t..t', Qat (shf f σ a) s (sh s z) := by
  have h1 := (tr_mp a).quasiMeasurePreserving.ae (ae_sh (-(σ - t₀)) (sol_path hf))
  filter_upwards [h1] with z hz t ht t' ht'
  -- the two descriptions of the path
  have hpath : ∀ s : ℝ, sh (σ + s - t₀) (sh (-(σ - t₀)) (tr a z)) = tr a (sh s z) := by
    intro s
    rw [sh_add]
    unfold sh tr
    ext1
    · simp only; ring
    · rfl
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, σ + s ∈ Icc t₀ T := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨h2, h3⟩ := hz (σ + t) (hI t ht) (σ + t') (hI t' ht')
  rw [hpath, hpath] at h3
  let D : ℝ → ℝ := fun q => Q (fun w => f q ((sh (q - t₀) (sh (-(σ - t₀)) (tr a z))).1, w)) z.2
  have hD : ∀ s ∈ uIcc t t', D (σ + s) = Qat (shf f σ a) s (sh s z) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc ht ht') hs
    simp only [D, Qat]
    rw [hpath, shf_eq hf hσ hσT a hs']
    rfl
  have h4 : IntervalIntegrable (fun s => D (σ + s)) volume t t' := by
    have := IntervalIntegrable.comp_add_left (f := D) h2 σ
    simpa using this
  have h5 : (∫ s in t..t', D (σ + s)) = ∫ q in (σ + t)..(σ + t'), D q := intervalIntegral.integral_comp_add_left D σ
  refine ⟨h4.congr_ae ?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs => hD s (uIoc_subset_uIcc hs))
  · rw [shf_eq hf hσ hσT a ht, shf_eq hf hσ hσT a ht']
    simp only
    rw [h3, ← intervalIntegral.integral_congr hD, h5]
    rfl

lemma shf_diss (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) (a : ℝ) :
    (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x : ℝ, entProd (fun v => shf f σ a s (x, v))) = totalProd f σ (σ + 1) := by
  unfold totalProd
  rw [← time_shift σ (F := fun q => ∫⁻ x : ℝ, entProd (fun v => f q (x, v)))]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [shf_eq hf hσ hσT a hs]
  exact lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun x => entProd (fun v => f (σ + s) (x, v))) a

lemma Qat_shf (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) (a : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (z : Phase) : Qat (shf f σ a) s z = Qat f (σ + s) (tr a z) := by
  have h1 : (fun w : Vec3 => shf f σ a s (z.1, w)) = fun w => f (σ + s) ((tr a z).1, w) := by
    rw [shf_eq hf hσ hσT a hs]; rfl
  change Q (fun w : Vec3 => shf f σ a s (z.1, w)) z.2 = Q (fun w => f (σ + s) ((tr a z).1, w)) z.2
  rw [h1]

lemma slice_coll (hp : 6 < p) (hW : 0 ≤ W) (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {q : ℝ} (hq : q ∈ Icc t₀ T)
    (hw : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f q z ≤ W) :
    ∀ᵐ x : ℝ ∂volume, (∫⁻ v : Vec3, ENNReal.ofReal |Qat f q (x, v)|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |f q (x, vPost v w σ.1) * f q (x, wPost v w σ.1) - f q (x, v) * f q (x, w)|)
        ∂sphereProb := by
  have h1 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f q (x, v) ≤ W := Measure.ae_ae_of_ae_prod hw
  filter_upwards [h1] with x hx
  have h2 : weightedSupENNVel p (fun v => f q (x, v)) ≤ ENNReal.ofReal W := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hx] with v hv
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [abs_of_nonneg (hf.nonneg q hq _)]
  exact lintegral_abs_Q_slice_le (g := fun v => f q (x, v)) hp hW (meas_f_slice hf.meas q x)
    (fun v => hf.nonneg q hq _) h2

lemma Qat_meas_time {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) (q : ℝ) :
    Measurable (fun z : Phase => ENNReal.ofReal |Qat g q z|) := by
  have h1 : Measurable (fun z : Phase => (q, z)) := measurable_const.prodMk measurable_id
  have h2 := (Qat_meas hg).comp h1
  exact h2

lemma shf_coll_eq (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) (a L : ℝ) :
    (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (shf f σ a) s z|) =
      ∫⁻ q in Icc σ (σ + 1), ∫⁻ z in Icc (a - L) (a + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat f q z| := by
  rw [← time_shift σ (F := fun q => ∫⁻ z in Icc (a - L) (a + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat f q z|)]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have h1 := slab_shift a L (Qat_meas_time hf.meas (σ + s))
  refine Eq.trans ?_ h1
  refine lintegral_congr fun z => ?_
  rw [Qat_shf hf hσ hσT a hs z]

lemma slab_coll (hp : 6 < p) (hW : 0 ≤ W) (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {q : ℝ} (hqT : q ∈ Icc t₀ T)
    (hw : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f q z ≤ W) (a : ℝ) {L ℓ : ℝ} (hL : L ≤ ℓ) :
    (∫⁻ z in Icc (a - L) (a + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat f q z|) ≤
      ∫⁻ x in Icc (a - ℓ) (a - ℓ + 2 * ℓ), ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |f q (x, vPost v w σ.1) * f q (x, wPost v w σ.1) - f q (x, v) * f q (x, w)|)
        ∂sphereProb := by
  have hm := Qat_meas_time hf.meas q
  have h1 : (∫⁻ z in Icc (a - L) (a + L) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat f q z|) =
      ∫⁻ x in Icc (a - L) (a + L), ∫⁻ v : Vec3, ENNReal.ofReal |Qat f q (x, v)| := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable, Measure.restrict_univ]
  have h2 : Icc (a - L) (a + L) ⊆ Icc (a - ℓ) (a - ℓ + 2 * ℓ) := Icc_subset_Icc (by linarith) (by linarith)
  have h3 := ae_restrict_of_ae (s := Icc (a - ℓ) (a - ℓ + 2 * ℓ)) (slice_coll hp hW hf hqT hw)
  rw [h1]
  exact (lintegral_mono_set h2).trans (lintegral_mono_ae h3)

lemma shf_coll (hp : 6 < p) (hW : 0 ≤ W) (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T)
    (hw : ∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) (a : ℝ) {L ℓ : ℝ} (hL : L ≤ ℓ) :
    (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (shf f σ a) s z|) ≤
      stripImbalance ℓ t₀ f σ (σ + 1) (a - ℓ) 0 := by
  rw [shf_coll_eq hf hσ hσT a L]
  unfold stripImbalance
  refine setLIntegral_mono' measurableSet_Icc fun q hqI => ?_
  have hqT : q ∈ Icc t₀ T := ⟨hσ.trans hqI.1, hqI.2.trans hσT⟩
  have h := slab_coll hp hW hf hqT (hw q hqT) a hL
  rw [zero_mul, add_zero]
  exact h

lemma shf_ent {H₁ : ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hσ : t₀ ≤ σ) (hσT : σ + 1 ≤ T) {R : ℝ → Phase → ℝ}
    (hR : Measurable (Function.uncurry R)) (hent : ∀ t ∈ Icc t₀ T, relEnt (f t) (R t) ≤ ENNReal.ofReal H₁) (a : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    relEnt (shf f σ a t) (fun z => R (σ + t) (tr a z)) ≤ ENNReal.ofReal H₁ := by
  refine le_trans (le_of_eq ?_) (hent (σ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  unfold relEnt
  rw [shf_eq hf hσ hσT a ht]
  have hm : Measurable (fun z => ENNReal.ofReal (relDensity (f (σ + t) z) (R (σ + t) z))) :=
    (measurable_relDensity.comp ((meas_f_time hf.meas _).prodMk (meas_f_time hR _))).ennreal_ofReal
  exact (tr_mp a).lintegral_comp hm

end OneSolution

/-- **The means.** -/
theorem means_small (H : CitedInputs) {c : RefConst} (hc : c.Good) {p m B H₁ κ₁ W : ℝ} (hp : 6 < p) (hm : 0 < m)
    (hB : 1 ≤ B) (hH : 1 ≤ H₁) (hκ₁ : 0 < κ₁) (hκ₂ : κ₁ < 1) (hW : 1 ≤ W) {Λ : ℝ} (hΛ : 0 ≤ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ t₂ ≥ (1 : ℝ),
      ∀ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
        Cfg c p m B H₁ κ₁ W t₀ T x₀ F A r f f₀ y → t₂ ≤ t₀ → ∀ s, t₀ + 1 ≤ s → s ≤ T →
          totalProd f (s - 1) s ≤ ENNReal.ofReal δ → ∀ a : ℝ,
            (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
              ENNReal.ofReal (ang z.2 ^ 2 * |f s z - (F.state s (y s a)).gas z.2|)) ≤ ENNReal.ofReal ε := by
  have hW0 : 0 ≤ W := by linarith
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (y : ℝ → ℝ → ℝ), Cfg c p m B H₁ κ₁ W t₀ T x₀ F A r f f₀ y ∧ (n : ℝ) + 1 ≤ t₀ ∧ ∃ s, t₀ + 1 ≤ s ∧ s ≤ T ∧
        totalProd f (s - 1) s ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ ∃ a : ℝ, ENNReal.ofReal ε <
          ∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
            ENNReal.ofReal (ang z.2 ^ 2 * |f s z - (F.state s (y s a)).gas z.2|) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨t₀, T, x₀, F, A, r, f, f₀, y, h1, h2, s, h3, h4, h5, a, h6⟩ :=
      hcon (1 / ((n : ℝ) + 1)) (by positivity) ((n : ℝ) + 1) (by linarith)
    exact ⟨t₀, T, x₀, F, A, r, f, f₀, y, h1, h2, s, h3, h4, h5, a, h6⟩
  choose t₀ T x₀ F A r f f₀ y hcfg ht₀ s hs hsT hD a hbad using hseq
  have hsI : ∀ n, s n ∈ Icc (t₀ n) (T n) := fun n => ⟨by linarith [hs n], hsT n⟩
  have hσ : ∀ n, t₀ n ≤ s n - 1 := fun n => by linarith [hs n]
  have hσT : ∀ n, s n - 1 + 1 ≤ T n := fun n => by linarith [hsT n]
  have hw : ∀ n, ∀ t ∈ Icc (t₀ n) (T n), ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f n t z ≤ W := by
    intro n t ht
    filter_upwards [(phaseNorm_le_iff hW0).mp ((hcfg n).norm t ht)] with z hz
    rwa [abs_of_nonneg ((hcfg n).sol.nonneg t ht z)] at hz
  -- the states at the points of the counterexamples converge
  let S : ℕ → State := fun n => (F n).state (s n) (y n (s n) (a n))
  have hSb : ∀ n, (S n).InBox m B := fun n => (hcfg n).ent.box (s n) (hsI n) (a n)
  let K : Set (ℝ × ℝ × ℝ) := Icc m B ×ˢ Icc (-B) B ×ˢ Icc m B
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨q₀, hq₀, φ₀, hφ₀, hlim⟩ := hK.tendsto_subseq (x := fun n => ((S n).ρ, (S n).u, (S n).θ))
    (fun n => ⟨⟨(hSb n).1, (hSb n).2.1⟩, abs_le.mp (hSb n).2.2.1, (hSb n).2.2.2.1, (hSb n).2.2.2.2⟩)
  let S₀ : State := ⟨q₀.1, q₀.2.1, q₀.2.2⟩
  have hS₀ : S₀.InBox m B := ⟨hq₀.1.1, hq₀.1.2, abs_le.mpr hq₀.2.1, hq₀.2.2.1, hq₀.2.2.2⟩
  have hdist : Tendsto (fun n => stateDist (S (φ₀ n)) S₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (S (φ₀ n)).ρ) atTop (𝓝 q₀.1) := (continuous_fst.tendsto q₀).comp hlim
    have h2 : Tendsto (fun n => (S (φ₀ n)).u) atTop (𝓝 q₀.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto q₀).comp hlim
    have h3 : Tendsto (fun n => (S (φ₀ n)).θ) atTop (𝓝 q₀.2.2) :=
      ((continuous_snd.comp continuous_snd).tendsto q₀).comp hlim
    have h4 := (((h1.sub_const q₀.1).abs).add ((h2.sub_const q₀.2.1).abs)).add ((h3.sub_const q₀.2.2).abs)
    simp only [sub_self, abs_zero, add_zero] at h4
    exact h4
  have hinv : Tendsto (fun n : ℕ => 1 / ((φ₀ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₀.tendsto_atTop
  -- the shifted solutions
  let g : ℕ → ℝ → Phase → ℝ := fun n => shf (f (φ₀ n)) (s (φ₀ n) - 1) (a (φ₀ n))
  let R : ℕ → ℝ → Phase → ℝ := fun n t z => ((F n).state t (y n t z.1)).gas z.2
  have hRm : ∀ n, Measurable (Function.uncurry (R n)) := fun n => (hcfg n).ent.meas
  let Mn : ℕ → ℝ → Phase → ℝ := fun n t z => R (φ₀ n) (s (φ₀ n) - 1 + t) (tr (a (φ₀ n)) z)
  have hIt : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, s n - 1 + t ∈ Icc (t₀ n) (T n) := fun n t ht =>
    ⟨by linarith [ht.1, hσ n], by linarith [ht.2, hσT n]⟩
  have hprod : ∀ n, totalProd (f (φ₀ n)) (s (φ₀ n) - 1) (s (φ₀ n) - 1 + 1) ≤
      ENNReal.ofReal (1 / ((φ₀ n : ℝ) + 1)) := fun n => by
    rw [sub_add_cancel]; exact hD (φ₀ n)
  have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((φ₀ n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hinv
    rw [ENNReal.ofReal_zero] at this
    exact this
  have hgseq : SeqHyp p W g := by
    refine ⟨fun n => shf_meas (hcfg _).sol.meas _ _, fun n t z => le_max_right _ _,
      fun n t ht => shf_bound (hcfg _).sol (hσ _) (hσT _) (hw _) _ ht,
      fun n => shf_mild (hcfg _).sol (hσ _) (hσT _) _, fun L => ?_, ?_⟩
    · obtain ⟨C, hC, hstrip⟩ := strip_bounds (ℓ := max 1 L) hp hm hB hH (le_max_left 1 L)
      have hbd : ∀ n, (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat (g n) s z|) ≤
          ENNReal.ofReal C * (ENNReal.ofReal 2 * ENNReal.ofReal (1 / ((φ₀ n : ℝ) + 1))) ^ (1 / 2 : ℝ) := by
        intro n
        refine (shf_coll hp hW0 (hcfg (φ₀ n)).sol (hσ _) (hσT _) (hw _) (a (φ₀ n)) (le_max_right 1 L)).trans ?_
        have h1 := (hstrip κ₁ (t₀ (φ₀ n)) (T (φ₀ n)) (f (φ₀ n)) (f₀ (φ₀ n)) _ hκ₁ hκ₂.le (hcfg (φ₀ n)).le
          (hcfg (φ₀ n)).sol (hcfg (φ₀ n)).ent (s (φ₀ n) - 1) (s (φ₀ n) - 1 + 1) (a (φ₀ n) - max 1 L) 0 (hσ _)
          (by linarith) (hσT _)).2
        refine h1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
        have h2 : (1 : ℝ) + (s (φ₀ n) - 1 + 1 - (s (φ₀ n) - 1)) = 2 := by ring
        rw [h2]
        exact mul_le_mul_right (hprod n) _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbd
      have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) hof (Or.inr ENNReal.ofReal_ne_top)
      have h4 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp h3
      have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h4 (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h5
      exact h5
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof (fun _ => bot_le) fun n => ?_
      exact (shf_diss (hcfg (φ₀ n)).sol (hσ _) (hσT _) _).le.trans (hprod n)
  -- the references converge to one Maxwellian
  obtain ⟨L, hL, hslow⟩ := cfg_slow (m := m) (B := B) (H₁ := H₁) (κ₁ := κ₁) hc hp hW
  have hMlim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, Tendsto (fun n => Mn n t z) atTop
      (𝓝 (maxwellian S₀.ρ (S₀.u • e1) S₀.θ z.2)) := by
    intro t ht z
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨δ', hδ', hunif⟩ := gas_uniform hm hB 0 le_rfl (half_pos hε')
    have h1 : Tendsto (fun n : ℕ => L * (1 + |z.1|) * (1 / ((φ₀ n : ℝ) + 1)) + stateDist (S (φ₀ n)) S₀) atTop (𝓝 0) := by
      have := (hinv.const_mul (L * (1 + |z.1|))).add hdist
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually_le_const hδ')
    refine ⟨N, fun n hn => ?_⟩
    let X : State := (F (φ₀ n)).state (s (φ₀ n) - 1 + t) (y (φ₀ n) (s (φ₀ n) - 1 + t) (a (φ₀ n) + z.1))
    have hX : X.InBox m B := (hcfg (φ₀ n)).ent.box _ (hIt _ t ht) _
    have h2 : stateDist X (S (φ₀ n)) ≤ L * (1 + |z.1|) * (1 / ((φ₀ n : ℝ) + 1)) := by
      have h3 := hslow _ _ _ _ _ _ _ _ _ (hcfg (φ₀ n)) (s (φ₀ n) - 1 + t) (hIt _ t ht) (s (φ₀ n)) (hsI _)
        (a (φ₀ n) + z.1) (a (φ₀ n))
      have hn0 : (0 : ℝ) < (φ₀ n : ℝ) + 1 := by positivity
      have ht0 : (0 : ℝ) < t₀ (φ₀ n) := by linarith [ht₀ (φ₀ n)]
      have h4 : |s (φ₀ n) - 1 + t - s (φ₀ n)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h5 : |a (φ₀ n) + z.1 - a (φ₀ n)| = |z.1| := by rw [add_sub_cancel_left]
      rw [h5] at h3
      refine h3.trans ?_
      have h6 : L / t₀ (φ₀ n) ≤ L * (1 / ((φ₀ n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hn0 (ht₀ (φ₀ n))) hL
      calc L / t₀ (φ₀ n) * (|s (φ₀ n) - 1 + t - s (φ₀ n)| + |z.1|) ≤ L * (1 / ((φ₀ n : ℝ) + 1)) * (1 + |z.1|) :=
            mul_le_mul h6 (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    have h7 : stateDist X S₀ ≤ δ' := by
      have h8 : stateDist X S₀ ≤ stateDist X (S (φ₀ n)) + stateDist (S (φ₀ n)) S₀ := by
        unfold stateDist
        linarith [abs_sub_le X.ρ (S (φ₀ n)).ρ S₀.ρ, abs_sub_le X.u (S (φ₀ n)).u S₀.u, abs_sub_le X.θ (S (φ₀ n)).θ S₀.θ]
      linarith [hN n hn]
    have h9 := hunif X S₀ hX hS₀ h7 z.2
    rw [Real.rpow_zero, one_mul] at h9
    rw [Real.dist_eq]
    change |X.gas z.2 - S₀.gas z.2| < ε'
    linarith
  obtain ⟨φ₁, hφ₁, hconv⟩ := seq_limit H hp hW0 hgseq (u₁ := S₀.u • e1) (hm.trans_le hS₀.1) (hm.trans_le hS₀.2.2.2.1)
    (Mn := Mn) (H₁ := H₁)
    (fun n => (hRm (φ₀ n)).comp ((measurable_fst.const_add (s (φ₀ n) - 1)).prodMk
      ((tr_mp (a (φ₀ n))).measurable.comp measurable_snd)))
    (fun n t ht z => gas_pos hm ((hcfg (φ₀ n)).ent.box _ (hIt _ t ht) _) _) hMlim
    (fun n t ht => shf_ent (hcfg (φ₀ n)).sol (hσ _) (hσT _) (hRm (φ₀ n)) (hcfg (φ₀ n)).ent.ent _ ht)
  -- contradiction
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg (fun w => Real.rpow_nonneg (ang_pos w).le _)
  let ε' : ℝ := ε / (2 * (2 * Λ * I + 1))
  have hε' : 0 < ε' := by unfold ε'; positivity
  obtain ⟨δ', hδ', hunif⟩ := gas_uniform hm hB 6 (by norm_num) hε'
  have h1 := (ENNReal.tendsto_nhds_zero.mp (hconv Λ hΛ)) (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  have h2 := (hdist.comp hφ₁.tendsto_atTop).eventually_le_const hδ'
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  let j : ℕ := φ₀ (φ₁ k)
  have h3 : (∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |S₀.gas z.2 - (S j).gas z.2|)) ≤
      ENNReal.ofReal (ε / 2) := by
    have hm4 : Measurable (fun v : Vec3 => ENNReal.ofReal (ε' * ang v ^ (-4 : ℝ))) :=
      ((measurable_ang'.pow_const _).const_mul _).ennreal_ofReal
    calc _ ≤ ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), ENNReal.ofReal (ε' * ang z.2 ^ (-4 : ℝ)) ∂(volume : Measure Phase) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          have h4 := hunif (S j) S₀ (hSb j) hS₀ hk2 z.2
          have ha := ang_pos z.2
          rw [abs_sub_comm] at h4
          have h5 : ang z.2 ^ 2 = ang z.2 ^ (6 : ℝ) * ang z.2 ^ (-4 : ℝ) := by
            rw [← Real.rpow_add ha, ← Real.rpow_two]; norm_num
          rw [h5, mul_right_comm]
          exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha.le _)
      _ = ENNReal.ofReal (Λ - -Λ) * ∫⁻ v, ENNReal.ofReal (ε' * ang v ^ (-4 : ℝ)) := by
          have hs := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc (-Λ) Λ)) (ν := (volume : Measure Vec3))
            (f := fun _ => 1) aemeasurable_const hm4.aemeasurable
          simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc] at hs
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          exact hs
      _ = ENNReal.ofReal ((Λ - -Λ) * (ε' * I)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (core_int_four.const_mul _)
            (Eventually.of_forall fun v => mul_nonneg hε'.le (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul,
            ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h6 : 0 ≤ 2 * Λ * I := by positivity
          calc (Λ - -Λ) * (ε' * I) = ε' * (2 * Λ * I) := by ring
            _ ≤ ε' * (2 * Λ * I + 1) := mul_le_mul_of_nonneg_left (by linarith) hε'.le
            _ = ε / 2 := by unfold ε'; field_simp
  have hgeq : ∀ z, g (φ₁ k) 1 z = f j (s j) (tr (a j) z) := fun z => by
    have h4 := congrFun (shf_eq (hcfg j).sol (hσ j) (hσT j) (a j) (t := 1) ⟨zero_le_one, le_rfl⟩) z
    rw [sub_add_cancel] at h4
    exact h4
  have hfm : Measurable (fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * |f j (s j) z - (S j).gas z.2|)) :=
    (((measurable_ang'.comp measurable_snd).pow_const 2).mul (core_meas_abs ((meas_f_time (hcfg j).sol.meas _).sub
      ((measurable_gas _).comp measurable_snd)))).ennreal_ofReal
  have hgm : Measurable (fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * |g (φ₁ k) 1 z - S₀.gas z.2|)) :=
    (((measurable_ang'.comp measurable_snd).pow_const 2).mul (core_meas_abs ((meas_f_time (hgseq.meas _) _).sub
      ((measurable_gas _).comp measurable_snd)))).ennreal_ofReal
  have h7 := hbad j
  change ENNReal.ofReal ε < ∫⁻ z in Icc (a j - Λ) (a j + Λ) ×ˢ (univ : Set Vec3),
    ENNReal.ofReal (ang z.2 ^ 2 * |f j (s j) z - (S j).gas z.2|) at h7
  rw [← slab_shift (a j) Λ hfm] at h7
  refine absurd h7 (not_lt.mpr ?_)
  calc (∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang (tr (a j) z).2 ^ 2 *
        |f j (s j) (tr (a j) z) - (S j).gas (tr (a j) z).2|))
      ≤ ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), (ENNReal.ofReal (ang z.2 ^ 2 * |g (φ₁ k) 1 z - S₀.gas z.2|) +
          ENNReal.ofReal (ang z.2 ^ 2 * |S₀.gas z.2 - (S j).gas z.2|)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, hgeq z]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (sq_nonneg _))
    _ = _ := lintegral_add_left hgm _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hk1 h3
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end GasFollowsEuler.GoodTimesAux
