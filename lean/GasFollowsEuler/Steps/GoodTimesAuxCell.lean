-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxTail

public import BoltzmannRelaxation.Proofs.PartB_L1

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Strong convergence on one cell

The library proves the strong convergence of a sequence with small dissipation for functions on the circle. The space variable
is only a parameter there. So the same holds for functions on an interval of length one, which is a circle that is cut at one
point.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma measurable_dissipTerm :
    Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  have h3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const h3)

/-- The entropy production is a measurable function of `(t, x)`. -/
lemma meas_entProd {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v))) := by
  unfold entProd
  have h_inner : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ *
        dissipTerm
          (f q.1.1.1.1 (q.1.1.1.2, q.1.1.2) * f q.1.1.1.1 (q.1.1.1.2, q.1.2))
          (f q.1.1.1.1 (q.1.1.1.2, vPost q.1.1.2 q.1.2 q.2.1) *
           f q.1.1.1.1 (q.1.1.1.2, wPost q.1.1.2 q.1.2 q.2.1))) := by
    have ht : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.1) :=
      measurable_fst.fst.fst.fst
    have hx : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.2) :=
      measurable_fst.fst.fst.snd
    have hv : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.2) :=
      measurable_fst.fst.snd
    have hw : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.2) :=
      measurable_fst.snd
    have hσ : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.2.1) :=
      continuous_subtypeVal.measurable.comp measurable_snd
    have hv' : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
        vPost q.1.1.2 q.1.2 q.2.1) := by
      unfold vPost
      exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hv.sub hw)).div_const 2).prodMk hσ))
    have hw' : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
        wPost q.1.1.2 q.1.2 q.2.1) := by
      unfold wPost
      exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hv.sub hw)).div_const 2).prodMk hσ))
    have h1 := hf.comp (ht.prodMk (hx.prodMk hv))
    have h2 := hf.comp (ht.prodMk (hx.prodMk hw))
    have h3 := hf.comp (ht.prodMk (hx.prodMk hv'))
    have h4 := hf.comp (ht.prodMk (hx.prodMk hw'))
    exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hv.sub hw))).mul
      (measurable_dissipTerm.comp ((h1.mul h2).prodMk (h3.mul h4)))
  exact measurable_const.mul h_inner.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

/-! ### The cell and the circle -/

/-- The coordinate in `(0, 1]` of a point of the circle. -/
noncomputable def cu (y : Torus1) : ℝ := ((AddCircle.measurableEquivIoc (1 : ℝ) 0 y : Ioc (0 : ℝ) (0 + 1)) : ℝ)

lemma cu_meas : Measurable cu :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

lemma mk_cu (y : Torus1) : ((cu y : ℝ) : Torus1) = y := (AddCircle.measurableEquivIoc (1 : ℝ) 0).left_inv y

lemma cu_mk {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : cu (x : Torus1) = x := by
  have hx' : x ∈ Ioc (0 : ℝ) (0 + 1) := by rwa [zero_add]
  exact congrArg Subtype.val ((AddCircle.measurableEquivIoc (1 : ℝ) 0).right_inv ⟨x, hx'⟩)

lemma cu_mp : MeasurePreserving cu volume (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine ⟨cu_meas, ?_⟩
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  rw [← h.map_eq, Measure.map_map cu_meas h.measurable]
  have h1 : (cu ∘ ((↑) : ℝ → Torus1)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact cu_mk hx
  rw [Measure.map_congr h1, Measure.map_id]

/-- The cell in the variables `(t, x)`. -/
noncomputable def cell₂ (a : ℝ) : Set (ℝ × ℝ) := Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioc a (a + 1)

/-- The cell in the variables `(t, x, v)`. -/
noncomputable def cell₃ (a : ℝ) : Set (ℝ × Phase) := Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Ioc a (a + 1) ×ˢ univ)

lemma cell₂_meas (a : ℝ) : MeasurableSet (cell₂ a) := measurableSet_Ioo.prod measurableSet_Ioc

lemma cell₃_meas (a : ℝ) : MeasurableSet (cell₃ a) :=
  measurableSet_Ioo.prod (measurableSet_Ioc.prod MeasurableSet.univ)

noncomputable def cmap₂ (a : ℝ) (q : ℝ × Torus1) : ℝ × ℝ := (1 / 4 + q.1 / 2, a + cu q.2)

noncomputable def cmap₃ (a : ℝ) (q : ℝ × Torus1 × Vec3) : ℝ × Phase := (1 / 4 + q.1 / 2, (a + cu q.2.1, q.2.2))

noncomputable def cinv₂ (a : ℝ) (q : ℝ × ℝ) : ℝ × Torus1 := (2 * q.1 - 1 / 2, ((q.2 - a : ℝ) : Torus1))

noncomputable def cinv₃ (a : ℝ) (q : ℝ × Phase) : ℝ × Torus1 × Vec3 :=
  (2 * q.1 - 1 / 2, (((q.2.1 - a : ℝ) : Torus1), q.2.2))

lemma cinv₂_cmap₂ (a : ℝ) (q : ℝ × Torus1) : cinv₂ a (cmap₂ a q) = q := by
  unfold cinv₂ cmap₂
  ext1
  · simp only; ring
  · simp only [add_sub_cancel_left]; exact mk_cu _

lemma cinv₃_cmap₃ (a : ℝ) (q : ℝ × Torus1 × Vec3) : cinv₃ a (cmap₃ a q) = q := by
  unfold cinv₃ cmap₃
  ext1
  · simp only; ring
  · simp only [add_sub_cancel_left]; rw [mk_cu]

lemma cmap₂_cinv₂ {a : ℝ} {q : ℝ × ℝ} (hq : q ∈ cell₂ a) : cmap₂ a (cinv₂ a q) = q := by
  unfold cinv₂ cmap₂
  have h : q.2 - a ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  simp only [cu_mk h]
  ext1
  · simp only; ring
  · simp only; ring

lemma cinv₂_meas (a : ℝ) : Measurable (cinv₂ a) :=
  ((measurable_fst.const_mul 2).sub_const _).prodMk
    (AddCircle.measurable_mk'.comp (measurable_snd.sub_const a))

lemma cinv₃_meas (a : ℝ) : Measurable (cinv₃ a) :=
  ((measurable_fst.const_mul 2).sub_const _).prodMk
    ((AddCircle.measurable_mk'.comp (measurable_snd.fst.sub_const a)).prodMk measurable_snd.snd)

lemma time_mp : MeasurePreserving (fun t : ℝ => 1 / 4 + t / 2) (volume.restrict (Ioo (0 : ℝ) 1))
    ((2 : ℝ≥0∞) • volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))) := by
  have hm : Measurable (fun t : ℝ => 1 / 4 + t / 2) := by fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.smul_apply, Measure.restrict_apply hS]
  have h1 : (fun t : ℝ => 1 / 4 + t / 2) ⁻¹' S ∩ Ioo 0 1 =
      (fun t : ℝ => (1 / 2 : ℝ) * t) ⁻¹' ((fun t : ℝ => 1 / 4 + t) ⁻¹' (S ∩ Ioo (1 / 4) (3 / 4))) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    have : 1 / 4 + (1 / 2 : ℝ) * t = 1 / 4 + t / 2 := by ring
    rw [this]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  rw [h1, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add]
  norm_num

lemma space_mp (a : ℝ) : MeasurePreserving (fun y : Torus1 => a + cu y) volume (volume.restrict (Ioc a (a + 1))) := by
  have h1 : MeasurePreserving (fun x : ℝ => a + x) (volume.restrict (Ioc (0 : ℝ) 1)) (volume.restrict (Ioc a (a + 1))) := by
    have h2 := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
      (measurableSet_Ioc (a := a) (b := a + 1))
    have h3 : (fun x : ℝ => a + x) ⁻¹' Ioc a (a + 1) = Ioc 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rwa [h3] at h2
  exact h1.comp cu_mp

lemma cmap₂_mp (a : ℝ) : MeasurePreserving (cmap₂ a) txMeasure ((2 : ℝ≥0∞) • volume.restrict (cell₂ a)) := by
  have h := time_mp.prod (space_mp a)
  have h2 : ((2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod
      ((volume : Measure ℝ).restrict (Ioc a (a + 1))) = (2 : ℝ≥0∞) • volume.restrict (cell₂ a) := by
    rw [Measure.prod_smul_left, Measure.prod_restrict]; rfl
  rw [h2] at h
  exact h

lemma cmap₃_mp (a : ℝ) : MeasurePreserving (cmap₃ a) stMeasure ((2 : ℝ≥0∞) • volume.restrict (cell₃ a)) := by
  have h := time_mp.prod ((space_mp a).prod (MeasurePreserving.id (volume : Measure Vec3)))
  have h2 : ((2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod
      (((volume : Measure ℝ).restrict (Ioc a (a + 1))).prod (volume : Measure Vec3)) =
        (2 : ℝ≥0∞) • volume.restrict (cell₃ a) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Vec3)), Measure.prod_restrict, Measure.prod_smul_left,
      Measure.prod_restrict]
    rfl
  rw [h2] at h
  exact h

lemma cell₂_lintegral (a : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (cmap₂ a q) ∂txMeasure) = 2 * ∫⁻ q in cell₂ a, F q := by
  rw [(cmap₂_mp a).lintegral_comp hF, lintegral_smul_measure, smul_eq_mul]

lemma cell₃_lintegral (a : ℝ) {F : ℝ × Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F (cmap₃ a q) ∂stMeasure) = 2 * ∫⁻ q in cell₃ a, F q := by
  rw [(cmap₃_mp a).lintegral_comp hF, lintegral_smul_measure, smul_eq_mul]

lemma ae_cell₂ {a : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂txMeasure, P (cmap₂ a q)) :
    ∀ᵐ q ∂volume.restrict (cell₂ a), P q := by
  have h1 : MeasurePreserving (cinv₂ a) ((2 : ℝ≥0∞) • volume.restrict (cell₂ a)) txMeasure := by
    refine ⟨cinv₂_meas a, ?_⟩
    rw [← (cmap₂_mp a).map_eq, Measure.map_map (cinv₂_meas a) (cmap₂_mp a).measurable]
    have : cinv₂ a ∘ cmap₂ a = id := funext (cinv₂_cmap₂ a)
    rw [this, Measure.map_id]
  have h2 := h1.quasiMeasurePreserving.ae h
  rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)] at h2
  filter_upwards [h2, ae_restrict_mem (cell₂_meas a)] with q hq hq'
  rwa [cmap₂_cinv₂ hq'] at hq

lemma cinv₃_mp (a : ℝ) : MeasurePreserving (cinv₃ a) ((2 : ℝ≥0∞) • volume.restrict (cell₃ a)) stMeasure := by
  refine ⟨cinv₃_meas a, ?_⟩
  rw [← (cmap₃_mp a).map_eq, Measure.map_map (cinv₃_meas a) (cmap₃_mp a).measurable]
  have : cinv₃ a ∘ cmap₃ a = id := funext (cinv₃_cmap₃ a)
  rw [this, Measure.map_id]

/-- Bounded functions that tend to zero in `L¹` tend to zero weakly. -/
lemma small_test {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ → X → ℝ} {C : ℝ}
    (hd : ∀ n, AEStronglyMeasurable (d n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, |d n x| ≤ C)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |d n x| ∂μ) atTop (𝓝 0)) {ψ : X → ℝ} (hψ : Integrable ψ μ) :
    Tendsto (fun n => ∫ x, d n x * ψ x ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : TendstoInMeasure μ (fun n => d (ns n)) atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero ENNReal.one_ne_top ?_
    refine (hlim.comp hns).congr fun n => ?_
    have h2 : (d (ns n) - fun _ => (0 : ℝ)) = d (ns n) := by ext x; simp
    rw [h2, eLpNorm_one_eq_lintegral_enorm (hd _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs]
  obtain ⟨ms, _, hms⟩ := h1.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have h3 := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n x => d (ns (ms n)) x * ψ x)
    (f := fun _ => (0 : ℝ)) (fun x => C * |ψ x|) (fun n => (hd _).mul hψ.aestronglyMeasurable)
    (hψ.abs.const_mul C)
    (fun n => by
      filter_upwards [hb (ns (ms n))] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (by
      filter_upwards [hms] with x hx
      simpa using hx.mul_const (ψ x))
  simpa using h3

/-- The function on the circle that corresponds to a function on the cell. -/
noncomputable def toCircle (a : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (xv : Torus1 × Vec3) : ℝ :=
  g (1 / 4 + t / 2) (a + cu xv.1, xv.2)

lemma toCircle_meas (a : ℝ) {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (toCircle a g)) :=
  hg.comp (cmap₃_mp a).measurable

/-- **Strong convergence on a cell**, and the limit is at almost every point a Maxwellian or zero. -/
theorem cell_strong (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g γ : ℕ → ℝ → Phase → ℝ}
    {G : ℝ → Phase → ℝ} (hgm : ∀ n, Measurable (Function.uncurry (g n))) (hγm : ∀ n, Measurable (Function.uncurry (γ n)))
    (hGm : Measurable (Function.uncurry G)) (hg0 : ∀ n t z, 0 ≤ g n t z)
    (hgb : ∀ n, ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * g n t z ≤ W)
    (hγb : ∀ n t z, 0 ≤ γ n t z ∧ γ n t z ≤ W) (hGb : ∀ t z, 0 ≤ G t z ∧ ang z.2 ^ p * G t z ≤ W) (a : ℝ)
    (hdiff : Tendsto (fun n => ∫⁻ q in cell₃ a, ENNReal.ofReal |g n q.1 q.2 - γ n q.1 q.2|) atTop (𝓝 0))
    (havg : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫⁻ q in cell₂ a, ENNReal.ofReal |∫ v : Vec3, (γ n q.1 (q.2, v) - G q.1 (q.2, v)) * φ v|)
        atTop (𝓝 0))
    (hweak : ∀ ψ : ℝ × Phase → ℝ, IntegrableOn ψ (cell₃ a) volume →
      Tendsto (fun n => ∫ q in cell₃ a, γ n q.1 q.2 * ψ q) atTop (𝓝 (∫ q in cell₃ a, G q.1 q.2 * ψ q)))
    (hQ : Tendsto (fun n => ∫⁻ q in cell₃ a, ENNReal.ofReal |Q (fun w => g n q.1 (q.2.1, w)) q.2.2|) atTop (𝓝 0))
    (hD : Tendsto (fun n => ∫⁻ q in cell₂ a, entProd (fun v => g n q.1 (q.2, v))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q in cell₃ a, ENNReal.ofReal |g n q.1 q.2 - G q.1 q.2|) atTop (𝓝 0) ∧
    ∀ᵐ q : ℝ × ℝ ∂volume.restrict (cell₂ a), (∀ᵐ v : Vec3 ∂volume, G q.1 (q.2, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧ ∀ᵐ v : Vec3 ∂volume, G q.1 (q.2, v) = maxwellian ρ u temp v := by
  -- the functions on the circle
  let fc : ℕ → ℝ → Torus1 × Vec3 → ℝ := fun n => toCircle a (g n)
  let γc : ℕ → ℝ → Torus1 × Vec3 → ℝ := fun n => toCircle a (γ n)
  let Gc : ℝ → Torus1 × Vec3 → ℝ := toCircle a G
  have hfcm : ∀ n, Measurable (Function.uncurry (fc n)) := fun n => toCircle_meas a (hgm n)
  have hγcm : ∀ n, Measurable (Function.uncurry (γc n)) := fun n => toCircle_meas a (hγm n)
  have hGcm : Measurable (Function.uncurry Gc) := toCircle_meas a hGm
  have hfc0 : ∀ n t xv, 0 ≤ fc n t xv := fun n t xv => hg0 _ _ _
  have hγcb : ∀ n t xv, 0 ≤ γc n t xv ∧ γc n t xv ≤ W := fun n t xv => hγb _ _ _
  have hGcb : ∀ t xv, 0 ≤ Gc t xv ∧ ang xv.2 ^ p * Gc t xv ≤ W := fun t xv => hGb _ _
  have hsm : MeasurePreserving (fun xv : Torus1 × Vec3 => (a + cu xv.1, xv.2)) (volume : Measure (Torus1 × Vec3))
      (((volume : Measure ℝ).restrict (Ioc a (a + 1))).prod (volume : Measure Vec3)) :=
    (space_mp a).prod (MeasurePreserving.id _)
  have hfcb : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fc n t) ≤ ENNReal.ofReal W := by
    intro n t ht
    refine essSup_le_of_ae_le _ ?_
    have h1 : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioc a (a + 1))).prod (volume : Measure Vec3)),
        ang z.2 ^ p * g n (1 / 4 + t / 2) z ≤ W := by
      have h2 := ae_restrict_of_ae (s := Ioc a (a + 1) ×ˢ (univ : Set Vec3))
        (hgb n (1 / 4 + t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    filter_upwards [hsm.quasiMeasurePreserving.ae h1] with xv hxv
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hfc0 n t xv)]
    exact hxv
  have h20 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdbl : ∀ {F : ℕ → ℝ≥0∞}, Tendsto F atTop (𝓝 0) → Tendsto (fun n => 2 * F n) atTop (𝓝 0) := by
    intro F hF
    have := ENNReal.Tendsto.const_mul (a := 2) hF (Or.inr h20)
    rwa [mul_zero] at this
  have hdiffc : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3, ENNReal.ofReal |fc n q.1 q.2 - γc n q.1 q.2| ∂stMeasure)
      atTop (𝓝 0) := by
    refine (hdbl hdiff).congr fun n => ?_
    have hm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g n q.1 q.2 - γ n q.1 q.2|) :=
      (core_meas_abs ((hgm n).sub (hγm n))).ennreal_ofReal
    exact (cell₃_lintegral a hm).symm
  have hslice : ∀ F : ℝ → Phase → ℝ, Measurable (Function.uncurry F) →
      Measurable (fun z : (ℝ × ℝ) × Vec3 => F z.1.1 (z.1.2, z.2)) := fun F hF =>
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hccc : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus1, ENNReal.ofReal
        |∫ v : Vec3, (γc n tx.1 (tx.2, v) - Gc tx.1 (tx.2, v)) * φ v| ∂txMeasure) atTop (𝓝 0) := by
    intro φ hφ hφ'
    refine (hdbl (havg φ hφ hφ')).congr fun n => ?_
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |∫ v : Vec3, (γ n q.1 (q.2, v) - G q.1 (q.2, v)) * φ v|) := by
      refine (core_meas_abs (core_meas_integral
        (fun (q : ℝ × ℝ) (v : Vec3) => (γ n q.1 (q.2, v) - G q.1 (q.2, v)) * φ v) ?_)).ennreal_ofReal
      exact ((hslice _ (hγm n)).sub (hslice _ hGm)).mul (hφ.measurable.comp measurable_snd)
    exact (cell₂_lintegral a hm).symm
  have havgc : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus1, ENNReal.ofReal
        |∫ v : Vec3, (fc n tx.1 (tx.2, v) - Gc tx.1 (tx.2, v)) * φ v| ∂txMeasure) atTop (𝓝 0) :=
    fun φ C hφ hC hφb => vel_avg_conv_of_ang_bound hp hW fc γc Gc hfcm hγcm hGcm hfc0 hfcb hγcb hGcb hdiffc hccc hφ hC hφb
  have hQtest : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫⁻ tx : ℝ × Torus1, ENNReal.ofReal |∫ v : Vec3,
        (Qplus (fun u => fc n tx.1 (tx.2, u)) (fun u => fc n tx.1 (tx.2, u)) v -
          Qplus (fun u => Gc tx.1 (tx.2, u)) (fun u => Gc tx.1 (tx.2, u)) v) * φ v| ∂txMeasure) atTop (𝓝 0) :=
    fun φ hφ hφ' => Qplus_test_conv hp hW fc Gc hfcm hGcm hfc0 hfcb hGcb havgc hφ hφ'
  have hQplus := Qplus_L1_conv_of_BD H.gainLoss H.gainRegularity hp hW fc Gc hfcm hGcm hfc0 hfcb hGcb hQtest
  have hQc : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |Q (fun u => fc n q.1 (q.2.1, u)) q.2.2| ∂stMeasure) atTop (𝓝 0) := by
    refine (hdbl hQ).congr fun n => ?_
    have hm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |Q (fun w => g n q.1 (q.2.1, w)) q.2.2|) :=
      (core_meas_abs (meas_Q_slice (hgm n))).ennreal_ofReal
    exact (cell₃_lintegral a hm).symm
  have hweakc : ∀ ψ : ℝ × Torus1 × Vec3 → ℝ, IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ univ) volume →
      Tendsto (fun n => ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Torus1 × Vec3)), fc n q.1 q.2 * ψ q) atTop
        (𝓝 (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Torus1 × Vec3)), Gc q.1 q.2 * ψ q)) := by
    intro ψ hψ
    rw [IntegrableOn, ← stMeasure_eq_restrict] at hψ
    rw [← stMeasure_eq_restrict]
    have hψ' : Integrable (fun q => ψ (cinv₃ a q)) ((2 : ℝ≥0∞) • volume.restrict (cell₃ a)) :=
      (cinv₃_mp a).integrable_comp_of_integrable hψ
    have hψ'' : IntegrableOn (fun q => ψ (cinv₃ a q)) (cell₃ a) volume :=
      (integrable_smul_measure (by norm_num) h20).mp hψ'
    have hform : ∀ F : ℝ → Phase → ℝ, Measurable (Function.uncurry F) →
        (∫ q, toCircle a F q.1 q.2 * ψ q ∂stMeasure) = 2 * ∫ q in cell₃ a, F q.1 q.2 * ψ (cinv₃ a q) := by
      intro F hF
      have h1 : (∫ q, toCircle a F q.1 q.2 * ψ q ∂stMeasure) =
          ∫ q, (fun q' : ℝ × Phase => F q'.1 q'.2 * ψ (cinv₃ a q')) (cmap₃ a q) ∂stMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [cinv₃_cmap₃]
        rfl
      have hF' : Measurable (fun q : ℝ × Phase => F q.1 q.2) := hF
      have h2 := integral_map (μ := stMeasure) (φ := cmap₃ a) (cmap₃_mp a).measurable.aemeasurable
        (f := fun q' : ℝ × Phase => F q'.1 q'.2 * ψ (cinv₃ a q'))
        (by rw [(cmap₃_mp a).map_eq]; exact hF'.aestronglyMeasurable.mul hψ'.aestronglyMeasurable)
      rw [h1]
      refine h2.symm.trans ?_
      rw [(cmap₃_mp a).map_eq, integral_smul_measure]
      simp
    -- the difference of the two sequences
    have hgae : ∀ n, ∀ᵐ q ∂stMeasure, |fc n q.1 q.2 - γc n q.1 q.2| ≤ W := by
      intro n
      have h1 : ∀ᵐ q : ℝ × Phase ∂((2 : ℝ≥0∞) • volume.restrict (cell₃ a)), |g n q.1 q.2 - γ n q.1 q.2| ≤ W := by
        rw [Measure.ae_ennreal_smul_measure_iff (by norm_num)]
        have h2 : MeasurableSet {q : ℝ × Phase | |g n q.1 q.2 - γ n q.1 q.2| ≤ W} :=
          measurableSet_le (core_meas_abs ((hgm n).sub (hγm n))) measurable_const
        have h3 : ∀ᵐ q : ℝ × Phase ∂(((volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod
            (volume : Measure Phase)), |g n q.1 q.2 - γ n q.1 q.2| ≤ W := by
          rw [Measure.ae_prod_iff_ae_ae h2]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          filter_upwards [hgb n t ht] with z hz
          have h4 : g n t z ≤ W := (le_mul_of_one_le_left (hg0 n t z)
            (Real.one_le_rpow (one_le_ang z.2) (by linarith : 0 ≤ p))).trans hz
          exact abs_le.mpr ⟨by linarith [hg0 n t z, (hγb n t z).2], by linarith [(hγb n t z).1]⟩
        have h5 : ((volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume : Measure Phase) =
            volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set Phase)) := by
          rw [Measure.volume_eq_prod ℝ Phase, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [h5] at h3
        exact ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl (subset_univ _)) h3
      exact (cmap₃_mp a).quasiMeasurePreserving.ae h1
    have hsmall := small_test (μ := stMeasure) (d := fun n q => fc n q.1 q.2 - γc n q.1 q.2)
      (fun n => ((hfcm n).sub (hγcm n)).aestronglyMeasurable) hgae hdiffc hψ
    have hmain : Tendsto (fun n => ∫ q, γc n q.1 q.2 * ψ q ∂stMeasure) atTop (𝓝 (∫ q, Gc q.1 q.2 * ψ q ∂stMeasure)) := by
      have h1 := (hweak _ hψ'').const_mul 2
      rw [← hform G hGm] at h1
      exact h1.congr fun n => (hform (γ n) (hγm n)).symm
    have hsum := hmain.add hsmall
    rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    have hi1 : Integrable (fun q => γc n q.1 q.2 * ψ q) stMeasure := by
      refine (hψ.norm.const_mul W).mono' ((hγcm n).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hγcb n q.1 q.2).1]
      exact mul_le_mul_of_nonneg_right (hγcb n q.1 q.2).2 (norm_nonneg _)
    have hi2 : Integrable (fun q => (fc n q.1 q.2 - γc n q.1 q.2) * ψ q) stMeasure := by
      refine (hψ.norm.const_mul W).mono' (((hfcm n).sub (hγcm n)).aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
      filter_upwards [hgae n] with q hq
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    ring
  have hstrong := strong_L1_conv_of_Qplus_and_Q hp hW fc Gc hfcm hGcm hfc0 hfcb hGcb havgc hweakc hQplus hQc
  have hdissc : Tendsto (fun n => ∫⁻ t in Ioo (0 : ℝ) 1, dissipation1D (fc n t)) atTop (𝓝 0) := by
    refine (hdbl hD).congr fun n => ?_
    have hm := meas_entProd (hgm n)
    rw [← cell₂_lintegral a hm]
    have h1 := lintegral_prod (μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) (ν := (volume : Measure Torus1))
      (fun q : ℝ × Torus1 => entProd (fun v => g n (cmap₂ a q).1 ((cmap₂ a q).2, v)))
      (hm.comp (cmap₂_mp a).measurable).aemeasurable
    refine h1.trans (lintegral_congr fun t => ?_)
    unfold dissipation1D
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    rfl
  have hloc := local_maxwellian_of_zero_dissipation H.maxwellians hp hW fc Gc hfcm hGcm hfc0 hGcb hstrong hdissc
  refine ⟨?_, ae_cell₂ (P := fun q => (∀ᵐ v : Vec3 ∂volume, G q.1 (q.2, v) = 0) ∨
    ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧ ∀ᵐ v : Vec3 ∂volume, G q.1 (q.2, v) = maxwellian ρ u temp v) hloc⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstrong (fun _ => bot_le) fun n => ?_
  have hm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g n q.1 q.2 - G q.1 q.2|) :=
    (core_meas_abs ((hgm n).sub hGm)).ennreal_ofReal
  refine le_trans ?_ (cell₃_lintegral a hm).ge
  exact le_mul_of_one_le_left bot_le (by norm_num)

end GasFollowsEuler.GoodTimesAux
