-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 1000000

private noncomputable def closeLift (g : Vec3 → ℝ) (_t : ℝ) (z : Torus1 × Vec3) : ℝ :=
  g z.2

private def closeWeak {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ ψ : α → ℝ, Integrable ψ μ →
    Tendsto (fun n => ∫ x, f n x * ψ x ∂μ) atTop (𝓝 (∫ x, g x * ψ x ∂μ))

private lemma close_time_prob :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ioo]

private lemma close_snd_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν] :
    MeasurePreserving (@Prod.snd α β) (μ.prod ν) ν := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  have he : (@Prod.snd α β) ⁻¹' s = (univ : Set α) ×ˢ s := by
    ext z
    simp
  rw [he, Measure.prod_prod, measure_univ, one_mul]

private lemma close_vel_mp :
    MeasurePreserving (fun q : ℝ × Torus1 × Vec3 => q.2.2) stMeasure volume := by
  letI := close_time_prob
  exact (close_snd_mp (volume : Measure Torus1) (volume : Measure Vec3)).comp
    (close_snd_mp ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
      (volume : Measure (Torus1 × Vec3)))

private lemma close_vel_lintegral {F : Vec3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q : ℝ × Torus1 × Vec3, F q.2.2 ∂stMeasure) = ∫⁻ v, F v := by
  exact close_vel_mp.lintegral_comp hF

private lemma close_ae_bound {p W : ℝ} (hW : 0 ≤ W) {g : Vec3 → ℝ}
    (hg : VelAdm p W g) :
    ∀ᵐ v : Vec3 ∂volume, ang v ^ p * |g v| ≤ W := by
  have h := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))
  filter_upwards [h] with v hv
  exact (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)

private lemma close_one_weight {p : ℝ} (hp : 6 < p) (v : Vec3) :
    1 ≤ ang v ^ p :=
  Real.one_le_rpow (one_le_ang v) (by linarith)

private lemma close_ae_bounded {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    ∀ᵐ v : Vec3 ∂volume, |g v| ≤ W := by
  filter_upwards [close_ae_bound hW hg] with v hv
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (close_one_weight hp v)) hv

private lemma close_lift_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (closeLift g)) :=
  hg.comp (measurable_snd.comp measurable_snd)

private lemma close_lift_bound {p W : ℝ} {g : Vec3 → ℝ}
    (hg : VelAdm p W g) (t : ℝ) :
    weightedSupENN1D p (closeLift g t) ≤ ENNReal.ofReal W := by
  refine essSup_le_of_ae_le _ ?_
  have h := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))
  have h' : ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g v|) ≤ ENNReal.ofReal W := by
    filter_upwards [h] with v hv
    exact hv.trans hg.bound
  exact (close_snd_mp (volume : Measure Torus1) (volume : Measure Vec3)).quasiMeasurePreserving.ae h'

private lemma close_lift_diss (g : Vec3 → ℝ) :
    (∫⁻ t in Ioo (0 : ℝ) 1, dissipation1D (closeLift g t)) = entProd g := by
  letI := close_time_prob
  simp only [dissipation1D, closeLift, entProd, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    volume_torus1_univ, mul_one]

private lemma close_bounded_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f ψ : α → ℝ} {W : ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ W) (hψ : Integrable ψ μ) :
    Integrable (fun x => f x * ψ x) μ := by
  refine (hψ.norm.const_mul W).mono'
    (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma close_point_bound {α : Type*} {w g : α → ℝ} {W : ℝ}
    (hw : ∀ x, 1 ≤ w x) (hg : ∀ x, 0 ≤ g x ∧ w x * g x ≤ W) (x : α) :
    |g x| ≤ W := by
  rw [abs_of_nonneg (hg x).1]
  exact (le_mul_of_one_le_left (hg x).1 (hw x)).trans (hg x).2

private lemma close_weak_down {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν]
    {W : ℝ} (hW : 0 ≤ W) (w : β → ℝ) (hw : ∀ b, 1 ≤ w b)
    (f : ℕ → β → ℝ) (G : α × β → ℝ)
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n, ∀ᵐ b ∂ν, |f n b| ≤ W)
    (hG : Measurable G) (hGb : ∀ z, 0 ≤ G z ∧ w z.2 * G z ≤ W)
    (hweak : closeWeak (μ.prod ν) (fun n z => f n z.2) G) :
    ∃ g : β → ℝ, Measurable g ∧
      (∀ b, 0 ≤ g b ∧ w b * g b ≤ W) ∧ closeWeak ν f g := by
  let g : β → ℝ := fun b => ∫ a, G (a, b) ∂μ
  have hgm : Measurable g := by
    exact hG.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨g, hgm, ?_, ?_⟩
  · intro b
    constructor
    · exact integral_nonneg fun a => (hGb (a, b)).1
    · change w b * (∫ a, G (a, b) ∂μ) ≤ W
      rw [← integral_const_mul]
      by_cases hi : Integrable (fun a => w b * G (a, b)) μ
      · calc
          _ ≤ ∫ _a : α, W ∂μ :=
            integral_mono hi (integrable_const W) (fun a => (hGb (a, b)).2)
          _ = W := by simp
      · rw [integral_undef hi]
        exact hW
  · intro ψ hψ
    have hψ' : Integrable (fun z : α × β => ψ z.2) (μ.prod ν) :=
      (close_snd_mp μ ν).integrable_comp_of_integrable hψ
    have h := hweak (fun z => ψ z.2) hψ'
    have he (n : ℕ) :
        (∫ z, f n z.2 * ψ z.2 ∂μ.prod ν) = ∫ b, f n b * ψ b ∂ν := by
      have hi : Integrable (fun z : α × β => f n z.2 * ψ z.2) (μ.prod ν) :=
        close_bounded_mul ((hf n).comp measurable_snd)
          ((close_snd_mp μ ν).quasiMeasurePreserving.ae (hb n)) hψ'
      rw [integral_prod_symm _ hi]
      simp
    have heG :
        (∫ z, G z * ψ z.2 ∂μ.prod ν) = ∫ b, g b * ψ b ∂ν := by
      have hbc : ∀ᵐ z ∂μ.prod ν, |G z| ≤ W :=
        Eventually.of_forall (close_point_bound (w := fun z : α × β => w z.2)
          (fun z => hw z.2) hGb)
      rw [integral_prod_symm _ (close_bounded_mul hG hbc hψ')]
      simp only [integral_mul_const, g]
    simp only [he, heG] at h
    exact h

private lemma close_weak_up {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν]
    {W : ℝ} (f : ℕ → β → ℝ) (g : β → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hb : ∀ n, ∀ᵐ b ∂ν, |f n b| ≤ W) (hgb : ∀ᵐ b ∂ν, |g b| ≤ W)
    (hweak : closeWeak ν f g) :
    closeWeak (μ.prod ν) (fun n z => f n z.2) (fun z => g z.2) := by
  intro ψ hψ
  have he (u : β → ℝ) (hu : Measurable u) (hub : ∀ᵐ b ∂ν, |u b| ≤ W) :
      (∫ z, u z.2 * ψ z ∂μ.prod ν) =
        ∫ b, u b * (∫ a, ψ (a, b) ∂μ) ∂ν := by
    have hi : Integrable (fun z : α × β => u z.2 * ψ z) (μ.prod ν) :=
      close_bounded_mul (hu.comp measurable_snd)
        ((close_snd_mp μ ν).quasiMeasurePreserving.ae hub) hψ
    rw [integral_prod_symm _ hi]
    simp only [integral_const_mul]
  have hn (n : ℕ) := he (f n) (hf n) (hb n)
  simp only [hn, he g hg hgb]
  exact hweak _ hψ.integral_prod_right

private lemma close_weak_compact {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n)) :
    ∃ (φ : ℕ → ℕ) (g : Vec3 → ℝ), StrictMono φ ∧ Measurable g ∧
      (∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ W) ∧
      closeWeak volume (fun n => f (φ n)) g := by
  letI := close_time_prob
  obtain ⟨φ, G, hφ, hG, hGb, hweak⟩ :=
    weak_star_compact_planar_seq hp hW (fun n => closeLift (f n))
      (fun n => close_lift_meas (hf n).meas)
      (fun n _ z => (hf n).nonneg z.2)
      (fun n t _ => close_lift_bound (hf n) t)
  have hw : closeWeak stMeasure
      (fun n q => f (φ n) q.2.2) (Function.uncurry G) := by
    rw [stMeasure_eq_restrict]
    exact hweak
  have hb (n : ℕ) := close_ae_bounded hp hW (hf (φ n))
  obtain ⟨F, hF, hFb, hFw⟩ :=
    close_weak_down ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
      (volume : Measure (Torus1 × Vec3)) hW
      (fun z => ang z.2 ^ p) (fun z => close_one_weight hp z.2)
      (fun n z => f (φ n) z.2) (Function.uncurry G)
      (fun n => (hf (φ n)).meas.comp measurable_snd)
      (fun n => (close_snd_mp (volume : Measure Torus1)
        (volume : Measure Vec3)).quasiMeasurePreserving.ae (hb n))
      hG (fun z => hGb z.1 z.2) hw
  obtain ⟨g, hg, hgb, hgw⟩ :=
    close_weak_down (volume : Measure Torus1) (volume : Measure Vec3) hW
      (fun v => ang v ^ p) (close_one_weight hp)
      (fun n => f (φ n)) F (fun n => (hf (φ n)).meas) hb hF hFb hFw
  exact ⟨φ, g, hφ, hg, hgb, hgw⟩

private lemma close_weak_lift {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ W)
    (hw : closeWeak volume f g) :
    closeWeak stMeasure (fun n q => f n q.2.2) (fun q => g q.2.2) := by
  letI := close_time_prob
  have hb (n : ℕ) := close_ae_bounded hp hW (hf n)
  have hbg : ∀ᵐ v ∂volume, |g v| ≤ W :=
    Eventually.of_forall (close_point_bound (close_one_weight hp) hgb)
  have hw' := close_weak_up (volume : Measure Torus1) (volume : Measure Vec3)
    f g (fun n => (hf n).meas) hg hb hbg hw
  have hmp := close_snd_mp (volume : Measure Torus1) (volume : Measure Vec3)
  exact close_weak_up ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
    (volume : Measure (Torus1 × Vec3))
    (fun n z => f n z.2) (fun z => g z.2)
    (fun n => (hf n).meas.comp measurable_snd) (hg.comp measurable_snd)
    (fun n => hmp.quasiMeasurePreserving.ae (hb n))
    (hmp.quasiMeasurePreserving.ae hbg) hw'

private lemma close_avg {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ W)
    (hw : closeWeak volume f g) :
    ∀ (ψ : Vec3 → ℝ) (C : ℝ), Continuous ψ → 0 ≤ C → (∀ v, |ψ v| ≤ C * ang v) →
      Tendsto (fun n => ∫⁻ _tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (f n v - g v) * ψ v| ∂txMeasure)
        atTop (𝓝 0) := by
  let a : ℕ → Vec3 → ℝ := fun n v => min (f n v) W
  have ha (n : ℕ) : Measurable (a n) := (hf n).meas.min measurable_const
  have he (n : ℕ) : f n =ᵐ[volume] a n := by
    filter_upwards [close_ae_bounded hp hW (hf n)] with v hv
    exact (min_eq_left ((le_abs_self _).trans hv)).symm
  have hd : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |f n q.2.2 - a n q.2.2| ∂stMeasure) atTop (𝓝 0) := by
    have hz (n : ℕ) : (∫⁻ q : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |f n q.2.2 - a n q.2.2| ∂stMeasure) = 0 := by
      calc
        _ = ∫⁻ _q : ℝ × Torus1 × Vec3, (0 : ℝ≥0∞) ∂stMeasure := by
          apply lintegral_congr_ae
          filter_upwards [close_vel_mp.quasiMeasurePreserving.ae (he n)] with q hq
          simp [hq]
        _ = 0 := by simp
    simp only [hz]
    exact tendsto_const_nhds
  have hcc : ∀ ψ : Vec3 → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫⁻ _tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (a n v - g v) * ψ v| ∂txMeasure)
        atTop (𝓝 0) := by
    intro ψ hψ hc
    have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hc
    have hgi := close_bounded_mul hg
      (Eventually.of_forall (close_point_bound (close_one_weight hp) hgb)) hi
    have heq (n : ℕ) :
        (∫ v, (a n v - g v) * ψ v) =
          (∫ v, f n v * ψ v) - ∫ v, g v * ψ v := by
      rw [← integral_sub (close_bounded_mul (hf n).meas
        (close_ae_bounded hp hW (hf n)) hi) hgi]
      apply integral_congr_ae
      filter_upwards [he n] with v hv
      rw [hv, sub_mul]
    have ht : Tendsto (fun n => ∫ v, (a n v - g v) * ψ v) atTop (𝓝 0) := by
      simp only [heq]
      simpa only [sub_self] using
        (hw ψ hi).sub (tendsto_const_nhds (x := ∫ v, g v * ψ v))
    simp only [lintegral_const, txMeasure_univ, mul_one]
    have hr := (ENNReal.continuous_ofReal.tendsto _).comp ht.abs
    rw [abs_zero, ENNReal.ofReal_zero] at hr
    exact hr
  intro ψ C hψ hC hψb
  exact vel_avg_conv_of_ang_bound hp hW
    (fun n => closeLift (f n)) (fun n => closeLift (a n)) (closeLift g)
    (fun n => close_lift_meas (hf n).meas)
    (fun n => close_lift_meas (ha n)) (close_lift_meas hg)
    (fun n _ z => (hf n).nonneg z.2)
    (fun n t _ => close_lift_bound (hf n) t)
    (fun n _ z => ⟨le_min ((hf n).nonneg z.2) hW, min_le_right _ _⟩)
    (fun _ z => hgb z.2) hd hcc hψ hC hψb

private lemma close_entropy_young {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) :
    |b - a| ≤ δ * (a + b) + (1 / δ) * ((a - b) * Real.log (a / b)) := by
  have hs := two_mul_sub_sq_le_entropy_prod ha hb
  have ht : δ * |b - a| ≤
      δ ^ 2 * (a + b) + (a - b) * Real.log (a / b) := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left h (add_pos ha hb)
    nlinarith only [h', hs, sq_abs (b - a),
      sq_nonneg (δ * (a + b) - |b - a|),
      sq_nonneg (δ * (a + b)), sq_nonneg (b - a)]
  rw [one_div, ← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff₀ hδ]
  nlinarith only [ht]

private lemma close_collision_pointwise {r a b s δ : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : |s| ≤ 4) (hδ : 0 < δ) :
    ENNReal.ofReal |(1 / 4 : ℝ) * (r * s * (b - a))| ≤
      ENNReal.ofReal δ * (ENNReal.ofReal (r * a) + ENNReal.ofReal (r * b)) +
      ENNReal.ofReal (1 / δ) * (ENNReal.ofReal r * dissipTerm a b) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases h0 : a = 0 ∧ b = 0
  · simp [h0.1, h0.2]
  by_cases hz : a ≤ 0 ∨ b ≤ 0
  · have hr' : ENNReal.ofReal r ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0)))
    have hd' : ENNReal.ofReal (1 / δ) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hδ))
    rw [dissipTerm, if_neg h0, if_pos hz, ENNReal.mul_top hr',
      ENNReal.mul_top hd', add_top]
    exact le_top
  push Not at hz
  have hy := close_entropy_young hz.1 hz.2 hδ
  have hab : |(1 / 4 : ℝ) * (r * s * (b - a))| ≤ r * |b - a| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc
      _ ≤ (1 / 4 : ℝ) * (r * 4 * |b - a|) := by gcongr
      _ = _ := by ring
  have hsum : |(1 / 4 : ℝ) * (r * s * (b - a))| ≤
      δ * (r * a + r * b) + (1 / δ) * (r * ((a - b) * Real.log (a / b))) := by
    calc
      _ ≤ r * |b - a| := hab
      _ ≤ r * (δ * (a + b) + (1 / δ) * ((a - b) * Real.log (a / b))) :=
        mul_le_mul_of_nonneg_left hy hr
      _ = _ := by ring
  have hn : ¬(a ≤ 0 ∨ b ≤ 0) := not_or.mpr ⟨not_le.mpr hz.1, not_le.mpr hz.2⟩
  rw [dissipTerm, if_neg h0, if_neg hn]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_add (mul_nonneg hr ha) (mul_nonneg hr hb),
    ENNReal.ofReal_mul (one_div_pos.mpr hδ).le]
  rw [← ENNReal.ofReal_mul hr]

private lemma close_dissip_meas :
    Measurable (fun x : ℝ × ℝ => dissipTerm x.1 x.2) := by
  unfold dissipTerm
  apply Measurable.ite
  · exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  · exact measurable_const
  · apply Measurable.ite
    · exact (measurableSet_le measurable_fst measurable_const).union
        (measurableSet_le measurable_snd measurable_const)
    · exact measurable_const
    · fun_prop

private noncomputable def closePre (g : Vec3 → ℝ)
    (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  g q.1.1 * g q.1.2

private noncomputable def closePost (g : Vec3 → ℝ)
    (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)

private noncomputable def closeSpeed (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖q.1.1 - q.1.2‖

private lemma close_pre_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (closePre g) := by
  unfold closePre
  fun_prop

private lemma close_post_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (closePost g) := by
  unfold closePost vPost wPost
  fun_prop

private lemma close_speed_meas : Measurable closeSpeed := by
  unfold closeSpeed
  fun_prop

private lemma close_diss_integral {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ q, ENNReal.ofReal (closeSpeed q) *
      dissipTerm (closePre g q) (closePost g q) ∂collMeasure) =
      4 * entProd g := by
  have hm : Measurable (fun q => ENNReal.ofReal (closeSpeed q) *
      dissipTerm (closePre g q) (closePost g q)) :=
    close_speed_meas.ennreal_ofReal.mul
      (close_dissip_meas.comp ((close_pre_meas hg).prodMk (close_post_meas hg)))
  unfold entProd
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by finiteness),
    one_mul]
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_prod _ (hm.lintegral_prod_right').aemeasurable

private lemma close_Q_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (Q g) := by
  have h := measurable_Q_planar_slice
    (g := fun z : Torus1 × Vec3 => g z.2) (hg.comp measurable_snd)
  have hc : Measurable (Prod.mk (0 : Torus1) : Vec3 → Torus1 × Vec3) :=
    measurable_prodMk_left
  have h3 := h.comp hc
  simp only [Function.comp_def] at h3
  exact h3

private noncomputable def closeK (p W : ℝ) : ℝ≥0∞ :=
  let I := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
  ENNReal.ofReal (2 * 1 * W * W) * I * I

private lemma closeK_finite {p W : ℝ} (hp : 6 < p) : closeK p W ≠ ⊤ := by
  have hi := (lintegral_ang_rpow_neg_lt_top
    (α := p - 3) (by linarith)).ne
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi) hi

private lemma close_Q_bound {p W δ : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (hδ : 0 < δ) {g : Vec3 → ℝ} (hg : VelAdm p W g)
    (hd : entProd g ≤ ENNReal.ofReal (δ ^ 2)) :
    (∫⁻ v, ENNReal.ofReal |Q g v|) ≤
      ENNReal.ofReal δ * (closeK p W + closeK p W + 4) := by
  let ψ : Vec3 → ℝ := fun v => if 0 ≤ Q g v then 1 else -1
  have hψm : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_const (close_Q_meas hg.meas))
      measurable_const measurable_const
  have hψa (v : Vec3) : |ψ v| = 1 := by
    unfold ψ
    split <;> norm_num
  have hψb (v : Vec3) : |ψ v| ≤ 1 * ang v ^ 2 := by
    rw [hψa, one_mul]
    nlinarith [one_le_ang v]
  have hψq (v : Vec3) : ψ v * Q g v = |Q g v| := by
    unfold ψ
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  let S : (Vec3 × Vec3) × Sphere2 → ℝ := fun q =>
    ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) -
      ψ (wPost q.1.1 q.1.2 q.2.1)
  have hS (q : (Vec3 × Vec3) × Sphere2) : |S q| ≤ 4 := by
    have h (v : Vec3) := abs_le.mp (hψa v).le
    unfold S
    rw [abs_le]
    constructor <;> linarith [h q.1.1, h q.1.2,
      h (vPost q.1.1 q.1.2 q.2.1), h (wPost q.1.1 q.1.2 q.2.1)]
  obtain ⟨hi, hj, he⟩ := integral_mul_Q_eq_quarter hp hW
    (by norm_num : (0 : ℝ) ≤ 1) hg.meas hψm hg.nonneg hg.bound hψb
  simp only [hψq] at hi he
  let F : (Vec3 × Vec3) × Sphere2 → ℝ := fun q =>
    closeSpeed q * S q * (closePost g q - closePre g q)
  change Integrable F collMeasure at hj
  change (∫ v, |Q g v|) = (1 / 4 : ℝ) * ∫ q, F q ∂collMeasure at he
  let A := fun q => ENNReal.ofReal (closeSpeed q * closePre g q)
  let B := fun q => ENNReal.ofReal (closeSpeed q * closePost g q)
  let D := fun q => ENNReal.ofReal (closeSpeed q) *
    dissipTerm (closePre g q) (closePost g q)
  have hA : Measurable A :=
    (close_speed_meas.mul (close_pre_meas hg.meas)).ennreal_ofReal
  have hB : Measurable B :=
    (close_speed_meas.mul (close_post_meas hg.meas)).ennreal_ofReal
  have hD : Measurable D :=
    close_speed_meas.ennreal_ofReal.mul
      (close_dissip_meas.comp ((close_pre_meas hg.meas).prodMk (close_post_meas hg.meas)))
  have hquad := collision_quad_lintegral_le hp hW hW (by norm_num : (0 : ℝ) ≤ 1)
    hg.meas hg.meas hψm hg.nonneg hg.nonneg hg.bound hg.bound hψb
  simp only [hψa, mul_one] at hquad
  have hAi : (∫⁻ q, A q ∂collMeasure) ≤ closeK p W := by
    simpa only [closeK, A, closeSpeed, closePre, mul_one] using hquad.1
  have hBi : (∫⁻ q, B q ∂collMeasure) ≤ closeK p W := by
    simpa only [closeK, B, closeSpeed, closePost, mul_one] using hquad.2
  have hDi : (∫⁻ q, D q ∂collMeasure) ≤ 4 * ENNReal.ofReal (δ ^ 2) := by
    rw [show (∫⁻ q, D q ∂collMeasure) = 4 * entProd g from
      close_diss_integral hg.meas]
    exact mul_le_mul' le_rfl hd
  have hscaled : ENNReal.ofReal (1 / δ) * (4 * ENNReal.ofReal (δ ^ 2)) =
      ENNReal.ofReal δ * 4 := by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (one_div_pos.mpr hδ).le,
      show 1 / δ * δ ^ 2 = δ by field_simp, mul_comm]
  have hj' := hj.const_mul (1 / 4 : ℝ)
  calc
    (∫⁻ v, ENNReal.ofReal |Q g v|) =
        ENNReal.ofReal (∫ v, |Q g v|) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun v => abs_nonneg _)).symm
    _ = ENNReal.ofReal (∫ q, (1 / 4 : ℝ) * F q ∂collMeasure) := by
      rw [he, integral_const_mul]
    _ ≤ ENNReal.ofReal (∫ q, |(1 / 4 : ℝ) * F q| ∂collMeasure) :=
      ENNReal.ofReal_le_ofReal
        (integral_mono hj' hj'.abs (fun q => le_abs_self _))
    _ = ∫⁻ q, ENNReal.ofReal |(1 / 4 : ℝ) * F q| ∂collMeasure :=
      ofReal_integral_eq_lintegral_ofReal hj'.abs
        (Eventually.of_forall fun q => abs_nonneg _)
    _ ≤ ∫⁻ q, ENNReal.ofReal δ * (A q + B q) +
        ENNReal.ofReal (1 / δ) * D q ∂collMeasure := by
      apply lintegral_mono
      intro q
      exact close_collision_pointwise (norm_nonneg _)
        (mul_nonneg (hg.nonneg _) (hg.nonneg _))
        (mul_nonneg (hg.nonneg _) (hg.nonneg _)) (hS q) hδ
    _ = ENNReal.ofReal δ *
        ((∫⁻ q, A q ∂collMeasure) + ∫⁻ q, B q ∂collMeasure) +
        ENNReal.ofReal (1 / δ) * ∫⁻ q, D q ∂collMeasure := by
      have hAB : Measurable (fun q => A q + B q) := hA.add hB
      have hAB' : Measurable (fun q => ENNReal.ofReal δ * (A q + B q)) :=
        measurable_const.mul hAB
      rw [lintegral_add_left hAB', lintegral_const_mul _ hAB, lintegral_add_left hA,
        lintegral_const_mul _ hD]
    _ ≤ ENNReal.ofReal δ * (closeK p W + closeK p W) +
        ENNReal.ofReal (1 / δ) * (4 * ENNReal.ofReal (δ ^ 2)) := by
      exact add_le_add (mul_le_mul' le_rfl (add_le_add hAi hBi))
        (mul_le_mul' le_rfl hDi)
    _ = ENNReal.ofReal δ * (closeK p W + closeK p W + 4) := by
      rw [hscaled, ← mul_add]

private lemma close_Q_tendsto {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n, entProd (f n) ≤ ENNReal.ofReal (δ n ^ 2)) :
    Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |Q (f n) q.2.2| ∂stMeasure) atTop (𝓝 0) := by
  let K := closeK p W + closeK p W + 4
  have hK : K ≠ ⊤ := by
    have h := closeK_finite (W := W) hp
    unfold K
    finiteness
  have ht : Tendsto (fun n => ENNReal.ofReal (δ n) * K) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n => δ n * K.toReal) atTop (𝓝 0) := by
      simpa using hδlim.mul_const K.toReal
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hreal
    have he (n : ℕ) :
        ENNReal.ofReal (δ n * K.toReal) = ENNReal.ofReal (δ n) * K := by
      rw [ENNReal.ofReal_mul (hδ n).le, ENNReal.ofReal_toReal hK]
    simpa only [Function.comp_def, he, ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => bot_le) ?_
  intro n
  have hqm : Measurable (fun v => ENNReal.ofReal |Q (f n) v|) :=
    (continuous_abs.measurable.comp (close_Q_meas (hf n).meas)).ennreal_ofReal
  have hq := close_vel_lintegral hqm
  exact hq.trans_le (close_Q_bound hp hW (hδ n) (hf n) (hd n))

private lemma close_strong (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ W)
    (hw : closeWeak volume f g)
    (hQ : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |Q (f n) q.2.2| ∂stMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |f n q.2.2 - g q.2.2| ∂stMeasure) atTop (𝓝 0) := by
  let fn := fun n => closeLift (f n)
  let G := closeLift g
  have hfm (n : ℕ) : Measurable (Function.uncurry (fn n)) :=
    close_lift_meas (hf n).meas
  have hgm : Measurable (Function.uncurry G) := close_lift_meas hg
  have hfnn (n : ℕ) (t : ℝ) (z : Torus1 × Vec3) : 0 ≤ fn n t z :=
    (hf n).nonneg z.2
  have hfb (n : ℕ) (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) :
      weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W :=
    close_lift_bound (hf n) t
  have hGb (t : ℝ) (z : Torus1 × Vec3) :
      0 ≤ G t z ∧ ang z.2 ^ p * G t z ≤ W := hgb z.2
  have havg := close_avg hp hW f g hf hg hgb hw
  have hweak := close_weak_lift hp hW f g hf hg hgb hw
  rw [stMeasure_eq_restrict] at hweak
  have htest := fun (ψ : Vec3 → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) =>
    Qplus_test_conv hp hW fn G hfm hgm hfnn hfb hGb havg hψ hc
  have hplus := Qplus_L1_conv_of_BD H.gainLoss H.gainRegularity hp hW
    fn G hfm hgm hfnn hfb hGb htest
  exact strong_L1_conv_of_Qplus_and_Q hp hW fn G hfm hgm hfnn hfb hGb
    havg hweak hplus hQ

private lemma close_characterize (H : CitedInputs) {p W : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hg : Measurable g) (hgb : ∀ v, 0 ≤ g v ∧ ang v ^ p * g v ≤ W)
    (hL : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |f n q.2.2 - g q.2.2| ∂stMeasure) atTop (𝓝 0))
    (hd : Tendsto (fun n => entProd (f n)) atTop (𝓝 0)) :
    (∀ᵐ v : Vec3 ∂volume, g v = 0) ∨
      ∃ (m T : ℝ) (u : Vec3), 0 < m ∧ 0 < T ∧ g =ᵐ[volume] maxwellian m u T := by
  letI : IsProbabilityMeasure txMeasure := ⟨txMeasure_univ⟩
  have hd' : Tendsto (fun n => ∫⁻ t in Ioo (0 : ℝ) 1,
      dissipation1D (closeLift (f n) t)) atTop (𝓝 0) := by
    simp only [close_lift_diss]
    exact hd
  have h := local_maxwellian_of_zero_dissipation H.maxwellians hp hW
    (fun n => closeLift (f n)) (closeLift g)
    (fun n => close_lift_meas (hf n).meas) (close_lift_meas hg)
    (fun n _ z => (hf n).nonneg z.2) (fun _ z => hgb z.2) hL hd'
  obtain ⟨tx, htx⟩ := h.exists
  exact htx

private lemma close_ae_subseq (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hL : Tendsto (fun n => ∫⁻ q : ℝ × Torus1 × Vec3,
      ENNReal.ofReal |f n q.2.2 - g q.2.2| ∂stMeasure) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ v : Vec3 ∂volume, Tendsto (fun n => f (φ n) v) atTop (𝓝 (g v)) := by
  have he (n : ℕ) :
      (∫⁻ q : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |f n q.2.2 - g q.2.2| ∂stMeasure) =
        ∫⁻ v, ENNReal.ofReal |f n v - g v| :=
    close_vel_lintegral (F := fun v => ENNReal.ofReal |f n v - g v|)
      (continuous_abs.measurable.comp ((hf n).sub hg)).ennreal_ofReal
  simp only [he] at hL
  have hn : Tendsto (fun n => eLpNorm (f n - g) 1 volume) atTop (𝓝 0) := by
    have hs (n : ℕ) : eLpNorm (f n - g) 1 volume =
        ∫⁻ v, ENNReal.ofReal |f n v - g v| := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg).aestronglyMeasurable]
      simp only [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
    simpa only [hs] using hL
  have hm : TendstoInMeasure volume f atTop g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    all_goals
      first
      | exact one_ne_zero
      | exact fun n => (hf n).aestronglyMeasurable
      | exact hg.aestronglyMeasurable
      | exact hn
  exact hm.exists_seq_tendsto_ae

private noncomputable def closeEnv (p W : ℝ) (v : Vec3) : ℝ :=
  W * ang v ^ (-(p - 2))

private lemma close_env_int {p : ℝ} (hp : 6 < p) (W : ℝ) :
    Integrable (closeEnv p W) volume :=
  (integrable_ang_rpow_neg (α := p - 2) (by linarith)).const_mul W

private lemma close_env_bound {p W : ℝ} {v : Vec3} {a : ℝ}
    (ha : ang v ^ p * |a| ≤ W) :
    ang v ^ 2 * |a| ≤ closeEnv p W v := by
  have hv := ang_pos v
  calc
    ang v ^ 2 * |a| = (ang v ^ p * |a|) * ang v ^ (-(p - 2)) := by
      rw [mul_right_comm, ← Real.rpow_add hv,
        show p + -(p - 2) = 2 by ring, Real.rpow_two]
    _ ≤ W * ang v ^ (-(p - 2)) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hv.le _)
    _ = _ := rfl

private lemma close_ang_sq_ge (v : Vec3) : 1 ≤ ang v ^ 2 := by
  rw [ang_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma close_dens_lim {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hl : ∀ᵐ v : Vec3 ∂volume, Tendsto (fun n => f n v) atTop (𝓝 (g v))) :
    Tendsto (fun n => dens (f n)) atTop (𝓝 (dens g)) := by
  unfold dens
  refine tendsto_integral_of_dominated_convergence (closeEnv p W)
    (fun n => (hf n).meas.aestronglyMeasurable) (close_env_int hp W) ?_ hl
  intro n
  filter_upwards [close_ae_bound hW (hf n)] with v hv
  rw [Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (abs_nonneg _) (close_ang_sq_ge v)).trans
    (close_env_bound hv)

private lemma close_momentum_lim {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hl : ∀ᵐ v : Vec3 ∂volume, Tendsto (fun n => f n v) atTop (𝓝 (g v))) :
    Tendsto (fun n => ∫ v, f n v • v) atTop (𝓝 (∫ v, g v • v)) := by
  refine tendsto_integral_of_dominated_convergence (closeEnv p W)
    (fun n => ((hf n).meas.smul measurable_id).aestronglyMeasurable)
    (close_env_int hp W) ?_ ?_
  · intro n
    filter_upwards [close_ae_bound hW (hf n)] with v hv
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have h : ‖v‖ ≤ ang v ^ 2 := by
      nlinarith [norm_le_ang v, one_le_ang v]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (close_env_bound hv)
  · filter_upwards [hl] with v hv
    exact hv.smul tendsto_const_nhds

private lemma close_centered_lim {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (f : ℕ → Vec3 → ℝ) (g : Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hl : ∀ᵐ v : Vec3 ∂volume, Tendsto (fun n => f n v) atTop (𝓝 (g v)))
    {U : ℕ → Vec3} {u : Vec3} (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => ∫ v, ‖v - U n‖ ^ 2 * f n v) atTop
      (𝓝 (∫ v, ‖v - u‖ ^ 2 * g v)) := by
  let C := ‖u‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hUb : ∀ᶠ n in atTop, ‖U n‖ ≤ C :=
    (hU.norm.eventually (gt_mem_nhds (show ‖u‖ < C by unfold C; linarith))).mono
      (fun _ h => h.le)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => (1 + C) ^ 2 * closeEnv p W v) ?_ ?_
    ((close_env_int hp W).const_mul ((1 + C) ^ 2)) ?_
  · exact Eventually.of_forall fun n =>
      (((measurable_id.sub measurable_const).norm.pow_const 2).mul
        (hf n).meas).aestronglyMeasurable
  · filter_upwards [hUb] with n hn
    filter_upwards [close_ae_bound hW (hf n)] with v hv
    have hnorm : ‖v - U n‖ ≤ (1 + C) * ang v := by
      calc
        _ ≤ ‖v‖ + ‖U n‖ := norm_sub_le _ _
        _ ≤ ang v + C := add_le_add (norm_le_ang v) hn
        _ ≤ (1 + C) * ang v := by
          nlinarith [mul_le_mul_of_nonneg_left (one_le_ang v) hC]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((1 + C) * ang v) ^ 2 * |f n v| :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (abs_nonneg _)
      _ = (1 + C) ^ 2 * (ang v ^ 2 * |f n v|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (close_env_bound hv) (sq_nonneg _)
  · filter_upwards [hl] with v hv
    exact (((tendsto_const_nhds.sub hU).norm).pow 2).mul hv

private lemma close_parameters {p W m T : ℝ} {u : Vec3}
    (hp : 6 < p) (hW : 0 ≤ W) (hm : 0 < m) (hT : 0 < T)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hl : ∀ᵐ v : Vec3 ∂volume,
      Tendsto (fun n => f n v) atTop (𝓝 (maxwellian m u T v))) :
    Tendsto (fun n => dens (f n)) atTop (𝓝 m) ∧
    Tendsto (fun n => meanV (f n)) atTop (𝓝 u) ∧
    Tendsto (fun n => tempV (f n)) atTop (𝓝 T) := by
  have hd := close_dens_lim hp hW f (maxwellian m u T) hf hl
  have hmass : dens (maxwellian m u T) = m := integral_maxwellian hT u
  rw [hmass] at hd
  have hmoment := close_momentum_lim hp hW f (maxwellian m u T) hf hl
  rw [integral_maxwellian_smul hT u] at hmoment
  have hu : Tendsto (fun n => meanV (f n)) atTop (𝓝 u) := by
    unfold meanV
    simpa only [smul_smul, inv_mul_cancel₀ hm.ne', one_smul] using
      (hd.inv₀ hm.ne').smul hmoment
  have he := close_centered_lim hp hW f (maxwellian m u T) hf hl hu
  rw [integral_maxwellian_norm_sub_sq hT u] at he
  have h3 : Tendsto (fun n => 3 * dens (f n)) atTop (𝓝 (3 * m)) :=
    tendsto_const_nhds.mul hd
  have ht : Tendsto (fun n => tempV (f n)) atTop (𝓝 T) := by
    unfold tempV
    have h := (h3.inv₀ (by positivity : (3 : ℝ) * m ≠ 0)).mul he
    rw [show (3 * m)⁻¹ * (3 * m * T) = T by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (3 : ℝ) * m ≠ 0), one_mul]] at h
    exact h
  exact ⟨hd, hu, ht⟩

private lemma close_prefactor_lim {a t : ℕ → ℝ} {m T : ℝ}
    (ha : Tendsto a atTop (𝓝 m)) (ht : Tendsto t atTop (𝓝 T)) (hT : 0 < T) :
    Tendsto (fun n => a n * (2 * Real.pi * t n) ^ (-(3 : ℝ) / 2))
      atTop (𝓝 (m * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2))) := by
  apply ha.mul
  apply Tendsto.rpow_const
  · exact tendsto_const_nhds.mul ht
  · left
    positivity

private lemma close_maxwellian_lim {a t : ℕ → ℝ} {U : ℕ → Vec3}
    {m T : ℝ} {u : Vec3} (ha : Tendsto a atTop (𝓝 m))
    (ht : Tendsto t atTop (𝓝 T)) (hU : Tendsto U atTop (𝓝 u)) (hT : 0 < T)
    (v : Vec3) :
    Tendsto (fun n => maxwellian (a n) (U n) (t n) v) atTop
      (𝓝 (maxwellian m u T v)) := by
  unfold maxwellian
  refine (close_prefactor_lim ha ht hT).mul ?_
  apply Filter.Tendsto.rexp
  exact (((tendsto_const_nhds.sub hU).norm.pow 2).neg).div
    (tendsto_const_nhds.mul ht) (by positivity)

private lemma close_gaussian_compare {t T : ℝ} (ht : 0 < t) (hT : 0 < T)
    (htb : t ≤ 2 * T) (u v : Vec3) :
    -‖v - u‖ ^ 2 / (2 * t) ≤
      ‖u‖ ^ 2 / (2 * t) + -‖v - (0 : Vec3)‖ ^ 2 / (2 * (4 * T)) := by
  rw [sub_zero]
  have hn : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - u) u
  have hs : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖),
      pow_le_pow_left₀ (norm_nonneg v) hn 2]
  calc
    _ ≤ ‖u‖ ^ 2 / (2 * t) + -‖v‖ ^ 2 / (4 * t) := by
      field_simp
      nlinarith
    _ ≤ _ := by
      apply add_le_add_right
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private lemma close_maxwellian_bound {p m T : ℝ} {u : Vec3}
    {a t : ℕ → ℝ} {U : ℕ → Vec3}
    (hp : 6 < p) (hm : 0 < m) (hT : 0 < T)
    (ha : Tendsto a atTop (𝓝 m)) (ht : Tendsto t atTop (𝓝 T))
    (hU : Tendsto U atTop (𝓝 u)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ v,
      ang v ^ p * |maxwellian (a n) (U n) (t n) v| ≤ C := by
  let c : ℝ := 1 * (2 * Real.pi * (4 * T)) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  let A : ℕ → ℝ := fun n =>
    a n * (2 * Real.pi * t n) ^ (-(3 : ℝ) / 2) *
      Real.exp (‖U n‖ ^ 2 / (2 * t n)) / c
  let B : ℝ := m * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2) *
      Real.exp (‖u‖ ^ 2 / (2 * T)) / c
  have hA : Tendsto A atTop (𝓝 B) := by
    exact ((close_prefactor_lim ha ht hT).mul
      ((hU.norm.pow 2).div (tendsto_const_nhds.mul ht)
        (by positivity : (2 : ℝ) * T ≠ 0)).rexp).div_const c
  obtain ⟨K, hK, hKb⟩ := maxwellian_weighted_bound p 1 (4 * T) 0
    (by linarith) (by norm_num) (by positivity)
  refine ⟨(B + 1) * K, ?_⟩
  have hAb := hA.eventually (gt_mem_nhds (show B < B + 1 by linarith))
  have htp := ht.eventually (lt_mem_nhds hT)
  have htb := ht.eventually (gt_mem_nhds (show T < 2 * T by linarith))
  have hap := ha.eventually (lt_mem_nhds hm)
  filter_upwards [hAb, htp, htb, hap] with n hn htn htbn han
  intro v
  have hAn : 0 ≤ A n := by unfold A; positivity
  have hcmp : maxwellian (a n) (U n) (t n) v ≤
      A n * maxwellian 1 0 (4 * T) v := by
    have hexp := Real.exp_le_exp.mpr
      (close_gaussian_compare htn hT htbn.le (U n) v)
    rw [Real.exp_add] at hexp
    unfold maxwellian
    calc
      _ ≤ a n * (2 * Real.pi * t n) ^ (-(3 : ℝ) / 2) *
          (Real.exp (‖U n‖ ^ 2 / (2 * t n)) *
            Real.exp (-‖v - (0 : Vec3)‖ ^ 2 / (2 * (4 * T)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = A n * (1 * (2 * Real.pi * (4 * T)) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖v - (0 : Vec3)‖ ^ 2 / (2 * (4 * T)))) := by
        change _ = A n * (c * _)
        unfold A
        field_simp
  rw [abs_of_pos (maxwellian_pos han htn (U n) v)]
  calc
    _ ≤ ang v ^ p * (A n * maxwellian 1 0 (4 * T) v) :=
      mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg (ang_pos v).le _)
    _ = A n * (ang v ^ p * maxwellian 1 0 (4 * T) v) := by ring
    _ ≤ A n * K := mul_le_mul_of_nonneg_left (hKb v) hAn
    _ ≤ (B + 1) * K := mul_le_mul_of_nonneg_right hn.le hK.le

private lemma close_weighted_lim {p W m T : ℝ} {u : Vec3}
    (hp : 6 < p) (hW : 0 ≤ W) (hm : 0 < m) (hT : 0 < T)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hl : ∀ᵐ v : Vec3 ∂volume,
      Tendsto (fun n => f n v) atTop (𝓝 (maxwellian m u T v))) :
    Tendsto (fun n => wInt 2 (fun v => f n v - locMax (f n) v)) atTop (𝓝 0) := by
  obtain ⟨hd, hu, ht⟩ := close_parameters hp hW hm hT f hf hl
  obtain ⟨C, hC⟩ := close_maxwellian_bound hp hm hT hd ht hu
  have hM (v : Vec3) :
      Tendsto (fun n => locMax (f n) v) atTop (𝓝 (maxwellian m u T v)) :=
    close_maxwellian_lim hd ht hu hT v
  let F : ℕ → Vec3 → ℝ := fun n v => ang v ^ 2 * |f n v - locMax (f n) v|
  have hFm (n : ℕ) : Measurable (F n) := by
    have hm' : Measurable (locMax (f n)) := by
      unfold locMax maxwellian
      fun_prop
    have hang : Measurable ang := by
      unfold ang angR
      fun_prop
    exact (hang.pow_const 2).mul (continuous_abs.measurable.comp ((hf n).meas.sub hm'))
  have hlim : Tendsto (fun n => ∫ v, F n v) atTop (𝓝 (∫ _v : Vec3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => closeEnv p W v + closeEnv p C v)
      (Eventually.of_forall fun n => (hFm n).aestronglyMeasurable)
      ?_ ((close_env_int hp W).add (close_env_int hp C)) ?_
    · filter_upwards [hC] with n hn
      filter_upwards [close_ae_bound hW (hf n)] with v hv
      change ‖ang v ^ 2 * |f n v - locMax (f n) v|‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      calc
        _ ≤ ang v ^ 2 * (|f n v| + |locMax (f n) v|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
        _ = ang v ^ 2 * |f n v| + ang v ^ 2 * |locMax (f n) v| := by ring
        _ ≤ _ := add_le_add (close_env_bound hv) (close_env_bound (hn v))
    · filter_upwards [hl] with v hv
      have h := (hv.sub (hM v)).abs
      simpa only [F, sub_self, abs_zero, mul_zero] using
        (tendsto_const_nhds (x := ang v ^ 2)).mul h
  simpa only [wInt, Real.rpow_two, F, integral_zero] using hlim

private lemma close_seq (H : CitedInputs) {p W ρ₀ : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) (hρ : 0 < ρ₀)
    (f : ℕ → Vec3 → ℝ) (hf : ∀ n, VelAdm p W (f n))
    (hmass : ∀ n, ρ₀ ≤ dens (f n))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n, entProd (f n) ≤ ENNReal.ofReal (δ n ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => wInt 2 (fun v => f (φ n) v - locMax (f (φ n)) v))
        atTop (𝓝 0) := by
  obtain ⟨φ, g, hφ, hg, hgb, hw⟩ := close_weak_compact hp hW f hf
  let a := fun n => f (φ n)
  have ha (n : ℕ) : VelAdm p W (a n) := hf (φ n)
  have hδ' : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) :=
    hδlim.comp hφ.tendsto_atTop
  have hQ := close_Q_tendsto hp hW a ha (fun n => δ (φ n))
    (fun n => hδ (φ n)) hδ' (fun n => hd (φ n))
  have hL := close_strong H hp hW a g ha hg hgb hw hQ
  have hd' : Tendsto (fun n => entProd (a n)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => ENNReal.ofReal (δ (φ n) ^ 2)) atTop (𝓝 0) := by
      have hr := (ENNReal.continuous_ofReal.tendsto _).comp (hδ'.pow 2)
      rw [zero_pow two_ne_zero, ENNReal.ofReal_zero] at hr
      exact hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => bot_le) (fun n => hd (φ n))
  obtain ⟨σ, hσ, hl⟩ := close_ae_subseq a g (fun n => (ha n).meas) hg hL
  let b := fun n => a (σ n)
  have hb (n : ℕ) : VelAdm p W (b n) := ha (σ n)
  have hdens := close_dens_lim hp hW b g hb hl
  have hpos : 0 < dens g :=
    hρ.trans_le (ge_of_tendsto hdens
      (Eventually.of_forall fun n => hmass (φ (σ n))))
  rcases close_characterize H hp hW a g ha hg hgb hL hd' with
    hzero | ⟨m, T, u, hm, hT, heq⟩
  · have he : dens g = 0 := by
      unfold dens
      calc
        _ = ∫ _v : Vec3, (0 : ℝ) := integral_congr_ae hzero
        _ = 0 := by simp
    exact absurd he hpos.ne'
  · have hl' : ∀ᵐ v : Vec3 ∂volume,
        Tendsto (fun n => b n v) atTop (𝓝 (maxwellian m u T v)) := by
      filter_upwards [hl, heq] with v hv he
      rw [← he]
      exact hv
    exact ⟨φ ∘ σ, hφ.comp hσ, close_weighted_lim hp hW hm hT b hb hl'⟩

/-- **Lemma 3.3:** little entropy production means that `f` is close to a Maxwellian. -/
theorem close_of_entProd (H : CitedInputs) {p W ρ₀ κ' : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) (hκ : 0 < κ') :
    ∃ κ > (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g → entProd g ≤ ENNReal.ofReal κ →
      wInt 2 (fun v => g v - locMax g v) ≤ κ' := by
  by_contra! h
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by
    unfold δ
    positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) :
      ∃ g : Vec3 → ℝ, VelAdm p W g ∧ ρ₀ ≤ dens g ∧
        entProd g ≤ ENNReal.ofReal (δ n ^ 2) ∧
        κ' < wInt 2 (fun v => g v - locMax g v) :=
    h (δ n ^ 2) (pow_pos (hδ n) 2)
  choose f hf hmass hd hfar using hex
  obtain ⟨φ, _, hlim⟩ :=
    close_seq H hp (by linarith : 0 ≤ W) hρ f hf hmass δ hδ hδlim hd
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hκ)).exists
  exact (not_lt_of_ge hn.le) (hfar (φ n))

end GasFollowsEuler
