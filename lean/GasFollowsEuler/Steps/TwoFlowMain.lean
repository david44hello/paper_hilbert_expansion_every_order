-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import GasFollowsEuler.Steps.TwoMacro

public import GasFollowsEuler.Steps.TwoFlowFlux

public import GasFollowsEuler.Steps.TwoFlowDense

public import GasFollowsEuler.Steps.TwoDisplacement

public import GasFollowsEuler.Steps.TwoUnits

public import GasFollowsEuler.Steps.TwoExist

import Mathlib.Tactic

@[expose] public section

/-!
# Smooth flows and small entropy (Proposition 8.1)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma mul_le_mul_left' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    c * a ≤ c * b := by
  gcongr

private lemma mul_le_mul_right' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    a * c ≤ b * c := by
  gcongr

private lemma fp_cancel {a b d : ℝ≥0∞} (hd : d ≠ ⊤) (h : a + d ≤ b + d) :
    a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  have hbd : b + d ≠ ⊤ := by finiteness
  have had : a + d ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hbd))
  have ha : a ≠ ⊤ := by
    intro he
    simp [he] at had
  have hr := ENNReal.toReal_mono hbd h
  rw [ENNReal.toReal_add ha hd, ENNReal.toReal_add hb hd] at hr
  exact (ENNReal.toReal_le_toReal ha hb).mp (le_of_add_le_add_right hr)

private lemma fp_prod_mono (f : ℝ → Phase → ℝ) {s t : ℝ} (hst : s ≤ t) :
    totalProd f 0 s ≤ totalProd f 0 t := by
  unfold totalProd
  apply lintegral_mono_set
  exact Icc_subset_Icc_right hst

private lemma fp_restrict {p a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : IsSolution 1 p 0 (Icc 0 b) f f₀) :
    IsSolution 1 p 0 (Icc 0 a) f f₀ := by
  have hsub : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc_right hab
  refine ⟨hf.meas, fun t ht => hf.nonneg t (hsub ht),
    fun t ht => hf.bounded t (hsub ht), hf.init, ?_⟩
  filter_upwards [hf.mild] with z hz
  exact fun t ht => hz t (hsub ht)

private lemma fp_prefix {C C₀ ε T p T' : ℝ} {U : ℝ → ℝ → State} {M : MixRef}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hs : FlowSetting C C₀ ε T p T' U M f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') :
    FlowSetting C C₀ ε T p t U M f f₀ y := by
  refine ⟨hs.mix, hs.ε_le, hs.hp, ⟨ht.1, ht.2.trans hs.hT'.2⟩,
    fp_restrict ht.1 ht.2 hs.sol, ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  refine ⟨hs.coord.base, fun s h => hs.coord.space s (hsub h), ?_, ?_⟩
  · filter_upwards [hs.coord.time] with x hx
    exact fun s h => hx s (hsub h)
  · exact hs.coord.cont.mono (fun q hq => ⟨hsub hq.1, hq.2⟩)

private noncomputable def fpD (f : ℝ → Phase → ℝ) (s x : ℝ) : ℝ≥0∞ :=
  entProd (fun v => f s (x, v))

private noncomputable def fpW (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas)

private noncomputable def fpZ (C₀ ε : ℝ) (M : MixRef) (y : ℝ → ℝ → ℝ)
    (s x : ℝ) : ℝ≥0∞ :=
  {x : ℝ | MixNear C₀ ε x (y s x)}.indicator
    (fun x => ENNReal.ofReal (M.z ε s x (y s x) ^ 2)) x

private noncomputable def fpI (C₀ ε : ℝ) (y : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ≥0∞ :=
  {x : ℝ | MixNear C₀ ε x (y s x)}.indicator (fun _ => (1 : ℝ≥0∞)) x

private noncomputable def fpF (C₀ ε : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (s x : ℝ) : ℝ≥0∞ :=
  {x : ℝ | |y s x| ≤ C₀ / ε}.indicator
    (fun x => ENNReal.ofReal
      (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)))) x

private noncomputable def fpInt (t : ℝ) (g : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 t, ∫⁻ x : ℝ, g s x

private def fpRegular (t : ℝ) (g : ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ s ∈ Icc 0 t, Measurable (g s)) ∧
    AEMeasurable (fun s => ∫⁻ x : ℝ, g s x) (volume.restrict (Icc 0 t))

private lemma fp_int_mul (t : ℝ) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (g : ℝ → ℝ → ℝ≥0∞) :
    fpInt t (fun s x => a * g s x) = a * fpInt t g := by
  unfold fpInt
  simp only [lintegral_const_mul' _ _ ha]

private lemma fp_int_add {t : ℝ} {g : ℝ → ℝ → ℝ≥0∞} (hg : fpRegular t g)
    (a : ℝ≥0∞) (ha : a ≠ ⊤) (k : ℝ → ℝ → ℝ≥0∞) :
    fpInt t (fun s x => a * g s x + k s x) = a * fpInt t g + fpInt t k := by
  have hm : AEMeasurable (fun s => a * ∫⁻ x : ℝ, g s x)
      (volume.restrict (Icc 0 t)) := aemeasurable_const.mul hg.2
  unfold fpInt
  rw [← lintegral_const_mul' _ _ ha, ← lintegral_add_left' hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hm' : Measurable (fun x => a * g s x) :=
    measurable_const.mul (hg.1 s hs)
  change (∫⁻ x : ℝ, a * g s x + k s x) =
    a * (∫⁻ x : ℝ, g s x) + ∫⁻ x : ℝ, k s x
  rw [lintegral_add_left hm', lintegral_const_mul' _ _ ha]

private lemma fp_box_bounds {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) :
    m ≤ S.θ ∧ |S.ρ| ≤ B ∧ |S.u| ≤ B ∧ |S.θ| ≤ B := by
  cases hS
  simp only [mem_Icc, abs_le] at *
  grind

private lemma fp_gas_meas {α : Type*} [MeasurableSpace α] {S : α → State}
    {v : α → Vec3} (hρ : Measurable (fun q => (S q).ρ))
    (hu : Measurable (fun q => (S q).u)) (hθ : Measurable (fun q => (S q).θ))
    (hv : Measurable v) : Measurable (fun q => (S q).gas (v q)) := by
  have h : Measurable (fun q : (ℝ × ℝ × ℝ) × Vec3 =>
      maxwellian q.1.1 (q.1.2.1 • e1) q.1.2.2 q.2) := by
    unfold maxwellian
    fun_prop
  exact h.comp ((hρ.prodMk (hu.prodMk hθ)).prodMk hv)

private lemma fp_rel_meas {α : Type*} [MeasurableSpace α] {g k : α → ℝ}
    (hg : Measurable g) (hk : Measurable k) :
    Measurable (fun q => relDensity (g q) (k q)) := by
  unfold relDensity
  fun_prop

private lemma fp_rel_slices {g k : Phase → ℝ} (hg : Measurable g) (hk : Measurable k) :
    relEnt g k = ∫⁻ x : ℝ, ∫⁻ v : Vec3,
      ENNReal.ofReal (relDensity (g (x, v)) (k (x, v))) := by
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (g z) (k z))) :=
    (fp_rel_meas hg hk).ennreal_ofReal
  unfold relEnt
  exact lintegral_prod _ hm.aemeasurable

private lemma fp_lint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {g : α → β → ℝ≥0∞}
    (h : Measurable (fun q : α × β => g q.1 q.2)) :
    Measurable (fun x => ∫⁻ z, g x z ∂μ) :=
  h.lintegral_prod_right

private lemma fp_regular_of_meas {t : ℝ} {g : ℝ → ℝ → ℝ≥0∞}
    (r : ℝ → ℝ) (hr : ∀ s ∈ Icc 0 t, r s = s)
    (hm : Measurable (fun q : ℝ × ℝ => g (r q.1) q.2)) :
    fpRegular t g := by
  constructor
  · intro s hs
    have h := hm.comp (show Measurable (fun x : ℝ => (s, x)) from
      measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def, hr s hs] using h
  · have h : Measurable (fun s => ∫⁻ x : ℝ, g (r s) x) := fp_lint hm
    apply h.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [hr s hs]

private lemma fp_eval_meas {α : Type*} [MeasurableSpace α]
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    {s x : α → ℝ} {v : α → Vec3} (hs : Measurable s) (hx : Measurable x)
    (hv : Measurable v) : Measurable (fun q => f (s q) (x q, v q)) :=
  hf.comp (hs.prodMk (hx.prodMk hv))

private lemma fp_diss_meas {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun q => dissipTerm (a q) (b q)) := by
  unfold dissipTerm
  repeat' first
    | apply Measurable.ite
    | (simp only [Set.setOf_and, Set.setOf_or]; measurability)
    | fun_prop
    | measurability

set_option maxHeartbeats 1000000 in
private lemma fp_D_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => fpD f q.1 q.2) := by
  unfold fpD entProd
  apply Measurable.mul measurable_const
  apply fp_lint
  apply fp_lint
  apply fp_lint
  apply Measurable.mul
  · fun_prop
  · apply fp_diss_meas
    · apply Measurable.mul
      · apply fp_eval_meas hf <;> fun_prop
      · apply fp_eval_meas hf <;> fun_prop
    · apply Measurable.mul
      · apply fp_eval_meas hf
        · fun_prop
        · fun_prop
        · unfold vPost
          fun_prop
      · apply fp_eval_meas hf
        · fun_prop
        · fun_prop
        · unfold wPost
          fun_prop

private lemma fp_vel_slices {p t : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hp : 6 < p) (ht : 0 ≤ t) (hf : IsSolution 1 p 0 (Icc 0 t) f f₀) :
    ∀ s ∈ Icc 0 t, ∀ᵐ x : ℝ, VelFin (fun v => f s (x, v)) := by
  obtain ⟨W, hW⟩ := hf.bounded t ⟨ht, le_rfl⟩
  intro s hs
  have hslice : ∀ᵐ x : ℝ, weightedSupENNVel p (fun v => f s (x, v)) ≤ ENNReal.ofReal W := by
    have h : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure Vec3),
        ENNReal.ofReal (ang z.2 ^ p * |f s z|) ≤ phaseNorm p (f s) :=
      SFlow.ae_le_phaseNorm p (f s)
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hx] with v hv
    exact hv.trans (hW s hs)
  filter_upwards [hslice] with x hx
  refine ⟨p, hp, W, ?_, fun v => hf.nonneg s hs (x, v), hx⟩
  exact fp_eval_meas hf.meas measurable_const measurable_const measurable_id

private lemma fp_weight_slices {C C₀ ε T t : ℝ} {M : MixRef}
    {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hM : IsMixRef C C₀ ε T M) (ht : t ≤ T)
    (hf : Measurable (Function.uncurry f))
    (hvel : ∀ s ∈ Icc 0 t, ∀ᵐ x : ℝ, VelFin (fun v => f s (x, v)))
    (hgas : ∀ s ∈ Icc 0 t, Measurable (M.gas y s)) :
    (∀ s ∈ Icc 0 t, (∫⁻ x : ℝ, fpW M y f s x) ≤
      ENNReal.ofReal (C * Real.exp C) * M.ent y f s) ∧
    ENNReal.ofReal (C * Real.exp C)⁻¹ * totalProd f 0 t ≤ mixProd M y f 0 t := by
  let B := C * Real.exp C
  have hc := hM.C_pos
  have hb : 0 < B := by dsimp [B]; positivity
  have hbi := inv_pos.mpr hb
  have hθ : ∀ s ∈ Icc 0 t, ∀ x, B⁻¹ ≤ M.θ s (y s x) := by
    intro s hs x
    exact (fp_box_bounds hbi (hM.box ⟨hs.1, hs.2.trans ht⟩ x (y s x))).1
  constructor
  · intro s hs
    have hfs : Measurable (f s) :=
      hf.comp (show Measurable (fun z : Phase => (s, z)) from
        measurable_const.prodMk measurable_id)
    calc
      _ ≤ relEnt (f s) (M.gas y s) := by
        rw [fp_rel_slices hfs (hgas s hs)]
        apply lintegral_mono_ae
        filter_upwards [hvel s hs] with x hx
        exact (integrable_velEnt hbi
          (hM.box ⟨hs.1, hs.2.trans ht⟩ x (y s x)) hx).2.2.le
      _ ≤ _ := by
        unfold relEnt MixRef.ent
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro z
        have hp := hM.θ_pos ⟨hs.1, hs.2.trans ht⟩ (y s z.1)
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (B * M.θ s (y s z.1)) := by
          have h' : 1 ≤ B * M.θ s (y s z.1) := by
            calc
              1 = B * B⁻¹ := (mul_inv_cancel₀ hb.ne').symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (hθ s hs z.1) hb.le
          simpa using ENNReal.ofReal_le_ofReal h'
        unfold MixRef.entDens
        change ENNReal.ofReal (relDensity (f s z) (M.gas y s z)) ≤ ENNReal.ofReal B *
          ENNReal.ofReal (M.θ s (y s z.1) * relDensity (f s z) (M.gas y s z))
        rw [ENNReal.ofReal_mul hp.le, ← mul_assoc, ← ENNReal.ofReal_mul hb.le]
        simpa only [one_mul] using mul_le_mul_right' h1
          (ENNReal.ofReal (relDensity (f s z) (M.gas y s z)))
  · unfold totalProd mixProd
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hθ s hs x)) _

set_option maxHeartbeats 2000000 in
private lemma fp_slices {C C₀ ε T p t : ℝ} {U : ℝ → ℝ → State} {M : MixRef}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hs : FlowSetting C C₀ ε T p t U M f f₀ y) :
    (∀ s ∈ Icc 0 t, ∀ᵐ x : ℝ, VelFin (fun v => f s (x, v))) ∧
    fpRegular t (fpD f) ∧ fpRegular t (fpW M y f) ∧
    fpRegular t (fpZ C₀ ε M y) ∧ fpRegular t (fpI C₀ ε y) ∧
    (∀ s ∈ Icc 0 t, MeasurableSet {x : ℝ | MixNear C₀ ε x (y s x)}) ∧
    (∀ s ∈ Icc 0 t, MeasurableSet {x : ℝ | |y s x| ≤ C₀ / ε}) ∧
    (∀ s ∈ Icc 0 t, (∫⁻ x : ℝ, fpW M y f s x) ≤
      ENNReal.ofReal (C * Real.exp C) * M.ent y f s) ∧
    ENNReal.ofReal (C * Real.exp C)⁻¹ * totalProd f 0 t ≤ mixProd M y f 0 t := by
  have hM := hs.mix.toIsMixRef
  have hvel := fp_vel_slices hs.hp hs.hT'.1 hs.sol
  let r := fun s : ℝ => max 0 (min t s)
  have hr : ∀ s ∈ Icc 0 t, r s = s := by
    intro s h
    simp only [r, min_eq_right h.2, max_eq_right h.1]
  have hrc : Continuous r := by unfold r; fun_prop
  have hrI : ∀ s, r s ∈ Icc 0 t := by
    intro s
    exact ⟨le_max_left _ _, max_le hs.hT'.1 (min_le_left _ _)⟩
  have hrT : ∀ s, r s ∈ Icc 0 (T / ε) :=
    fun s => ⟨(hrI s).1, (hrI s).2.trans hs.hT'.2⟩
  let Y := fun q : ℝ × ℝ => y (r q.1) q.2
  have hY : Continuous Y := by
    have hφ : Continuous (fun q : ℝ × ℝ => (r q.1, q.2)) :=
      (hrc.comp continuous_fst).prodMk continuous_snd
    exact continuousOn_univ.mp (hs.coord.cont.comp hφ.continuousOn
      (fun q _ => ⟨hrI q.1, mem_univ _⟩))
  have hP : Continuous (fun q : ℝ × ℝ => M.p (r q.1) (Y q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (r q.1, Y q)) (x := q) (hM.smooth_p _ (hrT q.1) (Y q)).continuousAt
      (((hrc.comp continuous_fst).prodMk hY).continuousAt)
  have hθ : Continuous (fun q : ℝ × ℝ => M.θ (r q.1) (Y q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (r q.1, Y q)) (x := q) (hM.smooth_θ (hrT q.1) (Y q)).continuousAt
      (((hrc.comp continuous_fst).prodMk hY).continuousAt)
  have hu : Continuous (fun q : ℝ × ℝ => M.u (r q.1) q.2) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (r q.1, q.2)) (x := q) (hM.smooth_u _ (hrT q.1) q.2).continuousAt
      (((hrc.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hρ : Measurable (fun q : ℝ × ℝ => M.ρ (r q.1) (Y q)) :=
    hP.measurable.div hθ.measurable
  have hG : Measurable (fun q : (ℝ × ℝ) × Vec3 =>
      (M.state (r q.1.1) q.1.2 (Y q.1)).gas q.2) := by
    exact fp_gas_meas
      (S := fun q : (ℝ × ℝ) × Vec3 => M.state (r q.1.1) q.1.2 (Y q.1))
      (hρ.comp measurable_fst) (hu.measurable.comp measurable_fst)
      (hθ.measurable.comp measurable_fst) measurable_snd
  have hgas : ∀ s ∈ Icc 0 t, Measurable (M.gas y s) := by
    intro s h
    have hg := hG.comp (show Measurable (fun z : Phase => ((s, z.1), z.2)) by fun_prop)
    have hg' : Measurable fun x : Phase => (M.state s x.1 (y s x.1)).gas x.2 := by
      simpa only [Function.comp_def, Y, hr s h] using hg
    exact hg'
  have hFm : Measurable (fun q : (ℝ × ℝ) × Vec3 => f (r q.1.1) (q.1.2, q.2)) := by
    exact fp_eval_meas hs.sol.meas
      (hrc.measurable.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd
  have hW : Measurable (fun q : ℝ × ℝ => fpW M y f (r q.1) q.2) := by
    have hrel := fp_rel_meas hFm hG
    have hi : StronglyMeasurable (fun q : ℝ × ℝ => ∫ v : Vec3,
        relDensity (f (r q.1) (q.2, v)) ((M.state (r q.1) q.2 (Y q)).gas v)) :=
      hrel.stronglyMeasurable.integral_prod_right
    exact hi.measurable.ennreal_ofReal
  have hnear : MeasurableSet {q : ℝ × ℝ | MixNear C₀ ε q.2 (Y q)} := by
    simp only [MixNear, Set.setOf_or, Set.setOf_and]
    exact (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).union
      (((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le hY.measurable measurable_const)).union
        ((measurableSet_lt measurable_snd measurable_const).inter
          (measurableSet_le measurable_const hY.measurable)))
  have hfar : MeasurableSet {q : ℝ × ℝ | |Y q| ≤ C₀ / ε} :=
    measurableSet_le hY.abs.measurable measurable_const
  have hZ : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (M.z ε (r q.1) q.2 (Y q) ^ 2)) := by
    have hyE : Measurable (fun q : ℝ × ℝ => M.yE (r q.1) q.2) := by
      have hcont : ∀ x : ℝ, Continuous (fun s => M.yE (r s) x) := by
        intro x
        have hct : ContinuousOn (fun s => M.yE s x) (Icc 0 (T / ε)) :=
          fun s h => (hs.mix.yE_t s h x).continuousWithinAt
        exact continuousOn_univ.mp (hct.comp hrc.continuousOn (fun s _ => hrT s))
      have hspace : ∀ s : ℝ, Continuous (fun x => M.yE (r s) x) :=
        fun s => continuous_iff_continuousAt.mpr
          (fun x => (hs.mix.yE_x _ (hrT s) x).continuousAt)
      exact measurable_uncurry_of_continuous_of_measurable (u := fun s x => M.yE (r s) x) hcont fun s => (hspace s).measurable
    unfold MixRef.z
    fun_prop
  have hD := (fp_D_meas hs.sol.meas).comp
    ((hrc.measurable.comp measurable_fst).prodMk
      (measurable_snd : Measurable (fun q : ℝ × ℝ => q.2)))
  refine ⟨hvel, fp_regular_of_meas r hr hD, fp_regular_of_meas r hr hW,
    fp_regular_of_meas r hr ?_, fp_regular_of_meas r hr ?_, ?_, ?_,
    fp_weight_slices hM hs.hT'.2 hs.sol.meas hvel hgas⟩
  · exact hZ.indicator hnear
  · exact (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ≥0∞))).indicator hnear
  · intro s h
    have hh := hnear.preimage (show Measurable (fun x : ℝ => (s, x)) from
      measurable_const.prodMk measurable_id)
    simpa only [Set.preimage_setOf_eq, Y, hr s h] using hh
  · intro s h
    have hh := hfar.preimage (show Measurable (fun x : ℝ => (s, x)) from
      measurable_const.prodMk measurable_id)
    simpa only [Set.preimage_setOf_eq, Y, hr s h] using hh

private lemma fp_point {C₀ ε δ A L F κ : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hδ : 0 ≤ δ)
    (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (s x : ℝ)
    (hfar : κ ≤ velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas →
      |mixB M s x (y s x) (fun v => f s (x, v))| ≤
        A * ε * velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas)
    (hnear : velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas < κ →
      (MixNear C₀ ε x (y s x) →
        ENNReal.ofReal (mixB M s x (y s x) (fun v => f s (x, v))) ≤
          ENNReal.ofReal δ * fpD f s x +
            ENNReal.ofReal (A * ε * velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas +
              (A * ε * M.z ε s x (y s x) ^ 2 + L * ε ^ 2))) ∧
      (¬ MixNear C₀ ε x (y s x) → mixB M s x (y s x) (fun v => f s (x, v)) = 0))
    (hflux :
      (|y s x| ≤ C₀ / ε → ENNReal.ofReal |mixFlux M s (y s x) (fun v => f s (x, v))| ≤
        ENNReal.ofReal δ * fpD f s x +
          ENNReal.ofReal (F * ε ^ 2 *
            (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))))) ∧
      (C₀ / ε ≤ |y s x| → mixFlux M s (y s x) (fun v => f s (x, v)) = 0)) :
    ENNReal.ofReal (mixRate M s x (y s x) (fun v => f s (x, v))) ≤
      ENNReal.ofReal (δ + δ) * fpD f s x +
        (ENNReal.ofReal (A * ε) * fpW M y f s x +
          (ENNReal.ofReal (A * ε) * fpZ C₀ ε M y s x +
            (ENNReal.ofReal (L * ε ^ 2) * fpI C₀ ε y s x +
              ENNReal.ofReal (F * ε ^ 2) * fpF C₀ ε y f s x))) := by
  have hae : 0 ≤ A * ε := mul_nonneg hA hε.le
  have hfe : 0 ≤ F * ε ^ 2 := by positivity
  have hf : ENNReal.ofReal (mixFlux M s (y s x) (fun v => f s (x, v))) ≤
      ENNReal.ofReal δ * fpD f s x + ENNReal.ofReal (F * ε ^ 2) * fpF C₀ ε y f s x := by
    by_cases hx : |y s x| ≤ C₀ / ε
    · have hb := hflux.1 hx
      rw [ENNReal.ofReal_mul hfe] at hb
      unfold fpF
      rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |y s x| ≤ C₀ / ε} from hx)]
      exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hb
    · rw [hflux.2 (le_of_not_ge hx), ENNReal.ofReal_zero]
      exact bot_le
  have hb : ENNReal.ofReal (mixB M s x (y s x) (fun v => f s (x, v))) ≤
      ENNReal.ofReal δ * fpD f s x +
        (ENNReal.ofReal (A * ε) * fpW M y f s x +
          (ENNReal.ofReal (A * ε) * fpZ C₀ ε M y s x +
            ENNReal.ofReal (L * ε ^ 2) * fpI C₀ ε y s x)) := by
    by_cases hk : κ ≤ velEnt (fun v => f s (x, v)) (M.state s x (y s x)).gas
    · have h := ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfar hk))
      rw [ENNReal.ofReal_mul hae] at h
      exact h.trans ((le_add_right le_rfl).trans (le_add_left le_rfl))
    · obtain ⟨hn, hz⟩ := hnear (lt_of_not_ge hk)
      by_cases hx : MixNear C₀ ε x (y s x)
      · have hmem : x ∈ {x : ℝ | MixNear C₀ ε x (y s x)} := hx
        unfold fpZ fpI fpW
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_one]
        refine (hn hx).trans (add_le_add le_rfl ?_)
        refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
        · rw [ENNReal.ofReal_mul hae]
        · refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
          rw [ENNReal.ofReal_mul hae]
      · rw [hz hx, ENNReal.ofReal_zero]
        exact bot_le
  unfold mixRate
  refine ENNReal.ofReal_add_le.trans ((add_le_add hf hb).trans ?_)
  rw [ENNReal.ofReal_add hδ hδ, add_mul]
  exact le_of_eq (by ac_rfl)

private lemma fp_area {C₀ ε T t N L : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (ht : t ≤ T / ε) (hN : 0 ≤ N) (hL : 0 ≤ L) (y : ℝ → ℝ → ℝ) (E : ℝ → ℝ)
    (hE : ∀ s ∈ Icc 0 t, 0 ≤ E s)
    (hm : ∀ s ∈ Icc 0 t, MeasurableSet {x : ℝ | MixNear C₀ ε x (y s x)})
    (hsub : ∀ s ∈ Icc 0 t, ∀ x, MixNear C₀ ε x (y s x) → |x| ≤ N * (1 / ε + E s)) :
    ENNReal.ofReal (L * ε ^ 2) * fpInt t (fpI C₀ ε y) ≤
      ENNReal.ofReal (L * (2 * N) * |T|) +
        ENNReal.ofReal (L * (2 * N) * ε) * ∫⁻ s in Icc 0 t, ENNReal.ofReal (E s) := by
  have hle : 0 ≤ L * ε ^ 2 := by positivity
  have hln : 0 ≤ L * (2 * N) := by positivity
  have hlnε : 0 ≤ L * (2 * N) * ε := by positivity
  unfold fpInt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ s in Icc 0 t, (ENNReal.ofReal (L * (2 * N) * ε) +
          ENNReal.ofReal (L * (2 * N) * ε) * ENNReal.ofReal (E s)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hes := hE s hs
      let R := N * (1 / ε + E s)
      have hR : 0 ≤ R := by dsimp [R]; positivity
      have hvol : (∫⁻ x : ℝ, fpI C₀ ε y s x) ≤ ENNReal.ofReal (2 * R) := by
        unfold fpI
        rw [lintegral_indicator (hm s hs), setLIntegral_const, one_mul]
        have hset : {x : ℝ | MixNear C₀ ε x (y s x)} ⊆ Icc (-R) R := by
          intro x hx
          exact abs_le.mp (hsub s hs x hx)
        refine (measure_mono hset).trans ?_
        rw [Real.volume_Icc]
        apply ENNReal.ofReal_le_ofReal
        linarith
      refine (mul_le_mul_left' hvol _).trans ?_
      rw [← ENNReal.ofReal_mul hle, ← ENNReal.ofReal_mul hlnε,
        ← ENNReal.ofReal_add hlnε (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      calc
        L * ε ^ 2 * (2 * R) =
            L * (2 * N) * ε + L * (2 * N) * ε ^ 2 * E s := by
              dsimp [R]
              field_simp
              <;> ring
        _ ≤ _ := by
          gcongr
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
        sub_zero, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add ?_ le_rfl
      rw [← ENNReal.ofReal_mul hlnε]
      apply ENNReal.ofReal_le_ofReal
      have hte := (le_div_iff₀ hε).mp ht
      calc
        L * (2 * N) * ε * t = L * (2 * N) * (t * ε) := by ring
        _ ≤ L * (2 * N) * |T| :=
          mul_le_mul_of_nonneg_left (hte.trans (le_abs_self _)) hln

set_option maxHeartbeats 1200000 in
private lemma fp_collect {A B Z L N F D ε T : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ Z) (hl : 0 ≤ L) (hn : 0 ≤ N)
    (hf : 0 ≤ F) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (W X I Y J P : ℝ≥0∞) (q : ℝ)
    (hw : W ≤ ENNReal.ofReal B * J)
    (hx : X ≤ ENNReal.ofReal Z * J)
    (hi : ENNReal.ofReal (L * ε ^ 2) * I ≤ ENNReal.ofReal (L * (2 * N) * |T|) +
      ENNReal.ofReal (L * (2 * N) * ε) * J)
    (hy : ENNReal.ofReal (ε ^ 2) * Y ≤ ENNReal.ofReal D +
      ENNReal.ofReal (D * ε) * J + ENNReal.ofReal (D * q ^ 2) +
      ENNReal.ofReal (D * (ε + q) ^ 2) * P) :
    let K := 1 + (A * B + A * Z + L * (2 * N) + F * D) + L * (2 * N) * |T|
    ENNReal.ofReal (A * ε) * W +
      (ENNReal.ofReal (A * ε) * X +
        (ENNReal.ofReal (L * ε ^ 2) * I + ENNReal.ofReal (F * ε ^ 2) * Y)) ≤
      ENNReal.ofReal K + ENNReal.ofReal (K * ε) * J +
        ENNReal.ofReal (K * q ^ 2) + ENNReal.ofReal (K * (ε + q) ^ 2) * P := by
  dsimp only
  let k := 1 + (A * B + A * Z + L * (2 * N) + F * D) + L * (2 * N) * |T|
  have h0 : L * (2 * N) * |T| + F * D ≤ k := by
    dsimp [k]
    linarith [mul_nonneg ha hb, mul_nonneg ha hz, mul_nonneg hl (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)]
  have h1 : A * B + A * Z + L * (2 * N) + F * D ≤ k := by
    dsimp [k]
    linarith [show 0 ≤ L * (2 * N) * |T| by positivity]
  have h2 : F * D ≤ k := by
    exact le_trans (le_add_of_nonneg_left (by positivity)) h0
  rw [ENNReal.ofReal_mul hf, mul_assoc (ENNReal.ofReal F)]
  refine (add_le_add (mul_le_mul_left' hw _)
    (add_le_add (mul_le_mul_left' hx _) (add_le_add hi (mul_le_mul_left' hy _)))).trans ?_
  calc
    _ = ENNReal.ofReal (L * (2 * N) * |T| + F * D) +
        ENNReal.ofReal ((A * B + A * Z + L * (2 * N) + F * D) * ε) * J +
        ENNReal.ofReal (F * D * q ^ 2) +
        ENNReal.ofReal (F * D * (ε + q) ^ 2) * P := by
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add]
      ring
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal k + ENNReal.ofReal (k * ε) * J +
        ENNReal.ofReal (k * q ^ 2) + ENNReal.ofReal (k * (ε + q) ^ 2) * P
      exact add_le_add
        (add_le_add
          (add_le_add (ENNReal.ofReal_le_ofReal h0)
            (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 he)) J))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 (sq_nonneg q))))
        (mul_le_mul_right'
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h2 (sq_nonneg (ε + q)))) P)

set_option maxHeartbeats 3000000 in
/-- (8.13): the inequality before Gronwall's lemma. `E` is a bound for `𝓔` on `[0, t]`. The production has a small factor `c > 0`. -/
theorem flow_gron (H : CitedInputs) {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ (p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → M.ent y f 0 < ⊤ → ∀ (E : ℝ → ℝ), MonotoneOn E (Icc 0 T') → (∀ s ∈ Icc 0 T', 0 ≤ E s) →
        ∀ t ∈ Icc 0 T', (∀ s ∈ Icc 0 t, M.ent y f s ≤ ENNReal.ofReal (E s)) →
          M.ent y f t + ENNReal.ofReal (2 * c) * totalProd f 0 t ≤ M.ent y f 0 + ENNReal.ofReal K +
            ENNReal.ofReal (K * ε) * (∫⁻ s in Icc 0 t, ENNReal.ofReal (E s)) +
            ENNReal.ofReal (K * (ε * E t / Real.log (1 / ε)) ^ 2) +
            ENNReal.ofReal (K * (ε + ε * E t / Real.log (1 / ε)) ^ 2) * totalProd f 0 t := by
  have hc : 0 < C := by linarith
  let B := C * Real.exp C
  have hb : 0 < B := by dsimp [B]; positivity
  have hb1 : 1 ≤ B := by
    have hex : 1 ≤ Real.exp C := Real.one_le_exp_iff.mpr hc.le
    exact one_le_mul_of_one_le_of_one_le hC hex
  let δ := B⁻¹ / 4
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := by
    have hbi : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
    exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  obtain ⟨κ, _, A, hA, eA, heA, hfar, hnear⟩ := mixB_le H hC C₀
  obtain ⟨L, hL, hL'⟩ := hnear δ hδ
  obtain ⟨eF, heF, F, hF, hF'⟩ := flow_flux H hC hδ
  obtain ⟨D, hD, eD, heD, hD'⟩ := flow_dense hC hC₀ T
  obtain ⟨N, hN, hN'⟩ := near_subset hC hC₀ T
  obtain ⟨Z, hZ, hZ'⟩ := disp_square hC hC₀ T
  have ha : 0 ≤ A := by linarith
  have hl : 0 ≤ L := by linarith
  have hff : 0 ≤ F := by linarith
  have hd : 0 ≤ D := by linarith
  have hn : 0 ≤ N := by linarith
  have hz : 0 ≤ Z := by linarith
  let K := 1 + (A * B + A * Z + L * (2 * N) + F * D) + L * (2 * N) * |T|
  have hK : 1 ≤ K := by
    dsimp [K]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  refine ⟨δ, hδ.1, K, hK, min eD (min eA eF),
    ⟨lt_min heD.1 (lt_min heA.1 heF.1), lt_of_le_of_lt (min_le_left _ _) heD.2⟩, ?_⟩
  intro ε hε p T' U M f f₀ y hs hfin E hmono hpos t ht hE
  have he := hε.1
  have heD' : ε ∈ Ioc 0 eD := ⟨he, hε.2.trans (min_le_left _ _)⟩
  have heAF := hε.2.trans (min_le_right _ _)
  have heA' : ε ∈ Ioc 0 eA := ⟨he, heAF.trans (min_le_left _ _)⟩
  have heF' : ε ∈ Ioc 0 eF := ⟨he, heAF.trans (min_le_right _ _)⟩
  have st := fp_prefix hs ht
  have hM := hs.mix.toIsMixRef
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hbound : ∀ r ∈ Icc 0 t, ∀ s ∈ Icc 0 r, M.ent y f s ≤ ENNReal.ofReal (E r) := by
    intro r hr s hsr
    have hs' : s ∈ Icc 0 t := ⟨hsr.1, hsr.2.trans hr.2⟩
    exact (hE s hs').trans (ENNReal.ofReal_le_ofReal (hmono (hsub hs') (hsub hr) hsr.2))
  obtain ⟨hvel, hregD, hregW, hregZ, hregI, hmI, hmF, hw, hprod⟩ := fp_slices st
  let G := fun s x =>
    ENNReal.ofReal (δ + δ) * fpD f s x +
      (ENNReal.ofReal (A * ε) * fpW M y f s x +
        (ENNReal.ofReal (A * ε) * fpZ C₀ ε M y s x +
          (ENNReal.ofReal (L * ε ^ 2) * fpI C₀ ε y s x +
            ENNReal.ofReal (F * ε ^ 2) * fpF C₀ ε y f s x)))
  have hG : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x : ℝ,
      ENNReal.ofReal (mixRate M s x (y s x) (fun v => f s (x, v))) ≤ G s x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hst
    filter_upwards [hvel s hst] with x hx
    have hst' : s ∈ Icc 0 (T / ε) := ⟨hst.1, hst.2.trans st.hT'.2⟩
    exact fp_point he ha hl hff hδ.1.le M y f s x
      (hfar ε heA' (T / ε) M hM s hst' x (y s x) _ hx).1
      (hL' ε heA' (T / ε) M hM s hst' x (y s x) _ hx)
      (hF' ε heF' C₀ T U M hs.mix s hst' (y s x) _ hx)
  have hbal := mixed_identity_le hM hs.hp hs.hT' hs.sol hs.coord hfin
    (s := 0) (t := t) le_rfl ht.1 ht.2 hG
  change M.ent y f t + mixProd M y f 0 t ≤ M.ent y f 0 + fpInt t G at hbal
  dsimp only [G] at hbal
  rw [fp_int_add hregD _ ENNReal.ofReal_ne_top,
    fp_int_add hregW _ ENNReal.ofReal_ne_top,
    fp_int_add hregZ _ ENNReal.ofReal_ne_top,
    fp_int_add hregI _ ENNReal.ofReal_ne_top,
    fp_int_mul _ _ ENNReal.ofReal_ne_top] at hbal
  let J := ∫⁻ s in Icc 0 t, ENNReal.ofReal (E s)
  have hw' : fpInt t (fpW M y f) ≤ ENNReal.ofReal B * J := by
    unfold fpInt
    dsimp only [J]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    exact (hw s hs').trans (mul_le_mul_left' (hE s hs') _)
  have hz' : fpInt t (fpZ C₀ ε M y) ≤ ENNReal.ofReal Z * J := by
    unfold fpInt
    dsimp only [J]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    have hss := fp_prefix st hs'
    have hsz := hZ' ε p s U M f f₀ y hss (E s) (hpos s (hsub hs'))
      (hbound s hs') s ⟨hs'.1, le_rfl⟩
    unfold fpZ
    rw [lintegral_indicator (hmI s hs'), ← ENNReal.ofReal_mul hz]
    exact hsz
  have hi := fp_area he hs.ε_le st.hT'.2 hn hl y E
    (fun s h => hpos s (hsub h)) hmI (by
      intro s hs' x hx
      exact hN' ε p s U M f f₀ y (fp_prefix st hs') (E s) (hpos s (hsub hs'))
        (hbound s hs') s ⟨hs'.1, le_rfl⟩ x hx)
  have hden := hD' ε heD' p t 0 M f f₀ y hM hs.hp st.hT' st.sol st.coord
    (E t) (hpos t ht) (hbound t ⟨ht.1, le_rfl⟩)
  have hFeq : fpInt t (fpF C₀ ε y f) =
      ∫⁻ s in Icc 0 t, ∫⁻ x in {x : ℝ | |y s x| ≤ C₀ / ε},
        ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))) := by
    unfold fpInt fpF
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    exact lintegral_indicator (hmF s hs') _
  rw [← hFeq] at hden
  have hentJ : (∫⁻ s in Icc 0 t, M.ent y f s) ≤ J := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
    exact hE s hs'
  let q := ε * E t / Real.log (1 / ε)
  have hden' : ENNReal.ofReal (ε ^ 2) * fpInt t (fpF C₀ ε y f) ≤
      ENNReal.ofReal D + ENNReal.ofReal (D * ε) * J +
        ENNReal.ofReal (D * q ^ 2) +
        ENNReal.ofReal (D * (ε + q) ^ 2) * totalProd f 0 t := by
    exact hden.trans (add_le_add
      (add_le_add (add_le_add le_rfl (mul_le_mul_left' hentJ _)) le_rfl) le_rfl)
  have hcollect := fp_collect ha hb.le hz hl hn hff hd he.le _ _ _ _ J (totalProd f 0 t) q
    hw' hz' hi hden'
  have hpfin : totalProd f 0 t ≠ ⊤ :=
    ne_of_lt (mixed_finite hM st.hp st.hT' st.sol st.coord hfin).2.2.1
  have hdtop : ENNReal.ofReal (δ + δ) * totalProd f 0 t ≠ ⊤ := by finiteness
  apply fp_cancel hdtop
  have hdeq : 2 * δ + (δ + δ) = B⁻¹ := by dsimp [δ]; ring
  calc
    _ = M.ent y f t + ENNReal.ofReal B⁻¹ * totalProd f 0 t := by
      rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), hdeq]
    _ ≤ M.ent y f t + mixProd M y f 0 t := add_le_add le_rfl hprod
    _ ≤ _ := by
      refine hbal.trans ?_
      refine (add_le_add le_rfl (add_le_add le_rfl hcollect)).trans ?_
      change M.ent y f 0 + (ENNReal.ofReal (δ + δ) * totalProd f 0 t +
        (ENNReal.ofReal K + ENNReal.ofReal (K * ε) * J +
          ENNReal.ofReal (K * q ^ 2) +
          ENNReal.ofReal (K * (ε + q) ^ 2) * totalProd f 0 t)) ≤ _
      exact le_of_eq (by dsimp only [J, q]; ac_rfl)

private lemma fp_small_eps {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (R : ℝ) (hR : 0 ≤ R) :
    ∃ e ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) e, ∀ b ∈ Icc (0 : ℝ) R,
      K * (b / Real.log (1 / ε)) ^ 2 ≤ K ∧
      K * (ε + b / Real.log (1 / ε)) ^ 2 ≤ c := by
  let d := min (1 : ℝ) (c / K)
  have hd : 0 < d := lt_min zero_lt_one (div_pos hc hK)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdk : d ≤ c / K := min_le_right _ _
  let r := 1 + 2 * R / d
  have hr : 0 < r := by dsimp [r]; positivity
  let e := min (d / 2) (Real.exp r)⁻¹
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨e, ⟨he, he1⟩, ?_⟩
  intro ε hε b hb
  have hεd : ε ≤ d / 2 := hε.2.trans (min_le_left _ _)
  have hεr : ε ≤ (Real.exp r)⁻¹ := hε.2.trans (min_le_right _ _)
  have hlog : r ≤ Real.log (1 / ε) := by
    rw [← Real.log_exp r]
    apply Real.log_le_log (Real.exp_pos r)
    rw [one_div]
    exact (le_inv_comm₀ (Real.exp_pos r) hε.1).mpr hεr
  have hlogp := hr.trans_le hlog
  have hq0 : 0 ≤ b / Real.log (1 / ε) := div_nonneg hb.1 hlogp.le
  have hq : b / Real.log (1 / ε) ≤ d / 2 := by
    apply (div_le_iff₀ hlogp).mpr
    have heq : d / 2 * r = d / 2 + R := by
      dsimp [r]
      field_simp
      <;> ring
    calc
      b ≤ d / 2 + R := by linarith [hb.2]
      _ = d / 2 * r := heq.symm
      _ ≤ d / 2 * Real.log (1 / ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hsum0 : 0 ≤ ε + b / Real.log (1 / ε) := add_nonneg hε.1.le hq0
  have hsum : ε + b / Real.log (1 / ε) ≤ d := by linarith
  constructor
  · have hq1 : b / Real.log (1 / ε) ≤ 1 := by linarith
    have hsq : (b / Real.log (1 / ε)) ^ 2 ≤ 1 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left hsq hK.le
  · have hsq : (ε + b / Real.log (1 / ε)) ^ 2 ≤ d := by
      nlinarith [mul_nonneg hsum0 (sub_nonneg.mpr (hsum.trans hd1))]
    calc
      _ ≤ K * d := mul_le_mul_of_nonneg_left hsq hK.le
      _ ≤ c := by
        rw [mul_comm]
        exact (le_div_iff₀ hK).mp hdk

private lemma fp_exp_integral {A K ε t : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (he : 0 < ε) (ht : 0 ≤ t) :
    ENNReal.ofReal (K * ε) *
        (∫⁻ s in Icc 0 t, ENNReal.ofReal (A * Real.exp (2 * K * ε * s))) =
      ENNReal.ofReal ((A * Real.exp (2 * K * ε * t) - A) / 2) := by
  let E := fun s : ℝ => A * Real.exp (2 * K * ε * s)
  have hcont : Continuous E := by unfold E; fun_prop
  have hder : ∀ s : ℝ, HasDerivAt E (2 * (K * ε) * E s) s := by
    intro s
    have h := (((hasDerivAt_id' s).const_mul (2 * K * ε)).exp).const_mul A
    unfold E
    convert h using 1 <;> ring
  have hint : IntervalIntegrable (fun s => 2 * (K * ε) * E s) volume 0 t :=
    (continuous_const.mul hcont).intervalIntegrable _ _
  have hi : (∫ s in (0 : ℝ)..t, 2 * (K * ε) * E s) = E t - E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc] at hi
  have hE0 : E 0 = A := by simp [E]
  rw [hE0] at hi
  have hnonneg : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ E s :=
    Eventually.of_forall (fun s => mul_nonneg hA (Real.exp_pos _).le)
  change ENNReal.ofReal (K * ε) * (∫⁻ s in Icc 0 t, ENNReal.ofReal (E s)) =
    ENNReal.ofReal ((E t - A) / 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc) hnonneg,
    ← ENNReal.ofReal_mul (mul_pos hK he).le]
  congr 1
  linarith

private lemma fp_absorb {c K q ε a b : ℝ} {X X₀ P J : ℝ≥0∞}
    (hc : 0 < c) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : a ≤ b)
    (h0 : X₀ + ENNReal.ofReal K + ENNReal.ofReal K ≤ ENNReal.ofReal (a / 2))
    (hJ : ENNReal.ofReal (K * ε) * J = ENNReal.ofReal ((b - a) / 2))
    (hq : K * q ^ 2 ≤ K) (hq' : K * (ε + q) ^ 2 ≤ c)
    (hp : P ≠ ⊤)
    (h : X + ENNReal.ofReal (2 * c) * P ≤ X₀ + ENNReal.ofReal K +
      ENNReal.ofReal (K * ε) * J + ENNReal.ofReal (K * q ^ 2) +
        ENNReal.ofReal (K * (ε + q) ^ 2) * P) :
    X + ENNReal.ofReal c * P ≤ ENNReal.ofReal (b / 2) := by
  have hcp : ENNReal.ofReal c * P ≠ ⊤ := by finiteness
  apply fp_cancel hcp
  calc
    _ = X + ENNReal.ofReal (2 * c) * P := by
      rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hc.le hc.le, two_mul]
    _ ≤ _ := h
    _ ≤ X₀ + ENNReal.ofReal K + ENNReal.ofReal (K * ε) * J +
        ENNReal.ofReal K + ENNReal.ofReal c * P :=
      add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hq))
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hq') P)
    _ = (X₀ + ENNReal.ofReal K + ENNReal.ofReal K) +
        ENNReal.ofReal ((b - a) / 2) + ENNReal.ofReal c * P := by
      rw [hJ]
      ac_rfl
    _ ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal ((b - a) / 2) +
        ENNReal.ofReal c * P := add_le_add (add_le_add h0 le_rfl) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by linarith : 0 ≤ (b - a) / 2)]
      congr 2
      ring

private lemma fp_continue {T : ℝ} (hT : 0 ≤ T) (X : ℝ → ℝ≥0∞) (E : ℝ → ℝ)
    (hmono : MonotoneOn E (Icc 0 T)) (hpos : 0 < E 0)
    (hinit : X 0 ≤ ENNReal.ofReal (E 0))
    (hjump : ∃ τ > (0 : ℝ), ∀ s t, 0 ≤ s → s ≤ t → t ≤ s + τ → t ≤ T →
      X t ≤ X s + ENNReal.ofReal (E 0 / 2))
    (himprove : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, X s ≤ ENNReal.ofReal (E s)) →
      X t ≤ ENNReal.ofReal (E t / 2)) :
    ∀ t ∈ Icc 0 T, X t ≤ ENNReal.ofReal (E t) := by
  obtain ⟨τ, hτ, hj⟩ := hjump
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ (n : ℝ) * τ → X t ≤ ENNReal.ofReal (E t) := by
    intro n
    induction n with
    | zero =>
      intro t ht h
      have ht0 : t = 0 := by simpa using le_antisymm (by simpa using h) ht.1
      subst t
      exact hinit
    | succ n ih =>
      intro t ht h
      let s := min t ((n : ℝ) * τ)
      have hs0 : 0 ≤ s := le_min ht.1 (by positivity)
      have hst : s ≤ t := min_le_left _ _
      have hsn : s ≤ (n : ℝ) * τ := min_le_right _ _
      have hs : s ∈ Icc 0 T := ⟨hs0, hst.trans ht.2⟩
      have hts : t ≤ s + τ := by
        dsimp [s]
        rw [← min_add_add_right]
        apply le_min
        · linarith
        · push_cast at h
          linarith
      have hb : ∀ r ∈ Icc 0 s, X r ≤ ENNReal.ofReal (E r) := by
        intro r hr
        exact ih r ⟨hr.1, hr.2.trans hs.2⟩ (hr.2.trans hsn)
      have he0 := hmono ⟨le_rfl, hT⟩ hs hs0
      have het := hmono hs ht hst
      refine (hj s t hs0 hst hts ht.2).trans ?_
      refine (add_le_add (himprove s hs hb) le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ E s / 2) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / τ)
  intro t ht
  exact hiter n t ht (ht.2.trans ((div_lt_iff₀ hτ).mp hn).le)

private lemma fp_remove_weight {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    {X P : ℝ≥0∞} (h : X + ENNReal.ofReal c * P ≤ ENNReal.ofReal (b / 2)) :
    X + P ≤ ENNReal.ofReal ((1 + c⁻¹) * b) := by
  have hx : X ≤ ENNReal.ofReal b :=
    (le_add_right le_rfl).trans (h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hp : ENNReal.ofReal c * P ≤ ENNReal.ofReal b :=
    (le_add_left le_rfl).trans (h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hp' := mul_le_mul_left' hp (ENNReal.ofReal c⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hc).le] at hp'
  refine (add_le_add hx hp').trans ?_
  rw [← ENNReal.ofReal_add hb (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

set_option maxHeartbeats 3000000 in
/-- (8.14): **the bound for the entropy and its production**, for `ε h ≤ K₀` and small `ε`. The number `h` is the entropy of the datum relative to
the flow in the units of the mean free path. Only the bound `ε₁` for `ε` depends on `K₀`, not the constant `K`. -/
theorem flow_apriori (H : CitedInputs) {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ K₀ : ℝ, ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₁,
      ∀ (p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ h ≥ (0 : ℝ), relEnt f₀ (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        ε * h ≤ K₀ → ∀ t ∈ Icc 0 T', M.ent y f t + totalProd f 0 t ≤ ENNReal.ofReal (K * (h + 1)) := by
  obtain ⟨c, hc, K, hK, e, he, hgr⟩ := flow_gron H hC hC₀ T
  obtain ⟨A, hA, hstart⟩ := disp_start hC hC₀ T
  have hk : 0 < K := by linarith
  have ha : 0 < A := by linarith
  let B := 2 * (A + 2 * K)
  let L := B * Real.exp (2 * K * |T|)
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let D := 1 + (1 + c⁻¹) * L
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨D, hD, ?_⟩
  intro K₀
  let R := L * (|K₀| + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨e', he', hsmall⟩ := fp_small_eps hc hk R hR
  refine ⟨min e e', ⟨lt_min he.1 he'.1, lt_of_le_of_lt (min_le_left _ _) he.2⟩, ?_⟩
  intro ε hε p T' U M f f₀ y hs h hh hinit hK₀
  have heps := hε.1
  have hεe : ε ∈ Ioc 0 e := ⟨heps, hε.2.trans (min_le_left _ _)⟩
  have hεe' : ε ∈ Ioc 0 e' := ⟨heps, hε.2.trans (min_le_right _ _)⟩
  have h0 := (hstart ε p T' U M f f₀ y hs h hh hinit).2
  have hfin : M.ent y f 0 < ⊤ := lt_of_le_of_lt h0 ENNReal.ofReal_lt_top
  have hpf := (mixed_finite hs.mix.toIsMixRef hs.hp hs.hT' hs.sol hs.coord hfin).2.2.1
  let a := B * (h + 1)
  let E := fun s : ℝ => a * Real.exp (2 * K * ε * s)
  have ha' : 0 < a := by dsimp [a]; positivity
  have hE0 : E 0 = a := by simp [E]
  have hEm : MonotoneOn E (Icc 0 T') := by
    intro s _ t _ hst
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by positivity))) ha'.le
  have hEp : ∀ s ∈ Icc 0 T', 0 ≤ E s := by
    intro s _
    exact mul_nonneg ha'.le (Real.exp_pos _).le
  have hEmax : ∀ t ∈ Icc 0 T', E t ≤ L * (h + 1) := by
    intro t ht
    have hte := (le_div_iff₀ heps).mp (ht.2.trans hs.hT'.2)
    have hex : 2 * K * ε * t ≤ 2 * K * |T| := by
      calc
        _ = 2 * K * (t * ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hte.trans (le_abs_self _)) (by positivity)
    calc
      E t ≤ a * Real.exp (2 * K * |T|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) ha'.le
      _ = L * (h + 1) := by dsimp [a, L]; ring
  have hscaled : ∀ t ∈ Icc 0 T', ε * E t ∈ Icc 0 R := by
    intro t ht
    refine ⟨mul_nonneg heps.le (hEp t ht), ?_⟩
    calc
      ε * E t ≤ ε * (L * (h + 1)) := mul_le_mul_of_nonneg_left (hEmax t ht) heps.le
      _ = L * (ε * h + ε) := by ring
      _ ≤ L * (|K₀| + 1) := mul_le_mul_of_nonneg_left
        (add_le_add (hK₀.trans (le_abs_self _)) hs.ε_le) hL.le
  have hbase : M.ent y f 0 + ENNReal.ofReal K + ENNReal.ofReal K ≤ ENNReal.ofReal (a / 2) := by
    refine (add_le_add (add_le_add h0 le_rfl) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hk.le,
      ← ENNReal.ofReal_add (by positivity) hk.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [a, B]
    nlinarith [mul_nonneg hk.le hh]
  have hfirst : M.ent y f 0 ≤ ENNReal.ofReal (E 0) := by
    rw [hE0]
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [a, B]
    nlinarith [mul_nonneg hk.le hh, mul_nonneg ha.le hh]
  have himprove : ∀ t ∈ Icc 0 T', (∀ s ∈ Icc 0 t, M.ent y f s ≤ ENNReal.ofReal (E s)) →
      M.ent y f t + ENNReal.ofReal c * totalProd f 0 t ≤ ENNReal.ofReal (E t / 2) := by
    intro t ht hb
    have hgt := hgr ε hεe p T' U M f f₀ y hs hfin E hEm hEp t ht hb
    have hpt : totalProd f 0 t ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (fp_prod_mono f ht.2) hpf)
    obtain ⟨hq, hq'⟩ := hsmall ε hεe' (ε * E t) (hscaled t ht)
    have hat : a ≤ E t := by
      rw [← hE0]
      exact hEm ⟨le_rfl, hs.hT'.1⟩ ht ht.1
    have hJ : ENNReal.ofReal (K * ε) *
        (∫⁻ s in Icc 0 t, ENNReal.ofReal (E s)) = ENNReal.ofReal ((E t - a) / 2) :=
      fp_exp_integral ha'.le hk heps ht.1
    exact fp_absorb hc hk.le ha'.le hat hbase hJ hq hq' hpt hgt
  have hE0p : 0 < E 0 := hE0.symm ▸ ha'
  have hj := mixed_no_jump hs.mix.toIsMixRef hs.hp hs.hT' hs.sol hs.coord hfin
    (show 0 < E 0 / 2 by positivity)
  have hall := fp_continue hs.hT'.1 (M.ent y f) E hEm hE0p hfirst hj
    (fun t ht hb => (le_add_right le_rfl).trans (himprove t ht hb))
  intro t ht
  have hb : ∀ s ∈ Icc 0 t, M.ent y f s ≤ ENNReal.ofReal (E s) :=
    fun s hs' => hall s ⟨hs'.1, hs'.2.trans ht.2⟩
  refine (fp_remove_weight hc (hEp t ht) (himprove t ht hb)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 + c⁻¹) * E t ≤ (1 + c⁻¹) * (L * (h + 1)) :=
      mul_le_mul_of_nonneg_left (hEmax t ht) (by positivity)
    _ ≤ D * (h + 1) := by
      dsimp [D]
      nlinarith

private lemma fp_flow_meas {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    0 ≤ T ∧ ∀ a : ℝ, Measurable (fun q : ℝ × Phase =>
      (U (max 0 (min T (a * q.1))) (a * q.2.1)).gas q.2.2) := by
  refine ⟨hU.T_pos.le, ?_⟩
  intro a
  let φ := fun q : ℝ × Phase => (max 0 (min T (a * q.1)), a * q.2.1)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hmap : MapsTo φ univ (Icc 0 T ×ˢ univ) := by
    intro q _
    exact ⟨⟨le_max_left _ _, max_le hU.T_pos.le (min_le_left _ _)⟩, mem_univ _⟩
  have hρ := continuousOn_univ.mp
    (hU.smooth_ρ.continuousOn.comp hφ.continuousOn hmap)
  have hu := continuousOn_univ.mp
    (hU.smooth_u.continuousOn.comp hφ.continuousOn hmap)
  have hθ := continuousOn_univ.mp
    (hU.smooth_θ.continuousOn.comp hφ.continuousOn hmap)
  exact fp_gas_meas (S := fun q : ℝ × Phase => U (φ q).1 (φ q).2)
    hρ.measurable hu.measurable hθ.measurable
    (measurable_snd.comp measurable_snd)

private lemma fp_flow_box {C C₀ ε T : ℝ} {U : ℝ → ℝ → State} {M : MixRef}
    (hm : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) :
    (scaleFlow ε U t x).InBox (C * Real.exp C)⁻¹ (C * Real.exp C) := by
  rw [← hm.flow t ht x]
  exact hm.toIsMixRef.box ht x _

private lemma fp_entBdd {C C₀ ε T p T' H₁ L₀ : ℝ} {U : ℝ → ℝ → State} {M : MixRef}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hU : IsSmoothFlow T L₀ U) (hs : FlowSetting C C₀ ε T p T' U M f f₀ y)
    (hent : ∀ t ∈ Icc 0 T', relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal H₁)
    (hprod : totalProd f 0 T' ≤ ENNReal.ofReal H₁) :
    EntBdd (C * Real.exp C)⁻¹ (C * Real.exp C) H₁ 0 T' f := by
  let S := fun t x : ℝ => U (max 0 (min T (ε * t))) (ε * x)
  have he := hs.mix.toIsMixRef.ε_pos
  have heq : ∀ t ∈ Icc 0 T', S t = scaleFlow ε U t := by
    intro t ht
    have hte : ε * t ≤ T := by
      rw [mul_comm]
      exact (le_div_iff₀ he).mp (ht.2.trans hs.hT'.2)
    have h0 : 0 ≤ ε * t := mul_nonneg he.le ht.1
    funext x
    simp only [S, scaleFlow, min_eq_right hte, max_eq_right h0]
  refine ⟨S, (fp_flow_meas hU).2 ε, ?_, ?_, hprod⟩
  · intro t ht x
    rw [heq t ht]
    exact fp_flow_box hs.mix ⟨ht.1, ht.2.trans hs.hT'.2⟩ x
  · intro t ht
    rw [heq t ht]
    exact hent t ht

set_option maxHeartbeats 1000000 in
/-- Steps 1 to 3 in Section 8.5: existence and the bound relative to the flow, in the units of the mean free path, for `ε h ≤ K₀` and small `ε`. -/
theorem flow_small (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ K ≥ (1 : ℝ), ∀ K₀ : ℝ, ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ p > (6 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ →
      (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ → ∀ h ≥ (0 : ℝ), relEnt f₀ (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        ε * h ≤ K₀ → ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 (T / ε)) f f₀ ∧
          ∀ t ∈ Icc 0 (T / ε), relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (K * (h + 1)) := by
  obtain ⟨C, hC, C₀, hC₀, hmix⟩ := exists_flowMix hU
  obtain ⟨A, hA, hap⟩ := flow_apriori H hC hC₀ T
  obtain ⟨B, hB, hflow⟩ := flow_ent_le hC hC₀ T
  have hc : 0 < C := by linarith
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  refine ⟨B * A, one_le_mul_of_one_le_of_one_le hB hA, ?_⟩
  intro K₀
  obtain ⟨e, he, he'⟩ := hap K₀
  refine ⟨e, he, ?_⟩
  intro ε hε p hp f₀ hm₀ h0 hn h hh hent hK₀
  have heps := hε.1
  have he1 := hε.2.trans he.2.le
  obtain ⟨M, hM⟩ := hmix ε ⟨heps, he1⟩
  have hT := (fp_flow_meas hU).1
  have hTe : 0 ≤ T / ε := div_nonneg hT heps.le
  let E := A * (h + 1)
  let H₁ := B * E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEH : E ≤ H₁ := by
    dsimp [H₁]
    exact le_mul_of_one_le_left hE hB
  have hall : ∀ T' ∈ Icc 0 (T / ε), ∀ f : ℝ → Phase → ℝ,
      IsSolution 1 p 0 (Icc 0 T') f f₀ →
      EntBdd (C * Real.exp C)⁻¹ (C * Real.exp C) H₁ 0 T' f ∧
        ∀ t ∈ Icc 0 T', relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal H₁ := by
    intro T' hT' f hf
    obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT'.1 hf
    have hs : FlowSetting C C₀ ε T p T' U M f f₀ y :=
      ⟨hM, he1, hp, hT', hf, hy⟩
    have hbound := he' ε hε p T' U M f f₀ y hs h hh hent hK₀
    have hmixed : ∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E := by
      intro t ht
      exact (le_add_right le_rfl).trans (hbound t ht)
    have hprod : totalProd f 0 T' ≤ ENNReal.ofReal H₁ := by
      exact (le_add_left le_rfl).trans
        ((hbound T' ⟨hT'.1, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal hEH))
    have hbnd := hflow ε p T' U M f f₀ y hs E hE hmixed
    exact ⟨fp_entBdd hU hs hbnd hprod, hbnd⟩
  obtain ⟨f, hf⟩ := exists_solution_of_entBdd H hp
    (show 0 < (C * Real.exp C)⁻¹ by positivity) hTe hm₀ h0 hn
    (B := C * Real.exp C) (H₁ := H₁)
    (fun T' hT' f hf => (hall T' hT' f hf).1)
  refine ⟨f, hf, ?_⟩
  intro t ht
  have hbt := (hall (T / ε) ⟨hTe, le_rfl⟩ f hf).2 t ht
  simpa only [H₁, E, mul_assoc] using hbt

private lemma fp_dist_box {m B : ℝ} (hm : 0 < m) {S S' : State}
    (hs : S.InBox m B) (hs' : S'.InBox m B) :
    stateDist S S' ≤ 6 * B := by
  obtain ⟨_, hρ, hu, hθ⟩ := fp_box_bounds hm hs
  obtain ⟨_, hρ', hu', hθ'⟩ := fp_box_bounds hm hs'
  have hab : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → |a - b| ≤ 2 * B := by
    intro a b ha hb
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  unfold stateDist
  linarith [hab _ _ hρ hρ', hab _ _ hu hu', hab _ _ hθ hθ']

set_option maxHeartbeats 1000000 in
private lemma fp_change_interval {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ A ≥ (1 : ℝ), ∀ (S S' : ℝ → State) (g : Phase → ℝ) (R : ℝ), 0 ≤ R →
      Measurable (fun z : Phase => (S z.1).gas z.2) →
      Measurable (fun z : Phase => (S' z.1).gas z.2) →
      (∀ x, (S x).InBox m B) → (∀ x, (S' x).InBox m B) →
      (∀ x, R < |x| → S x = S' x) → Measurable g → (∀ z, 0 ≤ g z) →
      relEnt g (fun z => (S' z.1).gas z.2) ≤
        ENNReal.ofReal A * (relEnt g (fun z => (S z.1).gas z.2) + ENNReal.ofReal R) := by
  obtain ⟨K, hK, hchange⟩ := change_reference hm hB
  let D := K * (6 * B) ^ 2
  let A := max K (2 * D)
  have hk : 0 ≤ K := by linarith
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hka : K ≤ A := le_max_left _ _
  have hda : 2 * D ≤ A := le_max_right _ _
  refine ⟨A, hK.trans hka, ?_⟩
  intro S S' g R hR hS hS' hb hb' heq hg hg0
  rw [fp_rel_slices hg hS', fp_rel_slices hg hS]
  let J := fun x : ℝ => ∫⁻ v : Vec3,
    ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))
  let err := (Icc (-R) R).indicator (fun _ : ℝ => ENNReal.ofReal D)
  have herr : Measurable err := measurable_const.indicator measurableSet_Icc
  have herrInt : (∫⁻ x : ℝ, err x) = ENNReal.ofReal (2 * D) * ENNReal.ofReal R := by
    unfold err
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ x : ℝ, err x + ENNReal.ofReal K * J x := by
      apply lintegral_mono
      intro x
      have hgm : Measurable (fun v : Vec3 => g (x, v)) :=
        hg.comp (show Measurable (fun v : Vec3 => (x, v)) from
          measurable_const.prodMk measurable_id)
      have hpt := (hchange (S x) (S' x) (fun v => g (x, v)) (hb x) (hb' x)
        hgm (fun v => hg0 (x, v))).1
      change _ ≤ err x + ENNReal.ofReal K * J x
      rw [add_comm (err x)]
      refine hpt.trans (add_le_add le_rfl ?_)
      by_cases hx : x ∈ Icc (-R) R
      · unfold err
        rw [Set.indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold stateDist; positivity)
            (fp_dist_box hm (hb x) (hb' x)) 2) hk
      · have hxr : R < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
        rw [heq x hxr]
        simp [stateDist]
    _ = ENNReal.ofReal (2 * D) * ENNReal.ofReal R +
        ENNReal.ofReal K * (∫⁻ x : ℝ, J x) := by
      rw [lintegral_add_left herr, herrInt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [mul_add, add_comm]
      exact add_le_add
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hka) _)
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hda) _)

private lemma fp_flow_slice_meas {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) {a t : ℝ} (ht : a * t ∈ Icc 0 T) :
    Measurable (fun z : Phase => (scaleFlow a U t z.1).gas z.2) := by
  have h := ((fp_flow_meas hU).2 a).comp
    (show Measurable (fun z : Phase => (t, z)) from measurable_const.prodMk measurable_id)
  simpa only [Function.comp_def, min_eq_right ht.2, max_eq_right ht.1, scaleFlow] using h

private lemma fp_wide_abs {a b x : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hx : a * b < |x|) :
    (a ≤ x ∧ a ≤ b⁻¹ * x) ∨ (x ≤ -a ∧ b⁻¹ * x ≤ -a) := by
  have hb0 : 0 < b := by linarith
  have hab : a ≤ a * b := le_mul_of_one_le_right ha.le hb
  rcases lt_abs.mp hx with h | h
  · left
    refine ⟨hab.trans h.le, ?_⟩
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hb0).mpr h.le
  · right
    refine ⟨by linarith, ?_⟩
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hb0).mpr
    linarith

private lemma fp_wide_time {T ℓ t : ℝ} (hℓ : 1 ≤ ℓ) (ht : t ∈ Icc 0 T) :
    ℓ⁻¹ * t ∈ Icc 0 T := by
  have hℓp : 0 < ℓ := by linarith
  have hi : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
  exact ⟨mul_nonneg (inv_pos.mpr hℓp).le ht.1,
    (mul_le_of_le_one_left ht.1 hi).trans ht.2⟩

private lemma fp_enlarge {A L ℓ : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hℓ : 0 ≤ ℓ)
    (X : ℝ≥0∞) :
    ENNReal.ofReal A * (X + ENNReal.ofReal (L * ℓ)) ≤
      ENNReal.ofReal (A * L) * (X + ENNReal.ofReal ℓ) := by
  have hl : 0 ≤ L := by linarith
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hl, mul_assoc, mul_add (ENNReal.ofReal L)]
  apply mul_le_mul_left'
  refine add_le_add ?_ le_rfl
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal L := by
    simpa using ENNReal.ofReal_le_ofReal hL
  simpa using mul_le_mul_right' h1 X

set_option maxHeartbeats 1000000 in
/-- Step 4 in Section 8.5: the flow `U` and the wide flow `U(t/ℓ, x/ℓ)`, `ℓ ≥ 1`, are equal to the same constant states outside of an interval of the
length `C ℓ`. So the entropies relative to them differ at most by `C ℓ`. (The wide flow is `U` itself in other units, and it exists up to the time
`ℓ T ≥ T`. The local existence theorem for the equations of Euler is not needed.) -/
theorem wide_flow {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ K ≥ (1 : ℝ), ∀ ℓ ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      relEnt g (flowGas (scaleFlow ℓ⁻¹ U) t) ≤ ENNReal.ofReal K * (relEnt g (flowGas U t) + ENNReal.ofReal ℓ) ∧
      relEnt g (flowGas U t) ≤ ENNReal.ofReal K * (relEnt g (flowGas (scaleFlow ℓ⁻¹ U) t) + ENNReal.ofReal ℓ) := by
  obtain ⟨C, hC, C₀, hC₀, hmix⟩ := exists_flowMix hU
  obtain ⟨M, hM⟩ := hmix 1 ⟨zero_lt_one, le_rfl⟩
  have hc : 0 < C := by linarith
  have hB : 1 ≤ C * Real.exp C :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp_iff.mpr hc.le)
  obtain ⟨A, hA, hchange⟩ := fp_change_interval
    (show 0 < (C * Real.exp C)⁻¹ by positivity) hB
  let L := max C₀ 1
  have hL : 1 ≤ L := le_max_right _ _
  have hLC : C₀ ≤ L := le_max_left _ _
  have hLp : 0 < L := by linarith
  have ha : 0 ≤ A := by linarith
  refine ⟨A * L, one_le_mul_of_one_le_of_one_le hA hL, ?_⟩
  intro ℓ hℓ t ht g hg hg0
  have hℓp : 0 < ℓ := by linarith
  have ht' := fp_wide_time hℓ ht
  have hbox : ∀ r ∈ Icc 0 T, ∀ x, (U r x).InBox (C * Real.exp C)⁻¹ (C * Real.exp C) := by
    intro r hr x
    have hr' : r ∈ Icc 0 (T / 1) := by simpa using hr
    simpa only [scaleFlow, one_mul] using fp_flow_box hM hr' x
  have hm : Measurable (fun z : Phase => (U t z.1).gas z.2) := by
    simpa only [scaleFlow, one_mul] using
      fp_flow_slice_meas hU (a := 1) (t := t) (by simpa using ht)
  have hm' := fp_flow_slice_meas hU ht'
  have hbox' : ∀ x, (scaleFlow ℓ⁻¹ U t x).InBox (C * Real.exp C)⁻¹ (C * Real.exp C) :=
    fun x => hbox _ ht' _
  have heq : ∀ x, L * ℓ < |x| → U t x = scaleFlow ℓ⁻¹ U t x := by
    intro x hx
    have htu : t ∈ Icc 0 (T / 1) := by simpa using ht
    have htu' : ℓ⁻¹ * t ∈ Icc 0 (T / 1) := by simpa using ht'
    rcases fp_wide_abs hLp hℓ hx with hright | hleft
    · obtain ⟨S, hS⟩ := hM.right
      have h1 := (hS t htu).1 x (by simpa using hLC.trans hright.1)
      have h2 := (hS _ htu').1 (ℓ⁻¹ * x) (by simpa using hLC.trans hright.2)
      simpa only [scaleFlow, one_mul] using h1.trans h2.symm
    · obtain ⟨S, hS⟩ := hM.left
      have h1 := (hS t htu).1 x (by rw [div_one]; linarith [hleft.1])
      have h2 := (hS _ htu').1 (ℓ⁻¹ * x) (by rw [div_one]; linarith [hleft.2])
      simpa only [scaleFlow, one_mul] using h1.trans h2.symm
  constructor
  · exact (hchange (U t) (scaleFlow ℓ⁻¹ U t) g (L * ℓ) (by positivity)
      hm hm' (hbox t ht) hbox' heq hg hg0).trans (fp_enlarge ha hL hℓp.le _)
  · exact (hchange (scaleFlow ℓ⁻¹ U t) (U t) g (L * ℓ) (by positivity)
      hm' hm hbox' (hbox t ht) (fun x hx => (heq x hx).symm) hg hg0).trans
        (fp_enlarge ha hL hℓp.le _)

private lemma fp_mfp_ref (a ε : ℝ) (U : ℝ → ℝ → State) (s : ℝ) :
    flowGas (scaleFlow (a * ε) U) s =
      mfpAt ε (flowGas (scaleFlow a U) (ε * s)) := by
  funext z
  simp only [flowGas, scaleFlow, mfpAt, mul_assoc]

private lemma fp_mfp_entropy {ε h : ℝ} (he : 0 < ε) (g k : Phase → ℝ)
    (hb : relEnt g k ≤ ENNReal.ofReal h) :
    relEnt (mfpAt ε g) (mfpAt ε k) ≤ ENNReal.ofReal (h / ε) := by
  have h := mul_le_mul_left' hb (ENNReal.ofReal ε⁻¹)
  rw [← relEnt_mfpAt he g k, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr he).le, inv_mul_cancel₀ he.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_pos.mpr he).le] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

private lemma fp_mfp_time {T t ε : ℝ} (he : 0 < ε) (ht : t ∈ Icc 0 T) :
    t / ε ∈ Icc 0 (T / ε) :=
  ⟨div_nonneg ht.1 he.le, div_le_div_of_nonneg_right ht.2 he.le⟩

private lemma fp_unique {T p ε : ℝ} (hT : 0 ≤ T) (hp : 6 < p) (he : 0 < ε)
    {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p 0 (Icc 0 T) f f₀) (hg : IsSolution ε p 0 (Icc 0 T) g f₀) :
    ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t := by
  intro t ht
  have hm := solution_unique hp (div_nonneg hT he.le)
    ((isSolution_mfp he).mp hg) ((isSolution_mfp he).mp hf)
    (t / ε) (fp_mfp_time he ht)
  rw [mfp_eq, mfp_eq, mul_div_cancel₀ t he.ne'] at hm
  exact (ae_eq_mfpAt he _ _).mp hm

private lemma fp_sol_slice {T p ε : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p 0 (Icc 0 T) f f₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measurable (f t) ∧ ∀ z, 0 ≤ f t z := by
  refine ⟨?_, hf.nonneg t ht⟩
  exact hf.meas.comp (show Measurable (fun z : Phase => (t, z)) from
    measurable_const.prodMk measurable_id)

set_option maxHeartbeats 1000000 in
private lemma fp_lift {T p ε a h K : ℝ} {U : ℝ → ℝ → State}
    (hT : 0 ≤ T) (he : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (f₀ : Phase → ℝ)
    (hent : relEnt f₀ (flowGas (scaleFlow a U) 0) ≤ ENNReal.ofReal h)
    (hsmall : relEnt (mfpAt ε f₀) (flowGas (scaleFlow (a * ε) U) 0) ≤ ENNReal.ofReal (h / ε) →
      ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 (T / (a * ε))) f (mfpAt ε f₀) ∧
        ∀ t ∈ Icc 0 (T / (a * ε)), relEnt (f t) (flowGas (scaleFlow (a * ε) U) t) ≤
          ENNReal.ofReal (K * (h / ε + 1))) :
    ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧
      ∀ t ∈ Icc 0 T, relEnt (f t) (flowGas (scaleFlow a U) t) ≤
        ENNReal.ofReal (K * (h + ε)) := by
  have hinit : relEnt (mfpAt ε f₀) (flowGas (scaleFlow (a * ε) U) 0) ≤ ENNReal.ofReal (h / ε) := by
    rw [fp_mfp_ref, mul_zero]
    exact fp_mfp_entropy he _ _ hent
  obtain ⟨g, hg, hb⟩ := hsmall hinit
  have hae : 0 < a * ε := mul_pos ha he
  have htime : T / ε ≤ T / (a * ε) :=
    div_le_div_of_nonneg_left hT hae (mul_le_of_le_one_left he.le ha1)
  have hg' := fp_restrict (div_nonneg hT he.le) htime hg
  obtain ⟨f, hfg⟩ := mfp_surjective he g
  rw [← hfg] at hg' hb
  refine ⟨f, (isSolution_mfp he).mpr hg', ?_⟩
  intro t ht
  have ht' := fp_mfp_time he ht
  have hbt := hb (t / ε) ⟨ht'.1, ht'.2.trans htime⟩
  rw [mfp_eq, fp_mfp_ref, mul_div_cancel₀ t he.ne'] at hbt
  rw [← relEnt_mfpAt he (f t) (flowGas (scaleFlow a U) t)]
  refine (mul_le_mul_left' hbt (ENNReal.ofReal ε)).trans ?_
  rw [← ENNReal.ofReal_mul he.le]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

private lemma fp_apply_small {T p ε a h K K₀ e : ℝ} {U : ℝ → ℝ → State}
    (hT : 0 ≤ T) (hp : 6 < p) (he : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (hae : a * ε ≤ e) (hh : 0 ≤ h) (hah : a * h ≤ K₀)
    (f₀ : Phase → ℝ) (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤)
    (hent : relEnt f₀ (flowGas (scaleFlow a U) 0) ≤ ENNReal.ofReal h)
    (hs : ∀ η ∈ Ioc (0 : ℝ) e, ∀ q > (6 : ℝ), ∀ g₀ : Phase → ℝ, Measurable g₀ →
      (∀ z, 0 ≤ g₀ z) → phaseNorm q g₀ < ⊤ → ∀ b ≥ (0 : ℝ),
      relEnt g₀ (flowGas (scaleFlow η U) 0) ≤ ENNReal.ofReal b →
      η * b ≤ K₀ → ∃ f : ℝ → Phase → ℝ, IsSolution 1 q 0 (Icc 0 (T / η)) f g₀ ∧
        ∀ t ∈ Icc 0 (T / η), relEnt (f t) (flowGas (scaleFlow η U) t) ≤
          ENNReal.ofReal (K * (b + 1))) :
    ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧
      ∀ t ∈ Icc 0 T, relEnt (f t) (flowGas (scaleFlow a U) t) ≤
        ENNReal.ofReal (K * (h + ε)) := by
  apply fp_lift hT he ha ha1 f₀ hent
  intro hinit
  have hn' : phaseNorm p (mfpAt ε f₀) < ⊤ := by
    rw [phaseNorm_mfpAt he]
    exact hn
  refine hs (a * ε) ⟨mul_pos ha he, hae⟩ p hp (mfpAt ε f₀) (measurable_mfpAt hm)
    (fun z => h0 _) hn' (h / ε) (div_nonneg hh he.le) hinit ?_
  calc
    a * ε * (h / ε) = a * h := by field_simp
    _ ≤ K₀ := hah

private lemma fp_large_scale {h ε e e' : ℝ}
    (hh : 0 ≤ h) (he : ε ∈ Ioc (0 : ℝ) 1)
    (he₀ : e ∈ Ioo (0 : ℝ) 1) (he₁ : e' ∈ Ioo (0 : ℝ) 1)
    (hlarge : ¬ (h ≤ 1 ∧ ε ≤ e)) :
    let L := e'⁻¹
    let ℓ := L * (h + 1)
    1 ≤ ℓ ∧ h ≤ ℓ ∧ ℓ⁻¹ * ε ≤ e' ∧ ℓ ≤ L * (1 + e⁻¹) * (h + ε) := by
  dsimp only
  have he' := he₁.1
  have he0 := he₀.1
  have hL : 1 ≤ e'⁻¹ := (one_le_inv₀ he').mpr he₁.2.le
  have hhl : h + 1 ≤ e'⁻¹ * (h + 1) :=
    le_mul_of_one_le_left (by positivity) hL
  have hℓ : 1 ≤ e'⁻¹ * (h + 1) := by linarith
  have hℓp : 0 < e'⁻¹ * (h + 1) := by linarith
  have hle : e ≤ h + ε := by
    by_cases h1 : h ≤ 1
    · have h2 : e < ε := lt_of_not_ge (fun h2 => hlarge ⟨h1, h2⟩)
      linarith
    · linarith [he.1, he₀.2]
  have hratio : 1 ≤ e⁻¹ * (h + ε) := by
    rw [inv_mul_eq_div]
    exact (one_le_div he0).mpr hle
  refine ⟨hℓ, by linarith, ?_, ?_⟩
  · rw [inv_mul_eq_div]
    apply (div_le_iff₀ hℓp).mpr
    rw [← mul_assoc, mul_inv_cancel₀ he'.ne', one_mul]
    linarith [he.2]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [he.1]

private lemma fp_wide_bound {A K ℓ h ε : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (he : 0 ≤ ε) (hhℓ : h ≤ ℓ) (heℓ : ε ≤ ℓ)
    {X Y : ℝ≥0∞}
    (hx : X ≤ ENNReal.ofReal A * (ENNReal.ofReal h + ENNReal.ofReal ℓ))
    (hy : Y ≤ ENNReal.ofReal (K * (2 * A * ℓ + ε))) :
    X ≤ ENNReal.ofReal (2 * A * ℓ) ∧
      ENNReal.ofReal A * (Y + ENNReal.ofReal ℓ) ≤
        ENNReal.ofReal (A * (K * (2 * A + 1) + 1) * ℓ) := by
  constructor
  · refine hx.trans ?_
    rw [← ENNReal.ofReal_add hh hℓ, ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left hhℓ hA]
  · refine (mul_le_mul_left' (add_le_add hy le_rfl) (ENNReal.ofReal A)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hℓ, ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      A * (K * (2 * A * ℓ + ε) + ℓ) ≤ A * (K * (2 * A * ℓ + ℓ) + ℓ) := by
        gcongr
      _ = _ := by ring

private lemma fp_wide_start {A ℓ h : ℝ} (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ)
    (hh : 0 ≤ h) (hhℓ : h ≤ ℓ) {X : ℝ≥0∞}
    (hx : X ≤ ENNReal.ofReal A * (ENNReal.ofReal h + ENNReal.ofReal ℓ)) :
    X ≤ ENNReal.ofReal (2 * A * ℓ) := by
  refine hx.trans ?_
  rw [← ENNReal.ofReal_add hh hℓ, ← ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hhℓ hA]

set_option maxHeartbeats 2000000 in
/-- **Proposition 8.1.** For all `ε ≤ 1` and all data with a finite norm and a finite entropy there is exactly one solution, and
`H(f(t) | M^E(t)) ≤ C (H(f₀ | M^E(0)) + ε)`. The constant depends only on the flow. The flow may be compressed, and its entropy need not be
constant. -/
theorem flow_first_pass (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C : ℝ, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g f₀ → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t) ∧
          ∀ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) ≤
            ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := by
  obtain ⟨K, hK, hsmall⟩ := flow_small H hU
  obtain ⟨A, hA, hwide⟩ := wide_flow hU
  obtain ⟨e, he, hs⟩ := hsmall 1
  obtain ⟨e', he', hs'⟩ := hsmall (2 * A)
  have hT := (fp_flow_meas hU).1
  have hk : 0 ≤ K := by linarith
  have ha : 0 ≤ A := by linarith
  let D := A * (K * (2 * A + 1) + 1)
  let B := e'⁻¹ * (1 + e⁻¹)
  let C := max K (D * B)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCK : K ≤ C := le_max_left _ _
  have hCB : D * B ≤ C := le_max_right _ _
  have hC : 0 ≤ C := hk.trans hCK
  refine ⟨C, ?_⟩
  intro p hp ε hε f₀ hm h0 hn hfin
  let h := (relEnt f₀ (flowGas U 0)).toReal
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal h = relEnt f₀ (flowGas U 0) :=
    ENNReal.ofReal_toReal hfin.ne
  have heps := hε.1
  have hgoal : ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) =
      ENNReal.ofReal (C * (h + ε)) := by
    rw [← heq, ← ENNReal.ofReal_add hh heps.le, ← ENNReal.ofReal_mul hC]
  by_cases hgood : h ≤ 1 ∧ ε ≤ e
  · have hini : relEnt f₀ (flowGas (scaleFlow 1 U) 0) ≤ ENNReal.ofReal h := by
      have hu : scaleFlow 1 U = U := by
        funext t x
        simp [scaleFlow]
      rw [hu, heq]
    obtain ⟨f, hf, hb⟩ := fp_apply_small hT hp heps zero_lt_one le_rfl
      (by simpa using hgood.2 : 1 * ε ≤ e) hh (by simpa using hgood.1 : 1 * h ≤ 1)
      f₀ hm h0 hn hini hs
    refine ⟨f, hf, fun g hg => fp_unique hT hp heps hf hg, ?_⟩
    intro t ht
    rw [hgoal]
    have hu : scaleFlow 1 U = U := by
      funext r x
      simp [scaleFlow]
    rw [hu] at hb
    exact (hb t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCK (by positivity)))
  · let ℓ := e'⁻¹ * (h + 1)
    have hscale := fp_large_scale hh hε he he' hgood
    obtain ⟨hℓ, hhℓ, hεℓ, hℓB⟩ := hscale
    have hl : 1 ≤ ℓ := hℓ
    have hlp : 0 < ℓ := by linarith
    have hhl : h ≤ ℓ := hhℓ
    have hel : ε ≤ ℓ := hε.2.trans hl
    have hlB : ℓ ≤ B * (h + ε) := hℓB
    have hli : 0 < ℓ⁻¹ := inv_pos.mpr hlp
    have hli1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
    have hwi := (hwide ℓ hl 0 ⟨le_rfl, hT⟩ f₀ hm h0).1
    rw [← heq] at hwi
    have hstart := fp_wide_start ha hlp.le hh hhl hwi
    have hscaled : ℓ⁻¹ * (2 * A * ℓ) ≤ 2 * A := by
      rw [mul_left_comm, inv_mul_cancel₀ hlp.ne', mul_one]
    obtain ⟨f, hf, hb⟩ := fp_apply_small hT hp heps hli hli1
      (show ℓ⁻¹ * ε ≤ e' from hεℓ) (by positivity : 0 ≤ 2 * A * ℓ)
      hscaled f₀ hm h0 hn hstart hs'
    refine ⟨f, hf, fun g hg => fp_unique hT hp heps hf hg, ?_⟩
    intro t ht
    obtain ⟨hmt, h0t⟩ := fp_sol_slice hf ht
    have hback := (hwide ℓ hl t ht (f t) hmt h0t).2
    have hwide' := (fp_wide_bound ha hk hlp.le hh heps.le hhl hel hwi (hb t ht)).2
    rw [hgoal]
    refine hback.trans (hwide'.trans (ENNReal.ofReal_le_ofReal ?_))
    change D * ℓ ≤ C * (h + ε)
    calc
      D * ℓ ≤ D * (B * (h + ε)) := mul_le_mul_of_nonneg_left hlB hD
      _ = D * B * (h + ε) := (mul_assoc _ _ _).symm
      _ ≤ C * (h + ε) := mul_le_mul_of_nonneg_right hCB (by positivity)

end GasFollowsEuler
