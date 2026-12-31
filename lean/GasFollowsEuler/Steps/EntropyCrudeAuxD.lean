-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCrudeAuxC

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the flux through the cut-off, and the limit of large cut-offs
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

lemma lint_ang {q K : ℝ} (hq : 3 < q) (hK : 0 ≤ K) :
    (∫⁻ v : Vec3, ENNReal.ofReal (K * ang v ^ (-q))) = ENNReal.ofReal (K * angInt q) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_ang_rpow_neg hq).const_mul K)
    (Eventually.of_forall fun v => mul_nonneg hK (ang_rpow_pos _ v).le), integral_const_mul]
  rfl

/-- The flux of the entropy: small velocities and large velocities. -/
lemma flux_vel {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelAdm p W g →
      (∀ V ≥ (1 : ℝ), (∫⁻ v, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (S.gas v))) ≤
        ENNReal.ofReal V * ent0 g S.gas + ENNReal.ofReal (K * V ^ (-((p - 6) / 2)))) ∧
      (∫⁻ v, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (S.gas v))) ≤ ENNReal.ofReal K ∧
      ent0 g S.gas ≤ ENNReal.ofReal K := by
  obtain ⟨K₁, hK₁, h₁⟩ := rel_upper hm hB hp hW
  obtain ⟨K₂, hK₂, h₂⟩ := rel_integrable hm hB hp hW
  have hJ := angInt_nonneg (p / 2)
  have hK1J : 0 ≤ K₁ * angInt (p / 2) := by positivity
  have key : ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ V ≥ (1 : ℝ),
      (∫⁻ v, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (S.gas v))) ≤
        ENNReal.ofReal V * ent0 g S.gas + ENNReal.ofReal (K₁ * angInt (p / 2) * V ^ (-((p - 6) / 2))) := by
    intro S hS g hg V hV
    have hV0 : 0 < V := by linarith
    have hVp : 0 < V ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos hV0 _
    have hpt : ∀ᵐ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (S.gas v)) ≤
        ENNReal.ofReal V * ENNReal.ofReal (relDensity (g v) (S.gas v)) +
          ENNReal.ofReal (K₁ * V ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) := by
      filter_upwards [h₁ S hS g hg] with v hv
      rcases le_or_gt |v 0| V with h0 | h0
      · refine le_add_right ?_
        gcongr
      · refine le_add_left ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hang : V ≤ ang v := h0.le.trans (abs_v0_le v)
        have hr0 := relDensity_nonneg' (hg.nonneg v) (gas_pos hm hS v)
        calc |v 0| * relDensity (g v) (S.gas v) ≤ ang v * (K₁ * ang v ^ (-(p - 2))) :=
              mul_le_mul (abs_v0_le v) hv hr0 (ang_pos v).le
          _ = K₁ * ang v ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2)) := by
              rw [mul_assoc, ← Real.rpow_add (ang_pos v), mul_left_comm, ang_mul_rpow]; congr 2; ring
          _ ≤ _ := by
              have h3 : ang v ^ (-((p - 6) / 2)) ≤ V ^ (-((p - 6) / 2)) :=
                Real.rpow_le_rpow_of_nonpos hV0 hang (by linarith)
              have := ang_rpow_pos (-(p / 2)) v
              gcongr
    refine (lintegral_mono_ae hpt).trans ?_
    have hm1 : Measurable fun v : Vec3 => ENNReal.ofReal (K₁ * V ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) :=
      ENNReal.measurable_ofReal.comp ((ang_meas.pow_const _).const_mul _)
    rw [lintegral_add_right _ hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_ang (by linarith) (by positivity)]
    refine le_of_eq ?_
    unfold ent0
    congr 2; ring
  refine ⟨K₁ * angInt (p / 2) + K₂, by linarith, fun S hS g hg => ?_⟩
  obtain ⟨-, h4, h5, h6⟩ := h₂ S hS g hg
  refine ⟨fun V hV => (key S hS g hg V hV).trans ?_, ?_, ?_⟩
  · have hVp : 0 < V ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos (by linarith) _
    gcongr
    linarith
  · refine (key S hS g hg 1 le_rfl).trans ?_
    rw [h6, Real.one_rpow, mul_one, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add h4 hK1J]
    apply ENNReal.ofReal_le_ofReal; linarith
  · rw [h6]; apply ENNReal.ofReal_le_ofReal; linarith

/-- The flux of the entropy through the region where the cut-off function varies. -/
lemma flux_space (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {χ : ℝ → ℝ} {Cχ L : ℝ}
    (hL : 1 ≤ L) (hCχ : 1 ≤ Cχ) (hχm : Measurable (deriv χ))
    (hd1 : ∀ x, |deriv χ x| ≤ Cχ / L) (hd2 : ∀ x, x ∉ Icc (-(2 * L)) (2 * L) → deriv χ x = 0)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ᵐ x : ℝ, (∫⁻ v : Vec3, ENNReal.ofReal |v 0| *
      ENNReal.ofReal (relDensity (f t (x, v)) (F.gas t (y t x) v))) ≤
        a * ent0 (fun v => f t (x, v)) (F.gas t (y t x)) + ENNReal.ofReal b) :
    (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f t z)) ≤
      ENNReal.ofReal (Cχ / L) * a * weightedEnt F y f t + ENNReal.ofReal (4 * Cχ * hi c * b) := by
  have hL0 : 0 < L := by linarith
  have hhi := one_le_hi h.good
  set J : Set ℝ := Icc (-(2 * L)) (2 * L) with hJ
  have hw : Measurable fun x => ENNReal.ofReal |deriv χ x| := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hχm)
  have hk : Measurable fun v : Vec3 => ENNReal.ofReal |v 0| := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp v0_meas)
  have h1 : (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f t z)) ≤
      ∫⁻ z : Phase, ENNReal.ofReal |deriv χ z.1| * (ENNReal.ofReal |z.2 0| * ENNReal.ofReal (wEnt F y f t z)) := by
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := wEnt_nonneg h ht z
    calc z.2 0 * deriv χ z.1 * wEnt F y f t z ≤ |z.2 0 * deriv χ z.1| * wEnt F y f t z := by
          gcongr; exact le_abs_self _
      _ = _ := by rw [abs_mul]; ring
  refine h1.trans ?_
  rw [wEnt_lint h ht hw hk]
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |deriv χ x| * (ENNReal.ofReal (F.θ t (y t x)) *
      ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (f t (x, v)) (F.gas t (y t x) v))) ≤
      ENNReal.ofReal (Cχ / L) * a * (1 * (ENNReal.ofReal (F.θ t (y t x)) *
        ent0 (fun v => f t (x, v)) (F.gas t (y t x)))) +
        J.indicator (fun _ => ENNReal.ofReal (Cχ / L * hi c * b)) x := by
    filter_upwards [hab] with x hx
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ]
      have hθ : F.θ t (y t x) ≤ hi c := (h.ref.box_θ t ht _).2.trans (le_max_left _ _)
      calc _ ≤ ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (F.θ t (y t x)) *
            (a * ent0 (fun v => f t (x, v)) (F.gas t (y t x)) + ENNReal.ofReal b)) := by
            gcongr
            exact hd1 x
        _ = ENNReal.ofReal (Cχ / L) * a * (1 * (ENNReal.ofReal (F.θ t (y t x)) *
              ent0 (fun v => f t (x, v)) (F.gas t (y t x)))) +
              ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (F.θ t (y t x)) * ENNReal.ofReal b) := by ring
        _ ≤ _ := by
            gcongr
            rw [mul_assoc, ENNReal.ofReal_mul (p := Cχ / L) (by positivity), ENNReal.ofReal_mul (p := hi c) (by linarith)]
            gcongr
    · rw [hd2 x hxJ]; simp
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha),
    ← entW_eq h ht (w := fun _ => 1) measurable_const, lintegral_indicator_const measurableSet_Icc]
  refine add_le_add (mul_le_mul' le_rfl (entW_le _ (fun _ => le_rfl) t)) (le_of_eq ?_)
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- The slope of the reference, integrated over space. -/
lemma A_space (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {w : ℝ → ℝ≥0∞} (hwm : Measurable w)
    (hw : ∀ x, w x ≤ 1) :
    (∫⁻ x, w x * ENNReal.ofReal (A t (y t x))) ≤
      ENNReal.ofReal (4 / lo c * c.Cl 1) + ENNReal.ofReal (c.C * (4 / lo c * (lo c)⁻¹)) * entW F y f w t := by
  have hlo := lo_pos h.good
  have hC := h.good.one_le_C
  have ht1 : 1 ≤ t := h.ht₀.trans ht.1
  have hm : Measurable fun y' => ENNReal.ofReal (A t y') :=
    ENNReal.measurable_ofReal.comp (h.ref.A_meas.comp (measurable_const.prodMk measurable_id))
  have hK : ∀ y', ENNReal.ofReal (A t y') ≤ ENNReal.ofReal c.C := fun y' => by
    apply ENNReal.ofReal_le_ofReal
    exact (h.ref.A_le t ht y').trans (div_le_self (by linarith) ht1)
  refine (slope_int h ht hm ENNReal.ofReal_ne_top hK hwm hw).trans ?_
  have h1 := h.ref.A_int t ht 1 le_rfl
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h1
  have e1 : ENNReal.ofReal (4 / lo c * c.Cl 1) = ENNReal.ofReal (4 / lo c) * ENNReal.ofReal (c.Cl 1) :=
    ENNReal.ofReal_mul (by positivity)
  have e2 : ENNReal.ofReal (c.C * (4 / lo c * (lo c)⁻¹)) = ENNReal.ofReal c.C * ENNReal.ofReal (4 / lo c * (lo c)⁻¹) :=
    ENNReal.ofReal_mul (by linarith)
  rw [e1, e2, mul_assoc]
  gcongr

/-- A cut-off function of width `L`. -/
structure IsCut (Cχ L : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  comp : HasCompactSupport χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  eq_one : ∀ x ∈ Icc (-L) L, χ x = 1
  eq_zero : ∀ x, x ∉ Icc (-(2 * L)) (2 * L) → χ x = 0
  deriv_le : ∀ x, |deriv χ x| ≤ Cχ / L
  deriv_zero : ∀ x, x ∉ Icc (-(2 * L)) (2 * L) → deriv χ x = 0

lemma exists_cut : ∃ Cχ ≥ (1 : ℝ), ∀ L ≥ (1 : ℝ), ∃ χ : ℝ → ℝ, IsCut Cχ L χ := by
  obtain ⟨Cχ, hC, h⟩ := exists_cutoff
  refine ⟨Cχ, hC, fun L hL => ?_⟩
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h L hL
  exact ⟨χ, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The weight that belongs to a cut-off function. -/
noncomputable def wt (χ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (χ x)

lemma wt_meas {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) : Measurable (wt χ) :=
  ENNReal.measurable_ofReal.comp hχ.smooth.continuous.measurable

lemma wt_le {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) (x : ℝ) : wt χ x ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ.le_one x)

/-- With a cut-off function the entropy is finite. -/
lemma entW_fin (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) :
    ∃ K : ℝ, ∀ t ∈ Icc t₀ T, entW F y f (wt χ) t ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hK1⟩ := flux_vel (lo_pos h.good) (one_le_hi h.good) h.hp h.hW
  have hhi := one_le_hi h.good
  refine ⟨hi c * K * (4 * L), fun t ht => ?_⟩
  rw [entW_eq h ht (wt_meas hχ)]
  have hpt : ∀ᵐ x : ℝ, wt χ x * (ENNReal.ofReal (F.θ t (y t x)) * ent0 (fun v => f t (x, v)) (F.gas t (y t x))) ≤
      (Icc (-(2 * L)) (2 * L)).indicator (fun _ => ENNReal.ofReal (hi c * K)) x := by
    filter_upwards [slice_adm h ht] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ, ENNReal.ofReal_mul (by linarith)]
      calc _ ≤ 1 * (ENNReal.ofReal (hi c) * ENNReal.ofReal K) := by
            gcongr
            · exact wt_le hχ x
            · exact (h.ref.box_θ t ht _).2.trans (le_max_left _ _)
            · exact (hK1 _ (state_inBox h.ref h.good ht _) _ hx).2.2
        _ = _ := one_mul _
    · rw [show wt χ x = 0 by unfold wt; rw [hχ.eq_zero x hxJ]; simp]; simp
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

/-- The integral with the cut-off function as a real number. -/
lemma entW_real (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ)
    {t : ℝ} (ht : t ∈ Icc t₀ T) : Integrable (fun z : Phase => χ z.1 * wEnt F y f t z) ∧
      0 ≤ (∫ z : Phase, χ z.1 * wEnt F y f t z) ∧
      ENNReal.ofReal (∫ z : Phase, χ z.1 * wEnt F y f t z) = entW F y f (wt χ) t := by
  have hnn : ∀ z : Phase, 0 ≤ χ z.1 * wEnt F y f t z := fun z => mul_nonneg (hχ.nonneg _) (wEnt_nonneg h ht z)
  have heq : (∫⁻ z : Phase, ENNReal.ofReal (χ z.1 * wEnt F y f t z)) = entW F y f (wt χ) t :=
    lintegral_congr fun z => ENNReal.ofReal_mul (hχ.nonneg _)
  have hi : Integrable (fun z : Phase => χ z.1 * wEnt F y f t z) := by
    refine ⟨((hχ.smooth.continuous.measurable.comp measurable_fst).mul (wEnt_meas h ht)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), heq]
    obtain ⟨K, hK⟩ := entW_fin h hχ
    exact (hK t ht).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hi, integral_nonneg hnn, by rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn), heq]⟩

/-! ### The limit of large cut-offs -/

lemma lint_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : ℕ → Set α} (hS : Monotone S)
    (hU : (⋃ n, S n) = univ) (g : α → ℝ≥0∞) :
    Tendsto (fun n => ∫⁻ x in S n, g x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
  have h1 : (∫⁻ x, g x ∂μ) = ⨆ n, ∫⁻ x in S n, g x ∂μ := by
    rw [← setLIntegral_iUnion_of_directed g hS.directed_le, hU, setLIntegral_univ]
  rw [h1]
  exact tendsto_atTop_iSup fun n k hnk => lintegral_mono_set (hS hnk)

lemma box_mono : Monotone fun n : ℕ => Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  intro n k hnk
  have : (n : ℝ) ≤ k := by exact_mod_cast hnk
  exact Icc_subset_Icc (by linarith) (by linarith)

lemma box_union : (⋃ n : ℕ, Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have := abs_le.mp hn
  exact ⟨n, by linarith [this.1], by linarith [this.2]⟩

/-- An inequality with cut-off functions gives the inequality on the whole line. -/
lemma cut_limit {g : Phase → ℝ≥0∞} {D : ℝ × ℝ → ℝ≥0∞} (hD : Measurable D) {a R : ℝ≥0∞} (ha : a ≠ ⊤)
    {err : ℕ → ℝ≥0∞} (herr : Tendsto err atTop (𝓝 0)) {s t : ℝ}
    (hn : ∀ n : ℕ, (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), g z) +
      a * (∫⁻ q in Icc s t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), D (q, x)) ≤ R + err n) :
    (∫⁻ z, g z) + a * (∫⁻ q in Icc s t, ∫⁻ x, D (q, x)) ≤ R := by
  have h1 : Tendsto (fun n : ℕ => ∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), g z) atTop
      (𝓝 (∫⁻ z, g z)) := by
    refine lint_limit (fun n k hnk => prod_mono (box_mono hnk) subset_rfl) ?_ g
    rw [← iUnion_prod_const, box_union, univ_prod_univ]
  have h2 : Tendsto (fun n : ℕ => ∫⁻ q in Icc s t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), D (q, x)) atTop
      (𝓝 (∫⁻ q in Icc s t, ∫⁻ x, D (q, x))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
    · exact (Measurable.lintegral_prod_right' (ν := volume.restrict (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))) hD).aemeasurable
    · exact Eventually.of_forall fun q n k hnk => lintegral_mono_set (box_mono hnk)
    · exact Eventually.of_forall fun q => lint_limit box_mono box_union _
  have h3 := h1.add (ENNReal.Tendsto.const_mul h2 (Or.inr ha))
  have h4 : Tendsto (fun n => R + err n) atTop (𝓝 (R + 0)) := tendsto_const_nhds.add herr
  rw [add_zero] at h4
  exact le_of_tendsto_of_tendsto' h3 h4 hn

/-- The entropy on a bounded interval is at most the one with a cut-off function. -/
lemma entW_ge {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) (t : ℝ) :
    (∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3), ENNReal.ofReal (wEnt F y f t z)) ≤ entW F y f (wt χ) t := by
  refine le_trans ?_ (setLIntegral_le_lintegral (Icc (-L) L ×ˢ (univ : Set Vec3)) _)
  refine setLIntegral_mono' (measurableSet_Icc.prod MeasurableSet.univ) fun z hz => ?_
  rw [show wt χ z.1 = 1 by unfold wt; rw [hχ.eq_one z.1 hz.1]; simp, one_mul]

/-- The size of the flux through a cut-off of width `n + 1` tends to zero. -/
lemma err_tendsto {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-δ)))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp h0
  have h2 := (tendsto_rpow_neg_atTop hδ).comp ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp h0)
  have h3 := (h1.const_mul a).add (h2.const_mul b)
  simp only [mul_zero, add_zero] at h3
  have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
  rw [ENNReal.ofReal_zero] at h4
  exact h4

end EntAux

end GasFollowsEuler
