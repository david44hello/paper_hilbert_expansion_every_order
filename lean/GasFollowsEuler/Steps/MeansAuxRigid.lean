-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxVel

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: rigidity

Two sequences `A n` and `B n` of states of the gas at two different times, for which the entropy production and the error in the
free transport from the one to the other tend to zero, and whose entropy relative to a reference that converges to a Maxwellian
is bounded on the whole line. Then along a subsequence both converge to this Maxwellian almost everywhere. The parameters of the
local Maxwellians at `(x, v₁)` and `(x + T v₁, v₁)` are compared, with `v₁ → ∞` along points where the entropy is small.
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The function of the velocity at the point `x`. -/
def sl (g : Phase → ℝ) (x : ℝ) : Vec3 → ℝ := fun v => g (x, v)

/-- The local Maxwellian as a function of `(x, v)`. -/
noncomputable def lm (g : Phase → ℝ) (z : Phase) : ℝ := mx (par (sl g z.1)) z.2

/-- What is known at one time: the bound for the norm and the entropy relative to a converging reference `N`. -/
structure TimeSeq (p W : ℝ) (Hb : ℝ≥0∞) (zi : Par) (A N : ℕ → Phase → ℝ) : Prop where
  meas : ∀ n, Measurable (A n)
  nonneg : ∀ n z, 0 ≤ A n z
  bound : ∀ n, ∀ᵐ z : Phase, ang z.2 ^ p * A n z ≤ W
  Nmeas : ∀ n, Measurable (N n)
  Nlim : ∀ z : Phase, Tendsto (fun n => N n z) atTop (𝓝 (mx zi z.2))
  ent : ∀ n, (∫⁻ z : Phase, ENNReal.ofReal ((Real.sqrt (A n z) - Real.sqrt (N n z)) ^ 2)) ≤ Hb

section

variable {p W C : ℝ} {Hb : ℝ≥0∞} {zi : Par} {A B N N' : ℕ → Phase → ℝ}

lemma TimeSeq.comp (h : TimeSeq p W Hb zi A N) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TimeSeq p W Hb zi (fun n => A (φ n)) (fun n => N (φ n)) :=
  ⟨fun n => h.meas _, fun n => h.nonneg _, fun n => h.bound _, fun n => h.Nmeas _,
    fun z => (h.Nlim z).comp hφ.tendsto_atTop, fun n => h.ent _⟩

lemma ae_ae_phase {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

lemma ae_slice {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) :
    ∀ᵐ α : ℝ, ∀ᵐ q : ℝ × ℝ, P (vec3EquivProd.symm (α, q)) := by
  have h1 : ∀ᵐ r : ℝ × (ℝ × ℝ), P (vec3EquivProd.symm r) :=
    (vec3EquivProd_mp.symm vec3EquivProd).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  exact Measure.ae_ae_of_ae_prod h1

lemma ae_affine {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) {T : ℝ} (hT : T ≠ 0) (x : ℝ) : ∀ᵐ α : ℝ, P (x + T * α) := by
  have h1 : ∀ᵐ y : ℝ, P (x + y) := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae h
  have h2 : QuasiMeasurePreserving (fun α : ℝ => T * α) volume volume := by
    refine ⟨(measurable_const_mul T).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left hT]
    exact Measure.smul_absolutelyContinuous
  exact h2.ae h1

/-- Free transport preserves the measure. -/
lemma shift_mp (T : ℝ) : MeasurePreserving (fun z : Phase => (z.1 + T * z.2 0, z.2)) volume volume := by
  have hmeas : Measurable (fun z : Phase => (z.1 + T * z.2 0, z.2)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hS), Measure.prod_apply_symm hS]
  congr 1; ext v
  have hpre : (fun x : ℝ => (x, v)) ⁻¹' ((fun z : Phase => (z.1 + T * z.2 0, z.2)) ⁻¹' S) =
      (fun x : ℝ => x + T * v 0) ⁻¹' ((fun x : ℝ => (x, v)) ⁻¹' S) := by
    ext x; rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure ℝ) (T * v 0)).measure_preimage
    ((hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

lemma TimeSeq.velAdm (h : TimeSeq p W Hb zi A N) : ∀ᵐ x : ℝ, ∀ n, VelAdm p W (sl (A n) x) := by
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_ae_phase (h.bound n)] with x hx
  exact velAdm_of_ae ((h.meas n).comp (measurable_const.prodMk measurable_id)) (fun v => h.nonneg n _) hx

/-- At a generic point far away the entropy is small, and there the parameters converge along a subsequence. -/
lemma far_point (hC : ∀ g, VelAdm p W g → Adm C (par g)) (hHb : Hb ≠ ⊤) (hρi : 0 < zi.1) (hθi : 0 < zi.2.2)
    (hB : TimeSeq p W Hb zi B N')
    (cB : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (B n z) - Real.sqrt (lm (B n) z)) atTop (𝓝 0))
    {T : ℝ} (hT : T ≠ 0) (x : ℝ) {P : ℝ → Prop} (hP : ∀ᵐ x', P x') {R : ℝ → Prop} (hR : ∀ᵐ α, R α) {Θ : ℕ → ℕ}
    (hΘ : StrictMono Θ) {ε : ℝ≥0∞} (hε : 0 < ε) (hερ : ε < ENNReal.ofReal zi.1) (K : ℝ) :
    ∃ α, K < α ∧ R α ∧ P (x + T * α) ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ z' : Par, 0 < z'.1 ∧ 0 < z'.2.2 ∧ Adm C z' ∧
      Tendsto (fun n => par (sl (B (Θ (χ n))) (x + T * α))) atTop (𝓝 z') ∧
      (∫⁻ v, ENNReal.ofReal ((Real.sqrt (mx z' v) - Real.sqrt (mx zi v)) ^ 2)) ≤ ε := by
  let e : ℕ → ℝ → ℝ≥0∞ := fun n x' =>
    ∫⁻ v, ENNReal.ofReal ((Real.sqrt (B (Θ n) (x', v)) - Real.sqrt (N' (Θ n) (x', v))) ^ 2)
  have hm2 : ∀ n, Measurable fun z : Phase => ENNReal.ofReal ((Real.sqrt (B (Θ n) z) - Real.sqrt (N' (Θ n) z)) ^ 2) :=
    fun n => (((hB.meas _).sqrt.sub (hB.Nmeas _).sqrt).pow_const 2).ennreal_ofReal
  have hem : ∀ n, Measurable (e n) := fun n => (hm2 n).lintegral_prod_right'
  have hE : (∫⁻ x', liminf (fun n => e n x') atTop) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hHb ((lintegral_liminf_le hem).trans ?_)
    have h1 : ∀ n, (∫⁻ x', e n x') ≤ Hb := fun n => by
      refine le_trans (le_of_eq ?_) (hB.ent (Θ n))
      rw [Measure.volume_eq_prod, lintegral_prod _ (hm2 n).aemeasurable]
    refine (liminf_le_liminf (Eventually.of_forall h1)).trans ?_
    simp
  have hgen : ∀ᵐ α : ℝ, R α ∧ P (x + T * α) ∧ (∀ n, VelAdm p W (sl (B n) (x + T * α))) ∧
      ∀ᵐ v : Vec3, Tendsto (fun n => Real.sqrt (B n (x + T * α, v)) - Real.sqrt (lm (B n) (x + T * α, v))) atTop (𝓝 0) := by
    filter_upwards [hR, ae_affine hP hT x, ae_affine hB.velAdm hT x, ae_affine (ae_ae_phase cB) hT x] with α h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨α, hKα, ⟨hRα, hPα, hV, hcl⟩, hEα⟩ := pick (Measurable.liminf hem) hE hT x hgen hε K
  refine ⟨α, hKα, hRα, hPα, ?_⟩
  set x' := x + T * α
  obtain ⟨χ₁, hχ₁, hsm⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hEα)
  obtain ⟨χ₂, hχ₂, hcase⟩ := par_compact (fun n => hC _ (hV (Θ (χ₁ n))))
  have hχ : StrictMono (fun n => χ₁ (χ₂ n)) := hχ₁.comp hχ₂
  have hΘχ : StrictMono (fun n => Θ (χ₁ (χ₂ n))) := hΘ.comp hχ
  -- Fatou's lemma for any limit of the local Maxwellians
  have hfat : ∀ G : Vec3 → ℝ,
      (∀ᵐ v, Tendsto (fun n => Real.sqrt (mx (par (sl (B (Θ (χ₁ (χ₂ n)))) x')) v)) atTop (𝓝 (Real.sqrt (G v)))) →
      (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (mx zi v)) ^ 2)) ≤ ε := by
    intro G hG
    refine fatou_sq (g := fun n => sl (B (Θ (χ₁ (χ₂ n)))) x') (N := fun n => sl (N' (Θ (χ₁ (χ₂ n)))) x')
      (fun n => (hB.meas _).comp (measurable_const.prodMk measurable_id))
      (fun n => (hB.Nmeas _).comp (measurable_const.prodMk measurable_id)) ?_ ?_ ?_
    · filter_upwards [hcl, hG] with v h1 h2
      have h3 := (h1.comp hΘχ.tendsto_atTop).add h2
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      simp [lm, sl]
    · exact Eventually.of_forall fun v =>
        (Real.continuous_sqrt.tendsto _).comp ((hB.Nlim (x', v)).comp hΘχ.tendsto_atTop)
    · exact Eventually.frequently (Eventually.of_forall fun n => (hsm (χ₂ n)).le)
  refine ⟨fun n => χ₁ (χ₂ n), hχ, ?_⟩
  rcases hcase with ⟨U₀, hU⟩ | ⟨z', h1, h2, h3, h4⟩
  · exfalso
    have h5 := hfat (fun _ => 0) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Vec3)) U₀)] with v hv
      exact (Real.continuous_sqrt.tendsto _).comp (hU v hv))
    have h6 : (∫⁻ v, ENNReal.ofReal (mx zi v)) ≤ ε := by
      refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) h5
      congr 1
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (mx_pos hρi hθi v).le]
    rw [lintegral_mx hρi.le hθi] at h6
    exact absurd h6 (not_le.mpr hερ)
  · exact ⟨z', h1, h2, h3, h4, hfat (mx z') (Eventually.of_forall fun v =>
      (Real.continuous_sqrt.tendsto _).comp (tendsto_mx h4 h2 v))⟩

end

end GasFollowsEuler.MeansAux
