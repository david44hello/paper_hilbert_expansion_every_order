-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.StripAux

public import GasFollowsEuler.Steps.StripAuxB

@[expose] public section

/-!
# The part of a solution above a Gaussian

The estimates for one time and one point and the interaction of all pairs give bounds for the collisions of the part
`(f - 2 g)_+` of a solution in a time interval.
-/

namespace GasFollowsEuler

namespace StripTools

open MeasureTheory Set Filter BoltzmannRelaxation FluxTools

open scoped ENNReal Topology

/-! ### Measurability in a parameter -/

section param

variable {X : Type*} [MeasurableSpace X] {h : X → Vec3 → ℝ}

theorem meas_comp (hh : Measurable (Function.uncurry h)) {Y : Type*} [MeasurableSpace Y] {a : Y → X} {b : Y → Vec3}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun y => h (a y) (b y) := hh.comp (ha.prodMk hb)

theorem meas_collN (hh : Measurable (Function.uncurry h)) : Measurable fun x => collN (h x) := by
  unfold collN
  have h1 : Measurable fun p : (X × Vec3) × Vec3 => ENNReal.ofReal (‖p.1.2 - p.2‖ * (h p.1.1 p.1.2 * h p.1.1 p.2)) := by
    have h2 := meas_comp hh (a := fun p : (X × Vec3) × Vec3 => p.1.1) (b := fun p => p.1.2) (by fun_prop) (by fun_prop)
    have h3 := meas_comp hh (a := fun p : (X × Vec3) × Vec3 => p.1.1) (b := fun p => p.2) (by fun_prop) (by fun_prop)
    fun_prop
  exact (h1.lintegral_prod_right' (ν := (volume : Measure Vec3))).lintegral_prod_right' (ν := (volume : Measure Vec3))

theorem meas_coll1 (hh : Measurable (Function.uncurry h)) : Measurable fun x => coll1 (h x) := by
  unfold coll1
  have h1 : Measurable fun p : (X × Vec3) × Vec3 =>
      ENNReal.ofReal (|p.2 0 - p.1.2 0| * (h p.1.1 p.1.2 * h p.1.1 p.2)) := by
    have h2 := meas_comp hh (a := fun p : (X × Vec3) × Vec3 => p.1.1) (b := fun p => p.1.2) (by fun_prop) (by fun_prop)
    have h3 := meas_comp hh (a := fun p : (X × Vec3) × Vec3 => p.1.1) (b := fun p => p.2) (by fun_prop) (by fun_prop)
    fun_prop
  exact (h1.lintegral_prod_right' (ν := (volume : Measure Vec3))).lintegral_prod_right' (ν := (volume : Measure Vec3))

theorem meas_imbAt (hh : Measurable (Function.uncurry h)) : Measurable fun p : X × Vec3 => imbAt (h p.1) p.2 := by
  unfold imbAt
  have hv : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 => vPost p.1.1.2 p.1.2 p.2.1 := by unfold vPost; fun_prop
  have hw : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 => wPost p.1.1.2 p.1.2 p.2.1 := by unfold wPost; fun_prop
  have h1 : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal (‖p.1.1.2 - p.1.2‖ * |h p.1.1.1 (vPost p.1.1.2 p.1.2 p.2.1) * h p.1.1.1 (wPost p.1.1.2 p.1.2 p.2.1) -
        h p.1.1.1 p.1.1.2 * h p.1.1.1 p.1.2|) := by
    have h2 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (by fun_prop) hv
    have h3 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (by fun_prop) hw
    have h4 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (b := fun p => p.1.1.2)
      (by fun_prop) (by fun_prop)
    have h5 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (b := fun p => p.1.2)
      (by fun_prop) (by fun_prop)
    fun_prop
  exact (h1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right' (ν := (volume : Measure Vec3))

theorem meas_imbOn {g : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable (Function.uncurry h)) :
    Measurable fun x => imbOn g (h x) := by
  unfold imbOn
  have h1 : MeasurableSet {p : X × Vec3 | 2 * g p.2 ≤ h p.1 p.2} :=
    measurableSet_le (by fun_prop) (meas_comp hh measurable_fst measurable_snd)
  have h2 : Measurable fun p : X × Vec3 => {v | 2 * g v ≤ h p.1 v}.indicator (imbAt (h p.1)) p.2 :=
    (meas_imbAt hh).indicator h1
  exact h2.lintegral_prod_right' (ν := (volume : Measure Vec3))

theorem meas_pos {g : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry fun x => pos g (h x)) := by
  have h1 : Measurable fun p : X × Vec3 => h p.1 p.2 := hh
  change Measurable fun p : X × Vec3 => max (h p.1 p.2 - 2 * g p.2) 0
  fun_prop

theorem meas_exc {g : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry fun x => exc g (h x)) := by
  have h1 : Measurable fun p : X × Vec3 => h p.1 p.2 := hh
  change Measurable fun p : X × Vec3 => max (h p.1 p.2 - g p.2) 0
  fun_prop

theorem meas_exMass {g : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable (Function.uncurry h)) :
    Measurable fun x => exMass g (h x) := by
  unfold exMass
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun p : X × Vec3 => exc g (h p.1) p.2 := meas_exc hg hh
  have h2 : Measurable fun p : X × Vec3 => ENNReal.ofReal (ang p.2 ^ 2 * exc g (h p.1) p.2) := by fun_prop
  exact h2.lintegral_prod_right' (ν := (volume : Measure Vec3))

theorem meas_entProd (hh : Measurable (Function.uncurry h)) : Measurable fun x => entProd (h x) := by
  unfold entProd
  have hv : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 => vPost p.1.1.2 p.1.2 p.2.1 := by unfold vPost; fun_prop
  have hw : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 => wPost p.1.1.2 p.1.2 p.2.1 := by unfold wPost; fun_prop
  have h1 : Measurable fun p : ((X × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖p.1.1.2 - p.1.2‖ * dissipTerm (h p.1.1.1 p.1.1.2 * h p.1.1.1 p.1.2)
        (h p.1.1.1 (vPost p.1.1.2 p.1.2 p.2.1) * h p.1.1.1 (wPost p.1.1.2 p.1.2 p.2.1)) := by
    have h2 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (by fun_prop) hv
    have h3 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (by fun_prop) hw
    have h4 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (b := fun p => p.1.1.2)
      (by fun_prop) (by fun_prop)
    have h5 := meas_comp hh (a := fun p : ((X × Vec3) × Vec3) × Sphere2 => p.1.1.1) (b := fun p => p.1.2)
      (by fun_prop) (by fun_prop)
    fun_prop
  exact (((h1.lintegral_prod_right' (ν := sphereProb)).lintegral_prod_right'
    (ν := (volume : Measure Vec3))).lintegral_prod_right' (ν := (volume : Measure Vec3))).const_mul _

end param

/-- Measurability of `Q` along a solution. -/
theorem meas_Q {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hv : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => vPost q.1.1.2.2 q.1.2 q.2.1 := by unfold vPost; fun_prop
  have hw : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => wPost q.1.1.2.2 q.1.2 q.2.1 := by unfold wPost; fun_prop
  have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖ *
      (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) * f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) :=
    (by fun_prop : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖).mul
      ((hf.comp ((by fun_prop : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => q.1.1.1).prodMk
        ((by fun_prop : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => q.1.1.2.1).prodMk hv))).mul
      (hf.comp ((by fun_prop : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => q.1.1.1).prodMk
        ((by fun_prop : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => q.1.1.2.1).prodMk hw))))
  have h2 : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) :=
    (by fun_prop : Measurable fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖).mul
      (hf.comp (by fun_prop : Measurable fun q : (ℝ × Phase) × Vec3 => ((q.1.1, (q.1.2.1, q.2)) : ℝ × Phase)))
  exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable.sub
    (hf.mul h2.stronglyMeasurable.integral_prod_right'.measurable)

theorem ae_slice {p W : ℝ} {k : Phase → ℝ} (hk : phaseNorm p k ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ ∂volume, weightedSupENNVel p (fun v => k (x, v)) ≤ ENNReal.ofReal W := by
  have hae : ∀ᵐ z : ℝ × Vec3 ∂(volume.prod volume), ENNReal.ofReal (ang z.2 ^ p * |k z|) ≤ ENNReal.ofReal W := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |k z|))] with z hz
    exact hz.trans hk
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

theorem posPartDeriv_le (c z y : ℝ) : ENNReal.ofReal |posPartDeriv c z * y| ≤ if c ≤ z then ENNReal.ofReal |y| else 0 := by
  by_cases h : c ≤ z
  · rw [ite_eq_left h]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_posPartDeriv_le_one c z)
  · rw [ite_eq_right h]
    push Not at h
    have h1 : posPartDeriv c z = 0 := by
      unfold posPartDeriv
      rw [ite_eq_right (by linarith), ite_eq_right h.ne]
    rw [h1]; simp

/-! ### The setting -/

/-- A solution with a bounded mass above the Gaussian `g` and a bounded entropy production. -/
structure Ctx (g : Vec3 → ℝ) (C H₁ p t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  hg : Measurable g
  hg0 : ∀ v, 0 ≤ g v
  cons : ∀ (v w : Vec3) (σ : Sphere2), g (vPost v w σ.1) * g (wPost v w σ.1) = g v * g w
  gfin : gM g ≠ ⊤
  hp : 6 < p
  hT : t₀ ≤ T
  sol : IsSolution 1 p t₀ (Icc t₀ T) f f₀
  hC : 1 ≤ C
  hH : 1 ≤ H₁
  mass : ∀ r ∈ Icc t₀ T, ∫⁻ x : ℝ, exMass g (fun v => f r (x, v)) ≤ ENNReal.ofReal C
  prod : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ ENNReal.ofReal (H₁ + (t - s))

/-- The part of the solution above `2 g`. -/
noncomputable def top (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := pos g (fun v => f r (z.1, v)) z.2

/-- Its source. -/
noncomputable def topSrc (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  posPartDeriv (2 * g z.2) (f r z) * Q (fun u => f r (z.1, u)) z.2

namespace Ctx

variable {g : Vec3 → ℝ} {C H₁ p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

theorem slices (c : Ctx g C H₁ p t₀ T f f₀) : Measurable (Function.uncurry fun (q : ℝ × ℝ) (v : Vec3) => f q.1 (q.2, v)) :=
  c.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase))

theorem top_meas (c : Ctx g C H₁ p t₀ T f f₀) : Measurable (Function.uncurry (top g f)) :=
  (meas_pos c.hg c.slices).comp (by fun_prop : Measurable fun q : ℝ × Phase => (((q.1, q.2.1), q.2.2) : (ℝ × ℝ) × Vec3))

theorem src_meas (c : Ctx g C H₁ p t₀ T f f₀) : Measurable (Function.uncurry (topSrc g f)) := by
  have hg := c.hg
  have h1 : Measurable fun q : ℝ × Phase => posPartDeriv (2 * g q.2.2) (f q.1 q.2) := by
    unfold posPartDeriv
    have h2 : Measurable fun q : ℝ × Phase => f q.1 q.2 := c.sol.meas
    exact Measurable.ite (measurableSet_lt (by fun_prop) h2) measurable_const
      (Measurable.ite (measurableSet_eq_fun h2 (by fun_prop)) measurable_const measurable_const)
  exact h1.mul (meas_Q c.sol.meas)

theorem top_nonneg (r : ℝ) (z : Phase) : 0 ≤ top g f r z := pos_nonneg _

/-- The equation for the part above the Gaussian along the free paths. -/
theorem top_mild (c : Ctx g C H₁ p t₀ T f f₀) : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
    IntervalIntegrable (onPath t₀ (topSrc g f) z) volume t₀ t ∧
      onPath t₀ (top g f) z t = top g f t₀ z + ∫ s in t₀..t, onPath t₀ (topSrc g f) z s := by
  filter_upwards [c.sol.mild] with z hz t ht
  have h1 : ∀ r ∈ Icc t₀ t, f r (z.1 + (r - t₀) * z.2 0, z.2) = f t₀ (z.1 + (t₀ - t₀) * z.2 0, z.2) +
      ∫ u in t₀..r, Q (fun w => f u (z.1 + (u - t₀) * z.2 0, w)) z.2 := by
    intro r hr
    have h2 := (hz r ⟨hr.1, hr.2.trans ht.2⟩).2
    rw [h2]; simp
  obtain ⟨h3, h4⟩ := ac_pos_part_sub_eq_integral ht.1 (2 * g z.2) (hz t ht).1 h1
  refine ⟨h3, ?_⟩
  have h5 : top g f t₀ z = max (f t₀ (z.1 + (t₀ - t₀) * z.2 0, z.2) - 2 * g z.2) 0 := by simp [top, pos]
  have h6 : onPath t₀ (top g f) z t = max (f t (z.1 + (t - t₀) * z.2 0, z.2) - 2 * g z.2) 0 := rfl
  rw [h5, h6]
  have h7 : ∫ s in t₀..t, onPath t₀ (topSrc g f) z s =
      ∫ u in t₀..t, posPartDeriv (2 * g z.2) (f u (z.1 + (u - t₀) * z.2 0, z.2)) *
        Q (fun w => f u (z.1 + (u - t₀) * z.2 0, w)) z.2 := rfl
  rw [h7]; linarith

theorem bound (c : Ctx g C H₁ p t₀ T f f₀) : ∃ W : ℝ, 0 ≤ W ∧ ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W := by
  obtain ⟨W, hW⟩ := c.sol.bounded T ⟨c.hT, le_rfl⟩
  exact ⟨max W 0, le_max_right _ _, fun r hr => (hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

theorem slice_meas (c : Ctx g C H₁ p t₀ T f f₀) (r x : ℝ) : Measurable fun v : Vec3 => f r (x, v) :=
  c.sol.meas.comp (by fun_prop : Measurable fun v : Vec3 => ((r, (x, v)) : ℝ × Phase))

theorem src_le (c : Ctx g C H₁ p t₀ T f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    ∫⁻ z : Phase, ENNReal.ofReal |topSrc g f r z| ≤ ∫⁻ x : ℝ, imbOn g (fun v => f r (x, v)) := by
  obtain ⟨W, hW0, hW⟩ := c.bound
  have hm : Measurable fun z : Phase => ENNReal.ofReal |topSrc g f r z| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (c.src_meas.comp measurable_prodMk_left))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_slice (hW r hr)] with x hx
  refine lintegral_mono_ae ?_
  filter_upwards [abs_Q_le c.hp (c.slice_meas r x) (fun v => c.sol.nonneg r hr _) hW0 hx] with v hv
  refine (posPartDeriv_le _ _ _).trans ?_
  by_cases h : 2 * g v ≤ f r (x, v)
  · rw [ite_eq_left h, indicator_of_mem (show v ∈ {v | 2 * g v ≤ f r (x, v)} from h)]; exact hv
  · rw [ite_eq_right h]; exact zero_le

theorem top_mass (c : Ctx g C H₁ p t₀ T f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    ∫⁻ z : Phase, ENNReal.ofReal (ang z.2 * top g f r z) ≤ ENNReal.ofReal C := by
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun z : Phase => top g f r z := c.top_meas.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  exact (lintegral_mono fun x => ang_pos_le c.hg0).trans (c.mass r hr)

theorem top_mass' (c : Ctx g C H₁ p t₀ T f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    ∫⁻ z : Phase, ENNReal.ofReal (top g f r z) ≤ ENNReal.ofReal C := by
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_).trans (c.top_mass hr)
  have h1 := one_le_ang z.2
  have h2 : 0 ≤ top g f r z := top_nonneg r z
  nlinarith

theorem top_pairs (c : Ctx g C H₁ p t₀ T f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) :
    ∫⁻ z : Phase, ∫⁻ y : Phase, ENNReal.ofReal (|y.2 0 - z.2 0| * (top g f r z * top g f r y)) ≤
      ENNReal.ofReal (2 * C ^ 2) := by
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun z : Phase => top g f r z := c.top_meas.comp measurable_prodMk_left
  have h2 : ∀ z y : Phase, ENNReal.ofReal (|y.2 0 - z.2 0| * (top g f r z * top g f r y)) ≤
      ENNReal.ofReal (2 * (ang z.2 * top g f r z)) * ENNReal.ofReal (ang y.2 * top g f r y) := by
    intro z y
    have h3 : 0 ≤ top g f r z := top_nonneg r z
    have h4 : 0 ≤ top g f r y := top_nonneg r y
    have h5 : |y.2 0 - z.2 0| ≤ 2 * ang z.2 * ang y.2 := by
      have h6 := norm_sub_le_two_ang_mul z.2 y.2
      have h7 : |y.2 0 - z.2 0| ≤ ‖z.2 - y.2‖ := by
        rw [norm_sub_rev, ← PiLp.sub_apply]
        simpa using PiLp.norm_apply_le (y.2 - z.2) 0
      linarith
    have h8 := ang_pos z.2
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |y.2 0 - z.2 0| * (top g f r z * top g f r y) ≤ (2 * ang z.2 * ang y.2) * (top g f r z * top g f r y) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h9 := c.top_mass hr
  have hC := c.hC
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (2 * (ang z.2 * top g f r z)) * ENNReal.ofReal C := by
        refine lintegral_mono fun z => (lintegral_mono (h2 z)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal 2 * (∫⁻ z : Phase, ENNReal.ofReal (ang z.2 * top g f r z)) * ENNReal.ofReal C := by
        rw [lintegral_mul_const _ (by fun_prop)]
        simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal C * ENNReal.ofReal C := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem coll1_top (c : Ctx g C H₁ p t₀ T f f₀) (r : ℝ) :
    ∫⁻ z : Phase, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (top g f r z * top g f r (z.1, w))) =
      ∫⁻ x : ℝ, coll1 (pos g (fun v => f r (x, v))) := by
  have h1 : Measurable fun z : Phase => top g f r z := c.top_meas.comp measurable_prodMk_left
  have h2 : Measurable fun q : Phase × Vec3 => ENNReal.ofReal (|q.2 0 - q.1.2 0| * (top g f r q.1 * top g f r (q.1.1, q.2))) := by
    have h3 : Measurable fun q : Phase × Vec3 => top g f r (q.1.1, q.2) := h1.comp (by fun_prop)
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ (h2.lintegral_prod_right' (ν := (volume : Measure Vec3))).aemeasurable]
  rfl

end Ctx

/-! ### Integrals over a time interval -/

/-- The measure `dt dx` on `[s, t] × ℝ`. -/
noncomputable def slab (s t : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Icc s t)).prod volume

theorem slab_ae (s t : ℝ) : ∀ᵐ q ∂(slab s t), q.1 ∈ Icc s t := by
  have h1 : slab s t = (volume.prod volume).restrict (Icc s t ×ˢ (univ : Set ℝ)) := by
    unfold slab
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
  exact hq.1

theorem slab_eq {s t : ℝ} {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂(slab s t) = ∫⁻ r in Icc s t, ∫⁻ x : ℝ, Φ (r, x) := lintegral_prod _ hΦ.aemeasurable

/-- The function of the velocity at `(t, x)`. -/
def sl (f : ℝ → Phase → ℝ) (q : ℝ × ℝ) (v : Vec3) : ℝ := f q.1 (q.2, v)

namespace Ctx

variable {g : Vec3 → ℝ} {C H₁ p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

theorem slices' (c : Ctx g C H₁ p t₀ T f f₀) : Measurable (Function.uncurry (sl f)) := c.slices

theorem exMass_slab (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫⁻ q, exMass g (sl f q) ∂(slab s t) ≤ ENNReal.ofReal (C * (t - s)) := by
  rw [slab_eq (meas_exMass c.hg c.slices')]
  calc _ ≤ ∫⁻ _ in Icc s t, ENNReal.ofReal C :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => c.mass r ⟨hs.trans hr.1, hr.2.trans htT⟩)
    _ = _ := by
        have := c.hC
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]

theorem entProd_slab (c : Ctx g C H₁ p t₀ T f f₀) (s t : ℝ) :
    ∫⁻ q, entProd (sl f q) ∂(slab s t) = totalProd f s t := slab_eq (meas_entProd c.slices')

theorem nonneg_ae (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (htT : t ≤ T) :
    ∀ᵐ q ∂(slab s t), ∀ v, 0 ≤ sl f q v :=
  (slab_ae s t).mono fun q hq v => c.sol.nonneg q.1 ⟨hs.trans hq.1, hq.2.trans htT⟩ _

/-- The three quantities. -/
noncomputable def qA (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ := ∫⁻ q, collN (pos g (sl f q)) ∂(slab s t)

noncomputable def qK (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ := ∫⁻ q, imbOn g (sl f q) ∂(slab s t)

noncomputable def qJ (g : Vec3 → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ := ∫⁻ q, coll1 (pos g (sl f q)) ∂(slab s t)

theorem qA_le (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    qA g f s t ≤ 2 * qK g f s t + 2 * qJ g f s t + 16 * (ENNReal.ofReal (C * (t - s)) * gM g) := by
  have h1 : qA g f s t ≤ ∫⁻ q, (2 * imbOn g (sl f q) + 2 * coll1 (pos g (sl f q)) + 16 * (exMass g (sl f q) * gM g))
      ∂(slab s t) := by
    refine lintegral_mono_ae ((c.nonneg_ae hs htT).mono fun q hq => ?_)
    exact collN_pos_le c.hg (c.slice_meas q.1 q.2) c.hg0 hq c.cons
  refine h1.trans ?_
  have m1 : Measurable fun q => imbOn g (sl f q) := meas_imbOn c.hg c.slices'
  have m2 : Measurable fun q => coll1 (pos g (sl f q)) := meas_coll1 (meas_pos c.hg c.slices')
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
    lintegral_mul_const' _ _ c.gfin]
  have h2 := c.exMass_slab hs hst htT
  unfold qK qJ
  gcongr

theorem qK_le (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {lam : ℝ} (hlam : 0 < lam) :
    qK g f s t ≤ ENNReal.ofReal (lam / 2) * (qA g f s t + 8 * (ENNReal.ofReal (C * (t - s)) * gM g)) +
      ENNReal.ofReal (2 / lam) * totalProd f s t := by
  have h1 : qK g f s t ≤ ∫⁻ q, (ENNReal.ofReal (lam / 2) * (collN (pos g (sl f q)) + 8 * (exMass g (sl f q) * gM g)) +
      ENNReal.ofReal (2 / lam) * entProd (sl f q)) ∂(slab s t) := by
    refine lintegral_mono_ae ((c.nonneg_ae hs htT).mono fun q hq => ?_)
    exact imbOn_le c.hg (c.slice_meas q.1 q.2) c.hg0 hq c.cons hlam
  refine h1.trans ?_
  have m1 : Measurable fun q => collN (pos g (sl f q)) := meas_collN (meas_pos c.hg c.slices')
  have m2 : Measurable fun q => exMass g (sl f q) := meas_exMass c.hg c.slices'
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1,
    lintegral_const_mul' _ _ (by norm_num), lintegral_mul_const' _ _ c.gfin, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    c.entProd_slab]
  have h2 := c.exMass_slab hs hst htT
  unfold qA
  gcongr

theorem qA_finite (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    qA g f s t ≠ ⊤ := by
  obtain ⟨W, hW0, hW⟩ := c.bound
  set k : ℝ≥0∞ := 2 * (ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) with hk
  have hkt : k ≠ ⊤ := by
    have h1 : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) ≠ ⊤ :=
      (lintegral_ang_rpow_neg_lt_top (by linarith [c.hp])).ne
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)
  have m1 : Measurable fun q => collN (pos g (sl f q)) := meas_collN (meas_pos c.hg c.slices')
  have h2 : qA g f s t ≤ ENNReal.ofReal (C * (t - s)) * k := by
    unfold qA
    rw [slab_eq m1]
    calc _ ≤ ∫⁻ r in Icc s t, ∫⁻ x : ℝ, exMass g (sl f (r, x)) * k := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
          have hr' : r ∈ Icc t₀ T := ⟨hs.trans hr.1, hr.2.trans htT⟩
          refine lintegral_mono_ae ?_
          filter_upwards [ae_slice (hW r hr')] with x hx
          exact collN_pos_finite c.hg (c.slice_meas r x) c.hg0 (fun v => c.sol.nonneg r hr' _) hW0 hx
      _ = (∫⁻ q, exMass g (sl f q) ∂(slab s t)) * k := by
          rw [slab_eq (meas_exMass c.hg c.slices')]
          simp_rw [lintegral_mul_const' _ _ hkt]
      _ ≤ _ := by gcongr; exact c.exMass_slab hs hst htT
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkt) h2

theorem qJ_le (c : Ctx g C H₁ p t₀ T f f₀) {s t ε : ℝ} (hε : 0 ≤ ε) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {m : ℝ≥0∞}
    (hm : ∀ r ∈ Icc s t, ∀ x : ℝ, ∫⁻ y : Phase, {y : Phase | ε * |x - y.1| ≤ 1}.indicator
      (fun y => ENNReal.ofReal (top g f r y)) y ≤ m) :
    qJ g f s t ≤ m * ENNReal.ofReal C + ENNReal.ofReal (ε * (2 * C ^ 2) * (t - s)) + 2 * (m * qK g f s t) := by
  have h1 := interaction hε hs hst htT c.top_meas c.src_meas (fun r _ z => top_nonneg r z) c.top_mild hm
  have m1 : Measurable fun q => coll1 (pos g (sl f q)) := meas_coll1 (meas_pos c.hg c.slices')
  have m2 : Measurable fun q => imbOn g (sl f q) := meas_imbOn c.hg c.slices'
  have h2 : qJ g f s t = ∫⁻ r in Icc s t, ∫⁻ z : Phase, ∫⁻ w : Vec3,
      ENNReal.ofReal (|w 0 - z.2 0| * (top g f r z * top g f r (z.1, w))) := by
    unfold qJ
    rw [slab_eq m1]
    exact lintegral_congr fun r => (c.coll1_top r).symm
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  rw [h2, add_assoc]
  refine h1.trans (add_le_add ?_ ?_)
  · gcongr
    exact c.top_mass' (hmem s ⟨le_rfl, hst⟩)
  · have m3 : Measurable fun r : ℝ => ∫⁻ x : ℝ, imbOn g (sl f (r, x)) := m2.lintegral_prod_right'
    calc _ ≤ ∫⁻ r in Icc s t, (ENNReal.ofReal (ε * (2 * C ^ 2)) + 2 * (m * ∫⁻ x : ℝ, imbOn g (sl f (r, x)))) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
          have h3 := c.top_pairs (hmem r hr)
          have h4 := c.src_le (hmem r hr)
          beta_reduce
          rw [ENNReal.ofReal_mul hε]
          exact add_le_add (mul_le_mul_right h3 _) (mul_le_mul_right (mul_le_mul_right h4 _) _)
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by positivity), lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul _ m3]
          unfold qK
          rw [slab_eq m2]

theorem solve {K A J D C Γ δ H : ℝ} (hK : 0 ≤ K) (hC : 1 ≤ C) (hΓ : 0 ≤ Γ) (hδ : 0 ≤ δ) (hH : 1 ≤ H)
    (h1 : A ≤ 2 * K + 2 * J + 16 * (C * δ * Γ)) (h2 : J ≤ C * C + 2 * (C * K))
    (h3 : ∀ lam > 0, K ≤ lam / 2 * (A + 8 * (C * δ * Γ)) + 2 / lam * D) (hD : D ≤ H + δ) :
    K ≤ (2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H) * (1 + δ) ∧
    A ≤ ((2 + 4 * C) * (2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H) + 2 * C ^ 2 + 16 * C * Γ) * (1 + δ) := by
  have hc : 0 < 2 + 4 * C := by linarith
  have h4 := h3 (1 / (2 + 4 * C)) (by positivity)
  have h5 : A + 8 * (C * δ * Γ) ≤ (2 + 4 * C) * K + (2 * C ^ 2 + 24 * (C * δ * Γ)) := by nlinarith
  have hCΓ : 0 ≤ C * δ * Γ := by positivity
  have h6 : 1 / (2 + 4 * C) / 2 * (A + 8 * (C * δ * Γ)) ≤ K / 2 + (2 * C ^ 2 + 24 * (C * δ * Γ)) / 2 := by
    calc _ ≤ 1 / (2 + 4 * C) / 2 * ((2 + 4 * C) * K + (2 * C ^ 2 + 24 * (C * δ * Γ))) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = K / 2 + 1 / (2 + 4 * C) * ((2 * C ^ 2 + 24 * (C * δ * Γ)) / 2) := by field_simp
      _ ≤ _ := by
          have h7 : 1 / (2 + 4 * C) ≤ 1 := by rw [div_le_one hc]; linarith
          have h8 : 0 ≤ (2 * C ^ 2 + 24 * (C * δ * Γ)) / 2 := by positivity
          nlinarith
  have h9 : 2 / (1 / (2 + 4 * C)) * D ≤ 2 * (2 + 4 * C) * (H * (1 + δ)) := by
    have h10 : 2 / (1 / (2 + 4 * C)) = 2 * (2 + 4 * C) := by field_simp
    rw [h10]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have hC2 : 0 ≤ 2 * C ^ 2 * δ := by positivity
  have hCG : 0 ≤ C * Γ := by positivity
  have hKb : K ≤ (2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H) * (1 + δ) := by nlinarith
  refine ⟨hKb, ?_⟩
  have h11 : (2 + 4 * C) * K ≤ (2 + 4 * C) * ((2 * C ^ 2 + 24 * C * Γ + 4 * (2 + 4 * C) * H) * (1 + δ)) :=
    mul_le_mul_of_nonneg_left hKb hc.le
  nlinarith

/-- **The bounds for the part above the Gaussian.** -/
theorem global (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {CK CA : ℝ}
    (hCK : CK = 2 * C ^ 2 + 24 * C * (gM g).toReal + 4 * (2 + 4 * C) * H₁)
    (hCA : CA = (2 + 4 * C) * CK + 2 * C ^ 2 + 16 * C * (gM g).toReal) :
    qK g f s t ≤ ENNReal.ofReal (CK * (1 + (t - s))) ∧ qA g f s t ≤ ENNReal.ofReal (CA * (1 + (t - s))) := by
  have hC := c.hC
  have hδ : 0 ≤ t - s := by linarith
  have hgf := c.gfin
  have hAf := c.qA_finite hs hst htT
  have hD := c.prod s t hs hst htT
  have hDf : totalProd f s t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hEf : ENNReal.ofReal (C * (t - s)) * gM g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf
  have hR : ∀ lam > (0 : ℝ), ENNReal.ofReal (lam / 2) * (qA g f s t + 8 * (ENNReal.ofReal (C * (t - s)) * gM g)) ≠ ⊤ :=
    fun lam _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hAf, ENNReal.mul_ne_top (by norm_num) hEf⟩)
  have hR2 : ∀ lam > (0 : ℝ), ENNReal.ofReal (2 / lam) * totalProd f s t ≠ ⊤ := fun lam _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDf
  have hKf : qK g f s t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hR 1 one_pos, hR2 1 one_pos⟩) (c.qK_le hs hst htT one_pos)
  have hJ := c.qJ_le (ε := 0) le_rfl hs hst htT (m := ENNReal.ofReal C) (fun r hr x =>
    (lintegral_mono fun y => indicator_le_self _ _ y).trans (c.top_mass' ⟨hs.trans hr.1, hr.2.trans htT⟩))
  rw [zero_mul, zero_mul, ENNReal.ofReal_zero, add_zero] at hJ
  have hCC : ENNReal.ofReal C * ENNReal.ofReal C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hCK' : 2 * (ENNReal.ofReal C * qK g f s t) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKf)
  have hJf : qJ g f s t ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hCC, hCK'⟩) hJ
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 0 ≤ C * (t - s) := by positivity
  have r1 : (qA g f s t).toReal ≤ 2 * (qK g f s t).toReal + 2 * (qJ g f s t).toReal + 16 * (C * (t - s) * (gM g).toReal) := by
    have h2K : 2 * qK g f s t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hKf
    have h2J : 2 * qJ g f s t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hJf
    have h16 : 16 * (ENNReal.ofReal (C * (t - s)) * gM g) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hEf
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h2K, h2J⟩, h16⟩) (c.qA_le hs hst htT)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h2K, h2J⟩) h16, ENNReal.toReal_add h2K h2J, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCδ] at h
    simpa using h
  have r2 : (qJ g f s t).toReal ≤ C * C + 2 * (C * (qK g f s t).toReal) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCC, hCK'⟩) hJ
    rw [ENNReal.toReal_add hCC hCK', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC0] at h
    simpa using h
  have r3 : ∀ lam > 0, (qK g f s t).toReal ≤ lam / 2 * ((qA g f s t).toReal + 8 * (C * (t - s) * (gM g).toReal)) +
      2 / lam * (totalProd f s t).toReal := by
    intro lam hlam
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR lam hlam, hR2 lam hlam⟩) (c.qK_le hs hst htT hlam)
    rw [ENNReal.toReal_add (hR lam hlam) (hR2 lam hlam), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hAf (ENNReal.mul_ne_top (by norm_num) hEf), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCδ, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
    simpa using h
  have r4 : (totalProd f s t).toReal ≤ H₁ + (t - s) :=
    ENNReal.toReal_le_of_le_ofReal (by linarith [c.hH]) hD
  obtain ⟨h5, h6⟩ := solve ENNReal.toReal_nonneg hC ENNReal.toReal_nonneg hδ c.hH r1 r2 r3 r4
  rw [← hCK] at h5 h6
  rw [← hCA] at h6
  exact ⟨(ENNReal.ofReal_toReal hKf) ▸ ENNReal.ofReal_le_ofReal h5, (ENNReal.ofReal_toReal hAf) ▸ ENNReal.ofReal_le_ofReal h6⟩

end Ctx

end StripTools

end GasFollowsEuler
