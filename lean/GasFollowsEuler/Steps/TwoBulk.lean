-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# The scale of the bulk (Section 7.1)

A few very fast particles can carry almost all the energy of a gas, so the temperature is not a good scale. The radius of the
smallest ball with three quarters of the mass is one. In the units of this ball every `f(v)` becomes a normal function, and
in Section 7 no constant depends on the norm of `f`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation TopologicalSpace

open scoped ENNReal Topology

/-! ### Definitions -/

/-- The functions `f(v) ≥ 0` in Section 7: measurable, and `‖f‖_p` is finite for some `p > 6`. No constant depends on this
number or on `p`. -/
def VelFin (f : Vec3 → ℝ) : Prop := ∃ p > (6 : ℝ), ∃ W : ℝ, VelAdm p W f

/-- The closed ball with the center `U` and the radius `r` is *full*: it contains at least `3/4` of the mass. -/
def IsFull (f : Vec3 → ℝ) (U : Vec3) (r : ℝ) : Prop := 3 / 4 * dens f ≤ ∫ v in Metric.closedBall U r, f v

/-- The radius `r_b` of the bulk, the smallest radius of a full ball. It is `0` in vacuum. -/
noncomputable def bulkRadius (f : Vec3 → ℝ) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ ∃ U, IsFull f U r}

/-- The centers of the full balls with the radius `r_b`. -/
def bulkCenters (f : Vec3 → ℝ) : Set Vec3 := {U | IsFull f U (bulkRadius f)}

/-- The first component of the center of the bulk. -/
noncomputable def bulkC₀ (f : Vec3 → ℝ) : ℝ := sInf ((fun U : Vec3 => U 0) '' bulkCenters f)

/-- The second component of the center of the bulk. -/
noncomputable def bulkC₁ (f : Vec3 → ℝ) : ℝ := sInf ((fun U : Vec3 => U 1) '' (bulkCenters f ∩ {U | U 0 = bulkC₀ f}))

/-- The third component of the center of the bulk. -/
noncomputable def bulkC₂ (f : Vec3 → ℝ) : ℝ :=
  sInf ((fun U : Vec3 => U 2) '' (bulkCenters f ∩ {U | U 0 = bulkC₀ f ∧ U 1 = bulkC₁ f}))

/-- The center `U_b` of the bulk: the first one in the lexicographic order among the centers of the full balls with the
radius `r_b`. -/
noncomputable def bulkCenter (f : Vec3 → ℝ) : Vec3 := !₂[bulkC₀ f, bulkC₁ f, bulkC₂ f]

/-- The function `g(w) = ρ⁻¹ r³ f(U + r w)` for any center `U` and any radius `r`. -/
noncomputable def rescale (U : Vec3) (r : ℝ) (f : Vec3 → ℝ) (w : Vec3) : ℝ := (dens f)⁻¹ * r ^ 3 * f (U + r • w)

/-- The function `g(w) = ρ⁻¹ r_b³ f(U_b + r_b w)`, that is, `f` in the units of its bulk. -/
noncomputable def bulkScale (f : Vec3 → ℝ) : Vec3 → ℝ := rescale (bulkCenter f) (bulkRadius f) f

/-- `g` is *normal*: its mass is one, the closed unit ball is full, and no ball with a radius less than one is full. -/
structure IsNormal (g : Vec3 → ℝ) : Prop where
  fin : VelFin g
  mass : dens g = 1
  full : IsFull g 0 1
  least : ∀ U : Vec3, ∀ r < (1 : ℝ), ¬ IsFull g U r

/-- `m₁ = ∫ |v| g dv`. -/
noncomputable def firstMoment (g : Vec3 → ℝ) : ℝ := ∫ v, ‖v‖ * g v

/-- `h[a|b] = a log (a / b) - a + b` with values in `[0, ∞]`: `h[0|b] = b`, and `h[a|0] = ∞` for `a > 0`. For positive
numbers it is `relDensity a b`. -/
noncomputable def relDensityENN (a b : ℝ) : ℝ≥0∞ :=
  if a ≤ 0 then ENNReal.ofReal b else if b ≤ 0 then ⊤ else ENNReal.ofReal (relDensity a b)

/-- The temperature of `M^♮`. -/
noncomputable def natTemp : ℝ :=
  sInf {θ : ℝ | 0 < θ ∧ ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 0 θ v ≤ 3 / 4}

/-- `M^♮`, the Maxwellian with the density one and the mean velocity zero for which the unit ball contains exactly `3/4` of
the mass. -/
noncomputable def natMax : Vec3 → ℝ := maxwellian 1 0 natTemp

/-! ### Functions with a finite norm -/

theorem VelFin.meas {f : Vec3 → ℝ} (hf : VelFin f) : Measurable f := by
  obtain ⟨_, _, _, h⟩ := hf
  exact h.meas

theorem VelFin.nonneg {f : Vec3 → ℝ} (hf : VelFin f) (v : Vec3) : 0 ≤ f v := by
  obtain ⟨_, _, _, h⟩ := hf
  exact h.nonneg v

/-! ### Proofs: the norm and the mass in balls -/

lemma tb_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

/-- The pointwise form of the norm. -/
theorem VelFin.ae_decay {f : Vec3 → ℝ} (hf : VelFin f) :
    ∃ p > (6 : ℝ), ∃ B > (0 : ℝ), ∀ᵐ v, f v ≤ B * ang v ^ (-p) := by
  obtain ⟨p, hp, W, h⟩ := hf
  refine ⟨p, hp, max W 1, by positivity, ?_⟩
  have hle : ∀ᵐ v : Vec3, ENNReal.ofReal (ang v ^ p * |f v|) ≤ weightedSupENNVel p f :=
    ae_le_essSup (by isBoundedDefault)
  filter_upwards [hle] with v hv
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ max W 1)).mp
    (hv.trans (h.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left W 1))))
  rw [abs_of_nonneg (h.nonneg v)] at h1
  have ha : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ ha]
  linarith

theorem tb_ae_le {f : Vec3 → ℝ} (hf : VelFin f) : ∃ B > (0 : ℝ), ∀ᵐ v, f v ≤ B := by
  obtain ⟨p, hp, B, hB, h⟩ := hf.ae_decay
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with v hv
  refine hv.trans (mul_le_of_le_one_right hB.le ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)

private lemma tb_int_of_le {F : Vec3 → ℝ} (hF : Measurable F) {a K : ℝ} (ha : 3 < a)
    (h : ∀ᵐ v, |F v| ≤ K * ang v ^ (-a)) : Integrable F :=
  ((integrable_ang_rpow_neg ha).const_mul K).mono' hF.aestronglyMeasurable
    (by filter_upwards [h] with v hv; simpa [Real.norm_eq_abs] using hv)

theorem tb_ang_cube {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v => ang v ^ 3 * f v := by
  obtain ⟨p, hp, B, hB, h⟩ := hf.ae_decay
  refine tb_int_of_le ((tb_ang_meas.pow_const 3).mul hf.meas) (a := p - 3) (K := B) (by linarith) ?_
  filter_upwards [h] with v hv
  have hp3 : 0 < ang v ^ 3 := pow_pos (ang_pos v) 3
  rw [abs_of_nonneg (mul_nonneg hp3.le (hf.nonneg v))]
  calc ang v ^ 3 * f v ≤ ang v ^ 3 * (B * ang v ^ (-p)) := mul_le_mul_of_nonneg_left hv hp3.le
    _ = B * ang v ^ (-(p - 3)) := by
        rw [show -(p - 3) = ((3 : ℕ) : ℝ) + -p by push_cast; ring, Real.rpow_add (ang_pos v), Real.rpow_natCast]
        ring

theorem tb_int {f : Vec3 → ℝ} (hf : VelFin f) : Integrable f := by
  refine (tb_ang_cube hf).mono' hf.meas.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg v)]
  exact le_mul_of_one_le_left (hf.nonneg v) (one_le_pow₀ (one_le_ang v))

theorem tb_log_ang {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v => ang v ^ 2 * Real.log (ang v) * f v := by
  refine (tb_ang_cube hf).mono'
    (((tb_ang_meas.pow_const 2).mul (Real.measurable_log.comp tb_ang_meas)).mul hf.meas).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h1 := one_le_ang v
  have hl : 0 ≤ Real.log (ang v) := Real.log_nonneg h1
  have hl2 : Real.log (ang v) ≤ ang v := (Real.log_le_sub_one_of_pos (ang_pos v)).trans (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hl) (hf.nonneg v))]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
  calc ang v ^ 2 * Real.log (ang v) ≤ ang v ^ 2 * ang v := mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = ang v ^ 3 := by ring

/-- `x |log x| ≤ 6 x^{5/6} + x log⁺ B` for `0 ≤ x ≤ B`. -/
private lemma tb_xlog {x B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hB : 1 ≤ B) :
    |x * Real.log x| ≤ 6 * x ^ (5 / 6 : ℝ) + Real.log B * x := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  rcases le_or_gt x 1 with h1 | h1
  · have h := Real.abs_log_mul_self_rpow_lt x (1 / 6) hx0 h1 (by norm_num)
    have hx56 : 0 < x ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have he : x * Real.log x = x ^ (5 / 6 : ℝ) * (Real.log x * x ^ (1 / 6 : ℝ)) := by
      have : x = x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      calc x * Real.log x = (x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ)) * Real.log x := by rw [← this]
        _ = _ := by ring
    rw [he, abs_mul, abs_of_pos hx56]
    have : |Real.log x * x ^ (1 / 6 : ℝ)| ≤ 6 := by
      refine h.le.trans (by norm_num)
    nlinarith [mul_nonneg hlB hx0.le]
  · have hl : 0 ≤ Real.log x := Real.log_nonneg h1.le
    rw [abs_of_nonneg (mul_nonneg hx0.le hl)]
    have := Real.log_le_log hx0 hxB
    have hx56 : 0 < x ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
    nlinarith

theorem tb_mul_log {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v => ang v ^ 2 * (f v * Real.log (f v)) := by
  obtain ⟨p, hp, B, hB, h⟩ := hf.ae_decay
  set A := max B 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have h1 : Integrable fun v : Vec3 => 6 * A * ang v ^ (-(p * (5 / 6) - 2)) :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  have h2 : Integrable fun v : Vec3 => Real.log A * (ang v ^ 3 * f v) := (tb_ang_cube hf).const_mul _
  refine (h1.add h2).mono'
    ((tb_ang_meas.pow_const 2).mul (hf.meas.mul (Real.measurable_log.comp hf.meas))).aestronglyMeasurable ?_
  filter_upwards [h] with v hv
  have ha := ang_pos v
  have ha1 := one_le_ang v
  have hf0 := hf.nonneg v
  have hvA : f v ≤ A * ang v ^ (-p) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.le _))
  have hfA : f v ≤ A := hvA.trans
    (mul_le_of_le_one_right hA0.le (Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)))
  have hlog := tb_xlog hf0 hfA hA1
  have h56 : f v ^ (5 / 6 : ℝ) ≤ A * ang v ^ (-(p * (5 / 6))) := by
    calc f v ^ (5 / 6 : ℝ) ≤ (A * ang v ^ (-p)) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow hf0 hvA (by norm_num)
      _ = A ^ (5 / 6 : ℝ) * ang v ^ (-(p * (5 / 6))) := by
          rw [Real.mul_rpow hA0.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le]; ring_nf
      _ ≤ A * ang v ^ (-(p * (5 / 6))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha.le _)
          calc A ^ (5 / 6 : ℝ) ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
            _ = A := Real.rpow_one A
  have hsplit : ang v ^ (-(p * (5 / 6) - 2)) = ang v ^ 2 * ang v ^ (-(p * (5 / 6))) := by
    rw [show -(p * (5 / 6) - 2) = ((2 : ℕ) : ℝ) + -(p * (5 / 6)) by push_cast; ring, Real.rpow_add ha, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ang v ^ 2)]
  change _ ≤ 6 * A * ang v ^ (-(p * (5 / 6) - 2)) + Real.log A * (ang v ^ 3 * f v)
  rw [hsplit]
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h23 : ang v ^ 2 * f v ≤ ang v ^ 3 * f v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (by norm_num)) hf0
  calc ang v ^ 2 * |f v * Real.log (f v)|
      ≤ ang v ^ 2 * (6 * (A * ang v ^ (-(p * (5 / 6)))) + Real.log A * f v) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h23 hlA]

/-! mass in balls -/

theorem tb_integrable {f : Vec3 → ℝ} (hρ : 0 < dens f) : Integrable f := by
  by_contra h
  rw [dens, integral_undef h] at hρ
  exact lt_irrefl _ hρ

theorem tb_mass_mono {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hi : Integrable f) {U U' : Vec3} {r r' : ℝ}
    (h : Metric.closedBall U r ⊆ Metric.closedBall U' r') :
    ∫ v in Metric.closedBall U r, f v ≤ ∫ v in Metric.closedBall U' r', f v :=
  setIntegral_mono_set hi.integrableOn (ae_of_all _ h0) (ae_of_all _ fun _ hv => h hv)

/-- The mass in a ball is a continuous function of the radius. -/
theorem tb_mass_continuous {f : Vec3 → ℝ} (hi : Integrable f) (U : Vec3) :
    Continuous fun r : ℝ => ∫ v in Metric.closedBall U r, f v := by
  have he : (fun r : ℝ => ∫ v in Metric.closedBall U r, f v) =
      fun r : ℝ => ∫ v, (Metric.closedBall U r).indicator f v := by
    funext r
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
  rw [he, continuous_iff_continuousAt]
  intro r₀
  refine continuousAt_of_dominated (bound := fun v => ‖f v‖)
    (Eventually.of_forall fun r => (hi.indicator Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun v => norm_indicator_le_norm_self _ _) hi.norm ?_
  have hnull : volume (Metric.sphere U r₀) = 0 := Measure.addHaar_sphere _ _ _
  have hae : ∀ᵐ v : Vec3, v ∉ Metric.sphere U r₀ := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hae] with v hv
  have hne : dist v U ≠ r₀ := fun h => hv h
  rcases lt_or_gt_of_ne hne with h | h
  · have hev : (fun r : ℝ => (Metric.closedBall U r).indicator f v) =ᶠ[𝓝 r₀] fun _ => f v := by
      filter_upwards [lt_mem_nhds h] with r hr
      exact indicator_of_mem (Metric.mem_closedBall.mpr hr.le) f
    exact continuousAt_const.congr hev.symm
  · have hev : (fun r : ℝ => (Metric.closedBall U r).indicator f v) =ᶠ[𝓝 r₀] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with r hr
      exact indicator_of_notMem (fun hm => absurd (Metric.mem_closedBall.mp hm) (not_le.mpr hr)) f
    exact continuousAt_const.congr hev.symm

theorem tb_mass_tendsto {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hi : Integrable f) (U : Vec3) :
    Tendsto (fun n : ℕ => ∫ v in Metric.closedBall U (n : ℝ), f v) atTop (𝓝 (dens f)) := by
  have hun : (⋃ n : ℕ, Metric.closedBall U (n : ℝ)) = univ := Metric.iUnion_closedBall_nat U
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f) (s := fun n : ℕ => Metric.closedBall U (n : ℝ))
    (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun a b hab => Metric.closedBall_subset_closedBall (by exact_mod_cast hab)) hi.integrableOn
  rwa [hun, setIntegral_univ] at h

/-- The compactness of the full balls. -/
theorem tb_compact_full {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) {r : ℝ} {U : ℕ → Vec3} {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 r)) (hU : ∀ n, IsFull f (U n) (s n)) :
    ∃ V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 V) ∧ IsFull f V r := by
  have hi := tb_integrable hρ
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 3 / 4 * dens f < ∫ v in Metric.closedBall (0 : Vec3) (L : ℝ), f v :=
    ((tb_mass_tendsto h0 hi 0).eventually (lt_mem_nhds (by linarith))).exists
  obtain ⟨S, hS⟩ := hs.bddAbove_range
  have hmeet : ∀ n, ‖U n‖ ≤ L + S := by
    intro n
    by_contra! hn
    have hsn : s n ≤ S := hS ⟨n, rfl⟩
    have hdis : Disjoint (Metric.closedBall (0 : Vec3) (L : ℝ)) (Metric.closedBall (U n) (s n)) := by
      refine Metric.closedBall_disjoint_closedBall ?_
      rw [dist_zero_left]
      linarith
    have hsum : (∫ v in Metric.closedBall (0 : Vec3) (L : ℝ) ∪ Metric.closedBall (U n) (s n), f v) ≤ dens f :=
      setIntegral_le_integral hi (ae_of_all _ h0)
    rw [setIntegral_union hdis Metric.isClosed_closedBall.measurableSet hi.integrableOn hi.integrableOn] at hsum
    have := hU n
    unfold IsFull at this
    linarith
  obtain ⟨V, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Vec3) (L + S)).tendsto_subseq
    (x := U) (fun n => by simpa using hmeet n)
  refine ⟨V, φ, hφ, hlim, ?_⟩
  have hc := (tb_mass_continuous hi V).tendsto r
  refine ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi r))) ?_
  filter_upwards [self_mem_nhdsWithin] with r' hr'
  have hd : Tendsto (fun n => dist (U (φ n)) V + s (φ n)) atTop (𝓝 (0 + r)) :=
    ((tendsto_iff_dist_tendsto_zero.mp hlim)).add (hs.comp hφ.tendsto_atTop)
  rw [zero_add] at hd
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hr')).exists
  refine (hU (φ n)).trans (tb_mass_mono h0 hi ?_)
  exact Metric.closedBall_subset_closedBall' (by linarith)

theorem tb_radii_nonempty {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) :
    {r : ℝ | 0 ≤ r ∧ ∃ U, IsFull f U r}.Nonempty := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 3 / 4 * dens f < ∫ v in Metric.closedBall (0 : Vec3) (L : ℝ), f v :=
    ((tb_mass_tendsto h0 (tb_integrable hρ) 0).eventually (lt_mem_nhds (by linarith))).exists
  exact ⟨L, by positivity, 0, hL.le⟩

theorem tb_radii_bdd (f : Vec3 → ℝ) : BddBelow {r : ℝ | 0 ≤ r ∧ ∃ U, IsFull f U r} := ⟨0, fun _ h => h.1⟩

theorem tb_exists_full {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) : ∃ U, IsFull f U (bulkRadius f) := by
  obtain ⟨s, -, hs, hmem⟩ := exists_seq_tendsto_sInf (tb_radii_nonempty h0 hρ) (tb_radii_bdd f)
  choose _ U hU using hmem
  obtain ⟨V, _, _, _, hV⟩ := tb_compact_full h0 hρ hs hU
  exact ⟨V, hV⟩

theorem tb_radius_nonneg (f : Vec3 → ℝ) : 0 ≤ bulkRadius f := Real.sInf_nonneg fun _ h => h.1

theorem tb_radius_pos {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) : 0 < bulkRadius f := by
  refine lt_of_le_of_ne (tb_radius_nonneg f) fun h => ?_
  obtain ⟨U, hU⟩ := tb_exists_full h0 hρ
  rw [← h, IsFull, Metric.closedBall_zero, setIntegral_measure_zero _ (by simp)] at hU
  linarith

theorem tb_not_full {f : Vec3 → ℝ} (hρ : 0 < dens f) {r : ℝ} (hr : r < bulkRadius f) (U : Vec3) : ¬ IsFull f U r := by
  intro h
  rcases le_or_gt 0 r with h1 | h1
  · exact absurd (csInf_le (tb_radii_bdd f) ⟨h1, U, h⟩) (not_le.mpr hr)
  · rw [IsFull, Metric.closedBall_eq_empty.mpr h1, setIntegral_empty] at h
    linarith

theorem tb_radius_le {f : Vec3 → ℝ} {r : ℝ} (hr : 0 ≤ r) {U : Vec3} (hU : IsFull f U r) : bulkRadius f ≤ r :=
  csInf_le (tb_radii_bdd f) ⟨hr, U, hU⟩

theorem tb_centers_compact {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) : IsCompact (bulkCenters f) := by
  refine IsSeqCompact.isCompact fun U hU => ?_
  obtain ⟨V, φ, hφ, hlim, hV⟩ := tb_compact_full h0 hρ (tendsto_const_nhds (x := bulkRadius f)) hU
  exact ⟨V, hV, φ, hφ, hlim⟩

lemma tb_coord_cont (i : Fin 3) : Continuous fun U : Vec3 => U i := by fun_prop

/-- The minimum of a coordinate over a compact set is attained. -/
lemma tb_min {K : Set Vec3} (hK : IsCompact K) (hne : K.Nonempty) (i : Fin 3) :
    ∃ U ∈ K, U i = sInf ((fun U : Vec3 => U i) '' K) := by
  obtain ⟨U, hU, h⟩ := (hK.image (tb_coord_cont i)).sInf_mem (hne.image _)
  exact ⟨U, hU, h⟩

theorem tb_center_mem {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) : bulkCenter f ∈ bulkCenters f := by
  have hK := tb_centers_compact h0 hρ
  have hne : (bulkCenters f).Nonempty := tb_exists_full h0 hρ
  obtain ⟨U₀, hU₀, h₀⟩ := tb_min hK hne 0
  have hK₁ : IsCompact (bulkCenters f ∩ {U | U 0 = bulkC₀ f}) :=
    hK.inter_right (isClosed_eq (tb_coord_cont 0) continuous_const)
  obtain ⟨U₁, hU₁, h₁⟩ := tb_min hK₁ ⟨U₀, hU₀, h₀⟩ 1
  have hK₂ : IsCompact (bulkCenters f ∩ {U | U 0 = bulkC₀ f ∧ U 1 = bulkC₁ f}) :=
    hK.inter_right ((isClosed_eq (tb_coord_cont 0) continuous_const).inter (isClosed_eq (tb_coord_cont 1) continuous_const))
  obtain ⟨U₂, hU₂, h₂⟩ := tb_min hK₂ ⟨U₁, hU₁.1, hU₁.2, h₁⟩ 2
  have he : U₂ = bulkCenter f := by
    ext i
    fin_cases i
    · exact hU₂.2.1
    · exact hU₂.2.2
    · exact h₂
  exact he ▸ hU₂.1

/-! ### Proofs: the change of the units -/

private lemma tb_affine (U : Vec3) {r : ℝ} (hr : 0 < r) (G : Vec3 → ℝ) :
    ∫ v, G v = r ^ 3 * ∫ w, G (U + r • w) := by
  have h1 : ∫ w : Vec3, (fun x => G (U + x)) (r • w) = |(r ^ Module.finrank ℝ Vec3)⁻¹| • ∫ x, G (U + x) :=
    Measure.integral_comp_smul volume (fun x => G (U + x)) r
  have h2 : ∫ x : Vec3, G (U + x) = ∫ x, G x := integral_add_left_eq_self G U
  have h3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [h2, h3, abs_of_pos (by positivity), smul_eq_mul] at h1
  change _ = r ^ 3 * ∫ w : Vec3, (fun x => G (U + x)) (r • w)
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem tb_affine_lintegral (U : Vec3) {r : ℝ} (hr : 0 < r) (G : Vec3 → ℝ≥0∞) :
    ∫⁻ v, G v = ENNReal.ofReal (r ^ 3) * ∫⁻ w, G (U + r • w) := by
  have h3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  have hme : MeasurableEmbedding fun w : Vec3 => r • w :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have h1 : ∫⁻ x : Vec3, G (U + x) = ∫⁻ x, G x := lintegral_add_left_eq_self G U
  have h2 := hme.lintegral_map (μ := (volume : Measure Vec3)) (fun x => G (U + x))
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, h1, h3, abs_of_pos (by positivity),
    smul_eq_mul] at h2
  rw [← h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

private lemma tb_affine_ae (U : Vec3) {r : ℝ} (hr : 0 < r) {P : Vec3 → Prop} (h : ∀ᵐ v, P v) :
    ∀ᵐ w, P (U + r • w) := by
  have h1 : ∀ᵐ x : Vec3, P (U + x) := (measurePreserving_add_left volume U).quasiMeasurePreserving.ae h
  have h2 : volume ((fun w : Vec3 => r • w) ⁻¹' {x | ¬ P (U + x)}) = 0 := by
    rw [Measure.addHaar_preimage_smul volume hr.ne', show volume {x : Vec3 | ¬ P (U + x)} = 0 from h1, mul_zero]
  exact h2

theorem tb_integral_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) (φ : Vec3 → ℝ) :
    ∫ v, φ v * f v = dens f * ∫ w, φ (U + r • w) * rescale U r f w := by
  rw [tb_affine U hr, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [rescale]
  field_simp

theorem tb_rescale_nonneg {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r)
    (w : Vec3) : 0 ≤ rescale U r f w :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) (by positivity)) (h0 _)

theorem tb_dens_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    dens (rescale U r f) = 1 := by
  have h := tb_integral_rescale hρ U hr fun _ => 1
  simp only [one_mul] at h
  exact (mul_eq_left₀ hρ.ne').mp h.symm

theorem tb_mass_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) (V : Vec3) (s : ℝ) :
    ∫ v in Metric.closedBall (U + r • V) (r * s), f v = dens f * ∫ w in Metric.closedBall V s, rescale U r f w := by
  have h := tb_integral_rescale hρ U hr ((Metric.closedBall (U + r • V) (r * s)).indicator fun _ => 1)
  have hmem : ∀ w : Vec3, U + r • w ∈ Metric.closedBall (U + r • V) (r * s) ↔ w ∈ Metric.closedBall V s := by
    intro w
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_iff_right₀ hr
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  calc _ = ∫ v, (Metric.closedBall (U + r • V) (r * s)).indicator (fun _ => (1 : ℝ)) v * f v := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        by_cases hv : v ∈ Metric.closedBall (U + r • V) (r * s) <;> simp [hv]
    _ = _ := h
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        by_cases hw : w ∈ Metric.closedBall V s
        · simp only [indicator_of_mem ((hmem w).mpr hw), indicator_of_mem hw, one_mul]
        · simp only [indicator_of_notMem (fun h => hw ((hmem w).mp h)), indicator_of_notMem hw, zero_mul]

theorem tb_full_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) (V : Vec3) (s : ℝ) :
    IsFull (rescale U r f) V s ↔ IsFull f (U + r • V) (r * s) := by
  rw [IsFull, IsFull, tb_mass_rescale hρ U hr, tb_dens_rescale hρ U hr, mul_comm (3 / 4 : ℝ) (dens f),
    mul_le_mul_iff_right₀ hρ, mul_one]

theorem tb_velFin_rescale {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    VelFin (rescale U r f) := by
  obtain ⟨p, hp, B, hB, h⟩ := hf.ae_decay
  set A : ℝ := 1 + (‖U‖ + 1) / r with hA
  have hA0 : 0 < A := by positivity
  refine ⟨p, hp, (dens f)⁻¹ * r ^ 3 * (A ^ p * B), ?_, tb_rescale_nonneg hf.nonneg hρ U hr, ?_⟩
  · exact (hf.meas.comp (by fun_prop : Measurable fun w : Vec3 => U + r • w)).const_mul _
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [tb_affine_ae U hr h] with w hw
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (tb_rescale_nonneg hf.nonneg hρ U hr w)]
    have hx := ang_pos (U + r • w)
    have hle : ang w ≤ A * ang (U + r • w) := by
      have h1 : ang w ≤ 1 + ‖w‖ := by
        nlinarith [ang_sq w, ang_pos w, norm_nonneg w]
      have h2 : r * ‖w‖ ≤ ‖U + r • w‖ + ‖U‖ := by
        have := norm_sub_le (U + r • w) U
        rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at this
      have h3 : ‖w‖ ≤ (‖U + r • w‖ + ‖U‖) / r := by rw [le_div_iff₀ hr]; linarith
      have h4 : (‖U + r • w‖ + ‖U‖) / r ≤ (‖U‖ + 1) / r * ang (U + r • w) := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hr.le
        nlinarith [norm_le_ang (U + r • w), one_le_ang (U + r • w), norm_nonneg U]
      rw [hA]
      nlinarith [one_le_ang (U + r • w)]
    have hpow : ang w ^ p ≤ A ^ p * ang (U + r • w) ^ p := by
      rw [← Real.mul_rpow hA0.le hx.le]
      exact Real.rpow_le_rpow (ang_pos w).le hle (by linarith)
    have hB' : ang (U + r • w) ^ p * f (U + r • w) ≤ B := by
      calc _ ≤ ang (U + r • w) ^ p * (B * ang (U + r • w) ^ (-p)) :=
            mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hx.le _)
        _ = B * (ang (U + r • w) ^ p * ang (U + r • w) ^ (-p)) := by ring
        _ = B := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
    have hc : 0 ≤ (dens f)⁻¹ * r ^ 3 := by positivity
    calc ang w ^ p * rescale U r f w = (dens f)⁻¹ * r ^ 3 * (ang w ^ p * f (U + r • w)) := by
          rw [rescale]; ring
      _ ≤ (dens f)⁻¹ * r ^ 3 * (A ^ p * B) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          calc ang w ^ p * f (U + r • w) ≤ A ^ p * ang (U + r • w) ^ p * f (U + r • w) :=
                mul_le_mul_of_nonneg_right hpow (hf.nonneg _)
            _ = A ^ p * (ang (U + r • w) ^ p * f (U + r • w)) := by ring
            _ ≤ A ^ p * B := mul_le_mul_of_nonneg_left hB' (Real.rpow_nonneg hA0.le _)

theorem tb_normal {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) : IsNormal (bulkScale f) := by
  have hr := tb_radius_pos hf.nonneg hρ
  refine ⟨tb_velFin_rescale hf hρ _ hr, tb_dens_rescale hρ _ hr, ?_, fun V s hs hV => ?_⟩
  · rw [bulkScale, tb_full_rescale hρ _ hr, smul_zero, add_zero, mul_one]
    exact tb_center_mem hf.nonneg hρ
  · rw [bulkScale, tb_full_rescale hρ _ hr] at hV
    refine tb_not_full hρ ?_ _ hV
    nlinarith

/-! the entropy production -/

private lemma tb_diss_scale {c : ℝ} (hc : 0 < c) (y z : ℝ) :
    dissipTerm (c * y) (c * z) = ENNReal.ofReal c * dissipTerm y z := by
  have hy : c * y = 0 ↔ y = 0 := by simp [hc.ne']
  have hz : c * z = 0 ↔ z = 0 := by simp [hc.ne']
  have hy' : c * y ≤ 0 ↔ y ≤ 0 := by
    rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc]
  have hz' : c * z ≤ 0 ↔ z ≤ 0 := by
    rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc]
  unfold dissipTerm
  simp only [hy, hz, hy', hz']
  split_ifs with h1 h2
  · simp
  · rw [ENNReal.mul_top (by simpa using hc)]
  · rw [← ENNReal.ofReal_mul hc.le, mul_div_mul_left _ _ hc.ne']
    congr 1
    ring

theorem tb_entProd_rescale {f : Vec3 → ℝ} (_h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    entProd f = ENNReal.ofReal (dens f ^ 2 * r) * entProd (rescale U r f) := by
  set c : ℝ := dens f ^ 2 * (r ^ 6)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hprod : ∀ a b : Vec3, f (U + r • a) * f (U + r • b) = c * (rescale U r f a * rescale U r f b) := by
    intro a b
    rw [hc]
    simp only [rescale]
    field_simp
  have hnorm : ∀ a b : Vec3, ‖(U + r • a) - (U + r • b)‖ = r * ‖a - b‖ := by
    intro a b
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hv : ∀ a b σ : Vec3, vPost (U + r • a) (U + r • b) σ = U + r • vPost a b σ := by
    intro a b σ
    unfold vPost
    rw [hnorm]
    module
  have hw : ∀ a b σ : Vec3, wPost (U + r • a) (U + r • b) σ = U + r • wPost a b σ := by
    intro a b σ
    unfold wPost
    rw [hnorm]
    module
  have hcr : ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r * c)) =
      ENNReal.ofReal (dens f ^ 2 * r) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hc]
    congr 1
    field_simp
  have hpoint : ∀ (a b : Vec3) (σ : Sphere2),
      ENNReal.ofReal ‖(U + r • a) - (U + r • b)‖ * dissipTerm (f (U + r • a) * f (U + r • b))
        (f (vPost (U + r • a) (U + r • b) σ.1) * f (wPost (U + r • a) (U + r • b) σ.1)) =
      ENNReal.ofReal (r * c) * (ENNReal.ofReal ‖a - b‖ * dissipTerm (rescale U r f a * rescale U r f b)
        (rescale U r f (vPost a b σ.1) * rescale U r f (wPost a b σ.1))) := by
    intro a b σ
    rw [hv, hw, hprod, hprod, tb_diss_scale hc0, hnorm, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul hr.le]
    ring
  have hK : ∀ a b : Vec3, (∫⁻ σ : Sphere2, ENNReal.ofReal ‖(U + r • a) - (U + r • b)‖ *
      dissipTerm (f (U + r • a) * f (U + r • b))
        (f (vPost (U + r • a) (U + r • b) σ.1) * f (wPost (U + r • a) (U + r • b) σ.1)) ∂sphereProb) =
      ENNReal.ofReal (r * c) * ∫⁻ σ : Sphere2, ENNReal.ofReal ‖a - b‖ * dissipTerm (rescale U r f a * rescale U r f b)
        (rescale U r f (vPost a b σ.1) * rescale U r f (wPost a b σ.1)) ∂sphereProb := by
    intro a b
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun σ => hpoint a b σ
  unfold entProd
  rw [tb_affine_lintegral U hr, ← hcr]
  have hin : ∀ a : Vec3, (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖(U + r • a) - w‖ *
      dissipTerm (f (U + r • a) * f w)
        (f (vPost (U + r • a) w σ.1) * f (wPost (U + r • a) w σ.1)) ∂sphereProb) =
      (ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (r * c)) * ∫⁻ b : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖a - b‖ * dissipTerm (rescale U r f a * rescale U r f b)
          (rescale U r f (vPost a b σ.1) * rescale U r f (wPost a b σ.1)) ∂sphereProb := by
    intro a
    rw [tb_affine_lintegral U hr, mul_assoc, lintegral_congr fun b => hK a b,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr hin, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  ring

/-! ### Proofs: normal functions and the entropy production -/

theorem tb_nball {g : Vec3 → ℝ} (hg : IsNormal g) : 3 / 4 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, g v := by
  have h := hg.full
  rwa [IsFull, hg.mass, mul_one] at h

theorem tb_nsmall {g : Vec3 → ℝ} (hg : IsNormal g) (U : Vec3) {r : ℝ} (hr : r < 1) :
    ∫ v in Metric.closedBall U r, g v < 3 / 4 := by
  have h := hg.least U r hr
  rwa [IsFull, hg.mass, mul_one, not_le] at h

private lemma tb_nint {g : Vec3 → ℝ} (hg : IsNormal g) : Integrable g := tb_int hg.fin

theorem tb_norm_int {g : Vec3 → ℝ} (hf : VelFin g) : Integrable fun v => ‖v‖ * g v := by
  refine (tb_ang_cube hf).mono' ((measurable_norm.mul hf.meas).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg v) (hf.nonneg v))]
  refine mul_le_mul_of_nonneg_right ((norm_le_ang v).trans ?_) (hf.nonneg v)
  exact le_self_pow₀ (one_le_ang v) (by norm_num)

/-- The integrand of the collision frequency is integrable. -/
theorem tb_nu_int {g : Vec3 → ℝ} (hf : VelFin g) (v : Vec3) : Integrable fun w => ‖v - w‖ * g w := by
  have h := ((tb_int hf).const_mul ‖v‖).add (tb_norm_int hf)
  refine h.mono' (((measurable_const.sub measurable_id).norm.mul hf.meas).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hf.nonneg w))]
  change _ ≤ ‖v‖ * g w + ‖w‖ * g w
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le v w) (hf.nonneg w)

theorem tb_nu_lower {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : 1 / 8 ≤ nu g v := by
  have hi := tb_nint hg
  have hB : MeasurableSet (Metric.closedBall v (1 / 2 : ℝ)) := Metric.isClosed_closedBall.measurableSet
  have h1 : (∫ w in Metric.closedBall v (1 / 2 : ℝ), g w) + ∫ w in (Metric.closedBall v (1 / 2 : ℝ))ᶜ, g w = 1 := by
    rw [integral_add_compl hB hi]
    exact hg.mass
  have h2 := tb_nsmall hg v (show (1 / 2 : ℝ) < 1 by norm_num)
  have h3 : ∫ w in (Metric.closedBall v (1 / 2 : ℝ))ᶜ, (1 / 2 : ℝ) * g w ≤
      ∫ w in (Metric.closedBall v (1 / 2 : ℝ))ᶜ, ‖v - w‖ * g w := by
    refine setIntegral_mono_on (hi.const_mul _).integrableOn (tb_nu_int hg.fin v).integrableOn hB.compl fun w hw => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hg.fin.nonneg w)
    have : ¬ dist w v ≤ 1 / 2 := hw
    rw [← dist_eq_norm, dist_comm]
    linarith
  have h4 : ∫ w in (Metric.closedBall v (1 / 2 : ℝ))ᶜ, ‖v - w‖ * g w ≤ nu g v :=
    setIntegral_le_integral (tb_nu_int hg.fin v)
      (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (hg.fin.nonneg w))
  rw [integral_const_mul] at h3
  linarith

theorem tb_nu_nonneg {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (v : Vec3) : 0 ≤ nu g v :=
  integral_nonneg fun w => mul_nonneg (norm_nonneg _) (h0 w)

theorem tb_nu_lower_norm {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : 3 / 4 * (‖v‖ - 1) ≤ nu g v := by
  rcases le_or_gt ‖v‖ 1 with h | h
  · exact le_trans (by linarith) (tb_nu_nonneg hg.fin.nonneg v)
  have hi := tb_nint hg
  have hB : MeasurableSet (Metric.closedBall (0 : Vec3) 1) := Metric.isClosed_closedBall.measurableSet
  have h3 : ∫ w in Metric.closedBall (0 : Vec3) 1, (‖v‖ - 1) * g w ≤
      ∫ w in Metric.closedBall (0 : Vec3) 1, ‖v - w‖ * g w := by
    refine setIntegral_mono_on (hi.const_mul _).integrableOn (tb_nu_int hg.fin v).integrableOn hB fun w hw => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hg.fin.nonneg w)
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    have := norm_sub_norm_le v w
    linarith
  have h4 : ∫ w in Metric.closedBall (0 : Vec3) 1, ‖v - w‖ * g w ≤ nu g v :=
    setIntegral_le_integral (tb_nu_int hg.fin v)
      (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (hg.fin.nonneg w))
  rw [integral_const_mul] at h3
  have h5 := mul_le_mul_of_nonneg_left (tb_nball hg) (show 0 ≤ ‖v‖ - 1 by linarith)
  linarith

theorem tb_nu_upper {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : nu g v ≤ ‖v‖ + firstMoment g := by
  have hi := tb_nint hg
  have h := integral_mono (tb_nu_int hg.fin v) ((hi.const_mul ‖v‖).add (tb_norm_int hg.fin)) fun w => by
    change ‖v - w‖ * g w ≤ ‖v‖ * g w + ‖w‖ * g w
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le v w) (hg.fin.nonneg w)
  have he : ∫ w, ((fun w => ‖v‖ * g w) + fun w => ‖w‖ * g w) w = ‖v‖ + firstMoment g := by
    rw [integral_add' (hi.const_mul ‖v‖) (tb_norm_int hg.fin), integral_const_mul]
    have : ∫ w, g w = 1 := hg.mass
    rw [this, mul_one, firstMoment]
  rw [he] at h
  exact h

theorem tb_nu_lower_ang {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : ang v / 16 ≤ nu g v := by
  have h1 := tb_nu_lower hg v
  have h2 := tb_nu_lower_norm hg v
  have h3 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  rcases le_or_gt ‖v‖ (3 / 2) with h | h
  · have h4 : ang v ≤ 2 := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
    linarith
  · linarith

/-! ### `h[a|b]` -/

theorem tb_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℝ) :
    ENNReal.ofReal (l * a - (Real.exp l - 1) * b) ≤ relDensityENN a b := by
  unfold relDensityENN
  split_ifs with h1 h2
  · have : a = 0 := le_antisymm h1 ha
    subst this
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg (Real.exp_pos l).le hb]
  · exact le_top
  · push Not at h1 h2
    refine ENNReal.ofReal_le_ofReal ?_
    unfold relDensity
    have h := Real.add_one_le_exp (l - Real.log (a / b))
    rw [Real.exp_sub, Real.exp_log (div_pos h1 h2)] at h
    have h3 := mul_le_mul_of_nonneg_left h ha
    have h4 : a * (Real.exp l / (a / b)) = Real.exp l * b := by field_simp
    rw [h4] at h3
    nlinarith

theorem tb_add_swap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relDensityENN a b + relDensityENN b a = dissipTerm a b := by
  rcases ha.eq_or_lt with rfl | ha' <;> rcases hb.eq_or_lt with rfl | hb'
  · simp [relDensityENN, dissipTerm]
  · simp [relDensityENN, dissipTerm, not_le.mpr hb', hb'.ne']
  · simp [relDensityENN, dissipTerm, not_le.mpr ha', ha'.ne']
  · have h1 : 0 ≤ relDensity a b := relEntropy_integrand_nonneg ha hb'
    have h2 : 0 ≤ relDensity b a := relEntropy_integrand_nonneg hb ha'
    simp only [relDensityENN, dissipTerm, not_le.mpr ha', not_le.mpr hb', ha'.ne', hb'.ne', if_false, false_and,
      or_self]
    rw [← ENNReal.ofReal_add h1 h2]
    congr 1
    unfold relDensity
    rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
    ring

theorem tb_relENN_meas : Measurable fun q : ℝ × ℝ => relDensityENN q.1 q.2 := by
  unfold relDensityENN relDensity
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const (by fun_prop)

/-- The integral over the collisions is additive. -/
theorem tb_add3 {A : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hA : Measurable A) (B : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, (A ((v, w), σ) + B ((v, w), σ)) ∂sphereProb) =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, B ((v, w), σ) ∂sphereProb := by
  have h3 : Measurable fun q : Vec3 × Vec3 => ∫⁻ σ : Sphere2, A (q, σ) ∂sphereProb := hA.lintegral_prod_right'
  have h4 : Measurable fun v : Vec3 => ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb :=
    h3.lintegral_prod_right'
  rw [← lintegral_add_left h4]
  refine lintegral_congr fun v => ?_
  have h5 : Measurable fun w : Vec3 => ∫⁻ σ : Sphere2, A ((v, w), σ) ∂sphereProb :=
    h3.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h5]
  refine lintegral_congr fun w => ?_
  have h6 : Measurable fun σ : Sphere2 => A ((v, w), σ) := hA.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h6]

theorem tb_half {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) :
    entProd g = (1 / 2 : ℝ≥0∞) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb := by
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun a b c d => relDensityENN (g a * g b) (g c * g d) with hF
  have hFm : Measurable fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2 :=
    tb_relENN_meas.comp (Measurable.prodMk
      ((hg.comp (measurable_fst.comp measurable_fst)).mul (hg.comp (measurable_snd.comp measurable_fst)))
      ((hg.comp (measurable_fst.comp measurable_snd)).mul (hg.comp (measurable_snd.comp measurable_snd))))
  have hex := collision_exchange_lintegral F hFm
  have hsm : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) := by
    have hvp : Measurable fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1 := by unfold vPost; fun_prop
    have hwp : Measurable fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1 := by unfold wPost; fun_prop
    exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
      (hFm.comp (measurable_fst.prodMk (hvp.prodMk hwp)))
  have hsum : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
      dissipTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb) =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) +
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb := by
    refine Eq.trans ?_ (tb_add3 hsm (fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * F (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2))
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    simp only [hF]
    rw [← mul_add, tb_add_swap (mul_nonneg (h0 _) (h0 _)) (mul_nonneg (h0 _) (h0 _))]
  unfold entProd
  rw [hsum, ← hex, ← two_mul, ← mul_assoc]
  congr 1
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, mul_one, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp), mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-! ### Proofs: the Maxwellian `M^♮` -/

/-! the Maxwellian with three quarters of its mass in the unit ball -/

theorem tb_maxw_velFin {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) : VelFin (maxwellian a U θ) := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound 7 a θ U (by norm_num) ha hθ
  refine ⟨7, by norm_num, K, ?_, fun v => (maxwellian_pos ha hθ U v).le, ?_⟩
  · unfold maxwellian; fun_prop
  · refine essSup_le_of_ae_le _ (ae_of_all _ fun v => ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_pos (maxwellian_pos ha hθ U v)]
    exact h v

theorem tb_maxw_dens (a : ℝ) {θ : ℝ} (hθ : 0 < θ) (U : Vec3) : dens (maxwellian a U θ) = a := integral_maxwellian hθ U

/-- Among the balls with a given radius the one with the center `U` contains the largest part of a Maxwellian. -/
theorem tb_maxw_center {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U V : Vec3) (r : ℝ) :
    ∫ v in Metric.closedBall V r, maxwellian a U θ v ≤ ∫ v in Metric.closedBall U r, maxwellian a U θ v := by
  set M := maxwellian a U θ with hM
  have hi : Integrable M := tb_int (tb_maxw_velFin ha hθ U)
  set A := Metric.closedBall V r with hA
  set B := Metric.closedBall U r with hB
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hvol : volume A = volume B := by
    rw [hA, hB, Measure.addHaar_closedBall_center, Measure.addHaar_closedBall_center volume U]
  have hAf : volume A ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBf : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hvd : volume.real (A \ B) = volume.real (B \ A) := by
    have h1 := measureReal_inter_add_sdiff (μ := (volume : Measure Vec3)) (s := A) hBm hAf
    have h2 := measureReal_inter_add_sdiff (μ := (volume : Measure Vec3)) (s := B) hAm hBf
    have h3 : volume.real A = volume.real B := by unfold Measure.real; rw [hvol]
    rw [inter_comm] at h2
    linarith
  set c : ℝ := a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-r ^ 2 / (2 * θ)) with hc
  have hk : 0 < a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by positivity
  have hout : ∀ v ∈ A \ B, M v ≤ c := by
    intro v hv
    have h1 : ¬ dist v U ≤ r := hv.2
    have hr : 0 ≤ r := dist_nonneg.trans (show dist v V ≤ r from hv.1)
    rw [dist_eq_norm, not_le] at h1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk.le
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [norm_nonneg (v - U)]
  have hin : ∀ v ∈ B \ A, c ≤ M v := by
    intro v hv
    have h1 : dist v U ≤ r := hv.1
    rw [dist_eq_norm] at h1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk.le
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [norm_nonneg (v - U)]
  have h1 : ∫ v in A \ B, M v ≤ c * volume.real (A \ B) := by
    have hf : volume (A \ B) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hAf
    have := setIntegral_mono_on hi.integrableOn (integrableOn_const hf) (hAm.diff hBm) hout
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have h2 : c * volume.real (B \ A) ≤ ∫ v in B \ A, M v := by
    have hf : volume (B \ A) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hBf
    have := setIntegral_mono_on (integrableOn_const hf) hi.integrableOn (hBm.diff hAm) hin
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have h3 := integral_inter_add_sdiff (μ := volume) (f := M) (s := A) hBm hi.integrableOn
  have h4 := integral_inter_add_sdiff (μ := volume) (f := M) (s := B) hAm hi.integrableOn
  rw [inter_comm] at h4
  rw [hvd] at h1
  linarith

/-- The part of a Maxwellian in the ball around its mean velocity increases strictly with the radius. -/
theorem tb_maxw_strict {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') :
    ∫ v in Metric.closedBall U r, maxwellian a U θ v < ∫ v in Metric.closedBall U r', maxwellian a U θ v := by
  have hf := tb_maxw_velFin ha hθ U
  have hi := tb_int hf
  have hsub : Metric.closedBall U r ⊆ Metric.closedBall U r' := Metric.closedBall_subset_closedBall h.le
  have hm : MeasurableSet (Metric.closedBall U r) := Metric.isClosed_closedBall.measurableSet
  have h3 := integral_inter_add_sdiff (μ := volume) (f := maxwellian a U θ) (s := Metric.closedBall U r') hm hi.integrableOn
  rw [inter_eq_self_of_subset_right hsub] at h3
  have hopen : (Metric.ball U r' \ Metric.closedBall U r) ⊆ Metric.closedBall U r' \ Metric.closedBall U r :=
    sdiff_subset_sdiff_left Metric.ball_subset_closedBall
  have hpos : 0 < volume (Metric.closedBall U r' \ Metric.closedBall U r) := by
    refine lt_of_lt_of_le ?_ (measure_mono hopen)
    refine (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume ?_
    have hd : dist (U + ((r + r') / 2) • stdBasis 0) U = (r + r') / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, stdBasis_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    refine ⟨U + ((r + r') / 2) • stdBasis 0, ?_, ?_⟩
    · rw [Metric.mem_ball, hd]
      linarith
    · rw [Metric.mem_closedBall, hd]
      linarith
  have h5 : 0 < ∫ v in Metric.closedBall U r' \ Metric.closedBall U r, maxwellian a U θ v := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hf.nonneg) hi.integrableOn]
    have hs : Function.support (maxwellian a U θ) = univ :=
      eq_univ_of_forall fun v => (maxwellian_pos ha hθ U v).ne'
    rwa [hs, univ_inter]
  linarith

/-- The mass of a Maxwellian in the unit ball in terms of the one with the temperature one. -/
theorem tb_maxw_scale {θ : ℝ} (hθ : 0 < θ) :
    ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 0 θ v =
      ∫ v in Metric.closedBall (0 : Vec3) (Real.sqrt θ)⁻¹, stdGas v := by
  set s := Real.sqrt θ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hθ
  have hρ : dens (maxwellian 1 0 θ) = 1 := tb_maxw_dens 1 hθ 0
  have h := tb_mass_rescale (f := maxwellian 1 0 θ) (by rw [hρ]; norm_num) 0 hs0 0 s⁻¹
  rw [smul_zero, add_zero, mul_inv_cancel₀ hs0.ne', hρ, one_mul] at h
  rw [h]
  refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun w _ => ?_
  have hsq : s ^ 2 = θ := Real.sq_sqrt hθ.le
  simp only [rescale, hρ, stdGas, maxwellian, zero_add, sub_zero, inv_one, one_mul, mul_one]
  have h1 : -‖s • w‖ ^ 2 / (2 * θ) = -‖w‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_pow, hsq]
    field_simp
  have h2 : s ^ 3 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) = (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hθ.le]
    have h3 : θ ^ (-(3 : ℝ) / 2) = (s ^ 3)⁻¹ := by
      rw [← hsq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 3, ← Real.rpow_neg hs0.le]
      norm_num
    rw [h3]
    field_simp
  rw [h1, ← mul_assoc, h2]

/-- The radius of the ball that contains three quarters of the standard Maxwellian. -/
theorem tb_std_radius : ∃ s > (0 : ℝ), ∫ v in Metric.closedBall (0 : Vec3) s, stdGas v = 3 / 4 := by
  have hf : VelFin stdGas := tb_maxw_velFin one_pos one_pos 0
  have hi := tb_int hf
  have hd : dens stdGas = 1 := tb_maxw_dens 1 one_pos 0
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 3 / 4 < ∫ v in Metric.closedBall (0 : Vec3) (L : ℝ), stdGas v :=
    ((tb_mass_tendsto hf.nonneg hi 0).eventually (lt_mem_nhds (by rw [hd]; norm_num))).exists
  have h0 : ∫ v in Metric.closedBall (0 : Vec3) 0, stdGas v = 0 := by
    rw [Metric.closedBall_zero, setIntegral_measure_zero _ (by simp)]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ L by positivity)
    (tb_mass_continuous hi 0).continuousOn (show (3 / 4 : ℝ) ∈ _ from ⟨by rw [h0]; norm_num, hL.le⟩)
  refine ⟨s, lt_of_le_of_ne hs.1 fun h => ?_, he⟩
  rw [← h] at he
  simp only [h0] at he
  norm_num at he

private lemma tb_std_mono {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ∫ v in Metric.closedBall (0 : Vec3) r, stdGas v ≤ ∫ v in Metric.closedBall (0 : Vec3) r', stdGas v ↔ r ≤ r' := by
  constructor
  · intro h
    by_contra! hlt
    exact absurd h (not_le.mpr (tb_maxw_strict one_pos one_pos 0 hr' hlt))
  · intro h
    have hf : VelFin stdGas := tb_maxw_velFin one_pos one_pos 0
    exact tb_mass_mono hf.nonneg (tb_int hf) (Metric.closedBall_subset_closedBall h)

theorem tb_natTemp : ∃ s > (0 : ℝ), natTemp = (s ^ 2)⁻¹ ∧ ∫ v in Metric.closedBall (0 : Vec3) s, stdGas v = 3 / 4 := by
  obtain ⟨s, hs, he⟩ := tb_std_radius
  refine ⟨s, hs, ?_, he⟩
  have hset : {θ : ℝ | 0 < θ ∧ ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 0 θ v ≤ 3 / 4} = Ici (s ^ 2)⁻¹ := by
    ext θ
    simp only [mem_setOf_eq, mem_Ici]
    constructor
    · rintro ⟨hθ, h⟩
      have hq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
      rw [tb_maxw_scale hθ, ← he, tb_std_mono (by positivity) hs.le] at h
      have h1 : s⁻¹ ≤ Real.sqrt θ := inv_le_of_inv_le₀ hq h
      calc (s ^ 2)⁻¹ = s⁻¹ ^ 2 := (inv_pow s 2).symm
        _ ≤ Real.sqrt θ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = θ := Real.sq_sqrt hθ.le
    · intro h
      have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h
      have hq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
      refine ⟨hθ, ?_⟩
      rw [tb_maxw_scale hθ, ← he, tb_std_mono (by positivity) hs.le]
      refine inv_le_of_inv_le₀ hs ?_
      refine Real.le_sqrt_of_sq_le ?_
      rwa [inv_pow]
  rw [natTemp, hset, csInf_Ici]

theorem tb_natTemp_pos : 0 < natTemp := by
  obtain ⟨s, hs, h, _⟩ := tb_natTemp
  rw [h]; positivity

theorem tb_natMax_ball : ∫ v in Metric.closedBall (0 : Vec3) 1, natMax v = 3 / 4 := by
  obtain ⟨s, hs, h, he⟩ := tb_natTemp
  rw [natMax, tb_maxw_scale tb_natTemp_pos, h, Real.sqrt_inv, Real.sqrt_sq hs.le, inv_inv, he]

theorem tb_natTemp_unique {θ : ℝ} (hθ : 0 < θ)
    (h : ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 0 θ v = 3 / 4) : θ = natTemp := by
  obtain ⟨s, hs, hn, he⟩ := tb_natTemp
  have hq : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  rw [tb_maxw_scale hθ, ← he] at h
  have h1 : (Real.sqrt θ)⁻¹ = s :=
    le_antisymm ((tb_std_mono (by positivity) hs.le).mp h.le) ((tb_std_mono hs.le (by positivity)).mp h.ge)
  rw [hn, ← h1, inv_pow, inv_inv, Real.sq_sqrt hθ.le]

theorem tb_natMax_normal : IsNormal natMax := by
  have hf : VelFin natMax := tb_maxw_velFin one_pos tb_natTemp_pos 0
  have hd : dens natMax = 1 := tb_maxw_dens 1 tb_natTemp_pos 0
  refine ⟨hf, hd, ?_, fun U r hr h => ?_⟩
  · rw [IsFull, hd, tb_natMax_ball]; norm_num
  · rw [IsFull, hd] at h
    rcases lt_or_ge r 0 with h1 | h1
    · rw [Metric.closedBall_eq_empty.mpr h1, setIntegral_empty] at h
      norm_num at h
    · have h2 := tb_maxw_center one_pos tb_natTemp_pos 0 U r
      have h3 := tb_maxw_strict one_pos tb_natTemp_pos 0 h1 hr
      have h4 := tb_natMax_ball
      unfold natMax at h h4
      linarith

/-! ### Proofs: measurability in a parameter -/

section Param

variable {X : Type*} [MeasurableSpace X] {F : X → Vec3 → ℝ}

theorem tb_dens_meas (hF : Measurable (Function.uncurry F)) : Measurable fun a => dens (F a) :=
  (hF.stronglyMeasurable.integral_prod_right (ν := (volume : Measure Vec3))).measurable

theorem tb_dens_nonneg {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) : 0 ≤ dens f := integral_nonneg h0

end Param

/-! ### The statements for functions with a finite norm -/

/-- `f` is bounded, up to a set of measure zero. -/
theorem VelFin.ae_le {f : Vec3 → ℝ} (hf : VelFin f) : ∃ B > (0 : ℝ), ∀ᵐ v, f v ≤ B :=
  tb_ae_le hf

/-- The third moment is finite. -/
theorem VelFin.integrable_ang_cube {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v => ang v ^ 3 * f v :=
  tb_ang_cube hf

/-- `⟨v⟩² f log f` is integrable. -/
theorem VelFin.integrable_mul_log {f : Vec3 → ℝ} (hf : VelFin f) :
    Integrable fun v => ang v ^ 2 * (f v * Real.log (f v)) :=
  tb_mul_log hf

/-- `⟨v⟩² log⟨v⟩ f` is integrable. -/
theorem VelFin.integrable_log_ang {f : Vec3 → ℝ} (hf : VelFin f) :
    Integrable fun v => ang v ^ 2 * Real.log (ang v) * f v :=
  tb_log_ang hf

theorem VelFin.integrable {f : Vec3 → ℝ} (hf : VelFin f) : Integrable f :=
  tb_int hf

/-! ### The radius and the center of the bulk -/

/-- The smallest radius is positive if there is gas. -/
theorem bulkRadius_pos {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) : 0 < bulkRadius f :=
  tb_radius_pos h0 hρ

theorem bulkRadius_nonneg (f : Vec3 → ℝ) : 0 ≤ bulkRadius f :=
  tb_radius_nonneg f

/-- No ball with a smaller radius is full. -/
theorem not_isFull_of_lt {f : Vec3 → ℝ} (hρ : 0 < dens f) {r : ℝ} (hr : r < bulkRadius f) (U : Vec3) :
    ¬ IsFull f U r :=
  tb_not_full hρ hr U

/-- The radius of every full ball is at least `r_b`. -/
theorem bulkRadius_le {f : Vec3 → ℝ} {r : ℝ} (hr : 0 ≤ r) {U : Vec3} (hU : IsFull f U r) : bulkRadius f ≤ r :=
  tb_radius_le hr hU

/-- The ball with the center `U_b` and the radius `r_b` is full. -/
theorem isFull_bulkCenter {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) :
    IsFull f (bulkCenter f) (bulkRadius f) :=
  tb_center_mem h0 hρ

/-! ### The change of the units -/

/-- `∫ φ f dv = ρ ∫ φ(U + r w) g(w) dw`. -/
theorem integral_rescale {f : Vec3 → ℝ} (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) (φ : Vec3 → ℝ) :
    ∫ v, φ v * f v = dens f * ∫ w, φ (U + r • w) * rescale U r f w :=
  tb_integral_rescale hρ U hr φ

/-- `𝔇(f) = ρ² r 𝔇(g)` for every center and every radius. -/
theorem entProd_rescale {f : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ f v) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    entProd f = ENNReal.ofReal (dens f ^ 2 * r) * entProd (rescale U r f) :=
  tb_entProd_rescale h0 hρ U hr

theorem velFin_rescale {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (U : Vec3) {r : ℝ} (hr : 0 < r) :
    VelFin (rescale U r f) :=
  tb_velFin_rescale hf hρ U hr

/-- In the units of its bulk every function is normal. -/
theorem isNormal_bulkScale {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) : IsNormal (bulkScale f) :=
  tb_normal hf hρ

/-- `𝔇(f) = ρ² θ_b^{1/2} 𝔇(g)`, where `θ_b^{1/2} = r_b`. -/
theorem entProd_bulkScale {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) :
    entProd f = ENNReal.ofReal (dens f ^ 2 * bulkRadius f) * entProd (bulkScale f) :=
  entProd_rescale hf.nonneg hρ _ (bulkRadius_pos hf.nonneg hρ)

/-! ### Normal functions -/

theorem IsNormal.nonneg {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : 0 ≤ g v := hg.fin.nonneg v

theorem IsNormal.meas {g : Vec3 → ℝ} (hg : IsNormal g) : Measurable g := hg.fin.meas

theorem IsNormal.integrable {g : Vec3 → ℝ} (hg : IsNormal g) : Integrable g := hg.fin.integrable

/-- The unit ball contains at least `3/4` of the mass. -/
theorem IsNormal.ball {g : Vec3 → ℝ} (hg : IsNormal g) : 3 / 4 ≤ ∫ v in Metric.closedBall (0 : Vec3) 1, g v :=
  tb_nball hg

/-- A ball with a radius less than one contains less than `3/4` of the mass. -/
theorem IsNormal.small_ball {g : Vec3 → ℝ} (hg : IsNormal g) (U : Vec3) {r : ℝ} (hr : r < 1) :
    ∫ v in Metric.closedBall U r, g v < 3 / 4 :=
  tb_nsmall hg U hr

theorem firstMoment_nonneg {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) : 0 ≤ firstMoment g :=
  integral_nonneg fun v => mul_nonneg (norm_nonneg v) (h0 v)

/-- (7.1): `ν_g ≥ 1/8`. -/
theorem IsNormal.nu_lower {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : 1 / 8 ≤ nu g v :=
  tb_nu_lower hg v

/-- (7.1): `ν_g(v) ≤ |v| + m₁`. -/
theorem IsNormal.nu_upper {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : nu g v ≤ ‖v‖ + firstMoment g :=
  tb_nu_upper hg v

/-- A form of (7.1) with one weight: `ν_g(v) ≥ ⟨v⟩ / 16`. -/
theorem IsNormal.nu_lower_ang {g : Vec3 → ℝ} (hg : IsNormal g) (v : Vec3) : ang v / 16 ≤ nu g v :=
  tb_nu_lower_ang hg v

/-! ### The entropy production with `h[a|b]` -/

/-- `h[a|b] ≥ λ a - (e^λ - 1) b` for all `λ`, in the form without negative terms. -/
theorem relDensityENN_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℝ) :
    ENNReal.ofReal (l * a - (Real.exp l - 1) * b) ≤ relDensityENN a b :=
  tb_young ha hb l

/-- `h[a|b] + h[b|a] = (a - b) log (a / b)`. -/
theorem relDensityENN_add_swap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relDensityENN a b + relDensityENN b a = dissipTerm a b :=
  tb_add_swap ha hb

/-- (7.2): `𝔇(g) = ½ ∫ |v - w| h[g g_* | g' g'_*]`, by the symmetry of the collisions. -/
theorem entProd_eq_half {g : Vec3 → ℝ} (hg : Measurable g) (h0 : ∀ v, 0 ≤ g v) :
    entProd g = (1 / 2 : ℝ≥0∞) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * relDensityENN (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb :=
  tb_half hg h0

/-! ### The Maxwellian `M^♮` -/

theorem natTemp_pos : 0 < natTemp :=
  tb_natTemp_pos

/-- `M^♮` is the only Maxwellian with the density one and the mean velocity zero with this property. -/
theorem natTemp_unique {θ : ℝ} (hθ : 0 < θ) (h : ∫ v in Metric.closedBall (0 : Vec3) 1, maxwellian 1 0 θ v = 3 / 4) :
    θ = natTemp :=
  tb_natTemp_unique hθ h

/-- `M^♮` is normal, so the hypotheses of the lemmas in Section 7 can be satisfied. -/
theorem isNormal_natMax : IsNormal natMax :=
  tb_natMax_normal

end GasFollowsEuler
