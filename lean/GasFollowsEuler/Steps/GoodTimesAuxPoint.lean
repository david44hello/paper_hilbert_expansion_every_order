-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Flux

public import GasFollowsEuler.Steps.GoodTimesAuxTail

@[expose] public section

/-!
# Bounded velocities

If the means of `⟨v⟩² |f - M|` over a bounded interval are small in a long time interval, where `M` is a fixed Maxwellian, then
`f - M` is small at almost every point with bounded velocity at the end of the time interval. This is the part of the proof
of Proposition 4.6 that uses the flux along the free paths.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `∫ |w₁ - v₁| d(s, x, w)² dw`. -/
noncomputable def lineInt (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  ∫ w : Vec3, |w 0 - q.2.2 0| * d (q.1, (q.2.1, w)) ^ 2

lemma lineInt_nonneg (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : 0 ≤ lineInt d q :=
  integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)

lemma lineInt_meas {d : ℝ × Phase → ℝ} (hd : Measurable d) : Measurable (lineInt d) := by
  unfold lineInt
  refine core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => |w 0 - q.2.2 0| * d (q.1, (q.2.1, w)) ^ 2) ?_
  have h1 : Measurable (fun z : (ℝ × Phase) × Vec3 => d (z.1.1, (z.1.2.1, z.2))) := hd.comp (by fun_prop)
  exact Measurable.mul (core_meas_abs (by fun_prop)) (h1.pow_const 2)

lemma int_of_bdd {F : ℝ → ℝ} {a t K : ℝ} (hm : Measurable F) (hat : a ≤ t)
    (hb : ∀ᵐ s ∂volume.restrict (Icc a t), |F s| ≤ K) : IntervalIntegrable F volume a t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
  exact Measure.integrableOn_of_bounded (M := K) (by simp [Real.volume_Icc]) hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)

lemma square_path {y D : ℝ → ℝ} {t₀ t K A : ℝ} (ht : t₀ ≤ t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hy : Measurable y)
    (hD : Measurable D) (hb : ∀ᵐ s ∂volume.restrict (Icc t₀ t), |D s| ≤ K ∧ |y s| ≤ A)
    (he : ∀ b ∈ Icc t₀ t, y b = y t₀ + ∫ s in t₀..b, D s) :
    IntervalIntegrable (fun s => 2 * y s * D s) volume t₀ t ∧ y t ^ 2 = y t₀ ^ 2 + ∫ s in t₀..t, 2 * y s * D s := by
  have hb' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (t - t₀)), |D (t₀ + s)| ≤ K ∧ |y (t₀ + s)| ≤ A := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Icc] at hb
    have h := (measurePreserving_add_left (volume : Measure ℝ) t₀).quasiMeasurePreserving.ae hb
    filter_upwards [h] with s hs hs'
    exact hs ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  obtain ⟨h1, h2⟩ := core_square_path (fun s => y (t₀ + s)) (fun s => D (t₀ + s)) (y t₀) (t := t - t₀) (by linarith)
    hK hA (hy.comp (measurable_const.add measurable_id)) (hD.comp (measurable_const.add measurable_id)) hb'
    (fun b hb => by
      have := he (t₀ + b) ⟨by linarith [hb.1], by linarith [hb.2]⟩
      rw [intervalIntegral.integral_comp_add_left (fun s => D s), add_zero]
      exact this)
  constructor
  · refine int_of_bdd (K := 2 * A * K) ((hy.const_mul 2).mul hD) ht ?_
    filter_upwards [hb] with s hs
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hs.1 (abs_nonneg _) (by positivity)
  · have h3 := h2
    rw [intervalIntegral.integral_comp_add_left (fun s => 2 * y s * D s), add_zero, add_sub_cancel] at h3
    exact h3

/-- Integrals over a slab of functions of the velocity. -/
lemma slab_lintegral (a b : ℝ) {g : Vec3 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), g z.2 ∂(volume : Measure Phase)) = ENNReal.ofReal (b - a) * ∫⁻ v, g v := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc a b)) (ν := (volume : Measure Vec3))
    (f := fun _ => 1) (g := g) aemeasurable_const hg.aemeasurable
  simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc] at h
  exact h

lemma flux_small {t₀ T A K Θ R δ p t a : ℝ} {d J : ℝ × Phase → ℝ} (hd : Measurable d) (hJ : Measurable J)
    (hp : 6 < p) (hA : 0 ≤ A) (hK : 0 ≤ K) (hΘ : 0 < Θ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (hb : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (s, z)| ≤ A ∧ |J (s, z)| ≤ K)
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ b ∈ Icc t₀ T, ∀ r ∈ Icc t₀ T,
      IntervalIntegrable (fun s => J (s, sh (s - t₀) z)) volume b r ∧
      d (r, sh (r - t₀) z) - d (b, sh (b - t₀) z) = ∫ s in b..r, J (s, sh (s - t₀) z))
    (ht : t₀ + Θ ≤ t) (ht' : t ≤ T)
    (hmean : ∀ s ∈ Icc (t - Θ) t, (∫⁻ z in Icc (a - (R * Θ + 3)) (a + (R * Θ + 3)) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |d (s, z)|)) ≤ ENNReal.ofReal δ) :
    ∀ᵐ z : Phase ∂volume, z.1 + (t - t₀) * z.2 0 ∈ Icc a (a + 1) → ‖z.2‖ ≤ R →
      (∫ s in Icc (t - Θ) t, lineInt d (s, sh (s - t₀) z)) ≤
        (1 / 2 * ((1 + R) * A) * Θ + 2 * A + 2 * K * Θ) * δ := by
  have htT : t₀ ≤ T := by linarith
  have hI4 := core_int_four
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hang4 : Measurable (fun v : Vec3 => ang v ^ (-4 : ℝ)) := measurable_ang'.pow_const _
  have hslab : ∀ C : ℝ, 0 ≤ C → ∀ a : ℝ, (∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (C * ang z.2 ^ (-4 : ℝ)) ∂(volume : Measure Phase)) = ENNReal.ofReal (C * I) := by
    intro C hC a
    rw [slab_lintegral a (a + 1) (g := fun v => ENNReal.ofReal (C * ang v ^ (-4 : ℝ)))
      (hang4.const_mul C).ennreal_ofReal, add_sub_cancel_left, ENNReal.ofReal_one, one_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hI4.const_mul C)
        (Eventually.of_forall fun v => mul_nonneg hC (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul]
  have key := flux_along_free_paths htT (le_refl (1 : ℝ)) (F := fun _ s z => d (s, z) ^ 2)
    (q := fun _ s z => 2 * d (s, z) * J (s, z)) (A := fun _ => A * A * I)
    ((hd.comp measurable_snd).pow_const 2) (((hd.comp measurable_snd).const_mul 2).mul (hJ.comp measurable_snd))
    (fun _ _ _ => sq_nonneg _) ?_ ?_ ?_
  · -- the conclusion
    filter_upwards [key] with z hz hza hzR
    have hflux := (hz (t - Θ) t (by linarith) (by linarith) ht').1
    dsimp only at hflux
    have hv0 : |z.2 0| ≤ R := by
      have := PiLp.norm_apply_le z.2 (0 : Fin 3)
      rw [Real.norm_eq_abs] at this
      exact this.trans hzR
    have hsub : ∀ r ∈ Icc (t - Θ) t, Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ (univ : Set Vec3) ⊆
        Icc (a - (R * Θ + 3)) (a + (R * Θ + 3)) ×ˢ (univ : Set Vec3) := by
      intro r hr
      refine prod_mono (Icc_subset_Icc ?_ ?_) le_rfl
      all_goals
        have h1 : |z.2 0 * (t - r)| ≤ R * Θ := by
          rw [abs_mul, abs_of_nonneg (by linarith [hr.2] : 0 ≤ t - r)]
          exact mul_le_mul hv0 (by linarith [hr.1]) (by linarith [hr.2]) (by linarith)
        have h2 := abs_le.mp h1
        have h3 : z.1 + z.2 0 * (r - t₀) = z.1 + (t - t₀) * z.2 0 - z.2 0 * (t - r) := by ring
        rw [h3]
        linarith [hza.1, hza.2, h2.1, h2.2]
    have hgen : ∀ r ∈ Icc (t - Θ) t, ∀ (h : Phase → ℝ) (C : ℝ), 0 ≤ C →
        (∀ᵐ z' : Phase ∂volume, h z' ≤ C * (ang z'.2 ^ 2 * |d (r, z')|)) →
        (∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (h z')) ≤ ENNReal.ofReal (C * δ) := by
      intro r hr h C hC hh
      calc _ ≤ ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ (univ : Set Vec3),
            ENNReal.ofReal C * ENNReal.ofReal (ang z'.2 ^ 2 * |d (r, z')|) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae hh] with z' hz'
            rw [← ENNReal.ofReal_mul hC]
            exact ENNReal.ofReal_le_ofReal hz'
        _ = ENNReal.ofReal C * ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
              (univ : Set Vec3), ENNReal.ofReal (ang z'.2 ^ 2 * |d (r, z')|) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal δ :=
            mul_le_mul_right ((lintegral_mono_set (hsub r hr)).trans (hmean r hr)) _
        _ = _ := (ENNReal.ofReal_mul hC).symm
    have hrI : ∀ r ∈ Icc (t - Θ) t, r ∈ Icc t₀ T := fun r hr => ⟨by linarith [hr.1], hr.2.trans ht'⟩
    have hang1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
    have hb1 : ∀ r ∈ Icc (t - Θ) t, (∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
        (univ : Set Vec3), ENNReal.ofReal (|z'.2 0 - z.2 0| * d (r, z') ^ 2)) ≤ ENNReal.ofReal ((1 + R) * A * δ) := by
      intro r hr
      refine hgen r hr _ _ (by positivity) ?_
      filter_upwards [hb r (hrI r hr)] with z' hz'
      have h1 := (core_planar_weights hp hA z'.2 (abs_nonneg _) hz'.1).2.2
      have h2 : |z'.2 0 - z.2 0| ≤ (1 + R) * ang z'.2 := by
        have h3 := core_coord_le z'.2
        have h4 := one_le_ang z'.2
        have h5 := abs_sub (z'.2 0) (z.2 0)
        nlinarith
      have h6 := one_le_ang z'.2
      calc |z'.2 0 - z.2 0| * d (r, z') ^ 2 = |z'.2 0 - z.2 0| * (|d (r, z')| * |d (r, z')|) := by
            rw [← sq_abs]; ring
        _ ≤ ((1 + R) * ang z'.2) * (A * |d (r, z')|) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by positivity) (by positivity)
        _ = (1 + R) * A * (ang z'.2 * |d (r, z')|) := by ring
        _ ≤ (1 + R) * A * (ang z'.2 ^ 2 * |d (r, z')|) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (by positivity)
            nlinarith
    have hb2 : ∀ r ∈ Icc (t - Θ) t, (∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
        (univ : Set Vec3), ENNReal.ofReal (d (r, z') ^ 2)) ≤ ENNReal.ofReal (A * δ) := by
      intro r hr
      refine hgen r hr _ _ hA ?_
      filter_upwards [hb r (hrI r hr)] with z' hz'
      have h1 := (core_planar_weights hp hA z'.2 (abs_nonneg _) hz'.1).2.2
      calc d (r, z') ^ 2 = |d (r, z')| * |d (r, z')| := by rw [← sq_abs]; ring
        _ ≤ A * |d (r, z')| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ A * (ang z'.2 ^ 2 * |d (r, z')|) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) (hang1 _)) hA
    have hb3 : ∀ r ∈ Icc (t - Θ) t, (∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
        (univ : Set Vec3), ENNReal.ofReal |2 * d (r, z') * J (r, z')|) ≤ ENNReal.ofReal (2 * K * δ) := by
      intro r hr
      refine hgen r hr _ _ (by positivity) ?_
      filter_upwards [hb r (hrI r hr)] with z' hz'
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |d (r, z')| * |J (r, z')| ≤ 2 * |d (r, z')| * K :=
            mul_le_mul_of_nonneg_left hz'.2 (by positivity)
        _ = 2 * K * |d (r, z')| := by ring
        _ ≤ 2 * K * (ang z'.2 ^ 2 * |d (r, z')|) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) (hang1 _)) (by positivity)
    have hvol : (volume : Measure ℝ) (Icc (t - Θ) t) = ENNReal.ofReal Θ := by
      rw [Real.volume_Icc, sub_sub_cancel]
    have hconst : ∀ (G : ℝ → ℝ≥0∞) (C : ℝ), (∀ r ∈ Icc (t - Θ) t, G r ≤ ENNReal.ofReal C) →
        (∫⁻ r in Icc (t - Θ) t, G r) ≤ ENNReal.ofReal C * ENNReal.ofReal Θ := by
      intro G C hG
      calc (∫⁻ r in Icc (t - Θ) t, G r) ≤ ∫⁻ _ in Icc (t - Θ) t, ENNReal.ofReal C :=
            setLIntegral_mono measurable_const hG
        _ = _ := by rw [setLIntegral_const, hvol]
    have hpos : 0 ≤ (1 / 2 * ((1 + R) * A) * Θ + 2 * A + 2 * K * Θ) * δ := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hpos]
    calc ENNReal.ofReal (∫ s in Icc (t - Θ) t, lineInt d (s, sh (s - t₀) z))
        ≤ ∫⁻ s in Icc (t - Θ) t, ENNReal.ofReal (lineInt d (s, sh (s - t₀) z)) :=
          core_ofReal_integral_le _ (fun s => lineInt_nonneg _ _)
      _ ≤ ∫⁻ r in Icc (t - Θ) t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * d (r, z.1 + z.2 0 * (r - t₀), w) ^ 2) := by
          refine lintegral_mono fun r => ?_
          refine (core_ofReal_integral_le _ (fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans (le_of_eq ?_)
          simp only [sh_fst, sh_snd, mul_comm (z.2 0)]
      _ ≤ _ := hflux
      _ ≤ ENNReal.ofReal (1 / (2 * 1)) * (ENNReal.ofReal ((1 + R) * A * δ) * ENNReal.ofReal Θ) +
          (2 * ENNReal.ofReal (A * δ) + ENNReal.ofReal (2 * K * δ) * ENNReal.ofReal Θ) := by
          refine add_le_add (mul_le_mul_right (hconst _ _ hb1) _) (add_le_add (mul_le_mul_right ?_ _) (hconst _ _ hb3))
          exact iSup₂_le hb2
      _ = _ := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · -- the first moment of `d²`
    intro _ s hs a
    rw [← hslab (A * A) (by positivity) a]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (hb s hs)] with z hz
    obtain ⟨h1, h2, -⟩ := core_planar_weights hp hA z.2 (abs_nonneg _) hz.1
    refine ENNReal.ofReal_le_ofReal ?_
    calc ang z.2 * d (s, z) ^ 2 = (ang z.2 * |d (s, z)|) * |d (s, z)| := by rw [← sq_abs]; ring
      _ ≤ A * (A * ang z.2 ^ (-4 : ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) hA
      _ = _ := by ring
  · -- the source
    intro _ a
    have h1 : (∫⁻ s in Icc t₀ T, ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal |2 * d (s, z) * J (s, z)|) ≤ ∫⁻ _ in Icc t₀ T, ENNReal.ofReal (2 * K * A * I) := by
      refine setLIntegral_mono measurable_const fun s hs => ?_
      rw [← hslab (2 * K * A) (by positivity) a]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (hb s hs)] with z hz
      obtain ⟨-, h2, -⟩ := core_planar_weights hp hA z.2 (abs_nonneg _) hz.1
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |d (s, z)| * |J (s, z)| ≤ 2 * (A * ang z.2 ^ (-4 : ℝ)) * K :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hz.2 (abs_nonneg _)
              (mul_nonneg (by norm_num) ((abs_nonneg _).trans h2))
        _ = _ := by ring
    refine lt_of_le_of_lt h1 ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
  · -- the equation for `d²`
    intro _
    let P : ℝ × Phase → Prop := fun q => |J q| ≤ K ∧ |d q| ≤ A
    have hPm : MeasurableSet {q | P q} :=
      (measurableSet_le (core_meas_abs hJ) measurable_const).inter (measurableSet_le (core_meas_abs hd) measurable_const)
    have hP : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, P (s, z) := fun s hs => by
      filter_upwards [hb s hs] with z hz
      exact ⟨hz.2, (core_planar_weights hp hA z.2 (abs_nonneg _) hz.1).2.2⟩
    filter_upwards [ae_path (t₀ := t₀) hPm hP, hmild] with z hz hm r hr
    have hZ : Measurable (fun s : ℝ => (s, sh (s - t₀) z)) :=
      measurable_id.prodMk (measurable_sh_uncurry.comp ((measurable_id.sub_const t₀).prodMk measurable_const))
    have h1 := square_path (y := fun s => d (s, sh (s - t₀) z)) (D := fun s => J (s, sh (s - t₀) z)) hr.1 hK hA
      (hd.comp hZ) (hJ.comp hZ)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) hz)
      (fun b hb => by
        have := (hm t₀ ⟨le_rfl, htT⟩ b ⟨hb.1, hb.2.trans hr.2⟩).2
        linarith)
    simp only [sub_self, sh_zero] at h1
    exact h1

/-- **Bounded velocities.** -/
theorem point_small (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p m B W R ε : ℝ} (hp : 6 < p) (hm : 0 < m)
    (hB : 1 ≤ B) (hW : 1 ≤ W) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ Θ ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → (∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) →
        ∀ S : State, S.InBox m B → ∀ t a, t₀ + Θ ≤ t → t ≤ T →
          (∀ s ∈ Icc (t - Θ) t, (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
            ENNReal.ofReal (ang z.2 ^ 2 * |f s z - S.gas z.2|)) ≤ ENNReal.ofReal δ) →
            ∀ᵐ z : Phase ∂volume, z.1 ∈ Icc a (a + 1) → ‖z.2‖ ≤ R → |f t z - S.gas z.2| ≤ ε := by
  obtain ⟨Cb, hCb, hgas⟩ := gas_weight hm hB p (by linarith)
  let A : ℝ := W + Cb
  have hA1 : 1 ≤ A := by unfold A; linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨K, hK, hsingle⟩ := core_stab_single hZ4 hp (by linarith : 0 ≤ W)
  obtain ⟨c, hc, hnu⟩ := gas_nu hm hB
  let e : ℝ := ε / 3
  have he0 : 0 < e := by unfold e; positivity
  let Θ : ℝ := A / e / c + 1
  have hΘ : 0 < Θ := by unfold Θ; positivity
  have hexp : Real.exp (-(c * Θ)) * A ≤ e := by
    rw [Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have h1 : A / e ≤ c * Θ + 1 := by
      have h2 : A / e / c * c = A / e := div_mul_cancel₀ _ hc.ne'
      unfold Θ
      linarith only [h2, hc]
    have h3 := h1.trans (Real.add_one_le_exp (c * Θ))
    rw [mul_comm]
    exact (div_le_iff₀ he0).mp h3
  obtain ⟨N, hN, hrem⟩ := core_planar_remainder hZ5 hp hA (by linarith : 0 < R) (div_pos he0 hΘ)
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg (fun w => Real.rpow_nonneg (ang_pos w).le _)
  let L := ((1 + (1 + R)) * A) * A * I
  have hL : 0 ≤ L := by unfold L; positivity
  let Cf : ℝ := (1 / 2 * ((1 + R) * A) * Θ + 2 * A + 2 * K * Θ) + 1
  have hCf : 0 < Cf := by unfold Cf; positivity
  refine ⟨Θ, hΘ.le, e / N / Cf, by positivity, R * Θ + 3, by nlinarith, ?_⟩
  intro t₀ T f f₀ hf hw S hS t a ht ht' hmean
  set δ : ℝ := e / N / Cf with hδdef
  have hδ : 0 < δ := by positivity
  let M : Vec3 → ℝ := S.gas
  have hM : Measurable M := measurable_gas S
  have hM0 : ∀ v, 0 < M v := gas_pos hm hS
  have hSρ : 0 < S.ρ := hm.trans_le hS.1
  have hSθ : 0 < S.θ := hm.trans_le hS.2.2.2.1
  let d : ℝ × Phase → ℝ := fun q => f q.1 q.2 - M q.2.2
  let J : ℝ × Phase → ℝ := fun q => Q (fun w => f q.1 (q.2.1, w)) q.2.2
  have hd : Measurable d := (show Measurable (fun q : ℝ × Phase => f q.1 q.2) from hf.meas).sub (hM.comp measurable_snd.snd)
  have hJ : Measurable J := meas_Q_slice hf.meas
  have hν : Measurable (nu M) := by
    unfold nu
    apply core_meas_integral
    unfold Function.uncurry
    fun_prop
  have hMA : ∀ v, ang v ^ p * |M v| ≤ A := fun v => by
    rw [abs_of_pos (hM0 v)]
    exact (hgas S hS v).trans (by unfold A; linarith)
  have hdb : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (s, z)| ≤ A := by
    intro s hs
    filter_upwards [hw s hs] with z hz
    refine core_difference_bound z.2 (B := Cb) (by rwa [abs_of_nonneg (hf.nonneg s hs z)]) ?_
    rw [abs_of_pos (hM0 z.2)]
    exact hgas S hS z.2
  have hJb : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, |J (s, z)| ≤ K := by
    intro s hs
    have hset : MeasurableSet {z : Phase | |J (s, z)| ≤ K} :=
      measurableSet_le ((core_meas_abs hJ).comp (measurable_const.prodMk measurable_id)) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have hslice : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (x, v) ≤ W :=
      Measure.ae_ae_of_ae_prod (hw s hs)
    filter_upwards [hslice] with x hx
    have h := hsingle _ (meas_f_slice hf.meas s x) (fun v => hf.nonneg s hs (x, v))
      (hx.mono fun v hv => by rwa [abs_of_nonneg (hf.nonneg s hs _)])
    filter_upwards [h] with v hv
    have hpow : ang v ^ (3 - p) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show 3 - p ≤ (0 : ℝ) by linarith)
    have hsq : 1 ≤ ang v ^ 2 := by
      rw [ang_sq]
      linarith [sq_nonneg ‖v‖]
    exact (le_mul_of_one_le_left (abs_nonneg _) hsq).trans
      (hv.2.2.1.trans (mul_le_of_le_one_right hK hpow))
  have hboth : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (s, z)| ≤ A ∧ |J (s, z)| ≤ K :=
    fun s hs => (hdb s hs).and (hJb s hs)
  have hmild : ∀ᵐ z : Phase ∂volume, ∀ b ∈ Icc t₀ T, ∀ r ∈ Icc t₀ T,
      IntervalIntegrable (fun s => J (s, sh (s - t₀) z)) volume b r ∧
      d (r, sh (r - t₀) z) - d (b, sh (b - t₀) z) = ∫ s in b..r, J (s, sh (s - t₀) z) := by
    filter_upwards [sol_path hf] with z hz b hb r hr
    obtain ⟨h1, h2⟩ := hz b hb r hr
    refine ⟨h1, ?_⟩
    change f r (sh (r - t₀) z) - M z.2 - (f b (sh (b - t₀) z) - M z.2) = _
    rw [sub_sub_sub_cancel_right]
    exact h2
  have hline := lineInt_meas hd
  -- the facts that hold along the paths
  let P : ℝ × Phase → Prop := fun q => (|J q| ≤ K ∧ |d q| ≤ A) ∧ (‖q.2.2‖ ≤ R →
      |J q + nu M q.2.2 * d q| ≤ e / Θ + N * lineInt d q ∧ lineInt d q ≤ L)
  have hPm : MeasurableSet {q | P q} := by
    refine MeasurableSet.inter (s₁ := {q : ℝ × Phase | |J q| ≤ K ∧ |d q| ≤ A})
      (s₂ := {q : ℝ × Phase | ‖q.2.2‖ ≤ R →
        |J q + nu M q.2.2 * d q| ≤ e / Θ + N * lineInt d q ∧ lineInt d q ≤ L})
      ((measurableSet_le (core_meas_abs hJ) measurable_const).inter
        (measurableSet_le (core_meas_abs hd) measurable_const)) ?_
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_snd.snd.norm measurable_const).compl.union
      ((measurableSet_le (core_meas_abs (hJ.add ((hν.comp measurable_snd.snd).mul hd)))
        (measurable_const.add (hline.const_mul N))).inter (measurableSet_le hline measurable_const))
  have hP : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, P (s, z) := by
    intro s hs
    have hset : MeasurableSet {z : Phase | P (s, z)} := (measurable_const.prodMk measurable_id) hPm
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have hslice : ∀ᵐ x : ℝ ∂volume, ∀ᵐ w : Vec3 ∂volume,
        ang w ^ p * |d (s, x, w)| ≤ A ∧ |J (s, x, w)| ≤ K := Measure.ae_ae_of_ae_prod (hboth s hs)
    filter_upwards [hslice] with x hx
    let g := fun w : Vec3 => |d (s, x, w)|
    have hg : Measurable g :=
      (core_meas_abs hd).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hgn : ∀ w, 0 ≤ g w := fun _ => abs_nonneg _
    have hgb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ A := by
      filter_upwards [hx] with w hw
      exact hw.1
    filter_upwards [hx] with v hv
    refine ⟨⟨hv.2, (core_planar_weights hp hA v (abs_nonneg _) hv.1).2.2⟩, ?_⟩
    intro hv'
    change ‖v‖ ≤ R at hv'
    refine ⟨hrem S.ρ S.θ (S.u • e1) hSρ hSθ hMA _ (meas_f_slice hf.meas s x) (fun w => hf.nonneg s hs (x, w))
      hgb v hv' hv.1, ?_⟩
    have hi := (core_planar_flux_slice hp hA hg hgn hgb (v 0)).2
    have hl : lineInt d (s, x, v) = ∫ w : Vec3, |w 0 - v 0| * g w ^ 2 := by
      unfold lineInt g
      simp only [sq_abs]
    rw [hl]
    apply hi.trans
    have hv0 : |v 0| ≤ 1 + R := (core_coord_le v).trans ((core_ang_le v).trans (by linarith))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 1 + |v 0| ≤ 1 + (1 + R)) hA) hA) hI
  have htT : t₀ ≤ T := by linarith
  have hIcc : ∀ s ∈ Icc (t - Θ) t, s ∈ Icc t₀ T := fun s hs => ⟨by linarith [hs.1], hs.2.trans ht'⟩
  -- the flux along the paths
  have hflux : ∀ᵐ z : Phase ∂volume, z.1 + (t - t₀) * z.2 0 ∈ Icc a (a + 1) → ‖z.2‖ ≤ R →
      N * (∫ s in Icc (t - Θ) t, lineInt d (s, sh (s - t₀) z)) ≤ e := by
    have h := flux_small hd hJ hp hA hK hΘ hR hδ hboth hmild ht ht' hmean
    filter_upwards [h] with z hz hza hzR
    have h1 := hz hza hzR
    have h2 : (1 / 2 * ((1 + R) * A) * Θ + 2 * A + 2 * K * Θ) * δ ≤ Cf * δ :=
      mul_le_mul_of_nonneg_right (by unfold Cf; linarith) hδ.le
    have h3 : N * (Cf * δ) = e := by rw [hδdef]; field_simp
    calc _ ≤ N * (Cf * δ) := mul_le_mul_of_nonneg_left (h1.trans h2) hN.le
      _ = e := h3
  have hpaths := ae_path (t₀ := t₀) hPm hP
  refine ae_of_sh (t - t₀) ?_
  have hat : t - Θ ≤ t := by linarith
  filter_upwards [hpaths, hflux, ae_sh (t - Θ - t₀) (hdb (t - Θ) (hIcc _ ⟨le_rfl, hat⟩)), hmild] with z hz hfl hs hm
  intro hza hzR
  change ‖z.2‖ ≤ R at hzR
  have hfl' := hfl hza hzR
  let y : ℝ → ℝ := fun s => d (s, sh (s - t₀) z)
  let D : ℝ → ℝ := fun s => J (s, sh (s - t₀) z)
  let G : ℝ → ℝ := fun s => lineInt d (s, sh (s - t₀) z)
  have hZ : Measurable (fun s : ℝ => (s, sh (s - t₀) z)) :=
    measurable_id.prodMk (measurable_sh_uncurry.comp ((measurable_id.sub_const t₀).prodMk measurable_const))
  have hy : Measurable y := hd.comp hZ
  have hD : Measurable D := hJ.comp hZ
  have hG : Measurable G := hline.comp hZ
  have hz' : ∀ᵐ s ∂volume.restrict (Icc (t - Θ) t), |D s| ≤ K ∧
      |D s + nu M z.2 * y s| ≤ e / Θ + N * G s ∧ G s ≤ L := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith) ht') hz] with s hs
    exact ⟨hs.1.1, hs.2 hzR⟩
  have hiG : IntervalIntegrable G volume (t - Θ) t := by
    refine int_of_bdd (K := L) hG hat ?_
    filter_upwards [hz'] with s hs
    rw [abs_of_nonneg (lineInt_nonneg _ _)]
    exact hs.2.2
  have hiH : IntervalIntegrable (fun s => |D s + nu M z.2 * y s|) volume (t - Θ) t := by
    refine int_of_bdd (K := e / Θ + N * L) (core_meas_abs (hD.add (hy.const_mul _))) hat ?_
    filter_upwards [hz'] with s hs
    rw [abs_abs]
    exact hs.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.2 hN.le))
  have hmain := core_damped_integral y D hat hc
    ((le_mul_of_one_le_right hc.le (one_le_ang z.2)).trans (hnu S hS z.2)) hA hK
    (core_planar_weights hp hA z.2 (abs_nonneg _) hs).2.2
    (fun b hb => hm b (hIcc b hb) t (hIcc t ⟨hat, le_rfl⟩)) hiH
    (by filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hz'] with s hs using hs.1)
  have hle : (∫ s in (t - Θ)..t, |D s + nu M z.2 * y s|) ≤ e + e := by
    calc (∫ s in (t - Θ)..t, |D s + nu M z.2 * y s|) ≤ ∫ s in (t - Θ)..t, (e / Θ + N * G s) := by
          refine intervalIntegral.integral_mono_ae_restrict hat hiH
            ((continuous_const.intervalIntegrable _ _).add (hiG.const_mul N)) ?_
          filter_upwards [hz'] with s hs using hs.2.1
      _ = e + N * ∫ s in Icc (t - Θ) t, G s := by
          rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hiG.const_mul N),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le hat, integral_Icc_eq_integral_Ioc, smul_eq_mul, sub_sub_cancel,
            mul_div_cancel₀ _ hΘ.ne']
      _ ≤ e + e := by linarith
  rw [sub_sub_cancel] at hmain
  change |y t| ≤ ε
  have h3e : 3 * e = ε := by unfold e; ring
  linarith

end GasFollowsEuler.GoodTimesAux
