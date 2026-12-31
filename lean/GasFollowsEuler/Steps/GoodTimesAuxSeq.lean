-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxCell

public import GasFollowsEuler.Steps.GoodTimesAuxRigid

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Sequences of solutions with small dissipation

Let `g_n` be solutions on `[0, 1]` with a common bound for the norm, whose collisions on bounded sets and whose dissipation
tend to zero, and whose entropy relative to `M_n` is bounded, where `M_n` tends to one Maxwellian `M` at every point. Then
`g_n(1)` tends to `M` in the mean on bounded intervals, for a subsequence.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The collision operator at a point of the phase space. -/
noncomputable def Qat (g : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := Q (fun w => g s (z.1, w)) z.2

/-- The hypotheses on the sequence. -/
structure SeqHyp (p W : ℝ) (g : ℕ → ℝ → Phase → ℝ) : Prop where
  meas : ∀ n, Measurable (Function.uncurry (g n))
  nonneg : ∀ n t z, 0 ≤ g n t z
  bound : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * g n t z ≤ W
  mild : ∀ n, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    IntervalIntegrable (fun s => Qat (g n) s (sh s z)) volume t t' ∧
    g n t' (sh t' z) - g n t (sh t z) = ∫ s in t..t', Qat (g n) s (sh s z)
  coll : ∀ L : ℝ, Tendsto (fun n => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-L) L ×ˢ (univ : Set Vec3),
    ENNReal.ofReal |Qat (g n) s z|) atTop (𝓝 0)
  diss : Tendsto (fun n => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x : ℝ, entProd (fun v => g n s (x, v))) atTop (𝓝 0)

lemma Qat_meas {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun q : ℝ × Phase => ENNReal.ofReal |Qat g q.1 q.2|) :=
  (core_meas_abs (meas_Q_slice hg)).ennreal_ofReal

lemma win_prod {β : Type*} [MeasureSpace β] [SFinite (volume : Measure β)] {F : ℝ × β → ℝ≥0∞} (hF : Measurable F)
    (S : Set ℝ) (T : Set β) : (∫⁻ q in S ×ˢ T, F q) = ∫⁻ t in S, ∫⁻ z in T, F (t, z) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]

/-- The change along the free paths is at most the integral of the collisions. -/
lemma transport_le {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g))
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s => Qat g s (sh s z)) volume t t' ∧
      g t' (sh t' z) - g t (sh t z) = ∫ s in t..t', Qat g s (sh s z))
    {t t' Λ R : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    (∫⁻ z in Icc (-Λ) Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}, ENNReal.ofReal |g t z - g t' (sh (t' - t) z)|) ≤
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3), ENNReal.ofReal |Qat g s z| := by
  let B : Set Phase := Icc (-Λ) Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}
  let E : Set Phase := Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3)
  have hB : MeasurableSet B := measurableSet_Icc.prod (measurableSet_le measurable_norm measurable_const)
  have hE : MeasurableSet E := measurableSet_Icc.prod MeasurableSet.univ
  let h : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal |g t z - g t' (sh (t' - t) z)|
  have hh : Measurable h :=
    (core_meas_abs ((meas_f_time hg t).sub ((meas_f_time hg t').comp (measurable_sh _)))).ennreal_ofReal
  have hq := Qat_meas hg
  let k : ℝ × Phase → ℝ≥0∞ := fun q => E.indicator (fun z => ENNReal.ofReal |Qat g q.1 z|) q.2
  have hk : Measurable k := by
    have h1 : k = (univ ×ˢ E).indicator (fun q : ℝ × Phase => ENNReal.ofReal |Qat g q.1 q.2|) := by
      ext q
      by_cases hz : q.2 ∈ E
      · rw [indicator_of_mem (show q ∈ univ ×ˢ E from ⟨mem_univ _, hz⟩)]
        exact indicator_of_mem hz _
      · rw [indicator_of_notMem (show q ∉ univ ×ˢ E from fun h => hz h.2)]
        exact indicator_of_notMem hz _
    rw [h1]
    exact hq.indicator (MeasurableSet.univ.prod hE)
  have hks : Measurable (fun q : ℝ × Phase => k (q.1, sh q.1 q.2)) :=
    hk.comp (measurable_fst.prodMk measurable_sh_uncurry)
  calc (∫⁻ z in B, h z) = ∫⁻ z, B.indicator h z := (lintegral_indicator hB _).symm
    _ = ∫⁻ z, B.indicator h (sh t z) := ((sh_mp t).lintegral_comp (hh.indicator hB)).symm
    _ ≤ ∫⁻ z : Phase, ∫⁻ s in Icc (0 : ℝ) 1, k (s, sh s z) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmild] with z hz
        by_cases hzB : sh t z ∈ B
        · rw [indicator_of_mem hzB]
          have h1 : sh (t' - t) (sh t z) = sh t' z := by rw [sh_add]; congr 1; ring
          have hR : ‖z.2‖ ≤ R := hzB.2
          have hv0 : |z.2 0| ≤ R := by
            have := PiLp.norm_apply_le z.2 (0 : Fin 3)
            rw [Real.norm_eq_abs] at this
            exact this.trans hR
          have hmem : ∀ s ∈ Icc (0 : ℝ) 1, sh s z ∈ E := by
            intro s hs
            refine ⟨?_, mem_univ _⟩
            have h2 : (sh s z).1 = (sh t z).1 + (s - t) * z.2 0 := by simp only [sh_fst]; ring
            have h3 : |(s - t) * z.2 0| ≤ R := by
              rw [abs_mul]
              have h4 : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
              calc |s - t| * |z.2 0| ≤ 1 * R := mul_le_mul h4 hv0 (abs_nonneg _) zero_le_one
                _ = R := one_mul R
            have h5 := abs_le.mp h3
            have h6 := hzB.1
            rw [h2]
            exact ⟨by linarith [h6.1, h5.1], by linarith [h6.2, h5.2]⟩
          have h7 := (hz t ht t' ht').2
          calc h (sh t z) = ‖∫ s in t..t', Qat g s (sh s z)‖ₑ := by
                rw [← h7, Real.enorm_eq_ofReal_abs, abs_sub_comm]
                change ENNReal.ofReal |g t (sh t z) - g t' (sh (t' - t) (sh t z))| = _
                rw [h1]
            _ ≤ ∫⁻ s in uIoc t t', ‖Qat g s (sh s z)‖ₑ := by
                rw [← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
                exact enorm_integral_le_lintegral_enorm _
            _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖Qat g s (sh s z)‖ₑ :=
                lintegral_mono_set fun s hs => by
                  rcases le_total t t' with h8 | h8
                  · rw [uIoc_of_le h8] at hs; exact ⟨ht.1.trans hs.1.le, hs.2.trans ht'.2⟩
                  · rw [uIoc_of_ge h8] at hs; exact ⟨ht'.1.trans hs.1.le, hs.2.trans ht.2⟩
            _ = _ := by
                refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
                simp only [k]
                rw [indicator_of_mem (hmem s hs), Real.enorm_eq_ofReal_abs]
        · rw [indicator_of_notMem hzB]; exact bot_le
    _ = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z : Phase, k (s, sh s z) :=
        lintegral_lintegral_swap (hks.comp measurable_swap).aemeasurable
    _ = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in E, ENNReal.ofReal |Qat g s z| := by
        refine lintegral_congr fun s => ?_
        have h1 : Measurable (fun z => k (s, z)) := hk.comp (measurable_const.prodMk measurable_id)
        rw [(sh_mp s).lintegral_comp h1]
        exact lintegral_indicator hE _

/-- The part of the second moment at large velocities is uniformly small. -/
lemma tail_slab {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (l : ℝ) (hl : 0 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ (1 : ℝ), ∀ a b : ℝ, b - a ≤ l → ∀ h : Phase → ℝ, (∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |h z| ≤ A) →
      (∫⁻ z in Icc a b ×ˢ {v : Vec3 | R < ‖v‖}, ENNReal.ofReal (ang z.2 ^ 2 * |h z|)) ≤ ENNReal.ofReal ε := by
  let δ : ℝ := (p - 5) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let J : ℝ := ∫ v : Vec3, ang v ^ (-((p + 1) / 2))
  have hJi : Integrable (fun v : Vec3 => ang v ^ (-((p + 1) / 2))) := integrable_ang_rpow_neg (by linarith)
  have hJ : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have h1 : Tendsto (fun R : ℝ => l * (A * R ^ (-δ) * J)) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop hδ).const_mul A).mul_const J).const_mul l
    simpa using this
  obtain ⟨R, hR1, hR2⟩ := ((h1.eventually_le_const hε).and (eventually_ge_atTop 1)).exists
  refine ⟨R, hR2, fun a b hab h hh => ?_⟩
  have hR0 : 0 < R := by linarith
  have hsub : MeasurableSet {v : Vec3 | R < ‖v‖} := measurableSet_lt measurable_const measurable_norm
  have hm : Measurable (fun v : Vec3 => ENNReal.ofReal (A * R ^ (-δ) * ang v ^ (-((p + 1) / 2)))) :=
    ((measurable_ang'.pow_const _).const_mul _).ennreal_ofReal
  calc (∫⁻ z in Icc a b ×ˢ {v : Vec3 | R < ‖v‖}, ENNReal.ofReal (ang z.2 ^ 2 * |h z|))
      ≤ ∫⁻ z in Icc a b ×ˢ {v : Vec3 | R < ‖v‖}, ENNReal.ofReal (A * R ^ (-δ) * ang z.2 ^ (-((p + 1) / 2))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem (measurableSet_Icc.prod hsub)] with z hz hzR
        refine ENNReal.ofReal_le_ofReal ?_
        have ha := ang_pos z.2
        have h2 := core_weight_unwrap hz
        have h3 : ang z.2 ^ (-δ) ≤ R ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos hR0 ((le_of_lt hzR.2).trans (norm_le_ang _)) (by linarith)
        calc ang z.2 ^ 2 * |h z| ≤ ang z.2 ^ 2 * (A * ang z.2 ^ (-p)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = A * (ang z.2 ^ (-δ) * ang z.2 ^ (-((p + 1) / 2))) := by
              rw [← Real.rpow_add ha, ← Real.rpow_two]
              rw [show ang z.2 ^ (2 : ℝ) * (A * ang z.2 ^ (-p)) = A * (ang z.2 ^ (2 : ℝ) * ang z.2 ^ (-p)) by ring,
                ← Real.rpow_add ha]
              congr 2; unfold δ; ring
          _ ≤ A * (R ^ (-δ) * ang z.2 ^ (-((p + 1) / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ha.le _)) hA
          _ = _ := by ring
    _ ≤ ∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal (A * R ^ (-δ) * ang z.2 ^ (-((p + 1) / 2))) :=
        lintegral_mono_set (prod_mono le_rfl (subset_univ _))
    _ = ENNReal.ofReal (b - a) * ∫⁻ v, ENNReal.ofReal (A * R ^ (-δ) * ang v ^ (-((p + 1) / 2))) := by
        have hs := lintegral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc a b)) (ν := (volume : Measure Vec3))
          (f := fun _ => 1) aemeasurable_const hm.aemeasurable
        simp only [one_mul, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc] at hs
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact hs
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal (A * R ^ (-δ) * J) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hJi.const_mul _)
          (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)),
          integral_const_mul]
    _ ≤ ENNReal.ofReal l * ENNReal.ofReal (A * R ^ (-δ) * J) := mul_le_mul_left (ENNReal.ofReal_le_ofReal hab) _
    _ = ENNReal.ofReal (l * (A * R ^ (-δ) * J)) := (ENNReal.ofReal_mul hl).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hR1

/-- A sequence tends to zero if it is below null sequences up to any small constant. -/
lemma tendsto_zero_of_split {F : ℕ → ℝ≥0∞}
    (h : ∀ δ > (0 : ℝ), ∃ q : ℕ → ℝ≥0∞, Tendsto q atTop (𝓝 0) ∧ ∀ n, F n ≤ q n + ENNReal.ofReal δ) :
    Tendsto F atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact Eventually.of_forall fun n => by rw [hε']; exact le_top
  have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  obtain ⟨q, hq, hF⟩ := h (ε.toReal / 2) (by positivity)
  have h2 := (ENNReal.tendsto_nhds_zero.mp hq) (ENNReal.ofReal (ε.toReal / 2))
    (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [h2] with n hn
  calc F n ≤ q n + ENNReal.ofReal (ε.toReal / 2) := hF n
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add hn le_rfl
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal hε']

/-- The weighted datum, cut at `W`. -/
noncomputable def dat (p W : ℝ) (g : ℕ → ℝ → Phase → ℝ) (n : ℕ) (z : Phase) : ℝ := min (ang z.2 ^ p * g n 0 z) W

lemma dat_meas {p W : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) (n : ℕ) : Measurable (dat p W g n) :=
  (((measurable_ang'.comp measurable_snd).pow_const p).mul (meas_f_time (hg.meas n) 0)).min measurable_const

lemma dat_bd {p W : ℝ} (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) (n : ℕ) (z : Phase) :
    0 ≤ dat p W g n z ∧ dat p W g n z ≤ W :=
  ⟨le_min (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (hg.nonneg n 0 z)) hW, min_le_right _ _⟩

lemma adv_dat {p W : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) (n : ℕ) (t : ℝ) :
    ∀ᵐ z : Phase ∂volume, adv p (dat p W g n) t z = g n 0 (sh (-t) z) := by
  filter_upwards [ae_sh (-t) (hg.bound n 0 ⟨le_rfl, zero_le_one⟩)] with z hz
  unfold adv dat
  rw [min_eq_left hz, sh_snd, ← mul_assoc, ← Real.rpow_add (ang_pos _), neg_add_cancel, Real.rpow_zero, one_mul]

lemma time_window_le {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), F t ≤ C) :
    (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), F t) ≤ C := by
  calc (∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), F t) ≤ ∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 4), C :=
        setLIntegral_mono measurable_const h
    _ = C * volume (Ioo (1 / 4 : ℝ) (3 / 4)) := setLIntegral_const _ _
    _ ≤ C * 1 := by
        refine mul_le_mul_right ?_ _
        rw [Real.volume_Ioo, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ = C := mul_one C

lemma split_vel (Λ R : ℝ) (F : Phase → ℝ≥0∞) : (∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), F z) ≤
    (∫⁻ z in Icc (-Λ) Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}, F z) + ∫⁻ z in Icc (-Λ) Λ ×ˢ {v : Vec3 | R < ‖v‖}, F z := by
  refine le_trans (lintegral_mono_set fun z hz => ?_) (lintegral_union_le _ _ _)
  rcases le_or_gt ‖z.2‖ R with h | h
  · exact Or.inl ⟨hz.1, h⟩
  · exact Or.inr ⟨hz.1, h⟩

lemma one_le_ang_sq (v : Vec3) : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]

/-- The solutions are near solutions of the free transport equation. -/
lemma diff_zero {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    Tendsto (fun n => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-Λ) Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g n q.1 q.2 - adv p (dat p W g n) q.1 q.2|) atTop (𝓝 0) := by
  refine tendsto_zero_of_split fun δ hδ => ?_
  obtain ⟨R, hR, htail⟩ := tail_slab hp hW (2 * Λ) (by linarith) hδ
  refine ⟨_, hg.coll (Λ + R), fun n => ?_⟩
  have hm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g n q.1 q.2 - adv p (dat p W g n) q.1 q.2|) :=
    (core_meas_abs ((hg.meas n).sub (adv_meas p (dat_meas hg n)))).ennreal_ofReal
  rw [win_prod hm]
  refine time_window_le fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (split_vel Λ R _).trans (add_le_add ?_ ?_)
  · refine le_trans (le_of_eq ?_) (transport_le (hg.meas n) (hg.mild n) ht' ⟨le_rfl, zero_le_one⟩)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (adv_dat hg n t)] with z hz
    rw [hz, zero_sub]
  · refine le_trans (lintegral_mono_ae ?_) (htail (-Λ) Λ (by linarith)
      (fun z => g n t z - adv p (dat p W g n) t z) ?_)
    · refine Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_ang_sq _)
    · filter_upwards [hg.bound n t ht'] with z hz
      have h1 := adv_bound (p := p) (dat_bd hW hg n) t z
      have ha : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg (ang_pos _).le _
      have h2 : 0 ≤ ang z.2 ^ p * g n t z := mul_nonneg ha (hg.nonneg n t z)
      have h3 : 0 ≤ ang z.2 ^ p * adv p (dat p W g n) t z := mul_nonneg ha h1.1
      have h4 : ang z.2 ^ p * |g n t z - adv p (dat p W g n) t z| =
          |ang z.2 ^ p * g n t z - ang z.2 ^ p * adv p (dat p W g n) t z| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ha]
      rw [h4]
      exact abs_le.mpr ⟨by linarith [h1.2], by linarith⟩

/-- **Strong convergence** of a subsequence, and the form of the limit. -/
lemma seq_strong (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) :
    ∃ (φ : ℕ → ℕ) (G₀ : Phase → ℝ), StrictMono φ ∧ Measurable G₀ ∧ (∀ z, 0 ≤ G₀ z) ∧
      (∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-Λ) Λ ×ˢ (univ : Set Vec3)),
        ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) atTop (𝓝 0)) ∧
      ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume),
        (∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = 0) ∨
        ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
          ∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = maxwellian ρ u temp v := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨φ, h, hφ, hhm, hhb, hlim⟩ := weak_star (μ := (volume : Measure Phase)) hW (dat p W g) (dat_meas hg)
    (dat_bd hW hg)
  let G₀ : Phase → ℝ := fun z => ang z.2 ^ (-p) * h z
  have hGm : Measurable G₀ := ((measurable_ang'.comp measurable_snd).pow_const _).mul hhm
  have hGadv : ∀ t z, adv p h t z = G₀ (sh (-t) z) := fun t z => rfl
  have hcell : ∀ a : ℝ, Tendsto (fun k => ∫⁻ q in cell₃ a, ENNReal.ofReal |g (φ k) q.1 q.2 - adv p h q.1 q.2|)
      atTop (𝓝 0) ∧
      ∀ᵐ q : ℝ × ℝ ∂volume.restrict (cell₂ a), (∀ᵐ v : Vec3 ∂volume, adv p h q.1 (q.2, v) = 0) ∨
        ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
          ∀ᵐ v : Vec3 ∂volume, adv p h q.1 (q.2, v) = maxwellian ρ u temp v := by
    intro a
    let L : ℝ := |a| + 2
    have hL : 0 ≤ L := by unfold L; positivity
    have hsub1 : Ioc a (a + 1) ⊆ Ioo (-L) L := fun x hx => by
      have h1 := neg_abs_le a
      have h2 := le_abs_self a
      exact ⟨by unfold L; linarith [hx.1], by unfold L; linarith [hx.2]⟩
    have hsub3 : cell₃ a ⊆ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-L) L ×ˢ (univ : Set Vec3)) :=
      prod_mono le_rfl (prod_mono (hsub1.trans Ioo_subset_Icc_self) le_rfl)
    have hIoo : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine cell_strong H hp hW (g := fun k => g (φ k)) (γ := fun k => adv p (dat p W g (φ k))) (G := adv p h)
      (fun k => hg.meas _) (fun k => adv_meas p (dat_meas hg _)) (adv_meas p hhm) (fun k => hg.nonneg _)
      (fun k t ht => hg.bound _ t (hIoo ht)) (fun k t z => adv_le hp0 (dat_bd hW hg _) t z)
      (fun t z => adv_bound hhb t z) a ?_ ?_ ?_ ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((diff_zero hp hW hg L hL).comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      exact lintegral_mono_set hsub3
    · intro χ hχ hχ'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (adv_avg H.averaging hp0 hW (fun k => dat_meas hg (φ k)) hhm (fun k => dat_bd hW hg (φ k)) hhb hlim χ L hχ hχ')
        (fun _ => bot_le) fun k => ?_
      exact lintegral_mono_set (prod_mono le_rfl hsub1)
    · intro ψ hψ
      have hsub4 : cell₃ a ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase) :=
        prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)
      have h1 := adv_weak hp0 (fun k => dat_meas hg (φ k)) hhm (fun k => dat_bd hW hg (φ k)) hhb hlim
        ((cell₃ a).indicator ψ) (((integrable_indicator_iff (cell₃_meas a)).mpr hψ).integrableOn)
      have h2 : ∀ F : ℝ × Phase → ℝ, (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), F q * (cell₃ a).indicator ψ q) =
          ∫ q in cell₃ a, F q * ψ q := by
        intro F
        have h3 : (fun q => F q * (cell₃ a).indicator ψ q) = (cell₃ a).indicator (fun q => F q * ψ q) := by
          ext q; by_cases hq : q ∈ cell₃ a <;> simp [hq]
        rw [h3, setIntegral_indicator (cell₃_meas a), inter_eq_self_of_subset_right hsub4]
      simp_rw [h2] at h1
      exact h1
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hg.coll L).comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      refine (lintegral_mono_set (hsub3.trans (prod_mono hIoo le_rfl))).trans (le_of_eq ?_)
      exact win_prod (Qat_meas (hg.meas (φ k))) _ _
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hg.diss.comp hφ.tendsto_atTop) (fun _ => bot_le) fun k => ?_
      refine (lintegral_mono_set (prod_mono hIoo (subset_univ _))).trans (le_of_eq ?_)
      rw [win_prod (meas_entProd (hg.meas (φ k)))]
      simp only [Measure.restrict_univ, Function.comp_apply]
  refine ⟨φ, G₀, hφ, hGm, fun z => mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (hhb z).1, ?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨N, hN⟩ := exists_nat_ge (Λ + 1)
    have hcov : Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-Λ) Λ ×ˢ (univ : Set Vec3)) ⊆
        ⋃ i : Fin (2 * N), cell₃ (-(N : ℝ) + (i : ℕ)) := by
      intro q hq
      have hx := hq.2.1
      let m := ⌈q.2.1 + N⌉₊
      have hpos : 0 < q.2.1 + N := by linarith [hx.1]
      have h1 : q.2.1 + N ≤ m := Nat.le_ceil _
      have h2 : (m : ℝ) < q.2.1 + N + 1 := Nat.ceil_lt_add_one hpos.le
      have h3 : 0 < m := Nat.ceil_pos.mpr hpos
      have h4 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast [Nat.cast_sub h3]; ring
      have h5 : m - 1 < 2 * N := by
        have : (m : ℝ) < 2 * N + 1 := by linarith [hx.2]
        have : m < 2 * N + 1 := by exact_mod_cast this
        omega
      refine mem_iUnion.mpr ⟨⟨m - 1, h5⟩, hq.1, ⟨?_, ?_⟩, mem_univ _⟩
      · simp only [h4]; linarith
      · simp only [h4]; linarith
    have hsum : Tendsto (fun k => ∑ i : Fin (2 * N), ∫⁻ q in cell₃ (-(N : ℝ) + (i : ℕ)),
        ENNReal.ofReal |g (φ k) q.1 q.2 - adv p h q.1 q.2|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin (2 * N))) fun i _ => (hcell (-(N : ℝ) + (i : ℕ))).1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun k => ?_
    refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    rw [tsum_fintype]
    rfl
  · have h1 : ((volume : Measure ℝ).restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod (volume : Measure ℝ) =
        volume.restrict (⋃ i : ℤ, cell₂ (i : ℝ)) := by
      have h2 : (⋃ i : ℤ, cell₂ (i : ℝ)) = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set ℝ) := by
        ext q
        simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨hi.1, mem_univ _⟩
        · intro hq
          refine ⟨⌈q.2⌉ - 1, hq.1, ?_, ?_⟩
          · push_cast; linarith [Int.ceil_lt_add_one q.2]
          · push_cast; linarith [Int.le_ceil q.2]
      rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [(hcell i).2] with q hq
    have h3 : ∀ v : Vec3, adv p h q.1 (q.2, v) = G₀ (q.2 - q.1 * v 0, v) := fun v => by
      rw [hGadv]; unfold sh; congr 2; simp only; ring
    simp_rw [h3] at hq
    exact hq

lemma relDensity_tendsto {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hb0 : 0 < b₀) (hbn : ∀ n, 0 < b n) :
    Tendsto (fun n => relDensity (a n) (b n)) atTop (𝓝 (relDensity a₀ b₀)) := by
  have hform : ∀ x y : ℝ, 0 < y → relDensity x y = y * (x / y * Real.log (x / y)) - x + y := by
    intro x y hy
    unfold relDensity
    rw [← mul_assoc, mul_div_cancel₀ _ hy.ne']
  rw [hform a₀ b₀ hb0]
  have h1 := (Real.continuous_mul_log.tendsto (a₀ / b₀)).comp (ha.div hb hb0.ne')
  refine (((hb.mul h1).sub ha).add hb).congr fun n => ?_
  rw [hform _ _ (hbn n)]
  rfl

/-- The entropy of the limit is finite. -/
lemma seq_entropy {p W H₁ : ℝ} {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) {G₀ : Phase → ℝ} (hGm : Measurable G₀)
    (hG0 : ∀ z, 0 ≤ G₀ z) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hstrong : ∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-Λ) Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) atTop (𝓝 0))
    {M : Vec3 → ℝ} (hM : Measurable M) (hM0 : ∀ v, 0 < M v) {Mn : ℕ → ℝ → Phase → ℝ}
    (hMm : ∀ n, Measurable (Function.uncurry (Mn n))) (hMn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < Mn n t z)
    (hMlim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, Tendsto (fun n => Mn n t z) atTop (𝓝 (M z.2)))
    (hent : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, relEnt (g n t) (Mn n t) ≤ ENNReal.ofReal H₁) :
    (∫⁻ z : Phase, ENNReal.ofReal (relDensity (G₀ z) (M z.2))) < ⊤ := by
  have hIoo : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let E : ℕ → Set (ℝ × Phase) := fun N => Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-(N : ℝ)) N ×ˢ (univ : Set Vec3))
  let G : ℝ × Phase → ℝ := fun q => G₀ (sh (-q.1) q.2)
  have hGm' : Measurable G := hGm.comp (measurable_sh_uncurry.comp (measurable_fst.neg.prodMk measurable_snd))
  let F : ℝ × Phase → ℝ≥0∞ := fun q => ENNReal.ofReal (relDensity (G q) (M q.2.2))
  have hFm : Measurable F := (measurable_relDensity.comp (hGm'.prodMk (hM.comp measurable_snd.snd))).ennreal_ofReal
  have hEm : ∀ N, MeasurableSet (E N) := fun N => measurableSet_Ioo.prod (measurableSet_Icc.prod MeasurableSet.univ)
  have h1 : ∀ N : ℕ, (∫⁻ q in E N, F q) ≤ ENNReal.ofReal H₁ := by
    intro N
    have hgm : ∀ k, Measurable (fun q : ℝ × Phase => g (φ k) q.1 q.2) := fun k => hg.meas (φ k)
    have h2 : TendstoInMeasure (volume.restrict (E N)) (fun k q => g (φ k) q.1 q.2) atTop G := by
      refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero ENNReal.one_ne_top ?_
      refine (hstrong N (Nat.cast_nonneg N)).congr fun k => ?_
      rw [eLpNorm_one_eq_lintegral_enorm ((hgm k).sub hGm').aestronglyMeasurable]
      refine lintegral_congr fun q => ?_
      rw [Real.enorm_eq_ofReal_abs]
      rfl
    obtain ⟨ns, hnsm, hns⟩ := h2.exists_seq_tendsto_ae
    let f : ℕ → ℝ × Phase → ℝ≥0∞ := fun k q =>
      ENNReal.ofReal (relDensity (g (φ (ns k)) q.1 q.2) (Mn (φ (ns k)) q.1 q.2))
    have hfm : ∀ k, Measurable (f k) := fun k =>
      (measurable_relDensity.comp ((hg.meas _).prodMk (hMm _))).ennreal_ofReal
    have h3 : (∫⁻ q in E N, F q) = ∫⁻ q in E N, liminf (fun k => f k q) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [hns, ae_restrict_mem (hEm N)] with q hq hqE
      have ht := hIoo hqE.1
      have h4 : Tendsto (fun k => Mn (φ (ns k)) q.1 q.2) atTop (𝓝 (M q.2.2)) :=
        (hMlim q.1 ht q.2).comp (hφ.tendsto_atTop.comp hnsm.tendsto_atTop)
      have h5 := relDensity_tendsto hq h4 (hM0 _) (fun k => hMn _ _ ht _)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp h5).liminf_eq.symm
    rw [h3]
    refine (lintegral_liminf_le hfm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun k => ?_)).trans (liminf_const (ENNReal.ofReal H₁)).le
    rw [win_prod (hfm k)]
    refine time_window_le fun t ht => ?_
    exact (setLIntegral_le_lintegral _ _).trans (hent (φ (ns k)) t (hIoo ht))
  have h2 : (∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set Phase), F q) ≤ ENNReal.ofReal H₁ := by
    have h3 : (⋃ N, E N) = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set Phase) := by
      ext q
      simp only [mem_iUnion]
      constructor
      · rintro ⟨N, hN⟩; exact ⟨hN.1, mem_univ _⟩
      · intro hq
        obtain ⟨N, hN⟩ := exists_nat_ge |q.2.1|
        exact ⟨N, hq.1, abs_le.mp hN, mem_univ _⟩
    rw [← h3, setLIntegral_iUnion_of_directed]
    · exact iSup_le h1
    · refine directed_of_isDirected_le fun N N' hNN => ?_
      have : (N : ℝ) ≤ N' := Nat.cast_le.mpr hNN
      exact prod_mono le_rfl (prod_mono (Icc_subset_Icc (by linarith) this) le_rfl)
  rw [win_prod hFm] at h2
  have h3 : ∀ t : ℝ, (∫⁻ z in (univ : Set Phase), F (t, z)) = ∫⁻ z : Phase, ENNReal.ofReal (relDensity (G₀ z) (M z.2)) := by
    intro t
    rw [Measure.restrict_univ]
    have hm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (G₀ z) (M z.2))) :=
      (measurable_relDensity.comp (hGm.prodMk (hM.comp measurable_snd))).ennreal_ofReal
    exact (sh_mp (-t)).lintegral_comp hm
  simp_rw [h3] at h2
  rw [setLIntegral_const] at h2
  by_contra h4
  rw [not_lt, top_le_iff] at h4
  have h5 : (volume : Measure ℝ) (Ioo (1 / 4 : ℝ) (3 / 4)) ≠ 0 := by
    rw [Real.volume_Ioo]; norm_num
  rw [h4, ENNReal.top_mul h5] at h2
  exact absurd (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top) (lt_irrefl _)

/-- The convergence at the end of the time interval. -/
lemma seq_final {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {M : Vec3 → ℝ} (hM : Measurable M) {C : ℝ} (hMC : ∀ v, ang v ^ p * |M v| ≤ C)
    (hstrong : ∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-Λ) Λ ×ˢ (univ : Set Vec3)),
      ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) atTop (𝓝 0)) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    Tendsto (fun k => ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - M z.2|)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (mul_nonneg (Real.rpow_nonneg (ang_pos 0).le _) (abs_nonneg _)).trans (hMC 0)
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hvol : (volume : Measure ℝ) (Ioo (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Ioo]; norm_num
  have h2half : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  refine tendsto_zero_of_split fun δ hδ => ?_
  obtain ⟨R, hR, htail⟩ := tail_slab hp (add_nonneg hW hC) (2 * Λ) (by linarith) hδ
  have hR0 : 0 ≤ R := by linarith
  let Qk : ℕ → ℝ≥0∞ := fun k => ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ z in Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3),
    ENNReal.ofReal |Qat (g (φ k)) s z|
  let Sk : ℕ → ℝ≥0∞ := fun k => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3)),
    ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|
  have hlim : Tendsto (fun k => ENNReal.ofReal (1 + R ^ 2) * (Qk k + 2 * Sk k)) atTop (𝓝 0) := by
    have h1 : Tendsto Qk atTop (𝓝 0) := (hg.coll (Λ + R)).comp hφ.tendsto_atTop
    have h2 : Tendsto Sk atTop (𝓝 0) := hstrong (Λ + R) (by linarith)
    have h3 := ENNReal.Tendsto.const_mul (a := 2) h2 (Or.inr (by norm_num))
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + R ^ 2)) (h1.add h3) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h4
  refine ⟨_, hlim, fun k => ?_⟩
  have hgm := hg.meas (φ k)
  let B : Set Phase := Icc (-Λ) Λ ×ˢ {v : Vec3 | ‖v‖ ≤ R}
  let E : Set Phase := Icc (-(Λ + R)) (Λ + R) ×ˢ (univ : Set Vec3)
  have hB : MeasurableSet B := measurableSet_Icc.prod (measurableSet_le measurable_norm measurable_const)
  have hE : MeasurableSet E := measurableSet_Icc.prod MeasurableSet.univ
  have hdm : ∀ t : ℝ, Measurable (fun z : Phase => ENNReal.ofReal |g (φ k) t z - M z.2|) := fun t =>
    (core_meas_abs ((meas_f_time hgm t).sub (hM.comp measurable_snd))).ennreal_ofReal
  let Y : ℝ≥0∞ := ∫⁻ z in B, ENNReal.ofReal |g (φ k) 1 z - M z.2|
  -- comparison with each time in the middle
  have hYt : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), Y ≤ Qk k + ∫⁻ z in E, ENNReal.ofReal |g (φ k) t z - M z.2| := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm1 : Measurable (fun z : Phase => ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)|) :=
      (core_meas_abs ((meas_f_time hgm 1).sub ((meas_f_time hgm t).comp (measurable_sh _)))).ennreal_ofReal
    calc Y ≤ ∫⁻ z in B, (ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)| +
          ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ = (∫⁻ z in B, ENNReal.ofReal |g (φ k) 1 z - g (φ k) t (sh (t - 1) z)|) +
          ∫⁻ z in B, ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2| := lintegral_add_left hm1 _
      _ ≤ _ := by
          refine add_le_add (transport_le hgm (hg.mild (φ k)) h1I htI) ?_
          calc (∫⁻ z in B, ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|)
              = ∫⁻ z, B.indicator (fun z => ENNReal.ofReal |g (φ k) t (sh (t - 1) z) - M z.2|) z :=
                (lintegral_indicator hB _).symm
            _ ≤ ∫⁻ z, E.indicator (fun z => ENNReal.ofReal |g (φ k) t z - M z.2|) (sh (t - 1) z) := by
                refine lintegral_mono fun z => ?_
                by_cases hz : z ∈ B
                · have hz' : sh (t - 1) z ∈ E := by
                    refine ⟨?_, mem_univ _⟩
                    have hv0 : |z.2 0| ≤ R := by
                      have := PiLp.norm_apply_le z.2 (0 : Fin 3)
                      rw [Real.norm_eq_abs] at this
                      exact this.trans hz.2
                    have h3 : |(t - 1) * z.2 0| ≤ R := by
                      rw [abs_mul]
                      have h4 : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [htI.1], by linarith [htI.2]⟩
                      calc |t - 1| * |z.2 0| ≤ 1 * R := mul_le_mul h4 hv0 (abs_nonneg _) zero_le_one
                        _ = R := one_mul R
                    have h5 := abs_le.mp h3
                    have h6 := hz.1
                    rw [sh_fst]
                    exact ⟨by linarith [h6.1, h5.1], by linarith [h6.2, h5.2]⟩
                  rw [indicator_of_mem hz, indicator_of_mem hz']
                  exact le_rfl
                · rw [indicator_of_notMem hz]; exact bot_le
            _ = ∫⁻ z, E.indicator (fun z => ENNReal.ofReal |g (φ k) t z - M z.2|) z :=
                (sh_mp (t - 1)).lintegral_comp ((hdm t).indicator hE)
            _ = _ := lintegral_indicator hE _
  have hY : Y ≤ Qk k + 2 * Sk k := by
    have hSm : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) :=
      (core_meas_abs (hgm.sub (hM.comp measurable_snd.snd))).ennreal_ofReal
    have h1 : Y * ENNReal.ofReal (1 / 2) ≤ Qk k * ENNReal.ofReal (1 / 2) + Sk k := by
      calc Y * ENNReal.ofReal (1 / 2) = ∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 4), Y := by rw [setLIntegral_const, hvol]
        _ ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (3 / 4), (Qk k + ∫⁻ z in E, ENNReal.ofReal |g (φ k) t z - M z.2|) :=
            setLIntegral_mono' measurableSet_Ioo hYt
        _ = Qk k * ENNReal.ofReal (1 / 2) + Sk k := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, hvol]
            congr 1
            exact (win_prod hSm _ _).symm
    calc Y = 2 * (Y * ENNReal.ofReal (1 / 2)) := by rw [mul_comm Y, ← mul_assoc, h2half, one_mul]
      _ ≤ 2 * (Qk k * ENNReal.ofReal (1 / 2) + Sk k) := mul_le_mul_right h1 _
      _ = Qk k + 2 * Sk k := by rw [mul_add, mul_comm (Qk k), ← mul_assoc, h2half, one_mul]
  refine (split_vel Λ R _).trans (add_le_add ?_ ?_)
  · calc (∫⁻ z in B, ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - M z.2|))
        ≤ ∫⁻ z in B, ENNReal.ofReal (1 + R ^ 2) * ENNReal.ofReal |g (φ k) 1 z - M z.2| := by
          refine setLIntegral_mono' hB fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
          rw [ang_sq]
          have := pow_le_pow_left₀ (norm_nonneg _) hz.2 2
          linarith
      _ = ENNReal.ofReal (1 + R ^ 2) * Y := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right hY _
  · refine htail (-Λ) Λ (by linarith) (fun z => g (φ k) 1 z - M z.2) ?_
    filter_upwards [hg.bound (φ k) 1 h1I] with z hz
    exact core_difference_bound z.2 (by rwa [abs_of_nonneg (hg.nonneg _ _ _)]) (hMC z.2)

/-- **The limit of a sequence.** -/
theorem seq_limit (H : CitedInputs) {p W H₁ : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : ℕ → ℝ → Phase → ℝ} (hg : SeqHyp p W g)
    {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁) (hθ₁ : 0 < θ₁) {Mn : ℕ → ℝ → Phase → ℝ}
    (hMm : ∀ n, Measurable (Function.uncurry (Mn n))) (hMn : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < Mn n t z)
    (hMlim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, Tendsto (fun n => Mn n t z) atTop (𝓝 (maxwellian ρ₁ u₁ θ₁ z.2)))
    (hent : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, relEnt (g n t) (Mn n t) ≤ ENNReal.ofReal H₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ Λ : ℝ, 0 ≤ Λ → Tendsto (fun k => ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |g (φ k) 1 z - maxwellian ρ₁ u₁ θ₁ z.2|)) atTop (𝓝 0) := by
  let M : Vec3 → ℝ := maxwellian ρ₁ u₁ θ₁
  have hM : Measurable M := core_M_meas _ _ _
  have hM0 : ∀ v, 0 < M v := maxwellian_pos hρ₁ hθ₁ u₁
  obtain ⟨C, hC, hMC⟩ := core_M_bound p ρ₁ θ₁ u₁ (by linarith) hρ₁ hθ₁
  obtain ⟨φ, G₀, hφ, hGm, hG0, hstrong, hloc⟩ := seq_strong H hp hW hg
  have hfin := seq_entropy hg hGm hG0 hφ hstrong hM hM0 hMm hMn hMlim hent
  have hGM := rigid hGm hG0 hρ₁ hθ₁ hfin hloc
  refine ⟨φ, hφ, seq_final hp hW hg hφ hM hMC fun Λ hΛ => ?_⟩
  refine (hstrong Λ hΛ).congr fun k => ?_
  have hm1 : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - G₀ (sh (-q.1) q.2)|) :=
    (core_meas_abs ((hg.meas (φ k)).sub
      (hGm.comp (measurable_sh_uncurry.comp (measurable_fst.neg.prodMk measurable_snd))))).ennreal_ofReal
  have hm2 : Measurable (fun q : ℝ × Phase => ENNReal.ofReal |g (φ k) q.1 q.2 - M q.2.2|) :=
    (core_meas_abs ((hg.meas (φ k)).sub (hM.comp measurable_snd.snd))).ennreal_ofReal
  rw [win_prod hm1, win_prod hm2]
  refine lintegral_congr fun t => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_sh (-t) hGM)] with z hz
  rw [hz]
  rfl

end GasFollowsEuler.GoodTimesAux
