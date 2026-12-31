-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxBase

@[expose] public section

/-!
# Large velocities

If the collision frequency is at least `c₀ ⟨v⟩` in a time interval, the values of a solution at large velocities become small
in the weighted norm at the end of the interval. The proof uses Zhu's bound for the gain term for the function that is
`lam f` for bounded velocities and `f` for large ones.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Measurability and slices -/

lemma meas_Q_slice {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × Phase => Q (fun w => f q.1 (q.2.1, w)) q.2.2) :=
  core_Q_meas (fun z : (ℝ × Phase) × Vec3 => Function.uncurry f (z.1.1, z.1.2.1, z.2)) (fun z => z.2.2)
    (hf.comp (by fun_prop)) (by fun_prop)

lemma meas_nu_slice {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × Phase => nu (fun w => f q.1 (q.2.1, w)) q.2.2) := by
  unfold nu
  refine core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => ‖q.2.2 - w‖ * f q.1 (q.2.1, w)) ?_
  have h1 : Measurable (fun z : (ℝ × Phase) × Vec3 => Function.uncurry f (z.1.1, z.1.2.1, z.2)) :=
    hf.comp (by fun_prop)
  exact Measurable.mul (by fun_prop) h1

lemma meas_f_slice {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t x : ℝ) :
    Measurable (fun w : Vec3 => f t (x, w)) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma meas_f_time {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t : ℝ) : Measurable (f t) :=
  hf.comp (measurable_const.prodMk measurable_id)

/-- A property that holds at each time almost everywhere, holds along almost every free path at almost every time. -/
lemma ae_path {t₀ a t : ℝ} {P : ℝ × Phase → Prop} (hm : MeasurableSet {q | P q})
    (h : ∀ s ∈ Icc a t, ∀ᵐ z : Phase ∂volume, P (s, z)) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂(volume.restrict (Icc a t)), P (s, sh (s - t₀) z) := by
  have hmap : Measurable (fun q : ℝ × Phase => (q.1, sh (q.1 - t₀) q.2)) :=
    measurable_fst.prodMk (measurable_sh_uncurry.comp ((measurable_fst.sub_const t₀).prodMk measurable_snd))
  have hset : MeasurableSet {q : ℝ × Phase | P (q.1, sh (q.1 - t₀) q.2)} := hmap hm
  refine (Measure.ae_ae_comm (p := fun (s : ℝ) (z : Phase) => P (s, sh (s - t₀) z)) hset).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ae_sh (s - t₀) (h s hs)

/-! ### A differential inequality -/

lemma cont_of_he {z D : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧ z t - z b = ∫ s in b..t, D s) :
    ContinuousOn z (Icc a t) := by
  have h1 : ContinuousOn (fun b => ∫ s in b..t, D s) (uIcc a t) :=
    intervalIntegral.continuousOn_primitive_interval_left
      ((he a ⟨le_rfl, hat⟩).1.1.congr_set_ae (by rw [uIcc_of_le hat]; exact Ioc_ae_eq_Icc.symm))
  rw [uIcc_of_le hat] at h1
  refine ((continuousOn_const (c := z t)).sub h1).congr fun b hb => ?_
  have := (he b hb).2
  change z b = z t - ∫ s in b..t, D s
  linarith

/-- If `z' ≤ ν (K - z)` with `ν ≥ c`, then `z` is at most `K` up to an exponentially small term. -/
lemma damped_upper {z D : ℝ → ℝ} {a t c K A : ℝ} (hat : a ≤ t) (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hstart : z a ≤ A) (h0 : ∀ s ∈ Icc a t, 0 ≤ z s)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧ z t - z b = ∫ s in b..t, D s)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a t), ∃ ν ≥ c, D s ≤ ν * (K - z s)) :
    z t ≤ Real.exp (-(c * (t - a))) * A + K := by
  have hexp : 0 ≤ Real.exp (-(c * (t - a))) * A := by positivity
  by_cases hS : ∃ b ∈ Icc a t, z b ≤ K
  · -- the last time when `z ≤ K`
    have hcont := cont_of_he hat he
    have hcomp : IsCompact (Icc a t ∩ z ⁻¹' Iic K) :=
      isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨b, ⟨hb, hbK⟩, hbmax⟩ := hcomp.exists_isGreatest (by
      obtain ⟨b, hb, hbK⟩ := hS
      exact ⟨b, hb, hbK⟩)
    have hzb : z b ≤ K := hbK
    have h1 : (∫ s in b..t, D s) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hb.2]
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hb.1)) hd, ae_restrict_mem measurableSet_Ioc] with s hs hs'
      obtain ⟨ν, hν, h1⟩ := hs
      have h2 : K < z s := by
        by_contra hcon
        exact absurd (hbmax ⟨⟨hb.1.trans hs'.1.le, hs'.2⟩, not_lt.mp hcon⟩) (not_le.mpr hs'.1)
      have h3 : 0 ≤ ν * (z s - K) := mul_nonneg (hc.le.trans hν) (by linarith)
      simp only [Pi.zero_apply]
      linarith
    linarith [(he b hb).2]
  · push Not at hS
    refine core_damped_scalar z D (B := 0) hat hc.le hA le_rfl hK hstart he ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd, ae_restrict_mem measurableSet_Ioc]
      with s hs hs'
    obtain ⟨ν, hν, h1⟩ := hs
    have h2 := hS s ⟨hs'.1.le, hs'.2⟩
    refine ⟨?_, by linarith [h0 s ⟨hs'.1.le, hs'.2⟩]⟩
    nlinarith [mul_le_mul_of_nonneg_right hν (by linarith : 0 ≤ z s - K)]

/-! ### The gain term at large velocities -/

lemma tail_int {p : ℝ} (hp : 6 < p) : Integrable (fun v : Vec3 => ang v ^ (1 - p)) := by
  have h := integrable_ang_rpow_neg (α := p - 1) (by linarith)
  simpa [neg_sub] using h

lemma tail_gain (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p : ℝ} (hp : 6 < p) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ W ≥ (0 : ℝ), ∀ lam ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ R' : ℝ, ∃ R ≥ (1 : ℝ),
      ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) → (∀ᵐ v : Vec3 ∂volume, ang v ^ p * g v ≤ W) →
        ∀ E : ℝ, 0 ≤ E → (∀ᵐ v : Vec3 ∂volume, R' ≤ ‖v‖ → ang v ^ p * g v ≤ E) →
          ∀ v : Vec3, R ≤ ‖v‖ → ang v ^ p * Qplus g g v ≤ max (lam * W) E * ((1 - η) * nu g v + ε * ang v) := by
  obtain ⟨η, Cp, hη, hη', hCp, hZ⟩ := hZ4 p hp
  refine ⟨η, ⟨hη, hη'⟩, fun W hW lam hlam ε hε R' => ?_⟩
  obtain ⟨hl0, hl1⟩ := hlam
  -- a radius with a small tail
  let θ : ℝ := lam * ε / (2 * W * (1 + Cp) + 1)
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨ρ, hρ1, hρR, hρ⟩ : ∃ ρ ≥ (0 : ℝ), R' ≤ ρ ∧ (∫ v in {v : Vec3 | ρ ≤ ‖v‖}, ang v ^ (1 - p)) ≤ θ := by
    obtain ⟨ρ, h1, h2, h3⟩ := (((vel_ang_tail_tendsto_zero hp).eventually_le_const hθ).and
      ((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop R'))).exists
    exact ⟨ρ, h2, h3, h1⟩
  refine ⟨max 1 (max (2 * ρ) ((1 + ρ) / η)), le_max_left _ _, fun g hg hg0 hgW E hE hgE v hv => ?_⟩
  have hv1 : 2 * ρ ≤ ‖v‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
  have hv2 : 1 + ρ ≤ η * ang v := by
    have h1 : (1 + ρ) / η ≤ ang v := (((le_max_right _ _).trans (le_max_right _ _)).trans hv).trans (norm_le_ang v)
    rw [div_le_iff₀ hη] at h1
    linarith
  have hv3 : 1 ≤ ‖v‖ := (le_max_left _ _).trans hv
  have hav := ang_pos v
  let N : ℝ := max (lam * W) E
  have hN : 0 ≤ N := hE.trans (le_max_right _ _)
  let F : Vec3 → ℝ := fun w => if ‖w‖ < ρ then lam * g w else g w
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) (hg.const_mul lam) hg
  have hF0 : ∀ w, 0 ≤ F w := fun w => by
    unfold F; split_ifs
    · exact mul_nonneg hl0.le (hg0 w)
    · exact hg0 w
  have hFg : ∀ w, F w ≤ g w := fun w => by
    unfold F; split_ifs
    · exact mul_le_of_le_one_left (hg0 w) hl1
    · exact le_rfl
  have hFN : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |F w| ≤ N := by
    filter_upwards [hgW, hgE] with w h1 h2
    rw [abs_of_nonneg (hF0 w)]
    unfold F; split_ifs with h
    · refine le_trans ?_ (le_max_left _ _)
      calc ang w ^ p * (lam * g w) = lam * (ang w ^ p * g w) := by ring
        _ ≤ lam * W := mul_le_mul_of_nonneg_left h1 hl0.le
    · exact (h2 (hρR.trans (not_lt.mp h))).trans (le_max_right _ _)
  obtain ⟨hfin, hnorm⟩ := core_slice_sup hN hFN
  -- pointwise bounds by powers
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ W * ang w ^ (-p) := by
    filter_upwards [hgW] with w hw
    have h1 : ang w ^ p * |g w| ≤ W := by rwa [abs_of_nonneg (hg0 w)]
    have := core_weight_unwrap h1
    rwa [abs_of_nonneg (hg0 w)] at this
  have hFb : ∀ᵐ w : Vec3 ∂volume, F w ≤ W * ang w ^ (-p) := by
    filter_upwards [hgb] with w hw
    exact (hFg w).trans hw
  have hgi := (core_nu_envelope (by linarith : (5 : ℝ) ≤ p) hW hg hg0 hgb v).1
  have hFi := (core_nu_envelope (by linarith : (5 : ℝ) ≤ p) hW hFm hF0 hFb v).1
  -- the part with large velocities
  have hset : MeasurableSet {w : Vec3 | ρ ≤ ‖w‖} := measurableSet_le measurable_const measurable_norm
  have htail : (∫ w in {w : Vec3 | ρ ≤ ‖w‖}, ‖v - w‖ * g w) ≤ 2 * W * θ * ang v := by
    have h1 : (∫ w in {w : Vec3 | ρ ≤ ‖w‖}, ‖v - w‖ * g w) ≤
        ∫ w in {w : Vec3 | ρ ≤ ‖w‖}, 2 * W * ang v * ang w ^ (1 - p) := by
      refine integral_mono_ae hgi.integrableOn ((tail_int hp).const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_of_ae hgb] with w hw
      have h2 := norm_sub_le_two_ang_mul v w
      have hw0 := ang_pos w
      calc ‖v - w‖ * g w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
            mul_le_mul h2 hw (hg0 w) (by positivity)
        _ = 2 * W * ang v * (ang w * ang w ^ (-p)) := by ring
        _ = 2 * W * ang v * ang w ^ (1 - p) := by
          rw [show (1 - p : ℝ) = 1 + -p by ring, Real.rpow_add hw0, Real.rpow_one]
    refine h1.trans ?_
    rw [integral_const_mul]
    calc 2 * W * ang v * (∫ w in {w : Vec3 | ρ ≤ ‖w‖}, ang w ^ (1 - p)) ≤ 2 * W * ang v * θ :=
          mul_le_mul_of_nonneg_left hρ (by positivity)
      _ = _ := by ring
  have hnuF : nu F v ≤ lam * nu g v + 2 * W * θ * ang v := by
    have h1 : nu F v ≤ ∫ w, (lam * (‖v - w‖ * g w) + {w : Vec3 | ρ ≤ ‖w‖}.indicator (fun w => ‖v - w‖ * g w) w) := by
      refine integral_mono hFi ((hgi.const_mul lam).add (hgi.indicator hset)) fun w => ?_
      simp only
      by_cases h : ‖w‖ < ρ
      · have h' : w ∉ {w : Vec3 | ρ ≤ ‖w‖} := by simpa using h
        rw [indicator_of_notMem h', add_zero]
        unfold F; rw [if_pos h]
        exact le_of_eq (by ring)
      · have h' : w ∈ {w : Vec3 | ρ ≤ ‖w‖} := by simpa using h
        rw [indicator_of_mem h']
        unfold F; rw [if_neg h]
        have : 0 ≤ lam * (‖v - w‖ * g w) := by have := hg0 w; positivity
        linarith
    rw [integral_add (hgi.const_mul lam) (hgi.indicator hset), integral_const_mul, integral_indicator hset] at h1
    unfold nu at h1 ⊢
    linarith
  have hsecond : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤ 2 * W * θ * ang v := by
    refine le_trans ?_ htail
    have hsub : {w : Vec3 | η * ang v ≤ ang w} ⊆ {w : Vec3 | ρ ≤ ‖w‖} := fun w hw => by
      have h1 := core_ang_le w
      simp only [mem_setOf_eq] at hw ⊢
      linarith
    have hs1 : MeasurableSet {w : Vec3 | η * ang v ≤ ang w} := measurableSet_le measurable_const measurable_ang'
    have hc0 : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := fun w => by
      have := PiLp.norm_apply_le (v - w) (0 : Fin 3)
      rw [Real.norm_eq_abs] at this
      rw [abs_sub_comm]
      simpa using this
    calc (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w)
        ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, ‖v - w‖ * g w := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF0 w))
            hgi.integrableOn (Eventually.of_forall fun w => ?_)
          exact mul_le_mul (hc0 w) (hFg w) (hF0 w) (norm_nonneg _)
      _ ≤ ∫ w in {w : Vec3 | ρ ≤ ‖w‖}, ‖v - w‖ * g w :=
          setIntegral_mono_set hgi.integrableOn
            (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hg0 w)) (Eventually.of_forall hsub)
  -- comparison of the gain terms
  have hki := core_kernel_integrable hZ5 hp hW hg hg hg0 hg0 hgb hgb v
  have hKi := core_kernel_integrable hZ5 hp hW hFm hFm hF0 hF0 hFb hFb v
  have hgain : lam * Qplus g g v ≤ Qplus F F v := by
    rw [← core_kernel_integral hki, ← core_kernel_integral hKi, ← integral_const_mul]
    refine integral_mono (hki.const_mul lam) hKi fun z => ?_
    unfold core_kernel
    have hcons := norm_sq_vPost_add_wPost v z.1 z.2
    set a := vPost v z.1 z.2.1 with ha
    set b := wPost v z.1 z.2.1 with hb
    have hab : lam * (g a * g b) ≤ F a * F b := by
      have hga := hg0 a
      have hgb' := hg0 b
      have hgab : 0 ≤ g a * g b := mul_nonneg hga hgb'
      by_cases h1 : ‖a‖ < ρ
      · by_cases h2 : ‖b‖ < ρ
        · exfalso
          have h3 : ‖a‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
          have h4 : ‖b‖ ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
          have h5 : (2 * ρ) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by linarith) hv1 2
          nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ρ]
        · unfold F; rw [if_pos h1, if_neg h2]; exact le_of_eq (by ring)
      · by_cases h2 : ‖b‖ < ρ
        · unfold F; rw [if_neg h1, if_pos h2]; exact le_of_eq (by ring)
        · unfold F; rw [if_neg h1, if_neg h2]; exact mul_le_of_le_one_left hgab hl1
    calc lam * (‖v - z.1‖ * (g a * g b)) = ‖v - z.1‖ * (lam * (g a * g b)) := by ring
      _ ≤ ‖v - z.1‖ * (F a * F b) := mul_le_mul_of_nonneg_left hab (norm_nonneg _)
  have hap : 0 < ang v ^ p := Real.rpow_pos_of_pos hav p
  have hZv := hZ F hFm hF0 hfin v
  have hnu0 : 0 ≤ nu F v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hF0 w)
  have hsec0 : 0 ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w :=
    integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF0 w)
  have hbr : (1 - η) * nu F v + Cp * (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤
      lam * ((1 - η) * nu g v + ε * ang v) := by
    have h1 : (1 - η) * nu F v ≤ (1 - η) * (lam * nu g v) + 2 * W * θ * ang v := by
      have h2 : 0 ≤ 2 * W * θ * ang v := by positivity
      calc (1 - η) * nu F v ≤ (1 - η) * (lam * nu g v + 2 * W * θ * ang v) :=
            mul_le_mul_of_nonneg_left hnuF (by linarith)
        _ ≤ _ := by nlinarith
    have h3 : Cp * (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤ Cp * (2 * W * θ * ang v) :=
      mul_le_mul_of_nonneg_left hsecond hCp.le
    have h4 : 2 * W * (1 + Cp) * θ ≤ lam * ε := by
      unfold θ
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : 0 < lam * ε := by positivity
      nlinarith
    have h5 : 2 * W * (1 + Cp) * θ * ang v ≤ lam * ε * ang v := mul_le_mul_of_nonneg_right h4 hav.le
    nlinarith
  have hmain : lam * (ang v ^ p * Qplus g g v) ≤ lam * (N * ((1 - η) * nu g v + ε * ang v)) := by
    calc lam * (ang v ^ p * Qplus g g v) = ang v ^ p * (lam * Qplus g g v) := by ring
      _ ≤ ang v ^ p * Qplus F F v := mul_le_mul_of_nonneg_left hgain hap.le
      _ ≤ weightedNormVel p F * ((1 - η) * nu F v +
            Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) := hZv
      _ ≤ N * ((1 - η) * nu F v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) :=
          mul_le_mul_of_nonneg_right hnorm
            (add_nonneg (mul_nonneg (by linarith) hnu0) (mul_nonneg hCp.le hsec0))
      _ ≤ N * (lam * ((1 - η) * nu g v + ε * ang v)) := mul_le_mul_of_nonneg_left hbr hN
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmain hl0

/-! ### One step along the paths -/

lemma sol_path {p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∀ᵐ z : Phase ∂volume, ∀ b ∈ Icc t₀ T, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => Q (fun w => f s ((sh (s - t₀) z).1, w)) z.2) volume b t ∧
      f t (sh (t - t₀) z) - f b (sh (b - t₀) z) = ∫ s in b..t, Q (fun w => f s ((sh (s - t₀) z).1, w)) z.2 := by
  filter_upwards [hf.mild] with z hz b hb t ht
  obtain ⟨h1, h2⟩ := hz b hb
  obtain ⟨h3, h4⟩ := hz t ht
  refine ⟨h1.symm.trans h3, ?_⟩
  have h5 := intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h3)
  rw [inv_one, one_mul] at h2 h4
  change f b (sh (b - t₀) z) = _ at h2
  change f t (sh (t - t₀) z) = _ at h4
  rw [h2, h4, ← h5]
  simp only [sh_fst]
  ring

lemma tail_step (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p : ℝ} (hp : 6 < p) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ W ≥ (0 : ℝ), ∀ lam ∈ Ioc (0 : ℝ) 1, ∀ c₀ > (0 : ℝ), ∀ R' : ℝ, ∃ R ≥ (1 : ℝ),
      ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
        (∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) →
          ∀ a t, t₀ ≤ a → a ≤ t → t ≤ T → ∀ E : ℝ, 0 ≤ E →
            (∀ s ∈ Icc a t, ∀ᵐ z : Phase ∂volume, R' ≤ ‖z.2‖ → ang z.2 ^ p * f s z ≤ E) →
            (∀ s ∈ Icc a t, ∀ᵐ z : Phase ∂volume, c₀ * ang z.2 ≤ nu (fun w => f s (z.1, w)) z.2) →
              ∀ᵐ z : Phase ∂volume, R ≤ ‖z.2‖ →
                ang z.2 ^ p * f t z ≤ Real.exp (-(c₀ * (t - a))) * W + (1 - η / 2) * max (lam * W) E := by
  obtain ⟨η, ⟨hη, hη'⟩, hgain⟩ := tail_gain hZ4 hZ5 hp
  refine ⟨η, ⟨hη, hη'⟩, fun W hW lam hlam c₀ hc₀ R' => ?_⟩
  obtain ⟨R, hR, hg⟩ := hgain W hW lam hlam (η / 2 * c₀) (by positivity) R'
  refine ⟨R, hR, fun t₀ T f f₀ hf hw a t ha hat ht E hE hEb hν => ?_⟩
  let N : ℝ := max (lam * W) E
  have hN : 0 ≤ N := hE.trans (le_max_right _ _)
  let P : ℝ × Phase → Prop := fun q => c₀ * ang q.2.2 ≤ nu (fun w => f q.1 (q.2.1, w)) q.2.2 ∧
    (R ≤ ‖q.2.2‖ → ang q.2.2 ^ p * Q (fun w => f q.1 (q.2.1, w)) q.2.2 ≤
      nu (fun w => f q.1 (q.2.1, w)) q.2.2 * ((1 - η / 2) * N - ang q.2.2 ^ p * f q.1 q.2))
  have hmQ := meas_Q_slice hf.meas
  have hmν := meas_nu_slice hf.meas
  have hma : Measurable (fun q : ℝ × Phase => ang q.2.2) := measurable_ang'.comp measurable_snd.snd
  have hmf : Measurable (fun q : ℝ × Phase => f q.1 q.2) := hf.meas
  have hPm : MeasurableSet {q | P q} := by
    refine MeasurableSet.inter (s₁ := {q : ℝ × Phase | c₀ * ang q.2.2 ≤ nu (fun w => f q.1 (q.2.1, w)) q.2.2})
      (s₂ := {q : ℝ × Phase | R ≤ ‖q.2.2‖ → ang q.2.2 ^ p * Q (fun w => f q.1 (q.2.1, w)) q.2.2 ≤
        nu (fun w => f q.1 (q.2.1, w)) q.2.2 * ((1 - η / 2) * N - ang q.2.2 ^ p * f q.1 q.2)})
      (measurableSet_le (hma.const_mul c₀) hmν) ?_
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const measurable_snd.snd.norm).compl.union
      (measurableSet_le ((hma.pow_const p).mul hmQ) (hmν.mul (measurable_const.sub ((hma.pow_const p).mul hmf))))
  have hI : ∀ s ∈ Icc a t, s ∈ Icc t₀ T := fun s hs => ⟨ha.trans hs.1, hs.2.trans ht⟩
  have hPs : ∀ s ∈ Icc a t, ∀ᵐ z : Phase ∂volume, P (s, z) := by
    intro s hs
    have hset : MeasurableSet {z : Phase | P (s, z)} := (measurable_const.prodMk measurable_id) hPm
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    have h1 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, ang v ^ p * f s (x, v) ≤ W ∧
        (R' ≤ ‖v‖ → ang v ^ p * f s (x, v) ≤ E) ∧ c₀ * ang v ≤ nu (fun w => f s (x, w)) v :=
      Measure.ae_ae_of_ae_prod ((hw s (hI s hs)).and ((hEb s hs).and (hν s hs)))
    filter_upwards [h1] with x hx
    filter_upwards [hx] with v hv
    refine ⟨hv.2.2, fun hvR => ?_⟩
    have h2 := hg (fun w => f s (x, w)) (meas_f_slice hf.meas s x) (fun w => hf.nonneg s (hI s hs) _)
      (hx.mono fun _ h => h.1) E hE (hx.mono fun _ h => h.2.1) v hvR
    change ang v ^ p * Q (fun w => f s (x, w)) v ≤
      nu (fun w => f s (x, w)) v * ((1 - η / 2) * N - ang v ^ p * f s (x, v))
    have h3 : η / 2 * c₀ * ang v ≤ η / 2 * nu (fun w => f s (x, w)) v := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv.2.2 (by linarith)
    have h4 : N * ((1 - η) * nu (fun w => f s (x, w)) v + η / 2 * c₀ * ang v) ≤
        N * ((1 - η / 2) * nu (fun w => f s (x, w)) v) :=
      mul_le_mul_of_nonneg_left (by linarith) hN
    change ang v ^ p * Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v ≤ N * _ at h2
    unfold Q
    rw [mul_sub]
    linarith
  have hpath := ae_path (t₀ := t₀) hPm hPs
  have hstart := ae_sh (a - t₀) (hw a (hI a ⟨le_rfl, hat⟩))
  refine ae_of_sh (t - t₀) ?_
  filter_upwards [hpath, hstart, sol_path hf] with z hz hs hm hzR
  simp only [sh_snd] at hzR hs ⊢
  have hap : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos z.2) p
  refine damped_upper (z := fun s => ang z.2 ^ p * f s (sh (s - t₀) z))
    (D := fun s => ang z.2 ^ p * Q (fun w => f s ((sh (s - t₀) z).1, w)) z.2)
    hat hc₀ (mul_nonneg (by linarith) hN) hW hs
    (fun s hs => mul_nonneg hap.le (hf.nonneg s (hI s hs) _)) ?_ ?_
  · intro b hb
    obtain ⟨h1, h2⟩ := hm b (hI b hb) t (hI t ⟨hat, le_rfl⟩)
    refine ⟨h1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, ← h2]
    ring
  · filter_upwards [hz] with s hs
    refine ⟨nu (fun w => f s ((sh (s - t₀) z).1, w)) z.2, ?_, hs.2 hzR⟩
    exact (le_mul_of_one_le_right hc₀.le (one_le_ang _)).trans hs.1

/-! ### Iteration -/

/-- **Tails.** Only a lower bound for the collision frequency is used. -/
theorem tail_small (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p : ℝ} (hp : 6 < p) {W c₀ κ : ℝ} (hW : 0 < W)
    (hc₀ : 0 < c₀) (hκ : 0 < κ) :
    ∃ R ≥ (1 : ℝ), ∃ Θ ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → (∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) →
        ∀ t, t₀ + Θ ≤ t → t ≤ T →
          (∀ s ∈ Icc (t - Θ) t, ∀ᵐ z : Phase ∂volume, c₀ * ang z.2 ≤ nu (fun w => f s (z.1, w)) z.2) →
            ∀ᵐ z : Phase ∂volume, R ≤ ‖z.2‖ → ang z.2 ^ p * f t z ≤ κ := by
  obtain ⟨η, ⟨hη, hη'⟩, hstep⟩ := tail_step hZ4 hZ5 hp
  let ρ : ℝ := 1 - η / 2
  have hρ0 : 0 < ρ := by unfold ρ; linarith
  have hρ1 : ρ < 1 := by unfold ρ; linarith
  let lam : ℝ := min 1 (κ / (3 * W))
  have hlam : lam ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hlamW : lam * W ≤ κ / 3 := by
    calc lam * W ≤ κ / (3 * W) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
      _ = κ / 3 := by field_simp
  -- the length of one step
  obtain ⟨l, hl0, hl⟩ : ∃ l ≥ (0 : ℝ), Real.exp (-(c₀ * l)) * W ≤ (1 - ρ) * (κ / 3) := by
    have h1 : Tendsto (fun l : ℝ => Real.exp (-(c₀ * l)) * W) atTop (𝓝 (0 * W)) := by
      refine Tendsto.mul_const W (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_id.const_mul_atTop hc₀
    rw [zero_mul] at h1
    have h2 : 0 < (1 - ρ) * (κ / 3) := mul_pos (by linarith) (by positivity)
    obtain ⟨l, hl1, hl2⟩ := ((h1.eventually_le_const h2).and (eventually_ge_atTop 0)).exists
    exact ⟨l, hl2, hl1⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ρ ^ k * W ≤ κ / 3 := by
    have h1 : Tendsto (fun k : ℕ => ρ ^ k * W) atTop (𝓝 (0 * W)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const W
    rw [zero_mul] at h1
    exact (h1.eventually_le_const (by positivity : 0 < κ / 3)).exists
  let b : ℕ → ℝ := fun j => ρ ^ j * W + lam * W + κ / 3
  have hb0 : ∀ j, 0 ≤ b j := fun j => by have := hlam.1; unfold b; positivity
  have hbl : ∀ j, lam * W ≤ b j := fun j => by
    unfold b
    have : 0 ≤ ρ ^ j * W := by positivity
    linarith
  have hiter : ∀ j : ℕ, ∃ R ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → (∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f t z ≤ W) →
        ∀ a t, t₀ ≤ a → t ≤ T →
          (∀ s ∈ Icc a t, ∀ᵐ z : Phase ∂volume, c₀ * ang z.2 ≤ nu (fun w => f s (z.1, w)) z.2) →
            ∀ s ∈ Icc (a + j * l) t, ∀ᵐ z : Phase ∂volume, R ≤ ‖z.2‖ → ang z.2 ^ p * f s z ≤ b j := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, le_rfl, fun t₀ T f f₀ hf hw a t ha ht hν s hs => ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hs
      filter_upwards [hw s ⟨ha.trans hs.1, hs.2.trans ht⟩] with z hz _
      have h1 := hlam.1
      have : 0 ≤ lam * W := by positivity
      simp only [b, pow_zero, one_mul]
      linarith
    | succ j ih =>
      obtain ⟨R', _, hR'⟩ := ih
      obtain ⟨R, hR, hs1⟩ := hstep W hW.le lam hlam c₀ hc₀ R'
      refine ⟨R, hR, fun t₀ T f f₀ hf hw a t ha ht hν s hs => ?_⟩
      have hjl : 0 ≤ (j : ℝ) * l := by positivity
      have hs' : a + j * l + l ≤ s := by
        have := hs.1
        push_cast at this
        linarith
      have h1 := hs1 t₀ T f f₀ hf hw (s - l) s (by linarith) (by linarith) (hs.2.trans ht) (b j) (hb0 j)
        (fun r hr => hR' t₀ T f f₀ hf hw a t ha ht hν r ⟨by linarith [hr.1], hr.2.trans hs.2⟩)
        (fun r hr => hν r ⟨by linarith [hr.1], hr.2.trans hs.2⟩)
      filter_upwards [h1] with z hz hzR
      refine (hz hzR).trans ?_
      rw [max_eq_right (hbl j), sub_sub_cancel]
      have h2 : ρ * (lam * W) ≤ lam * W := mul_le_of_le_one_left (by have := hlam.1; positivity) hρ1.le
      calc Real.exp (-(c₀ * l)) * W + ρ * b j ≤ (1 - ρ) * (κ / 3) + ρ * b j := by linarith
        _ = ρ ^ (j + 1) * W + ρ * (lam * W) + κ / 3 := by unfold b; ring
        _ ≤ b (j + 1) := by unfold b; linarith
  obtain ⟨R, hR, h⟩ := hiter k
  refine ⟨R, hR, k * l, by positivity, fun t₀ T f f₀ hf hw t ht ht' hν => ?_⟩
  have h1 := h t₀ T f f₀ hf hw (t - k * l) t (by linarith) ht' hν t ⟨by linarith, le_rfl⟩
  filter_upwards [h1] with z hz hzR
  refine (hz hzR).trans ?_
  unfold b
  linarith

end GasFollowsEuler.GoodTimesAux
