-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxWaves

public import GasFollowsEuler.Steps.GoodTimesAuxWeak

@[expose] public section

/-!
# Rigidity on the line

A solution of the free transport equation that is at almost every point a Maxwellian or zero, and whose entropy relative to one
Maxwellian `M` is finite on the whole line, is equal to `M`. The logarithm of a Maxwellian is a polynomial of degree two in
the velocity. So its third difference in the direction `e₁` is zero. This is a sum of four travelling waves with different
speeds. They vanish at infinity, because the entropy is finite. So all four are zero.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The entropy density -/

lemma relDensity_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b :=
  relEntropy_integrand_nonneg ha hb

/-- `h[a|b] ≥ (√a - √b)²`. -/
lemma relDensity_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ relDensity a b := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have h1 : Real.log (a / b) = 2 * Real.log (Real.sqrt a / Real.sqrt b) := by
    rw [← ha', ← hb', ← div_pow, Real.log_pow, ha', hb']; norm_num
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hs hr)
  rw [inv_div] at h2
  have h3 : a * (1 - Real.sqrt b / Real.sqrt a) = a - Real.sqrt a * Real.sqrt b := by
    have : a * (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
      rw [mul_div_assoc', div_eq_iff hs.ne']; nlinarith
    rw [mul_sub, mul_one, this]
  have h4 := mul_le_mul_of_nonneg_left h2 ha.le
  unfold relDensity
  rw [h1]
  nlinarith

/-- If `a / b` is not near one, the density of the entropy is at least a multiple of `b`. -/
lemma relDensity_far {ε : ℝ} (hε : 0 < ε) : ∃ c > (0 : ℝ), ∀ a b : ℝ, 0 < a → 0 < b → ε < |Real.log (a / b)| →
    c * b ≤ relDensity a b := by
  have h0 : Real.exp (-(ε / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨(1 - Real.exp (-(ε / 2))) ^ 2, pow_pos (by linarith) 2, fun a b ha hb h => ?_⟩
  refine le_trans ?_ (relDensity_ge ha hb)
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  let L := Real.log (a / b)
  have hs : Real.sqrt a = Real.exp (L / 2) * Real.sqrt b := by
    rw [Real.sqrt_eq_iff_mul_self_eq ha.le (by positivity)]
    have h1 : Real.exp (L / 2) * Real.exp (L / 2) = a / b := by
      rw [← Real.exp_add, add_halves, Real.exp_log (div_pos ha hb)]
    symm
    calc Real.exp (L / 2) * Real.sqrt b * (Real.exp (L / 2) * Real.sqrt b) =
          (Real.exp (L / 2) * Real.exp (L / 2)) * Real.sqrt b ^ 2 := by ring
      _ = a := by rw [h1, hb', div_mul_cancel₀ _ hb.ne']
  have h2 : (1 - Real.exp (-(ε / 2))) ^ 2 ≤ (Real.exp (L / 2) - 1) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by linarith : 0 < 1 - Real.exp (-(ε / 2)))]
    rcases lt_abs.mp h with h3 | h3
    · have h4 : Real.exp (ε / 2) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by change ε / 2 ≤ L / 2; linarith)
      have h5 : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by rw [← Real.exp_add]; simp
      have h6 := Real.exp_pos (-(ε / 2))
      have h7 : 2 ≤ Real.exp (ε / 2) + Real.exp (-(ε / 2)) := by
        nlinarith [sq_nonneg (Real.exp (ε / 2) - Real.exp (-(ε / 2))), Real.exp_pos (ε / 2),
          sq_nonneg (Real.exp (ε / 2) - 1)]
      exact le_trans (by linarith) (le_abs_self _)
    · have h4 : Real.exp (L / 2) ≤ Real.exp (-(ε / 2)) := Real.exp_le_exp.mpr (by
        have : ε < -L := h3
        linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  calc (1 - Real.exp (-(ε / 2))) ^ 2 * b ≤ (Real.exp (L / 2) - 1) ^ 2 * b := mul_le_mul_of_nonneg_right h2 hb.le
    _ = (Real.exp (L / 2) - 1) ^ 2 * Real.sqrt b ^ 2 := by rw [hb']
    _ = (Real.sqrt a - Real.sqrt b) ^ 2 := by rw [hs]; ring

lemma measurable_relDensity : Measurable (fun q : ℝ × ℝ => relDensity q.1 q.2) := by
  unfold relDensity
  fun_prop

/-- The third difference in the direction of the first axis of the logarithm of a Maxwellian is zero. -/
lemma log_third_diff {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) :
    Real.log (maxwellian ρ u θ (v + (3 : ℝ) • e1)) - 3 * Real.log (maxwellian ρ u θ (v + (2 : ℝ) • e1)) +
      3 * Real.log (maxwellian ρ u θ (v + (1 : ℝ) • e1)) - Real.log (maxwellian ρ u θ (v + (0 : ℝ) • e1)) = 0 := by
  have hC : 0 < ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by have := Real.pi_pos; positivity
  have h1 : ∀ s : ℝ, Real.log (maxwellian ρ u θ (v + s • e1)) = Real.log (ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) -
      (‖v - u‖ ^ 2 + 2 * s * inner ℝ (v - u) e1 + s ^ 2) / (2 * θ) := by
    intro s
    unfold maxwellian
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h2 : v + s • e1 - u = (v - u) + s • e1 := by abel
    rw [h2, norm_add_sq_real, inner_smul_right, norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h1, h1, h1]
  field_simp
  ring

lemma e1_zero : e1 0 = 1 := by unfold e1 stdBasis; simp

lemma ae_add_vec {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3 ∂volume, P v) (c : Vec3) : ∀ᵐ v : Vec3 ∂volume, P (v + c) :=
  (measurePreserving_add_right (volume : Measure Vec3) c).quasiMeasurePreserving.ae h

/-- A function that is a travelling wave for each velocity is zero if a finite difference in the velocity is zero. -/
lemma wave_apply {n : ℕ} {k : Phase → ℝ} (hk : Measurable k) (c s : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (hs : Function.Injective s) (hv : ∀ᵐ v : Vec3 ∂volume, Vanish (fun y => k (y, v)))
    (h : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume), ∀ᵐ v : Vec3 ∂volume,
      ∑ i, c i * k (q.2 - q.1 * (v 0 + s i), v + s i • e1) = 0) (i₀ : Fin n) (hi₀ : s i₀ = 0) :
    ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, k (y, v) = 0 := by
  have hc0 : Measurable (fun v : Vec3 => v 0) := measurable_coord0
  have hset : MeasurableSet {z : (ℝ × ℝ) × Vec3 | ∑ i, c i * k (z.1.2 - z.1.1 * (z.2 0 + s i), z.2 + s i • e1) = 0} := by
    refine measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    refine (hk.comp ?_).const_mul _
    exact (measurable_fst.snd.sub (measurable_fst.fst.mul ((hc0.comp measurable_snd).add_const _))).prodMk
      (measurable_snd.add_const _)
  have h1 := (Measure.ae_ae_comm (p := fun (q : ℝ × ℝ) (v : Vec3) =>
    ∑ i, c i * k (q.2 - q.1 * (v 0 + s i), v + s i • e1) = 0) hset).mp h
  have h2 : ∀ᵐ v : Vec3 ∂volume, ∀ i, Vanish (fun y => k (y, v + s i • e1)) :=
    ae_all_iff.mpr fun i => ae_add_vec hv (s i • e1)
  filter_upwards [h1, h2] with v h3 h4
  have h5 := Measure.ae_ae_of_ae_prod h3
  rw [ae_restrict_iff' measurableSet_Ioo] at h5
  have h6 := waves_zero n (1 / 4) (3 / 4) (by norm_num) (fun i => v 0 + s i) (fun i j hij => hs (add_left_cancel hij))
    (fun i y => c i * k (y, v + s i • e1))
    (fun i => (hk.comp (measurable_id.prodMk measurable_const)).const_mul _)
    (fun i ε hε => by
      have h7 := h4 i (ε / |c i|) (div_pos hε (abs_pos.mpr (hc i)))
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_) h7
      simp only [mem_setOf_eq] at hy ⊢
      rw [abs_mul] at hy
      rwa [div_lt_iff₀ (abs_pos.mpr (hc i)), mul_comm]) h5 i₀
  filter_upwards [h6] with y hy
  rw [hi₀, zero_smul, add_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_left (hc i₀)

/-- **Rigidity.** Here `G₀ = ⟨v⟩^{-p} H` is the datum at the time zero. -/
theorem rigid {G₀ : Phase → ℝ} (hG : Measurable G₀) (hG0 : ∀ z, 0 ≤ G₀ z) {ρ₁ θ₁ : ℝ} {u₁ : Vec3} (hρ₁ : 0 < ρ₁)
    (hθ₁ : 0 < θ₁) (hent : (∫⁻ z : Phase, ENNReal.ofReal (relDensity (G₀ z) (maxwellian ρ₁ u₁ θ₁ z.2))) < ⊤)
    (hloc : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4))).prod volume),
      (∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
        ∀ᵐ v : Vec3 ∂volume, G₀ (q.2 - q.1 * v 0, v) = maxwellian ρ u temp v) :
    ∀ᵐ z : Phase ∂volume, G₀ z = maxwellian ρ₁ u₁ θ₁ z.2 := by
  let M : Vec3 → ℝ := maxwellian ρ₁ u₁ θ₁
  have hM : Measurable M := core_M_meas _ _ _
  have hM0 : ∀ v, 0 < M v := maxwellian_pos hρ₁ hθ₁ u₁
  have hDm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (G₀ z) (M z.2))) :=
    (measurable_relDensity.comp (hG.prodMk (hM.comp measurable_snd))).ennreal_ofReal
  -- for almost every velocity the entropy is finite
  have hslice : ∀ᵐ v : Vec3 ∂volume, (∫⁻ y : ℝ, ENNReal.ofReal (relDensity (G₀ (y, v)) (M v))) < ⊤ := by
    have h1 : (∫⁻ v : Vec3, ∫⁻ y : ℝ, ENNReal.ofReal (relDensity (G₀ (y, v)) (M v))) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ hDm.aemeasurable] at hent
      exact hent.ne
    exact ae_lt_top hDm.lintegral_prod_left' h1
  have hfin : ∀ᵐ v : Vec3 ∂volume, ∀ δ > (0 : ℝ), volume {y : ℝ | δ ≤ relDensity (G₀ (y, v)) (M v)} < ⊤ := by
    filter_upwards [hslice] with v hv δ hδ
    have hm : Measurable (fun y : ℝ => ENNReal.ofReal (relDensity (G₀ (y, v)) (M v))) :=
      hDm.comp (measurable_id.prodMk measurable_const)
    have h1 := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) hm (ENNReal.ofReal δ)
    have h2 : volume {y : ℝ | ENNReal.ofReal δ ≤ ENNReal.ofReal (relDensity (G₀ (y, v)) (M v))} < ⊤ := by
      by_contra h3
      rw [not_lt, top_le_iff] at h3
      rw [h3, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ).ne'] at h1
      exact absurd (lt_of_le_of_lt h1 hv) (lt_irrefl _)
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) h2
    exact ENNReal.ofReal_le_ofReal hy
  -- the function is positive
  let j : Phase → ℝ := fun z => if G₀ z = 0 then 1 else 0
  have hjm : Measurable j := Measurable.ite (measurableSet_eq_fun hG measurable_const) measurable_const measurable_const
  have hjv : ∀ᵐ v : Vec3 ∂volume, Vanish (fun y => j (y, v)) := by
    filter_upwards [hfin] with v hv ε hε
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hv (M v) (hM0 v))
    simp only [mem_setOf_eq, j] at hy ⊢
    by_cases h : G₀ (y, v) = 0
    · rw [h]; unfold relDensity; simp
    · rw [if_neg h, abs_zero] at hy; exact absurd hy (not_lt.mpr hε.le)
  have hs0 : ∀ v : Vec3, ∀ s : ℝ, (v + s • e1) 0 = v 0 + s := fun v s => by simp [e1_zero]
  have hj0 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, j (y, v) = 0 := by
    refine wave_apply hjm ![1, -1] ![0, 1] (fun i => by fin_cases i <;> simp)
      (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all) hjv ?_ 0 rfl
    filter_upwards [hloc] with q hq
    have key : ∀ b : ℝ, (∀ᵐ v : Vec3 ∂volume, j (q.2 - q.1 * v 0, v) = b) → ∀ᵐ v : Vec3 ∂volume,
        ∑ i, (![1, -1] : Fin 2 → ℝ) i * j (q.2 - q.1 * (v 0 + (![0, 1] : Fin 2 → ℝ) i),
          v + (![0, 1] : Fin 2 → ℝ) i • e1) = 0 := by
      intro b hb
      filter_upwards [ae_add_vec hb ((0 : ℝ) • e1), ae_add_vec hb ((1 : ℝ) • e1)] with v h1 h2
      rw [hs0] at h1 h2
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h1, h2]; ring
    rcases hq with hq | ⟨ρ, θ, u, hρ, hθ, hq⟩
    · refine key 1 ?_
      filter_upwards [hq] with v hv
      simp only [j, if_pos hv]
    · refine key 0 ?_
      filter_upwards [hq] with v hv
      have : G₀ (q.2 - q.1 * v 0, v) ≠ 0 := by rw [hv]; exact (maxwellian_pos hρ hθ u v).ne'
      simp only [j, if_neg this]
  -- the logarithm of the quotient is zero
  let k : Phase → ℝ := fun z => Real.log (G₀ z / M z.2)
  have hkm : Measurable k := (hG.div (hM.comp measurable_snd)).log
  have hkv : ∀ᵐ v : Vec3 ∂volume, Vanish (fun y => k (y, v)) := by
    filter_upwards [hfin] with v hv ε hε
    obtain ⟨c, hc, hfar⟩ := relDensity_far hε
    refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hv (c * M v) (mul_pos hc (hM0 v)))
    simp only [mem_setOf_eq, k] at hy ⊢
    rcases (hG0 (y, v)).eq_or_lt with h | h
    · rw [← h, zero_div, Real.log_zero, abs_zero] at hy; exact absurd hy (not_lt.mpr hε.le)
    · exact hfar _ _ h (hM0 v) hy
  have hk0 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, k (y, v) = 0 := by
    refine wave_apply hkm ![-1, 3, -3, 1] ![0, 1, 2, 3] (fun i => by fin_cases i <;> simp)
      (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all) hkv ?_ 0 rfl
    filter_upwards [hloc] with q hq
    have key : ∀ b : Vec3 → ℝ, (∀ v, b (v + (3 : ℝ) • e1) - 3 * b (v + (2 : ℝ) • e1) + 3 * b (v + (1 : ℝ) • e1) -
          b (v + (0 : ℝ) • e1) = 0) → (∀ᵐ v : Vec3 ∂volume, k (q.2 - q.1 * v 0, v) = b v) → ∀ᵐ v : Vec3 ∂volume,
        ∑ i, (![-1, 3, -3, 1] : Fin 4 → ℝ) i * k (q.2 - q.1 * (v 0 + (![0, 1, 2, 3] : Fin 4 → ℝ) i),
          v + (![0, 1, 2, 3] : Fin 4 → ℝ) i • e1) = 0 := by
      intro b hb' hb
      filter_upwards [ae_add_vec hb ((0 : ℝ) • e1), ae_add_vec hb ((1 : ℝ) • e1), ae_add_vec hb ((2 : ℝ) • e1),
        ae_add_vec hb ((3 : ℝ) • e1)] with v h0 h1 h2 h3
      rw [hs0] at h0 h1 h2 h3
      have h4 := hb' v
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h0, h1, h2, h3]
      linarith
    rcases hq with hq | ⟨ρ, θ, u, hρ, hθ, hq⟩
    · refine key (fun _ => 0) (fun v => by ring) ?_
      filter_upwards [hq] with v hv
      simp only [k, hv, zero_div, Real.log_zero]
    · refine key (fun v => Real.log (maxwellian ρ u θ v) - Real.log (M v)) (fun v => ?_) ?_
      · have h1 := log_third_diff hρ hθ u v
        have h2 := log_third_diff hρ₁ hθ₁ u₁ v
        simp only [M]
        linarith
      · filter_upwards [hq] with v hv
        simp only [k, hv]
        exact Real.log_div (maxwellian_pos hρ hθ u v).ne' (hM0 v).ne'
  -- conclusion
  have hset : MeasurableSet {z : Phase | G₀ z = M z.2} := measurableSet_eq_fun hG (hM.comp measurable_snd)
  have h1 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, G₀ (y, v) = M v := by
    filter_upwards [hj0, hk0] with v h2 h3
    filter_upwards [h2, h3] with y h4 h5
    have h6 : G₀ (y, v) ≠ 0 := fun h => by simp only [j, if_pos h] at h4; exact one_ne_zero h4
    have h7 : 0 < G₀ (y, v) := lt_of_le_of_ne (hG0 _) h6.symm
    have h8 : G₀ (y, v) / M v = 1 := Real.eq_one_of_pos_of_log_eq_zero (div_pos h7 (hM0 v)) h5
    exact (div_eq_one_iff_eq (hM0 v).ne').mp h8
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
  exact (Measure.ae_ae_comm (p := fun (y : ℝ) (v : Vec3) => G₀ (y, v) = M v) hset).mpr h1

end GasFollowsEuler.GoodTimesAux
