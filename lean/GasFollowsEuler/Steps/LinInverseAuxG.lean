-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAux

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# A criterion for continuous differentiability

If the difference quotients in all directions form Cauchy sequences with a rate that is uniform up to a weight, then the
function is continuously differentiable.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

/-- The difference quotient. -/
noncomputable def quo (φ : Vec3 → ℝ) (t : ℝ) (v b : Vec3) : ℝ := (φ (v + t • b) - φ v) / t

/-- The directional derivative from the right. -/
noncomputable def dd (φ : Vec3 → ℝ) (v b : Vec3) : ℝ := limUnder (𝓝[>] (0 : ℝ)) (fun t => quo φ t v b)

/-- The quotients have a limit with a rate that is uniform up to the weight. -/
def Rate (m : ℝ) (φ : Vec3 → ℝ) (b : Vec3) (C τ : ℝ) : Prop :=
  0 ≤ C ∧ 0 < τ ∧ ∀ t s : ℝ, 0 < t → t ≤ τ → 0 < s → s ≤ τ → ∀ v, |quo φ t v b - quo φ s v b| ≤ C * (t + s) * ang v ^ m

lemma quo_smul (φ : Vec3 → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) (v b : Vec3) : quo φ t v (c • b) = c * quo φ (t * c) v b := by
  unfold quo
  rw [smul_smul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp

lemma rate_all {m C : ℝ} {φ : Vec3 → ℝ} (hC : 0 ≤ C) (h : ∀ b : Vec3, ‖b‖ ≤ 1 / 20 → ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
    ∀ v, |quo φ t v b - quo φ s v b| ≤ C * (t + s) * ang v ^ m) (b : Vec3) : ∃ C' τ, Rate m φ b C' τ := by
  set c := 1 + 20 * ‖b‖ with hc
  have hb := norm_nonneg b
  have hc0 : 0 < c := by positivity
  refine ⟨c * (C * c), c⁻¹, by positivity, by positivity, fun t s ht ht1 hs hs1 v => ?_⟩
  have e : b = c • (c⁻¹ • b) := by rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  have hn : ‖c⁻¹ • b‖ ≤ 1 / 20 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_le_iff₀ hc0, hc]
    linarith
  have h1 : t * c ≤ 1 := by
    calc _ ≤ c⁻¹ * c := by gcongr
      _ = 1 := inv_mul_cancel₀ hc0.ne'
  have h2 : s * c ≤ 1 := by
    calc _ ≤ c⁻¹ * c := by gcongr
      _ = 1 := inv_mul_cancel₀ hc0.ne'
  rw [e, quo_smul φ hc0, quo_smul φ hc0, ← mul_sub, abs_mul, abs_of_pos hc0]
  have := h _ hn (t * c) (s * c) (by positivity) h1 (by positivity) h2 v
  calc _ ≤ c * (C * (t * c + s * c) * ang v ^ m) := by gcongr
    _ = _ := by ring

lemma dd_tendsto {m : ℝ} {φ : Vec3 → ℝ} {b : Vec3} {C τ : ℝ} (h : Rate m φ b C τ) (v : Vec3) :
    Tendsto (fun t => quo φ t v b) (𝓝[>] 0) (𝓝 (dd φ v b)) := by
  obtain ⟨hC, hτ, hq⟩ := h
  have hw := wpos m v
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp ?_)
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  set η := min τ (ε / (2 * (C * ang v ^ m + 1))) with hη
  have hη0 : 0 < η := lt_min hτ (by positivity)
  refine ⟨(fun t => quo φ t v b) '' Ioc 0 η, image_mem_map (Ioc_mem_nhdsGT hη0), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
  rw [Real.dist_eq]
  have h1 := hq t s ht.1 (ht.2.trans (min_le_left _ _)) hs.1 (hs.2.trans (min_le_left _ _)) v
  have h2 : t + s ≤ ε / (C * ang v ^ m + 1) := by
    have h3 := ht.2.trans (min_le_right _ _)
    have h4 := hs.2.trans (min_le_right _ _)
    have : ε / (C * ang v ^ m + 1) = ε / (2 * (C * ang v ^ m + 1)) + ε / (2 * (C * ang v ^ m + 1)) := by field_simp; ring
    linarith
  have h5 : 0 < C * ang v ^ m + 1 := by positivity
  calc _ ≤ C * (t + s) * ang v ^ m := h1
    _ = C * ang v ^ m * (t + s) := by ring
    _ ≤ C * ang v ^ m * (ε / (C * ang v ^ m + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ h5]
      nlinarith

lemma dd_rate {m : ℝ} {φ : Vec3 → ℝ} {b : Vec3} {C τ : ℝ} (h : Rate m φ b C τ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ τ) (v : Vec3) :
    |quo φ t v b - dd φ v b| ≤ C * t * ang v ^ m := by
  have h1 : Tendsto (fun s => |quo φ t v b - quo φ s v b|) (𝓝[>] 0) (𝓝 |quo φ t v b - dd φ v b|) :=
    (tendsto_const_nhds.sub (dd_tendsto h v)).abs
  have h2 : Tendsto (fun s : ℝ => C * (t + s) * ang v ^ m) (𝓝[>] 0) (𝓝 (C * (t + 0) * ang v ^ m)) := by
    have : Continuous fun s : ℝ => C * (t + s) * ang v ^ m := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT h.2.1] with s hs
  exact h.2.2 t s ht ht1 hs.1 hs.2 v

lemma dd_continuous {m : ℝ} {φ : Vec3 → ℝ} (hφ : Continuous φ) {b : Vec3} {C τ : ℝ} (h : Rate m φ b C τ) :
    Continuous fun v => dd φ v b := by
  have h1 : TendstoUniformly (fun (t : ℝ) (v : Vec3) => quo φ t v b * ang v ^ (-m)) (fun v => dd φ v b * ang v ^ (-m)) (𝓝[>] 0) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hη : 0 < min τ (ε / (2 * (C + 1))) := lt_min h.2.1 (by have := h.1; positivity)
    filter_upwards [Ioc_mem_nhdsGT hη] with t ht v
    have hw := wpos m v
    have hw' := wpos (-m) v
    have e : ang v ^ m * ang v ^ (-m) = 1 := by rw [← Real.rpow_add (ang_pos v), add_neg_cancel, Real.rpow_zero]
    have h2 := dd_rate h ht.1 (ht.2.trans (min_le_left _ _)) v
    have h3 := ht.2.trans (min_le_right _ _)
    have hC := h.1
    rw [dist_comm, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hw']
    calc _ ≤ C * t * ang v ^ m * ang v ^ (-m) := by gcongr
      _ = C * t := by rw [mul_assoc, e, mul_one]
      _ ≤ C * (ε / (2 * (C + 1))) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  have h2 : Continuous fun v => dd φ v b * ang v ^ (-m) := by
    refine h1.continuous (Eventually.frequently (Eventually.of_forall fun t => ?_))
    unfold quo
    exact (((hφ.comp (by fun_prop)).sub hφ).div_const _).mul (continuous_ang_rpow _)
  have h3 : (fun v => dd φ v b) = fun v => dd φ v b * ang v ^ (-m) * ang v ^ m := by
    funext v
    rw [mul_assoc, ← Real.rpow_add (ang_pos v), neg_add_cancel, Real.rpow_zero, mul_one]
  rw [h3]
  exact h2.mul (continuous_ang_rpow m)

lemma dd_add {m : ℝ} {φ : Vec3 → ℝ} (hφ : Continuous φ) (h : ∀ b, ∃ C τ, Rate m φ b C τ) (v b b' : Vec3) :
    dd φ v (b + b') = dd φ v b + dd φ v b' := by
  obtain ⟨C, τ, hb⟩ := h b
  obtain ⟨_, _, hb'⟩ := h b'
  obtain ⟨_, _, hs⟩ := h (b + b')
  have e : ∀ t, quo φ t v (b + b') = quo φ t (v + t • b') b + quo φ t v b' := by
    intro t
    unfold quo
    rw [show v + t • (b + b') = v + t • b' + t • b by rw [smul_add]; abel]
    ring
  have hline : Tendsto (fun t : ℝ => v + t • b') (𝓝[>] 0) (𝓝 v) := by
    have h1 : Continuous fun t : ℝ => v + t • b' := by fun_prop
    have := h1.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ => quo φ t (v + t • b') b - dd φ (v + t • b') b) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => C * t * ang (v + t • b') ^ m) (𝓝[>] 0) (𝓝 (C * 0 * ang v ^ m)) := by
      have h3 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      exact (h3.const_mul C).mul (((continuous_ang_rpow m).tendsto v).comp hline)
    rw [mul_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Ioc_mem_nhdsGT hb.2.1] with t ht
    exact dd_rate hb ht.1 ht.2 _
  have h4 : Tendsto (fun t : ℝ => dd φ (v + t • b') b) (𝓝[>] 0) (𝓝 (dd φ v b)) :=
    ((dd_continuous hφ hb).tendsto v).comp hline
  have h5 := (h1.add h4).add (dd_tendsto hb' v)
  simp only [sub_add_cancel, zero_add] at h5
  exact tendsto_nhds_unique ((dd_tendsto hs v).congr e) h5

lemma dd_smul_pos {m : ℝ} {φ : Vec3 → ℝ} (h : ∀ b, ∃ C τ, Rate m φ b C τ) (v b : Vec3) {c : ℝ} (hc : 0 < c) :
    dd φ v (c • b) = c * dd φ v b := by
  obtain ⟨_, _, hb⟩ := h b
  obtain ⟨_, _, hs⟩ := h (c • b)
  have h1 : Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => t * c := by fun_prop
      have := this.tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht hc
  exact tendsto_nhds_unique ((dd_tendsto hs v).congr fun t => quo_smul φ hc t v b) (((dd_tendsto hb v).comp h1).const_mul c)

/-- The derivative as a linear map. -/
lemma dd_linear {m : ℝ} {φ : Vec3 → ℝ} (hφ : Continuous φ) (h : ∀ b, ∃ C τ, Rate m φ b C τ) (v : Vec3) :
    ∃ L : Vec3 →L[ℝ] ℝ, ∀ b, L b = dd φ v b := by
  have h0 : dd φ v 0 = 0 := by
    have := dd_add hφ h v 0 0
    rw [add_zero] at this
    linarith
  have hneg : ∀ b, dd φ v (-b) = -dd φ v b := by
    intro b
    have := dd_add hφ h v b (-b)
    rw [add_neg_cancel, h0] at this
    linarith
  let L : Vec3 →ₗ[ℝ] ℝ :=
    { toFun := dd φ v
      map_add' := dd_add hφ h v
      map_smul' := fun c b => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases lt_trichotomy c 0 with hc | rfl | hc
        · have h1 := dd_smul_pos h v (-b) (neg_pos.mpr hc)
          rw [smul_neg, neg_smul, neg_neg, hneg] at h1
          rw [h1]
          ring
        · rw [zero_smul, h0, zero_mul]
        · exact dd_smul_pos h v b hc }
  exact ⟨LinearMap.toContinuousLinearMap L, fun b => rfl⟩

lemma continuous_of_lip {m C : ℝ} {φ : Vec3 → ℝ} (h : ∀ b : Vec3, ‖b‖ ≤ 1 / 20 → ∀ v, |φ (v + b) - φ v| ≤ C * ‖b‖ * ang v ^ m) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x : Vec3 => C * ‖x - v‖ * ang v ^ m) (𝓝 v) (𝓝 0) := by
    have : Continuous fun x : Vec3 => C * ‖x - v‖ * ang v ^ m := by fun_prop
    have := this.tendsto v
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h1
  filter_upwards [Metric.closedBall_mem_nhds v (show (0 : ℝ) < 1 / 20 by norm_num)] with x hx
  have := h (x - v) (by simpa [dist_eq_norm] using hx) v
  rwa [add_sub_cancel] at this

/-- **The criterion.** -/
lemma contDiff_of_quo {m C : ℝ} {φ : Vec3 → ℝ} (hC : 0 ≤ C)
    (hl : ∀ b : Vec3, ‖b‖ ≤ 1 / 20 → ∀ v, |φ (v + b) - φ v| ≤ C * ‖b‖ * ang v ^ m)
    (h : ∀ b : Vec3, ‖b‖ ≤ 1 / 20 → ∀ t s : ℝ, 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
      ∀ v, |quo φ t v b - quo φ s v b| ≤ C * (t + s) * ang v ^ m) : ContDiff ℝ 1 φ := by
  have hφ := continuous_of_lip hl
  have hr := rate_all hC h
  choose L hL using dd_linear hφ hr
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨L, ?_, fun v => ?_⟩
  · rw [continuous_clm_apply]
    intro b
    simp_rw [hL]
    obtain ⟨_, _, hb⟩ := hr b
    exact dd_continuous hφ hb
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun b : Vec3 => φ (v + b) - φ v - L v b) =O[𝓝 0] fun b => ‖b‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (400 * C * ang v ^ m) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Vec3) (show (0 : ℝ) < 1 / 20 by norm_num)] with b hb
      rw [mem_closedBall_zero_iff] at hb
      rcases (norm_nonneg b).eq_or_lt with h0 | h0
      · have : b = 0 := norm_eq_zero.mp h0.symm
        simp [this]
      · set t := 20 * ‖b‖ with ht
        have ht0 : 0 < t := by positivity
        have hn : ‖t⁻¹ • b‖ ≤ 1 / 20 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ht]
          field_simp
          norm_num
        have h2 := dd_rate ⟨hC, one_pos, h _ hn⟩ ht0 (by rw [ht]; linarith) v
        have e1 : quo φ t v (t⁻¹ • b) = (φ (v + b) - φ v) / t := by
          unfold quo
          rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
        have e2 : dd φ v (t⁻¹ • b) = L v b / t := by
          rw [← hL, map_smul, smul_eq_mul]
          ring
        rw [e1, e2, ← sub_div, abs_div, abs_of_pos ht0, div_le_iff₀ ht0] at h2
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        refine h2.trans (le_of_eq ?_)
        rw [ht]
        ring
    exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

end GasFollowsEuler.LinInv
