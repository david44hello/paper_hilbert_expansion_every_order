-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Jets

public import HilbertExpansion.Steps.FirstFields

import Mathlib.Tactic

@[expose] public section

/-!
# The fields and the exponent of a truncated series
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Functions with bounded derivatives on the strip -/

/-- `f` is of class `C²` near the closed strip, and `f` and its derivatives up to the order two are at most `M`. -/
private structure SNice (T M : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry f) (t, y)
  val : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ M
  dt : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => f s y) t| ≤ M
  dy : ∀ t ∈ Icc 0 T, ∀ y, |deriv (f t) y| ≤ M
  dtt : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => deriv (fun s' => f s' y) s) t| ≤ M
  dty : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => deriv (f s) y) t| ≤ M
  dyy : ∀ t ∈ Icc 0 T, ∀ y, |deriv (deriv (f t)) y| ≤ M

private lemma sp_parts {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    ContDiffAt ℝ 1 (Function.uncurry fun r z => deriv (fun r' => f r' z) r) (t, y) ∧ ContDiffAt ℝ 1 (Function.uncurry fun r z => deriv (f r) z) (t, y) :=
  mix_partials (n := 1) (by exact_mod_cast h)

private lemma sp_parts₁ {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 1 (Function.uncurry f) (t, y)) :
    ContinuousAt (Function.uncurry fun r z => deriv (fun r' => f r' z) r) (t, y) ∧ ContinuousAt (Function.uncurry fun r z => deriv (f r) z) (t, y) := by
  have h1 := mix_partials (n := 0) (k := f) (t := t) (y := y) (by exact_mod_cast h)
  exact ⟨h1.1.continuousAt, h1.2.continuousAt⟩

private lemma sp_zero_t {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ} {y c : ℝ} (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun r => f r y) t) (h : ∀ t ∈ Icc 0 T, f t y = c)
    {t : ℝ} (ht : t ∈ Icc 0 T) : deriv (fun s => f s y) t = 0 :=
  mix_time_unique hT ht (hd t ht) (k := fun _ => c) h (hasDerivWithinAt_const t _ _)

private lemma sp_near {L y : ℝ} (hy : L + 1 ≤ |y|) : ∀ᶠ z in 𝓝 y, L ≤ |z| := by
  have h : ∀ᶠ z in 𝓝 y, L < |z| := (isOpen_lt continuous_const continuous_abs).mem_nhds (by show L < |y|; linarith only [hy])
  filter_upwards [h] with z hz using hz.le

/-- A function of class `C²` that is constant at both ends is such a function. -/
private lemma sp_nice {T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ → ℝ} (hf : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry f) (t, y))
    (hl : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -L, f t y = c) (hr : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ L, f t y = c) : ∃ M ≥ (1 : ℝ), SNice T M f := by
  obtain ⟨cl, hl⟩ := hl
  obtain ⟨cr, hr⟩ := hr
  have d0 : ∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (Function.uncurry f) (t, y) := fun t ht y => (hf t ht y).differentiableAt (by norm_num)
  have d1 := fun t ht y => sp_parts (hf t ht y)
  have dT : ∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (Function.uncurry fun r z => deriv (fun r' => f r' z) r) (t, y) := fun t ht y => (d1 t ht y).1.differentiableAt one_ne_zero
  have dY : ∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (Function.uncurry fun r z => deriv (f r) z) (t, y) := fun t ht y => (d1 t ht y).2.differentiableAt one_ne_zero
  have zt : ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → deriv (fun s => f s y) t = 0 := by
    intro t ht y hy
    rcases le_abs.1 hy with h | h
    · exact sp_zero_t hT (fun s hs => (mix_sections (d0 s hs y)).1) (fun s hs => hr s hs y h) ht
    · exact sp_zero_t hT (fun s hs => (mix_sections (d0 s hs y)).1) (fun s hs => hl s hs y (by linarith only [h])) ht
  have zy : ∀ t ∈ Icc 0 T, ∀ y, L + 1 ≤ |y| → deriv (f t) y = 0 := by
    intro t ht y hy
    rcases le_abs.1 hy with h | h
    · have h1 : f t =ᶠ[𝓝 y] fun _ => cr := by
        filter_upwards [lt_mem_nhds (show L < y by linarith only [h])] with z hz using hr t ht z hz.le
      rw [h1.deriv_eq, deriv_const]
    · have h1 : f t =ᶠ[𝓝 y] fun _ => cl := by
        filter_upwards [gt_mem_nhds (show y < -L by linarith only [h])] with z hz using hl t ht z hz.le
      rw [h1.deriv_eq, deriv_const]
  have ztt : ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → deriv (fun s => deriv (fun s' => f s' y) s) t = 0 := fun t ht y hy =>
    sp_zero_t hT (f := fun r z => deriv (fun r' => f r' z) r) (fun s hs => (mix_sections (dT s hs y)).1) (fun s hs => zt s hs y hy) ht
  have zty : ∀ t ∈ Icc 0 T, ∀ y, L + 1 ≤ |y| → deriv (fun s => deriv (f s) y) t = 0 := fun t ht y hy =>
    sp_zero_t hT (f := fun r z => deriv (f r) z) (fun s hs => (mix_sections (dY s hs y)).1) (fun s hs => zy s hs y hy) ht
  have zyy : ∀ t ∈ Icc 0 T, ∀ y, L + 1 + 1 ≤ |y| → deriv (deriv (f t)) y = 0 := by
    intro t ht y hy
    have h1 : deriv (f t) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [sp_near hy] with z hz using zy t ht z hz
    rw [h1.deriv_eq, deriv_const]
  obtain ⟨M₀, hM₀, b₀⟩ := flowAux_bdd (f := Function.uncurry f) (T := T) (L := L) (fun q hq => (hf q.1 hq.1 q.2).continuousAt.continuousWithinAt) ⟨cl, hl⟩ ⟨cr, hr⟩
  obtain ⟨M₁, hM₁, b₁⟩ := mix_bounded (fun t ht y => (d1 t ht y).1.continuousAt) zt
  obtain ⟨M₂, hM₂, b₂⟩ := mix_bounded (fun t ht y => (d1 t ht y).2.continuousAt) zy
  obtain ⟨M₃, hM₃, b₃⟩ := mix_bounded (fun t ht y => (sp_parts₁ (d1 t ht y).1).1) ztt
  obtain ⟨M₄, hM₄, b₄⟩ := mix_bounded (fun t ht y => (sp_parts₁ (d1 t ht y).2).1) zty
  obtain ⟨M₅, hM₅, b₅⟩ := mix_bounded (fun t ht y => (sp_parts₁ (d1 t ht y).2).2) zyy
  have hM₀' : 0 ≤ |M₀| := abs_nonneg _
  have hle : M₀ ≤ |M₀| := le_abs_self _
  refine ⟨|M₀| + M₁ + M₂ + M₃ + M₄ + M₅, by linarith only [hM₀', hM₁, hM₂, hM₃, hM₄, hM₅], hf, fun t ht y => (b₀ t ht y).trans ?_, fun t ht y => (b₁ t ht y).trans ?_,
    fun t ht y => (b₂ t ht y).trans ?_, fun t ht y => (b₃ t ht y).trans ?_, fun t ht y => (b₄ t ht y).trans ?_, fun t ht y => (b₅ t ht y).trans ?_⟩ <;>
    linarith only [hM₀', hle, hM₁, hM₂, hM₃, hM₄, hM₅]

private lemma sp_tri {a b c M N : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ N) : |a + c * b| ≤ M + |c| * N := by
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)

private lemma sp_dadd {f g : ℝ → ℝ} {x c : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : deriv (fun s => f s + c * g s) x = deriv f x + c * deriv g x :=
  (hf.hasDerivAt.add (hg.hasDerivAt.const_mul c)).deriv

private lemma sp_add {T M N c : ℝ} {f g : ℝ → ℝ → ℝ} (hf : SNice T M f) (hg : SNice T N g) : SNice T (M + |c| * N) (fun t y => f t y + c * g t y) := by
  have e0 : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) → ∀ t ∈ Icc 0 T, ∀ y, ∀ᶠ q in 𝓝 ((t, y) : ℝ × ℝ), DifferentiableAt ℝ (Function.uncurry k) q :=
    fun hk t ht y => by
      filter_upwards [(hk t ht y).eventually (by simp)] with q hq using hq.differentiableAt (by norm_num)
  have s1 : ∀ t y : ℝ, Tendsto (fun r : ℝ => ((r, y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) := fun t y => (by fun_prop : Continuous fun r : ℝ => ((r, y) : ℝ × ℝ)).tendsto t
  have s2 : ∀ t y : ℝ, Tendsto (fun r : ℝ => ((t, r) : ℝ × ℝ)) (𝓝 y) (𝓝 (t, y)) := fun t y => (by fun_prop : Continuous fun r : ℝ => ((t, r) : ℝ × ℝ)).tendsto y
  refine ⟨fun t ht y => (hf.smooth t ht y).add (contDiffAt_const.mul (hg.smooth t ht y)), fun t ht y => sp_tri (hf.val t ht y) (hg.val t ht y), fun t ht y => ?_, fun t ht y => ?_,
    fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · rw [sp_dadd (mix_sections (e0 hf.smooth t ht y).self_of_nhds).1 (mix_sections (e0 hg.smooth t ht y).self_of_nhds).1]
    exact sp_tri (hf.dt t ht y) (hg.dt t ht y)
  · rw [sp_dadd (f := f t) (g := g t) (mix_sections (e0 hf.smooth t ht y).self_of_nhds).2 (mix_sections (e0 hg.smooth t ht y).self_of_nhds).2]
    exact sp_tri (hf.dy t ht y) (hg.dy t ht y)
  · have h1 : (fun s => deriv (fun s' => f s' y + c * g s' y) s) =ᶠ[𝓝 t] fun s => deriv (fun s' => f s' y) s + c * deriv (fun s' => g s' y) s := by
      filter_upwards [(s1 t y).eventually (e0 hf.smooth t ht y), (s1 t y).eventually (e0 hg.smooth t ht y)] with s hs hs'
      exact sp_dadd (mix_sections hs).1 (mix_sections hs').1
    rw [h1.deriv_eq, sp_dadd (mix_sections ((sp_parts (hf.smooth t ht y)).1.differentiableAt one_ne_zero)).1 (mix_sections ((sp_parts (hg.smooth t ht y)).1.differentiableAt one_ne_zero)).1]
    exact sp_tri (hf.dtt t ht y) (hg.dtt t ht y)
  · have h1 : (fun s => deriv (fun z => f s z + c * g s z) y) =ᶠ[𝓝 t] fun s => deriv (f s) y + c * deriv (g s) y := by
      filter_upwards [(s1 t y).eventually (e0 hf.smooth t ht y), (s1 t y).eventually (e0 hg.smooth t ht y)] with s hs hs'
      exact sp_dadd (f := f s) (g := g s) (mix_sections hs).2 (mix_sections hs').2
    rw [h1.deriv_eq, sp_dadd (mix_sections ((sp_parts (hf.smooth t ht y)).2.differentiableAt one_ne_zero)).1 (mix_sections ((sp_parts (hg.smooth t ht y)).2.differentiableAt one_ne_zero)).1]
    exact sp_tri (hf.dty t ht y) (hg.dty t ht y)
  · have h1 : deriv (fun z => f t z + c * g t z) =ᶠ[𝓝 y] fun z => deriv (f t) z + c * deriv (g t) z := by
      filter_upwards [(s2 t y).eventually (e0 hf.smooth t ht y), (s2 t y).eventually (e0 hg.smooth t ht y)] with s hs hs'
      exact sp_dadd (f := f t) (g := g t) (mix_sections hs).2 (mix_sections hs').2
    rw [h1.deriv_eq, sp_dadd (mix_sections ((sp_parts (hf.smooth t ht y)).2.differentiableAt one_ne_zero)).2 (mix_sections ((sp_parts (hg.smooth t ht y)).2.differentiableAt one_ne_zero)).2]
    exact sp_tri (hf.dyy t ht y) (hg.dyy t ht y)

private lemma sp_mono {T M N : ℝ} {f : ℝ → ℝ → ℝ} (hf : SNice T M f) (h : M ≤ N) : SNice T N f :=
  ⟨hf.smooth, fun t ht y => (hf.val t ht y).trans h, fun t ht y => (hf.dt t ht y).trans h, fun t ht y => (hf.dy t ht y).trans h, fun t ht y => (hf.dtt t ht y).trans h,
    fun t ht y => (hf.dty t ht y).trans h, fun t ht y => (hf.dyy t ht y).trans h⟩

/-- The truncated sums, uniformly for `|ε| ≤ 1`. -/
private lemma sp_sum {T : ℝ} {f : ℕ → ℝ → ℝ → ℝ} (k : ℕ) (hf : ∀ j ≤ k, ∃ M ≥ (1 : ℝ), SNice T M (f j)) :
    ∃ M ≥ (1 : ℝ), (∀ e : ℝ, |e| ≤ 1 → SNice T M (fun t y => ∑ j ∈ Finset.range (k + 1), e ^ j * f j t y)) ∧ ∀ e ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y,
      |(∑ j ∈ Finset.range (k + 1), e ^ j * f j t y) - f 0 t y| ≤ M * e := by
  induction k with
  | zero =>
    obtain ⟨M, hM, h⟩ := hf 0 le_rfl
    refine ⟨M, hM, fun e _ => ?_, fun e he t ht y => ?_⟩
    · have e1 : (fun t y => ∑ j ∈ Finset.range (0 + 1), e ^ j * f j t y) = f 0 := by funext t y; simp
      rw [e1]; exact h
    · have e1 : (∑ j ∈ Finset.range (0 + 1), e ^ j * f j t y) = f 0 t y := by simp
      rw [e1, sub_self, abs_zero]; exact mul_nonneg (by linarith only [hM]) he.1
  | succ k ih =>
    obtain ⟨M, hM, h1, h2⟩ := ih (fun j hj => hf j (by omega))
    obtain ⟨N, hN, h3⟩ := hf (k + 1) le_rfl
    refine ⟨M + N, by linarith only [hM, hN], fun e he => ?_, fun e he t ht y => ?_⟩
    · have e1 : (fun t y => ∑ j ∈ Finset.range (k + 1 + 1), e ^ j * f j t y) = fun t y => (∑ j ∈ Finset.range (k + 1), e ^ j * f j t y) + e ^ (k + 1) * f (k + 1) t y := by
        funext t y; rw [Finset.sum_range_succ]
      rw [e1]
      refine sp_mono (sp_add (h1 e he) h3) (add_le_add le_rfl ?_)
      rw [abs_pow]
      exact mul_le_of_le_one_left (by linarith only [hN]) (pow_le_one₀ (abs_nonneg e) he)
    · have h4 := h2 e he t ht y
      have h5 : |e ^ (k + 1) * f (k + 1) t y| ≤ N * e := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg he.1 _)]
        calc e ^ (k + 1) * |f (k + 1) t y| ≤ e ^ 1 * N := mul_le_mul (pow_le_pow_of_le_one he.1 he.2 (by omega)) (h3.val t ht y) (abs_nonneg _) (pow_nonneg he.1 _)
          _ = N * e := by ring
      rw [Finset.sum_range_succ, add_sub_right_comm]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ M * e + N * e := add_le_add h4 h5
        _ = _ := by ring

/-- The units of the mean free path. -/
private lemma sp_scale {T M ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ → ℝ} (hf : SNice T M f) {F : ℝ → ℝ → ℝ} (hF : F = fun t y => f (ε * t) (ε * y)) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    ε * t ∈ Icc 0 T ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, y) ∧ deriv (fun s => F s y) t = ε * deriv (fun s => f s (ε * y)) (ε * t) ∧ deriv (F t) y = ε * deriv (f (ε * t)) (ε * y) ∧
      Ref.second F t y ≤ 3 * M * ε ^ 2 := by
  have hεt : ε * t ∈ Icc 0 T := ⟨mul_nonneg hε.le ht.1, by
    calc ε * t ≤ ε * (T / ε) := mul_le_mul_of_nonneg_left ht.2 hε.le
      _ = T := mul_div_cancel₀ _ hε.ne'⟩
  have dl : ∀ (g : ℝ → ℝ) (x : ℝ), deriv (fun s => g (ε * s)) x = ε * deriv g (ε * x) := fun g x => by
    rw [deriv_comp_mul_left, smul_eq_mul]
  have dl2 : ∀ (g : ℝ → ℝ) (x : ℝ), deriv (fun s => ε * g (ε * s)) x = ε * (ε * deriv g (ε * x)) := fun g x => by
    rw [deriv_const_mul_field, dl]
  subst hF
  refine ⟨hεt, ?_, dl (fun s => f s (ε * y)) t, dl (f (ε * t)) y, ?_⟩
  · have h1 := hf.smooth _ hεt (ε * y)
    exact ContDiffAt.comp (t, y) (f := fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) h1 (by fun_prop)
  · have a1 : deriv (fun s => deriv (fun s' => f (ε * s') (ε * y)) s) t = ε * (ε * deriv (fun s => deriv (fun s' => f s' (ε * y)) s) (ε * t)) := by
      rw [← dl2]; congr 1; funext s; exact dl (fun s => f s (ε * y)) s
    have a2 : deriv (fun s => deriv (fun z => f (ε * s) (ε * z)) y) t = ε * (ε * deriv (fun s => deriv (f s) (ε * y)) (ε * t)) := by
      rw [← dl2 (fun s => deriv (f s) (ε * y))]; congr 1; funext s; exact dl (f (ε * s)) y
    have a3 : deriv (deriv fun z => f (ε * t) (ε * z)) y = ε * (ε * deriv (deriv (f (ε * t))) (ε * y)) := by
      rw [← dl2]; congr 1; funext z; exact dl (f (ε * t)) z
    have hs : ∀ x : ℝ, |x| ≤ M → |ε * (ε * x)| ≤ M * ε ^ 2 := fun x hx => by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      calc ε * (ε * |x|) = |x| * ε ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hx (sq_nonneg ε)
    unfold Ref.second
    simp only
    rw [a1, a2, a3]
    linarith only [hs _ (hf.dtt _ hεt (ε * y)), hs _ (hf.dty _ hεt (ε * y)), hs _ (hf.dyy _ hεt (ε * y))]

/-! ### The flow -/

private lemma sp_flowMass (U : ℝ → ℝ → State) {ε : ℝ} (hε : 0 < ε) (t x : ℝ) : ε * flowMass (scaleFlow ε U) t x = flowMass U (ε * t) (ε * x) := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun s => (U s 0).ρ * (U s 0).u) hε.ne'
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (fun z => (U (ε * t) z).ρ) hε.ne'
  rw [mul_zero, smul_eq_mul] at h1 h2
  have e1 : (∫ s in (0 : ℝ)..t, (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u) = ε⁻¹ * ∫ s in (0 : ℝ)..(ε * t), (U s 0).ρ * (U s 0).u := by
    rw [← h1]; simp only [scaleFlow, mul_zero]
  have e2 : (∫ z in (0 : ℝ)..x, (scaleFlow ε U t z).ρ) = ε⁻¹ * ∫ z in (0 : ℝ)..(ε * x), (U (ε * t) z).ρ := by
    rw [← h2]; rfl
  unfold flowMass
  rw [e1, e2]
  field_simp

/-- The terms of the order zero: bounds from below, and the two constant states. -/
private lemma sp_zero {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ m₀ > (0 : ℝ), ∃ C₁ ≥ (1 : ℝ), (∀ t ∈ Icc 0 T, ∀ y, m₀ ≤ X.τ 0 t y ∧ m₀ ≤ X.θ 0 t y) ∧
      (∃ S : State, ∀ t ∈ Icc 0 T, (∀ x ≤ -C₁, U t x = S) ∧ ∀ y ≤ -C₁, (⟨(X.τ 0 t y)⁻¹, X.u 0 t y, X.θ 0 t y⟩ : State) = S) ∧
      ∃ S : State, ∀ t ∈ Icc 0 T, (∀ x ≥ C₁, U t x = S) ∧ ∀ y ≥ C₁, (⟨(X.τ 0 t y)⁻¹, X.u 0 t y, X.θ 0 t y⟩ : State) = S := by
  obtain ⟨m, B, K, G, Xm, hG⟩ := flowUnit_exists hU
  have hm := first_mass hU hG
  have hstrict : ∀ t ∈ Icc 0 T, StrictMono (Xm t) := fun t ht =>
    strictMono_of_deriv_pos fun y => by rw [(hG.space t ht y).deriv]; exact hG.m_pos.trans_le (hG.box_τ t ht y).1
  have hstate : ∀ t ∈ Icc 0 T, ∀ y, (⟨(X.τ 0 t y)⁻¹, X.u 0 t y, X.θ 0 t y⟩ : State) = G.state t y := by
    intro t ht y
    have h1 : flowMass U t (Xm t y) = y := (hstrict t ht).injective (hm t ht (Xm t y)).1
    have h2 := hX.flow t ht (Xm t y)
    rw [h1] at h2
    rw [h2, hG.state t ht y]
  have hτ : ∀ t ∈ Icc 0 T, ∀ y, X.τ 0 t y = G.τ t y := fun t ht y => inv_injective (congrArg State.ρ (hstate t ht y))
  have hθ : ∀ t ∈ Icc 0 T, ∀ y, X.θ 0 t y = G.θ t y := fun t ht y => congrArg State.θ (hstate t ht y)
  obtain ⟨K₁, hK₁, C₁, hC₁, hfields⟩ := first_fields hU hG (fun _ => 0) (fun _ => 0)
  have hf := hfields K₁ le_rfl C₁ le_rfl 1 ⟨one_pos, le_rfl⟩ 1
  have hC₁1 : 1 ≤ C₁ := by linarith only [hC₁, hG.one_le_K]
  refine ⟨m, hG.m_pos, C₁, hC₁1, fun t ht y => ⟨by rw [hτ t ht y]; exact (hG.box_τ t ht y).1, by rw [hθ t ht y]; exact (hG.box_θ t ht y).1⟩, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hf.left
    refine ⟨S, fun t ht => ?_⟩
    have h1 := hS t (by rwa [div_one])
    rw [div_one] at h1
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h2 := h1.1 x hx
      simpa only [scaleFlow, one_mul] using h2
    · have h2 := h1.2 y hy
      rw [hstate t ht y]
      have h3 : (firstApprox G (fun _ => 0) (fun _ => 0) 1 1).state t y = G.state (1 * t) (1 * y) := rfl
      rw [h3, one_mul, one_mul] at h2
      exact h2
  · obtain ⟨S, hS⟩ := hf.right
    refine ⟨S, fun t ht => ?_⟩
    have h1 := hS t (by rwa [div_one])
    rw [div_one] at h1
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h2 := h1.1 x hx
      simpa only [scaleFlow, one_mul] using h2
    · have h2 := h1.2 y hy
      rw [hstate t ht y]
      have h3 : (firstApprox G (fun _ => 0) (fun _ => 0) 1 1).state t y = G.state (1 * t) (1 * y) := rfl
      rw [h3, one_mul, one_mul] at h2
      exact h2

/-- All coefficients have bounded derivatives, uniformly for the truncated sums. -/
private lemma sp_fields {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ M ≥ (1 : ℝ), (∀ e : ℝ, |e| ≤ 1 → SNice T M (X.τs k e) ∧ SNice T M (X.us k e) ∧ SNice T M (X.θs k e)) ∧ ∀ e ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y,
      |X.τs k e t y - X.τ 0 t y| ≤ M * e ∧ |X.us k e t y - X.u 0 t y| ≤ M * e ∧ |X.θs k e t y - X.θ 0 t y| ≤ M * e := by
  obtain ⟨m₀, hm₀, C₁, hC₁, hlow, ⟨Sl, hl⟩, ⟨Sr, hr⟩⟩ := sp_zero hU hX
  obtain ⟨L, hfar, -⟩ := hX.far
  have hT := hU.T_pos
  have key : ∀ (f : ℕ → ℝ → ℝ → ℝ), (∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry (f j)) (t, y)) → (∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -C₁, f 0 t y = c) →
      (∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ C₁, f 0 t y = c) → (∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → f j t y = 0) → ∀ j ≤ k, ∃ M ≥ (1 : ℝ), SNice T M (f j) := by
    intro f hf h1 h2 h3 j hj
    by_cases h0 : j = 0
    · subst h0; exact sp_nice hT (hf 0 hj) h1 h2
    · have hz := h3 j (Nat.one_le_iff_ne_zero.2 h0) hj
      exact sp_nice (L := L) hT (hf j hj) ⟨0, fun t ht y hy => hz t ht y (le_abs.2 (Or.inr (by linarith only [hy])))⟩ ⟨0, fun t ht y hy => hz t ht y (le_abs.2 (Or.inl hy))⟩
  obtain ⟨M₁, hM₁, a1, a2⟩ := sp_sum k (key X.τ hX.smooth_τ ⟨Sl.ρ⁻¹, fun t ht y hy => by rw [← (hl t ht).2 y hy]; exact (inv_inv _).symm⟩
    ⟨Sr.ρ⁻¹, fun t ht y hy => by rw [← (hr t ht).2 y hy]; exact (inv_inv _).symm⟩ (fun j h1 h2 t ht y hy => (hfar j h1 h2 t ht y hy).1))
  obtain ⟨M₂, hM₂, b1, b2⟩ := sp_sum k (key X.u hX.smooth_u ⟨Sl.u, fun t ht y hy => congrArg State.u ((hl t ht).2 y hy)⟩
    ⟨Sr.u, fun t ht y hy => congrArg State.u ((hr t ht).2 y hy)⟩ (fun j h1 h2 t ht y hy => (hfar j h1 h2 t ht y hy).2.1))
  obtain ⟨M₃, hM₃, c1, c2⟩ := sp_sum k (key X.θ hX.smooth_θ ⟨Sl.θ, fun t ht y hy => congrArg State.θ ((hl t ht).2 y hy)⟩
    ⟨Sr.θ, fun t ht y hy => congrArg State.θ ((hr t ht).2 y hy)⟩ (fun j h1 h2 t ht y hy => (hfar j h1 h2 t ht y hy).2.2))
  have m1 : M₁ ≤ M₁ + M₂ + M₃ := by linarith only [hM₂, hM₃]
  have m2 : M₂ ≤ M₁ + M₂ + M₃ := by linarith only [hM₁, hM₃]
  have m3 : M₃ ≤ M₁ + M₂ + M₃ := by linarith only [hM₁, hM₂]
  exact ⟨M₁ + M₂ + M₃, by linarith only [hM₁, hM₂, hM₃], fun e he => ⟨sp_mono (a1 e he) m1, sp_mono (b1 e he) m2, sp_mono (c1 e he) m3⟩, fun e he t ht y =>
    ⟨(a2 e he t ht y).trans (mul_le_mul_of_nonneg_right m1 he.1), (b2 e he t ht y).trans (mul_le_mul_of_nonneg_right m2 he.1), (c2 e he t ht y).trans (mul_le_mul_of_nonneg_right m3 he.1)⟩⟩

/-- For small `ε` the fields of the truncated series lie in a compact set of states. -/
theorem exp_box {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ m > (0 : ℝ), ∃ e ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) e, ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τs k ε t y ∧ m ≤ X.θs k ε t y := by
  obtain ⟨m₀, hm₀, -, -, hlow, -, -⟩ := sp_zero hU hX
  obtain ⟨M, hM, -, hdiff⟩ := sp_fields hU hX
  have hM0 : 0 < M := by linarith only [hM]
  refine ⟨m₀ / 2, by positivity, min 1 (m₀ / (2 * M)), ⟨lt_min one_pos (by positivity), min_le_left _ _⟩, fun ε hε t ht y => ?_⟩
  have h1 : M * ε ≤ m₀ / 2 := by
    calc M * ε ≤ M * (m₀ / (2 * M)) := mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) hM0.le
      _ = m₀ / 2 := by field_simp
  obtain ⟨d1, -, d3⟩ := hdiff ε ⟨hε.1.le, hε.2.trans (min_le_left _ _)⟩ t ht y
  obtain ⟨l1, l2⟩ := hlow t ht y
  rw [abs_le] at d1 d3
  constructor
  · linarith only [d1.1, l1, h1]
  · linarith only [d3.1, l2, h1]

/-! ### The exponent -/

private lemma sp_exp {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) : ∃ (A : ℝ) (q : ℕ), 1 ≤ A ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Rs, ∀ n ≤ k + 1,
    ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound A ε q (X.approx k n ε Rs) p := by
  obtain ⟨A, q, hgrow⟩ := hX.growth
  have hA0 := abs_nonneg A
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨(k + 1) * (|A| + 1), q, by nlinarith only [hA0, hk0], fun ε hε Rs n hn t ht y => ?_⟩
  have hεt : ε * t ∈ Icc 0 T := ⟨mul_nonneg hε.1.le ht.1, by
    calc ε * t ≤ ε * (T / ε) := mul_le_mul_of_nonneg_left ht.2 hε.1.le
      _ = T := mul_div_cancel₀ _ hε.1.ne'⟩
  have hmap : Tendsto (fun p : ℝ × ℝ => ((ε * p.1, ε * p.2) : ℝ × ℝ)) (𝓝 (t, y)) (𝓝 (ε * t, ε * y)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => ((ε * p.1, ε * p.2) : ℝ × ℝ)).tendsto (t, y)
  have hall : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ j ∈ Finset.range n, ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((ε * p.1, ε * p.2), c) ∧
        |X.ψ (j + 1) (ε * p.1) (ε * p.2) c| + ‖fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c‖ + |deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1)| +
          |deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2)| ≤ A * ang c ^ q := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact hmap.eventually (hgrow (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega) (ε * t) hεt (ε * y))
  filter_upwards [hall] with p hp
  intro c
  have hang : (0 : ℝ) ≤ ang c ^ q := pow_nonneg (by have := one_le_ang c; linarith only [this]) q
  obtain ⟨P, hP⟩ : ∃ P, P = |A| * ang c ^ q := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact mul_nonneg hA0 hang
  have hAP : A * ang c ^ q ≤ P := by rw [hP]; exact mul_le_mul_of_nonneg_right (le_abs_self A) hang
  -- the four numbers for each term
  have t1 : ∀ j ∈ Finset.range n, |X.ψ (j + 1) (ε * p.1) (ε * p.2) c| + ‖fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c‖ ≤ P := fun j hj => by
    have h := (hp j hj c).2
    linarith only [h, hAP, abs_nonneg (deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1)), abs_nonneg (deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2))]
  have t2 : ∀ j ∈ Finset.range n, |deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1)| ≤ P := fun j hj => by
    have h := (hp j hj c).2
    linarith only [h, hAP, abs_nonneg (X.ψ (j + 1) (ε * p.1) (ε * p.2) c), norm_nonneg (fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c),
      abs_nonneg (deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2))]
  have t3 : ∀ j ∈ Finset.range n, |deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2)| ≤ P := fun j hj => by
    have h := (hp j hj c).2
    linarith only [h, hAP, abs_nonneg (X.ψ (j + 1) (ε * p.1) (ε * p.2) c), norm_nonneg (fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c),
      abs_nonneg (deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1))]
  have hd : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) z.1.1 z.1.2 z.2) ((ε * p.1, ε * p.2), c) := fun j hj =>
    (hp j hj c).1.differentiableAt one_ne_zero
  have dc : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c := fun j hj =>
    (hd j hj).comp c (f := fun c : Vec3 => (((ε * p.1, ε * p.2), c) : (ℝ × ℝ) × Vec3)) (by fun_prop)
  have ds : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1) := fun j hj =>
    (hd j hj).comp (ε * p.1) (f := fun s : ℝ => (((s, ε * p.2), c) : (ℝ × ℝ) × Vec3)) (by fun_prop)
  have dz : ∀ j ∈ Finset.range n, DifferentiableAt ℝ (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2) := fun j hj =>
    (hd j hj).comp (ε * p.2) (f := fun z : ℝ => (((ε * p.1, z), c) : (ℝ × ℝ) × Vec3)) (by fun_prop)
  have hlin : HasDerivAt (fun s : ℝ => ε * s) ε p.1 := by simpa using (hasDerivAt_id p.1).const_mul ε
  have hlin2 : HasDerivAt (fun s : ℝ => ε * s) ε p.2 := by simpa using (hasDerivAt_id p.2).const_mul ε
  -- sums of `n ≤ k + 1` terms with a factor `ε^{j+1} ≤ ε`
  have hsum : ∀ x : ℕ → ℝ, (∀ j ∈ Finset.range n, |x j| ≤ P) → ∑ j ∈ Finset.range n, |ε ^ (j + 1) * x j| ≤ (k + 1) * P * ε := by
    intro x hx
    have h1 : ∀ j ∈ Finset.range n, |ε ^ (j + 1) * x j| ≤ ε * P := fun j hj => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε.1.le _)]
      refine mul_le_mul ?_ (hx j hj) (abs_nonneg _) hε.1.le
      calc ε ^ (j + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε.1.le hε.2 (by omega)
        _ = ε := pow_one ε
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : (n : ℝ) ≤ k + 1 := by exact_mod_cast hn
    calc (n : ℝ) * (ε * P) ≤ (k + 1) * (ε * P) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hε.1.le hP0)
      _ = _ := by ring
  have hfin : (k + 1) * P * ε ≤ (k + 1) * (|A| + 1) * ε * ang c ^ q := by
    rw [hP]
    have h3 : 0 ≤ (k + 1) * ε * ang c ^ q := mul_nonneg (mul_nonneg (by linarith only [hk0]) hε.1.le) hang
    calc (k + 1) * (|A| * ang c ^ q) * ε = (k + 1) * |A| * ε * ang c ^ q := by ring
      _ ≤ (k + 1) * |A| * ε * ang c ^ q + (k + 1) * ε * ang c ^ q := le_add_of_nonneg_right h3
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e0 : ∀ j ∈ Finset.range n, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => ε ^ (j + 1) * X.ψ (j + 1) (ε * z.1.1) (ε * z.1.2) z.2) (p, c) := fun j hj => by
      have e1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => X.ψ (j + 1) (ε * z.1.1) (ε * z.1.2) z.2) (p, c) :=
        ContDiffAt.comp (p, c) (f := fun z : (ℝ × ℝ) × Vec3 => (((ε * z.1.1, ε * z.1.2), z.2) : (ℝ × ℝ) × Vec3)) (hp j hj c).1 (by fun_prop)
      exact contDiffAt_const.mul e1
    exact ContDiffAt.sum e0
  · have e1 : HasFDerivAt ((X.approx k n ε Rs).ψ₀ p.1 p.2) (∑ j ∈ Finset.range n, ε ^ (j + 1) • fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c) c := by
      have e0 : ∀ j ∈ Finset.range n, HasFDerivAt (fun c => ε ^ (j + 1) * X.ψ (j + 1) (ε * p.1) (ε * p.2) c) (ε ^ (j + 1) • fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c) c :=
        fun j hj => (dc j hj).hasFDerivAt.const_mul (ε ^ (j + 1))
      exact HasFDerivAt.fun_sum e0
    rw [e1.fderiv]
    refine le_trans ?_ hfin
    have h4 : ∀ j ∈ Finset.range n, |(|X.ψ (j + 1) (ε * p.1) (ε * p.2) c| + ‖fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c‖)| ≤ P := fun j hj => by
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))]; exact t1 j hj
    refine le_trans ?_ (hsum _ h4)
    have h5 : |(X.approx k n ε Rs).ψ₀ p.1 p.2 c| ≤ ∑ j ∈ Finset.range n, ε ^ (j + 1) * |X.ψ (j + 1) (ε * p.1) (ε * p.2) c| := by
      have e5 : (X.approx k n ε Rs).ψ₀ p.1 p.2 c = ∑ j ∈ Finset.range n, ε ^ (j + 1) * X.ψ (j + 1) (ε * p.1) (ε * p.2) c := rfl
      rw [e5]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε.1.le _)]
    have h6 : ‖∑ j ∈ Finset.range n, ε ^ (j + 1) • fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c‖ ≤ ∑ j ∈ Finset.range n, ε ^ (j + 1) * ‖fderiv ℝ (X.ψ (j + 1) (ε * p.1) (ε * p.2)) c‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1.le _)]
    refine (add_le_add h5 h6).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hε.1.le _), abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))]
    ring
  · have e1 : HasDerivAt (fun s => (X.approx k n ε Rs).ψ₀ s p.2 c) (∑ j ∈ Finset.range n, ε ^ (j + 1) * (deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1) * ε)) p.1 :=
      HasDerivAt.fun_sum fun j hj => ((ds j hj).hasDerivAt.comp p.1 hlin).const_mul (ε ^ (j + 1))
    rw [e1.deriv]
    have h7 : (∑ j ∈ Finset.range n, ε ^ (j + 1) * (deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1) * ε)) =
        (∑ j ∈ Finset.range n, ε ^ (j + 1) * deriv (fun s => X.ψ (j + 1) s (ε * p.2) c) (ε * p.1)) * ε := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h7, abs_mul, abs_of_pos hε.1]
    calc _ ≤ (k + 1) * P * ε * ε := mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (hsum _ t2)) hε.1.le
      _ ≤ (k + 1) * (|A| + 1) * ε * ang c ^ q * ε := mul_le_mul_of_nonneg_right hfin hε.1.le
      _ = _ := by ring
  · have e1 : HasDerivAt (fun z => (X.approx k n ε Rs).ψ₀ p.1 z c) (∑ j ∈ Finset.range n, ε ^ (j + 1) * (deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2) * ε)) p.2 :=
      HasDerivAt.fun_sum fun j hj => ((dz j hj).hasDerivAt.comp p.2 hlin2).const_mul (ε ^ (j + 1))
    rw [e1.deriv]
    have h7 : (∑ j ∈ Finset.range n, ε ^ (j + 1) * (deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2) * ε)) =
        (∑ j ∈ Finset.range n, ε ^ (j + 1) * deriv (fun z => X.ψ (j + 1) (ε * p.1) z c) (ε * p.2)) * ε := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h7, abs_mul, abs_of_pos hε.1]
    calc _ ≤ (k + 1) * P * ε * ε := mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (hsum _ t3)) hε.1.le
      _ ≤ (k + 1) * (|A| + 1) * ε * ang c ^ q * ε := mul_le_mul_of_nonneg_right hfin hε.1.le
      _ = _ := by ring

private lemma sp_inv {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) : |a⁻¹ - b⁻¹| ≤ (m ^ 2)⁻¹ * |a - b| := by
  have ha0 := hm.trans_le ha
  have hb0 := hm.trans_le hb
  rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (abs_nonneg _)
  rw [sq]; exact mul_le_mul ha hb hm.le ha0.le

/-- The equation of the mass for the truncated sums. -/
private lemma sp_mass {T : ℝ} {U : ℝ → ℝ → State} {X : Series} {k : ℕ} (hX : IsExpansion T U X k) (e : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    deriv (fun s => X.τs k e s y) t = deriv (X.us k e t) y := by
  have h1 : HasDerivAt (fun s => X.τs k e s y) (∑ j ∈ Finset.range (k + 1), e ^ j * deriv (fun s => X.τ j s y) t) t :=
    HasDerivAt.fun_sum fun j hj => (mix_sections ((hX.smooth_τ j (by have := Finset.mem_range.1 hj; omega) t ht y).differentiableAt (by norm_num))).1.hasDerivAt.const_mul (e ^ j)
  have h2 : HasDerivAt (X.us k e t) (∑ j ∈ Finset.range (k + 1), e ^ j * deriv (X.u j t) y) y :=
    HasDerivAt.fun_sum fun j hj => (mix_sections ((hX.smooth_u j (by have := Finset.mem_range.1 hj; omega) t ht y).differentiableAt (by norm_num))).2.hasDerivAt.const_mul (e ^ j)
  rw [h1.deriv, h2.deriv]
  exact Finset.sum_congr rfl fun j hj => by rw [hX.mass j (by have := Finset.mem_range.1 hj; omega) t ht y]

/-- For large `|y|` only the terms of the order zero remain. -/
private lemma sp_far {T : ℝ} {X : Series} {k : ℕ} {L : ℝ}
    (hfar : ∀ j, 1 ≤ j → j ≤ k → ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → X.τ j t y = 0 ∧ X.u j t y = 0 ∧ X.θ j t y = 0) (e : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) {y : ℝ} (hy : L ≤ |y|) :
    X.τs k e t y = X.τ 0 t y ∧ X.us k e t y = X.u 0 t y ∧ X.θs k e t y = X.θ 0 t y := by
  have key : ∀ f : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ k → f j = 0) → ∑ j ∈ Finset.range (k + 1), e ^ j * f j = f 0 := by
    intro f hf
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun j hj => by rw [hf (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega), mul_zero]), zero_add, pow_zero, one_mul]
  exact ⟨key (fun j => X.τ j t y) fun j h1 h2 => (hfar j h1 h2 t ht y hy).1, key (fun j => X.u j t y) fun j h1 h2 => (hfar j h1 h2 t ht y hy).2.1,
    key (fun j => X.θ j t y) fun j h1 h2 => (hfar j h1 h2 t ht y hy).2.2⟩

/-- The conditions (A1) and (A2) for the truncated series, as long as its fields lie in a compact set of states. -/
theorem exp_pre {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ C₀ > (0 : ℝ), ∃ q : ℕ, ∀ m > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) 1, (∀ ε ∈ Ioc (0 : ℝ) e, ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τs k ε t y ∧ m ≤ X.θs k ε t y) →
      ∃ K ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) e, ∀ Rs, ∀ n ≤ k + 1, IsFields K C₀ T ε U (X.approx k n ε Rs) ∧ ∀ t ∈ Icc 0 (T / ε), ∀ y,
        (∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound K ε q (X.approx k n ε Rs) p) ∧ (C₀ / ε ≤ |y| → ∀ c, (X.approx k n ε Rs).ψ₀ t y c = 0) := by
  obtain ⟨m₀, hm₀, C₁, hC₁, hlow, ⟨Sl, hl⟩, ⟨Sr, hr⟩⟩ := sp_zero hU hX
  obtain ⟨M, hM, hnice, hdiff⟩ := sp_fields hU hX
  obtain ⟨L, hfar, hψfar⟩ := hX.far
  obtain ⟨A, q, hA, hexp⟩ := sp_exp hX
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max C₁ L := ⟨_, rfl⟩
  have c1 : C₁ ≤ C₀ := by rw [hC₀]; exact le_max_left _ _
  have c2 : L ≤ C₀ := by rw [hC₀]; exact le_max_right _ _
  have hC₀0 : 0 < C₀ := by linarith only [hC₁, c1]
  refine ⟨C₀, hC₀0, q, ?_⟩
  intro m hm e he hbox
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = min m m₀ := ⟨_, rfl⟩
  have hm₁0 : 0 < m₁ := by rw [hm₁]; exact lt_min hm hm₀
  have hm₁m : m₁ ≤ m := by rw [hm₁]; exact min_le_left _ _
  have hm₁0' : m₁ ≤ m₀ := by rw [hm₁]; exact min_le_right _ _
  have hiM : 0 < (m₁ ^ 2)⁻¹ * M := by positivity
  have him : 0 < m₁⁻¹ := inv_pos.2 hm₁0
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * M + m₁⁻¹ + (m₁ ^ 2)⁻¹ * M + A := ⟨_, rfl⟩
  have k1 : M ≤ K := by linarith only [hK, hM, him, hiM, hA]
  have k2 : m₁⁻¹ ≤ K := by linarith only [hK, hM, hiM, hA]
  have k3 : (m₁ ^ 2)⁻¹ * M ≤ K := by linarith only [hK, hM, him, hA]
  have k4 : A ≤ K := by linarith only [hK, hM, him, hiM]
  have k5 : 3 * M ≤ K := by linarith only [hK, him, hiM, hA]
  have hK1 : 1 ≤ K := hM.trans k1
  have hKi : K⁻¹ ≤ m := (inv_anti₀ him k2).trans (by rw [inv_inv]; exact hm₁m)
  refine ⟨K, hK1, ?_⟩
  intro ε hε Rs n hn
  have hε1 : ε ≤ 1 := hε.2.trans he.2
  have hεa : |ε| ≤ 1 := by rw [abs_of_pos hε.1]; exact hε1
  obtain ⟨nτ, nu, nθ⟩ := hnice ε hεa
  have sτ := fun {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) => sp_scale hε.1 nτ (F := (X.approx k n ε Rs).τ) rfl ht y
  have su := fun {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) => sp_scale hε.1 nu (F := (X.approx k n ε Rs).u) rfl ht y
  have sθ := fun {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) => sp_scale hε.1 nθ (F := (X.approx k n ε Rs).θ) rfl ht y
  have hb : ∀ x : ℝ, |x| ≤ M → |ε * x| ≤ K * ε := fun x hx => by
    rw [abs_mul, abs_of_pos hε.1, mul_comm]; exact mul_le_mul_of_nonneg_right (hx.trans k1) hε.1.le
  have hs : ∀ x : ℝ, x ≤ 3 * M * ε ^ 2 → x ≤ K * ε ^ 2 := fun x hx => hx.trans (mul_le_mul_of_nonneg_right k5 (sq_nonneg ε))
  have hdiv : ∀ y : ℝ, C₀ / ε ≤ y → C₀ ≤ ε * y := fun y hy => by
    calc C₀ = ε * (C₀ / ε) := (mul_div_cancel₀ _ hε.1.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hε.1.le
  have hdiv' : ∀ y : ℝ, y ≤ -(C₀ / ε) → ε * y ≤ -C₀ := fun y hy => by
    have h := hdiv (-y) (by linarith only [hy])
    linarith only [h]
  have hst : ∀ {t : ℝ}, t ∈ Icc 0 (T / ε) → ∀ y, L ≤ |ε * y| → (X.approx k n ε Rs).state t y = (⟨(X.τ 0 (ε * t) (ε * y))⁻¹, X.u 0 (ε * t) (ε * y), X.θ 0 (ε * t) (ε * y)⟩ : State) := by
    intro t ht y hy
    obtain ⟨h1, h2, h3⟩ := sp_far hfar ε (sτ ht y).1 hy
    have h4 : (X.approx k n ε Rs).state t y = (⟨(X.τs k ε (ε * t) (ε * y))⁻¹, X.us k ε (ε * t) (ε * y), X.θs k ε (ε * t) (ε * y)⟩ : State) := rfl
    rw [h4, h1, h2, h3]
  constructor
  · refine
      { smooth_τ := fun t ht y => (sτ ht y).2.1, smooth_u := fun t ht y => (su ht y).2.1, smooth_θ := fun t ht y => (sθ ht y).2.1
        mass := fun t ht y => by rw [(sτ ht y).2.2.1, (su ht y).2.2.2.1, sp_mass hX ε (sτ ht y).1 (ε * y)]
        box_τ := fun t ht y => ⟨hKi.trans (hbox ε hε _ (sτ ht y).1 (ε * y)).1, (le_abs_self _).trans ((nτ.val _ (sτ ht y).1 (ε * y)).trans k1)⟩
        box_u := fun t ht y => (nu.val _ (su ht y).1 (ε * y)).trans k1
        box_θ := fun t ht y => ⟨hKi.trans (hbox ε hε _ (sτ ht y).1 (ε * y)).2, (le_abs_self _).trans ((nθ.val _ (sθ ht y).1 (ε * y)).trans k1)⟩
        near := fun t ht x => ?_
        first_τ := fun t ht y => ⟨by rw [(sτ ht y).2.2.1]; exact hb _ (nτ.dt _ (sτ ht y).1 _), by rw [(sτ ht y).2.2.2.1]; exact hb _ (nτ.dy _ (sτ ht y).1 _)⟩
        first_u := fun t ht y => ⟨by rw [(su ht y).2.2.1]; exact hb _ (nu.dt _ (sτ ht y).1 _), by rw [(su ht y).2.2.2.1]; exact hb _ (nu.dy _ (sτ ht y).1 _)⟩
        first_θ := fun t ht y => ⟨by rw [(sθ ht y).2.2.1]; exact hb _ (nθ.dt _ (sτ ht y).1 _), by rw [(sθ ht y).2.2.2.1]; exact hb _ (nθ.dy _ (sτ ht y).1 _)⟩
        second := fun t ht y => ⟨hs _ (sτ ht y).2.2.2.2, hs _ (su ht y).2.2.2.2, hs _ (sθ ht y).2.2.2.2⟩
        left := ⟨Sl, fun t ht => ⟨fun x hx => (hl _ (sτ ht 0).1).1 _ (by linarith only [hdiv' x hx, c1]), fun y hy => ?_⟩⟩
        right := ⟨Sr, fun t ht => ⟨fun x hx => (hr _ (sτ ht 0).1).1 _ (by linarith only [hdiv x hx, c1]), fun y hy => ?_⟩⟩ }
    · have hεt := (sτ ht 0).1
      have hflow := hX.flow _ hεt (ε * x)
      have e1 : ∀ f : ℝ → ℝ → ℝ, f (ε * t) (ε * flowMass (scaleFlow ε U) t x) = f (ε * t) (flowMass U (ε * t) (ε * x)) := fun f => by rw [sp_flowMass U hε.1]
      obtain ⟨d1, d2, d3⟩ := hdiff ε ⟨hε.1.le, hε1⟩ _ hεt (flowMass U (ε * t) (ε * x))
      have g1 : (scaleFlow ε U t x).ρ = (X.τ 0 (ε * t) (flowMass U (ε * t) (ε * x)))⁻¹ := (congrArg State.ρ hflow).symm
      have g2 : (scaleFlow ε U t x).u = X.u 0 (ε * t) (flowMass U (ε * t) (ε * x)) := (congrArg State.u hflow).symm
      have g3 : (scaleFlow ε U t x).θ = X.θ 0 (ε * t) (flowMass U (ε * t) (ε * x)) := (congrArg State.θ hflow).symm
      have f1 : (X.approx k n ε Rs).ρ t (flowMass (scaleFlow ε U) t x) = (X.τs k ε (ε * t) (flowMass U (ε * t) (ε * x)))⁻¹ := congrArg Inv.inv (e1 (X.τs k ε))
      have f2 : (X.approx k n ε Rs).u t (flowMass (scaleFlow ε U) t x) = X.us k ε (ε * t) (flowMass U (ε * t) (ε * x)) := e1 (X.us k ε)
      have f3 : (X.approx k n ε Rs).θ t (flowMass (scaleFlow ε U) t x) = X.θs k ε (ε * t) (flowMass U (ε * t) (ε * x)) := e1 (X.θs k ε)
      rw [f1, f2, f3, g1, g2, g3]
      refine ⟨?_, d2.trans (mul_le_mul_of_nonneg_right k1 hε.1.le), d3.trans (mul_le_mul_of_nonneg_right k1 hε.1.le)⟩
      refine (sp_inv hm₁0 (hm₁m.trans (hbox ε hε _ hεt _).1) (hm₁0'.trans (hlow _ hεt _).1)).trans ?_
      calc (m₁ ^ 2)⁻¹ * _ ≤ (m₁ ^ 2)⁻¹ * (M * ε) := mul_le_mul_of_nonneg_left d1 (by positivity)
        _ = (m₁ ^ 2)⁻¹ * M * ε := by ring
        _ ≤ K * ε := mul_le_mul_of_nonneg_right k3 hε.1.le
    · have h5 := hdiv' y hy
      rw [hst ht y (le_abs.2 (Or.inr (by linarith only [h5, c2])))]
      exact (hl _ (sτ ht 0).1).2 _ (by linarith only [h5, c1])
    · have h5 := hdiv y hy
      rw [hst ht y (le_abs.2 (Or.inl (by linarith only [h5, c2])))]
      exact (hr _ (sτ ht 0).1).2 _ (by linarith only [h5, c1])
  · intro t ht y
    constructor
    · filter_upwards [hexp ε ⟨hε.1, hε1⟩ Rs n hn t ht y] with p hp
      intro c
      obtain ⟨h1, h2, h3, h4⟩ := hp c
      have hang : (0 : ℝ) ≤ ang c ^ q := pow_nonneg (by have := one_le_ang c; linarith only [this]) q
      have up : ∀ w : ℝ, 0 ≤ w → A * w * ang c ^ q ≤ K * w * ang c ^ q := fun w hw => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k4 hw) hang
      exact ⟨h1, h2.trans (up _ hε.1.le), h3.trans (up _ (sq_nonneg _)), h4.trans (up _ (sq_nonneg _))⟩
    · intro hy c
      have h6 : L ≤ |ε * y| := by rw [abs_mul, abs_of_pos hε.1]; exact c2.trans (hdiv _ hy)
      have e5 : (X.approx k n ε Rs).ψ₀ t y c = ∑ j ∈ Finset.range n, ε ^ (j + 1) * X.ψ (j + 1) (ε * t) (ε * y) c := rfl
      rw [e5]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hψfar (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega) (ε * t) (sτ ht y).1 (ε * y) h6 c, mul_zero]

end HilbertExpansion
