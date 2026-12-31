-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.Analysis.Calculus.TangentCone.Prod

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Auxiliary results for `flow_reference`

1. A function of class `C²` on a closed strip `[0, T] × ℝ` has an extension that is of class `C²` near each point of the strip
   (`flowAux_extend`, a reflection of the order two at both ends).
2. The mass coordinate of a smooth flow and its inverse function (`flowAux_massCoord`, `flowAux_inverse`).
3. The equations of Euler in the mass coordinate (`flowAux_lagrange`) and the bounds for the derivatives (`flowAux_c2_bound`).
4. The extended flow in the mass coordinate, in the units of the flow (`FlowUnit`, `flowUnit_exists`).
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Gluing of two functions along a common closed set -/

/-- Two functions with Taylor series on two closed sets that agree on the intersection. -/
theorem flowAux_glue {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {s₁ s₂ : Set E} (h₁ : IsClosed s₁) (h₂ : IsClosed s₂) {f₁ f₂ g : E → F}
    {p₁ p₂ : E → FormalMultilinearSeries ℝ E F} (hp₁ : HasFTaylorSeriesUpToOn n f₁ p₁ s₁)
    (hp₂ : HasFTaylorSeriesUpToOn n f₂ p₂ s₂)
    (hm : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ n → ∀ x ∈ s₁ ∩ s₂, p₁ x m = p₂ x m)
    (hg₁ : EqOn g f₁ s₁) (hg₂ : EqOn g f₂ s₂) : ContDiffOn ℝ n g (s₁ ∪ s₂) := by
  classical
  set q : E → FormalMultilinearSeries ℝ E F := fun x => if x ∈ s₁ then p₁ x else p₂ x with hq
  have hq₁ : HasFTaylorSeriesUpToOn n g q s₁ := by
    refine (hp₁.congr hg₁).congr_series ?_
    intro m _ x hx
    simp [hq, hx]
  have hq₂ : HasFTaylorSeriesUpToOn n g q s₂ := by
    refine (hp₂.congr hg₂).congr_series ?_
    intro m hmn x hx
    by_cases hx₁ : x ∈ s₁
    · simp only [hq, hx₁, ite_true]
      exact (hm m hmn x ⟨hx₁, hx⟩).symm
    · simp [hq, hx₁]
  refine HasFTaylorSeriesUpToOn.contDiffOn (f' := q) ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact hq₁.zero_eq x hx
    · exact hq₂.zero_eq x hx
  · intro m hmn x _
    refine HasFDerivWithinAt.union ?_ ?_
    · by_cases hx₁ : x ∈ s₁
      · exact hq₁.fderivWithin m hmn x hx₁
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [h₁.closure_eq])
    · by_cases hx₂ : x ∈ s₂
      · exact hq₂.fderivWithin m hmn x hx₂
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [h₂.closure_eq])
  · intro m hmn
    exact (hq₁.cont m hmn).union_of_isClosed (hq₂.cont m hmn) h₁ h₂

/-! ### The reflection -/

/-- The map `(t, x) ↦ (-k t, x)`. -/
noncomputable def flowRefl (k : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem flowRefl_apply (k : ℝ) (q : ℝ × ℝ) : flowRefl k q = (-k * q.1, q.2) := by
  simp [flowRefl]

theorem flowRefl_split (k : ℝ) (q : ℝ × ℝ) : flowRefl k q = (-k) • ((q.1, 0) : ℝ × ℝ) + (0, q.2) := by
  rw [flowRefl_apply]; ext <;> simp

theorem flowAux_multi_one (N : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ × ℝ) ℝ) (k : ℝ) (a b : ℝ × ℝ) :
    N (fun _ => k • a + b) = k * N (fun _ => a) + N (fun _ => b) := by
  have hN : ∀ c : ℝ × ℝ, N (fun _ => c) = N.curryLeft c (fun i => i.elim0) := by
    intro c
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hN, hN a, hN b, map_add, map_smul]
  simp

theorem flowAux_multi_two (N : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ) (k : ℝ) (v : Fin 2 → ℝ × ℝ) :
    N (fun i => flowRefl k (v i)) =
      k ^ 2 * N ![((v 0).1, 0), ((v 1).1, 0)] - k * N ![((v 0).1, 0), (0, (v 1).2)]
        - k * N ![(0, (v 0).2), ((v 1).1, 0)] + N ![(0, (v 0).2), (0, (v 1).2)] := by
  have hN : ∀ c d : ℝ × ℝ, N ![c, d] = N.curryLeft c (fun _ => d) := by
    intro c d
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h0 : (fun i => flowRefl k (v i)) = ![flowRefl k (v 0), flowRefl k (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, hN, hN, hN, hN, hN, flowRefl_split k (v 0), flowRefl_split k (v 1), map_add, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [flowAux_multi_one, flowAux_multi_one]
  ring

/-- The numbers `6, -8, 3` and the factors `1, 2, 3` give a reflection of the order two. -/
theorem flowAux_match {m : ℕ} (hm : m ≤ 2) (N : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ℝ)
    (v : Fin m → ℝ × ℝ) :
    N v = 6 * N (fun i => flowRefl 1 (v i)) + (-8 * N (fun i => flowRefl 2 (v i)) + 3 * N (fun i => flowRefl 3 (v i))) := by
  interval_cases m
  · have h : ∀ w : Fin 0 → ℝ × ℝ, N w = N v := fun w => congrArg N (Subsingleton.elim _ _)
    rw [h (fun i => flowRefl 1 (v i)), h (fun i => flowRefl 2 (v i)), h (fun i => flowRefl 3 (v i))]
    ring
  · have h0 : ∀ w : Fin 1 → ℝ × ℝ, w = fun _ => w 0 := by
      intro w; funext i; fin_cases i; rfl
    have h1 : v = fun _ => flowRefl (-1) (v 0) := by
      rw [h0 v]; funext i; rw [flowRefl_apply]; ext <;> simp
    have h2 : ∀ k, N (fun i => flowRefl k (v i)) = -k * N (fun _ => ((v 0).1, 0)) + N (fun _ => (0, (v 0).2)) := by
      intro k
      rw [h0 (fun i => flowRefl k (v i)), flowRefl_split, flowAux_multi_one]
    have h3 : N v = N (fun i => flowRefl (-1) (v i)) := by
      congr 1; funext i; rw [flowRefl_apply]; ext <;> simp
    rw [h3, h2, h2, h2, h2]
    ring
  · have h3 : N v = N (fun i => flowRefl (-1) (v i)) := by
      congr 1; funext i; rw [flowRefl_apply]; ext <;> simp
    rw [h3, flowAux_multi_two, flowAux_multi_two, flowAux_multi_two, flowAux_multi_two]
    ring

theorem flowAux_taylor_smul {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ} {s : Set (ℝ × ℝ)}
    {n : ℕ∞} (hp : HasFTaylorSeriesUpToOn n f p s) (a k : ℝ) :
    HasFTaylorSeriesUpToOn n (fun q => a * f (flowRefl k q))
      (fun x m => (a • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
        ((p (flowRefl k x) m).compContinuousLinearMap fun _ => flowRefl k)) (flowRefl k ⁻¹' s) := by
  have h := (hp.compContinuousLinearMap (flowRefl k)).continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ ℝ)
  refine h.congr ?_
  intro x _
  simp

theorem flowAux_uniqueDiff {a b : ℝ} (h : a < b) : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc h) uniqueDiffOn_univ

/-- The extension over the left end. -/
theorem flowAux_extend_left {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ univ)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 g (Icc (-(T / 3)) T ×ˢ univ) ∧ EqOn g f (Icc 0 T ×ˢ univ) ∧
      ∀ y c, (∀ t ∈ Icc 0 T, f (t, y) = c) → ∀ t ∈ Icc (-(T / 3)) T, g (t, y) = c := by
  classical
  set f₂ : ℝ × ℝ → ℝ := fun q => 6 * f (flowRefl 1 q) + (-8 * f (flowRefl 2 q) + 3 * f (flowRefl 3 q)) with hf₂
  have hp : HasFTaylorSeriesUpToOn (2 : ℕ∞) f (ftaylorSeriesWithin ℝ f (Icc 0 T ×ˢ univ)) (Icc 0 T ×ˢ univ) :=
    ContDiffOn.ftaylorSeriesWithin hf (flowAux_uniqueDiff hT)
  set p := ftaylorSeriesWithin ℝ f (Icc 0 T ×ˢ univ) with hpdef
  set s₂ : Set (ℝ × ℝ) := Icc (-(T / 3)) 0 ×ˢ univ with hs₂
  have hsub : ∀ k : ℝ, 0 < k → k ≤ 3 → s₂ ⊆ flowRefl k ⁻¹' (Icc 0 T ×ˢ univ) := by
    rintro k hk hk3 ⟨t, y⟩ ⟨⟨ht1, ht2⟩, -⟩
    simp only [mem_preimage, flowRefl_apply, mem_prod, mem_Icc, mem_univ, and_true] at *
    constructor <;> nlinarith
  have h1 := (flowAux_taylor_smul hp 6 1).mono (hsub 1 (by norm_num) (by norm_num))
  have h2 := (flowAux_taylor_smul hp (-8) 2).mono (hsub 2 (by norm_num) (by norm_num))
  have h3 := (flowAux_taylor_smul hp 3 3).mono (hsub 3 (by norm_num) (by norm_num))
  have h4 := h1.add (h2.add h3)
  have hunion : Icc (-(T / 3)) T ×ˢ (univ : Set ℝ) = (Icc 0 T ×ˢ univ) ∪ s₂ := by
    ext ⟨t, y⟩
    simp only [hs₂, mem_prod, mem_Icc, mem_univ, and_true, mem_union]
    constructor
    · rintro ⟨h, h'⟩
      rcases le_total 0 t with h0 | h0
      · exact Or.inl ⟨h0, h'⟩
      · exact Or.inr ⟨h, h0⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨by linarith, h'⟩
      · exact ⟨h, by linarith⟩
  set g : ℝ × ℝ → ℝ := fun q => if 0 ≤ q.1 then f q else f₂ q with hg
  have hzero : ∀ (k : ℝ) (y : ℝ), flowRefl k (0, y) = (0, y) := by
    intro k y; rw [flowRefl_apply]; simp
  have hline : ∀ y, f₂ (0, y) = f (0, y) := by
    intro y; simp only [hf₂, hzero]; ring
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [hunion]
    refine flowAux_glue (n := 2) (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ) hp h4 ?_ ?_ ?_
    · rintro m hm ⟨t, y⟩ ⟨⟨⟨ht1, -⟩, -⟩, ⟨⟨-, ht2⟩, -⟩⟩
      have ht : t = 0 := le_antisymm ht2 ht1
      subst ht
      have hm2 : m ≤ 2 := by exact_mod_cast hm
      refine ContinuousMultilinearMap.ext fun v => (flowAux_match hm2 (p (0, y) m) v).trans ?_
      change _ = 6 * p (flowRefl 1 (0, y)) m (fun i => flowRefl 1 (v i)) +
        (-8 * p (flowRefl 2 (0, y)) m (fun i => flowRefl 2 (v i)) +
          3 * p (flowRefl 3 (0, y)) m (fun i => flowRefl 3 (v i)))
      rw [hzero, hzero, hzero]
    · rintro ⟨t, y⟩ ⟨⟨ht1, -⟩, -⟩
      simp only [hg]
      rw [ite_eq_left ht1]
    · rintro ⟨t, y⟩ ⟨⟨-, ht2⟩, -⟩
      have : g (t, y) = f₂ (t, y) := by
        simp only [hg]
        split_ifs with h
        · have ht : t = 0 := le_antisymm ht2 h
          subst ht
          exact (hline y).symm
        · rfl
      rw [this]
      rfl
  · rintro ⟨t, y⟩ ⟨⟨ht1, -⟩, -⟩
    simp only [hg]
    rw [ite_eq_left ht1]
  · intro y c hc t ht
    simp only [hg]
    split_ifs with h
    · exact hc t ⟨h, ht.2⟩
    · push Not at h
      have h' : ∀ k : ℝ, 0 < k → k ≤ 3 → f (flowRefl k (t, y)) = c := by
        intro k hk hk3
        rw [flowRefl_apply]
        refine hc _ ⟨?_, ?_⟩ <;> [skip; have := ht.1] <;> simp only at * <;> nlinarith
      simp only [hf₂]
      rw [h' 1 (by norm_num) (by norm_num), h' 2 (by norm_num) (by norm_num), h' 3 (by norm_num) (by norm_num)]
      ring

/-- A function of class `C²` on the closed strip is the restriction of a function that is of class `C²` near each point of the
closed strip, and lines `x = y` on which the function is constant remain such lines. -/
theorem flowAux_extend {T : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ univ)) :
    ∃ g : ℝ × ℝ → ℝ, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 g (t, y)) ∧ (∀ t ∈ Icc 0 T, ∀ y, g (t, y) = f (t, y)) ∧
      ∃ δ > 0, ∀ y c, (∀ t ∈ Icc 0 T, f (t, y) = c) → ∀ t ∈ Ioo (-δ) (T + δ), g (t, y) = c := by
  obtain ⟨g₁, hg₁, he₁, hc₁⟩ := flowAux_extend_left hT hf
  have hT' : 0 < T + T / 3 := by positivity
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (T - q.1, q.2) with hA
  have hAs : ContDiff ℝ 2 A := by
    simp only [hA]; fun_prop
  have hh : ContDiffOn ℝ 2 (g₁ ∘ A) (Icc 0 (T + T / 3) ×ˢ univ) := by
    refine hg₁.comp hAs.contDiffOn ?_
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, -⟩
    simp only [hA, mem_prod, mem_Icc, mem_univ, and_true] at *
    constructor <;> linarith
  obtain ⟨g₂, hg₂, he₂, hc₂⟩ := flowAux_extend_left hT' hh
  refine ⟨g₂ ∘ A, ?_, ?_, T / 3, by positivity, ?_⟩
  · intro t ht y
    refine ContDiffAt.comp _ (hg₂.contDiffAt ?_) hAs.contDiffAt
    refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) univ_mem
    · have := ht.2; simp only [hA]; linarith
    · have := ht.1; simp only [hA]; linarith
  · intro t ht y
    have h1 : A (t, y) ∈ Icc 0 (T + T / 3) ×ˢ (univ : Set ℝ) := by
      have := ht.1; have := ht.2
      simp only [hA, mem_prod, mem_Icc, mem_univ, and_true]; constructor <;> linarith
    have h2 : A (A (t, y)) = (t, y) := by simp [hA]
    rw [Function.comp_apply, he₂ h1, Function.comp_apply, h2]
    exact he₁ ⟨ht, mem_univ _⟩
  · intro y c hc t ht
    have h1 := hc₁ y c hc
    have h2 := hc₂ y c (by
      intro r hr
      have := hr.1; have := hr.2
      exact h1 _ ⟨by linarith, by linarith⟩)
    have := ht.1; have := ht.2
    exact h2 _ ⟨by linarith, by linarith⟩

/-! ### Partial derivatives in a closed strip -/

theorem flowAux_clm (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : L v = L (1, 0) * v.1 + L (0, 1) * v.2 := by
  have h : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

theorem flowAux_partials {T : ℝ} {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {t x : ℝ} (ht : t ∈ Icc 0 T)
    (h : HasFDerivWithinAt f f' (Icc 0 T ×ˢ univ) (t, x)) :
    HasDerivWithinAt (fun s => f (s, x)) (f' (1, 0)) (Icc 0 T) t ∧ HasDerivAt (fun x' => f (t, x')) (f' (0, 1)) x := by
  constructor
  · have h1 : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) (Icc 0 T) t :=
      HasDerivAt.hasDerivWithinAt (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))
    refine HasFDerivWithinAt.comp_hasDerivWithinAt (t := Icc 0 T ×ˢ univ) t h h1 ?_
    intro s hs
    exact ⟨hs, mem_univ _⟩
  · have h1 : HasDerivWithinAt (fun x' : ℝ => (t, x')) (0, 1) univ x :=
      HasDerivAt.hasDerivWithinAt (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id' x))
    exact hasDerivWithinAt_univ.1 (h.comp_hasDerivWithinAt x h1 (fun s _ => ⟨ht, mem_univ _⟩))

/-! ### Bounds for functions that are constant far away -/

theorem flowAux_bdd {T L : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hl : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≤ -L, f (t, x) = c) (hr : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≥ L, f (t, x) = c) :
    ∃ M ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, |f (t, x)| ≤ M := by
  obtain ⟨cl, hl⟩ := hl
  obtain ⟨cr, hr⟩ := hr
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := -L) (b := L))).exists_bound_of_continuousOn
    (hf.mono (prod_mono_right (subset_univ _)))
  refine ⟨1 + |C| + |cl| + |cr|, by have := abs_nonneg C; have := abs_nonneg cl; have := abs_nonneg cr; linarith, ?_⟩
  intro t ht x
  have h1 := abs_nonneg C
  have h2 := abs_nonneg cl
  have h3 := abs_nonneg cr
  by_cases hx : x ≤ -L
  · rw [hl t ht x hx]; linarith
  · by_cases hx' : L ≤ x
    · rw [hr t ht x hx']; linarith
    · push Not at hx hx'
      have := hC (t, x) ⟨ht, hx.le, hx'.le⟩
      rw [Real.norm_eq_abs] at this
      have := le_abs_self C
      linarith

theorem flowAux_low {T L : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hl : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≤ -L, f (t, x) = c) (hr : ∃ c, ∀ t ∈ Icc 0 T, ∀ x ≥ L, f (t, x) = c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < f (t, x)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ t ∈ Icc 0 T, ∀ x, m ≤ f (t, x) := by
  obtain ⟨M, hM1, hM⟩ := flowAux_bdd (T := T) (L := L) (f := fun q => (f q)⁻¹)
    (hf.inv₀ (fun q hq => (hpos q.1 hq.1 q.2).ne'))
    (by obtain ⟨c, hc⟩ := hl; exact ⟨c⁻¹, fun t ht x hx => by simp only [hc t ht x hx]⟩)
    (by obtain ⟨c, hc⟩ := hr; exact ⟨c⁻¹, fun t ht x hx => by simp only [hc t ht x hx]⟩)
  have hM0 : 0 < M := by linarith
  refine ⟨M⁻¹, inv_pos.2 hM0, inv_le_one_of_one_le₀ hM1, fun t ht x => ?_⟩
  have h1 := (le_abs_self _).trans (hM t ht x)
  exact inv_le_of_inv_le₀ (hpos t ht x) h1

/-! ### The equations of Euler at a point -/

theorem flowAux_euler {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t x : ℝ} (ht : t ∈ Icc 0 T)
    {Dρ Du Dθ : ℝ × ℝ →L[ℝ] ℝ}
    (hρ : HasFDerivWithinAt (fun q : ℝ × ℝ => (U q.1 q.2).ρ) Dρ (Icc 0 T ×ˢ univ) (t, x))
    (hu : HasFDerivWithinAt (fun q : ℝ × ℝ => (U q.1 q.2).u) Du (Icc 0 T ×ˢ univ) (t, x))
    (hθ : HasFDerivWithinAt (fun q : ℝ × ℝ => (U q.1 q.2).θ) Dθ (Icc 0 T ×ˢ univ) (t, x)) :
    Dρ (1, 0) + (U t x).u * Dρ (0, 1) = -((U t x).ρ * Du (0, 1)) ∧
      (U t x).ρ * (Du (1, 0) + (U t x).u * Du (0, 1)) = -(Dρ (0, 1) * (U t x).θ + (U t x).ρ * Dθ (0, 1)) ∧
      Dθ (1, 0) + (U t x).u * Dθ (0, 1) = -(2 / 3) * ((U t x).θ * Du (0, 1)) := by
  obtain ⟨hρt, hρx⟩ := flowAux_partials ht hρ
  obtain ⟨hut, hux⟩ := flowAux_partials ht hu
  obtain ⟨hθt, hθx⟩ := flowAux_partials ht hθ
  simp only at hρt hρx hut hux hθt hθx
  have huniq := uniqueDiffOn_Icc hU.T_pos t ht
  have hρ0 : (U t x).ρ ≠ 0 := (hU.pos t ht x).1.ne'
  have e1 := hU.mass t ht x
  have d1 : HasDerivAt (fun x' => (U t x').ρ * (U t x').u) _ x := hρx.mul hux
  rw [hρt.derivWithin huniq, d1.deriv] at e1
  have e2 := hU.momentum t ht x
  have d2 : HasDerivWithinAt (fun s => (U s x).ρ * (U s x).u) _ (Icc 0 T) t := hρt.mul hut
  have d3 : HasDerivAt (fun x' => (U t x').ρ * (U t x').u ^ 2 + (U t x').ρ * (U t x').θ) _ x :=
    (hρx.mul (hux.pow 2)).add (hρx.mul hθx)
  rw [d2.derivWithin huniq, d3.deriv] at e2
  have e3 := hU.energy t ht x
  have d4 : HasDerivWithinAt (fun s => (U s x).ρ * ((U s x).u ^ 2 / 2 + 3 / 2 * (U s x).θ)) _ (Icc 0 T) t :=
    hρt.mul (((hut.pow 2).div_const 2).add (hθt.const_mul (3 / 2)))
  have d5 : HasDerivAt (fun x' => (U t x').ρ * (U t x').u * ((U t x').u ^ 2 / 2 + 5 / 2 * (U t x').θ)) _ x :=
    (hρx.mul hux).mul (((hux.pow 2).div_const 2).add (hθx.const_mul (5 / 2)))
  rw [d4.derivWithin huniq, d5.deriv] at e3
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at e1 e2 e3
  have m1 : Dρ (1, 0) + (U t x).u * Dρ (0, 1) = -((U t x).ρ * Du (0, 1)) := by linear_combination e1
  have m2 : (U t x).ρ * (Du (1, 0) + (U t x).u * Du (0, 1)) =
      -(Dρ (0, 1) * (U t x).θ + (U t x).ρ * Dθ (0, 1)) := by
    linear_combination e2 - (U t x).u * e1
  refine ⟨m1, m2, ?_⟩
  apply mul_left_cancel₀ hρ0
  linear_combination (2 / 3) * e3 - (2 / 3) * ((U t x).u ^ 2 / 2 + 3 / 2 * (U t x).θ) * e1 - (2 / 3) * (U t x).u * m2

/-! ### The mass coordinate of the flow -/

theorem flowAux_massCoord {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ Y : ℝ × ℝ → ℝ, Y (0, 0) = 0 ∧ ∀ t ∈ Icc 0 T, ∀ x, HasFDerivWithinAt Y
      ((-((U t x).ρ * (U t x).u)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (U t x).ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 T ×ˢ univ) (t, x) := by
  set S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ with hS
  have hconv : Convex ℝ S := (convex_Icc 0 T).prod convex_univ
  have hρd : DifferentiableOn ℝ (fun q : ℝ × ℝ => (U q.1 q.2).ρ) S := hU.smooth_ρ.differentiableOn (by norm_num)
  have hud : DifferentiableOn ℝ (fun q : ℝ × ℝ => (U q.1 q.2).u) S := hU.smooth_u.differentiableOn (by norm_num)
  have hθd : DifferentiableOn ℝ (fun q : ℝ × ℝ => (U q.1 q.2).θ) S := hU.smooth_θ.differentiableOn (by norm_num)
  set ω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q => (-((U q.1 q.2).ρ * (U q.1 q.2).u)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (U q.1 q.2).ρ • ContinuousLinearMap.snd ℝ ℝ ℝ with hω
  set dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) := fun q =>
    (-((U q.1 q.2).ρ • fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).u) S q +
      (U q.1 q.2).u • fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).ρ) S q)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).ρ) S q).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) with hdω
  have hder : ∀ q ∈ S, HasFDerivWithinAt ω (dω q) S q := by
    intro q hq
    have h1 := (hρd q hq).hasFDerivWithinAt
    have h2 := (hud q hq).hasFDerivWithinAt
    have h3 : HasFDerivWithinAt (fun q : ℝ × ℝ => (U q.1 q.2).ρ • ContinuousLinearMap.snd ℝ ℝ ℝ) _ S q :=
      h1.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h4 : HasFDerivWithinAt (fun q : ℝ × ℝ => (-((U q.1 q.2).ρ * (U q.1 q.2).u)) • ContinuousLinearMap.fst ℝ ℝ ℝ) _ S q :=
      (h1.mul h2).neg.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
    exact h4.add h3
  have hsymm : ∀ a ∈ S, ∀ v ∈ tangentConeAt ℝ S a, ∀ w ∈ tangentConeAt ℝ S a, dω a v w = dω a w v := by
    rintro ⟨t, x⟩ hq v _ w _
    have h1 := (hρd _ hq).hasFDerivWithinAt
    have h2 := (hud _ hq).hasFDerivWithinAt
    have h3 := (hθd _ hq).hasFDerivWithinAt
    obtain ⟨e, -, -⟩ := flowAux_euler hU hq.1 h1 h2 h3
    simp only [hdω, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    set Dρ := fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).ρ) S (t, x)
    set Du := fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).u) S (t, x)
    rw [flowAux_clm Dρ v, flowAux_clm Dρ w, flowAux_clm Du v, flowAux_clm Du w]
    linear_combination (v.1 * w.2 - v.2 * w.1) * e
  obtain ⟨Y, hY⟩ := hconv.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric hder hsymm
  refine ⟨fun q => Y q - Y (0, 0), by simp, fun t ht x => ?_⟩
  exact (hY (t, x) ⟨ht, mem_univ _⟩).sub_const _

/-! ### The inverse function -/

/-- The shear `(a, b) ↦ (a, -ρ u a + ρ b)` and its inverse. -/
noncomputable def flowShear (ρ u : ℝ) (hρ : ρ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(ρ * u)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (u • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (by
      rintro ⟨a, b⟩
      ext
      · simp
      · simp; field_simp; ring)
    (by
      rintro ⟨a, b⟩
      ext
      · simp
      · simp; field_simp; ring)

theorem flowAux_inverse {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ X : ℝ → ℝ → ℝ, X 0 0 = 0 ∧
      (∃ K ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, (K ≤ y → L₀ ≤ X t y) ∧ (y ≤ -K → X t y ≤ -L₀)) ∧
      ∀ t ∈ Icc 0 T, ∀ y, HasFDerivWithinAt (fun q : ℝ × ℝ => X q.1 q.2)
        ((U t (X t y)).u • ContinuousLinearMap.fst ℝ ℝ ℝ + (U t (X t y)).ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc 0 T ×ˢ univ) (t, y) := by
  obtain ⟨Y, hY0, hY⟩ := flowAux_massCoord hU
  obtain ⟨Sl, hSl⟩ := hU.left
  obtain ⟨Sr, hSr⟩ := hU.right
  obtain ⟨m, hm0, -, hm⟩ := flowAux_low (L := L₀) hU.smooth_ρ.continuousOn
    ⟨Sl.ρ, fun t ht x hx => congrArg State.ρ (hSl t ht x hx)⟩ ⟨Sr.ρ, fun t ht x hx => congrArg State.ρ (hSr t ht x hx)⟩
    (fun t ht x => (hU.pos t ht x).1)
  obtain ⟨M, hM1, hM⟩ := flowAux_bdd (L := L₀) (hU.smooth_ρ.continuousOn.mul hU.smooth_u.continuousOn)
    ⟨Sl.ρ * Sl.u, fun t ht x hx => congrArg (fun S : State => S.ρ * S.u) (hSl t ht x hx)⟩
    ⟨Sr.ρ * Sr.u, fun t ht x hx => congrArg (fun S : State => S.ρ * S.u) (hSr t ht x hx)⟩
  simp only at hm hM
  have hYx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x' => Y (t, x')) (U t x).ρ x := by
    intro t ht x
    simpa using (flowAux_partials ht (hY t ht x)).2
  have hYt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => Y (s, x)) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t := by
    intro t ht x
    simpa using (flowAux_partials ht (hY t ht x)).1
  have hmono : ∀ t ∈ Icc 0 T, ∀ x x', x ≤ x' → m * (x' - x) ≤ Y (t, x') - Y (t, x) := by
    intro t ht x x' hx
    exact mul_sub_le_image_sub_of_le_deriv (f := fun x' => Y (t, x')) (fun z => (hYx t ht z).differentiableAt)
      (fun z => by rw [(hYx t ht z).deriv]; exact hm t ht z) hx
  have hlip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |Y (s, x) - Y (t, x)| ≤ M * |s - t| := by
    intro t ht s hs x
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M) (fun r hr => hYt r hr x)
      (fun r hr => by rw [norm_neg, Real.norm_eq_abs]; exact hM r hr x) (convex_Icc 0 T) ht hs
    simpa [Real.norm_eq_abs] using this
  have habs : ∀ t ∈ Icc 0 T, ∀ x x', m * |x' - x| ≤ |Y (t, x') - Y (t, x)| := by
    intro t ht x x'
    rcases le_total x x' with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hmono t ht x x' h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact (hmono t ht x' x h).trans (le_abs_self _)
  have hsurj : ∀ t ∈ Icc 0 T, ∀ y, ∃ x, Y (t, x) = y := by
    intro t ht y
    have hcont : Continuous (fun x => Y (t, x)) :=
      continuous_iff_continuousAt.2 fun x => (hYx t ht x).continuousAt
    have hR : 0 ≤ |y - Y (t, 0)| / m := by positivity
    have h1 := hmono t ht 0 _ hR
    have h2 := hmono t ht _ 0 (neg_nonpos.2 hR)
    have h3 : m * (|y - Y (t, 0)| / m) = |y - Y (t, 0)| := by field_simp
    refine mem_range_of_exists_le_of_exists_ge hcont ⟨-(|y - Y (t, 0)| / m), ?_⟩ ⟨|y - Y (t, 0)| / m, ?_⟩
    · have := neg_abs_le (y - Y (t, 0)); nlinarith
    · have := le_abs_self (y - Y (t, 0)); nlinarith
  choose! X hX using hsurj
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hU.T_pos.le⟩
  refine ⟨X, ?_, ?_, ?_⟩
  · have h1 := habs 0 hT0 0 (X 0 0)
    rw [hX 0 hT0 0, hY0] at h1
    simp only [sub_zero, abs_zero] at h1
    have : |X 0 0| ≤ 0 := by
      by_contra h
      push Not at h
      have := mul_pos hm0 h
      linarith
    exact abs_nonpos_iff.1 this
  · have hYc : ∀ x, ∃ C, ∀ t ∈ Icc 0 T, |Y (t, x)| ≤ C := by
      intro x
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (f := fun s => Y (s, x)) (fun t ht => (hYt t ht x).continuousWithinAt)
      exact ⟨C, fun t ht => hC t ht⟩
    obtain ⟨C₁, hC₁⟩ := hYc L₀
    obtain ⟨C₂, hC₂⟩ := hYc (-L₀)
    refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun t ht y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · by_contra h
      push Not at h
      have h1 := hmono t ht _ _ h.le
      rw [hX t ht y] at h1
      have h2 := mul_pos hm0 (sub_pos.2 h)
      have h3 := (le_abs_self _).trans (hC₁ t ht)
      have h4 := (le_max_left C₁ C₂).trans (le_max_right 1 _)
      linarith
    · by_contra h
      push Not at h
      have h1 := hmono t ht _ _ h.le
      rw [hX t ht y] at h1
      have h2 := mul_pos hm0 (sub_pos.2 h)
      have h3 := (abs_le.1 (hC₂ t ht)).1
      have h4 := (le_max_right C₁ C₂).trans (le_max_right 1 _)
      linarith
  · intro t ht y
    have hρ0 : (U t (X t y)).ρ ≠ 0 := (hU.pos t ht _).1.ne'
    set S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ with hS
    set Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, X q.1 q.2) with hΨ
    set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, Y q) with hΦ
    have hbound : ∀ q ∈ S, |X q.1 q.2 - X t y| ≤ m⁻¹ * (|q.2 - y| + M * |q.1 - t|) := by
      rintro ⟨s, z⟩ ⟨hs, -⟩
      have h1 := habs s hs (X t y) (X s z)
      have h2 := hlip t ht s hs (X t y)
      rw [hX s hs z] at h1
      rw [hX t ht y] at h2
      have h3 : |z - Y (s, X t y)| ≤ |z - y| + |Y (s, X t y) - y| := by
        rw [abs_sub_comm (Y (s, X t y)) y]; exact abs_sub_le _ _ _
      rw [inv_mul_eq_div, le_div_iff₀ hm0]
      simp only
      linarith
    have hXc : Tendsto (fun q : ℝ × ℝ => X q.1 q.2) (𝓝[S] (t, y)) (𝓝 (X t y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun q : ℝ × ℝ => m⁻¹ * (|q.2 - y| + M * |q.1 - t|)) (𝓝[S] (t, y)) (𝓝 0) := by
        have hc : Continuous (fun q : ℝ × ℝ => m⁻¹ * (|q.2 - y| + M * |q.1 - t|)) := by fun_prop
        have := (hc.tendsto (t, y)).mono_left (nhdsWithin_le_nhds (s := S))
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hbound q hq
    have hΨt : Tendsto Ψ (𝓝[S] (t, y)) (𝓝[S] (Ψ (t, y))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_fst.tendsto (t, y)).mono_left nhdsWithin_le_nhds).prodMk_nhds hXc
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact ⟨hq.1, mem_univ _⟩
    have hΦd : HasFDerivWithinAt Φ (flowShear (U t (X t y)).ρ (U t (X t y)).u hρ0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) S (Ψ (t, y)) :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_fst) (hY t ht (X t y))
    have hinv : ∀ᶠ q in 𝓝[S] (t, y), Φ (Ψ q) = q := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp only [hΦ, hΨ]
      ext
      · rfl
      · exact hX q.1 hq.1 q.2
    have h1 := HasFDerivWithinAt.of_local_left_inverse hΨt hΦd ⟨ht, mem_univ _⟩ hinv
    have h2 := h1.snd
    exact h2

/-! ### Regularity of the inverse function -/

theorem flowAux_pair_smooth {T : ℝ} {X : ℝ → ℝ → ℝ} {n : WithTop ℕ∞}
    (hX : ContDiffOn ℝ n (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ)) {g : ℝ × ℝ → ℝ} (hn : n ≤ 2)
    (hg : ContDiffOn ℝ 2 g (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ => g (q.1, X q.1 q.2)) (Icc 0 T ×ˢ univ) := by
  have h1 : ContDiffOn ℝ n (fun q : ℝ × ℝ => (q.1, X q.1 q.2)) (Icc 0 T ×ˢ univ) := contDiffOn_fst.prodMk hX
  exact (hg.of_le hn).comp h1 (fun q hq => ⟨hq.1, mem_univ _⟩)

theorem flowAux_inverse_smooth {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : ℝ → ℝ → ℝ}
    (hX : ∀ t ∈ Icc 0 T, ∀ y, HasFDerivWithinAt (fun q : ℝ × ℝ => X q.1 q.2)
        ((U t (X t y)).u • ContinuousLinearMap.fst ℝ ℝ ℝ + (U t (X t y)).ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc 0 T ×ˢ univ) (t, y)) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ) := by
  have hs := flowAux_uniqueDiff hU.T_pos
  have hstep : ∀ n : ℕ∞, (n : WithTop ℕ∞) ≤ 2 → ContDiffOn ℝ n (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ) →
      ContDiffOn ℝ (n + 1) (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ) := by
    intro n hn h
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs).2 ⟨fun h => ?_, fun q =>
      (U q.1 (X q.1 q.2)).u • ContinuousLinearMap.fst ℝ ℝ ℝ + (U q.1 (X q.1 q.2)).ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ,
      ?_, fun q hq => hX q.1 hq.1 q.2⟩
    · exact absurd h (by simp)
    · have h1 := flowAux_pair_smooth h hn hU.smooth_u
      have h2 := flowAux_pair_smooth h hn hU.smooth_ρ
      have h3 := h2.inv (fun q hq => (hU.pos q.1 hq.1 _).1.ne')
      exact (h1.smul contDiffOn_const).add (h3.smul contDiffOn_const)
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ) :=
    contDiffOn_zero.2 fun q hq => (hX q.1 hq.1 q.2).continuousWithinAt
  have h1 := hstep 0 (by simp) h0
  have h1' : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => X q.1 q.2) (Icc 0 T ×ˢ univ) := by
    simpa using h1
  have h2 := hstep 1 (by norm_num) h1'
  have e : (((1 : ℕ∞) : WithTop ℕ∞) + 1) = 2 := by norm_num [one_add_one_eq_two]
  rwa [e] at h2

/-! ### The equations in the mass coordinate -/

/-- The derivatives of a function `g(t, X(t, y))`. -/
theorem flowAux_pull {T : ℝ} {X : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ} {t y a b : ℝ} (ht : t ∈ Icc 0 T)
    {Dg : ℝ × ℝ →L[ℝ] ℝ} (hg : HasFDerivWithinAt g Dg (Icc 0 T ×ˢ univ) (t, X t y))
    (hX : HasFDerivWithinAt (fun q : ℝ × ℝ => X q.1 q.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc 0 T ×ˢ univ) (t, y)) :
    HasDerivWithinAt (fun s => g (s, X s y)) (Dg (1, 0) + a * Dg (0, 1)) (Icc 0 T) t ∧
      HasDerivAt (fun y' => g (t, X t y')) (b * Dg (0, 1)) y := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => (q.1, X q.1 q.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)) (Icc 0 T ×ˢ univ) (t, y) :=
    HasFDerivWithinAt.prodMk hasFDerivWithinAt_fst hX
  have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => g (q.1, X q.1 q.2)) _ (Icc 0 T ×ˢ univ) (t, y) :=
    HasFDerivWithinAt.comp (t := Icc 0 T ×ˢ univ) (t, y) hg h1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  obtain ⟨h3, h4⟩ := flowAux_partials ht h2
  constructor
  · refine h3.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, flowAux_clm Dg]
    simp; ring
  · refine h4.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, flowAux_clm Dg]
    simp; ring

/-- The equations of Euler in the mass coordinate, in the closed strip. -/
theorem flowAux_lagrange {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : ℝ → ℝ → ℝ}
    (hX : ∀ t ∈ Icc 0 T, ∀ y, HasFDerivWithinAt (fun q : ℝ × ℝ => X q.1 q.2)
        ((U t (X t y)).u • ContinuousLinearMap.fst ℝ ℝ ℝ + (U t (X t y)).ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc 0 T ×ˢ univ) (t, y)) {t y : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ a b : ℝ, HasDerivAt (fun y' => (U t (X t y')).u) a y ∧
      HasDerivWithinAt (fun s => (U s (X s y)).ρ⁻¹) a (Icc 0 T) t ∧
      HasDerivWithinAt (fun s => (U s (X s y)).θ) (-(2 / 3) * ((U t (X t y)).θ / (U t (X t y)).ρ⁻¹) * a) (Icc 0 T) t ∧
      HasDerivWithinAt (fun s => (U s (X s y)).u) (-b) (Icc 0 T) t ∧
      HasDerivAt (fun y' => (U t (X t y')).θ / (U t (X t y')).ρ⁻¹) b y := by
  have hq : (t, X t y) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hρ := (hU.smooth_ρ.differentiableOn (by norm_num) _ hq).hasFDerivWithinAt
  have hu := (hU.smooth_u.differentiableOn (by norm_num) _ hq).hasFDerivWithinAt
  have hθ := (hU.smooth_θ.differentiableOn (by norm_num) _ hq).hasFDerivWithinAt
  obtain ⟨e1, e2, e3⟩ := flowAux_euler hU ht hρ hu hθ
  obtain ⟨hρt, hρy⟩ := flowAux_pull ht hρ (hX t ht y)
  obtain ⟨hut, huy⟩ := flowAux_pull ht hu (hX t ht y)
  obtain ⟨hθt, hθy⟩ := flowAux_pull ht hθ (hX t ht y)
  set Dρ := fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Icc 0 T ×ˢ univ) (t, X t y)
  set Du := fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).u) (Icc 0 T ×ˢ univ) (t, X t y)
  set Dθ := fderivWithin ℝ (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Icc 0 T ×ˢ univ) (t, X t y)
  simp only at hρt hρy hut huy hθt hθy
  have hρ0 : (U t (X t y)).ρ ≠ 0 := (hU.pos t ht _).1.ne'
  refine ⟨(U t (X t y)).ρ⁻¹ * Du (0, 1),
    (U t (X t y)).ρ⁻¹ * (Dρ (0, 1) * (U t (X t y)).θ + (U t (X t y)).ρ * Dθ (0, 1)), huy, ?_, ?_, ?_, ?_⟩
  · refine (hρt.inv hρ0).congr_deriv ?_
    rw [e1]; field_simp
  · refine hθt.congr_deriv ?_
    rw [e3]; field_simp
  · refine hut.congr_deriv ?_
    apply mul_left_cancel₀ hρ0
    rw [e2]; field_simp
  · have h1 : (fun y' => (U t (X t y')).θ / (U t (X t y')).ρ⁻¹) = fun y' => (U t (X t y')).θ * (U t (X t y')).ρ := by
      funext y'; rw [div_inv_eq_mul]
    rw [h1]
    refine (hθy.mul hρy).congr_deriv ?_
    ring

/-! ### Derivatives of the extended functions -/

theorem flowAux_time_deriv {T : ℝ} (hT : 0 < T) {g f : ℝ × ℝ → ℝ} {t y c : ℝ} (ht : t ∈ Icc 0 T)
    (hg : ContDiffAt ℝ 2 g (t, y)) (he : ∀ s ∈ Icc 0 T, g (s, y) = f (s, y))
    (hf : HasDerivWithinAt (fun s => f (s, y)) c (Icc 0 T) t) : deriv (fun s => g (s, y)) t = c := by
  have h1 : DifferentiableAt ℝ (fun s => g (s, y)) t := by
    have h2 : DifferentiableAt ℝ g (t, y) := hg.differentiableAt (by norm_num)
    exact h2.comp t (f := fun s : ℝ => (s, y)) (by fun_prop)
  have h3 := h1.hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  have h4 : HasDerivWithinAt (fun s => g (s, y)) c (Icc 0 T) t := hf.congr he (he t ht)
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ h3 h4

/-- The second derivatives as values of the second Fréchet derivative. -/
theorem flowAux_second_eq {g : ℝ × ℝ → ℝ} {t y : ℝ} (hg : ContDiffAt ℝ 2 g (t, y)) :
    Ref.second (fun t y => g (t, y)) t y = |fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (1, 0)| +
      |fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (0, 1)| + |fderiv ℝ (fderiv ℝ g) (t, y) (0, 1) (0, 1)| := by
  have hev : ∀ᶠ q in 𝓝 (t, y), DifferentiableAt ℝ g q := by
    filter_upwards [hg.eventually (by simp)] with q hq
    exact hq.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ g) (t, y) :=
    (hg.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])).differentiableAt (by norm_num)
  have hct : Tendsto (fun s : ℝ => (s, y)) (𝓝 t) (𝓝 (t, y)) := (by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto t
  have hcy : Tendsto (fun z : ℝ => (t, z)) (𝓝 y) (𝓝 (t, y)) := (by fun_prop : Continuous fun z : ℝ => (t, z)).tendsto y
  have ht1 : ∀ s z : ℝ, DifferentiableAt ℝ g (s, z) → HasDerivAt (fun s' => g (s', z)) (fderiv ℝ g (s, z) (1, 0)) s := by
    intro s z h
    exact h.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s z))
  have hy1 : ∀ s z : ℝ, DifferentiableAt ℝ g (s, z) → HasDerivAt (fun z' => g (s, z')) (fderiv ℝ g (s, z) (0, 1)) z := by
    intro s z h
    exact h.hasFDerivAt.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_const z s) (hasDerivAt_id' z))
  have hDt : HasDerivAt (fun s => fderiv ℝ g (s, y)) (fderiv ℝ (fderiv ℝ g) (t, y) (1, 0)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y))
  have hDy : HasDerivAt (fun z => fderiv ℝ g (t, z)) (fderiv ℝ (fderiv ℝ g) (t, y) (0, 1)) y :=
    hD.hasFDerivAt.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y t) (hasDerivAt_id' y))
  have e1 : deriv (fun s => deriv (fun s' => g (s', y)) s) t = fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (1, 0) := by
    have h : (fun s => deriv (fun s' => g (s', y)) s) =ᶠ[𝓝 t] fun s => fderiv ℝ g (s, y) (1, 0) := by
      filter_upwards [hct.eventually hev] with s hs
      exact (ht1 s y hs).deriv
    rw [h.deriv_eq]
    exact (hDt.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))).deriv.trans (by simp)
  have e2 : deriv (fun s => deriv (fun z => g (s, z)) y) t = fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (0, 1) := by
    have h : (fun s => deriv (fun z => g (s, z)) y) =ᶠ[𝓝 t] fun s => fderiv ℝ g (s, y) (0, 1) := by
      filter_upwards [hct.eventually hev] with s hs
      exact (hy1 s y hs).deriv
    rw [h.deriv_eq]
    exact (hDt.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).deriv.trans (by simp)
  have e3 : deriv (deriv (fun z => g (t, z))) y = fderiv ℝ (fderiv ℝ g) (t, y) (0, 1) (0, 1) := by
    have h : deriv (fun z => g (t, z)) =ᶠ[𝓝 y] fun z => fderiv ℝ g (t, z) (0, 1) := by
      filter_upwards [hcy.eventually hev] with z hz
      exact (hy1 t z hz).deriv
    rw [h.deriv_eq]
    exact (hDy.clm_apply (hasDerivAt_const y ((0, 1) : ℝ × ℝ))).deriv.trans (by simp)
  unfold Ref.second
  simp only
  rw [e1, e2, e3]

/-- The bounds for the first and second derivatives of a function that is constant far away. -/
theorem flowAux_c2_bound {T K δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 g (t, y))
    (hl : ∃ c, ∀ t ∈ Ioo (-δ) (T + δ), ∀ y < -K, g (t, y) = c)
    (hr : ∃ c, ∀ t ∈ Ioo (-δ) (T + δ), ∀ y > K, g (t, y) = c) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun z => g (t, z)) y| ≤ M ∧ Ref.second (fun t y => g (t, y)) t y ≤ M ∧
      (K < |y| → deriv (fun z => g (t, z)) y = 0 ∧ Ref.second (fun t y => g (t, y)) t y = 0) := by
  have hfar : ∀ t ∈ Icc 0 T, ∀ y, K < |y| →
      deriv (fun z => g (t, z)) y = 0 ∧ Ref.second (fun t y => g (t, y)) t y = 0 := by
    intro t ht y hy
    have hev : ∃ c, g =ᶠ[𝓝 (t, y)] fun _ => c := by
      have htn : Ioo (-δ) (T + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      rcases lt_abs.1 hy with h | h
      · obtain ⟨c, hc⟩ := hr
        refine ⟨c, ?_⟩
        filter_upwards [prod_mem_nhds htn (Ioi_mem_nhds h)] with q hq
        exact hc q.1 hq.1 q.2 hq.2
      · obtain ⟨c, hc⟩ := hl
        refine ⟨c, ?_⟩
        filter_upwards [prod_mem_nhds htn (Iio_mem_nhds (show y < -K by linarith))] with q hq
        exact hc q.1 hq.1 q.2 hq.2
    obtain ⟨c, hc⟩ := hev
    constructor
    · have hcy : Tendsto (fun z : ℝ => (t, z)) (𝓝 y) (𝓝 (t, y)) :=
        (by fun_prop : Continuous fun z : ℝ => (t, z)).tendsto y
      have h : (fun z => g (t, z)) =ᶠ[𝓝 y] fun _ => c := hcy.eventually hc
      rw [h.deriv_eq]; simp
    · rw [flowAux_second_eq (hg t ht y)]
      have h1 : fderiv ℝ g =ᶠ[𝓝 (t, y)] fun _ => 0 := by
        have := hc.fderiv (𝕜 := ℝ)
        filter_upwards [this] with q hq
        rw [hq]; simp
      have h2 : fderiv ℝ (fderiv ℝ g) (t, y) = 0 := by
        rw [h1.fderiv_eq]; simp
      rw [h2]; simp
  set Φ : ℝ × ℝ → ℝ := fun q => |fderiv ℝ g q (0, 1)| + (|fderiv ℝ (fderiv ℝ g) q (1, 0) (1, 0)| +
      |fderiv ℝ (fderiv ℝ g) q (1, 0) (0, 1)| + |fderiv ℝ (fderiv ℝ g) q (0, 1) (0, 1)|) with hΦ
  have hcont : ContinuousOn Φ (Icc 0 T ×ˢ Icc (-K) K) := by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) (t, y) :=
      (hg t ht y).fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])
    have h2 : ContinuousAt (fderiv ℝ g) (t, y) := h1.continuousAt
    have h3 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) (t, y) :=
      (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hap : ∀ v w : ℝ × ℝ, ContinuousAt (fun q => fderiv ℝ (fderiv ℝ g) q v w) (t, y) := fun v w =>
      (h3.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact ((h2.clm_apply continuousAt_const).abs.add
      (((hap _ _).abs.add (hap _ _).abs).add (hap _ _).abs)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨|C|, abs_nonneg C, fun t ht y => ?_⟩
  by_cases hy : K < |y|
  · obtain ⟨h1, h2⟩ := hfar t ht y hy
    rw [h1, h2]
    exact ⟨by simp, abs_nonneg C, fun _ => ⟨rfl, rfl⟩⟩
  · push Not at hy
    have h1 := hC (t, y) ⟨ht, abs_le.1 hy⟩
    have h2 := (le_abs_self _).trans h1
    have h3 := le_abs_self C
    have h4 : deriv (fun z => g (t, z)) y = fderiv ℝ g (t, y) (0, 1) := by
      have h : DifferentiableAt ℝ g (t, y) := (hg t ht y).differentiableAt (by norm_num)
      exact (h.hasFDerivAt.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y t) (hasDerivAt_id' y))).deriv
    rw [h4, flowAux_second_eq (hg t ht y)]
    simp only [hΦ] at h2
    have a1 := abs_nonneg (fderiv ℝ g (t, y) (0, 1))
    have a2 := abs_nonneg (fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (1, 0))
    have a3 := abs_nonneg (fderiv ℝ (fderiv ℝ g) (t, y) (1, 0) (0, 1))
    have a4 := abs_nonneg (fderiv ℝ (fderiv ℝ g) (t, y) (0, 1) (0, 1))
    exact ⟨by linarith, by linarith, fun h => absurd h (not_lt.2 hy)⟩

/-- The flow in its mass coordinate and in its own units: a flow of class `C²` near each point of the closed strip, with
the equations of Euler and with bounded derivatives that vanish for large `|y|`. -/
structure FlowUnit (T m B K : ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ) : Prop where
  T_pos : 0 < T
  m_pos : 0 < m
  m_le : m ≤ 1
  one_le_B : 1 ≤ B
  one_le_K : 1 ≤ K
  base : X 0 0 = 0
  smooth_τ : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.τ) (t, y)
  smooth_u : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.u) (t, y)
  smooth_θ : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.θ) (t, y)
  box_τ : ∀ t ∈ Icc 0 T, ∀ y, m ≤ G.τ t y ∧ G.τ t y ≤ B
  box_u : ∀ t ∈ Icc 0 T, ∀ y, |G.u t y| ≤ B
  box_θ : ∀ t ∈ Icc 0 T, ∀ y, m ≤ G.θ t y ∧ G.θ t y ≤ B
  mass : ∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => G.τ s y) t = G.a t y
  energy : ∀ t ∈ Icc 0 T, ∀ y, deriv (fun s => G.θ s y) t = -(2 / 3) * G.pres t y * G.a t y
  momentum : ∀ t ∈ Icc 0 T, ∀ y, G.r₀ t y = 0
  slopes : ∀ t ∈ Icc 0 T, ∀ y, |G.a t y| + |deriv (G.τ t) y| + |G.b t y| ≤ K
  second : ∀ t ∈ Icc 0 T, ∀ y, Ref.second G.τ t y + Ref.second G.u t y + Ref.second G.θ t y ≤ K
  far₁ : ∀ t ∈ Icc 0 T, ∀ y, K < |y| → |G.a t y| + |deriv (G.τ t) y| + |G.b t y| = 0
  far₂ : ∀ t ∈ Icc 0 T, ∀ y, K < |y| → Ref.second G.τ t y + Ref.second G.u t y + Ref.second G.θ t y = 0
  space : ∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (X t) (G.τ t y) y
  time : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => X s y) (G.u t y) (Icc 0 T) t
  state : ∀ t ∈ Icc 0 T, ∀ y, G.state t y = U t (X t y)

theorem flowAux_ext_bound {T K : ℝ} (hT : 0 < T) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 T ×ˢ univ))
    (hl : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -K, f (t, y) = c) (hr : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ K, f (t, y) = c) :
    ∃ g : ℝ × ℝ → ℝ, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 g (t, y)) ∧ (∀ t ∈ Icc 0 T, ∀ y, g (t, y) = f (t, y)) ∧
      ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun z => g (t, z)) y| ≤ M ∧ Ref.second (fun t y => g (t, y)) t y ≤ M ∧
        (K < |y| → deriv (fun z => g (t, z)) y = 0 ∧ Ref.second (fun t y => g (t, y)) t y = 0) := by
  obtain ⟨g, hg, he, δ, hδ, hc⟩ := flowAux_extend hT hf
  obtain ⟨cl, hl⟩ := hl
  obtain ⟨cr, hr⟩ := hr
  exact ⟨g, hg, he, flowAux_c2_bound hδ hg
    ⟨cl, fun t ht y hy => hc y cl (fun s hs => hl s hs y hy.le) t ht⟩
    ⟨cr, fun t ht y hy => hc y cr (fun s hs => hr s hs y (le_of_lt hy)) t ht⟩⟩

theorem flowUnit_exists {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ (m B K : ℝ) (G : Ref) (X : ℝ → ℝ → ℝ), FlowUnit T m B K U G X := by
  have hT := hU.T_pos
  obtain ⟨X, hX0, ⟨K₀, hK₀, hfar⟩, hX⟩ := flowAux_inverse hU
  have hXs := flowAux_inverse_smooth hU hX
  obtain ⟨Sl, hSl⟩ := hU.left
  obtain ⟨Sr, hSr⟩ := hU.right
  have hl : ∀ t ∈ Icc 0 T, ∀ y ≤ -K₀, U t (X t y) = Sl := fun t ht y hy => hSl t ht _ ((hfar t ht y).2 hy)
  have hr : ∀ t ∈ Icc 0 T, ∀ y ≥ K₀, U t (X t y) = Sr := fun t ht y hy => hSr t ht _ ((hfar t ht y).1 hy)
  have hρpos : ∀ t ∈ Icc 0 T, ∀ y, 0 < (U t (X t y)).ρ⁻¹ := fun t ht y => inv_pos.2 (hU.pos t ht _).1
  have hθpos : ∀ t ∈ Icc 0 T, ∀ y, 0 < (U t (X t y)).θ := fun t ht y => (hU.pos t ht _).2
  -- the three functions in the mass coordinate
  have sτ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).ρ⁻¹) (Icc 0 T ×ˢ univ) :=
    (flowAux_pair_smooth hXs le_rfl hU.smooth_ρ).inv (fun q hq => (hU.pos q.1 hq.1 _).1.ne')
  have su : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).u) (Icc 0 T ×ˢ univ) :=
    flowAux_pair_smooth hXs le_rfl hU.smooth_u
  have sθ : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).θ) (Icc 0 T ×ˢ univ) :=
    flowAux_pair_smooth hXs le_rfl hU.smooth_θ
  have lτ : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -K₀, (U t (X t y)).ρ⁻¹ = c :=
    ⟨Sl.ρ⁻¹, fun t ht y hy => congrArg (fun S : State => S.ρ⁻¹) (hl t ht y hy)⟩
  have rτ : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ K₀, (U t (X t y)).ρ⁻¹ = c :=
    ⟨Sr.ρ⁻¹, fun t ht y hy => congrArg (fun S : State => S.ρ⁻¹) (hr t ht y hy)⟩
  have lu : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -K₀, (U t (X t y)).u = c :=
    ⟨Sl.u, fun t ht y hy => congrArg State.u (hl t ht y hy)⟩
  have ru : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ K₀, (U t (X t y)).u = c :=
    ⟨Sr.u, fun t ht y hy => congrArg State.u (hr t ht y hy)⟩
  have lθ : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≤ -K₀, (U t (X t y)).θ = c :=
    ⟨Sl.θ, fun t ht y hy => congrArg State.θ (hl t ht y hy)⟩
  have rθ : ∃ c, ∀ t ∈ Icc 0 T, ∀ y ≥ K₀, (U t (X t y)).θ = c :=
    ⟨Sr.θ, fun t ht y hy => congrArg State.θ (hr t ht y hy)⟩
  -- the box
  obtain ⟨m₁, hm₁, hm₁', hbm₁⟩ := flowAux_low sτ.continuousOn lτ rτ hρpos
  obtain ⟨m₂, hm₂, -, hbm₂⟩ := flowAux_low sθ.continuousOn lθ rθ hθpos
  obtain ⟨B₁, hB₁, hbB₁⟩ := flowAux_bdd sτ.continuousOn lτ rτ
  obtain ⟨B₂, hB₂, hbB₂⟩ := flowAux_bdd su.continuousOn lu ru
  obtain ⟨B₃, hB₃, hbB₃⟩ := flowAux_bdd sθ.continuousOn lθ rθ
  simp only at hbm₁ hbm₂ hbB₁ hbB₂ hbB₃
  -- the extensions
  obtain ⟨gτ, cτ, eτ, M₁, hM₁, bτ⟩ := flowAux_ext_bound hT sτ lτ rτ
  obtain ⟨gu, cu, eu, M₂, hM₂, bu⟩ := flowAux_ext_bound hT su lu ru
  obtain ⟨gθ, cθ, eθ, M₃, hM₃, bθ⟩ := flowAux_ext_bound hT sθ lθ rθ
  simp only at eτ eu eθ
  set G : Ref := ⟨fun t y => gτ (t, y), fun t y => gu (t, y), fun t y => gθ (t, y)⟩ with hG
  have hKle : K₀ ≤ K₀ + M₁ + M₂ + M₃ := by linarith
  have fu : ∀ t ∈ Icc 0 T, (fun z => gu (t, z)) = fun z => (U t (X t z)).u := fun t ht => funext fun z => eu t ht z
  have fp : ∀ t ∈ Icc 0 T, G.pres t = fun z => (U t (X t z)).θ / (U t (X t z)).ρ⁻¹ := fun t ht => funext fun z => by
    show gθ (t, z) / gτ (t, z) = _
    rw [eθ t ht z, eτ t ht z]
  have ha : ∀ t ∈ Icc 0 T, ∀ y a, HasDerivAt (fun y' => (U t (X t y')).u) a y → G.a t y = a := by
    intro t ht y a h
    show deriv (fun z => gu (t, z)) y = a
    rw [fu t ht]; exact h.deriv
  refine ⟨min m₁ m₂, max B₁ (max B₂ B₃), K₀ + M₁ + M₂ + M₃, G, X, ?_⟩
  constructor
  · exact hT
  · exact lt_min hm₁ hm₂
  · exact (min_le_left _ _).trans hm₁'
  · exact hB₁.le.trans (le_max_left _ _)
  · linarith
  · exact hX0
  · exact fun t ht y => cτ t ht y
  · exact fun t ht y => cu t ht y
  · exact fun t ht y => cθ t ht y
  · intro t ht y
    show _ ≤ gτ (t, y) ∧ gτ (t, y) ≤ _
    rw [eτ t ht y]
    exact ⟨(min_le_left _ _).trans (hbm₁ t ht y), ((le_abs_self _).trans (hbB₁ t ht y)).trans (le_max_left _ _)⟩
  · intro t ht y
    show |gu (t, y)| ≤ _
    rw [eu t ht y]
    exact (hbB₂ t ht y).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro t ht y
    show _ ≤ gθ (t, y) ∧ gθ (t, y) ≤ _
    rw [eθ t ht y]
    exact ⟨(min_le_right _ _).trans (hbm₂ t ht y),
      ((le_abs_self _).trans (hbB₃ t ht y)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · intro t ht y
    obtain ⟨a, b, h1, h2, -, -, -⟩ := flowAux_lagrange hU hX (y := y) ht
    rw [ha t ht y a h1]
    exact flowAux_time_deriv (f := fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).ρ⁻¹) hT ht (cτ t ht y) (fun s hs => eτ s hs y) h2
  · intro t ht y
    obtain ⟨a, b, h1, -, h3, -, -⟩ := flowAux_lagrange hU hX (y := y) ht
    rw [ha t ht y a h1, fp t ht]
    exact flowAux_time_deriv (f := fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).θ) hT ht (cθ t ht y) (fun s hs => eθ s hs y) h3
  · intro t ht y
    obtain ⟨a, b, -, -, -, h4, h5⟩ := flowAux_lagrange hU hX (y := y) ht
    have h6 := flowAux_time_deriv (f := fun q : ℝ × ℝ => (U q.1 (X q.1 q.2)).u) hT ht (cu t ht y) (fun s hs => eu s hs y) h4
    show deriv (fun s => gu (s, y)) t + deriv (G.pres t) y = 0
    rw [h6, fp t ht, h5.deriv]
    ring
  · intro t ht y
    have h1 := (bτ t ht y).1
    have h2 := (bu t ht y).1
    have h3 := (bθ t ht y).1
    show |deriv (fun z => gu (t, z)) y| + |deriv (fun z => gτ (t, z)) y| + |deriv (fun z => gθ (t, z)) y| ≤ _
    linarith
  · intro t ht y
    have h1 := (bτ t ht y).2.1
    have h2 := (bu t ht y).2.1
    have h3 := (bθ t ht y).2.1
    show Ref.second (fun t y => gτ (t, y)) t y + Ref.second (fun t y => gu (t, y)) t y +
      Ref.second (fun t y => gθ (t, y)) t y ≤ _
    linarith
  · intro t ht y hy
    have h1 := ((bτ t ht y).2.2 (hKle.trans_lt hy)).1
    have h2 := ((bu t ht y).2.2 (hKle.trans_lt hy)).1
    have h3 := ((bθ t ht y).2.2 (hKle.trans_lt hy)).1
    show |deriv (fun z => gu (t, z)) y| + |deriv (fun z => gτ (t, z)) y| + |deriv (fun z => gθ (t, z)) y| = 0
    rw [h1, h2, h3]; simp
  · intro t ht y hy
    have h1 := ((bτ t ht y).2.2 (hKle.trans_lt hy)).2
    have h2 := ((bu t ht y).2.2 (hKle.trans_lt hy)).2
    have h3 := ((bθ t ht y).2.2 (hKle.trans_lt hy)).2
    show Ref.second (fun t y => gτ (t, y)) t y + Ref.second (fun t y => gu (t, y)) t y +
      Ref.second (fun t y => gθ (t, y)) t y = 0
    rw [h1, h2, h3]; simp
  · intro t ht y
    have h1 := (flowAux_partials ht (hX t ht y)).2
    refine h1.congr_deriv ?_
    show _ = gτ (t, y)
    rw [eτ t ht y]; simp
  · intro t ht y
    have h1 := (flowAux_partials ht (hX t ht y)).1
    refine h1.congr_deriv ?_
    show _ = gu (t, y)
    rw [eu t ht y]; simp
  · intro t ht y
    show State.mk (gτ (t, y))⁻¹ (gu (t, y)) (gθ (t, y)) = _
    rw [eτ t ht y, eu t ht y, eθ t ht y, inv_inv]

end GasFollowsEuler
