-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

@[expose] public section

/-!
# Sums of travelling waves

If a sum of functions `g_i(x - t α_i)` with different speeds `α_i` is zero in a time interval, and if each `g_i` vanishes at
infinity, in the sense that `{|g_i| > ε}` has finite measure for each `ε > 0`, then all `g_i` are zero.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter

open scoped ENNReal Topology

/-- A function that vanishes at infinity. -/
def Vanish (g : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), volume {y : ℝ | ε < |g y|} < ⊤

lemma ae_add_right {P : ℝ → Prop} (h : ∀ᵐ y : ℝ ∂volume, P y) (c : ℝ) : ∀ᵐ y : ℝ ∂volume, P (y + c) :=
  (measurePreserving_add_right (volume : Measure ℝ) c).quasiMeasurePreserving.ae h

private lemma vanish_shift_pos {g : ℝ → ℝ} (hg : Measurable g) (hv : Vanish g) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ y : ℝ ∂volume, g (y + c) = g y) : ∀ᵐ y : ℝ ∂volume, g y = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ y : ℝ ∂volume, g (y + n * c) = g y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih, ae_add_right h (n * c)] with y h1 h2
      rw [← h1, ← h2]
      congr 1
      push_cast; ring
  have hS : ∀ ε > (0 : ℝ), ∀ M : ℕ, volume ({y : ℝ | ε < |g y|} ∩ Icc (-(M : ℝ)) M) = 0 := by
    intro ε hε M
    let S : Set ℝ := {y : ℝ | ε < |g y|}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
    -- the measure of the part of `S` far to the right
    have hfar : Tendsto (fun n : ℕ => volume (S ∩ Ici ((n : ℝ) * c - M))) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (μ := (volume : Measure ℝ)) (s := fun n : ℕ => S ∩ Ici ((n : ℝ) * c - M))
        (fun n => (hSm.inter measurableSet_Ici).nullMeasurableSet)
        (fun n m hnm => inter_subset_inter_right _ (Ici_subset_Ici.mpr (by
          have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
          nlinarith)))
        ⟨0, ((measure_mono inter_subset_left).trans_lt (hv ε hε)).ne⟩
      have h2 : ⋂ n : ℕ, S ∩ Ici ((n : ℝ) * c - M) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_iInter] at hy
        obtain ⟨n, hn⟩ := exists_nat_gt ((y + M) / c)
        have h3 := (hy n).2
        rw [div_lt_iff₀ hc] at hn
        simp only [mem_Ici] at h3
        linarith
      rw [h2, measure_empty] at h1
      exact h1
    have hle : ∀ n : ℕ, volume (S ∩ Icc (-(M : ℝ)) M) ≤ volume (S ∩ Ici ((n : ℝ) * c - M)) := by
      intro n
      have h1 := (measurePreserving_add_right (volume : Measure ℝ) (n * c)).measure_preimage
        (hSm.inter measurableSet_Ici : MeasurableSet (S ∩ Ici ((n : ℝ) * c - M))).nullMeasurableSet
      rw [← h1]
      refine measure_mono_ae ?_
      filter_upwards [hn n] with y hy hyS
      refine ⟨?_, ?_⟩
      · change ε < |g (y + n * c)|
        rw [hy]; exact hyS.1
      · change (n : ℝ) * c - M ≤ y + n * c
        linarith [hyS.2.1]
    exact le_antisymm (ge_of_tendsto' hfar hle) bot_le
  have h0 : volume {y : ℝ | g y ≠ 0} = 0 := by
    have hsub : {y : ℝ | g y ≠ 0} ⊆ ⋃ k : ℕ, ⋃ M : ℕ, ({y : ℝ | (1 / ((k : ℝ) + 1)) < |g y|} ∩ Icc (-(M : ℝ)) M) := by
      intro y hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hy)
      obtain ⟨M, hM⟩ := exists_nat_ge |y|
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨M, hk, abs_le.mp hM⟩⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]
    intro k
    rw [measure_iUnion_null_iff]
    exact fun M => hS _ (by positivity) M
  exact ae_iff.mpr h0

/-- A periodic function that vanishes at infinity is zero. -/
lemma vanish_shift {g : ℝ → ℝ} (hg : Measurable g) (hv : Vanish g) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᵐ y : ℝ ∂volume, g (y + c) = g y) : ∀ᵐ y : ℝ ∂volume, g y = 0 := by
  rcases lt_or_gt_of_ne hc with h1 | h1
  · refine vanish_shift_pos hg hv (neg_pos.mpr h1) ?_
    filter_upwards [ae_add_right h (-c)] with y hy
    rw [← hy]; congr 1; ring
  · exact vanish_shift_pos hg hv h1 h

lemma vanish_diff {g : ℝ → ℝ} (hg : Measurable g) (hv : Vanish g) (c : ℝ) : Vanish (fun y => g (y + c) - g y) := by
  intro ε hε
  have hSm : MeasurableSet {y : ℝ | ε / 2 < |g y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have h1 : volume ((fun y : ℝ => y + c) ⁻¹' {y : ℝ | ε / 2 < |g y|}) < ⊤ := by
    rw [(measurePreserving_add_right (volume : Measure ℝ) c).measure_preimage hSm.nullMeasurableSet]
    exact hv _ (by positivity)
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_)
    (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨h1, hv (ε / 2) (by positivity)⟩))
  simp only [mem_setOf_eq] at hy
  by_cases h : ε / 2 < |g y|
  · exact Or.inr h
  · refine Or.inl ?_
    change ε / 2 < |g (y + c)|
    have := abs_sub (g (y + c)) (g y)
    linarith [not_lt.mp h]

/-- **Independence of travelling waves.** -/
theorem waves_zero : ∀ (n : ℕ) (τ₀ τ₁ : ℝ), τ₀ < τ₁ → ∀ (α : Fin n → ℝ), Function.Injective α → ∀ g : Fin n → ℝ → ℝ,
    (∀ i, Measurable (g i)) → (∀ i, Vanish (g i)) →
    (∀ᵐ t : ℝ ∂volume, t ∈ Ioo τ₀ τ₁ → ∀ᵐ x : ℝ ∂volume, ∑ i, g i (x - t * α i) = 0) →
      ∀ i, ∀ᵐ y : ℝ ∂volume, g i y = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ i; exact i.elim0
  | succ n ih =>
    intro τ₀ τ₁ hτ α hα g hg hv hsum
    let l : ℝ := α (Fin.last n)
    let h : ℝ := (τ₁ - τ₀) / 2
    have hh : 0 < h := by unfold h; linarith
    -- the first waves are periodic
    have hfirst : ∀ i : Fin n, ∀ᵐ y : ℝ ∂volume, g i.castSucc y = 0 := by
      have h1 := ih τ₀ (τ₁ - h) (by unfold h; linarith) (fun i => α i.castSucc)
        (fun i j hij => Fin.castSucc_injective n (hα hij))
        (fun i y => g i.castSucc (y + h * (l - α i.castSucc)) - g i.castSucc y)
        (fun i => ((hg _).comp (measurable_id.add_const _)).sub (hg _))
        (fun i => vanish_diff (hg _) (hv _) _) ?_
      · intro i
        have hne : h * (l - α i.castSucc) ≠ 0 := by
          refine mul_ne_zero hh.ne' (sub_ne_zero.mpr fun heq => ?_)
          exact (Fin.castSucc_lt_last i).ne' (hα heq)
        refine vanish_shift (hg _) (hv _) hne ?_
        filter_upwards [h1 i] with y hy
        linarith
      · filter_upwards [hsum, ae_add_right hsum h] with t ht hth htI
        have h2 := ht ⟨htI.1, by linarith [htI.2]⟩
        have h3 := hth ⟨by linarith [htI.1], by linarith [htI.2]⟩
        filter_upwards [h2, ae_add_right h3 (h * l)] with x hx hxh
        rw [Fin.sum_univ_castSucc] at hx hxh
        have h4 : g (Fin.last n) (x + h * l - (t + h) * α (Fin.last n)) = g (Fin.last n) (x - t * α (Fin.last n)) := by
          congr 1; change x + h * l - (t + h) * l = x - t * l; ring
        rw [h4] at hxh
        rw [Finset.sum_sub_distrib]
        have h5 : ∑ i : Fin n, g i.castSucc (x - t * α i.castSucc + h * (l - α i.castSucc)) =
            ∑ i : Fin n, g i.castSucc (x + h * l - (t + h) * α i.castSucc) :=
          Finset.sum_congr rfl fun i _ => by congr 1; ring
        rw [h5]
        linarith
    intro i
    refine Fin.lastCases ?_ hfirst i
    -- the last wave
    have hpos : (volume : Measure ℝ) (Ioo τ₀ τ₁) ≠ 0 := by
      rw [Real.volume_Ioo]; simpa using hτ
    obtain ⟨t, htI, ht⟩ : ∃ t ∈ Ioo τ₀ τ₁, ∀ᵐ x : ℝ ∂volume, ∑ i, g i (x - t * α i) = 0 := by
      have h1 : ∃ᶠ t in ae (volume : Measure ℝ), t ∈ Ioo τ₀ τ₁ := frequently_ae_mem_iff.mpr hpos
      obtain ⟨t, h2, h3⟩ := (h1.and_eventually hsum).exists
      exact ⟨t, h2, h3 h2⟩
    have h2 : ∀ᵐ x : ℝ ∂volume, g (Fin.last n) (x - t * l) = 0 := by
      have h3 : ∀ᵐ x : ℝ ∂volume, ∀ i : Fin n, g i.castSucc (x + -(t * α i.castSucc)) = 0 :=
        ae_all_iff.mpr fun i => ae_add_right (hfirst i) _
      filter_upwards [ht, h3] with x hx hx3
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add] at hx
      · exact hx
      · intro i _
        rw [sub_eq_add_neg]; exact hx3 i
    filter_upwards [ae_add_right h2 (t * l)] with y hy
    rwa [add_sub_cancel_right] at hy

end GasFollowsEuler.GoodTimesAux
