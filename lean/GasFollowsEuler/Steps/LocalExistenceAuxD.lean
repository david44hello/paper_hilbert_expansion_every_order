-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistenceAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# Existence of approximate solutions
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The right side of the approximate equation. -/
noncomputable def srcF (k h : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := gainF h s z - k s z * nuF h s z

lemma srcF_meas {k h : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => srcF k h q.1 q.2) := by
  unfold srcF
  exact (gainF_meas hh).sub (hk.mul (nuF_meas hh))

/-- `k` solves the equation with the frozen field `h`, and `h` is close to `k`. -/
structure IsApprox (p B τ δ σ : ℝ) (f₀ : Phase → ℝ) (k h : ℝ → Phase → ℝ) : Prop where
  k_field : Field p B τ k
  h_field : Field p B τ h
  init : ∀ z, k 0 z = f₀ z
  close : ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ z : Phase ∂volume, |k t z - h t z| ≤ δ * ang z.2 ^ (-σ)
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) τ,
    IntervalIntegrable (fun s => srcF k h s (tr s z)) volume 0 t ∧
      k t (tr t z) = f₀ z + ∫ s in (0 : ℝ)..t, srcF k h s (tr s z)

/-- The delay by `ε` along the free paths. -/
noncomputable def del (ε : ℝ) (f₀ : Phase → ℝ) (k : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if ε ≤ t then k (t - ε) (tr (-ε) z) else f₀ (tr (-t) z)

/-- The successive approximations. -/
noncomputable def itr (ε : ℝ) (f₀ : Phase → ℝ) : ℕ → ℝ → Phase → ℝ
  | 0 => fun t z => f₀ (tr (-t) z)
  | n + 1 => eul f₀ (del ε f₀ (itr ε f₀ n))

lemma itr_succ (ε : ℝ) (f₀ : Phase → ℝ) (n : ℕ) : itr ε f₀ (n + 1) = eul f₀ (del ε f₀ (itr ε f₀ n)) := rfl

lemma itr_causal (ε : ℝ) (f₀ : Phase → ℝ) (n : ℕ) : ∀ t ≤ (n : ℝ) * ε, itr ε f₀ (n + 1) t = itr ε f₀ n t := by
  induction n with
  | zero =>
    intro t ht
    rw [Nat.cast_zero, zero_mul] at ht
    ext z
    rw [itr_succ]
    simp only [eul, lag_of_nonpos ht, itr]
  | succ n ih =>
    intro t ht
    rw [Nat.cast_succ] at ht
    ext z
    rw [itr_succ, itr_succ]
    simp only [eul]
    refine lag_congr (fun s hs => ?_) _
    ext y
    simp only [del]
    split_ifs with h
    · exact congrFun (ih (s - ε) (by linarith)) _
    · rfl

section fields

variable {p B P τ η C c ε : ℝ} {f₀ : Phase → ℝ}

lemma free_field (hf₀ : Measurable f₀) (hf₀n : ∀ z, 0 ≤ f₀ z) (hB : 0 ≤ B)
    (hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ B) : Field p B τ (fun t z => f₀ (tr (-t) z)) := by
  have _ := hB
  refine ⟨?_, fun t z => hf₀n _, fun t _ => norm_of_ae ?_⟩
  · have h1 := hf₀.comp (tr_meas2.comp (measurable_fst.neg.prodMk measurable_snd :
      Measurable fun q : ℝ × Phase => (-q.1, q.2)))
    exact h1
  · filter_upwards [tr_ae (-t) hb] with z hz
    rw [abs_of_nonneg (hf₀n _)]
    exact hz

lemma Field.del (hf₀ : Measurable f₀) (hf₀n : ∀ z, 0 ≤ f₀ z) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ B) {k : ℝ → Phase → ℝ} (hk : Field p B τ k) :
    Field p B τ (del ε f₀ k) := by
  have hfree := free_field (τ := τ) hf₀ hf₀n hB hb
  refine ⟨?_, fun t z => ?_, fun t ht => ?_⟩
  · have h1 : Measurable (fun q : ℝ × Phase => (q.1 - ε, tr (-ε) q.2)) :=
      (measurable_fst.sub_const ε).prodMk ((tr_meas (-ε)).comp measurable_snd)
    have h2 := hk.meas.comp h1
    have h3 : MeasurableSet {q : ℝ × Phase | ε ≤ q.1} := measurableSet_le measurable_const measurable_fst
    exact Measurable.ite h3 h2 hfree.meas
  · unfold LocalAux.del
    split_ifs
    · exact hk.nonneg _ _
    · exact hf₀n _
  · by_cases h : ε ≤ t
    · have h1 : LocalAux.del ε f₀ k t = fun z => k (t - ε) (tr (-ε) z) := by
        ext z; simp only [LocalAux.del, ite_eq_left h]
      rw [h1]
      apply norm_of_ae
      have h2 := ae_of_norm hB (hk.bound (t - ε) ⟨by linarith, by linarith [ht.2]⟩)
      exact tr_ae (-ε) h2
    · have h1 : LocalAux.del ε f₀ k t = fun z => f₀ (tr (-t) z) := by
        ext z; simp only [LocalAux.del, ite_eq_right h]
      rw [h1]
      exact hfree.bound t ht

lemma Field.eul (hc : Consts p η C c) (hf₀ : Measurable f₀) (hf₀n : ∀ z, 0 ≤ f₀ z) (hB : 0 ≤ B)
    (hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ (1 - η) * B) (hτ : C * B ^ 2 * τ ≤ η * B)
    {h : ℝ → Phase → ℝ} (hh : Field p B τ h) : Field p B τ (eul f₀ h) := by
  refine ⟨eul_meas hf₀ hh.meas, fun t z => lag_nonneg hf₀n hh.nonneg _ _, fun t ht => norm_of_ae ?_⟩
  have h1 : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * lag f₀ h t z ≤ B := by
    filter_upwards [hh.pathOK hc hB, hb] with z hz1 hz2
    exact lag_le hc hB hh.meas hh.nonneg hz1 hz2 hτ ht
  filter_upwards [tr_ae (-t) h1] with z hz
  simp only [LocalAux.eul]
  rw [abs_of_nonneg (lag_nonneg hf₀n hh.nonneg _ _)]
  exact hz

lemma itr_field (hc : Consts p η C c) (hf₀ : Measurable f₀) (hf₀n : ∀ z, 0 ≤ f₀ z) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ (1 - η) * B) (hτ : C * B ^ 2 * τ ≤ η * B) (n : ℕ) :
    Field p B τ (itr ε f₀ n) := by
  have hb' : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ B := by
    filter_upwards [hb] with z hz
    nlinarith [hc.η_pos]
  induction n with
  | zero => exact free_field hf₀ hf₀n hB hb'
  | succ n ih => exact (Field.del hf₀ hf₀n hB hε hb' ih).eul hc hf₀ hf₀n hB hb hτ

lemma interpolate {d ε θ a C₁ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (h1 : d ≤ ε * (C₁ * a ^ (1 - p))) (h2 : d ≤ 2 * B * a ^ (-p)) :
    d ≤ (C₁ + 2 * B) * ε ^ θ * a ^ (-(p - θ)) := by
  have ha0 : 0 < a := by linarith
  have hx : 0 < ε * a := mul_pos hε ha0
  have hap : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha0 _
  have he : ε ^ θ * a ^ (-(p - θ)) = (ε * a) ^ θ * a ^ (-p) := by
    rw [Real.mul_rpow hε.le ha0.le, mul_assoc, ← Real.rpow_add ha0]; congr 2; ring
  have hxθ : 0 < (ε * a) ^ θ := Real.rpow_pos_of_pos hx θ
  rw [mul_assoc, he]
  by_cases hle : ε * a ≤ 1
  · have h3 : ε * a ≤ (ε * a) ^ θ := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hle hθ1
      rwa [Real.rpow_one] at this
    have h4 : ε * (C₁ * a ^ (1 - p)) = C₁ * ((ε * a) * a ^ (-p)) := by
      rw [show (1 - p : ℝ) = 1 + -p by ring, Real.rpow_add ha0, Real.rpow_one]; ring
    have h5 : C₁ * ((ε * a) * a ^ (-p)) ≤ C₁ * ((ε * a) ^ θ * a ^ (-p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hap.le) hC₁
    have h6 : 0 ≤ 2 * B * ((ε * a) ^ θ * a ^ (-p)) := by positivity
    linarith
  · have h3 : 1 ≤ (ε * a) ^ θ := Real.one_le_rpow (not_le.mp hle).le hθ.le
    have h4 : a ^ (-p) ≤ (ε * a) ^ θ * a ^ (-p) := le_mul_of_one_le_left hap.le h3
    have h5 : 2 * B * a ^ (-p) ≤ 2 * B * ((ε * a) ^ θ * a ^ (-p)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 ≤ C₁ * ((ε * a) ^ θ * a ^ (-p)) := by positivity
    linarith

end fields

/-- **Approximate solutions** exist on a time interval of a fixed length. -/
theorem exists_approx {p : ℝ} (hp : 6 < p) :
    ∃ C₄ ≥ (1 : ℝ), ∃ σ : ℝ, 6 < σ ∧ σ ≤ p ∧ ∀ P ≥ (1 : ℝ), ∃ τ > (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ →
      (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P → ∀ δ > (0 : ℝ),
        ∃ k h : ℝ → Phase → ℝ, IsApprox p (C₄ * P) τ δ σ f₀ k h := by
  obtain ⟨η, C, c, hc⟩ := exists_consts hp
  have hη1 : 0 < 1 - η := by linarith [hc.η_lt]
  have hη0 := hc.η_pos
  have hC0 : 0 < C := by linarith [hc.one_le_C]
  have hc0 : 0 < c := by linarith [hc.one_le_c]
  let θ := min 1 ((p - 6) / 2)
  have hθ : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : θ ≤ (p - 6) / 2 := min_le_right _ _
  refine ⟨1 / (1 - η), ?_, p - θ, by linarith, by linarith, ?_⟩
  · rw [ge_iff_le, le_div_iff₀ hη1]; linarith
  intro P hP
  have hP0 : 0 < P := by linarith
  let B := 1 / (1 - η) * P
  have hB0 : 0 < B := by positivity
  have hBP : (1 - η) * B = P := by simp only [B]; field_simp
  let τ := η / (C * B)
  have hτ0 : 0 < τ := by positivity
  have hτ : C * B ^ 2 * τ ≤ η * B := by
    have : C * B ^ 2 * τ = η * B := by simp only [τ]; field_simp
    exact this.le
  refine ⟨τ, hτ0, ?_⟩
  intro f₀ hf₀ hf₀n hf₀b δ hδ
  have hb : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ (1 - η) * B := by
    filter_upwards [ae_of_norm hP0.le hf₀b] with z hz
    rw [abs_of_nonneg (hf₀n z)] at hz
    rw [hBP]; exact hz
  have hb' : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f₀ z ≤ B := by
    filter_upwards [hb] with z hz
    nlinarith
  let C₁ := (2 * c + C) * B ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  let C₂ := C₁ + 2 * B
  have hC₂ : 0 < C₂ := by positivity
  let ε := (δ / C₂) ^ (1 / θ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεθ : C₂ * ε ^ θ = δ := by
    simp only [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one]
    field_simp
  obtain ⟨n, hn⟩ := exists_nat_ge (τ / ε)
  have hn' : τ ≤ n * ε := by rwa [div_le_iff₀ hε] at hn
  let h := del ε f₀ (itr ε f₀ n)
  let k := eul f₀ h
  have hkn : ∀ t ≤ τ, k t = itr ε f₀ n t := fun t ht => itr_causal ε f₀ n t (ht.trans hn')
  have hhF : Field p B τ h := Field.del hf₀ hf₀n hB0.le hε.le hb' (itr_field hc hf₀ hf₀n hB0.le hε.le hb hτ n)
  have hkF : Field p B τ k := hhF.eul hc hf₀ hf₀n hB0.le hb hτ
  have hkl : ∀ t z, k t (tr t z) = lag f₀ h t z := fun t z => by
    simp only [k, eul]
    rw [tr_tr, neg_add_cancel, tr_zero]
  refine ⟨k, h, hkF, hhF, fun z => ?_, fun t ht => ?_, ?_⟩
  · simp only [k, eul, neg_zero, tr_zero]
    exact lag_of_nonpos le_rfl z
  · have h1 : ∀ᵐ z : Phase ∂volume, PathOK p B τ C c η h z ∧ ang z.2 ^ p * f₀ z ≤ (1 - η) * B :=
      (hhF.pathOK hc hB0.le).and hb
    filter_upwards [tr_ae (-t) h1, ae_of_norm hB0.le (hkF.bound t ht), ae_of_norm hB0.le (hhF.bound t ht)]
      with z hz hzk hzh
    obtain ⟨hz1, hz2⟩ := hz
    have ha := ang_pos z.2
    have hE : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos ha p
    let s := max (t - ε) 0
    have hs0 : 0 ≤ s := le_max_right _ _
    have hst : s ≤ t := max_le (by linarith) ht.1
    have hts : t - s ≤ ε := by linarith [le_max_left (t - ε) 0]
    have hhs : h t z = lag f₀ h s (tr (-t) z) := by
      by_cases hcase : ε ≤ t
      · have hs : s = t - ε := max_eq_left (by linarith)
        have h2 : h t z = itr ε f₀ n (t - ε) (tr (-ε) z) := by simp only [h, del, ite_eq_left hcase]
        rw [h2, ← hkn (t - ε) (by linarith [ht.2]), hs]
        simp only [k, eul]
        rw [tr_tr]
        congr 2; ring
      · have hs : s = 0 := max_eq_right (by linarith)
        have h2 : h t z = f₀ (tr (-t) z) := by simp only [h, del, ite_eq_right hcase]
        rw [h2, hs, lag_of_nonpos le_rfl]
    have hlip := lag_lip hc hB0.le hhF.meas hhF.nonneg hz1 hf₀n hz2 hτ hs0 hst ht.2
    have hd1 : |k t z - h t z| ≤ ε * (C₁ * ang z.2 ^ (1 - p)) := by
      rw [hhs]
      refine hlip.trans ?_
      exact mul_le_mul_of_nonneg_right hts (mul_nonneg hC₁ (Real.rpow_nonneg ha.le _))
    have hd2 : |k t z - h t z| ≤ 2 * B * ang z.2 ^ (-p) := by
      have h3 : |k t z - h t z| ≤ |k t z| + |h t z| := abs_sub _ _
      rw [Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ hE]
      nlinarith
    have h4 := interpolate hε hθ hθ1 (one_le_ang z.2) hC₁ hB0.le hd1 hd2
    rw [show (C₁ + 2 * B) * ε ^ θ = δ from hεθ] at h4
    exact h4
  · filter_upwards [hhF.pathOK hc hB0.le] with z hz t ht
    obtain ⟨h1, h2⟩ := lag_eq (f₀ := f₀) hc hB0.le hhF.meas hhF.nonneg hz ht
    have h3 : (fun s => srcF k h s (tr s z)) =
        fun s => gainF h s (tr s z) - nuF h s (tr s z) * lag f₀ h s z := by
      ext s; simp only [srcF, hkl]; ring
    rw [h3, hkl]
    exact ⟨(hz.gain_ii hc hB0.le hhF.meas hhF.nonneg ht).sub h1, h2⟩

end GasFollowsEuler.LocalAux
