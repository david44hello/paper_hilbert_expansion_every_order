-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Loss

public import GasFollowsEuler.Steps.Growth

public import GasFollowsEuler.Steps.Contraction

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Ring

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma norm_initial {p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    phaseNorm p (f t₀) = phaseNorm p f₀ := by
  unfold phaseNorm
  apply essSup_congr_ae
  filter_upwards [hf.init] with z hz
  simp only [hz]

private lemma norm_growth_iterate {U : ℝ → ℝ≥0∞} {t₀ T d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hg : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + d →
      U t ≤ ENNReal.ofReal C * U s) (N : ℕ) :
    ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + (N : ℝ) * d →
      U t ≤ ENNReal.ofReal (C ^ N) * U s := by
  induction N with
  | zero =>
    intro s t _ hst _ h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    rw [le_antisymm h hst, pow_zero, ENNReal.ofReal_one, one_mul]
  | succ N ih =>
    intro s t hs hst ht h
    rw [Nat.cast_succ] at h
    let r := max s (t - d)
    have hsr : s ≤ r := le_max_left _ _
    have hrt : r ≤ t := max_le hst (sub_le_self _ hd.le)
    have htr : t ≤ r + d := by
      have hr : t - d ≤ r := le_max_right _ _
      linarith only [hr]
    have hnr : r ≤ s + (N : ℝ) * d := by
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
      · linarith only [h]
    calc
      U t ≤ ENNReal.ofReal C * U r :=
        hg r t (hs.trans hsr) hrt ht htr
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ N) * U s) :=
        mul_le_mul_of_nonneg_left (ih s r hs hsr (hrt.trans ht) hnr) bot_le
      _ = ENNReal.ofReal (C ^ (N + 1)) * U s := by
        rw [pow_succ', ENNReal.ofReal_mul hC, mul_assoc]

private lemma norm_window_sup (U : ℝ → ℝ≥0∞) (D : Set ℝ) (W : ℝ)
    (hW : ∀ t ∈ D, U t ≤ ENNReal.ofReal W) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ t ∈ D, U t ≤ ENNReal.ofReal a) ∧
      ∀ A : ℝ, 0 ≤ A → (∀ t ∈ D, U t ≤ ENNReal.ofReal A) → a ≤ A := by
  let E : Set ℝ := {y | y = 0 ∨ ∃ t ∈ D, (U t).toReal = y}
  have hzero : (0 : ℝ) ∈ E := Or.inl rfl
  have hub : ∀ A : ℝ, (∀ t ∈ D, U t ≤ ENNReal.ofReal A) →
      ∀ y ∈ E, y ≤ (ENNReal.ofReal A).toReal := by
    intro A hA y hy
    change y = 0 ∨ ∃ t ∈ D, (U t).toReal = y at hy
    rcases hy with rfl | ⟨t, ht, rfl⟩
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA t ht)
  have hb : BddAbove E := ⟨(ENNReal.ofReal W).toReal, fun _ hy => hub W hW _ hy⟩
  refine ⟨sSup E, le_csSup hb hzero, ?_, ?_⟩
  · intro t ht
    have hfin : U t ≠ ⊤ :=
      (lt_of_le_of_lt (hW t ht) ENNReal.ofReal_lt_top).ne
    have hmem : (U t).toReal ∈ E := Or.inr ⟨t, ht, rfl⟩
    calc
      U t = ENNReal.ofReal (U t).toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (sSup E) := ENNReal.ofReal_le_ofReal (le_csSup hb hmem)
  · intro A hA h
    calc
      sSup E ≤ (ENNReal.ofReal A).toReal := csSup_le ⟨0, hzero⟩ (hub A h)
      _ = A := ENNReal.toReal_ofReal hA

private lemma norm_window_cover {t₀ t L : ℝ} (hL : 0 < L) (ht : t₀ ≤ t) :
    ∃ k : ℕ, t₀ + k * L ≤ t ∧ t ≤ t₀ + k * L + L := by
  let k := ⌊(t - t₀) / L⌋₊
  have h₁ : (k : ℝ) * L ≤ t - t₀ :=
    (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hL.le))
  have h₂ : t - t₀ < ((k : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  exact ⟨k, by linarith only [h₁], by linarith only [h₂]⟩

private lemma norm_constant_bound {θ C₂ Γ P : ℝ} {b n : ℕ}
    (hΓ : 1 ≤ Γ) (hCΓ : C₂ / (1 - θ) ≤ Γ) (hP : 1 ≤ P) (hb : b ≤ n) :
    Γ ^ (1 + b) * max P (C₂ / (1 - θ)) ≤ Γ ^ (n + 2) * (P + 1) := by
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hpow : Γ ^ (1 + b) ≤ Γ ^ (n + 1) :=
    pow_le_pow_right₀ hΓ (by omega)
  have hmax : max P (C₂ / (1 - θ)) ≤ Γ * (P + 1) := by
    apply max_le
    · have h : 0 ≤ P + 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hΓ h]
    · have h : 1 ≤ P + 1 := by linarith
      linarith only [hCΓ, mul_le_mul_of_nonneg_left h hΓ0]
  calc
    Γ ^ (1 + b) * max P (C₂ / (1 - θ)) ≤ Γ ^ (n + 1) * (Γ * (P + 1)) :=
      mul_le_mul hpow hmax (hP0.trans (le_max_left _ _)) (pow_nonneg hΓ0 _)
    _ = Γ ^ (n + 2) * (P + 1) := by
      rw [← mul_assoc, ← pow_succ]

set_option maxHeartbeats 800000 in
private lemma norm_on_windows (U : ℝ → ℝ≥0∞) (t₀ T L θ C₂ Γ P : ℝ)
    (n : ℕ) (J : Finset ℕ) (hJ : J.card ≤ n)
    (hL : 0 < L) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hC₂ : 0 ≤ C₂)
    (hΓ : 1 ≤ Γ) (hCΓ : C₂ / (1 - θ) ≤ Γ) (hP : 1 ≤ P)
    (hbounded : ∃ W : ℝ, ∀ t ∈ Icc t₀ T, U t ≤ ENNReal.ofReal W)
    (hinit : U t₀ ≤ ENNReal.ofReal P)
    (hg : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + L →
      ∀ A : ℝ, U s ≤ ENNReal.ofReal A → U t ≤ ENNReal.ofReal (Γ * A))
    (hc : ∀ k : ℕ, k ∉ J → ∀ t : ℝ,
      t₀ + k * L + L ≤ t → t ≤ t₀ + k * L + L + L → t ≤ T →
      ∀ A : ℝ, 0 ≤ A → (∀ s ∈ Icc (t - L) t, U s ≤ ENNReal.ofReal A) →
        U t ≤ ENNReal.ofReal (θ * A + C₂)) :
    ∀ t ∈ Icc t₀ T, U t ≤ ENNReal.ofReal (Γ ^ (n + 2) * (P + 1)) := by
  obtain ⟨W, hW⟩ := hbounded
  let x : ℕ → ℝ := fun k => t₀ + (k : ℝ) * L
  let I : ℕ → Set ℝ := fun k => {t | x k ≤ t ∧ t ≤ x k + L ∧ t ≤ T}
  have hx₀ : x 0 = t₀ := by simp [x]
  have hx (k : ℕ) : t₀ ≤ x k :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  have hxs (k : ℕ) : x (k + 1) = x k + L := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hw (k : ℕ) := norm_window_sup U (I k) W (by
    intro t ht
    change x k ≤ t ∧ t ≤ x k + L ∧ t ≤ T at ht
    exact hW t ⟨(hx k).trans ht.1, ht.2.2⟩)
  let a : ℕ → ℝ := fun k => (hw k).choose
  have hann (k : ℕ) : 0 ≤ a k := (hw k).choose_spec.1
  have hau (k : ℕ) : ∀ t ∈ I k, U t ≤ ENNReal.ofReal (a k) :=
    (hw k).choose_spec.2.1
  have hal (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
      (h : ∀ t ∈ I k, U t ≤ ENNReal.ofReal A) : a k ≤ A :=
    (hw k).choose_spec.2.2 A hA h
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hstart : a 0 ≤ Γ * P := by
    refine hal 0 _ (mul_nonneg hΓ0 hP0) ?_
    intro t ht
    change x 0 ≤ t ∧ t ≤ x 0 + L ∧ t ≤ T at ht
    rw [hx₀] at ht
    exact hg t₀ t le_rfl ht.1 ht.2.2 ht.2.1 P hinit
  have hgrow (k : ℕ) : a (k + 1) ≤ Γ * a k := by
    refine hal (k + 1) _ (mul_nonneg hΓ0 (hann k)) ?_
    intro t ht
    change x (k + 1) ≤ t ∧ t ≤ x (k + 1) + L ∧ t ≤ T at ht
    rw [hxs] at ht
    have hs : x k + L ∈ I k := by
      change x k ≤ x k + L ∧ x k + L ≤ x k + L ∧ x k + L ≤ T
      exact ⟨le_add_of_nonneg_right hL.le, le_rfl, ht.1.trans ht.2.2⟩
    exact hg (x k + L) t ((hx k).trans (le_add_of_nonneg_right hL.le))
      ht.1 ht.2.2 ht.2.1 (a k) (hau k _ hs)
  have hgood (k : ℕ) (hk : k ∉ J) :
      a (k + 1) ≤ θ * max (a k) (a (k + 1)) + C₂ := by
    have hm : 0 ≤ max (a k) (a (k + 1)) := (hann k).trans (le_max_left _ _)
    refine hal (k + 1) _ (add_nonneg (mul_nonneg hθ₀.le hm) hC₂) ?_
    intro t ht
    change x (k + 1) ≤ t ∧ t ≤ x (k + 1) + L ∧ t ≤ T at ht
    rw [hxs] at ht
    refine hc k hk t ht.1 ht.2.1 ht.2.2 _ hm ?_
    intro s hs
    rcases hs with ⟨hs₁, hs₂⟩
    by_cases hs : s ≤ x k + L
    · have hmem : s ∈ I k := by
        change x k ≤ s ∧ s ≤ x k + L ∧ s ≤ T
        exact ⟨by linarith only [ht.1, hs₁], hs, hs₂.trans ht.2.2⟩
      exact (hau k s hmem).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · have hmem : s ∈ I (k + 1) := by
        change x (k + 1) ≤ s ∧ s ≤ x (k + 1) + L ∧ s ≤ T
        rw [hxs]
        exact ⟨(lt_of_not_ge hs).le, hs₂.trans ht.2.1, hs₂.trans ht.2.2⟩
      exact (hau (k + 1) s hmem).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let bad : Finset ℕ := J.image Nat.succ
  have hbadcard : bad.card ≤ n := by
    exact Finset.card_image_le.trans hJ
  have hind : ∀ k : ℕ, a k ≤ Γ ^ (1 + bad.card) * max P (C₂ / (1 - θ)) := by
    refine window_induction_bound a P θ C₂ Γ bad hP0 hθ₀ hθ₁ hC₂ hΓ hstart ?_ ?_
    · intro k hk hkb
      cases k with
      | zero => omega
      | succ k =>
        have hkj : k ∉ J := by
          intro hmem
          apply hkb
          exact Finset.mem_image.mpr ⟨k, hmem, rfl⟩
        simpa only [Nat.succ_sub_one] using hgood k hkj
    · intro k hk _
      cases k with
      | zero => omega
      | succ k =>
        simpa only [Nat.succ_sub_one] using hgrow k
  intro t ht
  obtain ⟨k, hk₁, hk₂⟩ := norm_window_cover hL ht.1
  have hmem : t ∈ I k := ⟨hk₁, hk₂, ht.2⟩
  exact (hau k t hmem).trans (ENNReal.ofReal_le_ofReal
    ((hind k).trans (norm_constant_bound hΓ hCΓ hP hbadcard)))

private lemma norm_prod_mono (f : ℝ → Phase → ℝ) {a b s t : ℝ}
    (has : a ≤ s) (htb : t ≤ b) :
    totalProd f s t ≤ totalProd f a b := by
  unfold totalProd
  exact lintegral_mono_set (Icc_subset_Icc has htb)

set_option maxHeartbeats 800000 in
/-- **Proposition 4.3.** Both parts, with the same numbers. -/
theorem norm_bound (H : CitedInputs) {p m B H₁ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ T₁ ≥ (1 : ℝ), ∃ Γ ≥ (1 : ℝ),
      ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
          LossBound T₁ (Real.log 8) t₀ T f ∧
          ∀ (n : ℕ) (J : Finset ℕ), J.card ≤ n →
            (∀ k : ℕ, k ∉ J → t₀ + k * T₁ ≤ T →
              totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)) ≤ ENNReal.ofReal δ) →
            ∀ P : ℝ, 1 ≤ P → phaseNorm p f₀ ≤ ENNReal.ofReal P →
              ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal (Γ ^ (n + 2) * (P + 1)) := by
  obtain ⟨κ, hκ, c₃, hc₃, L, hL, hloss⟩ := loss_along_paths hp hm hB hH
  obtain ⟨d, hd, C, hC, hgrowth⟩ := growth_short H hp hm hB hH
  obtain ⟨η, hη, hcontract⟩ := contraction H hp hm hB hH hc₃.1
  let T₀ := max L (Real.log 8 / c₃)
  have hLT₀ : L ≤ T₀ := le_max_left _ _
  have hT₀ : 1 ≤ T₀ := hL.trans hLT₀
  obtain ⟨T₁, hT₁, δ, hδ, C₂, hC₂, hstep⟩ := hcontract T₀ hT₀
  have hT₁' : 1 ≤ T₁ := hT₀.trans hT₁
  have hTpos : 0 < T₁ := zero_lt_one.trans_le hT₁'
  have hlog : Real.log 8 ≤ c₃ * T₁ := by
    have h : Real.log 8 / c₃ ≤ T₀ := le_max_right _ _
    rw [mul_comm c₃ T₁]
    exact (div_le_iff₀ hc₃.1).mp (h.trans hT₁)
  obtain ⟨N, hN⟩ := exists_nat_gt (T₁ / d)
  have hlen : T₁ ≤ (N : ℝ) * d := ((div_lt_iff₀ hd.1).mp hN).le
  let θ := 1 - η / 2
  have hθ₀ : 0 < θ := by
    dsimp [θ]
    linarith only [hη.2]
  have hθ₁ : θ < 1 := by
    dsimp [θ]
    linarith only [hη.1]
  let Γ := max (C ^ N) (C₂ / (1 - θ))
  have hCΓ : C ^ N ≤ Γ := le_max_left _ _
  have hΓ : 1 ≤ Γ := by
    have hpow : 1 ≤ C ^ N := one_le_pow₀ hC
    exact hpow.trans hCΓ
  have hδ' : min δ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_min hδ (by norm_num)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨κ, hκ, min δ (1 / 2), hδ', T₁, hT₁', Γ, hΓ, ?_⟩
  intro t₀ T f f₀ S hT hf he
  have hl := hloss t₀ T f f₀ S hT hf he
  constructor
  · unfold LossBound
    filter_upwards [hl] with z hz
    intro t ht
    have hs : t₀ ≤ t - T₁ := by linarith only [ht.1]
    have hlong : t - T₁ + L ≤ t := by linarith only [hLT₀, hT₁]
    have hcz : c₃ ≤ c₃ * ang z.2 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (one_le_ang z.2) hc₃.1.le)
    calc
      Real.log 8 ≤ c₃ * T₁ := hlog
      _ ≤ c₃ * ang z.2 * T₁ := mul_le_mul_of_nonneg_right hcz hTpos.le
      _ = c₃ * ang z.2 * (t - (t - T₁)) := by rw [sub_sub_cancel]
      _ ≤ _ := hz (t - T₁) t hs hlong ht.2
  · have hcon := hstep κ t₀ T f f₀ S hκ.1 hκ.2.le hT hf he (by
      filter_upwards [hl] with z hz
      intro s t hs hst ht
      exact hz s t hs (by linarith only [hst, hLT₀]) ht)
    have hg := hgrowth κ t₀ T f f₀ S hκ.1 hκ.2.le hT hf he
    have hiter := norm_growth_iterate (U := fun t => phaseNorm p (f t))
      hd.1 (zero_le_one.trans hC) hg N
    intro n J hcard hJ P hP hP₀
    refine norm_on_windows (fun t => phaseNorm p (f t)) t₀ T T₁ θ C₂ Γ P n J
      hcard hTpos hθ₀ hθ₁ (zero_le_one.trans hC₂) hΓ (le_max_right _ _) hP
      (hf.bounded T ⟨hT, le_rfl⟩) ?_ ?_ ?_
    · change phaseNorm p (f t₀) ≤ ENNReal.ofReal P
      rw [norm_initial hf]
      exact hP₀
    · intro s t hs hst ht hshort A hA
      have hi := hiter s t hs hst ht (by linarith only [hshort, hlen])
      calc
        phaseNorm p (f t) ≤ ENNReal.ofReal (C ^ N) * phaseNorm p (f s) := hi
        _ ≤ ENNReal.ofReal Γ * ENNReal.ofReal A :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hCΓ) hA bot_le bot_le
        _ = ENNReal.ofReal (Γ * A) :=
          (ENNReal.ofReal_mul (zero_le_one.trans hΓ)).symm
    · intro k hk t hleft hright ht A hA hu
      have hx : t₀ ≤ t₀ + k * T₁ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hTpos.le)
      have hsmall := hJ k hk (by linarith only [hleft, ht, hTpos])
      have hprod : totalProd f (t - T₁) t ≤ ENNReal.ofReal δ := by
        refine le_trans ?_ (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
        apply norm_prod_mono
        · linarith only [hleft]
        · refine le_min ht ?_
          push_cast
          linarith only [hright]
      exact hcon t (by linarith only [hx, hleft]) ht hprod A hA hu

end GasFollowsEuler
