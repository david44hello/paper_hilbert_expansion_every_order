-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import GasFollowsEuler.Steps.TwoTail

import Mathlib.Tactic

@[expose] public section

/-!
# The tail estimate for an abstract production

The proof of Lemma 7.1 in the first paper uses of the entropy production only one inequality for each shell and the sum over the shells. Here
the production is any number `D` with these two properties.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The two properties of the production `D = D(g)`: the numbers `P_j` of the shells have at most the sum `2 D`, and one inequality for each shell. -/
structure ShellBound (g : Vec3 → ℝ) (D : ℝ≥0∞) (P : ℕ → ℝ≥0∞) : Prop where
  normal : IsNormal g
  sum : (∑' j, P j) ≤ 2 * D
  step : ∀ j : ℕ, 3 ≤ j → (j : ℝ≥0∞) * shellFlux g j ≤
    4 * P j + ENNReal.ofReal (64 / 2 ^ j) * (shellFlux g (j - 1) + shellFlux g j + shellFlux g (j + 1))

private lemma tt_vol_mass {g : Vec3 → ℝ} (hg : IsNormal g) : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
  have : ∫ v, g v = 1 := hg.mass
  rw [this, ENNReal.ofReal_one]

private lemma tt_shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (h3.trans_lt h2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))
  · exact absurd (h1.trans_lt h4) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h))

/-- The sum of the integrals over the shells is at most the integral. -/
private lemma tt_sum_shell (F : Vec3 → ℝ≥0∞) : (∑' j, ∫⁻ w in shell j, F w) ≤ ∫⁻ w, F w := by
  rw [← lintegral_iUnion measurableSet_shell tt_shell_disjoint]
  exact setLIntegral_le_lintegral _ _

/-- `X_J = ∑_{j ≥ J} j ω_j`. -/
private noncomputable def tt_X (g : Vec3 → ℝ) (J : ℕ) : ℝ≥0∞ := ∑' i : ℕ, ((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i)

private lemma tt_X_finite {g : Vec3 → ℝ} (hg : IsNormal g) (J : ℕ) : tt_X g J ≠ ⊤ := by
  have hi := (hg.fin.integrable_log_ang).const_mul 2
  have hfin : (∫⁻ v, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v))) < ⊤ := hi.lintegral_lt_top
  have h1 : ∀ j : ℕ, (j : ℝ≥0∞) * shellFlux g j ≤ ∫⁻ v in shell j, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v)) := by
    intro j
    rw [shellFlux, ← ENNReal.ofReal_natCast, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_shell j) fun w hw => ?_
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw1 : (2 : ℝ) ^ j ≤ ang w := hw.1.trans (norm_le_ang w)
    have hlog : j * Real.log 2 ≤ Real.log (ang w) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hw1
    have h2 : (j : ℝ) ≤ 2 * Real.log (ang w) := by
      have := Real.log_two_gt_d9
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have h3 : ‖w‖ ≤ ang w ^ 2 := (norm_le_ang w).trans (le_self_pow₀ (one_le_ang w) (by norm_num))
    calc (j : ℝ) * (‖w‖ * g w) ≤ 2 * Real.log (ang w) * (ang w ^ 2 * g w) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (hg.nonneg w)) (mul_nonneg (norm_nonneg w) (hg.nonneg w))
            (mul_nonneg (by norm_num) (Real.log_nonneg (one_le_ang w)))
      _ = _ := by ring
  refine ne_top_of_le_ne_top hfin.ne ?_
  calc tt_X g J ≤ ∑' j : ℕ, (j : ℝ≥0∞) * shellFlux g j :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => J + i) (add_right_injective J) fun j => (j : ℝ≥0∞) * shellFlux g j
    _ ≤ ∑' j : ℕ, ∫⁻ v in shell j, ENNReal.ofReal (2 * (ang v ^ 2 * Real.log (ang v) * g v)) := ENNReal.tsum_le_tsum h1
    _ ≤ _ := tt_sum_shell _

private lemma tt_absorb {x a : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ a + 2⁻¹ * x) : x ≤ 2 * a := by
  have hh : 2⁻¹ * x ≠ ⊤ := ENNReal.mul_ne_top (by simp) hx
  have h1 : 2⁻¹ * x + 2⁻¹ * x = x := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : 2⁻¹ * x ≤ a := by
    refine (ENNReal.add_le_add_iff_right hh).mp ?_
    rw [h1]; exact h
  calc x = 2 * (2⁻¹ * x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * a := mul_le_mul_right h2 _

/-- The recursion `X_J ≤ 16 𝔇(g) + 128 · 2^{-J} ω_{J-1}` for `J ≥ 7`. -/
private lemma tt_X_rec {g : Vec3 → ℝ} {D : ℝ≥0∞} {P : ℕ → ℝ≥0∞} (hS : ShellBound g D P) {J : ℕ} (hJ : 7 ≤ J) :
    tt_X g J ≤ 16 * D + ENNReal.ofReal (128 / 2 ^ J) * shellFlux g (J - 1) := by
  set u : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (64 / 2 ^ (J + i)) with hu
  set ω : ℕ → ℝ≥0∞ := shellFlux g with hω
  have hstep : tt_X g J ≤ 4 * (∑' i, P (J + i)) +
      ((∑' i, u i * ω (J + i - 1)) + (∑' i, u i * ω (J + i)) + ∑' i, u i * ω (J + i + 1)) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h := hS.step (J + i) (by omega)
    rw [mul_add, mul_add] at h
    exact h
  have hprod : (∑' i, P (J + i)) ≤ 2 * D :=
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => J + i) (add_right_injective J) P).trans hS.sum
  have h2J : (128 : ℝ) ≤ 2 ^ J := by
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ
  have hu2 : ∀ i, u (i + 1) ≤ u i := fun i => by
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (∑' i, u i * ω (J + i - 1)) ≤ u 0 * ω (J - 1) + ∑' i, u i * ω (J + i) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
    rw [show J + (i + 1) - 1 = J + i by omega]
    exact mul_le_mul_left (hu2 i) _
  have h3 : (∑' i, u i * ω (J + i + 1)) ≤ 2 * ∑' i, u i * ω (J + i) := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun i : ℕ => i + 1) (add_left_injective 1) fun i => 2 * (u i * ω (J + i)))
    rw [show J + (i + 1) = J + i + 1 by omega, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [hu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← add_assoc, pow_succ]
    field_simp
  have h4 : (∑' i, u i * ω (J + i)) ≤ ENNReal.ofReal (1 / 8) * tt_X g J := by
    rw [tt_X, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h5 : (128 : ℝ) ≤ 2 ^ (J + i) := h2J.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h6 : (7 : ℝ) ≤ ((J + i : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ J + i by omega)
    calc (64 : ℝ) / 2 ^ (J + i) ≤ 64 / 128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      _ ≤ _ := by linarith
  set Y := ∑' i, u i * ω (J + i) with hY
  have h7 : tt_X g J ≤ (8 * D + u 0 * ω (J - 1)) + 2⁻¹ * tt_X g J := by
    calc tt_X g J ≤ 4 * (2 * D) + ((u 0 * ω (J - 1) + Y) + Y + 2 * Y) :=
          hstep.trans (add_le_add (mul_le_mul_right hprod _) (add_le_add (add_le_add h1 le_rfl) h3))
      _ = (8 * D + u 0 * ω (J - 1)) + 4 * Y := by ring
      _ ≤ (8 * D + u 0 * ω (J - 1)) + 4 * (ENNReal.ofReal (1 / 8) * tt_X g J) :=
          add_le_add le_rfl (mul_le_mul_right h4 _)
      _ = _ := by
          rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
            show (4 : ℝ) * (1 / 8) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
  refine (tt_absorb (tt_X_finite hS.normal J) h7).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, hu, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  congr 1
  · norm_num
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    rw [add_zero]; ring

private lemma tt_X_anti (g : Vec3 → ℝ) {J J' : ℕ} (h : J ≤ J') : tt_X g J' ≤ tt_X g J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => k + i) (add_right_injective k)
    fun i => ((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i))
  simp only [tt_X, add_assoc]

private lemma tt_flux_le_X (g : Vec3 → ℝ) {J : ℕ} (hJ : 1 ≤ J) : shellFlux g J ≤ tt_X g J := by
  refine le_trans ?_ (ENNReal.le_tsum 0)
  rw [add_zero]
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast hJ)

private lemma tt_X_seven {g : Vec3 → ℝ} {D : ℝ≥0∞} {P : ℕ → ℝ≥0∞} (hS : ShellBound g D P) : tt_X g 7 ≤ 16 * D + ENNReal.ofReal 128 := by
  have hg := hS.normal
  refine (tt_X_rec hS le_rfl).trans (add_le_add le_rfl ?_)
  have h1 : shellFlux g 6 ≤ ENNReal.ofReal (2 ^ 7) := by
    calc shellFlux g 6 ≤ ∫⁻ w in shell 6, ENNReal.ofReal (2 ^ 7) * ENNReal.ofReal (g w) := by
          refine setLIntegral_mono' (measurableSet_shell 6) fun w hw => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw.2.le (hg.nonneg w))
      _ ≤ ∫⁻ w, ENNReal.ofReal (2 ^ 7) * ENNReal.ofReal (g w) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tt_vol_mass hg, mul_one]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The bound for `X_J` with a power of `2^{-J}`. -/
private lemma tt_X_decay (N : ℕ) : ∃ c ≥ (0 : ℝ), ∀ (g : Vec3 → ℝ) (D : ℝ≥0∞) (P : ℕ → ℝ≥0∞), ShellBound g D P → ∀ J ≥ 7,
    tt_X g J ≤ 32 * D + ENNReal.ofReal (c / 2 ^ (N * J)) := by
  induction N with
  | zero =>
    refine ⟨128, by norm_num, fun g D P hS J hJ => ?_⟩
    refine (tt_X_anti g hJ).trans ((tt_X_seven hS).trans (add_le_add (mul_le_mul_left (by norm_num) _) ?_))
    simp
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨128 * 2 ^ N * c + 128 * 2 ^ ((N + 1) * 7), by positivity, fun g D P hS J hJ => ?_⟩
    rcases hJ.eq_or_lt with rfl | hJ'
    · refine (tt_X_seven hS).trans (add_le_add (mul_le_mul_left (by norm_num) _) (ENNReal.ofReal_le_ofReal ?_))
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ 128 * 2 ^ N * c := by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      have h1 := tt_X_rec hS hJ
      rw [Nat.add_sub_cancel] at h1
      have h2 : shellFlux g k ≤ 32 * D + ENNReal.ofReal (c / 2 ^ (N * k)) :=
        (tt_flux_le_X g (by omega)).trans (h g D P hS k (by omega))
      have h3 : (256 : ℝ) ≤ 2 ^ (k + 1) := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : ENNReal.ofReal (128 / 2 ^ (k + 1)) * 32 ≤ 16 := by
        rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by simp, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      calc tt_X g (k + 1) ≤ 16 * D + ENNReal.ofReal (128 / 2 ^ (k + 1)) *
            (32 * D + ENNReal.ofReal (c / 2 ^ (N * k))) := h1.trans (add_le_add le_rfl (mul_le_mul_right h2 _))
        _ = 16 * D + ENNReal.ofReal (128 / 2 ^ (k + 1)) * 32 * D +
            ENNReal.ofReal (128 / 2 ^ (k + 1) * (c / 2 ^ (N * k))) := by
            rw [mul_add, ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ 16 * D + 16 * D +
            ENNReal.ofReal ((128 * 2 ^ N * c + 128 * 2 ^ ((N + 1) * 7)) / 2 ^ ((N + 1) * (k + 1))) := by
            refine add_le_add (add_le_add le_rfl (mul_le_mul_left h4 _)) (ENNReal.ofReal_le_ofReal ?_)
            have h5 : 128 / 2 ^ (k + 1) * (c / 2 ^ (N * k)) = 128 * 2 ^ N * c / 2 ^ ((N + 1) * (k + 1)) := by
              rw [show (N + 1) * (k + 1) = (k + 1) + N * k + N by ring, pow_add, pow_add]
              field_simp
              try ring
            rw [h5]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : (0 : ℝ) ≤ 128 * 2 ^ ((N + 1) * 7) := by positivity
            linarith
        _ = _ := by rw [← add_mul]; norm_num

/-- The integral over `|v| ≥ 2^J` is at most `2 X_J`. -/
private lemma tt_tail_le_X {g : Vec3 → ℝ} (hg : IsNormal g) {J : ℕ} (hJ : 1 ≤ J) :
    (∫⁻ v in {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤ 2 * tt_X g J := by
  have hsub : {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖} ⊆ ⋃ i, shell (J + i) := by
    intro v hv
    have hv' : (2 : ℝ) ^ J ≤ ‖v‖ := hv
    have h1 : (1 : ℝ) ≤ ‖v‖ := (one_le_pow₀ (by norm_num)).trans hv'
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    have hJn : J ≤ n := by
      by_contra! hlt
      exact absurd (hv'.trans_lt hn2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) hlt))
    exact mem_iUnion.mpr ⟨n - J, by rw [Nat.add_sub_cancel' hJn]; exact ⟨hn1, hn2⟩⟩
  have hd : Pairwise (Function.onFun Disjoint fun i => shell (J + i)) := fun a b hab =>
    tt_shell_disjoint (fun h => hab (by omega))
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_iUnion (fun i => measurableSet_shell _) hd, tt_X, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hc : 2 * (((J + i : ℕ) : ℝ≥0∞) * shellFlux g (J + i)) =
      ENNReal.ofReal (2 * ((J + i : ℕ) : ℝ)) * shellFlux g (J + i) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, mul_assoc]
    simp
  rw [hc, shellFlux, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_shell _) fun w hw => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw.1
  have hlog : Real.log ‖w‖ ≤ 2 * ((J + i : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hw0 hw.2.le
    rw [Real.log_pow] at h1
    have h2 : (1 : ℝ) ≤ ((J + i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J + i by omega)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast at h1 h2 ⊢
    nlinarith
  calc ‖w‖ * Real.log ‖w‖ * g w = Real.log ‖w‖ * (‖w‖ * g w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (mul_nonneg hw0.le (hg.nonneg w))

/-- **Lemma 7.1 for an abstract production.** For normal `g` and `K ≥ 2` the integral of `|v| log|v| g` over `{|v| ≥ K}` is at most
`C D + C_N K^{-N}` for every `N`. The constant `C` is absolute, and `C_N` depends only on `N`. -/
theorem tail_of_shell :
    ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ (g : Vec3 → ℝ) (D : ℝ≥0∞) (P : ℕ → ℝ≥0∞), ShellBound g D P → ∀ K ≥ (2 : ℝ),
      (∫⁻ v in {v : Vec3 | K ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal C * D + ENNReal.ofReal (CN * (K ^ N)⁻¹) := by
  refine ⟨64, by norm_num, fun N => ?_⟩
  obtain ⟨c, hc, h⟩ := tt_X_decay N
  -- the tail from `2^J` on
  have htail : ∀ (g : Vec3 → ℝ) (D : ℝ≥0∞) (P : ℕ → ℝ≥0∞), ShellBound g D P → ∀ J ≥ 7,
      (∫⁻ v in {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal 64 * D + ENNReal.ofReal (2 * c / 2 ^ (N * J)) := by
    intro g D P hS J hJ
    have hg := hS.normal
    refine (tt_tail_le_X hg (by omega)).trans ((mul_le_mul_right (h g D P hS J hJ) _).trans (le_of_eq ?_))
    rw [mul_add, ← mul_assoc]
    congr 1
    · norm_num
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
  refine ⟨2 * c * 2 ^ N + (128 * 128 + 2 * c) * 128 ^ N + 1, ?_, fun g D P hS K hK => ?_⟩
  · have : 0 ≤ 2 * c * 2 ^ N + (128 * 128 + 2 * c) * 128 ^ N := by positivity
    linarith
  have hg := hS.normal
  have hK0 : 0 < K := by linarith
  rcases le_or_gt 128 K with h1 | h1
  · obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (show 1 ≤ K by linarith) (by norm_num : (1 : ℝ) < 2)
    have hJ7 : 7 ≤ J := by
      by_contra! hlt
      have : (2 : ℝ) ^ (J + 1) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this
      linarith
    have hs : {v : Vec3 | K ≤ ‖v‖} ⊆ {v : Vec3 | (2 : ℝ) ^ J ≤ ‖v‖} := fun v hv => hJ1.trans hv
    refine (lintegral_mono_set hs).trans ((htail g D P hS J hJ7).trans ?_)
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h2 : K ^ N ≤ 2 ^ N * 2 ^ (N * J) := by
      calc K ^ N ≤ (2 ^ (J + 1)) ^ N := pow_le_pow_left₀ hK0.le hJ2.le N
        _ = 2 ^ N * 2 ^ (N * J) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    calc 2 * c / 2 ^ (N * J) ≤ 2 * c * 2 ^ N * (K ^ N)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * c * K ^ N ≤ 2 * c * (2 ^ N * 2 ^ (N * J)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (128 * 128 + 2 * c) * 128 ^ N := by positivity
          linarith
  · have hsplit : {v : Vec3 | K ≤ ‖v‖} ⊆ {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128} ∪ {v : Vec3 | (2 : ℝ) ^ 7 ≤ ‖v‖} := by
      intro v hv
      rcases lt_or_ge ‖v‖ 128 with h2 | h2
      · exact Or.inl ⟨hv, h2⟩
      · exact Or.inr (show (2 : ℝ) ^ 7 ≤ ‖v‖ by norm_num; exact h2)
    have hmid : (∫⁻ v in {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v)) ≤
        ENNReal.ofReal (128 * 128) := by
      calc _ ≤ ∫⁻ v in {v : Vec3 | K ≤ ‖v‖ ∧ ‖v‖ < 128}, ENNReal.ofReal (128 * 128) * ENNReal.ofReal (g v) := by
            refine setLIntegral_mono' ((measurableSet_le measurable_const measurable_norm).inter
              (measurableSet_lt measurable_norm measurable_const)) fun v hv => ?_
            rw [← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg.nonneg v))
            have hv0 : 0 < ‖v‖ := by linarith [hv.1]
            have hl : Real.log ‖v‖ ≤ 128 := by linarith [Real.log_le_sub_one_of_pos hv0, hv.2]
            nlinarith [hv.1, hv.2]
        _ ≤ ∫⁻ v, ENNReal.ofReal (128 * 128) * ENNReal.ofReal (g v) := setLIntegral_le_lintegral _ _
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tt_vol_mass hg, mul_one]
    refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add hmid (htail g D P hS 7 le_rfl)).trans ?_))
    rw [add_left_comm, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 2 * c / 2 ^ (N * 7) ≤ 2 * c := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have h4 : K ^ N ≤ 128 ^ N := pow_le_pow_left₀ hK0.le h1.le N
    calc 128 * 128 + 2 * c / 2 ^ (N * 7) ≤ 128 * 128 + 2 * c := by linarith
      _ ≤ (128 * 128 + 2 * c) * 128 ^ N * (K ^ N)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ 2 * c * 2 ^ N := by positivity
          linarith

end HilbertExpansion
