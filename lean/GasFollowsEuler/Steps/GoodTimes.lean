-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.Strip

public import GasFollowsEuler.Steps.Flux

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.GoodTimesAuxMeans

public import GasFollowsEuler.Steps.GoodTimesAuxPoint

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open GoodTimesAux in
/-- The means over the times in a window, with the reference at one point. -/
private lemma means_window {p m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ (S S' : State) (g : Phase → ℝ) (a : ℝ), S.InBox m B → S'.InBox m B → Measurable g →
      stateDist S S' ≤ η →
        (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |g z - S.gas z.2|)) ≤
          ENNReal.ofReal (δ / 2) →
        (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |g z - S'.gas z.2|)) ≤
          ENNReal.ofReal δ := by
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg (fun w => Real.rpow_nonneg (ang_pos w).le _)
  let ε' : ℝ := δ / (2 * (2 * Λ * I + 1))
  have hε' : 0 < ε' := by unfold ε'; positivity
  obtain ⟨η, hη, hunif⟩ := gas_uniform hm hB 6 (by norm_num) hε'
  refine ⟨η, hη, fun S S' g a hS hS' hg hd h => ?_⟩
  have hgm : Measurable (fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * |g z - S.gas z.2|)) :=
    (((measurable_ang'.comp measurable_snd).pow_const 2).mul (core_meas_abs (hg.sub
      ((measurable_gas _).comp measurable_snd)))).ennreal_ofReal
  have hm4 : Measurable (fun v : Vec3 => ENNReal.ofReal (ε' * ang v ^ (-4 : ℝ))) :=
    ((measurable_ang'.pow_const _).const_mul _).ennreal_ofReal
  have h3 : (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |S.gas z.2 - S'.gas z.2|)) ≤ ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ε' * ang z.2 ^ (-4 : ℝ))
            ∂(volume : Measure Phase) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          have h4 := hunif S S' hS hS' hd z.2
          have ha := ang_pos z.2
          have h5 : ang z.2 ^ 2 = ang z.2 ^ (6 : ℝ) * ang z.2 ^ (-4 : ℝ) := by
            rw [← Real.rpow_add ha, ← Real.rpow_two]; norm_num
          rw [h5, mul_right_comm]
          exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha.le _)
      _ = ENNReal.ofReal (a + Λ - (a - Λ)) * ∫⁻ v, ENNReal.ofReal (ε' * ang v ^ (-4 : ℝ)) :=
          slab_lintegral _ _ (g := fun v => ENNReal.ofReal (ε' * ang v ^ (-4 : ℝ))) hm4
      _ = ENNReal.ofReal ((a + Λ - (a - Λ)) * (ε' * I)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (core_int_four.const_mul _)
            (Eventually.of_forall fun v => mul_nonneg hε'.le (Real.rpow_nonneg (ang_pos v).le _)), integral_const_mul,
            ← ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (δ / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h6 : 0 ≤ 2 * Λ * I := by positivity
          calc (a + Λ - (a - Λ)) * (ε' * I) = ε' * (2 * Λ * I) := by ring
            _ ≤ ε' * (2 * Λ * I + 1) := mul_le_mul_of_nonneg_left (by linarith) hε'.le
            _ = δ / 2 := by unfold ε'; field_simp
  calc (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 ^ 2 * |g z - S'.gas z.2|))
      ≤ ∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3), (ENNReal.ofReal (ang z.2 ^ 2 * |g z - S.gas z.2|) +
          ENNReal.ofReal (ang z.2 ^ 2 * |S.gas z.2 - S'.gas z.2|)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (sq_nonneg _))
    _ = _ := lintegral_add_left hgm _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add h h3
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Lemma 5.3:** if little entropy is produced in a time interval of the length `T₂`, the gas is near the reference at its
end, uniformly in space and in the norm of the solution. -/
theorem good_times (H : CitedInputs) {c : RefConst} (hc : c.Good) {p m B H₁ κ₁ T₁ W κ : ℝ} (hp : 6 < p) (hm : 0 < m)
    (hB : 1 ≤ B) (hH : 1 ≤ H₁) (hκ₁ : 0 < κ₁) (hκ₂ : κ₁ < 1) (hT₁ : 1 ≤ T₁) (hW : 1 ≤ W) (hκ : 0 < κ) :
    ∃ T₂ ≥ (1 : ℝ), ∃ δ₂ > (0 : ℝ), ∃ t₂ ≥ (1 : ℝ),
      ∀ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
        t₂ ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F A r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
        (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) → IsMassCoord t₀ x₀ (Icc t₀ T) f y →
        EntropyHyp m B H₁ κ₁ t₀ T f (fun t x => F.state t (y t x)) → LossBound T₁ (Real.log 8) t₀ T f →
          ∀ t, t₀ + T₂ ≤ t → t ≤ T → totalProd f (t - T₂) t ≤ ENNReal.ofReal δ₂ →
            phaseNorm p (fun z => f t z - refGas F y t z) ≤ ENNReal.ofReal κ := by
  have hp0 : 0 ≤ p := by linarith
  have hW0 : 0 ≤ W := by linarith
  -- the collision frequency
  obtain ⟨cl, hcl, hlow⟩ := GoodTimesAux.gas_lower hm hB
  obtain ⟨c₁, hc₁, hnu⟩ := GoodTimesAux.nu_lower
  -- large velocities
  obtain ⟨R₁, hR₁, Θ₁, hΘ₁, htail⟩ := GoodTimesAux.tail_small H.gainLoss H.carleman hp (by linarith : 0 < W)
    (by positivity : 0 < cl / 2 * c₁) hκ
  obtain ⟨Cw, hCw, hgasw⟩ := GoodTimesAux.gas_weight hm hB (p + 1) (by linarith)
  let R : ℝ := max R₁ (Cw / κ)
  have hR : 1 ≤ R := hR₁.trans (le_max_left _ _)
  have hR0 : 0 < 1 + R := by linarith
  -- bounded velocities
  let ε₁ : ℝ := min (cl / 2) (κ / (2 * (1 + R) ^ p))
  have hε₁ : 0 < ε₁ := by unfold ε₁; positivity
  obtain ⟨Θ₂, hΘ₂, δ₁, hδ₁, Λ, hΛ, hpoint⟩ :=
    GoodTimesAux.point_small H.gainLoss H.carleman hp hm hB hW hR hε₁
  -- the reference changes slowly
  obtain ⟨L, hL, hslow⟩ := GoodTimesAux.cfg_slow (m := m) (B := B) (H₁ := H₁) (κ₁ := κ₁) hc hp hW
  obtain ⟨ηa, hηa, hunif⟩ := GoodTimesAux.gas_uniform hm hB p hp0 (half_pos hκ)
  obtain ⟨ηb, hηb, hwin⟩ := means_window (p := p) hm hB (by linarith : 0 ≤ Λ) hδ₁
  -- the means
  obtain ⟨δ₂, hδ₂, t₃, ht₃, hmeans⟩ := GoodTimesAux.means_small H hc hp hm hB hH hκ₁ hκ₂ hW (by linarith : 0 ≤ Λ)
    (half_pos hδ₁)
  refine ⟨Θ₁ + Θ₂ + 1, by linarith, δ₂, hδ₂, max t₃ (L / ηa + L * Θ₂ / ηb + 1), ht₃.trans (le_max_left _ _), ?_⟩
  intro t₀ T x₀ F A r f f₀ y ht₀ hT hF hf hnorm hy hent _ t ht htT hprod
  have ht₀3 : t₃ ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht₀L : L / ηa + L * Θ₂ / ηb + 1 ≤ t₀ := (le_max_right _ _).trans ht₀
  have ht₀1 : 1 ≤ t₀ := ht₃.trans ht₀3
  have ht₀0 : 0 < t₀ := by linarith
  have hcfg : GoodTimesAux.Cfg c p m B H₁ κ₁ W t₀ T x₀ F A r f f₀ y := ⟨ht₀1, hT, hF, hf, hnorm, hy, hent⟩
  have hw : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f s z ≤ W := by
    intro s hs
    filter_upwards [(GoodTimesAux.phaseNorm_le_iff hW0).mp (hnorm s hs)] with z hz
    rwa [abs_of_nonneg (hf.nonneg s hs z)] at hz
  have hLa : L / t₀ ≤ ηa := by
    have h1 : 0 ≤ L * Θ₂ / ηb := by positivity
    rw [div_le_iff₀ ht₀0]
    have h2 : L / ηa ≤ t₀ := by linarith
    rw [div_le_iff₀ hηa] at h2
    linarith
  have hLb : L / t₀ * Θ₂ ≤ ηb := by
    have h1 : 0 ≤ L / ηa := by positivity
    have h2 : L * Θ₂ / ηb ≤ t₀ := by linarith
    rw [div_le_iff₀ hηb] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ ht₀0]
    linarith
  let S : ℝ → ℝ → State := fun s x => F.state s (y s x)
  have hSb : ∀ s ∈ Icc t₀ T, ∀ x, (S s x).InBox m B := hent.box
  -- the means are small at all times in the window
  have hm1 : ∀ s ∈ Icc (t - Θ₁) t, ∀ a : ℝ, ∀ r ∈ Icc (s - Θ₂) s,
      (∫⁻ z in Icc (a - Λ) (a + Λ) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (ang z.2 ^ 2 * |f r z - (S s a).gas z.2|)) ≤ ENNReal.ofReal δ₁ := by
    intro s hs a r hr
    have hsI : s ∈ Icc t₀ T := ⟨by linarith [hs.1], hs.2.trans htT⟩
    have hrI : r ∈ Icc t₀ T := ⟨by linarith [hr.1, hs.1], (hr.2.trans hs.2).trans htT⟩
    refine hwin (S r a) (S s a) (f r) a (hSb r hrI a) (hSb s hsI a) (GoodTimesAux.meas_f_time hf.meas r) ?_ ?_
    · refine (hslow t₀ T x₀ F A _ f f₀ y hcfg r hrI s hsI a a).trans (le_trans ?_ hLb)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sub_self, abs_zero, add_zero]
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · refine hmeans t₀ T x₀ F A _ f f₀ y hcfg ht₀3 r (by linarith [hr.1, hs.1]) hrI.2 ?_ a
      refine le_trans ?_ hprod
      unfold totalProd
      exact lintegral_mono_set (Icc_subset_Icc (by linarith [hr.1, hs.1]) (hr.2.trans hs.2))
  -- the solution is near the reference for bounded velocities
  have hp1 : ∀ s ∈ Icc (t - Θ₁) t, ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → |f s z - (S s ⌊z.1⌋).gas z.2| ≤ ε₁ := by
    intro s hs
    have hsI : s ∈ Icc t₀ T := ⟨by linarith [hs.1], hs.2.trans htT⟩
    have h1 : ∀ᵐ z : Phase ∂volume, ∀ a : ℤ, z.1 ∈ Icc (a : ℝ) (a + 1) → ‖z.2‖ ≤ R →
        |f s z - (S s a).gas z.2| ≤ ε₁ :=
      ae_all_iff.mpr fun a => hpoint t₀ T f f₀ hf hw (S s a) (hSb s hsI a) s a (by linarith [hs.1]) hsI.2
        (hm1 s hs a)
    filter_upwards [h1] with z hz hzR
    exact hz ⌊z.1⌋ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩ hzR
  -- the collision frequency is bounded below
  have hν : ∀ s ∈ Icc (t - Θ₁) t, ∀ᵐ z : Phase ∂volume, cl / 2 * c₁ * ang z.2 ≤ nu (fun w => f s (z.1, w)) z.2 := by
    intro s hs
    have hsI : s ∈ Icc t₀ T := ⟨by linarith [hs.1], hs.2.trans htT⟩
    have h1 : ∀ᵐ z : Phase ∂volume, (‖z.2‖ ≤ 1 → cl / 2 ≤ f s z) ∧ ang z.2 ^ p * f s z ≤ W := by
      filter_upwards [hp1 s hs, hw s hsI] with z hz hz'
      refine ⟨fun hz1 => ?_, hz'⟩
      have h2 := hlow (S s ⌊z.1⌋) (hSb s hsI _) z.2 hz1
      have h3 := (abs_le.mp ((hz (hz1.trans hR)).trans (min_le_left _ _))).1
      linarith
    have h2 : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume, (‖v‖ ≤ 1 → cl / 2 ≤ f s (x, v)) ∧ ang v ^ p * f s (x, v) ≤ W :=
      Measure.ae_ae_of_ae_prod h1
    have h3 : ∀ᵐ x : ℝ ∂volume, ∀ v : Vec3, cl / 2 * c₁ * ang v ≤ nu (fun w => f s (x, w)) v := by
      filter_upwards [h2] with x hx
      have hb : ∀ᵐ w : Vec3 ∂volume, f s (x, w) ≤ W * ang w ^ (-p) := by
        filter_upwards [hx] with w hw'
        have h4 : ang w ^ p * |f s (x, w)| ≤ W := by rw [abs_of_nonneg (hf.nonneg s hsI _)]; exact hw'.2
        exact (le_abs_self _).trans (GoodTimesAux.core_weight_unwrap h4)
      exact hnu (fun w => f s (x, w)) (cl / 2) (by linarith) (fun w => hf.nonneg s hsI _)
        (fun v => (GoodTimesAux.core_nu_envelope (by linarith : (5 : ℝ) ≤ p) hW0 (GoodTimesAux.meas_f_slice hf.meas s x)
          (fun w => hf.nonneg s hsI _) hb v).1) (hx.mono fun w h => h.1)
    have h4 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae h3
    exact h4.mono fun z hz => hz z.2
  have htI : t ∈ Icc t₀ T := ⟨by linarith, htT⟩
  have hlarge := htail t₀ T f f₀ hf hw t (by linarith) htT hν
  rw [GoodTimesAux.phaseNorm_le_iff hκ.le]
  filter_upwards [hlarge, hp1 t ⟨by linarith, le_rfl⟩] with z hz1 hz2
  change ang z.2 ^ p * |f t z - (S t z.1).gas z.2| ≤ κ
  have hap : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) _
  have hf0 := hf.nonneg t htI z
  have hS0 := GoodTimesAux.gas_pos hm (hSb t htI z.1) z.2
  by_cases hzR : ‖z.2‖ ≤ R
  · have h1 := hz2 hzR
    have h2 : ang z.2 ^ p ≤ (1 + R) ^ p :=
      Real.rpow_le_rpow (ang_pos _).le ((GoodTimesAux.core_ang_le _).trans (by linarith)) hp0
    have h3 : ang z.2 ^ p * |f t z - (S t ⌊z.1⌋).gas z.2| ≤ κ / 2 := by
      calc ang z.2 ^ p * |f t z - (S t ⌊z.1⌋).gas z.2| ≤ (1 + R) ^ p * (κ / (2 * (1 + R) ^ p)) :=
            mul_le_mul h2 (h1.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
        _ = κ / 2 := by field_simp
    have h4 : stateDist (S t ⌊z.1⌋) (S t z.1) ≤ ηa := by
      refine (hslow t₀ T x₀ F A _ f f₀ y hcfg t htI t htI _ _).trans (le_trans ?_ hLa)
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [sub_self, abs_zero, zero_add]
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one z.1], by linarith [Int.floor_le z.1]⟩
    have h5 := hunif _ _ (hSb t htI _) (hSb t htI _) h4 z.2
    calc ang z.2 ^ p * |f t z - (S t z.1).gas z.2| ≤
          ang z.2 ^ p * (|f t z - (S t ⌊z.1⌋).gas z.2| + |(S t ⌊z.1⌋).gas z.2 - (S t z.1).gas z.2|) :=
          mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hap.le
      _ ≤ κ := by rw [mul_add]; linarith
  · push Not at hzR
    have h1 := hz1 ((le_max_left _ _).trans hzR.le)
    have h2 : ang z.2 ^ p * (S t z.1).gas z.2 ≤ κ := by
      have h3 := hgasw _ (hSb t htI z.1) z.2
      rw [Real.rpow_add (ang_pos _), Real.rpow_one] at h3
      have h4 : Cw / κ ≤ ang z.2 := ((le_max_right _ _).trans hzR.le).trans (norm_le_ang _)
      rw [div_le_iff₀ hκ] at h4
      have h5 : ang z.2 * (ang z.2 ^ p * (S t z.1).gas z.2) ≤ ang z.2 * κ := by
        calc ang z.2 * (ang z.2 ^ p * (S t z.1).gas z.2) = ang z.2 ^ p * ang z.2 * (S t z.1).gas z.2 := by ring
          _ ≤ Cw := h3
          _ ≤ _ := h4
      exact le_of_mul_le_mul_left h5 (ang_pos _)
    have h3 : |f t z - (S t z.1).gas z.2| ≤ max (f t z) ((S t z.1).gas z.2) :=
      abs_le.mpr ⟨by linarith [le_max_right (f t z) ((S t z.1).gas z.2)],
        by linarith [le_max_left (f t z) ((S t z.1).gas z.2)]⟩
    refine (mul_le_mul_of_nonneg_left h3 hap.le).trans ?_
    rcases le_total (f t z) ((S t z.1).gas z.2) with h4 | h4
    · rw [max_eq_right h4]; exact h2
    · rw [max_eq_left h4]; exact h1

end GasFollowsEuler
