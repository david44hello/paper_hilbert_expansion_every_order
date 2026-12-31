-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.Pressure

public import GasFollowsEuler.Steps.EntropyCrudeAuxE

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open EntAux in
/-- Gronwall's inequality for the entropy with a cut-off function, and the limit of large cut-offs. -/
private lemma crude_growth {c : RefConst} (hc : c.Good) {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ {t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
      {y : ℝ → ℝ → ℝ}, Ctx c p W t₀ T x₀ F A r f f₀ y → ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → t ≤ T →
        weightedEnt F y f t ≤
          2 * (1 + weightedEnt F y f s) * ENNReal.ofReal (Real.exp (2 * C * (t - s))) := by
  obtain ⟨K, hK, hcut⟩ := cut_ineq hc hp hW
  obtain ⟨Cχ, hCχ, hχe⟩ := exists_cut
  obtain ⟨K₂, hK₂, hfl⟩ := flux_vel (lo_pos hc) (one_le_hi hc) hp hW
  have hhi := one_le_hi hc
  set K₃ : ℝ := 4 * Cχ * hi c * K₂ with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  refine ⟨K + K₃, by linarith, ?_⟩
  intro t₀ T x₀ F A r f f₀ y h s t hs hst ht
  have key : ∀ n : ℕ, (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (wEnt F y f t z)) ≤
        2 * (1 + weightedEnt F y f s) * ENNReal.ofReal (Real.exp (2 * (K + K₃) * (t - s))) := by
    intro n
    have hL : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    obtain ⟨χ, hχ⟩ := hχe _ hL
    refine (entW_ge hχ t).trans ?_
    obtain ⟨M, hM⟩ := entW_fin h hχ
    have hu : ∀ t' ∈ Icc s T, 1 + entW F y f (wt χ) t' ≤ (1 + weightedEnt F y f s) +
        ∫⁻ q in Icc s t', ENNReal.ofReal (K + K₃) * (1 + entW F y f (wt χ) q) := by
      intro t' ht'
      have hY : ∀ q ∈ Icc s t', (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤
          ENNReal.ofReal K₃ := by
        intro q hq
        have hqI : q ∈ Icc t₀ T := ⟨hs.trans hq.1, hq.2.trans ht'.2⟩
        have h1 := flux_space h hqI hL hCχ (hχ.smooth.continuous_deriv le_rfl).measurable hχ.deriv_le hχ.deriv_zero
          (a := 0) ENNReal.zero_ne_top (b := K₂) (by linarith) (by
            filter_upwards [slice_adm h hqI] with x hx
            rw [zero_mul, zero_add]
            exact (hfl _ (state_inBox h.ref h.good hqI _) _ hx).2.1)
        simpa using h1
      have h2 := hcut h hχ hs ht'.1 ht'.2 hY
      have hme : Measurable fun _ : ℝ => ENNReal.ofReal K₃ := measurable_const
      calc 1 + entW F y f (wt χ) t' ≤ 1 + (entW F y f (wt χ) s +
            (∫⁻ q in Icc s t', ENNReal.ofReal K * (1 + entW F y f (wt χ) q)) + ∫⁻ _ in Icc s t', ENNReal.ofReal K₃) := by
            gcongr
            exact le_self_add.trans h2
        _ ≤ 1 + (weightedEnt F y f s +
            (∫⁻ q in Icc s t', ENNReal.ofReal K * (1 + entW F y f (wt χ) q)) + ∫⁻ _ in Icc s t', ENNReal.ofReal K₃) := by
            gcongr
            exact entW_le _ (wt_le hχ) s
        _ = (1 + weightedEnt F y f s) +
            ∫⁻ q in Icc s t', (ENNReal.ofReal K * (1 + entW F y f (wt χ) q) + ENNReal.ofReal K₃) := by
            rw [lintegral_add_right _ hme]; ring
        _ ≤ _ := by
            gcongr with q
            rw [ENNReal.ofReal_add (by linarith) hK₃0, add_mul]
            gcongr
            exact le_mul_of_one_le_right zero_le le_self_add
    have h3 := gronwall (u := fun t' => 1 + entW F y f (wt χ) t') (a := 1 + weightedEnt F y f s) (C := K + K₃)
      (by linarith) (K := 1 + ENNReal.ofReal M) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      (fun t' ht' => by
        have := hM t' ⟨hs.trans ht'.1, ht'.2⟩
        gcongr) hu t ⟨hst, ht⟩
    exact le_add_self.trans h3
  have hlim := lint_limit (μ := (volume : Measure Phase))
    (S := fun n : ℕ => Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3))
    (fun n k hnk => prod_mono (box_mono hnk) subset_rfl)
    (by rw [← iUnion_prod_const, box_union, univ_prod_univ]) (fun z => ENNReal.ofReal (wEnt F y f t z))
  exact le_of_tendsto' hlim key

/-- **Lemma 2.5:** a rough bound for the entropy and its production. In it the constant depends on `W`. -/
theorem entropy_crude {c : RefConst} (hc : c.Good) {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      1 ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F A r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) → IsMassCoord t₀ x₀ (Icc t₀ T) f y →
      weightedEnt F y f t₀ < ⊤ →
        (∃ A : ℝ, ∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal A) ∧
        ∀ s t, t₀ ≤ s → s ≤ t → t ≤ s + 1 → t ≤ T →
          weightedEnt F y f t + ENNReal.ofReal C⁻¹ * totalProd f s t ≤
            weightedEnt F y f s + ENNReal.ofReal (C * (t - s)) * (1 + weightedEnt F y f s) := by
  classical
  obtain ⟨K, hK, hcut⟩ := EntAux.cut_ineq hc hp hW
  obtain ⟨Cχ, hCχ, hχe⟩ := EntAux.exists_cut
  obtain ⟨K₂, hK₂, hfl⟩ := EntAux.flux_vel (EntAux.lo_pos hc) (EntAux.one_le_hi hc) hp hW
  obtain ⟨C₁, hC₁, hgr⟩ := crude_growth hc hp hW
  have hhi := EntAux.one_le_hi hc
  have hm := hc.m_pos
  set G : ℝ := 2 * Real.exp (2 * C₁) with hG
  have hG0 : 0 < G := by positivity
  have hKG : 0 ≤ K * (1 + G) := by positivity
  have hminv : 0 < c.m⁻¹ := inv_pos.mpr hm
  refine ⟨K * (1 + G) + c.m⁻¹ + 1, by linarith, ?_⟩
  intro t₀ T x₀ F A r f f₀ y ht₀ hT hF hf hb hy hE0
  have h : EntAux.Ctx c p W t₀ T x₀ F A r f f₀ y := ⟨hc, hp, hW, ht₀, hT, hF, hf, hb, hy⟩
  have hfin : ∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤
      2 * (1 + weightedEnt F y f t₀) * ENNReal.ofReal (Real.exp (2 * C₁ * (T - t₀))) := by
    intro t ht
    refine (hgr h le_rfl ht.1 ht.2).trans ?_
    gcongr
    exact ht.2
  have hMfin : 2 * (1 + weightedEnt F y f t₀) * ENNReal.ofReal (Real.exp (2 * C₁ * (T - t₀))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hE0.ne⟩))
      ENNReal.ofReal_ne_top
  refine ⟨⟨_, fun t ht => (hfin t ht).trans (ENNReal.ofReal_toReal hMfin).ge⟩, ?_⟩
  intro s t hs hst ht1 ht
  have hsI : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have hEs : weightedEnt F y f s ≠ ⊤ := ne_top_of_le_ne_top hMfin (hfin s hsI)
  have hM : ∀ q ∈ Icc s t, weightedEnt F y f q ≤ ENNReal.ofReal G * (1 + weightedEnt F y f s) := by
    intro q hq
    refine (hgr h hs hq.1 (hq.2.trans ht)).trans ?_
    have e1 : ENNReal.ofReal G = 2 * ENNReal.ofReal (Real.exp (2 * C₁)) := by
      rw [hG, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have e2 : ENNReal.ofReal (Real.exp (2 * C₁ * (q - s))) ≤ ENNReal.ofReal (Real.exp (2 * C₁)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [hq.1, hq.2]
    rw [e1, mul_right_comm]
    gcongr
  set M₁ : ℝ := (ENNReal.ofReal G * (1 + weightedEnt F y f s)).toReal with hM₁
  have hM₁e : ENNReal.ofReal M₁ = ENNReal.ofReal G * (1 + weightedEnt F y f s) :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hEs⟩))
  have hM₁0 : 0 ≤ M₁ := ENNReal.toReal_nonneg
  set K₃ : ℝ := 4 * Cχ * EntAux.hi c * K₂ with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  set err : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Cχ * M₁ * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) +
    K₃ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) with herr
  have hts : volume (Icc s t) ≤ 1 := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have key : ∀ n : ℕ, (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (wEnt F y f t z)) +
      ENNReal.ofReal c.m * (∫⁻ q in Icc s t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        entProd (fun v => f q (x, v))) ≤
      (weightedEnt F y f s + ENNReal.ofReal (K * (1 + G) * (t - s)) * (1 + weightedEnt F y f s)) + err n := by
    intro n
    have hL : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hL0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    obtain ⟨χ, hχ⟩ := hχe _ hL
    have hV : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have hY : ∀ q ∈ Icc s t, (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤ err n := by
      intro q hq
      have hqI : q ∈ Icc t₀ T := ⟨hs.trans hq.1, hq.2.trans ht⟩
      have hVp : 0 < (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos (by linarith) _
      have h1 := EntAux.flux_space h hqI hL hCχ (hχ.smooth.continuous_deriv le_rfl).measurable hχ.deriv_le
        hχ.deriv_zero (a := ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ))) ENNReal.ofReal_ne_top
        (b := K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) (by positivity) (by
          filter_upwards [EntAux.slice_adm h hqI] with x hx
          exact (hfl _ (EntAux.state_inBox h.ref h.good hqI _) _ hx).1 _ hV)
      refine h1.trans ?_
      have h2 : weightedEnt F y f q ≤ ENNReal.ofReal M₁ := by rw [hM₁e]; exact hM q hq
      have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hL0 _
      have h4 : Cχ / ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = Cχ * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
        have h5 : ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
          rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
        rw [h5]; ring
      calc _ ≤ ENNReal.ofReal (Cχ / ((n : ℝ) + 1)) * ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * ENNReal.ofReal M₁ +
            ENNReal.ofReal (4 * Cχ * EntAux.hi c * (K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)))) := by gcongr
        _ = err n := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), herr,
              ← ENNReal.ofReal_add (by positivity) (by positivity), h4]
            congr 1; ring
    have h2 := hcut h hχ hs hst ht hY
    have h3 : ENNReal.ofReal c.m * (∫⁻ q in Icc s t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        entProd (fun v => f q (x, v))) ≤
        ∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
      have hqI : q ∈ Icc t₀ T := ⟨hs.trans hq.1, hq.2.trans ht⟩
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ (setLIntegral_le_lintegral (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) _)
      refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
      gcongr
      rw [hχ.eq_one x hx, one_mul]
      exact (hF.box_θ q hqI _).1
    have h4 : (∫⁻ q in Icc s t, ENNReal.ofReal K * (1 + EntAux.entW F y f (EntAux.wt χ) q)) ≤
        ENNReal.ofReal (K * (1 + G) * (t - s)) * (1 + weightedEnt F y f s) := by
      calc _ ≤ ∫⁻ _ in Icc s t, ENNReal.ofReal K * (ENNReal.ofReal (1 + G) * (1 + weightedEnt F y f s)) := by
            refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
            gcongr
            calc 1 + EntAux.entW F y f (EntAux.wt χ) q ≤ 1 + ENNReal.ofReal G * (1 + weightedEnt F y f s) := by
                  gcongr
                  exact (EntAux.entW_le _ (EntAux.wt_le hχ) q).trans (hM q hq)
              _ ≤ 1 * (1 + weightedEnt F y f s) + ENNReal.ofReal G * (1 + weightedEnt F y f s) := by
                  gcongr
                  rw [one_mul]; exact le_self_add
              _ = _ := by rw [ENNReal.ofReal_add zero_le_one hG0.le, ENNReal.ofReal_one]; ring
        _ = _ := by
            rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hKG,
              ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ K)]
            ring
    calc _ ≤ EntAux.entW F y f (EntAux.wt χ) t + _ := add_le_add (EntAux.entW_ge hχ t) h3
      _ ≤ _ := h2
      _ ≤ (weightedEnt F y f s + ENNReal.ofReal (K * (1 + G) * (t - s)) * (1 + weightedEnt F y f s)) + err n * 1 := by
          gcongr
          · exact EntAux.entW_le _ (EntAux.wt_le hχ) s
          · rw [setLIntegral_const]
            gcongr
      _ = _ := by rw [mul_one]
  have hlim := EntAux.cut_limit (g := fun z => ENNReal.ofReal (wEnt F y f t z))
    (D := fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v))) (EntAux.entProd_meas hf.meas)
    (a := ENNReal.ofReal c.m) ENNReal.ofReal_ne_top (err := err)
    (EntAux.err_tendsto (by linarith : (0 : ℝ) < (p - 6) / 2) _ _) (s := s) (t := t) key
  refine le_trans (add_le_add le_rfl ?_) (hlim.trans (add_le_add le_rfl ?_))
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact inv_le_of_inv_le₀ hm (by linarith)
  · gcongr
    · linarith

end GasFollowsEuler
