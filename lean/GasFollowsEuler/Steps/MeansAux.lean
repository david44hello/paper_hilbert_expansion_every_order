-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_L1

public import Mathlib.Analysis.Real.Pi.Bounds

public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: Maxwellians and their parameters

The parameters of the local Maxwellian of a bounded gas lie in a set that is compact up to vacuum, and two Maxwellians that are
equal on a plane `v₁ = α` have the same temperature and the same mean velocity in the directions of the plane.
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Density, mean velocity and temperature. -/
abbrev Par := ℝ × Vec3 × ℝ

/-- The Maxwellian with the parameters `z`. -/
noncomputable def mx (z : Par) (v : Vec3) : ℝ := maxwellian z.1 z.2.1 z.2.2 v

/-- The parameters of `g`. -/
noncomputable def par (g : Vec3 → ℝ) : Par := (dens g, meanV g, tempV g)

/-- The bounds for the parameters of a function with a bound for its norm. -/
structure Adm (C : ℝ) (z : Par) : Prop where
  ρ0 : 0 ≤ z.1
  ρC : z.1 ≤ C
  UC : z.1 * ‖z.2.1‖ ≤ C
  θ0 : 0 ≤ z.2.2
  θC : z.1 * z.2.2 ≤ C
  low : z.1 ≤ C * Real.sqrt z.2.2 ^ 3

lemma Adm.θ_pos {C : ℝ} {z : Par} (h : Adm C z) (hρ : 0 < z.1) : 0 < z.2.2 := by
  rcases h.θ0.eq_or_lt with h0 | h0
  · have := h.low
    rw [← h0] at this
    simp at this
    linarith
  · exact h0

lemma isClosed_adm (C : ℝ) : IsClosed {z : Par | Adm C z} := by
  have : {z : Par | Adm C z} = {z : Par | 0 ≤ z.1} ∩ {z | z.1 ≤ C} ∩ {z | z.1 * ‖z.2.1‖ ≤ C} ∩ {z | 0 ≤ z.2.2} ∩
      {z | z.1 * z.2.2 ≤ C} ∩ {z | z.1 ≤ C * Real.sqrt z.2.2 ^ 3} := by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff]
    exact ⟨fun h => ⟨⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, h.6⟩, fun h => ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [this]
  refine ((((?_ : IsClosed _).inter ?_).inter ?_).inter ?_).inter ?_ |>.inter ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma mx_nonneg {z : Par} (h : 0 ≤ z.1) (h' : 0 ≤ z.2.2) (v : Vec3) : 0 ≤ mx z v := by
  unfold mx maxwellian; positivity

lemma mx_pos {z : Par} (h : 0 < z.1) (h' : 0 < z.2.2) (v : Vec3) : 0 < mx z v := maxwellian_pos h h' _ _

lemma tendsto_mx {z : ℕ → Par} {z' : Par} (h : Tendsto z atTop (𝓝 z')) (hθ : 0 < z'.2.2) (v : Vec3) :
    Tendsto (fun n => mx (z n) v) atTop (𝓝 (mx z' v)) := by
  have hc : ContinuousAt (fun z : Par => mx z v) z' := by
    unfold mx maxwellian
    have h1 : 2 * Real.pi * z'.2.2 ≠ 0 := by positivity
    have h2 : 2 * z'.2.2 ≠ 0 := by positivity
    refine (continuousAt_fst.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl h1))).mul ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
  exact hc.tendsto.comp h

/-- The values of a Maxwellian of low temperature are small away from its mean velocity. -/
lemma mx_le_of_dist {C δ : ℝ} {z : Par} (h : Adm C z) (hδ : 0 < δ) {v : Vec3} (hv : δ ≤ ‖v - z.2.1‖ ^ 2) :
    mx z v ≤ C * (2 * z.2.2 / δ) := by
  have hC : 0 ≤ C := h.ρ0.trans h.ρC
  rcases h.θ0.eq_or_lt with h0 | h0
  · unfold mx maxwellian
    rw [← h0]
    simp [Real.zero_rpow (by norm_num : (-(3:ℝ)/2) ≠ 0)]
  · unfold mx maxwellian
    set θ := z.2.2
    have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr h0
    have h1 : Real.sqrt θ ^ 3 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ 1 := by
      have e1 : Real.sqrt θ ^ 3 = θ ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
      rw [e1, Real.mul_rpow (by positivity) h0.le, neg_div]
      have e2 : θ ^ ((3 : ℝ) / 2) * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * θ ^ (-((3 : ℝ) / 2))) = (2 * Real.pi) ^ (-((3 : ℝ) / 2)) := by
        rw [Real.rpow_neg h0.le]
        field_simp
      rw [e2]
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      nlinarith [Real.pi_gt_three]
    have h2 : z.1 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ C := by
      calc z.1 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (C * Real.sqrt θ ^ 3) * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
            gcongr; exact h.low
        _ = C * (Real.sqrt θ ^ 3 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) := by ring
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    have h3 : Real.exp (-‖v - z.2.1‖ ^ 2 / (2 * θ)) ≤ 2 * θ / δ := by
      have hx : 0 < δ / (2 * θ) := by positivity
      have e3 : Real.exp (-‖v - z.2.1‖ ^ 2 / (2 * θ)) ≤ Real.exp (-(δ / (2 * θ))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        exact neg_le_neg (by gcongr)
      refine e3.trans ?_
      rw [Real.exp_neg]
      have e4 : δ / (2 * θ) ≤ Real.exp (δ / (2 * θ)) := by linarith [Real.add_one_le_exp (δ / (2 * θ))]
      calc (Real.exp (δ / (2 * θ)))⁻¹ ≤ (δ / (2 * θ))⁻¹ := inv_anti₀ hx e4
        _ = 2 * θ / δ := by rw [inv_div]
    exact mul_le_mul h2 h3 (Real.exp_pos _).le hC

/-- A sequence of parameters has a subsequence that converges to the parameters of a gas, or the values of the Maxwellians tend
to zero at all velocities with at most one exception. -/
lemma par_compact {C : ℝ} {z : ℕ → Par} (h : ∀ n, Adm C (z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ U₀ : Vec3, ∀ v ≠ U₀, Tendsto (fun n => mx (z (φ n)) v) atTop (𝓝 0)) ∨
        ∃ z' : Par, 0 < z'.1 ∧ 0 < z'.2.2 ∧ Adm C z' ∧ Tendsto (fun n => z (φ n)) atTop (𝓝 z')) := by
  have hC : 0 ≤ C := (h 0).ρ0.trans (h 0).ρC
  by_cases hpos : ∃ c > 0, ∃ᶠ n in atTop, c ≤ (z n).1
  · obtain ⟨c, hc, hfr⟩ := hpos
    let s : Set Par := {w : Par | Adm C w} ∩ {w : Par | c ≤ w.1}
    have hs : Bornology.IsBounded s := by
      refine (Metric.isBounded_closedBall (x := (0 : Par)) (r := C + C / c)).subset ?_
      intro w ⟨hw, hcw⟩
      replace hw : Adm C w := hw
      replace hcw : c ≤ w.1 := hcw
      have hw1 : 0 < w.1 := hc.trans_le hcw
      have hq : 0 ≤ C / c := by positivity
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ?_ ?_)
      · rw [Real.norm_of_nonneg hw.ρ0]; linarith [hw.ρC]
      · have : ‖w.2.1‖ ≤ C / c := by
          rw [le_div_iff₀ hc]
          nlinarith [hw.UC, norm_nonneg w.2.1]
        linarith
      · rw [Real.norm_of_nonneg hw.θ0]
        have : w.2.2 ≤ C / c := by
          rw [le_div_iff₀ hc]
          nlinarith [hw.θC, hw.θ0]
        linarith
    obtain ⟨z', hz', φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded hs (x := z) (hfr.mono fun n hn => ⟨h n, hn⟩)
    have hcl2 : IsClosed {w : Par | c ≤ w.1} := isClosed_le continuous_const continuous_fst
    have hcl : IsClosed s := (isClosed_adm C).inter hcl2
    rw [hcl.closure_eq] at hz'
    have h1 : 0 < z'.1 := hc.trans_le hz'.2
    exact ⟨φ, hφ, Or.inr ⟨z', h1, hz'.1.θ_pos h1, hz'.1, hlim⟩⟩
  · push Not at hpos
    have hρ : Tendsto (fun n => (z n).1) atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h n).ρ0, fun a ha => ?_⟩
      have := hpos a ha
      simpa [Filter.not_frequently] using this
    by_cases hth : ∃ c > 0, ∃ᶠ n in atTop, c ≤ (z n).2.2
    · obtain ⟨c, hc, hfr⟩ := hth
      obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hfr
      refine ⟨φ, hφ, Or.inl ⟨0, fun v _ => ?_⟩⟩
      have hlim : Tendsto (fun n => (z (φ n)).1 * (2 * Real.pi * c) ^ (-(3 : ℝ) / 2)) atTop (𝓝 0) := by
        simpa using (hρ.comp hφ.tendsto_atTop).mul_const ((2 * Real.pi * c) ^ (-(3 : ℝ) / 2))
      refine squeeze_zero (fun n => mx_nonneg (h _).ρ0 (h _).θ0 v) (fun n => ?_) hlim
      unfold mx maxwellian
      have h1 : Real.exp (-‖v - (z (φ n)).2.1‖ ^ 2 / (2 * (z (φ n)).2.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := (h (φ n)).θ0
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (v - (z (φ n)).2.1)]) (by positivity)
      have h2 : (2 * Real.pi * (z (φ n)).2.2) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * c) ^ (-(3 : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        gcongr
        exact hφc n
      have h3 := (h (φ n)).ρ0
      calc _ ≤ (z (φ n)).1 * (2 * Real.pi * c) ^ (-(3 : ℝ) / 2) * 1 := by gcongr
        _ = _ := mul_one _
    · push Not at hth
      have hθ : Tendsto (fun n => (z n).2.2) atTop (𝓝 0) := by
        rw [tendsto_order]
        refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h n).θ0, fun a ha => ?_⟩
        have := hth a ha
        simpa [Filter.not_frequently] using this
      have key : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : Vec3) (δ : ℝ), 0 < δ →
          (∀ᶠ n in atTop, δ ≤ ‖v - (z (φ n)).2.1‖ ^ 2) → Tendsto (fun n => mx (z (φ n)) v) atTop (𝓝 0) := by
        intro φ hφ v δ hδ hev
        have hlim : Tendsto (fun n => C * (2 * (z (φ n)).2.2 / δ)) atTop (𝓝 0) := by
          simpa using (((hθ.comp hφ.tendsto_atTop).const_mul 2).div_const δ).const_mul C
        refine squeeze_zero' (Eventually.of_forall fun n => mx_nonneg (h _).ρ0 (h _).θ0 v) ?_ hlim
        filter_upwards [hev] with n hn
        exact mx_le_of_dist (h _) hδ hn
      by_cases hU : ∃ R : ℝ, ∃ᶠ n in atTop, ‖(z n).2.1‖ ≤ R
      · obtain ⟨R, hfr⟩ := hU
        obtain ⟨U₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
          (Metric.isBounded_closedBall (x := (0 : Vec3)) (r := R)) (x := fun n => (z n).2.1)
          (hfr.mono fun n hn => by simpa using hn)
        refine ⟨φ, hφ, Or.inl ⟨U₀, fun v hv => ?_⟩⟩
        have hd : 0 < ‖v - U₀‖ ^ 2 := by
          have : 0 < ‖v - U₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
          positivity
        have hl : Tendsto (fun n => ‖v - (z (φ n)).2.1‖ ^ 2) atTop (𝓝 (‖v - U₀‖ ^ 2)) :=
          ((tendsto_const_nhds.sub hlim).norm).pow 2
        refine key φ hφ v (‖v - U₀‖ ^ 2 / 2) (by positivity) ?_
        filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hd))] with n hn using hn.le
      · push Not at hU
        refine ⟨id, strictMono_id, Or.inl ⟨0, fun v _ => key id strictMono_id v 1 one_pos ?_⟩⟩
        have := hU (‖v‖ + 1)
        filter_upwards [this] with n hn
        have h1 : 1 ≤ ‖v - (z n).2.1‖ := by
          have := norm_sub_norm_le (z n).2.1 v
          rw [norm_sub_rev] at this
          linarith
        simp only [id]
        nlinarith

/-- Fatou's lemma for the distance of the square roots. -/
lemma fatou_sq {ε : ℝ≥0∞} {g N : ℕ → Vec3 → ℝ} {G M : Vec3 → ℝ} (hg : ∀ n, Measurable (g n)) (hN : ∀ n, Measurable (N n))
    (hgG : ∀ᵐ v, Tendsto (fun n => Real.sqrt (g n v)) atTop (𝓝 (Real.sqrt (G v))))
    (hNM : ∀ᵐ v, Tendsto (fun n => Real.sqrt (N n v)) atTop (𝓝 (Real.sqrt (M v))))
    (hε : ∃ᶠ n in atTop, (∫⁻ v, ENNReal.ofReal ((Real.sqrt (g n v) - Real.sqrt (N n v)) ^ 2)) ≤ ε) :
    (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2)) ≤ ε := by
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop hε
  calc (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2))
      ≤ ∫⁻ v, liminf (fun n => ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgG, hNM] with v h1 h2
        have h3 : Tendsto (fun n => ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop
            (𝓝 (ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp (((h1.sub h2).pow 2).comp hφ.tendsto_atTop)
        exact h3.liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ v, ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        exact (((hg _).sqrt.sub (hN _).sqrt).pow_const 2).ennreal_ofReal
    _ ≤ ε := by
        refine (liminf_le_liminf (Eventually.of_forall hφε)).trans ?_
        simp

/-- The integral of a Maxwellian. -/
lemma lintegral_mx {z : Par} (hρ : 0 ≤ z.1) (hθ : 0 < z.2.2) : (∫⁻ v, ENNReal.ofReal (mx z v)) = ENNReal.ofReal z.1 := by
  have hi : Integrable (mx z) := by
    have h0 : Integrable (fun v : Vec3 => Real.exp (-(1 / (2 * z.2.2)) * ‖v‖ ^ 2)) volume :=
      integrable_exp_neg_mul_sq_vec3 (by positivity)
    have h1 := (h0.comp_sub_right z.2.1).const_mul (z.1 * (2 * Real.pi * z.2.2) ^ (-(3 : ℝ) / 2))
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [mx, maxwellian]
    congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => mx_nonneg hρ hθ.le v)]
  congr 1
  exact integral_maxwellian hθ _

end GasFollowsEuler.MeansAux
