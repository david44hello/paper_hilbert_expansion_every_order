-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxC

@[expose] public section

/-!
# The inverse of the linearized operator

An a priori bound for solutions of `𝓛_M f = ψ` that are orthogonal to the invariants, and their existence by a damped
iteration.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

lemma one_le_wpow {m : ℝ} (hm : 0 ≤ m) (v : Vec3) : 1 ≤ ang v ^ m := Real.one_le_rpow (one_le_ang v) hm

lemma measurable_gain {f : Vec3 → ℝ} (hf : Measurable f) : Measurable (gain f) :=
  (measurable_nu.mul hf).sub (measurable_linL continuous_stdGas.measurable hf)

/-- The gain operator divided by the collision frequency. -/
lemma gain_est (H : CitedInputs) {m : ℝ} (hm : 2 < m) : ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧ ∀ (V U : ℝ) (f : Vec3 → ℝ),
    Gr m V f → 0 < U → energy f ≤ U ^ 2 → Gr m (q * V + C * U) (fun v => gain f v / nu stdGas v) := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨q, R, hq0, hq1, _, hfar⟩ := gain_far hm
  obtain ⟨C, hC, hnear⟩ := gain_near H hm0 R
  obtain ⟨c, hc, hcn⟩ := nu_lower
  refine ⟨q, C / c, hq0, hq1, by positivity, fun V U f hf hU hE => ⟨(measurable_gain hf.meas).div measurable_nu, fun v => ?_⟩⟩
  have hn := nu_pos v
  have hV := hf.nonneg
  have hw := wpos m v
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  rcases le_total R ‖v‖ with hv | hv
  · refine (hfar V f hf v hv).trans ?_
    have : 0 ≤ C / c * U * ang v ^ m * nu stdGas v := by positivity
    nlinarith
  · refine (hnear V U f hf hU hE v hv).trans ?_
    have h1 : c ≤ nu stdGas v := le_trans (by nlinarith [one_le_ang v]) (hcn v)
    have h2 := one_le_wpow hm0 v
    have h3 : 0 ≤ q * V * ang v ^ m * nu stdGas v := by positivity
    calc C * U = C / c * U * 1 * c := by field_simp
      _ ≤ C / c * U * ang v ^ m * nu stdGas v := by gcongr
      _ ≤ _ := by nlinarith

/-- **The a priori bound.** -/
lemma apriori (H : CitedInputs) {m : ℝ} (hm : 2 < m) : ∃ C : ℝ, 0 < C ∧ ∀ (K B : ℝ) (f : Vec3 → ℝ), Gr m K f → 0 < B →
    OrthInv stdGas f → (∀ v, |linL stdGas f v| ≤ B * ang v ^ (m + 1)) → Gr m (C * B) f := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨q, C, hq0, hq1, hC, hgain⟩ := gain_est H hm
  obtain ⟨c₁, hc₁, hgap⟩ := gap H
  obtain ⟨c, hc, hcn⟩ := nu_lower
  set S := avg (fun v => ang v ^ m * ang v ^ (m + 1)) with hS
  have hS0 : 0 ≤ S := avg_nonneg fun v => (mul_pos (wpos _ v) (wpos _ v)).le
  set s := S / c / c₁ ^ 2 + 1 with hs
  have hs0 : 0 < s := by positivity
  set D := C * s + 1 / c with hD
  have hD0 : 0 < D := by positivity
  have h1q : 0 < 1 - q := by linarith
  refine ⟨D / (1 - q), by positivity, fun K B f hf hB ho hL => ?_⟩
  obtain ⟨N, hN⟩ := gr_energy hf
  obtain ⟨C', _, hC'⟩ := gr_linL hm0
  have hLm := (hC' K f hf).meas
  have hLg : Gr (m + 1) B (linL stdGas f) := ⟨hLm, hL⟩
  have hdiv : Gr m (B / c) (fun v => linL stdGas f v / nu stdGas v) := gr_div_nu hc hcn hLg
  have hsq : Gr (m + (m + 1)) (B / c * B) (fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) := hdiv.mul hLg
  -- the energy
  have hE : energy f ≤ (s * B) ^ 2 := by
    have h1 := hgap m K f hm0 hf ho
    have g1 := hN.smul (c₁ / 2)
    have g2 := hsq.smul (1 / (2 * c₁))
    have g3 := (g1.up (show 1 + (m + m) ≤ m + (m + 1) by linarith)).add g2
    have h2 := avg_mono_le (hf.mul hLg) g3 (by linarith) (by linarith) (fun v => by
      have hn := nu_pos v
      set l := linL stdGas f v
      set n := nu stdGas v
      have h3 : 0 ≤ 1 / (2 * c₁ * n) * (c₁ * n * f v - l) ^ 2 := by positivity
      have h4 : 1 / (2 * c₁ * n) * (c₁ * n * f v - l) ^ 2 =
          c₁ / 2 * (n * f v ^ 2) + 1 / (2 * c₁) * (l / n * l) - f v * l := by
        field_simp
        ring
      linarith)
    rw [avg_add g1 g2 (by linarith) (by linarith), avg_smul, avg_smul] at h2
    have h3 : avg (fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) ≤ B ^ 2 / c * S := by
      rw [hS, ← avg_smul]
      refine avg_mono_le hsq (((gr_pow m).mul (gr_pow (m + 1))).smul _) (by linarith) (by linarith) fun v => ?_
      refine (le_abs_self _).trans ((amul (hdiv.bd v) (hLg.bd v)).trans (le_of_eq ?_))
      field_simp
    change c₁ * energy f ≤ _ at h1
    change _ ≤ c₁ / 2 * energy f + _ at h2
    have h4 : 1 / (2 * c₁) * avg (fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) ≤ 1 / (2 * c₁) * (B ^ 2 / c * S) := by
      gcongr
    have h5 : energy f ≤ S / c / c₁ ^ 2 * B ^ 2 := by
      have h6 : c₁ / 2 * energy f ≤ 1 / (2 * c₁) * (B ^ 2 / c * S) := by linarith
      have h7 : 1 / (2 * c₁) * (B ^ 2 / c * S) = c₁ / 2 * (S / c / c₁ ^ 2 * B ^ 2) := by field_simp
      rw [h7] at h6
      exact le_of_mul_le_mul_left h6 (by positivity)
    refine h5.trans ?_
    rw [mul_pow]
    have h8 : 0 ≤ S / c / c₁ ^ 2 := by positivity
    have : S / c / c₁ ^ 2 ≤ s ^ 2 := by rw [hs]; nlinarith
    gcongr
  -- one step of the improvement
  have hstep : ∀ V, Gr m V f → Gr m (q * V + D * B) f := by
    intro V hV
    have h1 := (hgain V (s * B) f hV (by positivity) hE).add hdiv
    have e : (fun v => gain f v / nu stdGas v + linL stdGas f v / nu stdGas v) = f := by
      funext v
      have := (nu_pos v).ne'
      unfold gain
      field_simp
      ring
    rw [e] at h1
    refine h1.mono (le_of_eq ?_)
    rw [hD]
    field_simp
    ring
  have hiter : ∀ n : ℕ, Gr m (q ^ n * K + D / (1 - q) * B) f := by
    intro n
    induction n with
    | zero =>
      refine hf.mono ?_
      have : 0 ≤ D / (1 - q) * B := by positivity
      rw [pow_zero, one_mul]
      linarith
    | succ n ih =>
      refine (hstep _ ih).mono (le_of_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  refine ⟨hf.meas, fun v => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (q ^ n * K + D / (1 - q) * B) * ang v ^ m) atTop
      (𝓝 ((0 * K + D / (1 - q) * B) * ang v ^ m)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const K).add_const _).mul_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto' hlim fun n => (hiter n).bd v

/-! ### Existence -/

lemma orth_comb {m n K L : ℝ} {f g : Vec3 → ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hf : Gr m K f) (hg : Gr n L g)
    (of : OrthInv stdGas f) (og : OrthInv stdGas g) (a : ℝ) : OrthInv stdGas (fun v => f v - a * g v) := by
  rw [orth_iff] at of og ⊢
  obtain ⟨f0, f1, f2⟩ := of
  obtain ⟨g0, g1, g2⟩ := og
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [avg_sub hf (hg.smul a) hm hn, avg_smul, f0, g0]
    ring
  · rw [avg_congr (g := fun v => f v * v i - a * (g v * v i)) (fun v => by ring),
      avg_sub (hf.mul (gr_coord i)) ((hg.mul (gr_coord i)).smul a) (by linarith) (by linarith), avg_smul, f1, g1]
    ring
  · rw [avg_congr (g := fun v => f v * ‖v‖ ^ 2 - a * (g v * ‖v‖ ^ 2)) (fun v => by ring),
      avg_sub (hf.mul gr_sq) ((hg.mul gr_sq).smul a) (by linarith) (by linarith), avg_smul, f2, g2]
    ring

lemma orth_smul {f : Vec3 → ℝ} (of : OrthInv stdGas f) (a : ℝ) : OrthInv stdGas (fun v => a * f v) := by
  rw [orth_iff] at of ⊢
  obtain ⟨f0, f1, f2⟩ := of
  refine ⟨by rw [avg_smul, f0, mul_zero], fun i => ?_, ?_⟩
  · rw [avg_congr (g := fun v => a * (f v * v i)) (fun v => by ring), avg_smul, f1, mul_zero]
  · rw [avg_congr (g := fun v => a * (f v * ‖v‖ ^ 2)) (fun v => by ring), avg_smul, f2, mul_zero]

/-- One step of the damped iteration. -/
noncomputable def step (a : ℝ) (f : Vec3 → ℝ) (v : Vec3) : ℝ := f v - a * (linL stdGas f v / nu stdGas v)

lemma step_eq (a : ℝ) (f : Vec3 → ℝ) : step a f = fun v => (1 - a) * f v + a * (gain f v / nu stdGas v) := by
  funext v
  have := (nu_pos v).ne'
  unfold step gain
  field_simp
  ring

lemma energy_step {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (a : ℝ) :
    energy (step a f) = energy f - 2 * a * avg (fun v => f v * linL stdGas f v) +
      a ^ 2 * avg (fun v => linL stdGas f v ^ 2 / nu stdGas v) := by
  obtain ⟨N, hN⟩ := gr_energy hf
  obtain ⟨C, _, hC⟩ := gr_linL hm
  obtain ⟨c, hc, hcn⟩ := nu_lower
  have hL := hC K f hf
  have g1 := (hf.mul hL).smul (2 * a)
  have g2 := ((gr_div_nu hc hcn hL).mul hL).smul (a ^ 2)
  have e2 : avg (fun v => linL stdGas f v ^ 2 / nu stdGas v) = avg (fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) :=
    avg_congr fun v => by ring
  unfold energy
  rw [e2, ← avg_smul, ← avg_smul, ← avg_sub hN g1 (by linarith) (by linarith),
    ← avg_add ((hN.up (show 1 + (m + m) ≤ m + (m + 1) by linarith)).sub g1) g2 (by linarith) (by linarith)]
  refine avg_congr fun v => ?_
  have := (nu_pos v).ne'
  unfold step
  field_simp
  ring

/-- The functions on which the iteration acts. -/
def Ball (m A t : ℝ) (f : Vec3 → ℝ) : Prop :=
  Gr m (A * t) f ∧ OrthInv stdGas (fun v => nu stdGas v * f v) ∧ energy f ≤ t ^ 2

lemma contraction (H : CitedInputs) {m : ℝ} (hm : 2 < m) : ∃ a r A : ℝ, 0 < a ∧ 0 < r ∧ r < 1 ∧ 1 ≤ A ∧
    ∀ t : ℝ, 0 < t → ∀ f : Vec3 → ℝ, Ball m A t f → Ball m A (r * t) (step a f) := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨c, hc, hgap⟩ := gap_centered H
  obtain ⟨q, C, hq0, hq1, hC, hgain⟩ := gain_est H hm
  set a := min 1 (c / 16) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hac : 16 * a ≤ c := by have : a ≤ c / 16 := min_le_right _ _; linarith
  set b := 1 - a + a * q with hb
  have hb0 : 0 < b := by rw [hb]; have : 0 < a * q := by positivity
                         linarith
  have hb1 : b < 1 := by rw [hb]; nlinarith
  set s := max b (1 - a * c) with hs
  have hac0 : 0 < a * c := by positivity
  have hs1 : s < 1 := max_lt hb1 (by linarith)
  have hbs : b ≤ s := le_max_left _ _
  have hcs : 1 - a * c ≤ s := le_max_right _ _
  set r := (1 + s) / 2 with hr
  have hbr : 0 < r - b := by rw [hr]; linarith
  have hcr : 1 - a * c ≤ r ^ 2 := by rw [hr]; nlinarith [sq_nonneg (1 - s)]
  set A := 1 + a * C / (r - b) with hA
  have hA1 : 1 ≤ A := by rw [hA]; have : 0 ≤ a * C / (r - b) := by positivity
                         linarith
  have hAv : (1 - a) * A + a * (q * A + C) ≤ A * r := by
    have : (r - b) * A = (r - b) + a * C := by rw [hA]; field_simp
    have h2 : (1 - a) * A + a * (q * A + C) = b * A + a * C := by rw [hb]; ring
    rw [h2]
    linarith
  refine ⟨a, r, A, ha0, by linarith, by rw [hr]; linarith, hA1, fun t ht f hf => ?_⟩
  obtain ⟨hg, ho, hE⟩ := hf
  have hgE := energy_nonneg f
  obtain ⟨N, _, hN⟩ := gr_nu
  obtain ⟨C', _, hC'⟩ := gr_linL hm0
  refine ⟨?_, ?_, ?_⟩
  · rw [step_eq]
    have h1 := (hg.smul (1 - a)).add ((hgain _ t f hg ht hE).smul a)
    refine h1.mono ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - a), abs_of_pos ha0]
    calc _ = ((1 - a) * A + a * (q * A + C)) * t := by ring
      _ ≤ A * r * t := by gcongr
      _ = _ := by ring
  · have h1 := orth_comb (by linarith) (by linarith) (hN.mul hg) (hC' _ f hg) ho (range_orth hm0 hg) a
    convert h1 using 2 with v
    have := (nu_pos v).ne'
    unfold step
    field_simp
  · rw [energy_step hm0 hg]
    have h1 := hgap m _ f hm.le hg ho
    have h2 := residual_le hm0 hg
    calc _ ≤ energy f - 2 * a * (c * energy f) + a ^ 2 * (16 * energy f) := by gcongr
      _ ≤ (1 - a * c) * energy f := by nlinarith [mul_nonneg ha0.le hgE]
      _ ≤ r ^ 2 * t ^ 2 := by
        refine mul_le_mul hcr hE hgE (sq_nonneg _)
      _ = _ := by ring

/-- The iteration. -/
noncomputable def iter (a : ℝ) (f : Vec3 → ℝ) : ℕ → Vec3 → ℝ
  | 0 => f
  | n + 1 => step a (iter a f n)

/-- The equation has a solution of the growth `⟨v⟩^m`. -/
lemma exists_sol (H : CitedInputs) {m : ℝ} (hm : 2 < m) {B : ℝ} {ψ : Vec3 → ℝ} (hψ : Gr (m + 1) B ψ) (ho : OrthInv stdGas ψ) :
    ∃ (K : ℝ) (χ : Vec3 → ℝ), Gr m K χ ∧ OrthInv stdGas χ ∧ ∀ v, linL stdGas χ v = ψ v := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨a, r, A, ha, hr0, hr1, hA, hstep⟩ := contraction H hm
  obtain ⟨c, hc, hcn⟩ := nu_lower
  obtain ⟨CL, hCL, hL⟩ := gr_linL hm0
  set f : Vec3 → ℝ := fun v => a * (ψ v / nu stdGas v) with hf
  have hfg : Gr m (|a| * (B / c)) f := (gr_div_nu hc hcn hψ).smul a
  have hB := hψ.nonneg
  set t := 1 + energy f + |a| * (B / c) with ht
  have hE := energy_nonneg f
  have hfK := hfg.nonneg
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have hf0 : Ball m A t f := by
    refine ⟨hfg.mono ?_, ?_, ?_⟩
    · have h1 : |a| * (B / c) ≤ t := by rw [ht]; linarith
      nlinarith
    · convert orth_smul ho a using 2 with v
      have := (nu_pos v).ne'
      rw [hf]
      field_simp
    · have h1 : energy f ≤ t := by rw [ht]; linarith
      nlinarith
  have hball : ∀ n, Ball m A (r ^ n * t) (iter a f n) := by
    intro n
    induction n with
    | zero => simpa [iter] using hf0
    | succ n ih =>
      have h := hstep (r ^ n * t) (by positivity) _ ih
      rw [iter, pow_succ', mul_assoc]
      exact h
  have hgr (n : ℕ) : Gr m (A * (r ^ n * t)) (iter a f n) := (hball n).1
  have h1r : 0 < 1 - r := by linarith
  have hgeo (w : ℝ) : HasSum (fun n : ℕ => A * (r ^ n * t) * w) (A * ((1 - r)⁻¹ * t) * w) :=
    (((hasSum_geometric_of_lt_one hr0.le hr1).mul_right t).mul_left A).mul_right w
  have hsum (v : Vec3) : Summable (fun n => iter a f n v) :=
    Summable.of_norm_bounded (hgeo (ang v ^ m)).summable fun n => (hgr n).bd v
  set χ : Vec3 → ℝ := fun v => ∑' n, iter a f n v with hχ
  set S : ℕ → Vec3 → ℝ := fun N v => ∑ n ∈ Finset.range N, iter a f n v with hS
  have hSm (N : ℕ) : Measurable (S N) := Finset.measurable_fun_sum _ fun n _ => (hgr n).meas
  have hχm : Measurable χ := measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.mpr fun v => (hsum v).hasSum.tendsto_sum_nat)
  -- the tail of the series
  have htail (N : ℕ) : Gr m (r ^ N * (A * ((1 - r)⁻¹ * t))) (fun v => χ v - S N v) := by
    refine ⟨hχm.sub (hSm N), fun v => ?_⟩
    have e : χ v - S N v = ∑' n, iter a f (n + N) v := by
      rw [hχ, hS]
      simp only
      rw [← (hsum v).sum_add_tsum_nat_add N]
      ring
    rw [e, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((hgeo (ang v ^ m)).mul_left (r ^ N)) (fun n => ?_) |>.trans (le_of_eq (by ring))
    refine ((hgr (n + N)).bd v).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  have hχg : Gr m (r ^ 0 * (A * ((1 - r)⁻¹ * t))) χ := by
    have := htail 0
    simpa [hS] using this
  have hSg (N : ℕ) : ∃ K, Gr m K (S N) := by
    have := hχg.sub (htail N)
    refine ⟨_, by simpa only [sub_sub_cancel] using this⟩
  -- the equation for the partial sums
  have htel (N : ℕ) (v : Vec3) : a * linL stdGas (S N) v = nu stdGas v * (f v - iter a f N v) := by
    induction N with
    | zero =>
      have e : S 0 = inv 0 0 0 := by funext v; simp [hS, inv]
      rw [e, linL_inv]
      simp [iter]
    | succ N ih =>
      obtain ⟨K, hK⟩ := hSg N
      have e : S (N + 1) = fun v => 1 * S N v + 1 * iter a f N v := by
        funext v
        rw [hS]
        simp only [Finset.sum_range_succ]
        ring
      rw [e, linL_comb hm0 hK.meas (hgr N).meas hK.bd (hgr N).bd, one_mul, one_mul, mul_add, ih, iter]
      have := (nu_pos v).ne'
      unfold step
      field_simp
      ring
  have heq (v : Vec3) : linL stdGas χ v = ψ v := by
    have h0 : Tendsto (fun N : ℕ => r ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h1 : Tendsto (fun N => linL stdGas χ v - linL stdGas (S N) v) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => CL * (r ^ N * (A * ((1 - r)⁻¹ * t))) * ang v ^ (m + 1)) (fun N => ?_) ?_
      · obtain ⟨K, hK⟩ := hSg N
        rw [← linL_sub hm0 hχg hK, Real.norm_eq_abs]
        exact (hL _ _ (htail N)).bd v
      · have := ((h0.mul_const (A * ((1 - r)⁻¹ * t))).const_mul CL).mul_const (ang v ^ (m + 1))
        simpa using this
    have h2 : Tendsto (fun N => iter a f N v) atTop (𝓝 0) := (hsum v).tendsto_atTop_zero
    have h3 : Tendsto (fun N => linL stdGas (S N) v) atTop (𝓝 (ψ v)) := by
      have h4 : Tendsto (fun N => nu stdGas v / a * (f v - iter a f N v)) atTop (𝓝 (nu stdGas v / a * (f v - 0))) :=
        (tendsto_const_nhds.sub h2).const_mul _
      have h5 : nu stdGas v / a * (f v - 0) = ψ v := by
        have := (nu_pos v).ne'
        rw [hf]
        field_simp
        ring
      rw [h5] at h4
      refine h4.congr fun N => ?_
      have := htel N v
      field_simp
      linarith
    have h4 : Tendsto (fun N => linL stdGas χ v - linL stdGas (S N) v) atTop (𝓝 (linL stdGas χ v - ψ v)) :=
      tendsto_const_nhds.sub h3
    have := tendsto_nhds_unique h1 h4
    linarith
  have hp : Gr m _ (proj χ) := (gr_inv (avg χ - 3 * cD χ) (fun i => avg (fun v => χ v * v i)) (cD χ)).up hm.le
  refine ⟨_, _, hχg.sub hp, orth_proj hm0 hχg, fun v => ?_⟩
  rw [linL_sub hm0 hχg hp]
  unfold proj
  rw [linL_inv, sub_zero, heq]

end GasFollowsEuler.LinInv
