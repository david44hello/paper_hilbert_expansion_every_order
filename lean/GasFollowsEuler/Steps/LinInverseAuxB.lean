-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAux

public import BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

/-!
# The energy of the linearized operator

The weak form of `𝓛_M` for functions of polynomial growth, the orthogonality of its range to the invariants, and the
spectral gap.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

/-! ### Collision integrals with the weight `M M_*` -/

/-- A growth bound at the points of a collision. -/
def CB (k K : ℝ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) : Prop :=
  Meas4 Φ ∧ ∀ (v w : Vec3) (σ : Sphere2), |Φ v w (vPost v w σ.1) (wPost v w σ.1)| ≤ K * (ang v * ang w) ^ k

/-- The function under the integral. -/
noncomputable def mm (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) : Vec3 → Vec3 → Vec3 → Vec3 → ℝ :=
  fun v w v' w' => stdGas v * stdGas w * Φ v w v' w'

/-- `∫ |v - w| M M_* Φ(v, w, v', w') dσ dw dv`. -/
noncomputable def J (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) : ℝ := ∫ q, collI (mm Φ) q ∂collMeasure

lemma mm_int {k K : ℝ} (hk : 0 ≤ k) {Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h : CB k K Φ) :
    Meas4 (mm Φ) ∧ Integrable (collI (mm Φ)) collMeasure := by
  have hs := continuous_stdGas.measurable
  have hm : Meas4 (mm Φ) :=
    ((hs.comp (measurable_fst.comp measurable_fst)).mul (hs.comp (measurable_snd.comp measurable_fst))).mul h.1
  refine ⟨hm, ?_⟩
  have g : Gr (k + 1) 1 (fun v => ang v ^ (k + 1)) := ⟨(continuous_ang_rpow _).measurable, fun v => by
    rw [abs_of_pos (wpos _ v), one_mul]⟩
  have hi := g.int (by linarith)
  refine (((hi.mul_prod hi).comp_fst sphereProb).const_mul (2 * K)).mono' (measurable_collI hm).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have a1 := ang_pos q.1.1
  have a2 := ang_pos q.1.2
  have b1 := stdGas_pos q.1.1
  have b2 := stdGas_pos q.1.2
  have hb := h.2 q.1.1 q.1.2 q.2
  rw [Real.norm_eq_abs, collI, mm, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_pos b1, abs_of_pos b2]
  calc _ ≤ 2 * (ang q.1.1 * ang q.1.2) * (stdGas q.1.1 * stdGas q.1.2 * (K * (ang q.1.1 * ang q.1.2) ^ k)) := by
        gcongr
        exact norm_sub_le_ang _ _
    _ = _ := by
        rw [Real.mul_rpow a1.le a2.le, Real.rpow_add_one a1.ne', Real.rpow_add_one a2.ne']
        ring

lemma J_swap {k K : ℝ} (hk : 0 ≤ k) {Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h : CB k K Φ) :
    J (fun v w v' w' => Φ w v w' v') = J Φ := by
  obtain ⟨hm, hi⟩ := mm_int hk h
  unfold J
  rw [← (coll_swap hm hi).2]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [collI, mm]
  ring

lemma J_exch {k K : ℝ} (hk : 0 ≤ k) {Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h : CB k K Φ) :
    J (fun v w v' w' => Φ v' w' v w) = J Φ := by
  obtain ⟨hm, hi⟩ := mm_int hk h
  unfold J
  rw [← (coll_exchange hm hi).2]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have := maxwellian_mul_post 1 1 0 q.1.1 q.1.2 q.2
  simp only [collI, mm]
  unfold stdGas
  rw [this]

lemma CB.swap {k K : ℝ} {Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h : CB k K Φ) :
    CB k K (fun v w v' w' => Φ w v w' v') := by
  refine ⟨h.1.comp (by fun_prop : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ((p.1.2, p.1.1), (p.2.2, p.2.1)))),
    fun v w σ => ?_⟩
  have hσ : ‖σ.1‖ = 1 := by simp [Sphere2]
  have := h.2 w v ⟨-σ.1, by simp [Sphere2]⟩
  have e1 : vPost w v (-σ.1) = wPost v w σ.1 := by
    unfold vPost wPost
    rw [norm_sub_rev w v, add_comm w v, smul_neg]
    exact (sub_eq_add_neg _ _).symm
  have e2 : wPost w v (-σ.1) = vPost v w σ.1 := by
    unfold vPost wPost
    rw [norm_sub_rev w v, add_comm w v, smul_neg, sub_neg_eq_add]
  simp only [e1, e2] at this
  rwa [mul_comm (ang w)] at this

lemma J_lin4 {k K₁ K₂ K₃ K₄ : ℝ} (hk : 0 ≤ k) {Φ Φ₁ Φ₂ Φ₃ Φ₄ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h₁ : CB k K₁ Φ₁)
    (h₂ : CB k K₂ Φ₂) (h₃ : CB k K₃ Φ₃) (h₄ : CB k K₄ Φ₄) (x₁ x₂ x₃ x₄ : ℝ)
    (h : ∀ v w (σ : Sphere2), Φ v w (vPost v w σ.1) (wPost v w σ.1) = x₁ * Φ₁ v w (vPost v w σ.1) (wPost v w σ.1) +
      x₂ * Φ₂ v w (vPost v w σ.1) (wPost v w σ.1) + x₃ * Φ₃ v w (vPost v w σ.1) (wPost v w σ.1) +
      x₄ * Φ₄ v w (vPost v w σ.1) (wPost v w σ.1)) :
    J Φ = x₁ * J Φ₁ + x₂ * J Φ₂ + x₃ * J Φ₃ + x₄ * J Φ₄ := by
  unfold J
  refine int_comb4 (mm_int hk h₁).2 (mm_int hk h₂).2 (mm_int hk h₃).2 (mm_int hk h₄).2 x₁ x₂ x₃ x₄ fun q => ?_
  simp only [collI, mm]
  rw [h]
  ring

/-! ### Bounds at the points of a collision -/

lemma post_bd {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v w : Vec3) (σ : Sphere2) :
    |f (vPost v w σ.1)| ≤ K * (ang v * ang w) ^ m ∧ |f (wPost v w σ.1)| ≤ K * (ang v * ang w) ^ m ∧
      |f v| ≤ K * (ang v * ang w) ^ m ∧ |f w| ≤ K * (ang v * ang w) ^ m := by
  have hv := one_le_ang v
  have hw := one_le_ang w
  have hK := hf.nonneg
  have hle : ∀ x : Vec3, ang x ≤ ang v * ang w → |f x| ≤ K * (ang v * ang w) ^ m := by
    intro x hx
    refine (hf.bd x).trans ?_
    have := (ang_pos x).le
    gcongr
  exact ⟨hle _ (ang_vPost_le v w σ), hle _ (ang_wPost_le v w σ), hle v (by nlinarith), hle w (by nlinarith)⟩

lemma cb_diff {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) :
    CB m (4 * K) (fun v w v' w' => f v' + f w' - f v - f w) := by
  obtain ⟨p1, p2, p3, p4⟩ := meas4_comp hf.meas
  refine ⟨((p3.add p4).sub p1).sub p2, fun v w σ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := post_bd hm hf v w σ
  exact (asub (asub (aadd h1 h2) h3) h4).trans (le_of_eq (by ring))

lemma cb_fst {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) : CB m K (fun v _ _ _ => f v) :=
  ⟨(meas4_comp hf.meas).1, fun v w σ => (post_bd hm hf v w σ).2.2.1⟩

lemma CB.mul {k n K L : ℝ} {Φ Ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (h : CB k K Φ) (h' : CB n L Ψ) :
    CB (k + n) (K * L) (fun v w v' w' => Φ v w v' w' * Ψ v w v' w') := by
  refine ⟨h.1.mul h'.1, fun v w σ => (amul (h.2 v w σ) (h'.2 v w σ)).trans (le_of_eq ?_)⟩
  rw [Real.rpow_add (mul_pos (ang_pos v) (ang_pos w))]
  ring

/-! ### The weak form -/

lemma weak_form {m n K L : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) {f h : Vec3 → ℝ} (hf : Gr m K f) (hh : Gr n L h) :
    avg (fun v => h v * linL stdGas f v) = -J (fun v w v' w' => h v * (f v' + f w' - f v - f w)) := by
  have hc := (cb_fst hn hh).mul (cb_diff hm hf)
  have hi := mm_int (by linarith) hc
  have f1 := coll_fubini hi.2 (J := fun v => -(stdGas v * (h v * linL stdGas f v))) (fun v => by
    unfold linL collI mm
    rw [mul_neg, mul_neg, neg_neg, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [collDiff]
    ring)
  unfold avg J
  rw [← f1.2, integral_neg, neg_neg]

/-- The range of the operator is orthogonal to the invariants. -/
lemma range_inv {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) :
    avg (fun v => inv a b d v * linL stdGas f v) = 0 := by
  have hh := gr_inv a b d
  have hc := (cb_fst (by norm_num) hh).mul (cb_diff hm hf)
  have hk : (0 : ℝ) ≤ 2 + m := by linarith
  set Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => inv a b d v * (f v' + f w' - f v - f w) with hΦ
  have hc2 : CB (2 + m) _ (fun v w v' w' => Φ w v w' v') := hc.swap
  have ex : ∀ {K' : ℝ} {Ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ}, CB (2 + m) K' Ψ → Meas4 Ψ → True := fun _ _ => trivial
  have g3 : CB (2 + m) ((|a| + (|b 0| + |b 1| + |b 2|) + |d|) * (4 * K)) (fun v w v' w' => Φ v' w' v w) := by
    obtain ⟨p1, p2, p3, p4⟩ := meas4_comp hf.meas
    obtain ⟨r1, r2, r3, r4⟩ := meas4_comp hh.meas
    refine ⟨r3.mul (((p1.add p2).sub p3).sub p4), fun v w σ => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := post_bd hm hf v w σ
    obtain ⟨q1, _, _, _⟩ := post_bd (by norm_num) hh v w σ
    refine (amul q1 (asub (asub (aadd h3 h4) h1) h2)).trans (le_of_eq ?_)
    rw [Real.rpow_add (mul_pos (ang_pos v) (ang_pos w))]
    ring
  have g4 := g3.swap
  have e2 : J (fun v w v' w' => Φ w v w' v') = J Φ := J_swap hk hc
  have e3 : J (fun v w v' w' => Φ v' w' v w) = J Φ := J_exch hk hc
  have e4 : J (fun v w v' w' => Φ w' v' w v) = J Φ := (J_swap hk g3).trans e3
  have hz : J (fun _ _ _ _ => 0) = J Φ + J (fun v w v' w' => Φ w v w' v') + J (fun v w v' w' => Φ v' w' v w) +
      J (fun v w v' w' => Φ w' v' w v) := by
    have := J_lin4 hk (Φ := fun _ _ _ _ => 0) hc hc2 g3 g4 1 1 1 1 (fun v w σ => by
      have := inv_coll a b d v w σ
      unfold collDiff at this
      simp only [hΦ]
      linear_combination (f (vPost v w σ.1) + f (wPost v w σ.1) - f v - f w) * this)
    simpa only [one_mul] using this
  have h0 : J (fun _ _ _ _ => 0) = 0 := by
    unfold J collI mm
    simp
  rw [weak_form hm (by norm_num) hf hh]
  rw [e2, e3, e4, h0] at hz
  change -J Φ = 0
  linarith

lemma range_orth {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) : OrthInv stdGas (linL stdGas f) := by
  rw [orth_iff]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [← range_inv hm hf 1 0 0]
    exact avg_congr fun v => by simp [inv]
  · rw [← range_inv hm hf 0 (Pi.single i 1) 0]
    refine avg_congr fun v => ?_
    fin_cases i <;> simp [inv, mul_comm]
  · rw [← range_inv hm hf 0 0 1]
    exact avg_congr fun v => by simp [inv, mul_comm]

/-! ### Energy -/

/-- `∫ ν M f² dv`. -/
noncomputable def energy (f : Vec3 → ℝ) : ℝ := avg (fun v => nu stdGas v * f v ^ 2)

lemma energy_nonneg (f : Vec3 → ℝ) : 0 ≤ energy f :=
  avg_nonneg fun v => mul_nonneg (nu_pos v).le (sq_nonneg _)

lemma gr_sq_of {m K : ℝ} {f : Vec3 → ℝ} (hf : Gr m K f) : Gr (m + m) (K * K) (fun v => f v ^ 2) := by
  simpa only [sq] using hf.mul hf

lemma gr_energy {m K : ℝ} {f : Vec3 → ℝ} (hf : Gr m K f) : ∃ C, Gr (1 + (m + m)) C (fun v => nu stdGas v * f v ^ 2) := by
  obtain ⟨C, _, h⟩ := gr_nu
  exact ⟨_, h.mul (gr_sq_of hf)⟩

lemma energy_J {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) : energy f = J (fun v _ _ _ => f v ^ 2) := by
  have hi := mm_int (by linarith) (cb_fst (by linarith) (gr_sq_of hf))
  have f1 := coll_fubini hi.2 (J := fun v => stdGas v * (nu stdGas v * f v ^ 2)) (fun v => by
    unfold nu collI mm
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring)
  exact f1.2

/-- The Cauchy-Schwarz inequality in the variables `(w, σ)`. -/
lemma linL_sq_le {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * collDiff f v p.1 p.2.1 ^ 2) (volume.prod sphereProb) ∧
    linL stdGas f v ^ 2 / nu stdGas v ≤
      ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * collDiff f v p.1 p.2.1 ^ 2 ∂(volume.prod sphereProb) := by
  have h1 := linI_integrable hm hf.meas hf.bd v
  have h0 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1) (volume.prod sphereProb) :=
    (nu_int v).comp_fst sphereProb
  have hg : Gr (1 + (m + m)) (2 * ang v * (16 * (K * K) * (ang v ^ m * ang v ^ m)))
      (fun w => ‖v - w‖ * ((16 * (K * K) * (ang v ^ m * ang v ^ m)) * (ang w ^ (m + m)))) :=
    (gr_dist v).mul ⟨by have := (continuous_ang_rpow (m + m)).measurable; fun_prop, fun w => by
      have := hf.nonneg
      have := wpos m v
      have := wpos (m + m) w
      rw [abs_of_nonneg (by positivity)]⟩
  have h2 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * collDiff f v p.1 p.2.1 ^ 2)
      (volume.prod sphereProb) := by
    refine ((hg.int (by linarith)).comp_fst sphereProb).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have h3 : Measurable (fun p : Vec3 × Sphere2 => ((v, p.1), p.2)) := by fun_prop
      have h4 := (measurable_collDiff hf.meas).comp h3
      exact (((by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul
        (continuous_stdGas.measurable.comp measurable_fst)).mul (h4.pow_const 2)).aestronglyMeasurable
    · have hs := stdGas_pos p.1
      have hd := (cb_diff hm hf).2 v p.1 p.2
      have a1 := ang_pos v
      have a2 := ang_pos p.1
      rw [Real.norm_of_nonneg (by positivity)]
      have h5 : collDiff f v p.1 p.2.1 ^ 2 ≤ (4 * K * (ang v * ang p.1) ^ m) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      calc _ ≤ ‖v - p.1‖ * stdGas p.1 * (4 * K * (ang v * ang p.1) ^ m) ^ 2 := by gcongr
        _ = _ := by
          rw [Real.mul_rpow a1.le a2.le, Real.rpow_add a2]
          ring
  refine ⟨h2, ?_⟩
  have hn := nu_pos v
  set S := ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * collDiff f v p.1 p.2.1 ^ 2 ∂(volume.prod sphereProb) with hS
  set l := linL stdGas f v with hl
  have e1 : ∫ p, linI stdGas f v p ∂(volume.prod sphereProb) = -l := by rw [hl, linL_eq h1]; ring
  have e0 : ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 ∂(volume.prod sphereProb) = nu stdGas v := by
    rw [integral_fun_fst (μ := volume) (ν := sphereProb) (fun w : Vec3 => ‖v - w‖ * stdGas w), probReal_univ, one_smul]
    rfl
  set t := l / nu stdGas v with ht
  have h6 : 0 ≤ ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * (collDiff f v p.1 p.2.1 + t) ^ 2 ∂(volume.prod sphereProb) :=
    integral_nonneg fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (stdGas_pos _).le) (sq_nonneg _)
  have e2 : ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * (collDiff f v p.1 p.2.1 + t) ^ 2 ∂(volume.prod sphereProb) =
      S + 2 * t * (-l) + t ^ 2 * nu stdGas v := by
    have i2 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * collDiff f v p.1 p.2.1 ^ 2 +
        2 * t * linI stdGas f v p) (volume.prod sphereProb) := h2.add (h1.const_mul _)
    rw [← e1, ← e0, hS, ← integral_const_mul, ← integral_const_mul, ← integral_add h2 (h1.const_mul _),
      ← integral_add i2 (h0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [linI]
    ring
  rw [e2] at h6
  have e3 : t * nu stdGas v = l := by rw [ht]; field_simp
  have e4 : l ^ 2 / nu stdGas v = t * l := by rw [ht]; ring
  have e5 : t ^ 2 * nu stdGas v = t * l := by rw [sq, mul_assoc, e3]
  rw [e4]
  linarith

lemma residual_le {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) :
    avg (fun v => linL stdGas f v ^ 2 / nu stdGas v) ≤ 16 * energy f := by
  have hd := cb_diff hm hf
  have hdd := hd.mul hd
  have hk : 0 ≤ m + m := by linarith
  have hi := mm_int hk hdd
  have f1 := coll_fubini hi.2 (J := fun v => stdGas v * ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 *
      collDiff f v p.1 p.2.1 ^ 2 ∂(volume.prod sphereProb)) (fun v => by
    rw [integral_prod _ (linL_sq_le hm hf v).1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [collDiff, collI, mm]
    ring)
  obtain ⟨C, _, hC⟩ := gr_linL hm
  obtain ⟨c, hc, hcn⟩ := nu_lower
  have hL := hC K f hf
  have hq : Gr (m + (m + 1)) _ (fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) := (gr_div_nu hc hcn hL).mul hL
  have h1 : avg (fun v => linL stdGas f v ^ 2 / nu stdGas v) ≤
      J (fun v w v' w' => (f v' + f w' - f v - f w) * (f v' + f w' - f v - f w)) := by
    unfold J
    rw [← f1.2, avg_congr (g := fun v => linL stdGas f v / nu stdGas v * linL stdGas f v) (fun v => by ring)]
    refine integral_mono (hq.int (by linarith)) f1.1 fun v => ?_
    refine mul_le_mul_of_nonneg_left ?_ (stdGas_pos v).le
    refine le_trans (le_of_eq ?_) (linL_sq_le hm hf v).2
    ring
  have g1 : CB (m + m) (K * K) (fun v _ _ _ => f v ^ 2) := cb_fst hk (gr_sq_of hf)
  have g2 := g1.swap
  have g3 : CB (m + m) (K * K) (fun _ _ v' _ => f v' ^ 2) :=
    ⟨(meas4_comp (gr_sq_of hf).meas).2.2.1, fun v w σ => (post_bd hk (gr_sq_of hf) v w σ).1⟩
  have g4 := g3.swap
  have e2 : J (fun _ w _ _ => f w ^ 2) = energy f := by rw [energy_J hm hf]; exact J_swap hk g1
  have e3 : J (fun _ _ v' _ => f v' ^ 2) = energy f := by rw [energy_J hm hf]; exact J_exch hk g1
  have e4 : J (fun _ _ _ w' => f w' ^ 2) = energy f := (J_swap hk g3).trans e3
  have h2 : J (fun v w v' w' => 4 * f v ^ 2 + 4 * f w ^ 2 + 4 * f v' ^ 2 + 4 * f w' ^ 2) = 16 * energy f := by
    rw [J_lin4 hk g1 g2 g3 g4 4 4 4 4 (fun v w σ => rfl), e2, e3, e4, ← energy_J hm hf]
    ring
  rw [← h2]
  refine h1.trans ?_
  have h4 : CB (m + m) (16 * (K * K)) (fun v w v' w' => 4 * f v ^ 2 + 4 * f w ^ 2 + 4 * f v' ^ 2 + 4 * f w' ^ 2) := by
    refine ⟨(((g1.1.const_mul 4).add (g2.1.const_mul 4)).add (g3.1.const_mul 4)).add (g4.1.const_mul 4), fun v w σ => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := post_bd hk (gr_sq_of hf) v w σ
    rw [abs_of_nonneg (sq_nonneg _)] at h1 h2 h3 h4
    rw [abs_of_nonneg (by positivity)]
    linarith
  unfold J
  refine integral_mono hi.2 (mm_int hk h4).2 fun q => ?_
  unfold collI mm
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_pos (stdGas_pos _) (stdGas_pos _)).le) (norm_nonneg _)
  nlinarith [sq_nonneg (f (vPost q.1.1 q.1.2 q.2.1) - f (wPost q.1.1 q.1.2 q.2.1)), sq_nonneg (f q.1.1 - f q.1.2),
    sq_nonneg (f (vPost q.1.1 q.1.2 q.2.1) + f (wPost q.1.1 q.1.2 q.2.1) + f q.1.1 + f q.1.2)]

/-! ### The spectral gap -/

lemma Qplus_symm (g h : Vec3 → ℝ) (v : Vec3) : Qplus h g v = Qplus g h v := by
  unfold Qplus
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  let negR : Vec3 ≃ₗᵢ[ℝ] Vec3 := LinearIsometryEquiv.neg ℝ
  have hmp_area := sphereArea_isometry_invariant negR
  let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
  have hfNeg_meas : Measurable fNeg := (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hfNeg_emb : MeasurableEmbedding fNeg :=
    (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
  have hmp_prob : MeasurePreserving fNeg sphereProb sphereProb := by
    refine ⟨hfNeg_meas, ?_⟩
    unfold sphereProb
    rw [Measure.map_smul]
    · congr 1
      exact hmp_area.map_eq
    · exact hfNeg_meas.aemeasurable
  dsimp only
  rw [← hmp_prob.integral_comp hfNeg_emb]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hv' : vPost v w (fNeg σ).1 = wPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  have hw' : wPost v w (fNeg σ).1 = vPost v w σ.1 := by
    simp [fNeg, vPost, wPost, smul_neg, sub_eq_add_neg]
  dsimp only
  rw [hv', hw', mul_comm (h (wPost v w σ.1))]

lemma std_post (v w : Vec3) (σ : Sphere2) : stdGas (vPost v w σ.1) * stdGas (wPost v w σ.1) = stdGas v * stdGas w :=
  maxwellian_mul_post 1 1 0 v w σ

/-- The integrand of one part of the gain operator is integrable. -/
lemma part_int {m K : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (v : Vec3) {g : Vec3 × Sphere2 → ℝ} (hg : Measurable g)
    (hb : ∀ p, |g p| ≤ K * (ang v * ang p.1) ^ m) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * g p) (volume.prod sphereProb) := by
  have hG : Gr (1 + m) (2 * ang v * (K * ang v ^ m)) (fun w => ‖v - w‖ * (K * ang v ^ m * ang w ^ m)) :=
    (gr_dist v).mul ⟨by have := (continuous_ang_rpow m).measurable; fun_prop, fun w => by
      have := wpos m v
      have := wpos m w
      rw [abs_of_nonneg (by positivity)]⟩
  have hdom := (hG.int (by linarith)).comp_fst sphereProb
  have hms : Measurable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1) :=
    (by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (continuous_stdGas.measurable.comp measurable_fst)
  refine hdom.mono' (hms.mul hg).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h1 := stdGas_pos p.1
  have h2 := hb p
  rw [Real.mul_rpow (ang_pos v).le (ang_pos p.1).le] at h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖v - p.1‖ * stdGas p.1 * (K * (ang v ^ m * ang p.1 ^ m)) := by gcongr
    _ = _ := by ring

/-- `∫ |v - w| M(w) f(v') dσ dw`. -/
noncomputable def I1 (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * f (vPost v p.1 p.2.1) ∂(volume.prod sphereProb)

/-- `∫ |v - w| M(w) f(w') dσ dw`. -/
noncomputable def I2 (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * f (wPost v p.1 p.2.1) ∂(volume.prod sphereProb)

/-- `∫ |v - w| M(w) f(w) dw`. -/
noncomputable def I3 (f : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * f p.1 ∂(volume.prod sphereProb)

lemma parts_int {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * f (vPost v p.1 p.2.1)) (volume.prod sphereProb) ∧
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * f (wPost v p.1 p.2.1)) (volume.prod sphereProb) ∧
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * f p.1) (volume.prod sphereProb) := by
  have hb (p : Vec3 × Sphere2) := post_bd hm hf v p.1 p.2
  have m1 : Measurable (fun p : Vec3 × Sphere2 => vPost v p.1 p.2.1) := by unfold vPost; fun_prop
  have m2 : Measurable (fun p : Vec3 × Sphere2 => wPost v p.1 p.2.1) := by unfold wPost; fun_prop
  exact ⟨part_int hm hf.nonneg v (g := fun p => f (vPost v p.1 p.2.1)) (hf.meas.comp m1)
      (fun p => (hb p).1),
    part_int hm hf.nonneg v (g := fun p => f (wPost v p.1 p.2.1)) (hf.meas.comp m2)
      (fun p => (hb p).2.1),
    part_int hm hf.nonneg v (g := fun p => f p.1) (hf.meas.comp measurable_fst) (fun p => (hb p).2.2.2)⟩

lemma gain_split {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    gain f v = I1 f v + I2 f v - I3 f v := by
  obtain ⟨i1, i2, i3⟩ := parts_int hm hf v
  have i12 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * f (vPost v p.1 p.2.1) +
    ‖v - p.1‖ * stdGas p.1 * f (wPost v p.1 p.2.1)) (volume.prod sphereProb) := i1.add i2
  unfold I1 I2 I3
  rw [(gain_eq hm hf v).2, ← integral_add i1 i2, ← integral_sub i12 i3]
  exact integral_congr_ae (Eventually.of_forall fun p => by ring)

lemma Qplus_left {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    Qplus (fun w => stdGas w * f w) stdGas v = stdGas v * I1 f v := by
  obtain ⟨i1, _, _⟩ := parts_int hm hf v
  unfold Qplus I1
  rw [integral_prod _ i1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  linear_combination ‖v - w‖ * f (vPost v w σ.1) * std_post v w σ

lemma Qplus_right {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    Qplus stdGas (fun w => stdGas w * f w) v = stdGas v * I2 f v := by
  obtain ⟨_, i2, _⟩ := parts_int hm hf v
  unfold Qplus I2
  rw [integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  linear_combination ‖v - w‖ * f (wPost v w σ.1) * std_post v w σ

lemma I2_eq {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) : I2 f v = I1 f v := by
  have h := Qplus_symm stdGas (fun w => stdGas w * f w) v
  rw [Qplus_left hm hf, Qplus_right hm hf] at h
  exact (mul_left_cancel₀ (stdGas_pos v).ne' h).symm

lemma I3_eq (f : Vec3 → ℝ) (v : Vec3) : I3 f v = nu (fun w => stdGas w * f w) v := by
  unfold I3 nu
  rw [integral_fun_fst (μ := volume) (ν := sphereProb) (fun w : Vec3 => ‖v - w‖ * stdGas w * f w), probReal_univ, one_smul]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

lemma linOp_eq {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    linOpL stdGas (fun w => stdGas w * f w) v = -(stdGas v * linL stdGas f v) := by
  unfold linOpL linOpK
  rw [linL_split, gain_split hm hf, Qplus_right hm hf, I2_eq hm hf, ← I3_eq]
  ring

lemma momentum_zero {g : Vec3 → ℝ} (hi : Integrable (fun v => g v • v)) (h : ∀ i : Fin 3, (∫ v, g v * v i) = 0) :
    (∫ v, g v • v) = 0 := by
  ext i
  have hp := (innerSL ℝ (stdBasis i)).integral_comp_comm hi
  have he : inner ℝ (stdBasis i) (∫ v, g v • v) = ∫ v, inner ℝ (stdBasis i) (g v • v) := hp.symm
  simp only [inner_stdBasis_left, PiLp.smul_apply, smul_eq_mul] at he
  simpa using he.trans (h i)

/-- The spectral gap for functions that are orthogonal to the invariants. -/
lemma gap (H : CitedInputs) : ∃ c : ℝ, 0 < c ∧ ∀ (m K : ℝ) (f : Vec3 → ℝ), 0 ≤ m → Gr m K f → OrthInv stdGas f →
    c * energy f ≤ avg (fun v => f v * linL stdGas f v) := by
  obtain ⟨c, hc, hgap⟩ := (lem_grad H.carleman H.maxwellians 1 1 0 (by norm_num) (by norm_num)).2
  refine ⟨c, hc, fun m K f hm hf ho => ?_⟩
  obtain ⟨C, hE⟩ := gr_energy hf
  obtain ⟨h0, h1, h2⟩ := orth_iff.mp ho
  have e : (fun v => nu stdGas v * (stdGas v * f v) ^ 2 / stdGas v) = fun v => stdGas v * (nu stdGas v * f v ^ 2) := by
    funext v
    have := (stdGas_pos v).ne'
    field_simp
  have hi1 : Integrable (fun v => (stdGas v * f v) • v) := by
    have hn := hf.mul gr_norm
    refine (hn.int (by linarith)).norm.mono' ?_ (Eventually.of_forall fun v => ?_)
    · have := hf.meas
      have := continuous_stdGas.measurable
      have hm : Measurable (fun v => (stdGas v * f v) • v) := by fun_prop
      exact hm.aestronglyMeasurable
    · rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_norm, mul_assoc]
  have h := hgap (fun v => stdGas v * f v) (continuous_stdGas.measurable.mul hf.meas)
    (by change Integrable (fun v => nu stdGas v * (stdGas v * f v) ^ 2 / stdGas v); rw [e]; exact hE.int (by linarith)) h0
    (momentum_zero hi1 fun i => by
      rw [← h1 i]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring))
    (by
      rw [← h2]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring))
  change c * (∫ v, nu stdGas v * (stdGas v * f v) ^ 2 / stdGas v) ≤
    -(∫ v, linOpL stdGas (fun w => stdGas w * f w) v * (stdGas v * f v) / stdGas v) at h
  rw [e, ← integral_neg] at h
  refine h.trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [linOp_eq hm hf]
  have := (stdGas_pos v).ne'
  field_simp

/-- The spectral gap for functions `f` for which `ν f` is orthogonal to the invariants. -/
lemma gap_centered (H : CitedInputs) : ∃ c : ℝ, 0 < c ∧ ∀ (m K : ℝ) (f : Vec3 → ℝ), 2 ≤ m → Gr m K f →
    OrthInv stdGas (fun v => nu stdGas v * f v) → c * energy f ≤ avg (fun v => f v * linL stdGas f v) := by
  obtain ⟨c, hc, h⟩ := gap H
  refine ⟨c, hc, fun m K f hm hf ho => ?_⟩
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨N, _, hN⟩ := gr_nu
  have hp : Gr m _ (proj f) := (gr_inv (avg f - 3 * cD f) (fun i => avg (fun v => f v * v i)) (cD f)).up hm
  have hj := hf.sub hp
  have h1 := h m _ _ hm0 hj (orth_proj hm0 hf)
  have hL : ∀ v, linL stdGas (fun v => f v - proj f v) v = linL stdGas f v := by
    intro v
    rw [linL_sub hm0 hf hp]
    unfold proj
    rw [linL_inv, sub_zero]
  obtain ⟨C, _, hC⟩ := gr_linL hm0
  have hLf := hC K f hf
  have h2 : avg (fun v => (f v - proj f v) * linL stdGas (fun v => f v - proj f v) v) = avg (fun v => f v * linL stdGas f v) := by
    rw [avg_congr (g := fun v => f v * linL stdGas f v - proj f v * linL stdGas f v) (fun v => by rw [hL]; ring),
      avg_sub (hf.mul hLf) (hp.mul hLf) (by linarith) (by linarith)]
    have := range_inv hm0 hf (avg f - 3 * cD f) (fun i => avg (fun v => f v * v i)) (cD f)
    change avg (fun v => proj f v * linL stdGas f v) = 0 at this
    rw [this, sub_zero]
  have h3 : energy f ≤ energy (fun v => f v - proj f v) := by
    have hnf := hN.mul hf
    have h4 := orth_inv (by linarith) hnf ho (avg f - 3 * cD f) (fun i => avg (fun v => f v * v i)) (cD f)
    change avg (fun v => nu stdGas v * f v * proj f v) = 0 at h4
    have g1 := hN.mul (gr_sq_of hf)
    have g2 := (hnf.mul hp).smul 2
    have g3 := hN.mul (gr_sq_of hp)
    have h5 : energy (fun v => f v - proj f v) = energy f - 2 * avg (fun v => nu stdGas v * f v * proj f v) +
        energy (proj f) := by
      unfold energy
      rw [← avg_smul, ← avg_sub (hN.mul (gr_sq_of hf)) g2 (by linarith) (by linarith),
        ← avg_add ((g1.up (show 1 + (m + m) ≤ 1 + m + m by linarith)).sub g2) g3 (by linarith) (by linarith)]
      exact avg_congr fun v => by ring
    rw [h5, h4]
    have := energy_nonneg (proj f)
    linarith
  rw [h2] at h1
  exact (mul_le_mul_of_nonneg_left h3 hc.le).trans h1

end GasFollowsEuler.LinInv
