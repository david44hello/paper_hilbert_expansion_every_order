-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartG

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private noncomputable def tailWeight (p q A B : ℝ) (v : Vec3) : ℝ :=
  A / ang v ^ p + B / ang v ^ q

private def TailBound (p q A B : ℝ) (g : Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, g z ≤ tailWeight p q A B z.2

private lemma tail_ang_meas : Measurable ang := by
  unfold ang angR
  fun_prop

private lemma tailWeight_meas (p q A B : ℝ) :
    Measurable (tailWeight p q A B) := by
  have h := tail_ang_meas
  unfold tailWeight
  fun_prop

private lemma tailWeight_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p q : ℝ) (v : Vec3) : 0 ≤ tailWeight p q A B v := by
  have hv := ang_pos v
  unfold tailWeight
  positivity

private lemma tailWeight_mono {A A' B B' : ℝ} (hA : A ≤ A') (hB : B ≤ B')
    (p q : ℝ) (v : Vec3) :
    tailWeight p q A B v ≤ tailWeight p q A' B' v := by
  have hv := ang_pos v
  unfold tailWeight
  exact add_le_add
    (div_le_div_of_nonneg_right hA (Real.rpow_nonneg hv.le _))
    (div_le_div_of_nonneg_right hB (Real.rpow_nonneg hv.le _))

private lemma tail_phase_ae {p W : ℝ} {g : Phase → ℝ} (hW : 0 ≤ W)
    (hg : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ z : Phase ∂volume, g z ≤ W / ang z.2 ^ p := by
  have h := ae_le_essSup
    (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))
    (μ := (volume : Measure Phase))
  filter_upwards [h] with z hz
  have h₁ : ang z.2 ^ p * |g z| ≤ W :=
    (ENNReal.ofReal_le_ofReal_iff hW).mp (hz.trans hg)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (Real.rpow_nonneg (ang_pos z.2).le _)).trans h₁

private lemma tail_phase_le {p W : ℝ} {g : Phase → ℝ}
    (hn : ∀ z, 0 ≤ g z)
    (hg : ∀ᵐ z : Phase ∂volume, g z ≤ W / ang z.2 ^ p) :
    phaseNorm p g ≤ ENNReal.ofReal W := by
  unfold phaseNorm
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hg] with z hz
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (hn z), mul_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p)).mp hz

private lemma tail_initial_bound {p q W B : ℝ} {g : Phase → ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hg : phaseNorm p g ≤ ENNReal.ofReal W) :
    TailBound p q W B g := by
  filter_upwards [tail_phase_ae hW hg] with z hz
  exact hz.trans (le_add_of_nonneg_right
    (div_nonneg hB (Real.rpow_nonneg (ang_pos z.2).le _)))

private lemma tail_split_of_bound {p q C γ t₀ T : ℝ} {f : ℝ → Phase → ℝ}
    (hC : 0 ≤ C) (hf : Measurable (Function.uncurry f))
    (hn : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ f t z)
    (hb : ∀ t ∈ Icc t₀ T,
      TailBound p q (C * Real.exp (-γ * (t - t₀))) C (f t)) :
    TailSplit p q C γ t₀ T f := by
  let f₂ : ℝ → Phase → ℝ :=
    fun t z => min (max (f t z) 0) (C / ang z.2 ^ q)
  let f₁ : ℝ → Phase → ℝ :=
    fun t z => max (f t z - f₂ t z) 0
  have hm₂ : Measurable (Function.uncurry f₂) := by
    have ha : Measurable (fun x : ℝ × Phase => ang x.2.2) :=
      tail_ang_meas.comp measurable_snd.snd
    change Measurable (fun x : ℝ × Phase =>
      min (max (Function.uncurry f x) 0) (C / ang x.2.2 ^ q))
    fun_prop
  have hm₁ : Measurable (Function.uncurry f₁) := by
    change Measurable (fun x : ℝ × Phase =>
      max (Function.uncurry f x - Function.uncurry f₂ x) 0)
    fun_prop
  have hn₂ : ∀ t z, 0 ≤ f₂ t z := by
    intro t z
    exact le_min (le_max_right _ _)
      (div_nonneg hC (Real.rpow_nonneg (ang_pos z.2).le _))
  have hn₁ : ∀ t z, 0 ≤ f₁ t z := fun _ _ => le_max_right _ _
  refine ⟨f₁, f₂, hm₁, hm₂, fun t z => ⟨hn₁ t z, hn₂ t z⟩, ?_⟩
  intro t ht
  have hle : ∀ z, f₂ t z ≤ f t z := by
    intro z
    exact (min_le_left _ _).trans (le_of_eq (max_eq_left (hn t ht z)))
  refine ⟨?_, tail_phase_le (hn₁ t) ?_, tail_phase_le (hn₂ t) ?_⟩
  · exact Eventually.of_forall fun z => by
      change f t z = max (f t z - f₂ t z) 0 + f₂ t z
      rw [max_eq_left (sub_nonneg.mpr (hle z)), sub_add_cancel]
  · filter_upwards [hb t ht] with z hz
    have ha : 0 ≤ C * Real.exp (-γ * (t - t₀)) / ang z.2 ^ p :=
      div_nonneg (mul_nonneg hC (Real.exp_pos _).le)
        (Real.rpow_nonneg (ang_pos z.2).le _)
    unfold tailWeight at hz
    change max (f t z - min (max (f t z) 0) (C / ang z.2 ^ q)) 0 ≤ _
    rw [max_eq_left (hn t ht z)]
    refine max_le ?_ ha
    rw [sub_le_iff_le_add]
    rcases le_total (f t z) (C / ang z.2 ^ q) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      exact hz
  · exact Eventually.of_forall fun z => min_le_right _ _

private lemma tail_low_velocity {p q W R : ℝ} (hq : p ≤ q) (hW : 0 ≤ W)
    {v : Vec3} (hv : ang v ≤ R) :
    W / ang v ^ p ≤ W * R ^ (q - p) / ang v ^ q := by
  have hv₀ := ang_pos v
  have hp₀ := Real.rpow_pos_of_pos hv₀ p
  have hq₀ := Real.rpow_pos_of_pos hv₀ q
  have hpow := Real.rpow_le_rpow hv₀.le hv (sub_nonneg.mpr hq)
  have heq : ang v ^ q = ang v ^ p * ang v ^ (q - p) := by
    rw [← Real.rpow_add hv₀]
    congr 1
    ring
  apply (div_le_div_iff₀ hp₀ hq₀).mpr
  rw [heq]
  calc
    W * (ang v ^ p * ang v ^ (q - p)) =
        W * ang v ^ (q - p) * ang v ^ p := by ring
    _ ≤ W * R ^ (q - p) * ang v ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hW) hp₀.le

private lemma tail_collision_fast {η : ℝ} (hη : η < 1 / 2)
    (v w : Vec3) (σ : Sphere2) :
    η * ang v ≤ ang (vPost v w σ.1) ∨
    η * ang v ≤ ang (wPost v w σ.1) := by
  by_contra! h
  have hv := ang_pos v
  have ha := ang_pos (vPost v w σ.1)
  have hb := ang_pos (wPost v w σ.1)
  have h₁ : ang (vPost v w σ.1) < ang v / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hη hv]
  have h₂ : ang (wPost v w σ.1) < ang v / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hη hv]
  have he :
      ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
      ang v ^ 2 + ang w ^ 2 := by
    rw [ang_sq, ang_sq, ang_sq, ang_sq]
    linarith [norm_sq_vPost_add_wPost v w σ]
  nlinarith [sq_lt_sq' (by linarith : -(ang v / 2) < ang (vPost v w σ.1)) h₁,
    sq_lt_sq' (by linarith : -(ang v / 2) < ang (wPost v w σ.1)) h₂,
    sq_nonneg (ang w)]

private lemma tail_ratio_bound {p j q η : ℝ} (hpj : p ≤ j) (hjq : j ≤ q)
    (hη : 0 < η) (hη₁ : η ≤ 1) {v u : Vec3}
    (hu : η * ang v ≤ ang u) :
    (ang v / ang u) ^ j ≤ (1 / η) ^ (q - p) * (ang v / ang u) ^ p := by
  have hv := ang_pos v
  have hu₀ := ang_pos u
  have hx : 0 < ang v / ang u := div_pos hv hu₀
  have hx₁ : ang v / ang u ≤ 1 / η := by
    apply (div_le_div_iff₀ hu₀ hη).mpr
    simpa [mul_comm] using hu
  have he : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa using hη₁)
  calc
    (ang v / ang u) ^ j =
        (ang v / ang u) ^ (j - p) * (ang v / ang u) ^ p := by
      rw [← Real.rpow_add hx, sub_add_cancel]
    _ ≤ (1 / η) ^ (q - p) * (ang v / ang u) ^ p := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
      exact (Real.rpow_le_rpow hx.le hx₁ (sub_nonneg.mpr hpj)).trans
        (Real.rpow_le_rpow_of_exponent_le he (by linarith))

private noncomputable def tailAux (η j d : ℝ) (v : Vec3)
    (g : Vec3 → ℝ) (u : Vec3) : ℝ :=
  if η * ang v ≤ ang u then d * (ang v / ang u) ^ j else g u

private noncomputable def tailFast (η : ℝ) (v : Vec3)
    (g : Vec3 → ℝ) (u : Vec3) : ℝ :=
  if η * ang v ≤ ang u then g u else 0

private lemma tailAux_meas {g : Vec3 → ℝ} (hg : Measurable g)
    (η j d : ℝ) (v : Vec3) : Measurable (tailAux η j d v g) := by
  have ha := tail_ang_meas
  unfold tailAux
  exact Measurable.ite (measurableSet_le measurable_const ha) (by fun_prop) hg

private lemma tailFast_meas {g : Vec3 → ℝ} (hg : Measurable g)
    (η : ℝ) (v : Vec3) : Measurable (tailFast η v g) := by
  unfold tailFast
  exact Measurable.ite (measurableSet_le measurable_const tail_ang_meas)
    hg measurable_const

private lemma tailAux_nn {g : Vec3 → ℝ} (hg : ∀ u, 0 ≤ g u)
    {d : ℝ} (hd : 0 ≤ d) (η j : ℝ) (v u : Vec3) :
    0 ≤ tailAux η j d v g u := by
  unfold tailAux
  split
  · exact mul_nonneg hd (Real.rpow_nonneg
      (div_nonneg (ang_pos v).le (ang_pos u).le) _)
  · exact hg u

private lemma tailFast_nn {g : Vec3 → ℝ} (hg : ∀ u, 0 ≤ g u)
    (η : ℝ) (v u : Vec3) :
    0 ≤ tailFast η v g u := by
  unfold tailFast
  split
  · exact hg u
  · exact le_rfl

private lemma tail_shape_eq (j d : ℝ) (v u : Vec3) :
    d * (ang v / ang u) ^ j = d * ang v ^ j / ang u ^ j := by
  rw [Real.div_rpow (ang_pos v).le (ang_pos u).le, mul_div_assoc]

private lemma tail_shape_cancel (j W : ℝ) (v u : Vec3) :
    W / ang v ^ j * (ang v / ang u) ^ j = W / ang u ^ j := by
  rw [tail_shape_eq, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (ang_pos v) j).ne']

private lemma tailAux_weight {p j W η : ℝ} (hpj : p ≤ j) (hW : 0 ≤ W)
    (hη : η ≤ 1) {g : Vec3 → ℝ}
    (hg : ∀ u, g u ≤ W / ang u ^ p) (v u : Vec3) :
    ang u ^ j * tailAux η j (W / ang v ^ p) v g u ≤
      W / ang v ^ p * ang v ^ j := by
  have hv := ang_pos v
  have hu := ang_pos u
  have hd : 0 ≤ W / ang v ^ p := div_nonneg hW (Real.rpow_nonneg hv.le _)
  rw [mul_comm]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hu j)).mp
  rw [← tail_shape_eq]
  unfold tailAux
  split
  · exact le_rfl
  · rename_i h
    have h₁ : ang u ≤ ang v :=
      (le_of_not_ge h).trans (by simpa using mul_le_mul_of_nonneg_right hη hv.le)
    have hratio : 1 ≤ ang v / ang u := (le_div_iff₀ hu).mpr (by simpa using h₁)
    calc
      g u ≤ W / ang u ^ p := hg u
      _ = W / ang v ^ p * (ang v / ang u) ^ p := (tail_shape_cancel p W v u).symm
      _ ≤ W / ang v ^ p * (ang v / ang u) ^ j :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hratio hpj) hd

private lemma tailAux_decay {p j q W η : ℝ} (hpj : p ≤ j) (hjq : j ≤ q)
    (hW : 0 ≤ W) (hη : 0 < η) (hη₁ : η ≤ 1)
    {g : Vec3 → ℝ} (hg : ∀ u, g u ≤ W / ang u ^ p) (v u : Vec3) :
    tailAux η j (W / ang v ^ p) v g u ≤
      ((1 / η) ^ (q - p) * W) / ang u ^ p := by
  have hv := ang_pos v
  have hu := ang_pos u
  have hd : 0 ≤ W / ang v ^ p := div_nonneg hW (Real.rpow_nonneg hv.le _)
  have he : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa using hη₁)
  have hD := Real.one_le_rpow he (sub_nonneg.mpr (hpj.trans hjq))
  unfold tailAux
  split
  · rename_i h
    calc
      W / ang v ^ p * (ang v / ang u) ^ j ≤
          W / ang v ^ p * ((1 / η) ^ (q - p) * (ang v / ang u) ^ p) :=
        mul_le_mul_of_nonneg_left (tail_ratio_bound hpj hjq hη hη₁ h) hd
      _ = (1 / η) ^ (q - p) *
          (W / ang v ^ p * (ang v / ang u) ^ p) := by ring
      _ = _ := by rw [tail_shape_cancel, mul_div_assoc]
  · exact (hg u).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hW hD) (Real.rpow_nonneg hu.le _))

private lemma tailFast_weight {p q A B η : ℝ} (hpq : p ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η) (hη₁ : η ≤ 1)
    {g : Vec3 → ℝ} (hg : ∀ u, g u ≤ tailWeight p q A B u)
    (v u : Vec3) :
    ang u ^ p * tailFast η v g u ≤
      ((1 / η) ^ (q - p) * tailWeight p q A B v) * ang v ^ p := by
  have hv := ang_pos v
  have hu := ang_pos u
  have ha : 0 ≤ A / ang v ^ p := div_nonneg hA (Real.rpow_nonneg hv.le _)
  have hb : 0 ≤ B / ang v ^ q := div_nonneg hB (Real.rpow_nonneg hv.le _)
  have he : 1 ≤ 1 / η := (le_div_iff₀ hη).mpr (by simpa using hη₁)
  have hD := Real.one_le_rpow he (sub_nonneg.mpr hpq)
  have hr := Real.rpow_pos_of_pos (div_pos hv hu) p
  rw [mul_comm]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hu p)).mp
  rw [← tail_shape_eq]
  unfold tailFast
  split
  · rename_i h
    refine (hg u).trans ?_
    unfold tailWeight
    calc
      A / ang u ^ p + B / ang u ^ q =
          A / ang v ^ p * (ang v / ang u) ^ p +
          B / ang v ^ q * (ang v / ang u) ^ q := by
            rw [tail_shape_cancel, tail_shape_cancel]
      _ ≤ A / ang v ^ p * ((1 / η) ^ (q - p) * (ang v / ang u) ^ p) +
          B / ang v ^ q * ((1 / η) ^ (q - p) * (ang v / ang u) ^ p) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hD) ha)
              (mul_le_mul_of_nonneg_left
                (tail_ratio_bound hpq le_rfl hη hη₁ h) hb)
      _ = _ := by ring
  · exact mul_nonneg
      (mul_nonneg (zero_le_one.trans hD) (tailWeight_nonneg hA hB p q v)) hr.le

private lemma tail_mixed_product {p q A B W η : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 < W)
    {g : Vec3 → ℝ} (hn : ∀ u, 0 ≤ g u)
    (hg : ∀ u, g u ≤ tailWeight p q A B u)
    (v x y : Vec3) (hfast : η * ang v ≤ ang x ∨ η * ang v ≤ ang y) :
    let d := W / ang v ^ p
    let a := A / ang v ^ p
    let b := B / ang v ^ q
    let P := tailAux η p d v g
    let Q' := tailAux η q d v g
    let F := tailFast η v g
    d * (g x * g y) ≤
      a * (P x * P y) + b * (Q' x * Q' y) + d * (F x * F y) := by
  dsimp only
  have hd : 0 < W / ang v ^ p :=
    div_pos hW (Real.rpow_pos_of_pos (ang_pos v) _)
  have ha : 0 ≤ A / ang v ^ p :=
    div_nonneg hA (Real.rpow_nonneg (ang_pos v).le _)
  have hb : 0 ≤ B / ang v ^ q :=
    div_nonneg hB (Real.rpow_nonneg (ang_pos v).le _)
  have hP := tailAux_nn hn hd.le η p v
  have hQ := tailAux_nn hn hd.le η q v
  have hx' := hg x
  have hy' := hg y
  unfold tailWeight at hx' hy'
  have hmix : ∀ u : Vec3,
      g u ≤ A / ang v ^ p * (ang v / ang u) ^ p +
        B / ang v ^ q * (ang v / ang u) ^ q := by
    intro u
    rw [tail_shape_cancel, tail_shape_cancel]
    exact hg u
  by_cases hx : η * ang v ≤ ang x
  · by_cases hy : η * ang v ≤ ang y
    · have h₁ := mul_nonneg ha (mul_nonneg (hP x) (hP y))
      have h₂ := mul_nonneg hb (mul_nonneg (hQ x) (hQ y))
      rw [tailFast, if_pos hx, tailFast, if_pos hy]
      exact le_add_of_nonneg_left (add_nonneg h₁ h₂)
    · simp only [tailAux, tailFast, if_pos hx, if_neg hy, mul_zero, add_zero]
      calc
        _ ≤ W / ang v ^ p *
            ((A / ang v ^ p * (ang v / ang x) ^ p +
              B / ang v ^ q * (ang v / ang x) ^ q) * g y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hmix x) (hn y)) hd.le
        _ = _ := by ring
  · have hy := hfast.resolve_left hx
    simp only [tailAux, tailFast, if_neg hx, if_pos hy, zero_mul, mul_zero, add_zero]
    calc
      _ ≤ W / ang v ^ p *
          (g x * (A / ang v ^ p * (ang v / ang y) ^ p +
            B / ang v ^ q * (ang v / ang y) ^ q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmix y) (hn x)) hd.le
      _ = _ := by ring

private lemma tail_weightedSup {j L : ℝ} {g : Vec3 → ℝ}
    (hn : ∀ u, 0 ≤ g u) (hb : ∀ u, ang u ^ j * g u ≤ L) :
    weightedSupENNVel j g ≤ ENNReal.ofReal L := by
  unfold weightedSupENNVel
  refine essSup_le_of_ae_le _ ?_
  exact Eventually.of_forall fun u => by
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (hn u)]
    exact hb u

private lemma tail_weightedNorm {j L : ℝ} {g : Vec3 → ℝ}
    (hL : 0 ≤ L) (hn : ∀ u, 0 ≤ g u)
    (hb : ∀ u, ang u ^ j * g u ≤ L) :
    weightedNormVel j g ≤ L := by
  unfold weightedNormVel
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (tail_weightedSup hn hb)).trans (le_of_eq (ENNReal.toReal_ofReal hL))

private lemma tail_coord_le (v w : Vec3) :
    |w 0 - v 0| ≤ ‖v - w‖ := by
  have he := norm_sq_vec3 (v - w)
  simp only [PiLp.sub_apply] at he
  have hsq : |w 0 - v 0| ^ 2 ≤ ‖v - w‖ ^ 2 := by
    rw [sq_abs, he]
    nlinarith [sq_nonneg (v 1 - w 1), sq_nonneg (v 2 - w 2)]
  nlinarith [abs_nonneg (w 0 - v 0), norm_nonneg (v - w)]

private lemma tail_decay_integrable {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {g : Vec3 → ℝ} (hm : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ M / ang w ^ p) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) volume := by
  have hi := integrable_ang_rpow_neg (α := p - 1) (by linarith)
  have hv := ang_pos v
  refine (hi.const_mul (2 * ang v * M)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun w => by
    have hw := ang_pos w
    have hw' := Real.rpow_pos_of_pos hw p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
    calc
      ‖v - w‖ * g w ≤ (2 * ang v * ang w) * (M / ang w ^ p) :=
        mul_le_mul (norm_sub_le_two_ang_mul v w) (hb w) (hn w) (by positivity)
      _ = 2 * ang v * M * ang w ^ (-(p - 1)) := by
        rw [show -(p - 1) = (1 : ℝ) - p by ring,
          Real.rpow_sub hw, Real.rpow_one]
        ring

private lemma tail_fast_integrand {p M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    {g : Vec3 → ℝ} (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ M / ang w ^ p)
    (v w : Vec3) (hw : η * ang v ≤ ang w) :
    ‖v - w‖ * g w ≤
      (2 * M / η ^ 2) / ang v * ang w ^ (-(p - 3)) := by
  have hv := ang_pos v
  have hu := ang_pos w
  have hu' := Real.rpow_pos_of_pos hu p
  have hs : η ^ 2 * ang v ^ 2 ≤ ang w ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη.le hv.le) hw 2
  calc
    ‖v - w‖ * g w ≤ (2 * ang v * ang w) * (M / ang w ^ p) :=
      mul_le_mul (norm_sub_le_two_ang_mul v w) (hb w) (hn w) (by positivity)
    _ = (2 * M / η ^ 2) / ang v *
          ((η ^ 2 * ang v ^ 2) * ang w / ang w ^ p) := by
      field_simp
      <;> ring
    _ ≤ (2 * M / η ^ 2) / ang v * (ang w ^ 2 * ang w / ang w ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hu.le) hu'.le
    _ = (2 * M / η ^ 2) / ang v * ang w ^ (-(p - 3)) := by
      have h3 : ang w ^ (3 : ℝ) = ang w ^ 2 * ang w := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [show -(p - 3) = (3 : ℝ) - p by ring, Real.rpow_sub hu, h3]

private noncomputable def tailMoment (p : ℝ) : ℝ :=
  ∫ w : Vec3, ang w ^ (-(p - 3))

private lemma tailMoment_nonneg (p : ℝ) : 0 ≤ tailMoment p := by
  unfold tailMoment
  exact integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _

private lemma tail_nu_nonneg {g : Vec3 → ℝ} (hn : ∀ w, 0 ≤ g w) (v : Vec3) :
    0 ≤ nu g v := by
  unfold nu
  exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hn w)

private lemma tail_nu_compare {p M η : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    (hη : 0 < η) {g F : Vec3 → ℝ}
    (hgm : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hgb : ∀ w, g w ≤ M / ang w ^ p)
    (hFm : Measurable F) (hFn : ∀ w, 0 ≤ F w)
    (hFb : ∀ w, F w ≤ M / ang w ^ p)
    (v : Vec3) (hs : ∀ w, ang w < η * ang v → F w ≤ g w) :
    nu F v ≤ nu g v + (2 * M / η ^ 2 * tailMoment p) / ang v := by
  have hi := integrable_ang_rpow_neg (α := p - 3) (by linarith)
  have hgi := tail_decay_integrable hp hM hgm hgn hgb v
  have hFi := tail_decay_integrable hp hM hFm hFn hFb v
  let c := (2 * M / η ^ 2) / ang v
  have hc : 0 ≤ c := by
    have hv := ang_pos v
    unfold c
    positivity
  have hci := hi.const_mul c
  unfold nu
  calc
    _ ≤ ∫ w : Vec3, ‖v - w‖ * g w + c * ang w ^ (-(p - 3)) := by
      apply integral_mono hFi (hgi.add hci)
      intro w
      rcases lt_or_ge (ang w) (η * ang v) with h | h
      · exact (mul_le_mul_of_nonneg_left (hs w h) (norm_nonneg _)).trans
          (le_add_of_nonneg_right
            (mul_nonneg hc (Real.rpow_nonneg (ang_pos w).le _)))
      · exact (tail_fast_integrand hM hη hFn hFb v w h).trans
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (hgn w)))
    _ = _ := by
      rw [integral_add hgi hci, integral_const_mul]
      unfold c tailMoment
      ring

private lemma tail_direction_compare {p M η η' : ℝ}
    (hp : 6 < p) (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ η')
    {F : Vec3 → ℝ} (hFm : Measurable F) (hFn : ∀ w, 0 ≤ F w)
    (hFb : ∀ w, F w ≤ M / ang w ^ p) (v : Vec3) :
    (∫ w in {w : Vec3 | η' * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤
      (2 * M / η ^ 2 * tailMoment p) / ang v := by
  let s := {w : Vec3 | η' * ang v ≤ ang w}
  let c := (2 * M / η ^ 2) / ang v
  have hv := ang_pos v
  have hc : 0 ≤ c := by unfold c; positivity
  have hi := (integrable_ang_rpow_neg (α := p - 3) (by linarith)).const_mul c
  have hsi : Integrable (fun w : Vec3 => |w 0 - v 0| * F w) volume := by
    refine (tail_decay_integrable hp hM hFm hFn hFb v).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hFn w))]
      exact mul_le_mul_of_nonneg_right (tail_coord_le v w) (hFn w)
  have hs : MeasurableSet s := measurableSet_le measurable_const tail_ang_meas
  change (∫ w in s, |w 0 - v 0| * F w) ≤ _
  rw [← integral_indicator hs]
  calc
    _ ≤ ∫ w : Vec3, c * ang w ^ (-(p - 3)) := by
      apply integral_mono (hsi.indicator hs) hi
      intro w
      by_cases hw : w ∈ s
      · rw [indicator_of_mem hw]
        exact (mul_le_mul_of_nonneg_right (tail_coord_le v w) (hFn w)).trans
          (tail_fast_integrand hM hη hFn hFb v w
            ((mul_le_mul_of_nonneg_right hη' hv.le).trans hw))
      · rw [indicator_of_notMem hw]
        exact mul_nonneg hc (Real.rpow_nonneg (ang_pos w).le _)
    _ = _ := by
      rw [integral_const_mul]
      unfold c tailMoment
      ring

private lemma tail_gain_from_zhu {p j M η η' K L : ℝ}
    (hp : 6 < p) (hM : 0 ≤ M) (hη : 0 < η) (hη' : η ≤ η')
    (hη'₁ : η' < 1 / 2) (hK : 0 < K) (hL : 0 ≤ L)
    (hz : ∀ (F : Vec3 → ℝ), Measurable F → (∀ w, 0 ≤ F w) →
      weightedSupENNVel j F < ⊤ → ∀ v : Vec3,
      ang v ^ j * Qplus F F v ≤ weightedNormVel j F *
        ((1 - η') * nu F v + K *
          ∫ w in {w : Vec3 | η' * ang v ≤ ang w}, |w 0 - v 0| * F w))
    {g F : Vec3 → ℝ}
    (hgm : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hgb : ∀ w, g w ≤ M / ang w ^ p)
    (hFm : Measurable F) (hFn : ∀ w, 0 ≤ F w)
    (hFb : ∀ w, F w ≤ M / ang w ^ p)
    (v : Vec3) (hs : ∀ w, ang w < η * ang v → F w ≤ g w)
    (hw : ∀ w, ang w ^ j * F w ≤ L * ang v ^ j) :
    Qplus F F v ≤ L * ((1 - η) * nu g v +
      ((1 + K) * (2 * M / η ^ 2 * tailMoment p)) / ang v) := by
  have hv := ang_pos v
  have hvj := Real.rpow_pos_of_pos hv j
  have hfin := (tail_weightedSup hFn hw).trans_lt ENNReal.ofReal_lt_top
  have hnrm := tail_weightedNorm (mul_nonneg hL hvj.le) hFn hw
  have hnu := tail_nu_compare hp hM hη hgm hgn hgb hFm hFn hFb v hs
  have hdir := tail_direction_compare hp hM hη hη' hFm hFn hFb v
  have hnu₀ := tail_nu_nonneg hgn v
  have hnuF := tail_nu_nonneg hFn v
  have hE : 0 ≤ (2 * M / η ^ 2 * tailMoment p) / ang v := by
    have hI := tailMoment_nonneg p
    positivity
  have hdir₀ : 0 ≤ ∫ w in {w : Vec3 | η' * ang v ≤ ang w},
      |w 0 - v 0| * F w :=
    integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hFn w)
  have hbr : (1 - η') * nu F v +
        K * (∫ w in {w : Vec3 | η' * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤
      (1 - η) * nu g v + ((1 + K) * (2 * M / η ^ 2 * tailMoment p)) / ang v := by
    have h₁ := mul_le_mul_of_nonneg_left hnu (by linarith : 0 ≤ 1 - η')
    have h₂ := mul_le_mul_of_nonneg_left hdir hK.le
    have h₃ := mul_le_mul_of_nonneg_right hη' hnu₀
    have h₄ := mul_nonneg (hη.le.trans hη') hE
    rw [mul_div_assoc]
    nlinarith
  have hbr₀ : 0 ≤ (1 - η') * nu F v +
        K * (∫ w in {w : Vec3 | η' * ang v ≤ ang w}, |w 0 - v 0| * F w) :=
    add_nonneg (mul_nonneg (by linarith) hnuF) (mul_nonneg hK.le hdir₀)
  apply le_of_mul_le_mul_left _ hvj
  calc
    _ ≤ _ := hz F hFm hFn hfin v
    _ ≤ (L * ang v ^ j) * ((1 - η) * nu g v +
          ((1 + K) * (2 * M / η ^ 2 * tailMoment p)) / ang v) :=
      mul_le_mul hnrm hbr hbr₀ (mul_nonneg hL hvj.le)
    _ = _ := by ring

private lemma tail_pair_lower (v w : Vec3) (σ : Sphere2) :
    ang w / 2 ≤ ang (vPost v w σ.1) * ang (wPost v w σ.1) := by
  have ha := one_le_ang (vPost v w σ.1)
  have hb := one_le_ang (wPost v w σ.1)
  have hw := ang_pos w
  have he :
      ang (vPost v w σ.1) ^ 2 + ang (wPost v w σ.1) ^ 2 =
      ang v ^ 2 + ang w ^ 2 := by
    rw [ang_sq, ang_sq, ang_sq, ang_sq]
    linarith [norm_sq_vPost_add_wPost v w σ]
  have ha2 : 1 ≤ ang (vPost v w σ.1) ^ 2 := one_le_pow₀ ha
  have hb2 : 1 ≤ ang (wPost v w σ.1) ^ 2 := one_le_pow₀ hb
  have hsq : (ang w / 2) ^ 2 ≤ (ang (vPost v w σ.1) * ang (wPost v w σ.1)) ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2), sq_nonneg (ang v),
      sq_nonneg (ang w)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma tail_pair_integrable {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {g : Vec3 → ℝ} (hgm : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hgb : ∀ w, g w ≤ M / ang w ^ p) (v : Vec3) :
    Integrable (fun q : Vec3 × Sphere2 =>
      ‖v - q.1‖ * (g (vPost v q.1 q.2.1) * g (wPost v q.1 q.2.1)))
      ((volume : Measure Vec3).prod sphereProb) := by
  have hi := (integrable_ang_rpow_neg (α := p - 1) (by linarith)).const_mul
    (2 * ang v * (M ^ 2 * 2 ^ p))
  have hi' : Integrable (fun q : Vec3 × Sphere2 =>
      2 * ang v * (M ^ 2 * 2 ^ p) * ang q.1 ^ (-(p - 1)))
      ((volume : Measure Vec3).prod sphereProb) := hi.comp_fst _
  have hm : Measurable (fun q : Vec3 × Sphere2 =>
      ‖v - q.1‖ * (g (vPost v q.1 q.2.1) * g (wPost v q.1 q.2.1))) := by
    have h1 : Measurable (fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1) := by
      unfold vPost; fun_prop
    have h2 : Measurable (fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1) := by
      unfold wPost; fun_prop
    have h3 : Measurable (fun q : Vec3 × Sphere2 => ‖v - q.1‖) := by fun_prop
    exact h3.mul ((hgm.comp h1).mul (hgm.comp h2))
  refine hi'.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  obtain ⟨w, σ⟩ := q
  dsimp only
  have hv := ang_pos v
  have hw := ang_pos w
  have hx := ang_pos (vPost v w σ.1)
  have hy := ang_pos (wPost v w σ.1)
  have hxp := Real.rpow_pos_of_pos hx p
  have hyp := Real.rpow_pos_of_pos hy p
  have hwp := Real.rpow_pos_of_pos hw p
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _)))]
  have hpow : ang w ^ p / 2 ^ p ≤ ang (vPost v w σ.1) ^ p * ang (wPost v w σ.1) ^ p := by
    rw [← Real.div_rpow hw.le two_pos.le, ← Real.mul_rpow hx.le hy.le]
    exact Real.rpow_le_rpow (by positivity) (tail_pair_lower v w σ) (by linarith)
  have hprod : g (vPost v w σ.1) * g (wPost v w σ.1) ≤ M ^ 2 * 2 ^ p / ang w ^ p := by
    calc
      _ ≤ M / ang (vPost v w σ.1) ^ p * (M / ang (wPost v w σ.1) ^ p) :=
        mul_le_mul (hgb _) (hgb _) (hgn _) (by positivity)
      _ = M ^ 2 / (ang (vPost v w σ.1) ^ p * ang (wPost v w σ.1) ^ p) := by
        rw [div_mul_div_comm, sq]
      _ ≤ M ^ 2 / (ang w ^ p / 2 ^ p) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow
      _ = _ := by rw [div_div_eq_mul_div]
  calc
    _ ≤ (2 * ang v * ang w) * (M ^ 2 * 2 ^ p / ang w ^ p) :=
      mul_le_mul (norm_sub_le_two_ang_mul v w) hprod (mul_nonneg (hgn _) (hgn _)) (by positivity)
    _ = _ := by
      rw [show -(p - 1) = (1 : ℝ) - p by ring, Real.rpow_sub hw, Real.rpow_one]
      ring

private lemma tail_Qplus_eq {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M)
    {g : Vec3 → ℝ} (hgm : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hgb : ∀ w, g w ≤ M / ang w ^ p) (v : Vec3) :
    Qplus g g v = ∫ q : Vec3 × Sphere2,
      ‖v - q.1‖ * (g (vPost v q.1 q.2.1) * g (wPost v q.1 q.2.1))
      ∂((volume : Measure Vec3).prod sphereProb) := by
  rw [integral_prod _ (tail_pair_integrable hp hM hgm hgn hgb v)]
  rfl

private lemma tail_integrate_mixed {p M a b d : ℝ}
    (hp : 6 < p) (hM : 0 ≤ M)
    {g P Q' F : Vec3 → ℝ}
    (hgm : Measurable g) (hPm : Measurable P) (hQm : Measurable Q')
    (hFm : Measurable F)
    (hgn : ∀ w, 0 ≤ g w) (hPn : ∀ w, 0 ≤ P w)
    (hQn : ∀ w, 0 ≤ Q' w) (hFn : ∀ w, 0 ≤ F w)
    (hgb : ∀ w, g w ≤ M / ang w ^ p)
    (hPb : ∀ w, P w ≤ M / ang w ^ p)
    (hQb : ∀ w, Q' w ≤ M / ang w ^ p)
    (hFb : ∀ w, F w ≤ M / ang w ^ p)
    (v : Vec3)
    (hprod : ∀ w : Vec3, ∀ σ : Sphere2,
      let x := vPost v w σ.1
      let y := wPost v w σ.1
      d * (g x * g y) ≤ a * (P x * P y) + b * (Q' x * Q' y) + d * (F x * F y)) :
    d * Qplus g g v ≤ a * Qplus P P v + b * Qplus Q' Q' v + d * Qplus F F v := by
  have hg := tail_pair_integrable hp hM hgm hgn hgb v
  have hP := tail_pair_integrable hp hM hPm hPn hPb v
  have hQ := tail_pair_integrable hp hM hQm hQn hQb v
  have hF := tail_pair_integrable hp hM hFm hFn hFb v
  rw [tail_Qplus_eq hp hM hgm hgn hgb, tail_Qplus_eq hp hM hPm hPn hPb,
    tail_Qplus_eq hp hM hQm hQn hQb, tail_Qplus_eq hp hM hFm hFn hFb,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hP.const_mul a) (hQ.const_mul b)]
  have hS : Integrable (fun q : Vec3 × Sphere2 =>
      a * (‖v - q.1‖ * (P (vPost v q.1 q.2.1) * P (wPost v q.1 q.2.1))) +
        b * (‖v - q.1‖ * (Q' (vPost v q.1 q.2.1) * Q' (wPost v q.1 q.2.1))))
      ((volume : Measure Vec3).prod sphereProb) := (hP.const_mul a).add (hQ.const_mul b)
  rw [← integral_add hS (hF.const_mul d)]
  refine integral_mono (hg.const_mul d) (hS.add (hF.const_mul d)) fun q => ?_
  have h := mul_le_mul_of_nonneg_left (hprod q.1 q.2) (norm_nonneg (v - q.1))
  dsimp only at h ⊢
  linarith

private lemma tail_gain_pointwise (H : CitedInputs) {p q W : ℝ}
    (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) :
    ∃ η E : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 ≤ E ∧
      ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ (g : Vec3 → ℝ), Measurable g → (∀ w, 0 ≤ g w) →
      (∀ w, g w ≤ W / ang w ^ p) →
      (∀ w, g w ≤ tailWeight p q A B w) →
      ∀ v : Vec3, Qplus g g v ≤
        tailWeight p q A B v * ((1 - η) * nu g v + E / ang v) := by
  obtain ⟨ηp, Kp, hηp, hηp₁, hKp, hzp⟩ := H.gainLoss p hp
  obtain ⟨ηq, Kq, hηq, hηq₁, hKq, hzq⟩ :=
    H.gainLoss q (hp.trans_le hq)
  let η := min ηp ηq
  let D := (1 / η) ^ (q - p)
  let M := D * W
  let J := 2 * M / η ^ 2 * tailMoment p
  let C := (1 + max Kp Kq) * J
  have hη : 0 < η := lt_min hηp hηq
  have hηp' : η ≤ ηp := min_le_left _ _
  have hηq' : η ≤ ηq := min_le_right _ _
  have hη₁ : η < 1 / 2 := hηp'.trans_lt hηp₁
  have hη₂ : η ≤ 1 := by linarith
  have hW₀ : 0 < W := by linarith
  have hD : 1 ≤ D := by
    apply Real.one_le_rpow _ (sub_nonneg.mpr hq)
    exact (le_div_iff₀ hη).mpr (by simpa using hη₂)
  have hD₀ : 0 ≤ D := by linarith
  have hM : 0 ≤ M := mul_nonneg hD₀ hW₀.le
  have hWM : W ≤ M := le_mul_of_one_le_left hW₀.le hD
  have hJ : 0 ≤ J :=
    mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (tailMoment_nonneg p)
  have hC : 0 ≤ C := mul_nonneg (by have := le_max_left Kp Kq; linarith) hJ
  have hCp : (1 + Kp) * J ≤ C :=
    mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left _ _) _) hJ
  have hCq : (1 + Kq) * J ≤ C :=
    mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right _ _) _) hJ
  refine ⟨η, (1 + D) * C, hη, hη₁, mul_nonneg (by linarith) hC, ?_⟩
  intro A B hA hB g hgm hgn hgb hg v
  let d := W / ang v ^ p
  let a := A / ang v ^ p
  let b := B / ang v ^ q
  let P := tailAux η p d v g
  let Q' := tailAux η q d v g
  let F := tailFast η v g
  have hv := ang_pos v
  have hd : 0 < d := div_pos hW₀ (Real.rpow_pos_of_pos hv _)
  have ha : 0 ≤ a := div_nonneg hA (Real.rpow_nonneg hv.le _)
  have hb : 0 ≤ b := div_nonneg hB (Real.rpow_nonneg hv.le _)
  have ht : tailWeight p q A B v = a + b := rfl
  have hgm' : ∀ w, g w ≤ M / ang w ^ p := fun w =>
    (hgb w).trans (div_le_div_of_nonneg_right hWM
      (Real.rpow_nonneg (ang_pos w).le _))
  have hPm : Measurable P := tailAux_meas hgm _ _ _ _
  have hQm : Measurable Q' := tailAux_meas hgm _ _ _ _
  have hFm : Measurable F := tailFast_meas hgm _ _
  have hPn : ∀ w, 0 ≤ P w := tailAux_nn hgn hd.le _ _ _
  have hQn : ∀ w, 0 ≤ Q' w := tailAux_nn hgn hd.le _ _ _
  have hFn : ∀ w, 0 ≤ F w := tailFast_nn hgn _ _
  have hPb : ∀ w, P w ≤ M / ang w ^ p :=
    tailAux_decay (p := p) (j := p) (q := q) le_rfl hq hW₀.le hη hη₂ hgb v
  have hQb : ∀ w, Q' w ≤ M / ang w ^ p :=
    tailAux_decay (p := p) (j := q) (q := q) hq le_rfl hW₀.le hη hη₂ hgb v
  have hFb : ∀ w, F w ≤ M / ang w ^ p := by
    intro w
    have he : F w ≤ g w := by
      unfold F tailFast
      split
      · exact le_rfl
      · exact hgn w
    exact he.trans (hgm' w)
  have hPs : ∀ w, ang w < η * ang v → P w ≤ g w := by
    intro w hw
    simp [P, tailAux, not_le.mpr hw]
  have hQs : ∀ w, ang w < η * ang v → Q' w ≤ g w := by
    intro w hw
    simp [Q', tailAux, not_le.mpr hw]
  have hFs : ∀ w, ang w < η * ang v → F w ≤ (fun _ : Vec3 => (0 : ℝ)) w := by
    intro w hw
    simp [F, tailFast, not_le.mpr hw]
  have hzero : ∀ w : Vec3, (0 : ℝ) ≤ M / ang w ^ p :=
    fun w => div_nonneg hM (Real.rpow_nonneg (ang_pos w).le _)
  have hP : Qplus P P v ≤ d * ((1 - η) * nu g v + C / ang v) := by
    refine (tail_gain_from_zhu hp hM hη hηp' hηp₁ hKp hd.le hzp
      hgm hgn hgm' hPm hPn hPb v hPs
      (tailAux_weight le_rfl hW₀.le hη₂ hgb v)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right hCp hv.le) _) hd.le
  have hQ : Qplus Q' Q' v ≤ d * ((1 - η) * nu g v + C / ang v) := by
    refine (tail_gain_from_zhu hp hM hη hηq' hηq₁ hKq hd.le hzq
      hgm hgn hgm' hQm hQn hQb v hQs
      (tailAux_weight hq hW₀.le hη₂ hgb v)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right hCq hv.le) _) hd.le
  have hF : Qplus F F v ≤ D * (a + b) * (C / ang v) := by
    have hL : 0 ≤ D * tailWeight p q A B v :=
      mul_nonneg hD₀ (tailWeight_nonneg hA hB _ _ _)
    have h := tail_gain_from_zhu hp hM hη hηp' hηp₁ hKp hL hzp
      (g := fun _ : Vec3 => (0 : ℝ)) measurable_const (fun _ => le_rfl)
      hzero hFm hFn hFb v hFs (tailFast_weight hq hA hB hη hη₂ hg v)
    have hnz : nu (fun _ : Vec3 => (0 : ℝ)) v = 0 := by simp [nu]
    rw [hnz, mul_zero, zero_add, ht] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hCp hv.le) (mul_nonneg hD₀ (add_nonneg ha hb)))
  have hprod : d * Qplus g g v ≤
      a * Qplus P P v + b * Qplus Q' Q' v + d * Qplus F F v := by
    apply tail_integrate_mixed hp hM hgm hPm hQm hFm hgn hPn hQn hFn
      hgm' hPb hQb hFb v
    intro w σ
    exact tail_mixed_product hA hB hW₀ hgn hg v _ _
      (tail_collision_fast hη₁ v w σ)
  apply le_of_mul_le_mul_left _ hd
  rw [ht]
  calc
    _ ≤ _ := hprod
    _ ≤ a * (d * ((1 - η) * nu g v + C / ang v)) +
        b * (d * ((1 - η) * nu g v + C / ang v)) +
        d * (D * (a + b) * (C / ang v)) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hP ha)
        (mul_le_mul_of_nonneg_left hQ hb))
        (mul_le_mul_of_nonneg_left hF hd.le)
    _ = _ := by ring

private lemma tail_gain_ae_of_pointwise {p q A B W η E : ℝ}
    (hp : 6 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hgain : ∀ (g : Vec3 → ℝ), Measurable g → (∀ w, 0 ≤ g w) →
      (∀ w, g w ≤ W / ang w ^ p) →
      (∀ w, g w ≤ tailWeight p q A B w) →
      ∀ v : Vec3, Qplus g g v ≤
        tailWeight p q A B v * ((1 - η) * nu g v + E / ang v))
    {g : Vec3 → ℝ} (hm : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ W / ang w ^ p)
    (hgt : ∀ᵐ w : Vec3 ∂volume, g w ≤ tailWeight p q A B w) :
    ∀ᵐ v : Vec3 ∂volume, Qplus g g v ≤
      tailWeight p q A B v * ((1 - η) * nu g v + E / ang v) := by
  let k : Vec3 → ℝ := fun w => min (g w) (min (W / ang w ^ p) (tailWeight p q A B w))
  have ha := tail_ang_meas
  have ht := tailWeight_meas p q A B
  have hkm : Measurable k := hm.min ((measurable_const.div (ha.pow_const p)).min ht)
  have hkn : ∀ w, 0 ≤ k w := fun w => le_min (hn w)
    (le_min (div_nonneg hW (Real.rpow_nonneg (ang_pos w).le _)) (tailWeight_nonneg hA hB p q w))
  have hk₁ : ∀ w, k w ≤ W / ang w ^ p := fun w => (min_le_right _ _).trans (min_le_left _ _)
  have hk₂ : ∀ w, k w ≤ tailWeight p q A B w := fun w => (min_le_right _ _).trans (min_le_right _ _)
  have hkg : ∀ᵐ w : Vec3 ∂volume, g w = k w := by
    filter_upwards [hgb, hgt] with w h₁ h₂
    exact (min_eq_left (le_min h₁ h₂)).symm
  have hfin : ∀ u : Vec3 → ℝ, (∀ w, 0 ≤ u w) → (∀ᵐ w : Vec3 ∂volume, u w ≤ W / ang w ^ p) →
      weightedSupENNVel p u < ⊤ := by
    intro u hu hub
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := W))
    unfold weightedSupENNVel
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hub] with w hw
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (hu w), mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)).mp hw
  filter_upwards [Qplus_mono_ae hp hm hkm hn hkn (hfin g hn hgb)
    (hfin k hkn (Eventually.of_forall hk₁)) (hkg.mono fun w hw => hw.le)] with v hv
  have hnu : nu g v = nu k v := by
    unfold nu
    apply integral_congr_ae
    filter_upwards [hkg] with w hw
    rw [hw]
  rw [hnu]
  exact hv.trans (hgain k hkm hkn hk₁ hk₂ v)

private lemma tail_Qplus_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      ‖q.1.1.2.2 - q.1.2‖ *
        (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
         f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
    have ha : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
      fun_prop
    have hb : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        (q.1.1.1, ((q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
      unfold vPost; fun_prop
    have hc : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        (q.1.1.1, ((q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
      unfold wPost; fun_prop
    exact ha.mul ((hf.comp hb).mul (hf.comp hc))
  exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

private lemma tail_nu_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 =>
      ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
    have ha : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
    have hb : Measurable (fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))) := by
      fun_prop
    exact ha.mul (hf.comp hb)
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

private lemma tail_gain_set {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (p q A B η E : ℝ) :
    MeasurableSet {y : ℝ × Phase |
      Qplus (fun w => f y.1 (y.2.1, w)) (fun w => f y.1 (y.2.1, w)) y.2.2 ≤
        tailWeight p q A B y.2.2 *
          ((1 - η) * nu (fun w => f y.1 (y.2.1, w)) y.2.2 + E / ang y.2.2)} := by
  have ha : Measurable (fun y : ℝ × Phase => ang y.2.2) := tail_ang_meas.comp measurable_snd.snd
  have ht : Measurable (fun y : ℝ × Phase => tailWeight p q A B y.2.2) :=
    (tailWeight_meas p q A B).comp measurable_snd.snd
  exact measurableSet_le (tail_Qplus_meas hf)
    (ht.mul (((tail_nu_meas hf).const_mul _).add (measurable_const.div ha)))

private lemma tail_gain_ae (H : CitedInputs) {p q W : ℝ}
    (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) :
    ∃ η E : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 ≤ E ∧
      ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ (g : Phase → ℝ), Measurable g → (∀ z, 0 ≤ g z) →
      phaseNorm p g ≤ ENNReal.ofReal W → TailBound p q A B g →
      ∀ᵐ z : Phase ∂volume,
        Qplus (fun w => g (z.1, w)) (fun w => g (z.1, w)) z.2 ≤
          tailWeight p q A B z.2 *
            ((1 - η) * nu (fun w => g (z.1, w)) z.2 + E / ang z.2) := by
  obtain ⟨η, E, hη, hη₁, hE, hgain⟩ := tail_gain_pointwise H hp hq hW
  refine ⟨η, E, hη, hη₁, hE, ?_⟩
  intro A B hA hB g hm hn hgb hgt
  have hW₀ : 0 ≤ W := by linarith
  have hgb' := tail_phase_ae hW₀ hgb
  have hslice : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume,
      Qplus (fun w => g (x, w)) (fun w => g (x, w)) v ≤
        tailWeight p q A B v * ((1 - η) * nu (fun w => g (x, w)) v + E / ang v) := by
    have hx₁ : ∀ᵐ x : ℝ ∂volume, ∀ᵐ w : Vec3 ∂volume,
        g (x, w) ≤ W / ang w ^ p :=
      Measure.ae_ae_of_ae_prod hgb'
    have hx₂ : ∀ᵐ x : ℝ ∂volume, ∀ᵐ w : Vec3 ∂volume,
        g (x, w) ≤ tailWeight p q A B w :=
      Measure.ae_ae_of_ae_prod hgt
    filter_upwards [hx₁, hx₂] with x hx₁ hx₂
    exact tail_gain_ae_of_pointwise hp hA hB hW₀ (hgain A B hA hB)
      (hm.comp (measurable_const.prodMk measurable_id)) (fun w => hn (x, w)) hx₁ hx₂
  have hmeas : MeasurableSet {z : Phase |
      Qplus (fun w => g (z.1, w)) (fun w => g (z.1, w)) z.2 ≤
        tailWeight p q A B z.2 *
          ((1 - η) * nu (fun w => g (z.1, w)) z.2 + E / ang z.2)} := by
    have hg' : Measurable (Function.uncurry (fun _ : ℝ => g)) := hm.comp measurable_snd
    have hmz : Measurable (fun z : Phase => ((0 : ℝ), z)) := by fun_prop
    have h := hmz (tail_gain_set hg' p q A B η E)
    simpa only [preimage_setOf_eq] using h
  exact (Measure.ae_prod_iff_ae_ae hmeas).mpr hslice

private noncomputable def tailShift (s : ℝ) (z : Phase) : Phase :=
  (z.1 + s * z.2 0, z.2)

private lemma tailShift_mp (s : ℝ) :
    MeasurePreserving (tailShift s) (volume : Measure Phase) volume := by
  have hm : Measurable (tailShift s) := by unfold tailShift; fun_prop
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change ((volume : Measure ℝ).prod (volume : Measure Vec3)) (tailShift s ⁻¹' S) =
    ((volume : Measure ℝ).prod (volume : Measure Vec3)) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v => ?_
  have hslice : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure ℝ) (s * v 0)).measure_preimage
    hslice.nullMeasurableSet

private lemma tailShift_inv (s : ℝ) (z : Phase) :
    tailShift s (tailShift (-s) z) = z := by
  ext <;> simp [tailShift] <;> ring

private lemma tail_ae_shift {s : ℝ} {P : Phase → Prop}
    (h : ∀ᵐ z : Phase ∂volume, P z) :
    ∀ᵐ z : Phase ∂volume, P (tailShift s z) :=
  (tailShift_mp s).quasiMeasurePreserving.ae h

private lemma tail_ae_unshift {s : ℝ} {P : Phase → Prop}
    (h : ∀ᵐ z : Phase ∂volume, P (tailShift s z)) :
    ∀ᵐ z : Phase ∂volume, P z := by
  have h' := (tailShift_mp (-s)).quasiMeasurePreserving.ae h
  filter_upwards [h'] with z hz
  simpa only [tailShift_inv] using hz

private lemma tail_path_gain {a b t₀ p q A B η E : ℝ}
    {f : ℝ → Phase → ℝ} (hm : Measurable (Function.uncurry f))
    (hg : ∀ s ∈ Icc a b, ∀ᵐ z : Phase ∂volume,
      Qplus (fun w => f s (z.1, w)) (fun w => f s (z.1, w)) z.2 ≤
        tailWeight p q A B z.2 *
          ((1 - η) * nu (fun w => f s (z.1, w)) z.2 + E / ang z.2)) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂volume.restrict (Ioc a b),
      Qplus (fun w => f s (z.1 + (s - t₀) * z.2 0, w))
        (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 ≤
        tailWeight p q A B z.2 *
          ((1 - η) * nu (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 +
            E / ang z.2) := by
  let P : Set (ℝ × Phase) := {y : ℝ × Phase |
      Qplus (fun w => f y.1 (y.2.1, w)) (fun w => f y.1 (y.2.1, w)) y.2.2 ≤
        tailWeight p q A B y.2.2 *
          ((1 - η) * nu (fun w => f y.1 (y.2.1, w)) y.2.2 + E / ang y.2.2)}
  have hP : MeasurableSet P := tail_gain_set hm p q A B η E
  have hsh : Measurable (fun y : ℝ × Phase => (y.1, tailShift (y.1 - t₀) y.2)) := by
    unfold tailShift; fun_prop
  have hS : MeasurableSet {y : ℝ × Phase | (y.1, tailShift (y.1 - t₀) y.2) ∈ P} := hsh hP
  have hae : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc a b), ∀ᵐ z : Phase ∂volume,
      (s, tailShift (s - t₀) z) ∈ P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact tail_ae_shift (P := fun z => (s, z) ∈ P) (hg s (Ioc_subset_Icc_self hs))
  exact (Measure.ae_ae_comm (p := fun s z => (s, tailShift (s - t₀) z) ∈ P) hS).mp hae

private lemma tail_scalar_drop {a b M η δ : ℝ} {y r N : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η < 1 / 2)
    (hδ : 0 ≤ δ) (hsmall : δ * (b - a) ≤ η / 4)
    (hya : y a ≤ M)
    (hri : IntervalIntegrable r volume a b)
    (hy : ∀ s ∈ Icc a b, y s = y a + ∫ u in a..s, r u)
    (hN : ∀ s ∈ Icc a b, 0 ≤ N s)
    (hloss : Real.log 8 ≤ ∫ s in a..b, N s)
    (hr : ∀ᵐ s ∂volume.restrict (Ioc a b),
      r s ≤ ((1 - η) * M - y s) * N s + δ * M) :
    y b ≤ (1 - η / 4) * M := by
  have hlog : 2 ≤ Real.log 8 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have hNi : IntervalIntegrable N volume a b := by
    by_contra hcon
    rw [intervalIntegral.integral_undef hcon] at hloss
    linarith
  have hr' : ∀ᵐ s ∂volume.restrict (Icc a b),
      r s ≤ ((1 - η) * M - y s) * N s + δ * M := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hδM : 0 ≤ δ * M := mul_nonneg hδ hM
  have hcont : ContinuousOn y (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hri left_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.add h).congr hy
  let c := (1 - η / 2) * M
  let Z := Icc a b ∩ y ⁻¹' Iic c
  have hZ : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  have hηM : 0 ≤ η * M := mul_nonneg hη.le hM
  rcases Z.eq_empty_or_nonempty with hne | hne
  · have habove : ∀ s ∈ Icc a b, c < y s := by
      intro s hs
      by_contra hcon
      have : s ∈ Z := ⟨hs, not_lt.mp hcon⟩
      rw [hne] at this
      exact this
    have hbound : (∫ s in a..b, r s) ≤ ∫ s in a..b, (-(η / 2 * M)) * N s + δ * M := by
      refine intervalIntegral.integral_mono_ae_restrict hab hri
        ((hNi.const_mul _).add intervalIntegrable_const) ?_
      filter_upwards [hr', ae_restrict_mem measurableSet_Icc] with s hs hsI
      have h1 := habove s hsI
      have h2 : (1 - η) * M - y s ≤ -(η / 2 * M) := by
        simp only [c] at h1
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (hN s hsI)
      linarith
    rw [intervalIntegral.integral_add (hNi.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hbound
    have h1 := hy b ⟨hab, le_rfl⟩
    have h2 : η / 2 * M * 2 ≤ η / 2 * M * ∫ s in a..b, N s :=
      mul_le_mul_of_nonneg_left (hlog.trans hloss) (by linarith)
    have h3 : δ * (b - a) * M ≤ η / 4 * M := mul_le_mul_of_nonneg_right hsmall hM
    nlinarith
  · obtain ⟨s₀, hs₀, hmax⟩ := hZ.exists_isGreatest hne
    have hsI : s₀ ∈ Icc a b := hs₀.1
    have hys : y s₀ ≤ c := hs₀.2
    have hsub : uIcc s₀ b ⊆ uIcc a b := by
      rw [uIcc_of_le hsI.2, uIcc_of_le hab]
      exact Icc_subset_Icc_left hsI.1
    have hri₁ : IntervalIntegrable r volume s₀ b := hri.mono_set hsub
    have hri₀ : IntervalIntegrable r volume a s₀ := hri.mono_set (by
      rw [uIcc_of_le hsI.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hsI.2)
    have hbound : (∫ s in s₀..b, r s) ≤ ∫ _s in s₀..b, δ * M := by
      refine intervalIntegral.integral_mono_ae_restrict hsI.2 hri₁ intervalIntegrable_const ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hr'' : ∀ᵐ s ∂volume.restrict (Ioc s₀ b),
          r s ≤ ((1 - η) * M - y s) * N s + δ * M :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hsI.1) hr
      filter_upwards [hr'', ae_restrict_mem measurableSet_Ioc] with s hs hsJ
      have hsab : s ∈ Icc a b := ⟨hsI.1.trans hsJ.1.le, hsJ.2⟩
      have h1 : c < y s := by
        by_contra hcon
        exact absurd (hmax ⟨hsab, not_lt.mp hcon⟩) (not_le.mpr hsJ.1)
      have h2 : (1 - η) * M - y s ≤ 0 := by
        simp only [c] at h1
        linarith
      have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (hN s hsab)
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    have h1 := hy b ⟨hab, le_rfl⟩
    have h2 := hy s₀ hsI
    have h3 := intervalIntegral.integral_add_adjacent_intervals hri₀ hri₁
    have h4 : (b - s₀) * (δ * M) ≤ (b - a) * (δ * M) :=
      mul_le_mul_of_nonneg_right (by linarith [hsI.1]) hδM
    have h5 : δ * (b - a) * M ≤ η / 4 * M := mul_le_mul_of_nonneg_right hsmall hM
    simp only [c] at hys
    linarith

private lemma tail_mild_subinterval {t₀ T a b : ℝ} {y r : ℝ → ℝ}
    (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (h : ∀ s ∈ Icc t₀ T, IntervalIntegrable r volume t₀ s ∧
      y s = y t₀ + ∫ u in t₀..s, r u) :
    IntervalIntegrable r volume a b ∧
      ∀ s ∈ Icc a b, y s = y a + ∫ u in a..s, r u := by
  have hi : ∀ s ∈ Icc a b, IntervalIntegrable r volume a s := by
    intro s hs
    have h₁ := (h a ⟨ha, hab.trans hb⟩).1
    have h₂ := (h s ⟨ha.trans hs.1, hs.2.trans hb⟩).1
    exact h₁.symm.trans h₂
  refine ⟨hi b ⟨hab, le_rfl⟩, ?_⟩
  intro s hs
  have h₁ := h a ⟨ha, hab.trans hb⟩
  have h₂ := h s ⟨ha.trans hs.1, hs.2.trans hb⟩
  rw [h₂.2, h₁.2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁.1 (hi s hs)]

private lemma tail_one_window {p q W t₀ T T₁ A B η E R t : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hq : p ≤ q) (hW : 1 ≤ W) (hT₁ : 1 ≤ T₁)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : 1 ≤ R) (hBR : W * R ^ (q - p) ≤ B)
    (hη : 0 < η) (hη₁ : η < 1 / 2) (hE : 0 ≤ E)
    (hsmall : E * T₁ ≤ η / 4 * R)
    (ht : t ∈ Icc (t₀ + T₁) T)
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    (hw : ∀ s ∈ Icc t₀ T, phaseNorm p (f s) ≤ ENNReal.ofReal W)
    (hl : LossBound T₁ (Real.log 8) t₀ T f)
    (hb : ∀ s ∈ Icc (t - T₁) t, TailBound p q A B (f s))
    (hgain : ∀ (g : Phase → ℝ), Measurable g → (∀ z, 0 ≤ g z) →
      phaseNorm p g ≤ ENNReal.ofReal W → TailBound p q A B g →
      ∀ᵐ z : Phase ∂volume,
        Qplus (fun w => g (z.1, w)) (fun w => g (z.1, w)) z.2 ≤
          tailWeight p q A B z.2 *
            ((1 - η) * nu (fun w => g (z.1, w)) z.2 + E / ang z.2)) :
    TailBound p q ((1 - η / 4) * A) B (f t) := by
  have ha : t₀ ≤ t - T₁ := by linarith [ht.1]
  have hab : t - T₁ ≤ t := by linarith
  have ht' : t ∈ Icc t₀ T := ⟨ha.trans hab, ht.2⟩
  have hsub : Icc (t - T₁) t ⊆ Icc t₀ T :=
    fun _ hs => ⟨ha.trans hs.1, hs.2.trans ht.2⟩
  have hm : ∀ s, Measurable (f s) := fun s =>
    hf.meas.comp (measurable_const.prodMk measurable_id)
  have hpg := tail_path_gain (t₀ := t₀) (a := t - T₁) (b := t)
    (p := p) (q := q) (A := A) (B := B) (η := η) (E := E)
    hf.meas (fun s hs => hgain (f s) (hm s) (hf.nonneg s (hsub hs))
      (hw s (hsub hs)) (hb s hs))
  have hstart := tail_ae_shift (s := t - T₁ - t₀)
    (hb (t - T₁) ⟨le_rfl, hab⟩)
  have hend := tail_ae_shift (s := t - t₀)
    (tail_phase_ae (by linarith : 0 ≤ W) (hw t ht'))
  unfold TailBound
  apply tail_ae_unshift (s := t - t₀)
  filter_upwards [hf.mild, hl, hpg, hstart, hend] with z hmil hlz hpgz hstartz hendz
  let y : ℝ → ℝ := fun s => f s (z.1 + (s - t₀) * z.2 0, z.2)
  let G : ℝ → Vec3 → ℝ := fun s w => f s (z.1 + (s - t₀) * z.2 0, w)
  let N : ℝ → ℝ := fun s => nu (G s) z.2
  let r : ℝ → ℝ := fun s => Q (G s) z.2
  have hmi : ∀ s ∈ Icc t₀ T, IntervalIntegrable r volume t₀ s ∧
      y s = y t₀ + ∫ u in t₀..s, r u := by
    intro s hs
    have h := hmil s hs
    refine ⟨h.1, ?_⟩
    simpa [y, r, G] using h.2
  obtain ⟨hri, hy⟩ := tail_mild_subinterval ha hab ht.2 hmi
  have hv := ang_pos z.2
  change y t ≤ tailWeight p q ((1 - η / 4) * A) B z.2
  by_cases hvR : ang z.2 ≤ R
  · have hlow := tail_low_velocity hq (by linarith : 0 ≤ W) hvR
    have h₁ : y t ≤ W / ang z.2 ^ p := hendz
    have h₂ : W * R ^ (q - p) / ang z.2 ^ q ≤ B / ang z.2 ^ q :=
      div_le_div_of_nonneg_right hBR (Real.rpow_nonneg hv.le _)
    have h₃ : 0 ≤ (1 - η / 4) * A / ang z.2 ^ p :=
      div_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg hv.le _)
    exact (h₁.trans (hlow.trans h₂)).trans (le_add_of_nonneg_left h₃)
  · have hRv : R ≤ ang z.2 := le_of_not_ge hvR
    have hδ : E / ang z.2 * (t - (t - T₁)) ≤ η / 4 := by
      rw [show t - (t - T₁) = T₁ by ring, div_mul_eq_mul_div]
      apply (div_le_iff₀ hv).mpr
      exact hsmall.trans (mul_le_mul_of_nonneg_left hRv (by linarith))
    have hn : ∀ s ∈ Icc (t - T₁) t, 0 ≤ N s := by
      intro s hs
      exact tail_nu_nonneg (fun w => hf.nonneg s (hsub hs) _) _
    have hr : ∀ᵐ s ∂volume.restrict (Ioc (t - T₁) t),
        r s ≤ ((1 - η) * tailWeight p q A B z.2 - y s) * N s +
          E / ang z.2 * tailWeight p q A B z.2 := by
      filter_upwards [hpgz] with s hs
      change Qplus (G s) (G s) z.2 ≤
        tailWeight p q A B z.2 * ((1 - η) * N s + E / ang z.2) at hs
      change Qplus (G s) (G s) z.2 - y s * N s ≤ _
      linarith
    have hya : y (t - T₁) ≤ tailWeight p q A B z.2 := hstartz
    have hdrop := tail_scalar_drop hab (tailWeight_nonneg hA hB p q z.2)
      hη hη₁ (div_nonneg hE hv.le) hδ hya hri hy hn (hlz t ht) hr
    refine hdrop.trans ?_
    have hb' : 0 ≤ B / ang z.2 ^ q := div_nonneg hB (Real.rpow_nonneg hv.le _)
    unfold tailWeight
    rw [mul_div_assoc]
    nlinarith [mul_nonneg hη.le hb']

private lemma tail_window_induction {p q W t₀ T T₁ B η E R : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hq : p ≤ q) (hW : 1 ≤ W) (hT₁ : 1 ≤ T₁)
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hBR : W * R ^ (q - p) ≤ B)
    (hη : 0 < η) (hη₁ : η < 1 / 2) (hE : 0 ≤ E)
    (hsmall : E * T₁ ≤ η / 4 * R)
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    (hw : ∀ s ∈ Icc t₀ T, phaseNorm p (f s) ≤ ENNReal.ofReal W)
    (hl : LossBound T₁ (Real.log 8) t₀ T f)
    (hgain : ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ (g : Phase → ℝ), Measurable g → (∀ z, 0 ≤ g z) →
      phaseNorm p g ≤ ENNReal.ofReal W → TailBound p q A B g →
      ∀ᵐ z : Phase ∂volume,
        Qplus (fun w => g (z.1, w)) (fun w => g (z.1, w)) z.2 ≤
          tailWeight p q A B z.2 *
            ((1 - η) * nu (fun w => g (z.1, w)) z.2 + E / ang z.2)) :
    ∀ n : ℕ, ∀ t ∈ Icc (t₀ + (n : ℝ) * T₁) T,
      TailBound p q ((1 - η / 4) ^ n * W) B (f t) := by
  have hρ : 0 < 1 - η / 4 := by linarith
  have hW₀ : 0 ≤ W := by linarith
  have hT₀ : 0 ≤ T₁ := by linarith
  intro n
  induction n with
  | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul, add_zero] at ht
      simp only [pow_zero, one_mul]
      exact tail_initial_bound hW₀ hB (hw t ht)
  | succ n ih =>
      intro t ht
      have hnt : 0 ≤ (n : ℝ) * T₁ := mul_nonneg (Nat.cast_nonneg _) hT₀
      have ht₁ := ht.1
      rw [Nat.cast_succ, add_mul, one_mul] at ht₁
      have ht' : t ∈ Icc (t₀ + T₁) T := ⟨by linarith, ht.2⟩
      have hA : 0 ≤ (1 - η / 4) ^ n * W :=
        mul_nonneg (pow_nonneg hρ.le _) hW₀
      have hb : ∀ s ∈ Icc (t - T₁) t,
          TailBound p q ((1 - η / 4) ^ n * W) B (f s) := by
        intro s hs
        exact ih s ⟨by linarith [hs.1], hs.2.trans ht.2⟩
      rw [pow_succ', mul_assoc]
      exact tail_one_window hq hW hT₁ hA hB hR hBR hη hη₁ hE hsmall
        ht' hf hw hl hb (hgain _ _ hA hB)

private lemma tail_geometric_to_exp {η T₁ W t₀ t : ℝ}
    (hη : 0 < η) (hη₁ : η < 1 / 2) (hT₁ : 1 ≤ T₁)
    (hW : 0 ≤ W) (ht : t₀ ≤ t) :
    ∃ n : ℕ, t₀ + (n : ℝ) * T₁ ≤ t ∧
      (1 - η / 4) ^ n * W ≤
        (W * Real.exp (η / 4)) * Real.exp (-(η / 4 / T₁) * (t - t₀)) := by
  have hT : 0 < T₁ := by linarith
  let n := ⌊(t - t₀) / T₁⌋₊
  have hx : 0 ≤ (t - t₀) / T₁ := div_nonneg (sub_nonneg.mpr ht) hT.le
  have hn : (n : ℝ) ≤ (t - t₀) / T₁ := Nat.floor_le hx
  have hn' : (t - t₀) / T₁ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨n, ?_, ?_⟩
  · have h := (le_div_iff₀ hT).mp hn
    linarith
  · have hρ : 0 ≤ 1 - η / 4 := by linarith
    have hstep : 1 - η / 4 ≤ Real.exp (-(η / 4)) := by
      linarith [Real.add_one_le_exp (-(η / 4))]
    have he : (1 - η / 4) ^ n ≤ Real.exp ((n : ℝ) * -(η / 4)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hρ hstep n
    have hexp : (n : ℝ) * -(η / 4) ≤
        η / 4 + -(η / 4 / T₁) * (t - t₀) := by
      have h := mul_le_mul_of_nonneg_left hn'.le (show 0 ≤ η / 4 by linarith)
      rw [show -(η / 4 / T₁) * (t - t₀) =
          -(η / 4 * ((t - t₀) / T₁)) by ring]
      nlinarith
    calc
      (1 - η / 4) ^ n * W ≤ Real.exp ((n : ℝ) * -(η / 4)) * W :=
        mul_le_mul_of_nonneg_right he hW
      _ ≤ Real.exp (η / 4 + -(η / 4 / T₁) * (t - t₀)) * W :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hW
      _ = _ := by rw [Real.exp_add]; ring

/-- **Lemma 3.1:** a solution is the sum of a function that decays as fast as we like in the velocity and of a part whose
norm tends to zero exponentially in time. -/
theorem tail_split (H : CitedInputs) {p q W T₁ : ℝ} (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) (hT₁ : 1 ≤ T₁) :
    ∃ γ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      LossBound T₁ (Real.log 8) t₀ T f → TailSplit p q C γ t₀ T f := by
  obtain ⟨η, E, hη, hη₁, hE, hgain⟩ := tail_gain_ae H hp hq hW
  let R := max 1 (E * T₁ / (η / 4))
  let B := W * R ^ (q - p)
  let C := max B (W * Real.exp (η / 4))
  let γ := η / 4 / T₁
  have hW₀ : 0 ≤ W := by linarith
  have hT₀ : 0 < T₁ := by linarith
  have hη₄ : 0 < η / 4 := by linarith
  have hγ : γ ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos hη₄ hT₀, (div_le_iff₀ hT₀).mpr ?_⟩
    linarith
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 < R := by linarith
  have hsmall : E * T₁ ≤ η / 4 * R := by
    have h : E * T₁ / (η / 4) ≤ R := le_max_right _ _
    rw [mul_comm (η / 4) R]
    exact (div_le_iff₀ hη₄).mp h
  have hB₁ : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le hW
      (Real.one_le_rpow hR (sub_nonneg.mpr hq))
  have hB : 0 ≤ B := by linarith
  have hBC : B ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hB₁.trans hBC
  have hC₀ : 0 ≤ C := by linarith
  have hCe : W * Real.exp (η / 4) ≤ C := le_max_right _ _
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro t₀ T f f₀ ht₀ hf hw hl
  have hiter := tail_window_induction hq hW hT₁ hB hR
    (show W * R ^ (q - p) ≤ B from le_rfl) hη hη₁ hE hsmall hf hw hl hgain
  apply tail_split_of_bound hC₀ hf.meas hf.nonneg
  intro t ht
  obtain ⟨n, hn, hne⟩ := tail_geometric_to_exp hη hη₁ hT₁ hW₀ ht.1
  have hA : (1 - η / 4) ^ n * W ≤ C * Real.exp (-γ * (t - t₀)) :=
    hne.trans (mul_le_mul_of_nonneg_right hCe (Real.exp_pos _).le)
  filter_upwards [hiter n t ⟨hn, ht.2⟩] with z hz
  exact hz.trans (tailWeight_mono hA hBC p q z.2)

end GasFollowsEuler
