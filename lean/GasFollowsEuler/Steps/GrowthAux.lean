-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GasInterval

public import GasFollowsEuler.Steps.Strip

public import GasFollowsEuler.Steps.Flux

public import BoltzmannRelaxation.Proofs.PartA_Main

public import BoltzmannRelaxation.Proofs.PartG

import Mathlib.Tactic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The common part of the proofs of the growth and of the contraction of the norm

The gas is split into a Gaussian and a packet: the part of the gas above the Gaussian for bounded velocities, and the fast
particles for large velocities. The packet has a small flux through almost every free path.
-/

namespace GasFollowsEuler.PacketAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

noncomputable def transport (r : ℝ) (z : Phase) : Phase :=
  (z.1 + r * z.2 0, z.2)

lemma transport_mp (r : ℝ) :
    MeasurePreserving (transport r) (volume : Measure Phase) volume := by
  have hm : Measurable (transport r) := by
    unfold transport
    fun_prop
  refine ⟨hm, ?_⟩
  change Measure.map (transport r) ((volume : Measure ℝ).prod (volume : Measure Vec3)) =
    (volume : Measure ℝ).prod (volume : Measure Vec3)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro v
  have h : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (r * v 0)
  change volume ((fun x : ℝ => x + r * v 0) ⁻¹' ((fun x : ℝ => (x, v)) ⁻¹' s)) =
    volume ((fun x : ℝ => (x, v)) ⁻¹' s)
  rw [← Measure.map_apply hmp.measurable h, hmp.map_eq]

lemma phase_bound_ae {p A : ℝ} {g : Phase → ℝ}
    (hA : 0 ≤ A) (hg : phaseNorm p g ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ A := by
  filter_upwards [ae_le_essSup (μ := volume)
    (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans hg)

lemma phase_slices {p A : ℝ} {g : Phase → ℝ}
    (hg : phaseNorm p g ≤ ENNReal.ofReal A) :
    ∀ᵐ x : ℝ ∂volume, weightedSupENNVel p (fun v => g (x, v)) ≤ ENNReal.ofReal A := by
  have h : ∀ᵐ z : Phase ∂volume,
      ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ ENNReal.ofReal A := by
    filter_upwards [ae_le_essSup (μ := volume)
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
    exact hz.trans hg
  change ∀ᵐ z : Phase ∂((volume : Measure ℝ).prod (volume : Measure Vec3)),
    ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ ENNReal.ofReal A at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact essSup_le_of_ae_le _ hx

lemma phase_bound_of_transport {p A r : ℝ} {g : Phase → ℝ}
    (h : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g (transport r z)| ≤ A) :
    phaseNorm p g ≤ ENNReal.ofReal A := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [(transport_mp (-r)).quasiMeasurePreserving.ae h] with z hz
  have he : transport r (transport (-r) z) = z := by
    simp [transport]
  rw [he] at hz
  exact ENNReal.ofReal_le_ofReal hz

lemma coord_le_ang (v : Vec3) : |v 0| ≤ ang v := by
  have h : |v 0| ≤ ‖v‖ := by
    nlinarith [norm_sq_vec3 v, sq_nonneg (v 1), sq_nonneg (v 2),
      norm_nonneg v, abs_nonneg (v 0), sq_abs (v 0)]
  exact h.trans (norm_le_ang v)

lemma coord_diff_le (v w : Vec3) : |w 0 - v 0| ≤ ang w + ang v := by
  have h : |w 0 - v 0| ≤ |w 0| + |v 0| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (w 0) (v 0)
  exact h.trans (add_le_add (coord_le_ang w) (coord_le_ang v))

noncomputable def packet (η R B L : ℝ) (v : Vec3)
    (g : Vec3 → ℝ) (w : Vec3) : ℝ :=
  if R ≤ ang v then
    if η * ang v ≤ ang w then max (g w) 0 else 0
  else max (g w - tailGauss B L w) 0

noncomputable def packetField (η R B L : ℝ) (f : ℝ → Phase → ℝ)
    (v : Vec3) (s : ℝ) (z : Phase) : ℝ :=
  packet η R B L v (fun w => f s (z.1, w)) z.2

noncomputable def packetFlux (η R B L : ℝ) (v : Vec3)
    (g : Vec3 → ℝ) : ℝ :=
  ∫ w : Vec3, |w 0 - v 0| * packet η R B L v g w

lemma packet_nonneg (η R B L : ℝ) (v : Vec3) (g : Vec3 → ℝ) (w : Vec3) :
    0 ≤ packet η R B L v g w := by
  unfold packet
  split_ifs <;> simp

lemma packet_le (η R B L : ℝ) (v : Vec3) {g : Vec3 → ℝ}
    (hg : ∀ w, 0 ≤ g w) (w : Vec3) :
    packet η R B L v g w ≤ g w := by
  have hG : 0 ≤ tailGauss B L w := by
    unfold tailGauss
    positivity
  unfold packet
  split_ifs
  · exact max_le le_rfl (hg w)
  · exact hg w
  · exact max_le (sub_le_self _ hG) (hg w)

lemma packetFlux_nonneg (η R B L : ℝ) (v : Vec3) (g : Vec3 → ℝ) :
    0 ≤ packetFlux η R B L v g := by
  exact integral_nonneg fun w =>
    mul_nonneg (abs_nonneg _) (packet_nonneg η R B L v g w)

lemma measurable_packetField {η R B L : ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun k : Vec3 × ℝ × Phase => packetField η R B L f k.1 k.2.1 k.2.2 := by
  have hf' : Measurable (fun k : Vec3 × ℝ × Phase => f k.2.1 k.2.2) :=
    hf.comp measurable_snd
  unfold packetField packet tailGauss ang angR
  apply Measurable.ite
  · apply measurableSet_le <;> fun_prop
  · apply Measurable.ite
    · apply measurableSet_le <;> fun_prop
    · exact hf'.max measurable_const
    · exact measurable_const
  · apply Measurable.max
    · apply hf'.sub
      fun_prop
    · exact measurable_const

lemma packet_parameters {η C d : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hd : 0 < d) :
    ∃ R ≥ (1 : ℝ), ∃ L ≥ C, ∀ (B : ℝ) (v w : Vec3) (g : Vec3 → ℝ),
      0 ≤ g w →
      (1 + |w 0 - v 0|) * packet η R B L v g w ≤
        (d / C) * (if R ≤ ang v then ang w ^ 2 * g w
          else (L + ‖w‖ ^ 2) * max (g w - tailGauss B L w) 0) := by
  let k := d / C
  have hC0 : 0 < C := by linarith
  have hk : 0 < k := div_pos hd hC0
  let R := max 1 (((2 + η⁻¹) / k) / η)
  have hR : 1 ≤ R := le_max_left _ _
  let M := max C ((2 + R) / k)
  have hMC : C ≤ M := le_max_left _ _
  have hM : 1 ≤ M := hC.trans hMC
  have hM0 : 0 < M := by linarith
  have hL : C ≤ M ^ 2 := by nlinarith
  refine ⟨R, hR, M ^ 2, hL, ?_⟩
  intro B v w g hg
  have hw := one_le_ang w
  have hv := one_le_ang v
  have hw0 := ang_pos w
  have hdiff := coord_diff_le v w
  change (1 + |w 0 - v 0|) * packet η R B (M ^ 2) v g w ≤
    k * (if R ≤ ang v then ang w ^ 2 * g w
      else (M ^ 2 + ‖w‖ ^ 2) * max (g w - tailGauss B (M ^ 2) w) 0)
  by_cases hlarge : R ≤ ang v
  · rw [ite_eq_left hlarge]
    unfold packet
    rw [ite_eq_left hlarge]
    by_cases ht : η * ang v ≤ ang w
    · rw [ite_eq_left ht, max_eq_left hg]
      have hR' : (2 + η⁻¹) / k / η ≤ ang v :=
        (le_max_right _ _).trans hlarge
      have hk' : 2 + η⁻¹ ≤ k * ang w := by
        have h₁ : (2 + η⁻¹) / k ≤ ang w := by
          have h₂ := (div_le_iff₀ hη).mp hR'
          linarith
        have h₂ := (div_le_iff₀ hk).mp h₁
        linarith
      have hvw : ang v ≤ η⁻¹ * ang w := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ hη).mpr (by linarith)
      have hcoef : 1 + |w 0 - v 0| ≤ k * ang w ^ 2 := by
        calc
          _ ≤ (2 + η⁻¹) * ang w := by nlinarith
          _ ≤ k * ang w * ang w := mul_le_mul_of_nonneg_right hk' hw0.le
          _ = _ := by ring
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hg
    · rw [ite_eq_right ht, mul_zero]
      exact mul_nonneg hk.le (mul_nonneg (sq_nonneg _) hg)
  · rw [ite_eq_right hlarge]
    unfold packet
    rw [ite_eq_right hlarge]
    have hvR : ang v < R := lt_of_not_ge hlarge
    have hkm : 2 + R ≤ k * M := by
      have h₁ : (2 + R) / k ≤ M := le_max_right _ _
      have h₂ := (div_le_iff₀ hk).mp h₁
      linarith
    have hmw : M * ang w ≤ M ^ 2 + ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (M - ang w), ang_sq w, sq_nonneg ‖w‖]
    have hcoef : 1 + |w 0 - v 0| ≤ k * (M ^ 2 + ‖w‖ ^ 2) := by
      calc
        _ ≤ (2 + R) * ang w := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hw)]
        _ ≤ k * M * ang w := mul_le_mul_of_nonneg_right hkm hw0.le
        _ = k * (M * ang w) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmw hk.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (le_max_right _ _)

noncomputable def spatialBox (a ℓ : ℝ) : Set Phase :=
  Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3)

lemma packet_moment {η R B L C d ℓ : ℝ} (hC : 1 ≤ C) (hd : 0 < d)
    (hparam : ∀ (B : ℝ) (v w : Vec3) (g : Vec3 → ℝ), 0 ≤ g w →
      (1 + |w 0 - v 0|) * packet η R B L v g w ≤
        (d / C) * (if R ≤ ang v then ang w ^ 2 * g w
          else (L + ‖w‖ ^ 2) * max (g w - tailGauss B L w) 0))
    {g : Phase → ℝ} (hg : ∀ z, 0 ≤ g z)
    (he : ∀ a, (∫⁻ z in spatialBox a ℓ, ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤
      ENNReal.ofReal C)
    (ht : (∫⁻ z : Phase, ENNReal.ofReal
      ((L + ‖z.2‖ ^ 2) * max (g z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C)
    (v : Vec3) (a : ℝ) :
    (∫⁻ z in spatialBox a ℓ, ENNReal.ofReal
      ((1 + |z.2 0 - v 0|) * packet η R B L v (fun w => g (z.1, w)) z.2)) ≤
      ENNReal.ofReal d := by
  have hC0 : 0 < C := by linarith
  have hk : 0 ≤ d / C := (div_pos hd hC0).le
  let W : Phase → ℝ := fun z =>
    if R ≤ ang v then ang z.2 ^ 2 * g z
    else (L + ‖z.2‖ ^ 2) * max (g z - tailGauss B L z.2) 0
  have hW : (∫⁻ z in spatialBox a ℓ, ENNReal.ofReal (W z)) ≤ ENNReal.ofReal C := by
    by_cases h : R ≤ ang v
    · simpa only [W, ite_eq_left h] using he a
    · simp only [W, ite_eq_right h]
      exact (setLIntegral_le_lintegral _ _).trans ht
  calc
    _ ≤ ∫⁻ z in spatialBox a ℓ, ENNReal.ofReal (d / C) * ENNReal.ofReal (W z) := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ENNReal.ofReal_mul hk]
      exact ENNReal.ofReal_le_ofReal
        (hparam B v z.2 (fun w => g (z.1, w)) (hg z))
    _ = ENNReal.ofReal (d / C) *
        ∫⁻ z in spatialBox a ℓ, ENNReal.ofReal (W z) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (d / C) * ENNReal.ofReal C :=
      mul_le_mul_right hW _
    _ = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_mul hk, div_mul_cancel₀ _ hC0.ne']

lemma small_imbalance_parameters {J D d : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ P : ℝ≥0∞, P ≤ ENNReal.ofReal δ →
      ENNReal.ofReal J * (ENNReal.ofReal (1 + D) * P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal d := by
  have hJ0 : 0 < J := by linarith
  have hD0 : 0 < 1 + D := by linarith
  let δ := (d / J) ^ 2 / (1 + D)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  refine ⟨δ, hδ, ?_⟩
  intro P hP
  calc
    _ ≤ ENNReal.ofReal J *
        (ENNReal.ofReal (1 + D) * ENNReal.ofReal δ) ^ (1 / 2 : ℝ) := by
      gcongr
    _ = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_mul hD0.le]
      have he : (1 + D) * δ = (d / J) ^ 2 := by
        unfold δ
        field_simp
      rw [he, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos hd hJ0).le,
        ← ENNReal.ofReal_mul hJ0.le, mul_div_cancel₀ _ hJ0.ne']

lemma first_moment_integrable {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : VelAdm p A g) :
    Integrable (fun w => ang w * g w) volume := by
  have hdec : Integrable (fun w : Vec3 => A * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (α := p - 1) (by linarith)).const_mul A
  have hm : Measurable (fun w : Vec3 => ang w * g w) := by
    have hgm := hg.meas
    unfold ang angR
    fun_prop
  apply hdec.mono' hm.aestronglyMeasurable
  filter_upwards [ae_le_essSup (μ := volume)
    (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g w|))] with w hw
  have hbound := (ENNReal.ofReal_le_ofReal_iff hA).mp (hw.trans hg.bound)
  have hw0 := ang_pos w
  rw [abs_of_nonneg (hg.nonneg w)] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0.le (hg.nonneg w))]
  calc
    _ = (ang w ^ p * g w) * ang w ^ (-(p - 1)) := by
      rw [mul_right_comm, ← Real.rpow_add hw0]
      rw [show p + -(p - 1) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hw0.le _)

lemma nu_nonneg_of_adm {p A : ℝ} {g : Vec3 → ℝ} (hg : VelAdm p A g) (v : Vec3) :
    0 ≤ nu g v := by
  exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg.nonneg w)

lemma nu_integrable_of_adm {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : VelAdm p A g) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) volume := by
  have hi := (first_moment_integrable hp hA hg).const_mul (2 * ang v)
  have hm : Measurable (fun w => ‖v - w‖ * g w) := by
    have hgm := hg.meas
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg.nonneg w)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (hg.nonneg w)

lemma flux_integrable_of_adm {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : VelAdm p A g) (v : Vec3) :
    Integrable (fun w => |w 0 - v 0| * g w) volume := by
  have hi := (first_moment_integrable hp hA hg).const_mul (1 + ang v)
  have hm : Measurable (fun w : Vec3 => |w 0 - v 0| * g w) := by
    have hgm := hg.meas
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg.nonneg w)),
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hg.nonneg w)
  nlinarith [coord_diff_le v w, one_le_ang w, ang_pos v]

lemma excess_adm {p A B L : ℝ} {g : Vec3 → ℝ} (hg : VelAdm p A g) :
    VelAdm p A (fun w => max (g w - tailGauss B L w) 0) := by
  refine ⟨?_, fun w => le_max_right _ _, ?_⟩
  · have hgm := hg.meas
    unfold tailGauss
    fun_prop
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (μ := volume)
      (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g w|))] with w hw
    refine le_trans ?_ (hw.trans hg.bound)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ang_pos w).le _)
    have hG : 0 ≤ tailGauss B L w := by unfold tailGauss; positivity
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hg.nonneg w)]
    exact max_le (sub_le_self _ hG) (hg.nonneg w)

def GainEstimate (p η Cp : ℝ) : Prop :=
  ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
    weightedSupENNVel p g < ⊤ → ∀ v : Vec3,
      ang v ^ p * Qplus g g v ≤ weightedNormVel p g *
        ((1 - η) * nu g v + Cp *
          ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * g w)

lemma gain_with_bound {p η Cp A : ℝ}
    (hη : η < 1 / 2) (hCp : 0 < Cp) (hZ : GainEstimate p η Cp)
    (hA : 0 ≤ A) {g : Vec3 → ℝ} (hg : VelAdm p A g) (v : Vec3) :
    ang v ^ p * Qplus g g v ≤ A *
      ((1 - η) * nu g v + Cp *
        ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * g w) := by
  have hf := hg.bound.trans_lt ENNReal.ofReal_lt_top
  have hn : weightedNormVel p g ≤ A := by
    unfold weightedNormVel
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg.bound).trans_eq
      (ENNReal.toReal_ofReal hA)
  refine (hZ g hg.meas hg.nonneg hf v).trans ?_
  apply mul_le_mul_of_nonneg_right hn
  apply add_nonneg
  · exact mul_nonneg (by linarith) (nu_nonneg_of_adm hg v)
  · exact mul_nonneg hCp.le
      (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hg.nonneg w))

lemma gain_large {p η Cp A R B L : ℝ}
    (hη : η < 1 / 2) (hCp : 0 < Cp) (hZ : GainEstimate p η Cp)
    (hA : 0 ≤ A) {g : Vec3 → ℝ} (hg : VelAdm p A g)
    (v : Vec3) (hv : R ≤ ang v) :
    ang v ^ p * Qplus g g v ≤
      A * ((1 - η) * nu g v + Cp * packetFlux η R B L v g) := by
  have hs : MeasurableSet {w : Vec3 | η * ang v ≤ ang w} := by
    apply measurableSet_le
    · exact measurable_const
    · unfold ang angR
      fun_prop
  have he : packetFlux η R B L v g =
      ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * g w := by
    unfold packetFlux
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : η * ang v ≤ ang w
    · simp [packet, hv, hw, Set.indicator, max_eq_left (hg.nonneg w)]
    · simp [packet, hv, hw, Set.indicator]
  rw [he]
  exact gain_with_bound hη hCp hZ hA hg v

lemma gain_excess {p η Cp A R B L : ℝ}
    (hp : 6 < p) (hη : η < 1 / 2) (hCp : 0 < Cp) (hZ : GainEstimate p η Cp)
    (hA : 0 ≤ A) {g : Vec3 → ℝ} (hg : VelAdm p A g)
    (v : Vec3) (hv : ¬ R ≤ ang v) :
    let F := fun w => max (g w - tailGauss B L w) 0
    ang v ^ p * Qplus F F v ≤
      A * ((1 - η) * nu g v + Cp * packetFlux η R B L v g) := by
  let F := fun w => max (g w - tailGauss B L w) 0
  have hF : VelAdm p A F := excess_adm hg
  have hFg : ∀ w, F w ≤ g w := by
    intro w
    have ht : 0 ≤ tailGauss B L w := by unfold tailGauss; positivity
    exact max_le (sub_le_self _ ht) (hg.nonneg w)
  have hnu : nu F v ≤ nu g v := by
    apply integral_mono (nu_integrable_of_adm hp hA hF v)
      (nu_integrable_of_adm hp hA hg v)
    intro w
    exact mul_le_mul_of_nonneg_left (hFg w) (norm_nonneg _)
  have hflux :
      (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤
        packetFlux η R B L v g := by
    have he : packetFlux η R B L v g = ∫ w : Vec3, |w 0 - v 0| * F w := by
      simp only [packetFlux, packet, ite_eq_right hv, F]
    rw [he]
    exact setIntegral_le_integral (flux_integrable_of_adm hp hA hF v)
      (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF.nonneg w))
  refine (gain_with_bound hη hCp hZ hA hF v).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hnu (by linarith))
      (mul_le_mul_of_nonneg_left hflux hCp.le)) hA

lemma tailGauss_eq {B : ℝ} (hB : 1 ≤ B) (L : ℝ) :
    tailGauss B L = sqrtMaxw ((4 * Real.pi * B) ^ (3 / 2 : ℝ)) (2 * B) L := by
  have hpi := Real.pi_pos
  have h0 : 0 < 4 * Real.pi * B := by positivity
  ext v
  rw [sqrtMaxw_eq_const_exp (Real.rpow_pos_of_pos h0 _) (by linarith) v]
  have h1 : (4 * Real.pi * B) ^ (3 / 2 : ℝ) * (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) = 1 := by
    rw [show 2 * Real.pi * (2 * B) = 4 * Real.pi * B by ring, ← Real.rpow_add h0]
    norm_num
  rw [h1, Real.sqrt_one, mul_one, tailGauss]
  congr 2
  rw [show 4 * (2 * B) = 8 * B by ring, neg_div]

lemma singular_split {p A θ : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hθ : 0 < θ) {F : Vec3 → ℝ} (hF : VelAdm p A F)
    (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (F w) / ENNReal.ofReal ‖v - w‖) ≤
      ENNReal.ofReal (A * (6 * Real.pi * θ) + (θ ^ 2)⁻¹ * ∫ w : Vec3, |w 0 - v 0| * F w) := by
  have hS : MeasurableSet {w : Vec3 | |w 0 - v 0| < θ} := by
    apply measurableSet_lt <;> fun_prop
  have hfi := flux_integrable_of_adm hp hA hF v
  have hI : 0 ≤ ∫ w : Vec3, |w 0 - v 0| * F w :=
    integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF.nonneg w)
  have hθ2 : 0 < (θ ^ 2)⁻¹ := by positivity
  rw [← lintegral_add_compl _ hS, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
          ENNReal.ofReal A * (ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖) := by
        apply setLIntegral_mono_ae' hS
        filter_upwards [ae_le_essSup (μ := volume)
          (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |F w|))] with w hw _
        have h1 := (ENNReal.ofReal_le_ofReal_iff hA).mp (hw.trans hF.bound)
        rw [abs_of_nonneg (hF.nonneg w)] at h1
        rw [← mul_div_assoc, ← ENNReal.ofReal_mul hA]
        gcongr
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p),
          mul_comm]
        exact h1
      _ = ENNReal.ofReal A * ∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ},
          ENNReal.ofReal (ang w ^ (-p)) / ENNReal.ofReal ‖v - w‖ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (6 * Real.pi * θ) := by
        gcongr
        exact inv_norm_slab_bound hp hθ v
      _ = _ := (ENNReal.ofReal_mul hA).symm
  · calc
      _ ≤ ∫⁻ w in {w : Vec3 | |w 0 - v 0| < θ}ᶜ,
          ENNReal.ofReal ((θ ^ 2)⁻¹ * (|w 0 - v 0| * F w)) := by
        apply setLIntegral_mono' hS.compl
        intro w hw
        have hd : θ ≤ |w 0 - v 0| := not_lt.mp hw
        have hn : |w 0 - v 0| ≤ ‖v - w‖ := by
          have h1 := PiLp.norm_apply_le (v - w) 0
          simpa [Real.norm_eq_abs, abs_sub_comm] using h1
        have hn0 : 0 < ‖v - w‖ := by linarith
        rw [← ENNReal.ofReal_div_of_pos hn0]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hn0]
        have h2 : 1 ≤ (θ ^ 2)⁻¹ * (|w 0 - v 0| * ‖v - w‖) := by
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          nlinarith
        have h3 := mul_le_mul_of_nonneg_right h2 (hF.nonneg w)
        nlinarith
      _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal ((θ ^ 2)⁻¹ * (|w 0 - v 0| * F w)) := setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
          (Eventually.of_forall fun w => mul_nonneg hθ2.le (mul_nonneg (abs_nonneg _) (hF.nonneg w)))]

lemma mixed_gain_estimate (hCarl : ZhuCarlemanZ5)
    {p B R L ε : ℝ} (hp : 6 < p) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (_hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∀ A ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p A g →
      ∀ᵐ v : Vec3 ∂volume, ang v < R →
        let F := fun w => max (g w - tailGauss B L w) 0
        ang v ^ p * Qplus g g v ≤ ang v ^ p * Qplus F F v +
          ε * A + K * (1 + ∫ w : Vec3, |w 0 - v 0| * F w) := by
  have hpi := Real.pi_pos
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < (4 * Real.pi * B) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hT0 : 0 < 2 * B := by linarith
  obtain ⟨hGG, hGb, hGi⟩ := sqrtMaxw_Qplus_and_bound (lam := L) hp hm0 hT0
  rw [← tailGauss_eq hB L] at hGG hGb hGi
  have hG0 : ∀ w, 0 ≤ tailGauss B L w := fun w => by unfold tailGauss; positivity
  have hGm : Measurable (tailGauss B L) := by unfold tailGauss; fun_prop
  obtain ⟨c, hc, hcarl⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Vec3 → ℝ, Measurable F → (∀ w, 0 ≤ F w) → ∀ v : Vec3,
      QplusENN F (tailGauss B L) v ≤
        ENNReal.ofReal c * ∫⁻ w : Vec3, ENNReal.ofReal (F w) / ENNReal.ofReal ‖v - w‖ := by
    refine ⟨4 * (2 * B) * Real.exp L *
      Real.sqrt ((4 * Real.pi * B) ^ (3 / 2 : ℝ) * (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2)),
      by positivity, fun F hFm hF0 v => ?_⟩
    rw [tailGauss_eq hB L]
    exact carleman_FG_bound (lam := L) hCarl hm0 hT0 hFm hF0 v
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos (by linarith) p
  let I := ∫ w : Vec3, ang w * tailGauss B L w
  have hI : 0 ≤ I := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hG0 w)
  let θ := ε / (2 * R ^ p * c * (6 * Real.pi) + 1)
  have hθd : 0 < 2 * R ^ p * c * (6 * Real.pi) + 1 := by positivity
  have hθ : 0 < θ := div_pos hε hθd
  have hθε : 2 * R ^ p * c * (6 * Real.pi) * θ ≤ ε := by
    have h1 : (2 * R ^ p * c * (6 * Real.pi) + 1) * θ = ε := by
      simp only [θ]; field_simp
    linarith
  let K := 1 + R ^ p * (Real.exp L * (2 * R * I)) + 2 * R ^ p * c * (θ ^ 2)⁻¹
  have hK1 : 0 ≤ R ^ p * (Real.exp L * (2 * R * I)) := by positivity
  have hK2 : 0 ≤ 2 * R ^ p * c * (θ ^ 2)⁻¹ := by positivity
  refine ⟨K, by simp only [K]; linarith, ?_⟩
  intro A hA g hg
  have hF : VelAdm p A (fun w => max (g w - tailGauss B L w) 0) := excess_adm hg
  have hsplit := Qplus_le_split_ae hp hg.meas hGm hF.meas hg.nonneg hG0 hF.nonneg
    (fun v => by linarith [le_max_left (g v - tailGauss B L v) 0])
    (hg.bound.trans_lt ENNReal.ofReal_lt_top) hGb (hF.bound.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [hsplit] with v hv hvR
  intro F
  have hv1 := one_le_ang v
  have hvp0 : 0 ≤ ang v ^ p := Real.rpow_nonneg (ang_pos v).le p
  have hvp : ang v ^ p ≤ R ^ p := Real.rpow_le_rpow (ang_pos v).le hvR.le (by linarith)
  let Φ := ∫ w : Vec3, |w 0 - v 0| * F w
  have hΦ : 0 ≤ Φ := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF.nonneg w)
  have hgg : Qplus (tailGauss B L) (tailGauss B L) v ≤ Real.exp L * (2 * R * I) := by
    rw [hGG v]
    have h1 : tailGauss B L v ≤ Real.exp L := by
      unfold tailGauss
      exact mul_le_of_le_one_right (Real.exp_pos L).le (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ ‖v‖ ^ 2 / (8 * B) := by positivity
        linarith))
    have h2 : nu (tailGauss B L) v ≤ 2 * R * I := by
      have h3 : nu (tailGauss B L) v ≤ 2 * ang v * I := by
        unfold nu
        simp only [I]
        rw [← integral_const_mul]
        have hm : Measurable (fun w => ‖v - w‖ * tailGauss B L w) := by fun_prop
        have hi : Integrable (fun w => ‖v - w‖ * tailGauss B L w) := by
          apply (hGi.const_mul (2 * ang v)).mono' hm.aestronglyMeasurable
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hG0 w)), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (hG0 w)
        apply integral_mono hi (hGi.const_mul (2 * ang v))
        intro w
        dsimp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (hG0 w)
      nlinarith
    exact mul_le_mul h1 h2 (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hG0 w)) (Real.exp_pos L).le
  have hfg : (QplusENN F (tailGauss B L) v).toReal ≤ c * (A * (6 * Real.pi * θ) + (θ ^ 2)⁻¹ * Φ) := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [ENNReal.ofReal_mul hc]
    exact (hcarl F hF.meas hF.nonneg v).trans (mul_le_mul_right (singular_split hp hA hθ hF v) _)
  have hsum : Qplus g g v ≤ Real.exp L * (2 * R * I) + 2 * (c * (A * (6 * Real.pi * θ) + (θ ^ 2)⁻¹ * Φ)) +
      Qplus F F v := by linarith
  have hrest : 0 ≤ Real.exp L * (2 * R * I) + 2 * (c * (A * (6 * Real.pi * θ) + (θ ^ 2)⁻¹ * Φ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum hvp0
  have h2 := mul_le_mul_of_nonneg_right hvp hrest
  have h3 := mul_le_mul_of_nonneg_right hθε hA
  have h4 : 0 ≤ R ^ p * (Real.exp L * (2 * R * I)) * Φ := by positivity
  change _ ≤ _ + ε * A + K * (1 + Φ)
  simp only [K]
  nlinarith

lemma gain_packet_estimate (hCarl : ZhuCarlemanZ5)
    {p η Cp B R L ε : ℝ} (hp : 6 < p) (hη : η < 1 / 2)
    (hCp : 0 < Cp) (hZ : GainEstimate p η Cp)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∀ A ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p A g →
      ∀ᵐ v : Vec3 ∂volume,
        ang v ^ p * Qplus g g v ≤
          (1 - η) * A * nu g v +
            ((A * Cp + K) * packetFlux η R B L v g + (ε * A + K)) := by
  obtain ⟨K, hK, hmix⟩ := mixed_gain_estimate (L := L) hCarl hp hB hR hL hε
  refine ⟨K, hK, ?_⟩
  intro A hA g hg
  filter_upwards [hmix A hA g hg] with v hv
  have hK0 : 0 ≤ K := by linarith
  have hfl := packetFlux_nonneg η R B L v g
  by_cases hlarge : R ≤ ang v
  · have h := gain_large (R := R) (B := B) (L := L) hη hCp hZ hA hg v hlarge
    nlinarith [mul_nonneg hK0 hfl, mul_nonneg hε.le hA]
  · let F := fun w => max (g w - tailGauss B L w) 0
    have he : (∫ w : Vec3, |w 0 - v 0| * F w) = packetFlux η R B L v g := by
      simp only [packetFlux, packet, ite_eq_right hlarge, F]
    have h₁ : ang v ^ p * Qplus g g v ≤ ang v ^ p * Qplus F F v +
        ε * A + K * (1 + ∫ w : Vec3, |w 0 - v 0| * F w) :=
      hv (lt_of_not_ge hlarge)
    rw [he] at h₁
    have h₂ : ang v ^ p * Qplus F F v ≤
        A * ((1 - η) * nu g v + Cp * packetFlux η R B L v g) :=
      gain_excess hp hη hCp hZ hA hg v hlarge
    linarith

lemma gain_measurable {X : Type*} [MeasurableSpace X]
    {v : X → Vec3} {g : X → Vec3 → ℝ}
    (hv : Measurable v) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x => Qplus (g x) (g x) (v x)) ∧
      Measurable (fun x => nu (g x) (v x)) := by
  constructor
  · unfold Qplus
    refine (StronglyMeasurable.integral_prod_right' (f := fun z : X × Vec3 => ∫ σ : Sphere2,
      ‖v z.1 - z.2‖ * (g z.1 (vPost (v z.1) z.2 σ.1) * g z.1 (wPost (v z.1) z.2 σ.1)) ∂sphereProb)
      (StronglyMeasurable.integral_prod_right' (f := fun k : (X × Vec3) × Sphere2 =>
      ‖v k.1.1 - k.1.2‖ * (g k.1.1 (vPost (v k.1.1) k.1.2 k.2.1) * g k.1.1 (wPost (v k.1.1) k.1.2 k.2.1)))
      (Measurable.stronglyMeasurable ?_))).measurable
    apply Measurable.mul
    · fun_prop
    · apply Measurable.mul
      · exact hg.comp (measurable_fst.fst.prodMk (by
          unfold vPost; fun_prop : Measurable fun k : (X × Vec3) × Sphere2 => vPost (v k.1.1) k.1.2 k.2.1))
      · exact hg.comp (measurable_fst.fst.prodMk (by
          unfold wPost; fun_prop : Measurable fun k : (X × Vec3) × Sphere2 => wPost (v k.1.1) k.1.2 k.2.1))
  · unfold nu
    refine (StronglyMeasurable.integral_prod_right' (f := fun z : X × Vec3 =>
      ‖v z.1 - z.2‖ * g z.1 z.2) (Measurable.stronglyMeasurable ?_)).measurable
    exact (by fun_prop : Measurable (fun z : X × Vec3 => ‖v z.1 - z.2‖)).mul hg

lemma prodAssoc_symm_coll_mp :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3,
      ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) =
        (Prod.mk v ⁻¹' s) ×ˢ u := by ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

lemma lintegral_abs_Q_slice_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|)
        ∂sphereProb := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hg_meas hg_meas measurable_const hg_nn hg_nn hg_bd hg_bd (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 =>
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1)))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (g v * g ws.1))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  refine lintegral_mono_ae ?_
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus g g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : g v * nu g v =
      ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have habs_le : |Q g v| ≤
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [hQ_eq]
    calc |∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
            ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ ws : Vec3 × Sphere2,
            |‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)|
            ∂((volume : Measure Vec3).prod sphereProb) := abs_integral_le_integral_abs
      _ = ∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
            ∂((volume : Measure Vec3).prod sphereProb) := by
          congr 1; ext ws; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h_abs_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
      ((volume : Measure Vec3).prod sphereProb) :=
    hdiff_int.abs.congr (Eventually.of_forall fun ws => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)])
  have h_ofReal : ENNReal.ofReal |Q g v| ≤
      ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ *
          |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int
      (Eventually.of_forall fun ws => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hvp_meas : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) :=
    (by unfold vPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1).measurable
  have hwp_meas : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) :=
    (by unfold wPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1).measurable
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ *
        |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).norm).mul
        (continuous_abs.measurable.comp
          (((hg_meas.comp hvp_meas).mul (hg_meas.comp hwp_meas)).sub
            (measurable_const.mul (hg_meas.comp measurable_fst)))))
  rw [MeasureTheory.lintegral_prod _ hmeas_ws.aemeasurable] at h_ofReal
  exact h_ofReal

lemma measurable_Q_phase {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × Phase => Q (fun w => f q.1 (q.2.1, w)) q.2.2) := by
  have hv : Measurable (fun q : ℝ × Phase => q.2.2) := by fun_prop
  have hg : Measurable (Function.uncurry fun (q : ℝ × Phase) (w : Vec3) => f q.1 (q.2.1, w)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  obtain ⟨h1, h2⟩ := gain_measurable hv hg
  exact h1.sub (hf.mul h2)

/-- The integral of `|Q|` over a slab at a time. -/
lemma slab_Q_le {p W s : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ z, 0 ≤ f s z) (hfb : phaseNorm p (f s) ≤ ENNReal.ofReal W) (D : Set ℝ) :
    (∫⁻ z in D ×ˢ (univ : Set Vec3), ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2|) ≤
      ∫⁻ x in D, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |f s (x, vPost v w σ.1) * f s (x, wPost v w σ.1) - f s (x, v) * f s (x, w)|)
          ∂sphereProb := by
  have hQm : Measurable (fun z : Phase => ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2|) :=
    (continuous_abs.measurable.comp
      ((measurable_Q_phase hfm).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.lintegral_prod _ hQm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (phase_slices hfb)] with x hx
  exact lintegral_abs_Q_slice_le hp hW
    (hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (fun u => hf0 _) hx

lemma slab_Q_bound {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ (f : ℝ → Phase → ℝ) (s : ℝ), Measurable (Function.uncurry f) →
      (∀ z, 0 ≤ f s z) → phaseNorm p (f s) ≤ ENNReal.ofReal W → ∀ D : Set ℝ,
        (∫⁻ z in D ×ˢ (univ : Set Vec3), ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2|) ≤ c * volume D := by
  have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  refine ⟨4 * (ENNReal.ofReal (2 * 1 * W * W) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp)
  intro f s hfm hf0 hfb D
  have hQm : Measurable (fun z : Phase => ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2|) :=
    (continuous_abs.measurable.comp
      ((measurable_Q_phase hfm).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.lintegral_prod _ hQm.aemeasurable, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (phase_slices hfb)] with x hx
  have hm : Measurable (fun w => f s (x, w)) :=
    hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine le_trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
    (lintegral_ang_sq_Q_majorant_le hp hW hm hm (fun u => hf0 _) (fun u => hf0 _) hx hx)
  have h1 : 0 ≤ Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v :=
    integral_nonneg fun w => integral_nonneg fun σ => mul_nonneg (norm_nonneg _) (mul_nonneg (hf0 _) (hf0 _))
  have h2 : 0 ≤ f s (x, v) * nu (fun w => f s (x, w)) v :=
    mul_nonneg (hf0 _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hf0 _))
  have h3 : |Q (fun w => f s (x, w)) v| ≤ Qplus (fun w => f s (x, w)) (fun w => f s (x, w)) v +
      f s (x, v) * nu (fun w => f s (x, w)) v := by
    unfold Q
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
  nlinarith

/-- The factor in front of `Q` in the equation for the packet. -/
noncomputable def packetCoeff (η R B L : ℝ) (v : Vec3) (y : ℝ) (w : Vec3) : ℝ :=
  if R ≤ ang v then (if η * ang v ≤ ang w then 1 else 0) else posPartDeriv (tailGauss B L w) y

lemma packetCoeff_abs (η R B L : ℝ) (v : Vec3) (y : ℝ) (w : Vec3) : |packetCoeff η R B L v y w| ≤ 1 := by
  unfold packetCoeff
  split_ifs
  · norm_num
  · norm_num
  · exact abs_posPartDeriv_le_one _ _

lemma packetCoeff_measurable {X : Type*} [MeasurableSpace X] {η R B L : ℝ} {v w : X → Vec3} {y : X → ℝ}
    (hv : Measurable v) (hw : Measurable w) (hy : Measurable y) :
    Measurable (fun x => packetCoeff η R B L (v x) (y x) (w x)) := by
  have hG : Measurable (fun x => tailGauss B L (w x)) := by unfold tailGauss; fun_prop
  unfold packetCoeff posPartDeriv
  refine Measurable.ite ?_ (Measurable.ite ?_ measurable_const measurable_const)
    (Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const))
  · exact measurableSet_le measurable_const (measurable_ang.comp hv)
  · exact measurableSet_le (measurable_const.mul (measurable_ang.comp hv)) (measurable_ang.comp hw)
  · exact measurableSet_lt hG hy
  · exact measurableSet_eq_fun hy hG

lemma packet_source {p t₀ T η R B L ℓ : ℝ} (hp : 6 < p)
    (hT : t₀ ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∃ q : Vec3 → ℝ → Phase → ℝ,
      Measurable (fun k : Vec3 × ℝ × Phase => q k.1 k.2.1 k.2.2) ∧
      (∀ v a, (∫⁻ t in Icc t₀ T,
        ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |q v t z|) < ⊤) ∧
      (∀ v, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
        IntervalIntegrable (fun s => q v s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
        packetField η R B L f v t (z.1 + (t - t₀) * z.2 0, z.2) =
          packetField η R B L f v t₀ z +
            ∫ s in t₀..t, q v s (z.1 + (s - t₀) * z.2 0, z.2)) ∧
      ∀ v s t a b, t₀ ≤ s → s ≤ t → t ≤ T →
        (∫⁻ r in Icc s t, ∫⁻ z in spatialBox (a + b * (r - t₀)) ℓ,
          ENNReal.ofReal |q v r z|) ≤ stripImbalance ℓ t₀ f s t a b := by
  obtain ⟨W₀, hW₀⟩ := hf.bounded T ⟨hT, le_rfl⟩
  have hW : ∀ s ∈ Icc t₀ T, phaseNorm p (f s) ≤ ENNReal.ofReal (max W₀ 0) := fun s hs =>
    (hW₀ s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hW0 : 0 ≤ max W₀ 0 := le_max_right _ _
  let q : Vec3 → ℝ → Phase → ℝ := fun v s z =>
    packetCoeff η R B L v (f s z) z.2 * Q (fun w => f s (z.1, w)) z.2
  have hqle : ∀ v s z, ENNReal.ofReal |q v s z| ≤ ENNReal.ofReal |Q (fun w => f s (z.1, w)) z.2| := by
    intro v s z
    apply ENNReal.ofReal_le_ofReal
    simp only [q]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (packetCoeff_abs _ _ _ _ _ _ _)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable (fun k : Vec3 × ℝ × Phase => f k.2.1 k.2.2) := hf.meas.comp measurable_snd
    have h2 : Measurable (fun k : Vec3 × ℝ × Phase => Q (fun w => f k.2.1 (k.2.2.1, w)) k.2.2.2) :=
      (measurable_Q_phase hf.meas).comp measurable_snd
    exact (packetCoeff_measurable measurable_fst (by fun_prop) h1).mul h2
  · intro v a
    obtain ⟨c, hc, hcb⟩ := slab_Q_bound (W := max W₀ 0) hp hW0
    calc
      _ ≤ ∫⁻ _t in Icc t₀ T, c * volume (Icc a (a + 1)) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro s hs
        exact (lintegral_mono fun z => hqle v s z).trans (hcb f s hf.meas (hf.nonneg s hs) (hW s hs) _)
      _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc measure_Icc_lt_top) measure_Icc_lt_top
  · intro v
    filter_upwards [hf.mild] with z hz t ht
    let y : ℝ → ℝ := fun s => f s (z.1 + (s - t₀) * z.2 0, z.2)
    let S : ℝ → ℝ := fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2
    have hz0 : ((z.1 + (t₀ - t₀) * z.2 0, z.2) : Phase) = z := by simp
    have hy : ∀ s ∈ Icc t₀ T, IntervalIntegrable S volume t₀ s ∧ y s = y t₀ + ∫ r in t₀..s, S r := by
      intro s hs
      refine ⟨(hz s hs).1, ?_⟩
      have h1 := (hz s hs).2
      simp only [inv_one, one_mul] at h1
      simp only [y]
      rw [h1, hz0]
    have hyn : ∀ s ∈ Icc t₀ T, 0 ≤ y s := fun s hs => hf.nonneg s hs _
    have ht₀ : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT⟩
    have hstart : packetField η R B L f v t₀ z = packet η R B L v (fun w => f t₀ (z.1 + (t₀ - t₀) * z.2 0, w)) z.2 := by
      simp [packetField]
    rw [hstart]
    change IntervalIntegrable (fun s => packetCoeff η R B L v (y s) z.2 * S s) volume t₀ t ∧
      packet η R B L v (fun w => f t (z.1 + (t - t₀) * z.2 0, w)) z.2 =
        packet η R B L v (fun w => f t₀ (z.1 + (t₀ - t₀) * z.2 0, w)) z.2 +
          ∫ s in t₀..t, packetCoeff η R B L v (y s) z.2 * S s
    by_cases hv : R ≤ ang v
    · by_cases hw : η * ang v ≤ ang z.2
      · simp only [packetCoeff, packet, ite_eq_left hv, ite_eq_left hw, one_mul]
        refine ⟨(hy t ht).1, ?_⟩
        have h1 := (hy t ht).2
        rw [max_eq_left (hyn t ht), max_eq_left (hyn t₀ ht₀)]
        exact h1
      · simp only [packetCoeff, packet, ite_eq_left hv, ite_eq_right hw, zero_mul]
        simp
    · simp only [packetCoeff, packet, ite_eq_right hv]
      obtain ⟨h1, h2⟩ := ac_pos_part_sub_eq_integral ht.1 (tailGauss B L z.2) (hy t ht).1
        (fun s hs => (hy s ⟨hs.1, hs.2.trans ht.2⟩).2)
      refine ⟨h1, ?_⟩
      rw [← h2]
      simp only [y]
      ring
  · intro v s t a b hs hst ht
    unfold stripImbalance spatialBox
    apply setLIntegral_mono' measurableSet_Icc
    intro r hr
    have hr' : r ∈ Icc t₀ T := ⟨hs.trans hr.1, hr.2.trans ht⟩
    exact (lintegral_mono fun z => hqle v r z).trans
      (slab_Q_le hp hW0 hf.meas (hf.nonneg r hr') (hW r hr') _)

lemma packet_energy {η R B L ℓ C : ℝ} (hℓ : 1 ≤ ℓ)
    {g : Phase → ℝ} (hg : ∀ z, 0 ≤ g z)
    (he : ∀ a, (∫⁻ z in spatialBox a ℓ, ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤
       ENNReal.ofReal C) (v : Vec3) (a : ℝ) :
    (∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 * packet η R B L v (fun w => g (z.1, w)) z.2)) ≤
      ENNReal.ofReal C := by
  have hsub : Icc a (a + 1) ×ˢ (univ : Set Vec3) ⊆ spatialBox a ℓ := by
    intro z hz
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  refine le_trans ?_ (he a)
  refine le_trans (lintegral_mono_set hsub) ?_
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hw := one_le_ang z.2
  have h₁ := packet_le η R B L v (g := fun w => g (z.1, w)) (fun w => hg _) z.2
  exact mul_le_mul (by nlinarith : ang z.2 ≤ ang z.2 ^ 2) h₁
    (packet_nonneg _ _ _ _ _ _ _) (sq_nonneg _)

lemma flux_arithmetic {d D ℓ : ℝ} (hd : 0 < d) (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ)
    {M U V : ℝ≥0∞}
    (hM : M ≤ ENNReal.ofReal d * ENNReal.ofReal D)
    (hU : U ≤ ENNReal.ofReal d) (hV : V ≤ ENNReal.ofReal d) :
    ENNReal.ofReal (1 / (2 * ℓ)) * M + (2 * U + V) ≤
      ENNReal.ofReal ((D + 3) * d) := by
  have hcoef : ENNReal.ofReal (1 / (2 * ℓ)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by linarith : 0 < 2 * ℓ)).mpr
    linarith
  calc
    _ ≤ 1 * (ENNReal.ofReal d * ENNReal.ofReal D) +
        (2 * ENNReal.ofReal d + ENNReal.ofReal d) := by
      gcongr
    _ = ENNReal.ofReal ((D + 3) * d) := by
      rw [one_mul, ← ENNReal.ofReal_mul hd.le]
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) hd.le,
        ← ENNReal.ofReal_add (mul_nonneg hd.le (by linarith)) (by positivity)]
      congr 1
      ring

lemma packet_flux_bound {p η R B L ℓ C d D t₀ T a b : ℝ}
    (hp : 6 < p) (hℓ : 1 ≤ ℓ) (hC : 1 ≤ C) (hd : 0 < d) (hD : 1 ≤ D)
    (hparam : ∀ (B : ℝ) (v w : Vec3) (g : Vec3 → ℝ), 0 ≤ g w →
      (1 + |w 0 - v 0|) * packet η R B L v g w ≤
        (d / C) * (if R ≤ ang v then ang w ^ 2 * g w
          else (L + ‖w‖ ^ 2) * max (g w - tailGauss B L w) 0))
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hT : t₀ ≤ T) (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hlen : b - a ≤ D)
    (he : ∀ s ∈ Icc t₀ T, ∀ x,
      (∫⁻ z in spatialBox x ℓ, ENNReal.ofReal (ang z.2 ^ 2 * f s z)) ≤
        ENNReal.ofReal C)
    (ht : ∀ s ∈ Icc t₀ T, (∫⁻ z : Phase, ENNReal.ofReal
      ((L + ‖z.2‖ ^ 2) * max (f s z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C)
    (himb : ∀ x u, stripImbalance ℓ t₀ f a b x u ≤ ENNReal.ofReal d) :
    ∀ᵐ z : Phase ∂volume,
      (∫⁻ s in Icc a b, ENNReal.ofReal
        (packetFlux η R B L z.2 (fun w => f s (z.1 + (s - t₀) * z.2 0, w)))) ≤
        ENNReal.ofReal ((D + 3) * d) := by
  obtain ⟨q, hqm, hqi, hqmild, hqstrip⟩ :=
    packet_source (η := η) (R := R) (B := B) (L := L) (ℓ := ℓ) hp hT hf
  let F := packetField η R B L f
  have hFm : Measurable (fun k : Vec3 × ℝ × Phase => F k.1 k.2.1 k.2.2) :=
    measurable_packetField hf.meas
  have hF0 : ∀ v s z, 0 ≤ F v s z :=
    fun v s z => packet_nonneg _ _ _ _ _ _ _
  have hFA : ∀ v, ∀ s ∈ Icc t₀ T, ∀ x,
      (∫⁻ z in Icc x (x + 1) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (ang z.2 * F v s z)) ≤ ENNReal.ofReal C :=
    fun v s hs x => packet_energy hℓ (hf.nonneg s hs) (he s hs) v x
  have hflux := flux_along_free_paths hT hℓ (F := F) (q := q) (A := fun _ => C)
    hFm hqm hF0 hFA hqi hqmild
  filter_upwards [hflux] with z hz
  let x : ℝ → ℝ := fun s => z.1 + z.2 0 * (s - t₀)
  have hmoment (s : ℝ) (hs : s ∈ Icc a b) :
      (∫⁻ y in spatialBox (x s) ℓ,
        ENNReal.ofReal ((1 + |y.2 0 - z.2 0|) * F z.2 s y)) ≤ ENNReal.ofReal d := by
    have hs' : s ∈ Icc t₀ T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    exact packet_moment hC hd hparam (hf.nonneg s hs') (he s hs') (ht s hs') z.2 (x s)
  have hmass :
      (⨆ s ∈ Icc a b, ∫⁻ y in spatialBox (x s) ℓ, ENNReal.ofReal (F z.2 s y)) ≤
        ENNReal.ofReal d := by
    refine iSup_le fun s => iSup_le fun hs => le_trans ?_ (hmoment s hs)
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (hF0 _ _ _) (by linarith [abs_nonneg (y.2 0 - z.2 0)])
  have hmean :
      (∫⁻ s in Icc a b, ∫⁻ y in spatialBox (x s) ℓ,
        ENNReal.ofReal (|y.2 0 - z.2 0| * F z.2 s y)) ≤
        ENNReal.ofReal d * ENNReal.ofReal D := by
    calc
      _ ≤ ∫⁻ _s in Icc a b, ENNReal.ofReal d := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        refine le_trans ?_ (hmoment s hs)
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (by linarith) (hF0 _ _ _)
      _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hlen) _
  have hsource :
      (∫⁻ s in Icc a b, ∫⁻ y in spatialBox (x s) ℓ,
        ENNReal.ofReal |q z.2 s y|) ≤ ENNReal.ofReal d :=
    (hqstrip z.2 a b z.1 (z.2 0) ha hab hb).trans (himb _ _)
  have hraw :
      (∫⁻ s in Icc a b, ∫⁻ w : Vec3,
        ENNReal.ofReal (|w 0 - z.2 0| * F z.2 s (x s, w))) ≤
        ENNReal.ofReal ((D + 3) * d) :=
    (hz a b ha hab hb).1.trans (flux_arithmetic hd hD hℓ hmean hmass hsource)
  refine le_trans ?_ hraw
  apply lintegral_mono
  intro s
  have hx : z.1 + (s - t₀) * z.2 0 = x s := by
    unfold x
    ring
  dsimp only
  rw [hx]
  let u : Vec3 → ℝ := fun w => |w 0 - z.2 0| * F z.2 s (x s, w)
  change ENNReal.ofReal (∫ w, u w) ≤ ∫⁻ w, ENNReal.ofReal (u w)
  by_cases hi : Integrable u volume
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF0 _ _ _)))
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

lemma loss_time {c T₀ : ℝ} (hc : 0 < c) (hT₀ : 1 ≤ T₀) :
    ∃ D ≥ T₀, 1 ≤ D ∧ ∀ v : Vec3, 3 ≤ c * ang v * D := by
  let D := max T₀ (3 / c)
  have hD : T₀ ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := hT₀.trans hD
  have hD2 : 3 / c ≤ D := le_max_right _ _
  refine ⟨D, hD, hD1, ?_⟩
  intro v
  have hcD := (div_le_iff₀ hc).mp hD2
  have hcv : c ≤ c * ang v := le_mul_of_one_le_right hc.le (one_le_ang v)
  have h := mul_le_mul_of_nonneg_right hcv (by linarith : 0 ≤ D)
  linarith

lemma positive_interval_integrable {a b : ℝ} (hab : a ≤ b)
    {N : ℝ → ℝ} (hN : 3 ≤ ∫ s in a..b, N s) :
    IntegrableOn N (Ioc a b) volume := by
  rw [intervalIntegral.integral_of_le hab] at hN
  by_contra h
  rw [integral_undef h] at hN
  norm_num at hN

lemma integral_bound_of_lintegral {a b U : ℝ} (hU : 0 ≤ U)
    {d : ℝ → ℝ} (hdm : Measurable d) (hd0 : ∀ s, 0 ≤ d s)
    (hd : (∫⁻ s in Icc a b, ENNReal.ofReal (d s)) ≤ ENNReal.ofReal U) :
    IntegrableOn d (Ioc a b) volume ∧ (∫ s in Ioc a b, d s) ≤ U := by
  have hle : (∫⁻ s in Ioc a b, ENNReal.ofReal (d s)) ≤ ENNReal.ofReal U :=
    (lintegral_mono_set Ioc_subset_Icc_self).trans hd
  have hi : IntegrableOn d (Ioc a b) volume := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    change (∫⁻ s in Ioc a b, ‖d s‖ₑ) < ⊤
    have he : (fun s => ‖d s‖ₑ) = fun s => ENNReal.ofReal (d s) := by
      funext s
      rw [Real.eNorm_eq_ofReal (hd0 s)]
    rw [he]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hU).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hd0)]
  exact hle

lemma error_integral {a b D U A Cp K ε : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ D) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hCp : 0 < Cp) (hK : 1 ≤ K) (hε : 0 < ε)
    {d : ℝ → ℝ} (hdm : Measurable d) (hd0 : ∀ s, 0 ≤ d s)
    (hd : (∫⁻ s in Icc a b, ENNReal.ofReal (d s)) ≤ ENNReal.ofReal U) :
    let E := fun s => (A * Cp + K) * d s + (ε * A + K)
    IntegrableOn E (Ioc a b) volume ∧ (∀ s, 0 ≤ E s) ∧
      (∫ s in Ioc a b, E s) ≤ (A * Cp + K) * U + (ε * A + K) * D := by
  obtain ⟨hi, hbound⟩ := integral_bound_of_lintegral hU hdm hd0 hd
  have hK0 : 0 ≤ K := by linarith
  have hc : 0 ≤ A * Cp + K := by positivity
  have h₁ : Integrable (fun s => (A * Cp + K) * d s)
      (volume.restrict (Ioc a b)) :=
    hi.const_mul _
  have h₂ : Integrable (fun _s : ℝ => ε * A + K)
      (volume.restrict (Ioc a b)) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  refine ⟨h₁.add h₂, ?_, ?_⟩
  · intro s
    exact add_nonneg (mul_nonneg hc (hd0 s)) (by positivity)
  · rw [integral_add h₁ h₂, integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [mul_comm (b - a)]
    exact add_le_add (mul_le_mul_of_nonneg_left hbound hc) (mul_le_mul_of_nonneg_left hlen (by positivity))

lemma scalar_contraction {a b η A C : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {y q N E : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hya : y a ≤ A)
    (hq : IntegrableOn q (Ioc a b) volume)
    (hprim : ∀ u ∈ Icc a b, y b = y u + ∫ s in Ioc u b, q s)
    (hN0 : ∀ s ∈ Icc a b, 0 ≤ N s)
    (hN : 3 ≤ ∫ s in a..b, N s)
    (hEi : IntegrableOn E (Ioc a b) volume)
    (hE0 : ∀ s, 0 ≤ E s)
    (hE : (∫ s in Ioc a b, E s) ≤ η / 4 * A + C)
    (hstep : ∀ᵐ s ∂volume.restrict (Ioc a b),
      (1 - 3 * η / 4) * A ≤ y s → q s + η / 4 * A * N s ≤ E s) :
    y b ≤ (1 - η / 2) * A + C := by
  let H := (1 - 3 * η / 4) * A
  have hNi := positive_interval_integrable hab hN
  have hc : 0 ≤ η / 4 * A := by positivity
  have hsub (u : ℝ) (hu : u ∈ Icc a b) (hhigh : ∀ s ∈ Ioc u b, H ≤ y s) :
      y b - y u + η / 4 * A * (∫ s in Ioc u b, N s) ≤ η / 4 * A + C := by
    have hs : Ioc u b ⊆ Ioc a b := Ioc_subset_Ioc hu.1 le_rfl
    have hqi := hq.mono_set hs
    have hni := hNi.mono_set hs
    have hei := hEi.mono_set hs
    have hstep' : ∀ᵐ s ∂volume.restrict (Ioc u b),
        H ≤ y s → q s + η / 4 * A * N s ≤ E s :=
      hstep.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
    have hcomp :
        (∫ s in Ioc u b, q s + η / 4 * A * N s) ≤ ∫ s in Ioc u b, E s := by
      apply integral_mono_ae (hqi.add (hni.const_mul _)) hei
      filter_upwards [hstep', ae_restrict_mem measurableSet_Ioc] with s hgood hsu
      exact hgood (hhigh s hsu)
    have hemono : (∫ s in Ioc u b, E s) ≤ ∫ s in Ioc a b, E s :=
      setIntegral_mono_set hEi (Eventually.of_forall hE0) (Eventually.of_forall hs)
    rw [integral_add hqi (hni.const_mul _), integral_const_mul] at hcomp
    have hyu := hprim u hu
    linarith
  by_cases hlast : y b ≤ H
  · unfold H at hlast
    nlinarith [mul_nonneg hη.le hA]
  have hlast' : H < y b := lt_of_not_ge hlast
  let S := Icc a b ∩ y ⁻¹' Iic H
  by_cases hS : S.Nonempty
  · have hclosed : IsClosed S :=
      hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hcompact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨u, hu, hmax⟩ := hcompact.exists_isMaxOn hS continuousOn_id
    have hu' : u ∈ Icc a b := hu.1
    have hyu : y u ≤ H := hu.2
    have hhigh : ∀ s ∈ Ioc u b, H ≤ y s := by
      intro s hs
      by_contra h
      have hsS : s ∈ S :=
        ⟨⟨hu'.1.trans hs.1.le, hs.2⟩, (lt_of_not_ge h).le⟩
      have hsu : s ≤ u := hmax hsS
      exact (not_le_of_gt hs.1) hsu
    have hn : 0 ≤ ∫ s in Ioc u b, N s := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hN0 s ⟨hu'.1.trans hs.1.le, hs.2⟩
    have h := hsub u hu' hhigh
    unfold H at hyu
    linarith [mul_nonneg hc hn]
  · have hhigh : ∀ s ∈ Ioc a b, H ≤ y s := by
      intro s hs
      by_contra h
      exact hS ⟨s, ⟨hs.1.le, hs.2⟩, (lt_of_not_ge h).le⟩
    have h := hsub a ⟨le_rfl, hab⟩ hhigh
    rw [intervalIntegral.integral_of_le hab] at hN
    have hn := mul_le_mul_of_nonneg_left hN hc
    linarith

lemma packet_flux_measurable {X : Type*} [MeasurableSpace X]
    {η R B L : ℝ} {v : X → Vec3} {g : X → Vec3 → ℝ}
    (hv : Measurable v) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun x => packetFlux η R B L (v x) (g x)) := by
  unfold packetFlux
  refine (StronglyMeasurable.integral_prod_right' (f := fun z : X × Vec3 =>
    |z.2 0 - v z.1 0| * packet η R B L (v z.1) (g z.1) z.2) (Measurable.stronglyMeasurable ?_)).measurable
  have hgm : Measurable (fun z : X × Vec3 => g z.1 z.2) := hg
  apply Measurable.mul
  · fun_prop
  · unfold packet tailGauss ang angR
    apply Measurable.ite
    · apply measurableSet_le <;> fun_prop
    · apply Measurable.ite
      · apply measurableSet_le <;> fun_prop
      · exact hgm.max measurable_const
      · exact measurable_const
    · apply Measurable.max
      · apply hgm.sub
        fun_prop
      · exact measurable_const

lemma ae_time_paths {a b t₀ : ℝ} {P : ℝ → Phase → Prop}
    (hm : MeasurableSet {k : ℝ × Phase | P k.1 (transport (k.1 - t₀) k.2)})
    (h : ∀ s ∈ Icc a b, ∀ᵐ z : Phase ∂volume, P s z) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂volume.restrict (Ioc a b),
      P s (transport (s - t₀) z) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let Good : Set (Phase × ℝ) := {k | P k.2 (transport (k.2 - t₀) k.1)}
  have hm' : MeasurableSet Good := measurable_swap hm
  have hp : ∀ᵐ k ∂((volume : Measure Phase).prod μ),
      P k.2 (transport (k.2 - t₀) k.1) := by
    rw [ae_iff]
    change ((volume : Measure Phase).prod μ) Goodᶜ = 0
    rw [Measure.prod_apply_symm hm'.compl]
    calc
      _ = ∫⁻ _s : ℝ, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hq := (transport_mp (s - t₀)).quasiMeasurePreserving.ae
          (h s ⟨hs.1.le, hs.2⟩)
        exact ae_iff.mp hq
      _ = 0 := by simp
  exact Measure.ae_ae_of_ae_prod hp

lemma gain_along_paths {p η Cp R B L ε K A t₀ T a b : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    (ha : t₀ ≤ a) (hb : b ≤ T)
    (hbound : ∀ s ∈ Icc a b, phaseNorm p (f s) ≤ ENNReal.ofReal A)
    (hgain : ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ᵐ v : Vec3 ∂volume,
      ang v ^ p * Qplus g g v ≤ (1 - η) * A * nu g v +
        ((A * Cp + K) * packetFlux η R B L v g + (ε * A + K))) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂volume.restrict (Ioc a b),
      let g := fun w => f s (z.1 + (s - t₀) * z.2 0, w)
      ang z.2 ^ p * Qplus g g z.2 ≤ (1 - η) * A * nu g z.2 +
        ((A * Cp + K) * packetFlux η R B L z.2 g + (ε * A + K)) := by
  let P := fun (s : ℝ) (z : Phase) =>
    let g := fun w => f s (z.1, w)
    ang z.2 ^ p * Qplus g g z.2 ≤ (1 - η) * A * nu g z.2 +
      ((A * Cp + K) * packetFlux η R B L z.2 g + (ε * A + K))
  have hmeas {X : Type} [MeasurableSpace X] (r : X → ℝ) (z : X → Phase)
      (hr : Measurable r) (hz : Measurable z) :
      MeasurableSet {x | P (r x) (z x)} := by
    let v := fun x => (z x).2
    let g := fun x w => f (r x) ((z x).1, w)
    have hv : Measurable v := hz.snd
    have hg : Measurable (Function.uncurry g) :=
      hf.meas.comp ((hr.comp measurable_fst).prodMk
        ((hz.fst.comp measurable_fst).prodMk measurable_snd))
    obtain ⟨hq, hn⟩ := gain_measurable hv hg
    have hd := packet_flux_measurable (η := η) (R := R) (B := B) (L := L) hv hg
    have hw : Measurable (fun x => ang (v x) ^ p) := by
      unfold ang angR
      fun_prop
    exact measurableSet_le (hw.mul hq)
      ((measurable_const.mul hn).add ((measurable_const.mul hd).add measurable_const))
  apply ae_time_paths (P := P) (t₀ := t₀)
  · apply hmeas
    · exact measurable_fst
    · unfold transport
      fun_prop
  · intro s hs
    have hs' : s ∈ Icc t₀ T := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hm := hmeas (fun _ : Phase => s) id measurable_const measurable_id
    change ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure Vec3)), P s z
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [phase_slices (hbound s hs)] with x hx
    have hm' : Measurable (fun w => f s (x, w)) :=
      hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hgain _ ⟨hm', fun w => hf.nonneg s hs' _, hx⟩

lemma path_primitive {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    {u q : ℝ → ℝ} (c : ℝ)
    (hmild : ∀ s ∈ Icc t₀ b, IntervalIntegrable q volume t₀ s ∧
      u s = u t₀ + ∫ r in t₀..s, q r) :
    ContinuousOn (fun s => c * u s) (Icc a b) ∧
    IntegrableOn (fun s => c * q s) (Ioc a b) volume ∧
    ∀ s ∈ Icc a b, c * u b = c * u s + ∫ r in Ioc s b, c * q r := by
  have h₀b := ha.trans hab
  have hqb := (hmild b ⟨h₀b, le_rfl⟩).1
  have hqa := (hmild a ⟨ha, hab⟩).1
  have hqab : IntervalIntegrable q volume a b := hqa.symm.trans hqb
  have hcont : ContinuousOn (fun s => ∫ r in t₀..s, q r) (Icc t₀ b) := by
    simpa only [uIcc_of_le h₀b] using
      intervalIntegral.continuousOn_primitive_interval
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h₀b).mp hqb |>.mono_set (uIcc_of_le h₀b).subset)
  have hu : ContinuousOn u (Icc t₀ b) := by
    apply (continuousOn_const.add hcont).congr
    intro s hs
    exact (hmild s hs).2
  refine ⟨continuousOn_const.mul (hu.mono (Icc_subset_Icc ha le_rfl)), ?_, ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hqab).const_mul c
  · intro s hs
    have hs' : s ∈ Icc t₀ b := ⟨ha.trans hs.1, hs.2⟩
    have hqs := (hmild s hs').1
    have hadd :=
      intervalIntegral.integral_add_adjacent_intervals hqs (hqs.symm.trans hqb)
    rw [intervalIntegral.integral_of_le hs.2] at hadd
    rw [(hmild b ⟨h₀b, le_rfl⟩).2, (hmild s hs').2, integral_const_mul]
    rw [← hadd]
    ring

lemma contraction_on_path {p η Cp R B L ε K A U D C₂ t₀ a b : ℝ}
    (hη : 0 < η) (hCp : 0 < Cp) (hε : 0 < ε) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hC₂ : 1 ≤ C₂)
    (ha : t₀ ≤ a) (hab : a ≤ b) (hlen : b - a ≤ D)
    (hbudget : (A * Cp + K) * U + (ε * A + K) * D ≤ η / 4 * A + C₂)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f))
    (hfn : ∀ s ∈ Icc t₀ b, ∀ z, 0 ≤ f s z)
    (z : Phase)
    (hstart : ang z.2 ^ p * |f a (transport (a - t₀) z)| ≤ A)
    (hmild : ∀ s ∈ Icc t₀ b,
      IntervalIntegrable (fun r => Q (fun w => f r (z.1 + (r - t₀) * z.2 0, w)) z.2)
        volume t₀ s ∧
      f s (z.1 + (s - t₀) * z.2 0, z.2) = f t₀ z +
        (1 : ℝ)⁻¹ * ∫ r in t₀..s, Q (fun w => f r (z.1 + (r - t₀) * z.2 0, w)) z.2)
    (hloss : 3 ≤ ∫ s in a..b, nu (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2)
    (hflux : (∫⁻ s in Icc a b, ENNReal.ofReal
      (packetFlux η R B L z.2 (fun w => f s (z.1 + (s - t₀) * z.2 0, w)))) ≤
      ENNReal.ofReal U)
    (hgain : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let g := fun w => f s (z.1 + (s - t₀) * z.2 0, w)
      ang z.2 ^ p * Qplus g g z.2 ≤ (1 - η) * A * nu g z.2 +
        ((A * Cp + K) * packetFlux η R B L z.2 g + (ε * A + K))) :
    ang z.2 ^ p * |f b (transport (b - t₀) z)| ≤ (1 - η / 2) * A + C₂ := by
  let g := fun (s : ℝ) (w : Vec3) => f s (z.1 + (s - t₀) * z.2 0, w)
  let u := fun s => g s z.2
  let q := fun s => Q (g s) z.2
  let N := fun s => nu (g s) z.2
  let d := fun s => packetFlux η R B L z.2 (g s)
  let c := ang z.2 ^ p
  let E := fun s => (A * Cp + K) * d s + (ε * A + K)
  have hgm : Measurable (Function.uncurry g) := by
    exact hfm.comp (measurable_fst.prodMk
      ((by fun_prop : Measurable (fun k : ℝ × Vec3 =>
        z.1 + (k.1 - t₀) * z.2 0)).prodMk measurable_snd))
  have hdm : Measurable d :=
    packet_flux_measurable (v := fun _ : ℝ => z.2) measurable_const hgm
  have hd0 : ∀ s, 0 ≤ d s := fun s => packetFlux_nonneg _ _ _ _ _ _
  obtain ⟨hei, he0, he⟩ :=
    error_integral hab hlen hU hA hCp hK hε hdm hd0 hflux
  have hprim : ∀ s ∈ Icc t₀ b, IntervalIntegrable q volume t₀ s ∧
      u s = u t₀ + ∫ r in t₀..s, q r := by
    intro s hs
    obtain ⟨hi, heq⟩ := hmild s hs
    refine ⟨hi, ?_⟩
    simpa only [u, g, q, sub_self, zero_mul, add_zero, inv_one, one_mul] using heq
  obtain ⟨hy, hqi, hyq⟩ := path_primitive ha hab c hprim
  have hn : ∀ s ∈ Icc a b, 0 ≤ N s := by
    intro s hs
    have hs' : s ∈ Icc t₀ b := ⟨ha.trans hs.1, hs.2⟩
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hfn s hs' _)
  have hstart' : c * u a ≤ A := by
    rw [abs_of_nonneg (hfn a ⟨ha, hab⟩ _)] at hstart
    exact hstart
  have hstep : ∀ᵐ s ∂volume.restrict (Ioc a b),
      (1 - 3 * η / 4) * A ≤ c * u s → c * q s + η / 4 * A * N s ≤ E s := by
    filter_upwards [hgain, ae_restrict_mem measurableSet_Ioc] with s hg hs
    intro hhigh
    have hn' := hn s ⟨hs.1.le, hs.2⟩
    have hg' : c * Qplus (g s) (g s) z.2 ≤ (1 - η) * A * N s + E s := hg
    have hq' : q s = Qplus (g s) (g s) z.2 - u s * N s := rfl
    rw [hq']
    have hmul := mul_le_mul_of_nonneg_right hhigh hn'
    linarith
  rw [abs_of_nonneg (hfn b ⟨ha.trans hab, le_rfl⟩ _)]
  exact scalar_contraction (y := fun s => c * u s) (q := fun s => c * q s)
    (N := N) (E := E) hab hη hA (by linarith : 0 ≤ C₂)
    hy hstart' hqi hyq hn hloss hei he0 (he.trans hbudget) hstep

lemma budget_parameters {η Cp D : ℝ} (hη : 0 < η) (hCp : 0 < Cp)
    (hD : 1 ≤ D) :
    ∃ d > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ K ≥ (1 : ℝ), ∃ C₂ ≥ (1 : ℝ),
      ∀ A ≥ (0 : ℝ), (A * Cp + K) * ((D + 3) * d) + (ε * A + K) * D ≤
        η / 4 * A + C₂ := by
  have hD0 : 0 < D := by linarith
  have hD3 : 0 < D + 3 := by linarith
  let d := η / (8 * Cp * (D + 3))
  let ε := η / (8 * D)
  have hd : 0 < d := by unfold d; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : Cp * ((D + 3) * d) = η / 8 := by
    unfold d
    field_simp
  have h₂ : ε * D = η / 8 := by
    unfold ε
    field_simp
  refine ⟨d, hd, ε, hε, ?_⟩
  intro K hK
  have hK0 : 0 < K := by linarith
  refine ⟨1 + K * ((D + 3) * d + D), ?_, ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  · intro A hA
    calc
      _ = (Cp * ((D + 3) * d) + ε * D) * A + K * ((D + 3) * d + D) := by ring
      _ ≤ _ := by rw [h₁, h₂]; linarith

lemma gas_time_bounds {m B H₁ κ t₀ T p ℓ C L : ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {S : ℝ → ℝ → State}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    (hent : EntropyHyp m B H₁ κ t₀ T f S)
    (hL : C ≤ L)
    (hgas : ∀ (g : Phase → ℝ) (S : ℝ → State), Measurable g → (∀ z, 0 ≤ g z) →
      Measurable (fun z : Phase => (S z.1).gas z.2) → (∀ x, (S x).InBox m B) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal H₁ →
        (∀ a, (∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (ang z.2 ^ 2 * g z)) ≤ ENNReal.ofReal C) ∧
        (∀ a, ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc a (a + 2 * ℓ) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (g z)) ∧
        (∀ lam ≥ C, (∫⁻ z : Phase, ENNReal.ofReal
          ((lam + ‖z.2‖ ^ 2) * max (g z - tailGauss B lam z.2) 0)) ≤ ENNReal.ofReal C)) :
    (∀ s ∈ Icc t₀ T, ∀ x, (∫⁻ z in spatialBox x ℓ,
      ENNReal.ofReal (ang z.2 ^ 2 * f s z)) ≤ ENNReal.ofReal C) ∧
    (∀ s ∈ Icc t₀ T, (∫⁻ z : Phase, ENNReal.ofReal
      ((L + ‖z.2‖ ^ 2) * max (f s z - tailGauss B L z.2) 0)) ≤ ENNReal.ofReal C) := by
  have hslice (s : ℝ) (hs : s ∈ Icc t₀ T) :=
    hgas (f s) (S s)
      (hf.meas.comp (measurable_const.prodMk measurable_id))
      (hf.nonneg s hs)
      (hent.meas.comp (measurable_const.prodMk measurable_id))
      (hent.box s hs) (hent.ent s hs)
  exact ⟨fun s hs => (hslice s hs).1, fun s hs => (hslice s hs).2.2 L hL⟩

/-! ### The growth in short times -/

lemma scalar_growth {a b H : ℝ} (hab : a ≤ b) {y q E : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hq : IntegrableOn q (Ioc a b) volume)
    (hprim : ∀ u ∈ Icc a b, y b = y u + ∫ s in Ioc u b, q s)
    (hEi : IntegrableOn E (Ioc a b) volume)
    (hE0 : ∀ s, 0 ≤ E s)
    (hstep : ∀ᵐ s ∂volume.restrict (Ioc a b), H ≤ y s → q s ≤ E s) :
    y b ≤ max (y a) H + ∫ s in Ioc a b, E s := by
  have hEn : 0 ≤ ∫ s in Ioc a b, E s := integral_nonneg fun s => hE0 s
  have hsub (u : ℝ) (hu : u ∈ Icc a b) (hhigh : ∀ s ∈ Ioc u b, H ≤ y s) :
      y b ≤ y u + ∫ s in Ioc a b, E s := by
    have hs : Ioc u b ⊆ Ioc a b := Ioc_subset_Ioc hu.1 le_rfl
    have hstep' : ∀ᵐ s ∂volume.restrict (Ioc u b), H ≤ y s → q s ≤ E s :=
      hstep.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
    have hcomp : (∫ s in Ioc u b, q s) ≤ ∫ s in Ioc u b, E s := by
      apply integral_mono_ae (hq.mono_set hs) (hEi.mono_set hs)
      filter_upwards [hstep', ae_restrict_mem measurableSet_Ioc] with s hgood hsu
      exact hgood (hhigh s hsu)
    have hemono : (∫ s in Ioc u b, E s) ≤ ∫ s in Ioc a b, E s :=
      setIntegral_mono_set hEi (Eventually.of_forall hE0) (Eventually.of_forall hs)
    have hyu := hprim u hu
    linarith
  by_cases hlast : y b ≤ H
  · linarith [le_max_right (y a) H]
  have hlast' : H < y b := lt_of_not_ge hlast
  let S := Icc a b ∩ y ⁻¹' Iic H
  by_cases hS : S.Nonempty
  · have hclosed : IsClosed S :=
      hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hcompact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨u, hu, hmax⟩ := hcompact.exists_isMaxOn hS continuousOn_id
    have hu' : u ∈ Icc a b := hu.1
    have hyu : y u ≤ H := hu.2
    have hhigh : ∀ s ∈ Ioc u b, H ≤ y s := by
      intro s hs
      by_contra h
      have hsS : s ∈ S :=
        ⟨⟨hu'.1.trans hs.1.le, hs.2⟩, (lt_of_not_ge h).le⟩
      have hsu : s ≤ u := hmax hsS
      exact (not_le_of_gt hs.1) hsu
    linarith [hsub u hu' hhigh, le_max_right (y a) H]
  · have hhigh : ∀ s ∈ Ioc a b, H ≤ y s := by
      intro s hs
      by_contra h
      exact hS ⟨s, ⟨hs.1.le, hs.2⟩, (lt_of_not_ge h).le⟩
    linarith [hsub a ⟨le_rfl, hab⟩ hhigh, le_max_left (y a) H]

lemma growth_on_path {p η Cp R B L ε K A M U D C₂ t₀ a b : ℝ}
    (hCp : 0 < Cp) (hε : 0 < ε) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hU : 0 ≤ U)
    (ha : t₀ ≤ a) (hab : a ≤ b) (hlen : b - a ≤ D)
    (hbudget : (A * Cp + K) * U + (ε * A + K) * D ≤ η / 4 * A + C₂)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f))
    (hfn : ∀ s ∈ Icc t₀ b, ∀ z, 0 ≤ f s z)
    (z : Phase)
    (hstart : ang z.2 ^ p * |f a (transport (a - t₀) z)| ≤ M)
    (hmild : ∀ s ∈ Icc t₀ b,
      IntervalIntegrable (fun r => Q (fun w => f r (z.1 + (r - t₀) * z.2 0, w)) z.2)
        volume t₀ s ∧
      f s (z.1 + (s - t₀) * z.2 0, z.2) = f t₀ z +
        (1 : ℝ)⁻¹ * ∫ r in t₀..s, Q (fun w => f r (z.1 + (r - t₀) * z.2 0, w)) z.2)
    (hflux : (∫⁻ s in Icc a b, ENNReal.ofReal
      (packetFlux η R B L z.2 (fun w => f s (z.1 + (s - t₀) * z.2 0, w)))) ≤
      ENNReal.ofReal U)
    (hgain : ∀ᵐ s ∂volume.restrict (Ioc a b),
      let g := fun w => f s (z.1 + (s - t₀) * z.2 0, w)
      ang z.2 ^ p * Qplus g g z.2 ≤ (1 - η) * A * nu g z.2 +
        ((A * Cp + K) * packetFlux η R B L z.2 g + (ε * A + K))) :
    ang z.2 ^ p * |f b (transport (b - t₀) z)| ≤ max M ((1 - η) * A) + (η / 4 * A + C₂) := by
  let g := fun (s : ℝ) (w : Vec3) => f s (z.1 + (s - t₀) * z.2 0, w)
  let u := fun s => g s z.2
  let q := fun s => Q (g s) z.2
  let N := fun s => nu (g s) z.2
  let d := fun s => packetFlux η R B L z.2 (g s)
  let c := ang z.2 ^ p
  let E := fun s => (A * Cp + K) * d s + (ε * A + K)
  have hgm : Measurable (Function.uncurry g) :=
    hfm.comp (measurable_fst.prodMk
      ((by fun_prop : Measurable (fun k : ℝ × Vec3 =>
        z.1 + (k.1 - t₀) * z.2 0)).prodMk measurable_snd))
  have hdm : Measurable d :=
    packet_flux_measurable (v := fun _ : ℝ => z.2) measurable_const hgm
  have hd0 : ∀ s, 0 ≤ d s := fun s => packetFlux_nonneg _ _ _ _ _ _
  obtain ⟨hei, he0, he⟩ :=
    error_integral hab hlen hU hA hCp hK hε hdm hd0 hflux
  have hprim : ∀ s ∈ Icc t₀ b, IntervalIntegrable q volume t₀ s ∧
      u s = u t₀ + ∫ r in t₀..s, q r := by
    intro s hs
    obtain ⟨hi, heq⟩ := hmild s hs
    refine ⟨hi, ?_⟩
    simpa only [u, g, q, sub_self, zero_mul, add_zero, inv_one, one_mul] using heq
  obtain ⟨hy, hqi, hyq⟩ := path_primitive ha hab c hprim
  have hn : ∀ s ∈ Icc a b, 0 ≤ N s := by
    intro s hs
    have hs' : s ∈ Icc t₀ b := ⟨ha.trans hs.1, hs.2⟩
    exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hfn s hs' _)
  have hstart' : c * u a ≤ M := by
    rw [abs_of_nonneg (hfn a ⟨ha, hab⟩ _)] at hstart
    exact hstart
  have hstep : ∀ᵐ s ∂volume.restrict (Ioc a b),
      (1 - η) * A ≤ c * u s → c * q s ≤ E s := by
    filter_upwards [hgain, ae_restrict_mem measurableSet_Ioc] with s hg hs
    intro hhigh
    have hn' := hn s ⟨hs.1.le, hs.2⟩
    have hg' : c * Qplus (g s) (g s) z.2 ≤ (1 - η) * A * N s + E s := hg
    have hq' : q s = Qplus (g s) (g s) z.2 - u s * N s := rfl
    rw [hq']
    have hmul := mul_le_mul_of_nonneg_right hhigh hn'
    linarith
  rw [abs_of_nonneg (hfn b ⟨ha.trans hab, le_rfl⟩ _)]
  have h := scalar_growth (y := fun s => c * u s) (q := fun s => c * q s) (E := E) (H := (1 - η) * A)
    hab hy hqi hyq hei he0 hstep
  have h2 : max (c * u a) ((1 - η) * A) ≤ max M ((1 - η) * A) := max_le_max_right _ hstart'
  have h3 := he.trans hbudget
  calc c * u b ≤ max (c * u a) ((1 - η) * A) + ∫ s in Ioc a b, E s := h
    _ ≤ _ := add_le_add h2 h3

/-- The gain integrand. -/
noncomputable def gainTerm (g : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) : ℝ≥0∞ :=
  ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g (vPost v w σ.1) * g (wPost v w σ.1))

/-- The loss integrand. -/
noncomputable def lossTerm (g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w)

lemma lossTerm_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (fun k : Vec3 × Vec3 => lossTerm g k.1 k.2) := by
  unfold lossTerm; fun_prop

lemma gain_loss_exchange {g : Vec3 → ℝ} (hg : Measurable g) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, gainTerm g v w σ ∂sphereProb) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, lossTerm g v w := by
  have hm : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ENNReal.ofReal (g p.2.1 * g p.2.2)) := by
    fun_prop
  have h := collision_exchange_lintegral (fun _ _ v' w' => ENNReal.ofReal (g v' * g w')) hm
  unfold gainTerm lossTerm
  rw [h]
  refine lintegral_congr fun v => lintegral_congr fun w => ?_
  rw [lintegral_const, measure_univ, mul_one]

lemma gain_loss_point {g : Vec3 → ℝ} (hg0 : ∀ v, 0 ≤ g v) (v w : Vec3) (σ : Sphere2) :
    ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|) ≤
      lossTerm g v w + gainTerm g v w σ := by
  have hx : 0 ≤ g (vPost v w σ.1) * g (wPost v w σ.1) := mul_nonneg (hg0 _) (hg0 _)
  have hy : 0 ≤ g v * g w := mul_nonneg (hg0 _) (hg0 _)
  unfold lossTerm gainTerm
  rw [← mul_add, ← ENNReal.ofReal_add hy hx, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma imbalance_slice {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|) ∂sphereProb) ≤
      2 * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w)) := by
  have hN : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, lossTerm g v w := by
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    unfold lossTerm
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have hm := lossTerm_meas hg
  have h1 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|) ∂sphereProb) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, (lossTerm g v w + ∫⁻ σ : Sphere2, gainTerm g v w σ ∂sphereProb) := by
    refine lintegral_mono fun v => lintegral_mono fun w => ?_
    refine (lintegral_mono fun σ => gain_loss_point hg0 v w σ).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine h1.trans ?_
  have h2 : (∫⁻ v : Vec3, ∫⁻ w : Vec3, (lossTerm g v w + ∫⁻ σ : Sphere2, gainTerm g v w σ ∂sphereProb)) =
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, lossTerm g v w) +
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, gainTerm g v w σ ∂sphereProb := by
    rw [← lintegral_add_left (Measurable.lintegral_prod_right' hm)]
    refine lintegral_congr fun v => ?_
    exact lintegral_add_left (hm.comp (measurable_const.prodMk measurable_id)) _
  rw [h2, gain_loss_exchange hg, hN, two_mul]

/-- The imbalance is at most twice the number of collisions. -/
lemma imbalance_le_coll {ℓ t₀ s t a b : ℝ} {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z) :
    stripImbalance ℓ t₀ f s t a b ≤ 2 * stripColl ℓ t₀ f s t a b := by
  unfold stripImbalance stripColl
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun x => ?_
  exact imbalance_slice (hfm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun v => hf0 r hr _)

/-- The norm is bounded from below by the mass in an interval. -/
lemma norm_lower {p ℓ C : ℝ} (hp : 6 < p) (hℓ : 1 ≤ ℓ) (hC : 1 ≤ C) :
    ∃ c > (0 : ℝ), ∀ (g : Phase → ℝ), (∀ z, 0 ≤ g z) →
      ENNReal.ofReal C⁻¹ ≤ (∫⁻ z in Icc (0 : ℝ) (0 + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (g z)) →
      ∀ W : ℝ, 0 ≤ W → phaseNorm p g ≤ ENNReal.ofReal W → c ≤ W := by
  let I := ∫ v : Vec3, ang v ^ (-p)
  have hi : Integrable (fun v : Vec3 => ang v ^ (-p)) := integrable_ang_rpow_neg (by linarith)
  have hI : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hC0 : 0 < C := by linarith
  refine ⟨C⁻¹ / (2 * ℓ * I + 1), by positivity, ?_⟩
  intro g hg hmass W hW hgW
  have hae := phase_bound_ae hW hgW
  have h1 : (∫⁻ z in Icc (0 : ℝ) (0 + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (g z)) ≤
      ENNReal.ofReal (W * (2 * ℓ * I)) := by
    calc
      _ ≤ ∫⁻ z in Icc (0 : ℝ) (0 + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (W * ang z.2 ^ (-p)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with z hz
        apply ENNReal.ofReal_le_ofReal
        rw [abs_of_nonneg (hg z)] at hz
        rw [Real.rpow_neg (ang_pos z.2).le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos z.2) p), mul_comm]
        exact hz
      _ = ∫⁻ _x in Icc (0 : ℝ) (0 + 2 * ℓ), ENNReal.ofReal (W * I) := by
        have hm : Measurable (fun z : Phase => ENNReal.ofReal (W * ang z.2 ^ (-p))) := by
          have := measurable_ang
          fun_prop
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          MeasureTheory.lintegral_prod _ hm.aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul W)
          (Eventually.of_forall fun v => mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))]
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (mul_nonneg hW hI)]
        congr 1; ring
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hmass.trans h1)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end GasFollowsEuler.PacketAux
