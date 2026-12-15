/- Reading edition
Defines a height integrand along filtration steps, proves its measurability and
integrability for finite-range filtrations, and expresses Busemann slopes along envelope
rays as the integral of this height integrand.
-/

module
public import P.Auxiliary.P.PureLiftsAndEnvelopes
public import P.Auxiliary.B.BusemannSlopesOfGeodesicRays
public import P.Auxiliary.C.ChainDistanceIntegralFormula

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace Filtration2
namespace Closed2
namespace PureLift
variable {T : Closed2}

theorem volume_sup_add_volume_inf2 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toMeasuredLattice.volume3 (A ⊔ B) + T.toMeasuredLattice.volume3 (A ⊓ B) = T.toMeasuredLattice.volume3 A + T.toMeasuredLattice.volume3 B :=
  T.toMeasuredLattice.volume_sup_add_inf ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_volume_sub_le_dist (F G : T.toMeasuredLattice.X) : |T.toMeasuredLattice.volume3 F.pt.1 - T.toMeasuredLattice.volume3 G.pt.1| ≤ dist F G := by
  have h := (ValuedLattice.abs_val_sub_le_valDist F.pt G.pt).trans (ImportedChain.dist_map_le F G)
  rwa [rank_one2, Real.sqrt_one, one_mul] at h

theorem abs_heightAt_sub_le_dist {S : T.Sub Unit} (hS : T.isIntegralSaturated S) (F G : T.toMeasuredLattice.X) :
    |T.heightAt S F.pt.1 - T.heightAt S G.pt.1| ≤ dist F G := by
  have h₁ := T.heightAt_sub_le_rel hS F.pt.2 G.pt.2
  have h₂ := T.heightAt_sub_le_rel hS G.pt.2 F.pt.2
  have d₁ := T.rel_le_dist F G
  have d₂ := T.rel_le_dist G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem heightAt_origin_eq_volume {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.heightAt T.o n = T.toMeasuredLattice.volume3 n := by
  simpa [pow_unit] using T.heightAt_origin_pow (ι := Unit) hn

theorem bounded_origin {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded2 T.o φ := by
  refine ⟨T.pow_le_pow_of_le φ hφ _ origin_mem_C, ?_⟩
  have h := T.pow_le_pow_of_le φ hφ _ (T.tensorPow_mem (-φ) _ origin_mem_C)
  have e := shift_neg_shift (T := T) origin_mem_C (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem shift_inf_shift_origin {S : T.Sub Unit} (hS : T.isIntegralSaturated S) {φ M : ℝ} (h : φ ≤ M) :
    T.scale2 (-M) S ⊓ T.scale2 (-φ) T.o = T.scale2 (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit] at e
  have e' := congrArg (T.scale2 (-M)) e
  rwa [shift_inf _ hS.1 (T.tensorPow_mem _ _ origin_mem_C), ← shift_add5 _ _ origin_mem_C, ← shift_add5 _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem volume_inf_eq {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.isIntegralSaturated S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.Bounded2 n φ) (hM : φ ≤ M) (low : T.scale2 (-φ) S ≤ G)
    (high : G ≤ T.scale2 (-M) S ⊔ T.scale2 φ T.o) :
    T.toMeasuredLattice.volume3 (n ⊓ G) = T.heightAt S n + (T.toMeasuredLattice.volume3 (T.scale2 (-φ) S ⊔ G ⊓ T.scale2 φ T.o) - φ * T.growthRate S) := by
  obtain ⟨hL, hidx⟩ := T.mem_and_eq_volume_diff hS hn φ
  have hb' := T.heightAt_eq_of_le hS hn hb.2
  rw [pow_unit] at hL hidx hb'
  have hD : n ⊓ T.scale2 (-M) S ≤ T.scale2 (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, shift_inf_shift_origin hS hM])
  have key : (n ⊔ T.scale2 (-φ) S) ⊓ G = T.scale2 (-φ) S ⊔ G ⊓ T.scale2 φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.scale2 (-φ) S ⊔ T.scale2 φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.scale2 (-φ) S ⊔ T.scale2 φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.scale2 (-φ) S ⊔ G ⊓ T.scale2 φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := volume_sup_add_volume_inf2 hn hG
  have m₂ := volume_sup_add_volume_inf2 hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] {P : T.PureLift 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem IsEnvelope.volume_inf_sub_eq_heightAt (h : P.IsEnvelope s G) (hs : IsBoundedStep s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded2 n φ) (e : s (-φ) = s φ) :
    T.toMeasuredLattice.volume3 (n ⊓ G) - T.toMeasuredLattice.volume3 (T.o ⊓ G) = T.heightAt (P.placeImage (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.exists_radius_bounds
  have hS := P.pure (s φ)
  have up : G ≤ T.scale2 (-(φ + R)) (P.placeImage (s φ)) ⊔ T.scale2 φ T.o := h.le_of_bounds fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((shift_le_shift_iff _ (P.lift_mem_C _) origin_mem_C).2 (P.lift_le_origin _)).trans ?_)
      exact shift_antitone (by linarith) origin_mem_C
    have le : P.placeImage (s β) ≤ P.placeImage (s φ) := P.placeImage.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((shift_le_shift_iff _ (P.lift_mem_C _) hS.1).2 le).trans (shift_antitone (by linarith) hS.1))
    · rw [hi β (by linarith), P.lift_bot, shift_bot]
      exact bot_le
  have e₁ := volume_inf_eq hS (h.app_mem hs) hn hb (by linarith) (h.le φ) up
  have e₂ := volume_inf_eq hS (h.app_mem hs) origin_mem_L (bounded_origin hφ) (by linarith) (h.le φ) up
  rw [T.heightAt_origin hS] at e₂
  linarith

variable (P) in
def heightIntegrand (y : Filtration2 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.heightAt (P.placeImage (y.step β)) n - if β < 0 then T.toMeasuredLattice.volume3 n else 0

theorem heightIntegrand_eq_zero_of_step {y : Filtration2 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.heightIntegrand y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [heightIntegrand, e, P.lift_top2, heightAt_origin_eq_volume hn, ite_eq_left hβ, sub_self]
  · rw [heightIntegrand, e, P.lift_bot, T.heightAt_bot hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : Filtration2 𝔏} {F : T.toMeasuredLattice.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toMeasuredLattice.X} {c : ℝ}

private theorem measurable_comp_step_of_finite_range (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ hWitness => indicator_of_notMem (fun h => hWitness h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem integrable_heightIntegrand (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.heightIntegrand y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (boundedStep_of_finite_range hy).exists_radius_bounds
  have hMeasurable : Measurable (P.heightIntegrand y n) := (measurable_comp_step_of_finite_range hy fun v => T.heightAt (P.placeImage v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hNormLeSum : ∀ β, ‖P.heightIntegrand y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.heightAt (P.placeImage v) n| + |T.toMeasuredLattice.volume3 n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.heightAt (P.placeImage v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toMeasuredLattice.volume3 n else 0)| ≤ |T.toMeasuredLattice.volume3 n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne hMeasurable.aestronglyMeasurable
    (Eventually.of_forall hNormLeSum)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact heightIntegrand_eq_zero_of_step hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact heightIntegrand_eq_zero_of_step hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def shiftDefect (F H : T.toMeasuredLattice.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val ((ImportedChain.o : T.toMeasuredLattice.X).pt ⊓ ShiftValuedLattice.shift β F.pt) -
    if 0 < β then val H.pt - val (ImportedChain.o : T.toMeasuredLattice.X).pt else 0

private theorem measurable_shiftOverlapDefect (F H : T.toMeasuredLattice.X) : Measurable (shiftDefect F H) := by
  have m : ∀ A : T.toMeasuredLattice.X, Measurable fun β => val (A.pt ⊓ ShiftValuedLattice.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ ShiftValuedLattice.shift β F.pt) from
      fun a b h => ValuedLattice.val_mono (inf_le_inf_left _ (F.monotone_shift_pt h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem abs_shiftOverlapDefect_le_two_dist (F H : T.toMeasuredLattice.X) (β : ℝ) : |shiftDefect F H β| ≤ 2 * dist H ImportedChain.o := by
  have d := ImportedChain.dist_map_le H ImportedChain.o
  rw [rank_one2, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((ValuedLattice.abs_val_sub_le_valDist _ _).trans (ValuedLattice.valDist_inf_le _ _ _)).trans d :
    |val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) - val ((ImportedChain.o : T.toMeasuredLattice.X).pt ⊓ ShiftValuedLattice.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((ValuedLattice.abs_val_sub_le_valDist H.pt (ImportedChain.o : T.toMeasuredLattice.X).pt).trans d)
  rw [shiftDefect]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem slope_term_eq_integral_defect (h₀ : γ 0 = ImportedChain.o) (H : T.toMeasuredLattice.X) {t : ℝ≥0} (ht : 0 < t) :
    CompleteCATZeroSpace.rayPairingApprox γ H t = ∫ a, shiftDefect (γ t) H (-t * a) := by
  have e : (dist (γ t) ImportedChain.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, shiftDefect (γ t) H β :=
    ImportedChain.dist_sq_sub_eq_integral (γ t) H ImportedChain.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (shiftDefect (γ t) H), ← e, CompleteCATZeroSpace.rayPairingApprox, h₀, dist_comm ImportedChain.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem val_inf_shift_eq_volume (A F : T.toMeasuredLattice.X) (r : ℝ) :
    val (A.pt ⊓ ShiftValuedLattice.shift r F.pt) = T.toMeasuredLattice.volume3 (A.pt.1 ⊓ T.scale2 (-r) F.pt.1) := by
  rw [← shift_coe]
  rfl

private theorem shiftOverlapDefect_eq_heightIntegrand (hy : (range y.step).Finite) (h : P.IsEnvelope (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toMeasuredLattice.X} (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    shiftDefect F H (-ξ * a) = P.heightIntegrand y H.pt.1 a := by
  have hs : IsBoundedStep (ξ • y).step := boundedStep_of_finite_range (finite_range_smul hy ξ)
  have hXiRealPos : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_of_ne_zero hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.scale2 hs (-(ξ * a))).volume_inf_sub_eq_heightAt (hs.sub2 _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have hWitness : val (ImportedChain.o : T.toMeasuredLattice.X).pt = 0 := ShiftValuedLattice.heightOrigin
  rw [shiftDefect, heightIntegrand, val_inf_shift_eq_volume, val_inf_shift_eq_volume, origin_point, hWitness, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem rayPairing_eq_integral_of_bounded (hy : (range y.step).Finite) (h : ∀ ξ, P.IsEnvelope (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = ImportedChain.o) (H : T.toMeasuredLattice.X) (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) :
    busemannSlope γ H = ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (boundedStep_of_finite_range hy).exists_radius_bounds
  refine CompleteCATZeroSpace.rayPairing_eq_of_tendsto (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => shiftDefect (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H ImportedChain.o)
    (.of_forall fun t => ((measurable_shiftOverlapDefect (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (slope_term_eq_integral_defect h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact abs_shiftOverlapDefect_le_two_dist _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [shiftOverlapDefect_eq_heightIntegrand hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), heightIntegrand_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [shiftOverlapDefect_eq_heightIntegrand hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), heightIntegrand_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [ae_locally_const hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (shiftOverlapDefect_eq_heightIntegrand hy (h t) ht hφ hb h₁ h₂).symm

private theorem continuous_integral_heightIntegrand (hy : (range y.step).Finite) :
    Continuous fun H : T.toMeasuredLattice.X => ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (boundedStep_of_finite_range hy).exists_radius_bounds
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_heightIntegrand hy H.pt.2) (integrable_heightIntegrand hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.heightIntegrand y H.pt.1 β - P.heightIntegrand y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, heightIntegrand, heightIntegrand]
      have a₁ := abs_le.1 (abs_heightAt_sub_le_dist (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (abs_volume_sub_le_dist H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [heightIntegrand_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        heightIntegrand_eq_zero_of_step H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [heightIntegrand_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        heightIntegrand_eq_zero_of_step H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem rayPairing_eq_integral_heightIntegrand (hy : (range y.step).Finite) (h : ∀ ξ, P.IsEnvelope (ξ • y).step (γ ξ).pt.1)
    (upperRay : isConstSpeedGeodesic γ c) (h₀ : γ 0 = ImportedChain.o) (H : T.toMeasuredLattice.X) : busemannSlope γ H = ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨tr, hTraceCond, lim, -⟩ := T.exists_truncation_tendsto H
  have hTracePoint : ∀ k : ℕ, T.Bounded2 (tr k).pt.1 k := fun k => by
    rw [hTraceCond k]
    exact ⟨le_sup_right, sup_le inf_le_right (shift_antitone (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) origin_mem_C)⟩
  exact tendsto_nhds_unique (((upperRay.continuous_rayPairing.tendsto H).comp lim).congr fun k =>
    rayPairing_eq_integral_of_bounded hy h h₀ (tr k) (Nat.cast_nonneg k) (hTracePoint k)) (((continuous_integral_heightIntegrand hy).tendsto H).comp lim)

end PureLift
end Closed2
end AuxiliaryTheory
