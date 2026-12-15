/- Reading edition
Establishes equivariance, linearity, Gram and distance formulas for layered digit sums,
together with invariance under unit multiplication and compatibility with truncating
residue levels.
-/

module
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.S.SchemeGeneratorConeFlatness
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

theorem equivariant_polar_layered_digit_sum (ha : IsDecreasingProfile n a) : EquivariantPolarFamily (layeredDigitSum S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.generator_cone_flat_polar_and_fixed hE).2 _ (cone_layeredDigitSum S ha)).1⟩
  rw [layeredDigitSum_eq_boxSum, layeredDigitSum_eq_boxSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun m hm => (S.equivariant_polar_family_level (isWindowWeight_digitDiff ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem layered_digit_sum_mem_cone (ha : IsDecreasingProfile n a) : Cone (S.generators2 n E) (layeredDigitSum S n a E) := by
  exact cone_layeredDigitSum S ha

theorem weighted_sum_add (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hE : Uniform2 E) :
    layeredDigitSum S n (a + b) E = layeredDigitSum S n a E ⊞₂ layeredDigitSum S n b E := by
  have hK := (S.generator_cone_flat_polar_and_fixed hE).1
  rw [layeredDigitSum_eq_boxSum, layeredDigitSum_eq_boxSum, layeredDigitSum_eq_boxSum, ← hK.finsetBoxSum_box (fun m hm => cone_layer_term S ha (Finset.mem_range.1 hm))
    (fun m hm => cone_layer_term S hb (Finset.mem_range.1 hm))]
  refine finsetBoxSum_congr fun m hm => ?_
  rw [digitDiff_add ha hb m]
  exact S.level_add (isWindowWeight_digitDiff ha m) (isWindowWeight_digitDiff hb m) (Finset.mem_range.1 hm) hE

theorem layeredDigitSum_smul (ha : IsDecreasingProfile n a) (t : ℝ≥0) (hE : Uniform2 E) : layeredDigitSum S n (t • a) E = t • layeredDigitSum S n a E := by
  rw [layeredDigitSum_eq_boxSum, layeredDigitSum_eq_boxSum, smul_box_sum]
  refine finsetBoxSum_congr fun m hm => ?_
  rw [digitDiff_smul t m]
  exact S.level_smul (isWindowWeight_digitDiff ha m) t (Finset.mem_range.1 hm) hE

theorem layered_digit_sum_zero (hE : Uniform2 E) : layeredDigitSum S n 0 E = 0 := by
  rw [layeredDigitSum_eq_boxSum]
  refine finsetBoxSum_zero fun m hm => ?_
  have : digitWeightContribution2 (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [digitWeightContribution2, ZeroEstimates.cut2]
  rw [this]
  exact generator_zero_eq_zero S _ (Finset.mem_range.1 hm) hE

theorem gram_layered_digit_sum (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hE : Uniform2 E) :
    pairing2 (layeredDigitSum S n a E) (layeredDigitSum S n b E) = blockMinGram p n a b := by
  have hK := (S.generator_cone_flat_polar_and_fixed hE).1
  have eL : pairing2 (layeredDigitSum S n a E) (layeredDigitSum S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * weightInner p (digitWeightContribution2 b p m') (digitWeightContribution2 a p m)) := by
    rw [show layeredDigitSum S n b E = coneSum (Finset.range n) (fun m => S.G (digitWeightContribution2 b p m) n (m + 1) E) from rfl,
      hK.sum_inner_le_inner_finset_box_sum (cone_layeredDigitSum S ha) (fun m hm => cone_layer_term S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [inner_comm, layeredDigitSum_eq_boxSum, hK.sum_inner_le_inner_finset_box_sum (cone_layer_term S hb (Finset.mem_range.1 hm'))
      (fun m hm => cone_layer_term S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (isWindowWeight_digitDiff hb m') (isWindowWeight_digitDiff ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [weightInner, blockMinGram]
  rw [← integral_finset_sum _ (fun i _ => isDecreasingProfile_smul2 (isWindowWeight_cut ha i).1 (isWindowWeight_cut hb i).1)]
  have hInnerProd : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((digitWeightContribution2 b p m' μ : ℝ) * digitWeightContribution2 a p m μ) ∂logMeasure p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((digitWeightContribution2 b p m' μ : ℝ) * digitWeightContribution2 a p m μ)) ∂logMeasure p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [hInnerProd]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (isDecreasingProfile_smul2 (isWindowWeight_digitDiff hb m').1 (isWindowWeight_digitDiff ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (isDecreasingProfile_smul2 (isWindowWeight_digitDiff hb m').1 (isWindowWeight_digitDiff ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [coe_digitDiff_eq_sub ha, coe_digitDiff_eq_sub hb]
  have h := double_sum_min_eq_product_sum (fun i => (ZeroEstimates.cut2 p (b i) μ : ℝ)) (fun i => (ZeroEstimates.cut2 p (a i) μ : ℝ)) n
  simp only [cut_at_depth_eq_zero ha, cut_at_depth_eq_zero hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem dist_sq_layered_digit_sum (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hE : Uniform2 E) :
    dist (layeredDigitSum S n a E) (layeredDigitSum S n b E) ^ 2 = logDistanceSq2 p n a b := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_layered_digit_sum S ha ha hE, gram_layered_digit_sum S hb hb hE, gram_layered_digit_sum S ha hb hE]
  simp only [blockMinGram, logDistanceSq2]
  rw [Finset.sum_congr rfl fun i _ => weightDistSq_eq_inner (isWindowWeight_cut ha i).1 (isWindowWeight_cut hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem gram_partition_layered_sum_eq_mass (ha : IsDecreasingProfile n a) (hE : Uniform2 E) : pairing2 (partitionValue W E) (layeredDigitSum S n a E) = mass2 p n a := by
  have hK := (S.generator_cone_flat_polar_and_fixed hE).1
  have hF : partitionValue W E ∈ generatorCone S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [layeredDigitSum_eq_boxSum, hK.sum_inner_le_inner_finset_box_sum hF (fun m hm => cone_layer_term S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.gram_partition_element_level (isWindowWeight_digitDiff ha m) (Finset.mem_range.1 hm) hE]
  simp only [weightMass, mass2]
  rw [← integral_finset_sum _ (fun i _ => integrable_admissibleWeight (isWindowWeight_cut ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (integrable_admissibleWeight (isWindowWeight_digitDiff ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [coe_digitDiff_eq_sub ha]
  have h := sum_sub_last_eq_weighted_diff (fun i => (ZeroEstimates.cut2 p (a i) μ : ℝ)) n
  simp only [cut_at_depth_eq_zero ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem gram_indep_pair_layered_sum_eq_mass {Δ : Type} {Z : SampleDomain → Δ} (ha : IsDecreasingProfile n a) (hE : Uniform2 E) (hDataZ : Indep E Z) :
    pairing2 (partitionValue W (pair2 E Z)) (layeredDigitSum S n a E) = mass2 p n a := by
  have hx := (S.generator_cone_flat_polar_and_fixed hE).2 _ (cone_layeredDigitSum S ha)
  have hF : Cone (S.generators2 n E) (partitionValue W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.generator_cone_flat_polar_and_fixed hE).2 _ (Cone.box (cone_layeredDigitSum S ha) hF)
  have h := (indep_product_formulas hDataZ hx.1 (polar_partitionElement hE.1) hxF.1 hx.2 (partitionElement_fixedByStabilizer hE.1) ((stabilizer_fixed_closed_subcone Z).1.zero)
    (partitionElement_fixedByStabilizer hDataZ.2.1)).2.1
  rw [box_zero, gram_zero_left4, add_zero, ← (partitionElement_pair_of_indep hDataZ).1] at h
  rw [inner_comm, h, inner_comm, gram_partition_layered_sum_eq_mass S ha hE]

theorem layered_digit_sum_mul_unit (ha : IsDecreasingProfile n a) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    layeredDigitSum S n a (fun ω => β * E ω) = layeredDigitSum S n a E := by
  rw [layeredDigitSum_eq_boxSum, layeredDigitSum_eq_boxSum]
  exact finsetBoxSum_congr fun m hm => S.level_unit_mul (j := m + 1) (isWindowWeight_digitDiff ha m) (Finset.mem_range.1 hm) β hE

theorem layered_digit_sum_neg (ha : IsDecreasingProfile n a) (hE : Uniform2 E) : layeredDigitSum S n a (fun ω => -E ω) = layeredDigitSum S n a E := by
  have h := layered_digit_sum_mul_unit S ha (-1) hE
  simpa using h

theorem layered_digit_sum_truncate {j : ℕ} (ha : IsDecreasingProfile j a) (hj : j ≤ n) (hE : Uniform2 E) :
    Invariant2 (reduce2 p j ∘ E) (layeredDigitSum S n a E) ∧ layeredDigitSum S n a E = layeredDigitSum S j a (reduce2 p j ∘ E) := by
  have hRenamed : Uniform2 (reduce2 p j ∘ E) := FiniteBound.nondegenerate_reduce_of_le hj hE
  have e : layeredDigitSum S n a E = layeredDigitSum S j a (reduce2 p j ∘ E) := by
    rw [layeredDigitSum_eq_boxSum, DigitPartitionGeometry.box_sum_range_of_tail_zero (S.generator_cone_flat_polar_and_fixed hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, isWindowWeight_digitDiff ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine finsetBoxSum_congr fun m hm => ?_
      rw [← S.up_level_eq_level (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : digitWeightContribution2 a p m = 0 := by
        funext μ
        simp [digitWeightContribution2, ZeroEstimates.cut2, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact generator_zero_eq_zero S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.generator_cone_flat_polar_and_fixed hRenamed).2 _ (cone_layeredDigitSum S ha)).2

theorem layered_digit_sum_step_profile {γ : ℝ → ℝ≥0} {j : ℕ} (hGammaMeasurable2 : Measurable γ) (hGammaBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : Uniform2 E) :
    layeredDigitSum S n (prefixProfile j γ) E = S.G (ZeroEstimates.cut2 p γ) n j E := by
  have hst := isDecreasingProfile_truncatedRamp (n := n) hGammaMeasurable2 hGammaBounded hj
  obtain ⟨B, hB⟩ := hGammaBounded
  have hpf : SupportedWeight p (ZeroEstimates.cut2 p γ) := is_window_weight_cut_out hGammaMeasurable2 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.level_zero_eq_zero hpf hE, layeredDigitSum_eq_boxSum]
    refine finsetBoxSum_zero fun m hm => ?_
    have : digitWeightContribution2 (prefixProfile 0 γ) p m = 0 := by funext μ; simp [digitWeightContribution2, ZeroEstimates.cut2, prefixProfile]
    rw [this]
    exact generator_zero_eq_zero S _ (Finset.mem_range.1 hm) hE
  · rw [layeredDigitSum_eq_boxSum, (S.generator_cone_flat_polar_and_fixed hE).1.finsetBoxSum_eq_single (Finset.mem_range.2 hj) (cone_layer_term S hst hj)]
    · rw [digitDiff_truncated_const, if_pos rfl]
    · intro m hm hCond
      rw [digitDiff_truncated_const, if_neg hCond]
      exact generator_zero_eq_zero S _ (Finset.mem_range.1 hm) hE

theorem layered_digit_sum_first_layer (ha : IsDecreasingProfile n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : Uniform2 E) :
    layeredDigitSum S n a E = D.digitCone (ZeroEstimates.cut2 p (a 0)) (slotCompression p 0 ∘ E) := by
  have hRenamed : Uniform2 (reduce2 p 1 ∘ E) := FiniteBound.nondegenerate_reduce_of_le hn hE
  have hpf := isWindowWeight_cut (p := p) ha 0
  have hd : ∀ m, digitWeightContribution2 a p m = if m = 0 then ZeroEstimates.cut2 p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [digitWeightContribution2, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [digitWeightContribution2, ZeroEstimates.cut2, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [layeredDigitSum_eq_boxSum, (S.generator_cone_flat_polar_and_fixed hE).1.finsetBoxSum_eq_single (Finset.mem_range.2 hn) (cone_layer_term S ha hn)]
  · rw [hd, if_pos rfl]
    have hApplyS := S.controlled_approx_of_same_point (ZeroEstimates.cut2 p (a 0)) 1 (reduce2 p 1 ∘ E) hpf hRenamed
    have hX : prefixPartitionSum W 1 (reduce2 p 1 ∘ E) = 0 := by
      simp only [prefixPartitionSum, Finset.range_one, finsetBoxSum_singleton]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show reduce2 p 0 ∘ (reduce2 p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact partitionElement_const _
    rw [hX, controlled_approx_zero_iff] at hApplyS
    change S.Z (ZeroEstimates.cut2 p (a 0)) 1 (reduce2 p 1 ∘ E) = _
    rw [hApplyS]
    simp only [digitWeightedSum, Finset.range_one, finsetBoxSum_singleton]
    congr 1
    funext ω
    simp only [Function.comp, slotCompression, reduce2, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact generator_zero_eq_zero S _ (Finset.mem_range.1 hm) hE

theorem layered_digit_sum_unit_step (hW : StandardWindowConventions) {j : ℕ} (hj : j ≤ n) (hE : Uniform2 E) :
    layeredDigitSum S n (prefixProfile j 1) E = partitionValue W (reduce2 p j ∘ E) := by
  rw [layered_digit_sum_step_profile S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have hRenamed : Uniform2 (reduce2 p j ∘ E) := FiniteBound.nondegenerate_reduce_of_le hj hE
  rw [show ZeroEstimates.cut2 p 1 = intervalIndicator p from rfl, ← S.up_level_eq_level le_rfl hj]
  change S.G (intervalIndicator p) j j (reduce2 p j ∘ E) = partitionValue W (reduce2 p j ∘ E)
  have hpf := supportedWeight_intervalIndicator (p := p)
  have hWindowEq : weightInner p (intervalIndicator p) (intervalIndicator p) = weightMass p (intervalIndicator p) := by
    simp only [weightInner, weightMass]
    congr 1
    funext μ
    simp only [intervalIndicator, Set.indicator]
    split_ifs <;> simp
  have hLogIntegral : weightMass p (intervalIndicator p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂logMeasure p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 ProjectionDecomposition.log_measure_compl_Ico_eq_zero
    have h2 := ProjectionDecomposition.ae_not_mem_countable_log_measure (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂logMeasure p, (intervalIndicator p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have hMuMem : μ ∈ admissibleInterval p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [intervalIndicator, Set.indicator_of_mem hMuMem]
    simp only [weightMass]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.measure_eq_log_measure (by have := S.hSevenLeP4; omega)]
    exact D.measure_finite_support_and_mass.2.2
  have hd : dist (S.G (intervalIndicator p) j j (reduce2 p j ∘ E)) (partitionValue W (reduce2 p j ∘ E)) ^ 2 = 0 := by
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self,
      show pairing2 (S.G (intervalIndicator p) j j (reduce2 p j ∘ E)) (S.G (intervalIndicator p) j j (reduce2 p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl hRenamed,
      inner_comm (S.G (intervalIndicator p) j j (reduce2 p j ∘ E)) (partitionValue W (reduce2 p j ∘ E)), S.gram_partition_element_level hpf le_rfl hRenamed,
      normFromZero_partitionElement_sq hRenamed.1, hRenamed.H, ZMod.card, Nat.cast_pow, Real.log_pow, hWindowEq, hLogIntegral, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem gram_layered_digit_sum_nonneg (ha : IsDecreasingProfile n a) (hE : Uniform2 E) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 (layeredDigitSum S n a E) u := by
  rw [inner_comm]
  refine le_trans ?_ (sum_inner_le_inner_finset_box_sum u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [inner_comm]
  have hj := Finset.mem_range.1 hm
  exact gram_nonneg_of_le_self (S.equivariant_polar_family_level (isWindowWeight_digitDiff ha m) hj) (S.level_mono_weight_and_index (isWindowWeight_digitDiff ha m) (isWindowWeight_digitDiff ha m) le_rfl le_rfl hj) hE hu

end ZeroEstimates.Cone
