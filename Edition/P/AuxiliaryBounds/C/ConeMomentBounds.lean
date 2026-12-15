/- Reading edition
Establishes a compatibility relation for cone constructions from decreasing profiles and
nondegenerate maps, and bounds even moments of the extended group law by double factorials
times norm powers.
-/

module
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.P.ProfileDifferencesAndFlatConeSums
public import P.AuxiliaryBounds.B.BoxSumControlledApproximation
public import P.AuxiliaryBounds.W.WeightedSupportSumGaussianMoments

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ProfileLayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

theorem cone_construction_compatible (ha : IsDecreasingProfile n a) (hE : Uniform2 E) :
    PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E) (layeredDigitSum S n a E) (digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hWeightAux⟩ := ha
  have hp : 3 ≤ p := by have := S.hSevenLeP4; omega
  have hγ : ∀ m, SupportedWeight p (windowedProfileDifference p a m) := fun m =>
    ProfileLayerDecomposition.is_window_weight_cut_out ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have hLowAdmissible : ∀ m i, isAdmissibleWeight p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact isAdmissibleWeight.const (p := p) 0
  obtain ⟨representative, hkMul, -⟩ := Uniform2.exists_representative_of_blocks hE (FiniteProbability.indep_const_unit hE.1)
  obtain ⟨hOpposite, -, -, hDigitAux, -⟩ := prefix_sum_opposite_and_cancellation (D := D) hE hkMul
  have hStructureE := (S.generator_cone_flat_polar_and_fixed hE).1
  have hDigitCombination := ExpansionData2.flat_subcone_weighted_digit_cone (D := D) hE
  have hGMemCone : ∀ m, m < n → S.G (windowedProfileDifference p a m) n (m + 1) E ∈ {x | Cone (S.generators2 n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have hLowSumMem : ∀ m, digitWeightedSum D n (low p a m) E ∈ ExpansionData2.weightedDigitCone D E := fun m => ⟨_, hLowAdmissible m, rfl⟩
  have hGramGEq : ∀ k m, m < k → k < n → pairing2 (S.G (windowedProfileDifference p a k) n (k + 1) E) (S.G (windowedProfileDifference p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * weightInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) := by
    intro k m hNe21 hUpper13
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have hGramLowSumsEq : ∀ k m, m < k → k < n → pairing2 (digitWeightedSum D n (low p a k) E) (digitWeightedSum D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * weightInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) := by
    intro k m hNe21 hUpper13
    rw [(weighted_digit_sum_add_smul_gram (D := D) (hLowAdmissible k) (hLowAdmissible m) 1 hE).2.2]
    have hLowProductIntegral : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then weightInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [weightInner, WeightedSupportData.measure_eq_log_measure D hp]
    rw [Finset.sum_congr rfl hLowProductIntegral, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E)
      (coneSum (Finset.range k) fun m => S.G (windowedProfileDifference p a m) n (m + 1) E)
      (coneSum (Finset.range k) fun m => digitWeightedSum D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, DigitPartitionGeometry.finsetBoxSum_empty]; exact ControlledApprox.refl2 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, Filtration2.CancelsOnSteps (prefixPartitionSum W n E) (oppositePrefixSum W n representative E)
          (coneSum (Finset.range j) fun m => digitWeightedSum D n (low p a m) E) := fun j => by
        rw [ExpansionData2.finset_box_sum_weighted_digit_sum (D := D) hE _ fun q i => hLowAdmissible q i]
        exact hDigitAux _ fun i => by rw [Finset.sum_apply]; exact admissible_sum _ fun q => hLowAdmissible q i
      have hGramPartialSumLe : pairing2 (coneSum (Finset.range k) fun m => digitWeightedSum D n (low p a m) E) (digitWeightedSum D n (low p a k) E) ≤
          pairing2 (coneSum (Finset.range k) fun m => S.G (windowedProfileDifference p a m) n (m + 1) E) (S.G (windowedProfileDifference p a k) n (k + 1) E) := by
        rw [inner_comm, inner_comm (coneSum _ _), (range_box_sum_mem_and_gram hDigitCombination (hLowSumMem k) k fun i _ => hLowSumMem i).2,
          (range_box_sum_mem_and_gram hStructureE (hGMemCone k (by omega)) k fun i hi => hGMemCone i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [hGramLowSumsEq k m hm (by omega), hGramGEq k m hm (by omega)])
      rw [DigitPartitionGeometry.box_sum_range_succ hStructureE fun i hi => hGMemCone i (by omega),
        DigitPartitionGeometry.box_sum_range_succ hDigitCombination fun i _ => hLowSumMem i]
      have hk' : PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E) (S.G (windowedProfileDifference p a k) n (k + 1) E) (digitWeightedSum D n (low p a k) E) :=
        S.controlled_approx_level_low_digit_sum (hγ k) (by omega) hE
      exact (gram_le_and_approx_box_of_approx hOpposite (hY k) (hDigitAux _ (hLowAdmissible k)) (ih (by omega)) hk').2 hGramPartialSumLe
  have hsum : (coneSum (Finset.range n) fun m => digitWeightedSum D n (low p a m) E) =
      digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (a i)) E := by
    rw [ExpansionData2.finset_box_sum_weighted_digit_sum (D := D) hE _ fun q i => hLowAdmissible q i]
    refine ExpansionData2.weighted_digit_sum_congr (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_low_eq hanti hWeightAux hi μ
  rw [← hsum]
  exact key n le_rfl

theorem gaussian_moment_bound2 (hA : ∀ α, IsDecreasingProfile n (A α)) (hF : Uniform2 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (coneSum2 S n A F).extendedGroupLaw ∧
      ∫ t, t ^ (2 * k) ∂(coneSum2 S n A F).extendedGroupLaw ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm2 (coneSum2 S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.hSevenLeP4; omega
  let E : σ → SampleDomain → ZMod (p ^ n) := fun α ω => F ω α
  have hE : Uniform2 fun ω α => E α ω := hF
  obtain ⟨hNondegFamily, hind⟩ := nondegenerate_family_iff.1 hE
  have hCutOutAdmissible : ∀ α i, isAdmissibleWeight p (ZeroEstimates.cut2 p (A α i)) := fun α i =>
    (ProfileLayerDecomposition.is_window_weight_cut_out ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have hFieldRelation : ∀ α, PrimeCoordinates.ControlledApprox (prefixPartitionSum W n (E α)) (layeredDigitSum S n (A α) (E α))
      (digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) := fun α => cone_construction_compatible S (hA α) (hNondegFamily α)
  have hdx := fun α => ControlledApprox.slotCompression (D := D) (hNondegFamily α) hp (hCutOutAdmissible α) (hFieldRelation α)
  have hdy := fun α => ControlledApprox.slotCompression (D := D) (hNondegFamily α) hp (hCutOutAdmissible α)
    (ControlledApprox.refl2 (prefixPartitionSum W n (E α)) (digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)))
  have hN := controlled_approx_finset_box_sum (x := fun α => layeredDigitSum S n (A α) (E α))
    (y := fun α => digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) (V := fun α => prefixPartitionSum W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hNondegFamily α)⟩)
    (fun α => ⟨(equivariant_polar_weighted_digit_sum (D := D) (j := n) (hCutOutAdmissible α)).outputNode _ (hNondegFamily α),
      (equivariant_polar_weighted_digit_sum (D := D) (j := n) (hCutOutAdmissible α)).eqv.perm_apply_eq_of_fixes_torsion (hNondegFamily α)⟩)
    (fun α => prefix_partition_sum_polar_and_fixed (W := W) (hNondegFamily α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) hFieldRelation
  obtain ⟨𝒦, hKMem⟩ := exists_digit_support_flat D hE
  have hb : ∀ α, ∀ i < n, D.digitCone (ZeroEstimates.cut2 p (A α i)) (slotCompression p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    hKMem.digitCone (hCutOutAdmissible α i) α i hi
  have hY : (coneSum Finset.univ fun α => digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) =
      D.weightedSum8 (fun q : σ × Fin n => ZeroEstimates.cut2 p (A q.1 q.2)) (fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) := by
    have hFlatUniv := finset_box_sum_product hKMem.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.digitCone (ZeroEstimates.cut2 p (A q.1 q.2)) (slotCompression p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at hFlatUniv
    unfold WeightedSupportData.weightedSum8
    rw [hFlatUniv]
    refine DigitPartitionGeometry.finsetBoxSum_congr fun α _ => ?_
    exact DigitPartitionGeometry.box_sum_range_eq_fin hKMem.flat (hb α)
  have hU : Uniform2 fun ω (q : σ × Fin n) => (slotCompression p q.2 ∘ E q.1) ω := ExpansionData2.nondegenerate_digit_family hE
  have hsub : HasGaussianMoments (coneSum Finset.univ fun α => digitWeightedSum D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) := by
    rw [hY]
    exact WeightedSupportData.has_gaussian_moments_weighted_support_sum D (γ := fun q : σ × Fin n => ZeroEstimates.cut2 p (A q.1 q.2)) (fun q => hCutOutAdmissible q.1 q.2)
      (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) hU hp
  obtain ⟨hNAux, hNProperty, -⟩ := hN.extendedGroupLaw
  have hk := hsub k
  rw [← hNAux, ← hNProperty] at hk
  exact hk

end ZeroEstimates.Cone
