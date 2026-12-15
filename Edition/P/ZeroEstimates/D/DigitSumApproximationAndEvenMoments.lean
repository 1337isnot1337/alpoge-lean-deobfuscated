/- Reading edition
Relates layered digit sums to weighted digit sums by controlled approximation and bounds
even moments of finite coordinate sums using double factorials.
-/

module
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.PrimeCoordinates.I.IndependentDigitSumApproximation
public import P.PrimeCoordinates.W.WeightedSupportSumMomentBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ProfileLayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

theorem cone_construction_compatible (ha : IsDecreasingProfile n a) (hE : Uniform2 E) :
    PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E) (layeredDigitSum S n a E) (weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hWeightAux⟩ := ha
  have hp : 3 ≤ p := by have := S.hScaledBound8; omega
  have hγ : ∀ m, isWindowWeight p (windowedProfileDifference p a m) := fun m =>
    ProfileLayerDecomposition.is_window_weight_cut_out ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have hLowAdmissible : ∀ m i, isAdmissibleWeight p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact isAdmissibleWeight.const (p := p) 0
  obtain ⟨representative, hkMul, -⟩ := Uniform2.exists_representative_of_blocks hE (FiniteProbability.indep_const_unit hE.1)
  obtain ⟨hOpposite, -, -, hDigitAux, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hkMul
  have hStructureE := (S.generator_cone_flat_polar_fixed hE).1
  have hDigitCombination := DigitCombination.digitSumSet_flat (D := D) hE
  have hGMemCone : ∀ m, m < n → S.G (windowedProfileDifference p a m) n (m + 1) E ∈ {x | Cone (S.coneGenerators n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have hLowSumMem : ∀ m, weighted_digit_sum_mem D n (low p a m) E ∈ DigitCombination.digitSumSet D E := fun m => ⟨_, hLowAdmissible m, rfl⟩
  have hGramGEq : ∀ k m, m < k → k < n → pairing2 (S.G (windowedProfileDifference p a k) n (k + 1) E) (S.G (windowedProfileDifference p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * logInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) := by
    intro k m hMKLe hUpper13
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have hGramLowSumsEq : ∀ k m, m < k → k < n → pairing2 (weighted_digit_sum_mem D n (low p a k) E) (weighted_digit_sum_mem D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * logInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) := by
    intro k m hMKLe hUpper13
    rw [(weighted_digit_sum_linear_and_gram (D := D) (hLowAdmissible k) (hLowAdmissible m) 1 hE).2.2]
    have hLowProductIntegral : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then logInner p (windowedProfileDifference p a k) (windowedProfileDifference p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [logInner, WeightedSupportSystem.measure_eq_canonical D hp]
    rw [Finset.sum_congr rfl hLowProductIntegral, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E)
      (coneSum (Finset.range k) fun m => S.G (windowedProfileDifference p a m) n (m + 1) E)
      (coneSum (Finset.range k) fun m => weighted_digit_sum_mem D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, DigitPartitionGeometry.finsetBoxSum_empty]; exact ControlledApprox.refl2 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, Filtration2.CancelsOnSteps (prefixPartitionSum W n E) (oppositeDigitSum W n representative E)
          (coneSum (Finset.range j) fun m => weighted_digit_sum_mem D n (low p a m) E) := fun j => by
        rw [DigitCombination.box_sum_weighted_digit_sums (D := D) hE _ fun q i => hLowAdmissible q i]
        exact hDigitAux _ fun i => by rw [Finset.sum_apply]; exact admissible_sum _ fun q => hLowAdmissible q i
      have hGramPartialSumLe : pairing2 (coneSum (Finset.range k) fun m => weighted_digit_sum_mem D n (low p a m) E) (weighted_digit_sum_mem D n (low p a k) E) ≤
          pairing2 (coneSum (Finset.range k) fun m => S.G (windowedProfileDifference p a m) n (m + 1) E) (S.G (windowedProfileDifference p a k) n (k + 1) E) := by
        rw [inner_comm, inner_comm (coneSum _ _), (range_box_sum_mem_and_gram hDigitCombination (hLowSumMem k) k fun i _ => hLowSumMem i).2,
          (range_box_sum_mem_and_gram hStructureE (hGMemCone k (by omega)) k fun i hi => hGMemCone i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [hGramLowSumsEq k m hm (by omega), hGramGEq k m hm (by omega)])
      rw [DigitPartitionGeometry.box_sum_range_succ hStructureE fun i hi => hGMemCone i (by omega),
        DigitPartitionGeometry.box_sum_range_succ hDigitCombination fun i _ => hLowSumMem i]
      have hk' : PrimeCoordinates.ControlledApprox (prefixPartitionSum W n E) (S.G (windowedProfileDifference p a k) n (k + 1) E) (weighted_digit_sum_mem D n (low p a k) E) :=
        S.generator_controlled_by_digit_sum (hγ k) (by omega) hE
      exact (gram_le_and_approx_box_of_approx hOpposite (hY k) (hDigitAux _ (hLowAdmissible k)) (ih (by omega)) hk').2 hGramPartialSumLe
  have hsum : (coneSum (Finset.range n) fun m => weighted_digit_sum_mem D n (low p a m) E) =
      weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (a i)) E := by
    rw [DigitCombination.box_sum_weighted_digit_sums (D := D) hE _ fun q i => hLowAdmissible q i]
    refine DigitCombination.weighted_digit_sum_congr (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_low_eq hanti hWeightAux hi μ
  rw [← hsum]
  exact key n le_rfl

theorem gaussian_moment_bound (hA : ∀ α, IsDecreasingProfile n (A α)) (hF : Uniform2 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (coneSum2 S n A F).extendedGroupLaw ∧
      ∫ t, t ^ (2 * k) ∂(coneSum2 S n A F).extendedGroupLaw ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm2 (coneSum2 S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.hScaledBound8; omega
  let E : σ → SampleDomain → ZMod (p ^ n) := fun α ω => F ω α
  have hE : Uniform2 fun ω α => E α ω := hF
  obtain ⟨hNondegFamily, hind⟩ := nondegenerate_family_iff.1 hE
  have hCutOutAdmissible : ∀ α i, isAdmissibleWeight p (ZeroEstimates.cut2 p (A α i)) := fun α i =>
    (ProfileLayerDecomposition.is_window_weight_cut_out ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have hFieldRelation : ∀ α, PrimeCoordinates.ControlledApprox (prefixPartitionSum W n (E α)) (layeredDigitSum S n (A α) (E α))
      (weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) := fun α => cone_construction_compatible S (hA α) (hNondegFamily α)
  have hdx := fun α => ControlledApprox.slotCompression (D := D) (hNondegFamily α) hp (hCutOutAdmissible α) (hFieldRelation α)
  have hdy := fun α => ControlledApprox.slotCompression (D := D) (hNondegFamily α) hp (hCutOutAdmissible α)
    (ControlledApprox.refl2 (prefixPartitionSum W n (E α)) (weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)))
  have hN := controlled_approx_box_sum (x := fun α => layeredDigitSum S n (A α) (E α))
    (y := fun α => weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) (V := fun α => prefixPartitionSum W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (equivariant_polar_layered_digit_sum S (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hNondegFamily α)⟩)
    (fun α => ⟨(weighted_digit_sum_symmetric (D := D) (j := n) (hCutOutAdmissible α)).outputNode _ (hNondegFamily α),
      (weighted_digit_sum_symmetric (D := D) (j := n) (hCutOutAdmissible α)).eqv.perm_apply_eq_of_fixes_torsion (hNondegFamily α)⟩)
    (fun α => prefix_sum_fixed_polar_and_stabilized (W := W) (hNondegFamily α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) hFieldRelation
  obtain ⟨𝒦, hKMem⟩ := exists_digit_flat_subcone D hE
  have hb : ∀ α, ∀ i < n, D.digitPartition (ZeroEstimates.cut2 p (A α i)) (slotCompression p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    hKMem.digitPartition (hCutOutAdmissible α i) α i hi
  have hY : (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) =
      D.weightedSum7 (fun q : σ × Fin n => ZeroEstimates.cut2 p (A q.1 q.2)) (fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) := by
    have hFlatUniv := finset_box_sum_product hKMem.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.digitPartition (ZeroEstimates.cut2 p (A q.1 q.2)) (slotCompression p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at hFlatUniv
    unfold WeightedSupportSystem.weightedSum7
    rw [hFlatUniv]
    refine DigitPartitionGeometry.finsetBoxSum_congr fun α _ => ?_
    exact DigitPartitionGeometry.box_sum_range_eq_fin hKMem.flat (hb α)
  have hU : Uniform2 fun ω (q : σ × Fin n) => (slotCompression p q.2 ∘ E q.1) ω := DigitCombination.nondegenerate_digit_family hE
  have hsub : HasGaussianMoments (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (fun i => ZeroEstimates.cut2 p (A α i)) (E α)) := by
    rw [hY]
    exact WeightedSupportSystem.support_sum_has_gaussian_moments D (γ := fun q : σ × Fin n => ZeroEstimates.cut2 p (A q.1 q.2)) (fun q => hCutOutAdmissible q.1 q.2)
      (E := fun q : σ × Fin n => slotCompression p q.2 ∘ E q.1) hU hp
  obtain ⟨hNAux, hNProperty, -⟩ := hN.extendedGroupLaw
  have hk := hsub k
  rw [← hNAux, ← hNProperty] at hk
  exact hk

end ZeroEstimates.Cone
