/- Reading edition
Defines coordinate and digit pair corrections and the shifted pair model, proves support
and determinacy lemmas, and derives controlled approximation and averaging bounds from the
pairing box structure.
-/

module

public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (prefix_congr exists_expansions_of_joint supported_on_joint controlled_smul jointPartition on_of_fixed)
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (orthogonal_top_neg)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (prefixBarycenter asymptotic_dist_le_dist asymptotic_dist_nonneg asymptotic_dist_triangle gram_partitionElement_of_coarser gram_le_add_asymptotic_dist_mul_norm)
export _root_.AuxiliaryTheory.PrimeCoordinates (norm_sq_add_asymptotic_dist_sq_le)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

abbrev evenBasisPair (p j a b : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pair2 (evenBasisForm p j a) (evenBasisForm p j b)

def pairDigitVectors (p j a b : ℕ) [Fact p.Prime] : SampleDomain → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (digitsEquiv p (j + 1)) (digitsEquiv p (j + 1)) ∘ evenBasisPair p j a b

def jointPairPartition (W : ResidueClosureModel p) (j m m' : ℕ) : W.M.F :=
  jointPartition W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m') (evenBasisPair p j 0 1) (evenBasisPair p j m m')

def jointDigitPartition (W : ResidueClosureModel p) (j m m' : ℕ) : W.M.F :=
  jointPartition W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m') (pairDigitVectors p j 0 1) (pairDigitVectors p j m m')

def shiftedJointPartition (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • jointPairPartition W j (2 * i + 2) (2 * i + 3)

def basePairPrefixSum (W : ResidueClosureModel p) (j : ℕ) : W.M.F := prefixPartitionSum W (j + 1) (evenBasisForm p j 0) ⊞₂ prefixPartitionSum W (j + 1) (evenBasisForm p j 1)

theorem generalPosition_pairDigitVectors {a b : ℕ} (h : a ≠ b) : GeneralPosition2 (pairDigitIndices p j a b) (pairDigitVectors p j a b) := by
  unfold pairDigitVectors
  exact (generalPosition_pair_evenBasisForm h).comp_bijective2 ((digitsEquiv p (j + 1)).bijective.prodMap (digitsEquiv p (j + 1)).bijective)

theorem vectorTimesRow_digitVectorSum_pair (D : WeightedSupportData W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    vectorTimesRow (digitWeightContribution2 D γ) (digitWeightContribution2 D γ') (pairDigitVectors p j a b) =
      digitWeightedSum D (j + 1) γ (evenBasisForm p j a) ⊞₂ digitWeightedSum D (j + 1) γ' (evenBasisForm p j b) := by
  simp only [vectorTimesRow, digitWeightContribution2, pairDigitVectors]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem pairDigitIndices_subset_initialCoordSet {a b d : ℕ} (ha : a < d) (hb : b < d) :
    pairDigitIndices p j a b ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d := by
  intro x hx
  simp only [pairDigitIndices, initialCoordSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem nondegenerate_pair_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : SampleDomain → Γ} (h : Uniform2 (pair2 e e')) :
    Uniform2 (pair2 (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact nondegenerate_comp_bijective h hf

private theorem determinedBy_pair_map {A B C : Type} {a : SampleDomain → A} {b : SampleDomain → B} (f : A → B → C) :
    determinedBy (fun ω => f (a ω) (b ω)) (pair2 a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem supportedOn_of_determinedBy_pair {Z : SampleDomain → ZMod (p ^ (j + 1))} (hDataZ : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : determinedBy Z (pair2 (evenBasisForm p j a) (evenBasisForm p j b))) : SupportedOn (pairDigitIndices p j a b) (partitionValue W Z) :=
  ((partitionElement_fixedByStabilizer hDataZ).mono h).supported_on_of_depends_on (generalPosition_pair_evenBasisForm hab).dependsOn

private theorem determinedBy_digitLinearCombination (c c' : ZMod p) (a b : ℕ) :
    determinedBy (digitLinearCombination2 c c' (evenBasisForm p j a) (evenBasisForm p j b)) (pair2 (evenBasisForm p j a) (evenBasisForm p j b)) :=
  determinedBy_pair_map fun x y => (digitsEquiv p (j + 1)).symm (c • digitsEquiv p (j + 1) x + c' • digitsEquiv p (j + 1) y)

private theorem pairDigitVectors_determinedBy_pair (a b : ℕ) : determinedBy (pairDigitVectors p j a b) (evenBasisPair p j a b) := by
  unfold pairDigitVectors; exact determined_comp _ _

private theorem determinedBy_pairDigitVectors (a b : ℕ) : determinedBy (evenBasisPair p j a b) (pairDigitVectors p j a b) := fun ω ω' h => by
  simpa [pairDigitVectors] using congrArg (Prod.map (digitsEquiv p (j + 1)).symm (digitsEquiv p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ targetElement : W.M.F}

private theorem partitionElement_pairDigits_eq_weightedSum (D : WeightedSupportData W) : partitionValue W (pairDigitVectors p j 0 1) =
    digitWeightedSum D (j + 1) (fun _ => 1) (evenBasisForm p j 0) ⊞₂ digitWeightedSum D (j + 1) (fun _ => 1) (evenBasisForm p j 1) := by
  rw [weighted_digit_sum_one_eq_partition (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts, weighted_digit_sum_one_eq_partition (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts,
    ← ((generalPosition_evenBasisForm 0).linear_independent_of_cover (generalPosition_evenBasisForm 1)
      (Finset.disjoint_singleton.2 (evenDigitIndex_inj.not.2 zero_ne_one)) |> partitionElement_pair_of_indep).1]
  exact partitionElement_eq_of_refines (pairDigitVectors_determinedBy_pair 0 1) (determinedBy_pairDigitVectors 0 1)

theorem ShearReductionData.cancelsOnSteps_pairSum (R : ShearReductionData W j d Ξ targetElement) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Filtration2.CancelsOnSteps Ξ targetElement (partitionValue W (digitLinearCombination2 1 1 (evenBasisForm p j a) (evenBasisForm p j b))) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  have hU : Uniform2 (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j a) (evenBasisForm p j b)) :=
    (nondegenerate_prod_components_indep (nondegenerate_pair_digitLinearCombination one_ne_zero 1 (generalPosition_pair_evenBasisForm hab).exists_uniform_multiplier_of_lifts)).1
  have h := R.slotCompression D (fun _ => 1) (fun _ => isAdmissibleWeight.const 1) _ hU fun i hi => by
    rw [slotCompression_digitLinearCombination 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [weighted_digit_sum_one_eq_partition hU] at h

omit [W.IsDense] in
theorem ShearReductionData.cancelsOnSteps_digitWeightedSum (R : ShearReductionData W j d Ξ targetElement) (D : WeightedSupportData W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, isAdmissibleWeight p (γ i)) {a : ℕ}
    (ha : a < d) : Filtration2.CancelsOnSteps Ξ targetElement (digitWeightedSum D (j + 1) γ (evenBasisForm p j a)) := by
  refine R.slotCompression D γ hγ _ (generalPosition_evenBasisForm a).exists_uniform_multiplier_of_lifts fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem ShearReductionData.controlledApprox_pair_of_shearReduction (R : ShearReductionData W j d Ξ targetElement) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    ControlledApprox Ξ (partitionValue W fun ω => evenBasisForm p j a ω + evenBasisForm p j b ω) (partitionValue W (digitLinearCombination2 1 1 (evenBasisForm p j a) (evenBasisForm p j b))) := by
  have hU := (generalPosition_pair_evenBasisForm (p := p) (j := j) hab).exists_uniform_multiplier_of_lifts
  have hP : Uniform2 (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j a) (evenBasisForm p j b)) :=
      (nondegenerate_prod_components_indep (nondegenerate_pair_digitLinearCombination one_ne_zero 1 hU)).1
  have hS : Uniform2 fun ω => evenBasisForm p j a ω + evenBasisForm p j b ω := (nondegenerate_prod_components_indep (nondegenerate_pair_add_left hU)).1
  unfold ControlledApprox
  rw [R.two a ha b hb hab _ _ (supportedOn_of_determinedBy_pair hS.1 hab (determinedBy_pair_map (· + ·)))
    (supportedOn_of_determinedBy_pair hP.1 hab (determinedBy_digitLinearCombination 1 1 a b))]
  exact controlledApprox_pair_sum hp hU

theorem ShearReductionData.controlledApprox_jointPartition_step (R : ShearReductionData W j d Ξ targetElement) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : Invariant2 (evenBasisPair p j 0 1) u) (hb : Invariant2 (evenBasisPair p j 0 1) b) (hCancels8 : Filtration2.CancelsOnSteps Ξ targetElement b)
    (controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) u b) (θ : ℝ≥0) :
    ControlledApprox Ξ (u ⊞₂ θ • jointPairPartition W j m m') (b ⊞₂ θ • jointDigitPartition W j m m') ∧
      Filtration2.CancelsOnSteps Ξ targetElement (b ⊞₂ θ • jointDigitPartition W j m m') := by
  obtain ⟨hMPos, hMLe, hmm⟩ := hm
  obtain ⟨hMulLe, hdLe⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (pairDigitIndices p j 0 1) (pairDigitIndices p j m m') := disjoint_pairDigitIndices (by omega)
  have hCancelsUnion : Filtration2.CancelsOnSteps Ξ targetElement (indexElement W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m')) :=
    R.neg _ (Finset.union_subset (pairDigitIndices_subset_initialCoordSet d0 d1) (pairDigitIndices_subset_initialCoordSet hMulLe hdLe))
  have hEquiv := flat_cancels_on_steps R.of_equiv2
  have i0 := (generalPosition_pair_evenBasisForm (p := p) (j := j) (show 0 ≠ m by omega)).linear_independent_of_cover
      (generalPosition_pair_evenBasisForm (show 1 ≠ m' by omega))
    (disjoint_pairDigitIndices (by omega))
  have hSumIndep : Indep (fun ω => evenBasisForm p j 0 ω + evenBasisForm p j m ω) (fun ω => evenBasisForm p j 1 ω + evenBasisForm p j m' ω) :=
    i0.mono (determinedBy_pair_map (· + ·)) (determinedBy_pair_map (· + ·))
  have hLinIndep : Indep (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j 0) (evenBasisForm p j m))
      (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j 1) (evenBasisForm p j m')) :=
    i0.mono (determinedBy_digitLinearCombination 1 1 0 m) (determinedBy_digitLinearCombination 1 1 1 m')
  have hInputSumEq : partitionValue W (fun ω => evenBasisPair p j 0 1 ω + evenBasisPair p j m m' ω) =
      partitionValue W (fun ω => evenBasisForm p j 0 ω + evenBasisForm p j m ω) ⊞₂ partitionValue W (fun ω => evenBasisForm p j 1 ω + evenBasisForm p j m' ω) :=
    (partitionElement_pair_of_indep hSumIndep).1
  have hDigitSumEq : partitionValue W (fun ω => pairDigitVectors p j 0 1 ω + pairDigitVectors p j m m' ω) =
      partitionValue W (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j 0) (evenBasisForm p j m)) ⊞₂
        partitionValue W (digitLinearCombination2 (1 : ZMod p) 1 (evenBasisForm p j 1) (evenBasisForm p j m')) := by
    rw [← (partitionElement_pair_of_indep hLinIndep).1]
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (digitsEquiv p (j + 1)) (digitsEquiv p (j + 1))) h;
        have e := congrArg (Prod.map (digitsEquiv p (j + 1)).symm (digitsEquiv p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [digitLinearCombination2, pairDigitVectors] using congrArg Prod.fst e)
        (by simpa [digitLinearCombination2, pairDigitVectors] using congrArg Prod.snd e)
  have hDigitCancels : Filtration2.CancelsOnSteps Ξ targetElement (partitionValue W (fun ω => pairDigitVectors p j 0 1 ω + pairDigitVectors p j m m' ω)) :=
    hDigitSumEq ▸ hEquiv.box _ (R.cancelsOnSteps_pairSum d0 hMulLe (by omega)) _ (R.cancelsOnSteps_pairSum d1 hdLe (by omega))
  have hApprox : ControlledApprox Ξ (partitionValue W (fun ω => evenBasisPair p j 0 1 ω + evenBasisPair p j m m' ω))
      (partitionValue W (fun ω => pairDigitVectors p j 0 1 ω + pairDigitVectors p j m m' ω)) := by
    rw [hInputSumEq, hDigitSumEq]
    refine (gram_le_and_approx_box_of_approx R.of_equiv2 (R.cancelsOnSteps_pairSum d0 hMulLe (by omega)) (R.cancelsOnSteps_pairSum d1 hdLe (by omega))
      (R.controlledApprox_pair_of_shearReduction hp d0 hMulLe (by omega)) (R.controlledApprox_pair_of_shearReduction hp d1 hdLe (by omega))).2 (le_of_eq ?_)
    rw [(partitionElement_pair_of_indep hSumIndep).2, (partitionElement_pair_of_indep hLinIndep).2]
  have hI := generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one
  have hPairLoc := hI.pair2 (generalPosition_pair_evenBasisForm hmm) hIJ
  have hLocMap : ∀ {Γ : Type} {Z : SampleDomain → Γ}, Loc Z →
      determinedBy Z (pair2 (evenBasisPair p j 0 1) (evenBasisPair p j m m')) →
      pairing2 (partitionValue W Z) (indexElement W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m')) = -norm2 (partitionValue W Z) ^ 2 := by
    intro Γ Z hDataZ hf
    have hon : (SignedDigitExpansion.copySupport (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m')).On2 (partitionValue W Z) :=
      on_of_fixed hPairLoc.is ((partitionElement_fixedByStabilizer hDataZ).mono hf)
    have := orthogonal_top_neg hon
    rw [hPairLoc.is.top (W := W), copySupport_neg] at this
    rw [normFromZero_partitionElement_sq (W := W) hDataZ, ← gram_partitionElement_of_coarser (W := W) hPairLoc.exists_uniform_multiplier_of_lifts.1 hf]
    unfold MetricCone.Orthogonal2 at this
    linarith [MetricCone.inner_comm (partitionValue W Z) (indexElement W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j m m')),
      MetricCone.inner_comm (partitionValue W Z) (partitionValue W (pair2 (evenBasisPair p j 0 1) (evenBasisPair p j m m')))]
  have hSumLoc : Loc fun ω => evenBasisPair p j 0 1 ω + evenBasisPair p j m m' ω := hPairLoc.exists_uniform_multiplier_of_lifts.1.of_determined (determinedBy_pair_map (· + ·))
  have hDetermined : determinedBy (fun ω => pairDigitVectors p j 0 1 ω + pairDigitVectors p j m m' ω) (pair2 (evenBasisPair p j 0 1) (evenBasisPair p j m m')) :=
    determinedBy_pair_map fun x y =>
      Prod.map (digitsEquiv p (j + 1)) (digitsEquiv p (j + 1)) x + Prod.map (digitsEquiv p (j + 1)) (digitsEquiv p (j + 1)) y
  have hApproxBlock : ControlledApprox Ξ (jointPairPartition W j m m') (jointDigitPartition W j m m') := by
    refine (gram_le_and_approx_box_of_approx R.of_equiv2 hDigitCancels hCancelsUnion hApprox (controlled_refl _ _)).2 (le_of_eq ?_)
    rw [hLocMap (hPairLoc.exists_uniform_multiplier_of_lifts.1.of_determined hDetermined) hDetermined, hLocMap hSumLoc (determinedBy_pair_map (· + ·)), hApprox.extendedGroupLaw.2.1]
  have hCancelsBlock : Filtration2.CancelsOnSteps Ξ targetElement (jointDigitPartition W j m m') := hEquiv.box _ hDigitCancels _ hCancelsUnion
  have hApproxUB : ControlledApprox Ξ u b := by
    unfold ControlledApprox; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.supported_on_of_depends_on hI.dependsOn) (hb.supported_on_of_depends_on hI.dependsOn)]
  have hPartEq : partitionValue W (pairDigitVectors p j 0 1) = partitionValue W (evenBasisPair p j 0 1) := partitionElement_eq_of_refines (pairDigitVectors_determinedBy_pair 0 1) (determinedBy_pairDigitVectors 0 1)
  have hInputCancels : Filtration2.CancelsOnSteps Ξ targetElement (partitionValue W (evenBasisPair p j 0 1)) := by
    obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
    rw [← hPartEq, partitionElement_pairDigits_eq_weightedSum D]
    exact hEquiv.box _ (R.cancelsOnSteps_digitWeightedSum D (fun _ => isAdmissibleWeight.const 1) d0) _
        (R.cancelsOnSteps_digitWeightedSum D (fun _ => isAdmissibleWeight.const 1) d1)
  have hKey := gram_le_add_asymptotic_dist_mul_norm R.of_equiv2 hCancels8 hInputCancels (x := u)
  rw [show asymptoticDist Ξ u b = 0 from hApproxUB, zero_mul, add_zero] at hKey
  obtain ⟨B, hB, hBSpec⟩ := (exists_expansions_of_joint (W := W) hI (generalPosition_pair_evenBasisForm hmm) hIJ).1
  obtain ⟨B', hB', hBPrimeSpec⟩ := (exists_expansions_of_joint (W := W) (generalPosition_pairDigitVectors zero_ne_one) (generalPosition_pairDigitVectors hmm) hIJ).1
  have hFixedB : Invariant2 (pairDigitVectors p j 0 1) b := hb.mono (determinedBy_pairDigitVectors 0 1)
  have pu := orthogonal_top_neg (on_of_fixed hB hu)
  have pb := orthogonal_top_neg (on_of_fixed hB' hFixedB)
  unfold MetricCone.Orthogonal2 at pu pb
  rw [hB.top, hBSpec] at pu
  rw [hB'.top, hBPrimeSpec, hPartEq] at pb
  refine ⟨(gram_le_and_approx_box_of_approx R.of_equiv2 hCancels8 (hEquiv.smul θ _ hCancelsBlock) hApproxUB (controlled_smul hApproxBlock θ)).2 ?_,
    hEquiv.box _ hCancels8 _ (hEquiv.smul θ _ hCancelsBlock)⟩
  rw [MetricCone.inner_smul_right2, MetricCone.inner_smul_right2]
  exact mul_le_mul_of_nonneg_left (by unfold jointPairPartition jointDigitPartition; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem supportedOn_shiftedJointPartition {u : W.M.F} (hu : Invariant2 (evenBasisPair p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    SupportedOn (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j (2 * i + 2) (2 * i + 3)) (shiftedJointPartition j θ u i) := by
  have C := (supported_on_closed_subcone (X := W.M.F) (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.supported_on_of_depends_on (generalPosition_pair_evenBasisForm (by omega)).dependsOn).mono Finset.subset_union_left) _
    (C.smul θ _ (supported_on_joint (generalPosition_pair_evenBasisForm (by omega)) (generalPosition_pair_evenBasisForm (by omega))
      (disjoint_pairDigitIndices (by omega))))

theorem model_integral_le_pow (D : WeightedSupportData W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i))
    (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : Invariant2 (evenBasisPair p j 0 1) u)
    (controlled_approx_of_same_point : ControlledApprox (basePairPrefixSum W j) u (digitWeightedSum D (j + 1) γ (evenBasisForm p j 0) ⊞₂ digitWeightedSum D (j + 1) γ' (evenBasisForm p j 1)))
    (hξ : ξ = digitWeightedSum D (j + 1) (γ - fun _ _ => θ) (evenBasisForm p j 0) ⊞₂
      digitWeightedSum D (j + 1) (γ' - fun _ _ => θ) (evenBasisForm p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      norm2 (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ norm2 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, SupportedOn (pairDigitIndices p j 0 1) x →
        asymptoticDist (basePairPrefixSum W j) x ξ ≤ dist x (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have hGenPos := generalPosition_pairDigitVectors (p := p) (j := j) zero_ne_one
  have hU := (generalPosition_pair_evenBasisForm (p := p) (j := j) zero_ne_one).exists_uniform_multiplier_of_lifts
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (g i)) →
      (∀ i, isAdmissibleWeight p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, isAdmissibleWeight p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).sub2 measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, isAdmissibleWeight p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => isAdmissibleWeight.const 1
  have hCombined := (thetaSplitting_digitVectorSum (n := j + 1) D hγ θ).vectorTimesRow (thetaSplitting_digitVectorSum (n := j + 1) D hγ' θ)
  have hDecomp := vectorTimesRow_digitVectorSum_pair (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set combinedFilt := vectorTimesRow (digitWeightContribution2 (n := j + 1) D (γ ⊓ fun _ _ => θ)) (digitWeightContribution2 D (γ' ⊓ fun _ _ => θ)) with hMatrixAux
  have hb : digitWeightedSum D (j + 1) γ (evenBasisForm p j 0) ⊞₂ digitWeightedSum D (j + 1) γ' (evenBasisForm p j 1) =
      ξ ⊞₂ combinedFilt (pairDigitVectors p j 0 1) := by
    rw [hξ, hDecomp, ← (digitWeightedSum_add_weights_box D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have hFixedXi : Invariant2 (pairDigitVectors p j 0 1) ξ := by
    rw [hξ, ← vectorTimesRow_digitVectorSum_pair]
    exact fixedByStabilizer_pair_box (equivariantPolarFamily_digitVectorSum D hα).eqv (equivariantPolarFamily_digitVectorSum D hα').eqv hGenPos.exists_uniform_multiplier_of_lifts
  have hip : θ * pairing2 ξ (partitionValue W (pairDigitVectors p j 0 1)) ≤ pairing2 ξ (combinedFilt (pairDigitVectors p j 0 1)) := by
    rw [partitionElement_pairDigits_eq_weightedSum D, hDecomp, hξ, (digitWeightedSum_add_weights_box D hα hα' h1 h1 hU).2, (digitWeightedSum_add_weights_box D hα hα' hβ hβ' hU).2,
      (weighted_digit_sum_add_smul_gram hα h1 0 (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts).2.2, (weighted_digit_sum_add_smul_gram hα' h1 0 (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts).2.2,
      (weighted_digit_sum_add_smul_gram hα hβ 0 (generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts).2.2, (weighted_digit_sum_add_smul_gram hα' hβ' 0 (generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨norm2 (vectorTimesRow (digitWeightContribution2 (n := j + 1) D ((fun _ _ => θ) - γ)) (digitWeightContribution2 D ((fun _ _ => θ) - γ'))
      (pairDigitVectors p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, targetElement, R⟩ := exists_shearReductionData W j (2 * (m + N) + 4)
  have B := hCombined.prefixBarycenter hGenPos (J := fun i => pairDigitIndices p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => pairDigitVectors p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => generalPosition_pairDigitVectors (by omega))
    (fun i => disjoint_pairDigitIndices (by omega)) (fun i i' h => disjoint_pairDigitIndices (by omega)) hFixedXi hip N
  have hCancels8 : Filtration2.CancelsOnSteps Ξ targetElement (ξ ⊞₂ combinedFilt (pairDigitVectors p j 0 1)) :=
    hb ▸ (flat_cancels_on_steps R.of_equiv2).box _ (R.cancelsOnSteps_digitWeightedSum D hγ (by omega)) _ (R.cancelsOnSteps_digitWeightedSum D hγ' (by omega))
  have hbf : Invariant2 (evenBasisPair p j 0 1) (ξ ⊞₂ combinedFilt (pairDigitVectors p j 0 1)) := by
    rw [← hb, ← vectorTimesRow_digitVectorSum_pair]
    exact (fixedByStabilizer_pair_box (equivariantPolarFamily_digitVectorSum D hγ).eqv (equivariantPolarFamily_digitVectorSum D hγ').eqv hGenPos.exists_uniform_multiplier_of_lifts).mono (pairDigitVectors_determinedBy_pair 0 1)
  have hApproxXi : ControlledApprox (basePairPrefixSum W j) u (ξ ⊞₂ combinedFilt (pairDigitVectors p j 0 1)) := hb ▸ controlled_approx_of_same_point
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ combinedFilt (pairDigitVectors p j 0 1)) ⊞₂ θ • jointPartition W (pairDigitIndices p j 0 1 ∪
    pairDigitIndices p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (pairDigitVectors p j 0 1)
      (pairDigitVectors p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then shiftedJointPartition j θ u (m + i) else 0
  have hxy : ∀ i, ControlledApprox Ξ (x i) (y i) ∧ Filtration2.CancelsOnSteps Ξ targetElement (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.controlledApprox_jointPartition_step hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf hCancels8 hApproxXi θ
    · simp only [x, y, if_neg hi]
      exact ⟨controlled_refl _ _, (flat_cancels_on_steps R.of_equiv2).zero⟩
  have hLimit := norm_sq_add_asymptotic_dist_sq_le R.of_equiv2 (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : prefixBarycenter x N = prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N := prefix_congr fun i hi => if_pos hi
  have hUBound := prefix_congr (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at hLimit
  rw [← hUBound] at B
  refine ⟨asymptoticDist Ξ (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N) (prefixBarycenter y N), asymptotic_dist_nonneg _ _ _,
    by nlinarith [B.1, hLimit], ?_⟩
  intro z hz
  have hSupported : SupportedOn (pairDigitIndices p j 0 1) ξ := hFixedXi.supported_on_of_depends_on hGenPos.dependsOn
  have e2 : asymptoticDist (basePairPrefixSum W j) z ξ = asymptoticDist Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz hSupported).symm
  have hAbsLe := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at hAbsLe
  linarith [asymptotic_dist_triangle Ξ z (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N) ξ,
    asymptotic_dist_triangle Ξ (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N) (prefixBarycenter y N) ξ,
    asymptotic_dist_le_dist Ξ z (prefixBarycenter (fun i => shiftedJointPartition j θ u (m + i)) N), asymptotic_dist_le_dist Ξ (prefixBarycenter y N) ξ]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
