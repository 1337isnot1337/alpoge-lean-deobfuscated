/- Reading edition
Defines level functions, prefix partition sums, digit prepending and weighted window digit
sums, proves their linearity, gram and equivariance identities, and studies growth
functions that persist under prepending one more p-adic digit.
-/

module

public import P.AuxiliaryBounds.W.WeightedSupportBoxSumProperty
public import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (cancelsOnSteps_of_on)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry (toClosedCone)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
export _root_.AuxiliaryTheory.PrimeCoordinates.Indep (shearMatrix)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight
export _root_.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight (add)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
export _root_.AuxiliaryTheory.PrimeCoordinates.Le (trans)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (StepsDisjointGenerated invariantPart_and_polar_box_of_indep dist_box_and_assoc_of_indep indep_product_formulas gram_eq_zero_of_indep ControlledApprox)
export _root_.AuxiliaryTheory.PrimeCoordinates (HasGaussianMoments balanced_down balanced_reduce digit_zero_down_bijective composeLeft stabilizer_fixed_closed_subcone)
export _root_.AuxiliaryTheory.PrimeCoordinates (slotCompression digit_down digit_reduce digit_zero_add digit_zero_mul partitionElement_equivariant)
export _root_.AuxiliaryTheory.PrimeCoordinates (smul_finset_box_sum down3 exists_down_add_carry down_and_digit_zero_add_up exists_down_mul_carry gram_nonneg_of_le_self)
export _root_.AuxiliaryTheory.PrimeCoordinates (isUnit_iff_digit_zero_ne_zero isUnit_reduce controlled_approx_box_direction gram_le_and_approx_box_of_approx controlled_approx_of_eq gram_lower_of_approx_shift)
export _root_.AuxiliaryTheory.PrimeCoordinates (reduce2 reduce_add reduce_mul reduce_reduce reduce_self up_reduce_eq_mul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
export _root_.AuxiliaryTheory.PrimeCoordinates.SupportedOn (agreeOff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ControlledApprox
export _root_.AuxiliaryTheory.PrimeCoordinates.ControlledApprox (outputNode)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ControlledApprox
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

abbrev DigitFamily (W : ResidueClosureModel p) (j : ℕ) : Type := (SampleDomain → ZMod (p ^ j)) → W.M.F
def prefixPartitionSum (W : ResidueClosureModel p) (j : ℕ) : DigitFamily W j := fun E => coneSum (Finset.range j) fun i => partitionValue W (reduce2 p i ∘
    E)
def oppositePrefixSum (W : ResidueClosureModel p) (j : ℕ) (B : SignedDigitExpansion) : DigitFamily W j := fun E =>
  coneSum (Finset.range j) fun i => partitionValue W (fun ω => (E ω).val / p ^ i) ⊞₂ B.neg2 W
def digitWeightedSum (D : WeightedSupportData W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : DigitFamily W j := fun E =>
  coneSum (Finset.range j) fun i => D.digitCone (γ i) (slotCompression p i ∘ E)
abbrev DigitFamily.up {j : ℕ} (n : ℕ) (x : DigitFamily W j) : DigitFamily W n := fun E => x (reduce2 p j ∘ E)
def prependDigit {j : ℕ} (G : DigitFamily W j) : DigitFamily W (j + 1) := fun L => partitionValue W (slotCompression p 0 ∘ L) ⊞₂ G (down3 p j ∘ L)
variable (D : WeightedSupportData W) (η l : ℝ)
def windowSum (j : ℕ) : DigitFamily W j := digitWeightedSum D j fun _ => windowWeight η l
def complementSum (j : ℕ) : DigitFamily W j := digitWeightedSum D j fun _ => 1 - windowWeight η l
def shiftedComplementSum (j : ℕ) : DigitFamily W (j + 1) := fun L => complementSum D η l j (down3 p j ∘ L)
def degreeWeight (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowWeight η l else 0) + (if i = 0 then γ * (1 - windowWeight η l) else 0) + if i = j then γ
      * windowWeight η l else 0
def degree4 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : DigitFamily W (j + 1) := digitWeightedSum D (j + 1) (degreeWeight η l j ϱ γ)

structure Good (j : ℕ) (G : DigitFamily W j) : Prop where
  symmetric2 : EquivariantPolarFamily G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  controlled_approx_of_same_point : ∀ E, Uniform2 E → ControlledApprox (prefixPartitionSum W j E) (G E) (windowSum D η l j E)
  mass : ∀ E, Uniform2 E → pairing2 (partitionValue W E) (G E) = j * logWindowWidth η
  upLe : Le (G.up (j + 1)) (prependDigit G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open DigitPartitionGeometry
private theorem range_subset_of_mem_range {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem fixed_by_stabilizer_digit_weighted_support {j i : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight p γ) : Invariant2 (slotCompression p i ∘ E) (D.digitCone γ (slotCompression p i ∘ E)) :=
  (D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (nondegenerate_slot_pair hE hi)
private theorem fixed_by_stabilizer_prefix_partition_sum {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : Invariant2 E (prefixPartitionSum W j E) :=
  (stabilizer_fixed_closed_subcone E).1.coneSum fun i _ ↦ (partitionElement_fixedByStabilizer (hE.1.comp _)).mono fun _ _ e ↦ congrArg (reduce2 p i) e
theorem prefix_sum_opposite_and_cancellation {j : ℕ} {B : SignedDigitExpansion} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hB : B.Is E) :
    Filtration2.IsOpposite (prefixPartitionSum W j E) (oppositePrefixSum W j B E) ∧ (InFixedPolar (prefixPartitionSum W j E) ∧ Invariant2 E (prefixPartitionSum W j E)) ∧
      (InFixedPolar (oppositePrefixSum W j B E) ∧ B.On2 (oppositePrefixSum W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → Filtration2.CancelsOnSteps (prefixPartitionSum W j E) (oppositePrefixSum W j B E) (digitWeightedSum D j
          γ E)) ∧
      ∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (prefixPartitionSum W j E) (oppositePrefixSum W j B E) y := by
  have hRangeProperty := fun i (hi : i ∈ Finset.range j) ↦ complementary_digit_opposites (W := W) hE hB (range_subset_of_mem_range hi)
    (partition_reduce_eq_low_digits (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.neg2 W) (partition_div_pow_eq_high_digits (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ orthogonal_set_subcone (hRangeProperty i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ partition_digits_mem_subcone hE (pc i hi)
    (fun k hk ↦ (hRangeProperty i hi).2.2.2.1 k hk _ (partitionElement_fixedByStabilizer (hE.1.comp (slotCompression p k)))) hs
  obtain ⟨o, hOrth9, hOutputAux, bp⟩ := box_sum_orthogonal_opposites (Finset.range j) (fun i hi ↦ (hRangeProperty i hi).1)
    (fun i hi l hl ↦ ⟨by rw [partition_reduce_eq_low_digits (Finset.mem_range.1 hl).le]; exact pm i hi _ (range_subset_of_mem_range hl),
      (pc i hi).box _
        (by rw [partition_div_pow_eq_high_digits (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (hRangeProperty i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (hRangeProperty i hi).2.1) fun i hi ↦ (hRangeProperty i hi).2.2.1
  refine ⟨o, ⟨hOrth9, fixed_by_stabilizer_prefix_partition_sum hE⟩, ⟨hOutputAux, (on_closed_subcone B).1.coneSum fun i _ ↦ (on_closed_subcone B).1.box _
    (((partitionElement_fixedByStabilizer (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.on_top.2⟩, fun γ hγ ↦ (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (bp _ fun i hi ↦ (pc i hi).coneSum
          fun k hk ↦
    (hRangeProperty i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (fixed_by_stabilizer_digit_weighted_support hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (bp _ fun i hi ↦ (hRangeProperty i hi).2.2.2.2.2 y hy)⟩
theorem eqv_prefix_partition_sum (j : ℕ) : Eqv (prefixPartitionSum W j) := by
  intro g E hE
  simp only [prefixPartitionSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ ↦ smul_partitionElement g (hE.1.comp _)
private theorem nondegenerate_indep_first_digit_down {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (slotCompression p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (slotCompression p 0 ∘ L) (down3 p j ∘ L) :=
  nondegenerate_pair_iff.1 (nondegenerate_comp_bijective hL (digit_zero_down_bijective j))
omit [W.IsDense] in
private theorem partition_element_down_prefix_eq_digits {i j : ℕ} (hi : i ≤ j) (L : SampleDomain → ZMod (p ^ (j + 1))) :
    partitionValue W (reduce2 p i ∘ down3 p j ∘ L) = partitionValue W (digitsEquiv p (Finset.Ico 1 (i + 1)) L) := by
  refine partitionElement_eq_of_refines (determinedBy_digits_of_eq fun ω ω' h ↦ (reduce_eq_iff_low_digits_eq hi).2 fun l hl ↦ by
    simpa [digit_down] using h (l + 1) (by simp; omega)) (digits_determinedBy_iff.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [digit_down] using (reduce_eq_iff_low_digits_eq hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem partition_element_prefix_succ {i j : ℕ} (hi : i ≤ j) {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W (reduce2 p (i + 1) ∘ L) = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (reduce2 p i ∘ down3 p j ∘ L) := by
  rw [partition_element_down_prefix_eq_digits hi, partition_reduce_eq_low_digits (by omega : i + 1 ≤ j + 1), ← partition_digits_insert (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem partition_element_eq_first_digit_box_down {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) := by
  simpa [reduce_self, Function.comp_def] using partition_element_prefix_succ le_rfl hL
theorem prefix_partition_sum_succ {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    prefixPartitionSum W (j + 1) L = (j : ℝ≥0) • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ prefixPartitionSum W j (down3 p j ∘ L) ∧
    prefixPartitionSum W (j + 1) L = prefixPartitionSum W j (reduce2 p j ∘ L) ⊞₂ partitionValue W (reduce2 p j ∘ L) := by
  obtain ⟨𝒦, hCone5, hd⟩ := exists_flat_subcone_digits (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ partition_digits_mem_subcone hL (toClosedCone hCone5) hd hs
  have hr : ∀ i ≤ j + 1, partitionValue W (reduce2 p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [partition_reduce_eq_low_digits hi]; exact m _ fun x ↦ by simp; omega
  unfold prefixPartitionSum
  refine ⟨?_, ?_⟩
  · rw [finset_box_sum_range_succ_head hCone5 fun i hi ↦ hr i hi.le, partition_reduce_eq_low_digits (Nat.zero_le _), Finset.range_zero,
      partition_digits_empty, zero_box, finsetBoxSum_congr fun i hi ↦ partition_element_prefix_succ (Finset.mem_range.1 hi).le hL,
      finsetBoxSum_box hCone5 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [partition_element_down_prefix_eq_digits (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      cone_sum_const hCone5 (hd 0 (by omega)), Finset.card_range]
  · rw [box_sum_range_succ hCone5 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (finsetBoxSum_congr fun i hi ↦ congrArg (partitionValue W)
      (funext fun ω ↦ (reduce_reduce (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem exists_flat_subcone_weighted_supports (D : WeightedSupportData W) {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ γ, isAdmissibleWeight p γ → ∀ i < j, D.digitCone γ (slotCompression p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, InFixedPolar x := by
  obtain ⟨𝒦, hCone5, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ slotCompression p i ∘ E) (nondegenerate_digit_family hE)
  exact ⟨𝒦, hCone5, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem equivariant_polar_weighted_digit_sum {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) : EquivariantPolarFamily (digitWeightedSum D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [digitWeightedSum, smul_finset_box_sum]
    exact finsetBoxSum_congr fun i hi ↦ D.eqv _ (h i) g _ (nondegenerate_slot_pair hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, hCone5, hb, hN⟩ := exists_flat_subcone_weighted_supports D hE
    exact hN _ ((DigitPartitionGeometry.toClosedCone hCone5).coneSum fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem weighted_digit_sum_add_smul_gram {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) (h' : ∀ i, isAdmissibleWeight p (γ'
    i)) (c : ℝ≥0)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : digitWeightedSum D j (γ + γ') E = digitWeightedSum D j γ E ⊞₂ digitWeightedSum D j γ'
        E ∧
      digitWeightedSum D j (c • γ) E = c • digitWeightedSum D j γ E ∧
      pairing2 (digitWeightedSum D j γ E) (digitWeightedSum D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, hCone5, hb, -⟩ := exists_flat_subcone_weighted_supports D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ nondegenerate_slot_pair hE (Finset.mem_range.1 hi)
  unfold digitWeightedSum
  refine ⟨(finsetBoxSum_congr fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (finsetBoxSum_box hCone5 (m h) (m h')),
    (finsetBoxSum_congr fun i hi ↦ D.smul (h i) (u i hi) c).trans (smul_box_sum _ _ _).symm, ?_⟩
  rw [gram_finset_box_sum hCone5 ((toClosedCone hCone5).coneSum (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inner_comm, gram_finset_box_sum hCone5 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    gram_eq_zero_of_indep (indep_digits_of_ne hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.symmetric2 (h' k)).outputNode _ (u k hk)) (fixed_by_stabilizer_digit_weighted_support hE (Finset.mem_range.1 hk) (h' k))
      (fixed_by_stabilizer_digit_weighted_support hE (Finset.mem_range.1 hi) (h i))) (absurd hk), inner_comm]
  exact D.inner_eq_integral_mul (h k) (h' k) (u k hk)
theorem weighted_digit_sum_one_eq_partition {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : digitWeightedSum D j (fun _ => 1) E = partitionValue W
    E := by
  obtain ⟨𝒦, hCone5, hb, -⟩ := exists_flat_subcone_weighted_supports D hE
  have hd : ∀ i < j, partitionValue W (slotCompression p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (nondegenerate_slot_pair hE hi) ▸ hb 1
      (isAdmissibleWeight.const 1) i hi
  rw [partition_eq_all_digits, partition_digits_eq_box_sum hE hCone5 hd subset_rfl]
  exact finsetBoxSum_congr fun i hi ↦ D.one _ (nondegenerate_slot_pair hE (Finset.mem_range.1 hi))
theorem weighted_digit_sum_up_eq_zero_extend {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) {E : SampleDomain → ZMod
    (p ^ n)}
    (hE : Uniform2 E) : (digitWeightedSum D j γ).up n E = digitWeightedSum D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, hCone5, hb, -⟩ := exists_flat_subcone_weighted_supports D hE
  unfold DigitFamily.up digitWeightedSum
  rw [box_sum_range_of_tail_zero hCone5 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi hIndexAux ↦ by
      simp [not_lt.2 hi, D.topPath (nondegenerate_slot_pair hE hIndexAux)]]
  exact finsetBoxSum_congr fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, digit_reduce (Finset.mem_range.1 hi) h]
private theorem weighted_digit_sum_succ {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) {L : SampleDomain → ZMod (p
    ^ (j + 1))}
    (hL : Uniform2 L) : digitWeightedSum D (j + 1) γ L =
      D.digitCone (γ 0) (slotCompression p 0 ∘ L) ⊞₂ digitWeightedSum D j (fun i => γ (i + 1)) (down3 p j ∘ L) := by
  obtain ⟨𝒦, hCone5, hb, -⟩ := exists_flat_subcone_weighted_supports D hL
  refine (finset_box_sum_range_succ_head hCone5 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine finsetBoxSum_congr fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (digit_down i j (L ω)).symm
theorem approx_pull {j n : ℕ} (h : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {x x' : W.M.F}
    (hx : Invariant2 (reduce2 p j ∘ E) x) (hx' : Invariant2 (reduce2 p j ∘ E) x') (hn : ControlledApprox (prefixPartitionSum W j (reduce2 p j ∘ E)) x x')
        :
    ControlledApprox (prefixPartitionSum W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → ControlledApprox (prefixPartitionSum W m (reduce2 p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := exists_signed_digit_expansion2 (hE.comp (balanced_reduce hm))
      have hFactorsThrough : determinedBy (reduce2 p j ∘ E) (reduce2 p m ∘ E) := fun ω ω' e ↦ by
        simpa [reduce_reduce hjm hm] using congrArg (reduce2 p j) e
      have hRestrictedProperty := SignedDigitExpansion.cancelsOnSteps_of_on ((fixed_by_stabilizer_prefix_partition_sum (W := W) (hE.comp (balanced_reduce hm))).on hB'.ge)
      rw [(prefix_partition_sum_succ (hE.comp (balanced_reduce hmn))).2, show reduce2 p m ∘ reduce2 p (m + 1) ∘ E = reduce2
          p m ∘ E from
        funext fun ω ↦ reduce_reduce (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact controlled_approx_box_direction (ih hm) B'.of_equiv2 B'.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_on ((hx.mono hFactorsThrough).on hB'.ge)) hRestrictedProperty
        (SignedDigitExpansion.cancelsOnSteps_of_on ((hx'.mono hFactorsThrough).on hB'.ge)) hRestrictedProperty
  simpa [Function.comp_def, reduce_self] using key n h le_rfl
theorem ControlledApprox.slotCompression {j : ℕ} {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, isAdmissibleWeight p (γ i)) {x : W.M.F} (h : ControlledApprox (prefixPartitionSum W j E) x (digitWeightedSum D j γ E)) :
    (∀ t : ℝ≥0, InFixedPolar (x ⊞₂ t • prefixPartitionSum W j E)) ∧ HasGaussianMoments x := by
  obtain ⟨B, hB⟩ := exists_signed_digit_expansion2 hE
  obtain ⟨ho, ⟨hOrth9, hOutputPairRight⟩, -, hk, hoff⟩ := prefix_sum_opposite_and_cancellation (D := D) hE hB
  obtain ⟨𝒦, hCone5, hb, -⟩ := exists_flat_subcone_weighted_supports D hE
  refine ⟨ControlledApprox.outputNode ho (hk γ hγ) h ((equivariant_polar_weighted_digit_sum hγ).outputNode E hE)
    fun q hq ↦ ⟨hoff q ?_, hOrth9.gram_eq_zero_of_finite_support (hOutputPairRight.finitely_supported hE.1) hq⟩, ?_⟩
  · show StepsDisjointGenerated W B.I (B.g⁻¹ • q)
    rw [hq]; exact SupportedOn.agreeOff (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : HasGaussianMoments (digitWeightedSum D j γ E) :=
    (show digitWeightedSum D j γ E = _ from box_sum_range_eq_fin hCone5 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.has_gaussian_moments_of_nondegenerate hp (nondegenerate_digit_family hE) (γ ·) fun i ↦ hγ i
  unfold HasGaussianMoments at hy ⊢
  rwa [h.extendedGroupLaw.1, h.extendedGroupLaw.2.1]
private theorem window_weight_eq_zero_or_one (η l μ : ℝ) : windowWeight η l μ = 0 ∨ windowWeight η l μ = 1 := by
  unfold windowWeight
  by_cases h : μ ∈ joinShiftedUnit η l <;> simp [h]
private theorem is_admissible_weight_complement (η l : ℝ) : isAdmissibleWeight p (1 - windowWeight η l) :=
  (isAdmissibleWeight.const 1).sub2 (is_admissible_weight_window_weight (p := p) η l).1
theorem is_admissible_weight_degree_weight {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ) (i : ℕ) : isAdmissibleWeight p (degreeWeight η l j ϱ
    γ i) := by
  unfold degreeWeight
  refine isAdmissibleWeight.add (isAdmissibleWeight.add ?_ ?_) ?_ <;> split_ifs
  exacts [(is_admissible_weight_window_weight η l).smul ϱ, isAdmissibleWeight.const 0, hγ.mul (is_admissible_weight_complement η l), isAdmissibleWeight.const 0,
    hγ.mul (is_admissible_weight_window_weight η l), isAdmissibleWeight.const 0]
private theorem integrable_admissible_weight (D : WeightedSupportData W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.measure_finite_support_and_mass
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_admissible_weight_mul (D : WeightedSupportData W) {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrable_admissible_weight D (hγ.mul hγ')
private theorem sum_degree_weight_mul (j : ℕ) (ϱ secondWeight : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (degreeWeight η l j ϱ γ i μ * degreeWeight η l j secondWeight γ' i μ : ℝ) =
      ϱ * secondWeight * (j * windowWeight η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (degreeWeight η l j ϱ γ i μ * degreeWeight η l j secondWeight γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * secondWeight * windowWeight η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - windowWeight η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * windowWeight η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [degreeWeight, Pi.add_apply]
    rcases window_weight_eq_zero_or_one η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem WindowBounds.three_le_p (h : WindowBounds p η l) : 3 ≤ p := by
  have := h.hSevenLeP4
  omega
theorem gram_degree (h : WindowBounds p η l) {j : ℕ} {ϱ secondWeight : ℝ≥0} {γ γ'} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : pairing2 (degree4 D η l j ϱ γ L) (degree4 D η l j secondWeight γ' L) =
      ϱ * secondWeight * (j * logWindowWidth η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have hA := integrable_admissible_weight D (is_admissible_weight_window_weight η l)
  unfold degree4
  rw [(weighted_digit_sum_add_smul_gram (is_admissible_weight_degree_weight hγ) (is_admissible_weight_degree_weight (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ integrable_admissible_weight_mul D (is_admissible_weight_degree_weight hγ i) (is_admissible_weight_degree_weight hγ' i)]
  simp_rw [sum_degree_weight_mul]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * secondWeight)) (integrable_admissible_weight_mul D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measure_eq_log_measure (WindowBounds.three_le_p h), (WindowBounds.integral_window_indicator h).1]
section Residue
variable {j : ℕ} {E : SampleDomain → ZMod (p ^ j)}
private theorem equivariant_polar_window_sum (D : WeightedSupportData W) (η l : ℝ) : EquivariantPolarFamily (windowSum D η l j) :=
  equivariant_polar_weighted_digit_sum fun _ ↦ is_admissible_weight_window_weight η l
private theorem equivariant_polar_complement_sum (D : WeightedSupportData W) (η l : ℝ) : EquivariantPolarFamily (complementSum D η l j) :=
  equivariant_polar_weighted_digit_sum fun _ ↦ is_admissible_weight_complement η l
private theorem window_sum_box_complement_eq_partition (hE : Uniform2 E) : windowSum D η l j E ⊞₂ complementSum D η l j E = partitionValue W E := by
  unfold windowSum complementSum
  rw [← (weighted_digit_sum_add_smul_gram (fun _ ↦ is_admissible_weight_window_weight η l) (fun _ ↦ is_admissible_weight_complement η l) 0 hE).1,
    show ((fun _ : ℕ ↦ windowWeight η l) + fun _ ↦ 1 - windowWeight η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases window_weight_eq_zero_or_one η l μ with h | h <;> simp [h], weighted_digit_sum_one_eq_partition hE]
private theorem gram_window_complement_eq_zero (hE : Uniform2 E) : pairing2 (windowSum D η l j E) (complementSum D η l j E) = 0 := by
  unfold windowSum complementSum
  rw [(weighted_digit_sum_add_smul_gram (fun _ ↦ is_admissible_weight_window_weight η l) (fun _ ↦ is_admissible_weight_complement η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases window_weight_eq_zero_or_one η l μ with h | h <;> simp [h]
private theorem window_sum_norm_sq (h : WindowBounds p η l) (hE : Uniform2 E) : norm2 (windowSum D η l j E) ^ 2 = j * logWindowWidth η := by
  rw [← inner_self]
  unfold windowSum
  rw [(weighted_digit_sum_add_smul_gram (fun _ ↦ is_admissible_weight_window_weight η l) (fun _ ↦ is_admissible_weight_window_weight η l) 0 hE).2.2, D.measure_eq_log_measure (WindowBounds.three_le_p
      h)]
  have e : ∀ μ, (windowWeight η l μ : ℝ) * windowWeight η l μ = windowWeight η l μ := fun μ ↦ by
    rcases window_weight_eq_zero_or_one η l μ with h | h <;> simp [h]
  simp only [e, (WindowBounds.integral_window_indicator h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem gram_partition_complement_eq_norm_sq (D : WeightedSupportData W) (η l : ℝ) (hE : Uniform2 E) : pairing2 (partitionValue W E) (complementSum D η l j E) = norm2
    (complementSum D η l j E) ^ 2 := by
  rw [← inner_self, ← weighted_digit_sum_one_eq_partition (D := D) hE]
  unfold complementSum
  rw [(weighted_digit_sum_add_smul_gram (γ := fun _ ↦ 1) (fun _ ↦ isAdmissibleWeight.const 1) (fun _ ↦ is_admissible_weight_complement η l) 0 hE).2.2,
    (weighted_digit_sum_add_smul_gram (fun _ ↦ is_admissible_weight_complement η l) (fun _ ↦ is_admissible_weight_complement η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases window_weight_eq_zero_or_one η l μ with h | h <;> simp [h]
end Residue

section F
variable {j : ℕ} {A A' : DigitFamily W j}
private theorem equivariant_polar_prepend_digit (hA : EquivariantPolarFamily A) : EquivariantPolarFamily (prependDigit A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := nondegenerate_indep_first_digit_down hL
  · simp only [prependDigit, smul_box2, smul_partitionElement g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (invariantPart_and_polar_box_of_indep hi (polar_partitionElement h0.1) (partitionElement_fixedByStabilizer h0.1) (hA.eqv.perm_apply_eq_of_fixes_torsion h1)).2 (hA.outputNode _ h1)
private theorem prepend_digit_up {n : ℕ} (h : j ≤ n) (A : DigitFamily W j) : (prependDigit A).up (n + 1) = prependDigit (A.up n) := by
  funext L
  show partitionValue W (slotCompression p 0 ∘ reduce2 p (j + 1) ∘ L) ⊞₂ A (down3 p j ∘ reduce2 p (j + 1) ∘ L) =
    partitionValue W (slotCompression p 0 ∘ L) ⊞₂ A (reduce2 p j ∘ down3 p n ∘ L)
  simp only [Function.comp_def, digit_reduce (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), reduce_down h]
private theorem pair_first_digit_box_and_indep_down {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) {x y : W.M.F}
    (hx : Invariant2 (down3 p j ∘ L) x) (hy : Invariant2 (down3 p j ∘ L') y) :
    (partitionValue W (slotCompression p 0 ∘ L) ⊞₂ x) ⊞₂ (partitionValue W (slotCompression p 0 ∘ L') ⊞₂ y) =
      partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    Uniform2 (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) ∧
    Indep (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) := by
  let e := Equiv.ofBijective _ (digit_zero_down_bijective (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (nondegenerate_pair_iff (E := pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L'))
    (E' := pair2 (down3 p j ∘ L) (down3 p j ∘ L'))).1
    (nondegenerate_comp_bijective hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have hPairIndep := (nondegenerate_pair_iff.1 hd).2.2
  have fx := hx.mono (fst_factors_through_pair _ (down3 p j ∘ L'))
  have compatibility_of_successive_data := hy.mono (snd_factors_through_pair (down3 p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(partitionElement_pair_of_indep hPairIndep).1]
  exact (indep_product_formulas hi (polar_partitionElement hPairIndep.1) (polar_partitionElement hPairIndep.2.1) ((partitionElement_pair_of_indep (W := W) hPairIndep).1 ▸ polar_partitionElement hd.1)
    ((partitionElement_fixedByStabilizer hPairIndep.1).mono (fst_factors_through_pair _ _)) ((partitionElement_fixedByStabilizer hPairIndep.2.1).mono (snd_factors_through_pair _ _)) fx compatibility_of_successive_data).2.2
private theorem prepend_digit_mono (hA : Eqv A) (hF : Le A (partitionValue W)) (hA' : Eqv A') (h : Le A A') : Le (prependDigit A)
    (prependDigit A') := by
  intro L L' hLL
  obtain ⟨κ, hκ⟩ := exists_down_add_carry (p := p) j
  have u := nondegenerate_indep_first_digit_down (nondegenerate_pair_iff.1 hLL).1
  have compatibility_of_successive_data := hA'.perm_apply_eq_of_fixes_torsion (nondegenerate_indep_first_digit_down (nondegenerate_pair_iff.1 hLL).2.1).2.1
  have hPairData := pair_first_digit_box_and_indep_down hLL (hA.perm_apply_eq_of_fixes_torsion u.2.1) compatibility_of_successive_data
  have hUV := nondegenerate_pair_iff.1 hPairData.2.1
  have hU := (hPairData.2.2.box_assoc2 hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.shearMatrix hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : Uniform2 fun ω ↦ down3 p j (L ω) + κ (slotCompression p 0 (L ω)) (slotCompression p 0 (L' ω)) := h1
  have hProjectedIndep := hPairData.2.2.mono (fun _ _ ↦ id) (snd_factors_through_pair _ (down3 p j ∘ L'))
  unfold prependDigit
  rw [(pair_first_digit_box_and_indep_down (nondegenerate_pair_add_left hLL) (hA.perm_apply_eq_of_fixes_torsion (nondegenerate_indep_first_digit_down (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hLL)).1).2.1)
      compatibility_of_successive_data).1, hPairData.1,
    partitionElement_eq_of_refines (Z := pair2 (slotCompression p 0 ∘ fun ω ↦ L ω + L' ω) (slotCompression p 0 ∘ L')) (Z' := pair2 (slotCompression p 0 ∘ L)
        (slotCompression p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [pair2, digit_zero_add]) fun _ _ e ↦ by
        simp only [pair2, Prod.mk.injEq, Function.comp_apply, digit_zero_add] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show down3 p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (down3 p j (L ω) + κ (slotCompression p 0 (L ω)) (slotCompression p 0 (L'
        ω))) +
      (down3 p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (nondegenerate_pair_iff.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (snd_factors_through_pair _ _)⟩),
    (dist_box_and_assoc_of_indep (h2.box_assoc2 hProjectedIndep).2 (polar_partitionElement hProjectedIndep.1) (partitionElement_fixedByStabilizer hProjectedIndep.1) ((hA.perm_apply_eq_of_fixes_torsion h1).mono (fst_factors_through_pair _ _))
      (compatibility_of_successive_data.mono (snd_factors_through_pair _ _))).2,
    (dist_box_and_assoc_of_indep hPairData.2.2 (polar_partitionElement hProjectedIndep.1) (partitionElement_fixedByStabilizer hProjectedIndep.1) ((hA.perm_apply_eq_of_fixes_torsion u.2.1).mono (fst_factors_through_pair _ _)) (compatibility_of_successive_data.mono
        (snd_factors_through_pair _ _))).2]
  exact congrArg (· ⊞₂ _) (box_partition_indep_shift hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (fst_factors_through_pair _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem is_growth_function_zero (h : WindowBounds p η l) : Good D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ action_zero g, fun _ _ ↦ zero_inFixedPolar⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : windowSum D η l 0 E = 0 := by unfold windowSum digitWeightedSum; rw [Finset.range_zero, finsetBoxSum_empty]
    rw [e]; exact controlled_approx_of_eq (t := 0)        rfl
  · simp
namespace Good
variable (h : WindowBounds p η l) {j : ℕ} {G : DigitFamily W j} (hG : Good D η l j G)
include h hG
theorem norm_sq_eq_weighted_step_sum {E} (hE : Uniform2 E) : norm2 (G E) ^ 2 = j * logWindowWidth η := by
  rw [(hG.controlled_approx_of_same_point E hE).extendedGroupLaw.2.1]; exact window_sum_norm_sq h hE
theorem box_complement_eq_partition_and_gram_zero {E} (hE : Uniform2 E) : G E ⊞₂ complementSum D η l j E = partitionValue W E ∧ pairing2 (G E) (complementSum D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := exists_signed_digit_expansion2 hE
  have X := prefix_sum_opposite_and_cancellation (D := D) hE hB
  have h0 : pairing2 (G E) (complementSum D η l j E) = 0 := le_antisymm ((gram_le_and_approx_box_of_approx X.1 (X.2.2.2.1 _ fun _ ↦
      is_admissible_weight_window_weight η l)
    (X.2.2.2.1 _ fun _ ↦ is_admissible_weight_complement η l) (hG.controlled_approx_of_same_point E hE) (controlled_approx_of_eq (t := 0) rfl)).1.trans_eq
        (gram_window_complement_eq_zero hE))
    (gram_nonneg_of_le_self hG.symmetric2 hG.flat hE (((equivariant_polar_complement_sum D η l).eqv.perm_apply_eq_of_fixes_torsion hE).fixed_by_finite_coord_stabilizer hE.1))
  have e1 := normOf_box_sq (G E) (complementSum D η l j E)
  have e2 := normOf_box_sq (windowSum D η l j E) (complementSum D η l j E)
  rw [window_sum_box_complement_eq_partition hE, gram_window_complement_eq_zero hE, window_sum_norm_sq h hE] at e2
  rw [hG.norm_sq_eq_weighted_step_sum h hE, h0] at e1
  refine ⟨(eq_add_of_norm_le ?_ ?_).symm, h0⟩
  · nlinarith [normOf_nonneg (partitionValue W E), normOf_nonneg (G E ⊞₂ complementSum D η l j E)]
  · linarith [hG.mass E hE, gram_partition_complement_eq_norm_sq D η l hE]
theorem le_partition_element_bound : Le G (partitionValue W) :=
  le_congr_nondegenerate (le_box_right hG.symmetric2 hG.symmetric2.eqv (equivariant_polar_complement_sum D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.box_complement_eq_partition_and_gram_zero h hE).1
omit h hG in
private theorem partition_element_comp_reduction_le {n : ℕ} (hn : j ≤ n) :
    Le (fun E : SampleDomain → ZMod (p ^ n) => partitionValue W (reduce2 p j ∘ E)) (partitionValue W) := by
  intro E E' h
  show partitionValue W (reduce2 p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ partitionValue W E' = partitionValue W (reduce2 p j ∘ E) ⊞₂ partitionValue W E'
  rw [← (partitionElement_pair_of_indep ((nondegenerate_pair_iff.1 (nondegenerate_pair_add_left h)).2.2.mono (Y := reduce2 p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (reduce2 p j) e) fun _ _ e ↦ e)).1, ← (partitionElement_pair_of_indep ((nondegenerate_pair_iff.1 h).2.2.mono
      (Y := reduce2 p j ∘ E) (fun _ _ e ↦ congrArg (reduce2 p j) e) fun _ _ e ↦ e)).1]
  exact partitionElement_eq_of_refines (fun _ _ e ↦ by simp_all [pair2, reduce_add hn]) fun _ _ e ↦ by
    simp only [pair2, Prod.mk.injEq, Function.comp_apply, reduce_add hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem partition_element_split_digits_and_indep {n : ℕ} (hn : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    partitionValue W E = partitionValue W (digitsEquiv p (Finset.range n \ Finset.range j) E) ⊞₂ partitionValue W (reduce2 p j ∘ E) ∧
      Indep (digitsEquiv p (Finset.range n \ Finset.range j) E) (reduce2 p j ∘ E) := by
  have hi := (indep_digits_of_disjoint (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (determinedBy_digits_of_eq fun ω ω' h ↦ (reduce_eq_iff_low_digits_eq hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(partitionElement_eq_of_refines (Z' := pair2 (digitsEquiv p (Finset.range n \ Finset.range j) E) (reduce2 p j ∘ E))
    (fun ω ω' e ↦ eq_of_digits_eq fun i hi' ↦ ?_) fun _ _ e ↦ by unfold digitsEquiv; simp [e]).trans (partitionElement_pair_of_indep
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (reduce_eq_iff_low_digits_eq hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem up_properties_of_le {n : ℕ} (hn : j ≤ n) : EquivariantPolarFamily (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (partitionValue W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, Uniform2 E → pairing2 (partitionValue W E) (G.up n E) = j * logWindowWidth η) ∧
    ∀ E, Uniform2 E → ControlledApprox (prefixPartitionSum W n E) (G.up n E) (digitWeightedSum D n (fun i => if i < j then windowWeight η l else 0)
        E) := by
  have b := balanced_reduce (p := p) hn
  have hr : ∀ {E : SampleDomain → ZMod (p ^ n)}, Uniform2 E → Uniform2 (reduce2 p j ∘ E) := (·.comp b)
  refine ⟨symmetric_comp_balanced hG.symmetric2 b, le_comp hG.flat b (reduce_add hn), (le_comp (hG.le_partition_element_bound h) b (reduce_add
      hn)).trans
    (hG.symmetric2.eqv.comp b) (symmetric_comp_balanced partition_equivariant_polar b) partitionElement_equivariant (partition_element_comp_reduction_le hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold DigitFamily.up
    rw [← hG.unit (isUnit_reduce hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [reduce_mul hn]
  · obtain ⟨e, hi⟩ := partition_element_split_digits_and_indep (W := W) hn hE
    rw [e, gram_box_of_indep hi (polar_partitionElement hi.1) (partitionElement_fixedByStabilizer hi.1) (partitionElement_fixedByStabilizer hi.2.1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (hr hE))]
    exact hG.mass _ (hr hE)
  · have := approx_pull hn hE (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (hr hE)) ((equivariant_polar_window_sum D η l).eqv.perm_apply_eq_of_fixes_torsion (hr hE)) (hG.controlled_approx_of_same_point _ (hr
      hE))
    rwa [show windowSum D η l j (reduce2 p j ∘ E) = _ from weighted_digit_sum_up_eq_zero_extend hn (fun _ ↦ is_admissible_weight_window_weight η l) hE] at this
theorem equivariant_polar_family_prepend_digit : EquivariantPolarFamily (prependDigit G) :=
  equivariant_polar_prepend_digit hG.symmetric2
theorem prepend_digit_box_tail_eq_partition_element {L} (hL : Uniform2 L) : prependDigit G L ⊞₂ shiftedComplementSum D η l j L = partitionValue W L := by
  obtain ⟨h0, h1, hi⟩ := nondegenerate_indep_first_digit_down hL
  unfold prependDigit shiftedComplementSum
  rw [← (dist_box_and_assoc_of_indep hi (polar_partitionElement h0.1) (partitionElement_fixedByStabilizer h0.1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion h1)
      ((equivariant_polar_complement_sum D η l).eqv.perm_apply_eq_of_fixes_torsion h1)).2, (hG.box_complement_eq_partition_and_gram_zero h h1).1, partition_element_eq_first_digit_box_down hL]
theorem gram_and_norm_sq_prepend_digit {L} (hL : Uniform2 L) : pairing2 (partitionValue W L) (prependDigit G L) = Real.log p + j * logWindowWidth η ∧
    norm2 (prependDigit G L) ^ 2 = Real.log p + j * logWindowWidth η := by
  obtain ⟨h0, h1, hi⟩ := nondegenerate_indep_first_digit_down hL
  have hH : norm2 (partitionValue W (slotCompression p 0 ∘ L)) ^ 2 = Real.log p := by rw [normFromZero_partitionElement_sq h0.1, h0.H, ZMod.card]
  have hN := gram_eq_zero_of_indep hi (polar_partitionElement h0.1) (partitionElement_fixedByStabilizer h0.1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion h1)
  have h2 : InFixedPolar (partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (slotCompression p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (partitionValue W (slotCompression p 0 ∘ L)), smul_box_smul_same]; exact (polar_partitionElement h0.1).smul _
  unfold prependDigit
  constructor
  · rw [partition_element_eq_first_digit_box_down hL, (indep_product_formulas hi (polar_partitionElement h0.1) (polar_partitionElement h0.1) h2 (partitionElement_fixedByStabilizer h0.1) (partitionElement_fixedByStabilizer h0.1)
      (partitionElement_fixedByStabilizer h1.1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion h1)).2.1, inner_self, hH, hG.mass _ h1]
  · rw [normOf_box_sq, hH, hG.norm_sq_eq_weighted_step_sum h h1, hN]; ring
theorem prepend_digit_unit_mul (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : Uniform2 L) : prependDigit G (fun ω => β * L ω) = prependDigit G
    L := by
  obtain ⟨h0, h1, hi⟩ := nondegenerate_indep_first_digit_down hL
  obtain ⟨κ, hκ⟩ := exists_down_mul_carry j β.1
  let u := (isUnit_reduce (Nat.le_succ j) β.isUnit).unit
  unfold prependDigit
  rw [show slotCompression p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ slotCompression p 0 (β : ZMod (p ^ (j +
      1))) * (slotCompression p 0 ∘ L) ω from
      funext fun _ ↦ digit_zero_mul _ _, Admissibility.partitionElement_unit_mul ((isUnit_iff_digit_zero_ne_zero _).1 β.isUnit),
    show down3 p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * down3 p j (L ω) + κ ((slotCompression
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), box_partition_indep_shift hG.symmetric2.eqv (hG.le_partition_element_bound h) (E := fun ω ↦ u.1 * down3 p j (L ω))
          (nondegenerate_comp_bijective h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem prepend_digit_le_self : Le (prependDigit G) (prependDigit G) :=
  prepend_digit_mono hG.symmetric2.eqv (hG.le_partition_element_bound h) hG.symmetric2.eqv hG.flat
omit h hG in
private theorem equivariant_polar_tail_complement_aux (D : WeightedSupportData W) (η l : ℝ) (j : ℕ) : EquivariantPolarFamily (shiftedComplementSum D η l j) :=
  symmetric_comp_balanced (equivariant_polar_complement_sum D η l) (balanced_down j)
theorem prepend_digit_le_partition_element : Le (prependDigit G) (partitionValue W) :=
  le_congr_nondegenerate (le_box_right (hG.equivariant_polar_family_prepend_digit h) (hG.equivariant_polar_family_prepend_digit h).eqv
    (equivariant_polar_tail_complement_aux D η l j).eqv
    (hG.prepend_digit_le_self h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.prepend_digit_box_tail_eq_partition_element h hL
theorem prepend_digit_box_up_add_prime_mul {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    prependDigit G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      prependDigit G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, hRightNondegenerate, hPairIndep2⟩ := (nondegenerate_pair_iff (E := slotCompression p 0 ∘ L) (E' := pair2 (down3 p j ∘ L) (reduce2 p j ∘
      L'))).1
    (nondegenerate_comp_bijective (nondegenerate_pair_comp_balanced hL (uniform_fibers_equiv (.ofBijective _ (digit_zero_down_bijective j)))
      (balanced_reduce (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := nondegenerate_pair_iff.1 hRightNondegenerate
  have hProjectedEquiv := (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion u.2.1).mono (snd_factors_through_pair (down3 p j ∘ L) _)
  unfold prependDigit DigitFamily.up
  rw [show slotCompression p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = slotCompression p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_reduce_eq_mul, (down_and_digit_zero_add_up j _ _).2]; rfl,
    show down3 p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (down3 p j ∘ L) ω + (reduce2 p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← up_reduce_eq_mul, (down_and_digit_zero_add_up j _ _).1]; rfl,
    ← (dist_box_and_assoc_of_indep hPairIndep2 (polar_partitionElement hPairIndep2.1) (partitionElement_fixedByStabilizer hPairIndep2.1) ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left
        hRightNondegenerate)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) hProjectedEquiv).2, hG.flat _ _ hRightNondegenerate,
    (dist_box_and_assoc_of_indep hPairIndep2 (polar_partitionElement hPairIndep2.1) (partitionElement_fixedByStabilizer hPairIndep2.1) ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion u.1).mono (fst_factors_through_pair _ _)) hProjectedEquiv).2]
theorem prepend_digit_up_grams_and_polar {L} (hL : Uniform2 L) : pairing2 (prependDigit G L) (G.up (j + 1) L) = j * logWindowWidth η ∧
    pairing2 (shiftedComplementSum D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, InFixedPolar (a • prependDigit G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨hUpLe, hGComponent, hUpSpec, -, hGAux, -⟩ := hG.up_properties_of_le h (Nat.le_succ j)
  have fN := hG.equivariant_polar_family_prepend_digit h
  have cN := equivariant_polar_tail_complement_aux D η l j
  have h1 := gram_lower_of_approx_shift (δ := 0) (f := id) hUpLe
    (le_congr_nondegenerate hUpSpec (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (partitionValue W E)).symm)
    hL.1 hL (fN.eqv.perm_apply_eq_of_fixes_torsion hL) (approx_shift_invariant_of_le hG.upLe hL)
  have h2 := gram_nonneg_of_le_self hUpLe hGComponent hL ((cN.eqv.perm_apply_eq_of_fixes_torsion hL).fixed_by_finite_coord_stabilizer hL.1)
  have h3 := inner_box_left_of_compatible (G.up (j + 1) L) (prependDigit G L) (shiftedComplementSum D η l j L)
  rw [hG.prepend_digit_box_tail_eq_partition_element h hL, inner_comm _ (partitionValue W L), hGAux L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show norm2 (G.up (j + 1) L) ^ 2 = j * logWindowWidth η from
    hG.norm_sq_eq_weighted_step_sum h (hL.comp (balanced_reduce (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := exists_signed_digit_expansion2 hL
  have hFOnB := (fN.eqv.perm_apply_eq_of_fixes_torsion hL).on hB.ge
  obtain ⟨ho, hComposeLeftFst, hComposeLeftSnd, hk⟩ := composeLeft ⟨fN.outputNode L hL, hFOnB⟩ ⟨cN.outputNode L hL, (cN.eqv.perm_apply_eq_of_fixes_torsion hL).on hB.ge⟩
    ((hG.prepend_digit_box_tail_eq_partition_element h hL).trans hB.top.symm)
  refine ⟨by rw [inner_comm]; linarith, by rw [inner_comm]; linarith, fun a b ↦ ?_⟩
  rw [box_comm]
  refine (polar_box_smul_opposites ho ⟨fN.outputNode L hL, hFOnB.finitely_supported⟩ ⟨hComposeLeftFst, hComposeLeftSnd.finitely_supported⟩ ((hUpLe.outputNode L hL).smul b)
    ((hk _ ((on_closed_subcone B).1.smul b _ ((hUpLe.eqv.perm_apply_eq_of_fixes_torsion hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, inner_smul_left2, inner_smul_left2, inner_smul_left2, inner_comm _ (partitionValue W L), hGAux L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem equivariant_polar_family_tail_complement : EquivariantPolarFamily (shiftedComplementSum D η l j) :=
  equivariant_polar_tail_complement_aux D η l j
theorem controlled_approx_prepend_digit_and_up {L} (hL : Uniform2 L) : ControlledApprox (prefixPartitionSum W (j + 1) L) (prependDigit G L) (degree4 D η l j 1 1 L) ∧
    ControlledApprox (prefixPartitionSum W (j + 1) L) (G.up (j + 1) L) (degree4 D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := nondegenerate_indep_first_digit_down hL
  refine ⟨?_, ?_⟩
  · rw [(prefix_partition_sum_succ hL).1, show degree4 D η l j 1 1 L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ windowSum D η l j (down3 p j ∘ L) by
      rw [degree4, weighted_digit_sum_succ (is_admissible_weight_degree_weight (γ := 1) (.const 1)) hL, show degreeWeight η l j 1 1
          0 = 1 by
        funext μ; simp only [degreeWeight, Pi.add_apply]; rcases window_weight_eq_zero_or_one η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact finsetBoxSum_congr fun i hi ↦ congrArg (D.digitCone · _) (funext fun μ ↦ by
        simp only [degreeWeight, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact controlled_approx_box_add_of_indep hi (polar_partitionElement h0.1) (partitionElement_fixedByStabilizer h0.1) (fixed_by_stabilizer_prefix_partition_sum h1) (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion h1) ((equivariant_polar_window_sum D η
        l).eqv.perm_apply_eq_of_fixes_torsion h1) _
      (hG.controlled_approx_of_same_point _ h1)
  · convert (hG.up_properties_of_le h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold degree4; congr 1; funext i μ; simp only [degreeWeight, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem up_le_prepend_digit_of_intermediate {G' : DigitFamily W (j + 1)} (hG' : EquivariantPolarFamily G') (hF : Le G' (partitionValue W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (prependDigit G)) : Le (G'.up (j + 2)) (prependDigit G') := by
  obtain ⟨hUpLe, -, hUpSpec, -⟩ := hG.up_properties_of_le h (Nat.le_succ j)
  have h' : Le ((prependDigit G).up (j + 1 + 1)) (prependDigit G') := by
    rw [prepend_digit_up (Nat.le_succ j) G]; exact prepend_digit_mono hUpLe.eqv hUpSpec hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (balanced_reduce (Nat.le_succ (j + 1))))
    (symmetric_comp_balanced (hG.equivariant_polar_family_prepend_digit h) (balanced_reduce (Nat.le_succ (j + 1)))) (equivariant_polar_prepend_digit hG').eqv
    (le_comp h₂ (balanced_reduce (Nat.le_succ (j + 1))) (reduce_add (Nat.le_succ (j + 1)))) h'
end Good

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
