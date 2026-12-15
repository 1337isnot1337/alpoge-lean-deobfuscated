/- Reading edition
Defines excess and normalized excess profiles for piecewise linear weight data on disjoint
windows, then expresses lower and upper cone profiles as half of the total sum minus or
plus the excess.
-/

module
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.P.PositiveWeightExcessInequalities
public import P.AuxiliaryBounds.P.PiecewiseExcessPotential

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PiecewiseExcess
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def unitExcess (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def normalizedExcessProfile (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then unitExcess N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def residualLowerProfile (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => lowerProjectiveProfile N a c j μ - ((N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U γ m μ)

theorem one_lt_of_mem_admissibleWindow (hW : StandardWindowConventions) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem measurableSet_admissibleWindow (hW : StandardWindowConventions) : MeasurableSet (admissibleInterval p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem excess_eq_unitExcess_mul {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    positiveWeightExcess N (a - c) m μ = unitExcess N ω m i * μ.toNNReal := by
  unfold positiveWeightExcess unitExcess
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v hWitness
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v hWitness m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [hd v hWitness]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem weightedIndicatorSum_eq_of_mem {U : ι → Set ℝ} (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : weightedIndicatorSum2 U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold weightedIndicatorSum2
  rw [Finset.sum_eq_single i]
  · simp only [indicatorWeight, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := hPairwiseDisjoint2 hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [indicatorWeight, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure PiecewiseLinearInput (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : StandardWindowConventions
  ha : ∀ v, IsDecreasingProfile n (a v)
  hc : ∀ v, IsDecreasingProfile n (c v)
  hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = admissibleInterval p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem two_mul_inv_card_lt_one (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem coe_one_sub_two_inv_card (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (two_mul_inv_card_lt_one N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem normalized_profile_mul_eq_excess (H : PiecewiseLinearInput N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U (normalizedExcessProfile N n ω) m μ = positiveWeightExcess N (a - c) m μ := by
  have hμ1 := one_lt_of_mem_admissibleWindow H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [weightedIndicatorSum_eq_of_mem H.hPairwiseDisjoint2 _ m hi]
  by_cases hm : m < n
  · rw [excess_eq_unitExcess_mul N H.hω m i (by linarith) hi]
    simp only [normalizedExcessProfile, if_pos hm]
    have hOneSubTwoInvCardNeZero : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (two_mul_inv_card_lt_one N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (unitExcess N ω m i), mul_div_assoc, div_self hOneSubTwoInvCardNeZero, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [normalizedExcessProfile, if_neg hm, zero_mul, mul_zero]
    symm
    unfold positiveWeightExcess
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem excess_le_sum_add (H : PiecewiseLinearInput N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (positiveWeightExcess N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := one_lt_of_mem_admissibleWindow H.hW hμ
  refine (excess_le_sum N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem lower_eq_half_sum_sub_excess (H : PiecewiseLinearInput N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (lowerProjectiveProfile N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - positiveWeightExcess N (a - c) j μ) / 2 := by
  have hle : positiveWeightExcess N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact excess_le_sum_add H j hμ
  unfold lowerProjectiveProfile ZeroEstimates.cut2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem upper_eq_half_sum_add_excess (H : PiecewiseLinearInput N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    (upperProjectiveProfile N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + positiveWeightExcess N (a - c) j μ) / 2 := by
  unfold upperProjectiveProfile ZeroEstimates.cut2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end ZeroEstimates.Cone.PiecewiseExcess
