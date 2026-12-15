/- Reading edition
Proves Gram superadditivity over box sums with equality under cancellation, and bounds the
Gram pairing of selector slot sums against partition elements by Galois moment sums up to
an error.
-/

module
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.G.GaloisVanishingWeightGramBounds
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.SlotExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

namespace SlotGramEstimates

theorem sum_gram_le_foldr2 (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => pairing2 z (u i)).sum ≤ pairing2 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [inner_box_left_of_compatible z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem sum_gram_le_finsetBoxSum (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, pairing2 z (u i) ≤ pairing2 z (coneSum s u) := by
  have h := sum_gram_le_foldr2 w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem gram_foldr_eq_of_cancels {n n' : w.W.M.F} (hTopNegCompatible : Filtration2.IsOpposite n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, Filtration2.CancelsOnSteps n n' (u i)) :
    pairing2 n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => pairing2 n (u i)).sum ∧
      Filtration2.CancelsOnSteps n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (hTopNegCompatible.compatible_iff_inner_add_eq_zero 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [hTopNegCompatible.inner_box_of_compatible ha ih'.2, ih'.1], hTopNegCompatible.compatible_box ha ih'.2⟩

theorem gram_finset_box_sum {n n' : w.W.M.F} (hTopNegCompatible : Filtration2.IsOpposite n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, Filtration2.CancelsOnSteps n n' (u i)) : pairing2 n (coneSum s u) = ∑ i ∈ s, pairing2 n (u i) := by
  have h := (gram_foldr_eq_of_cancels w hTopNegCompatible u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem totalWeight_zero (n : ℕ) : totalWeight5 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [totalWeight5]

theorem scaled_errors_le_quadratic_bound (sc : InfiniteDepthScaling) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.tPowInvPos
  have hT := sc.hundred_le_T
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end SlotGramEstimates

open Classical in
theorem gram_slotSum_partition_close {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) :
    |pairing2 (w.selectorSlotSum stepSet2 J γ X) (partitionValue w.W X) - Setup2.galoisMomentSum sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hX (FiniteProbability.indep_const_unit hX.1)
  have hB' : Setoid.ker X = B.coord3 := hB
  have hPartEqTop : partitionValue w.W X = B.top w.W := by
    unfold partitionValue SignedDigitExpansion.top; rw [hB']
  have hTopNegCompatible := LowerBound.top_neg_isOpposite w.toLocalExpansionData B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have hBoxSumEq2 : w.selectorSlotSum stepSet2 J γ X = coneSum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ stepSet2
    · rw [hy]; simp only [dif_pos h]
      exact LowerBound.cancelsOnSteps_of_on2 w.toLocalExpansionData B (Invariant2.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.refinesBlock X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (hTopNegCompatible.compatible_iff_inner_add_eq_zero 0).2 (by simp)
  have hGramBound7 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |pairing2 (B.top w.W) (y τ') - totalWeight5 sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ stepSet2
    · rw [hy]; simp only [dif_pos h]
      rw [inner_comm, ← hPartEqTop]
      exact Setup2.VanishingWeights.gram_partition_near_totalWeight w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, inner_zero_right2, ha0 _ h, SlotGramEstimates.totalWeight_zero, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.tPowInvPos.le) (by linarith [sc.hundred_le_T])
  rw [hBoxSumEq2, hPartEqTop, inner_comm, SlotGramEstimates.gram_finset_box_sum w hTopNegCompatible _ _ hk, Setup2.galoisMomentSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hGramBound7).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (SlotGramEstimates.scaled_errors_le_quadratic_bound sc _ hg).1.trans ho

open Classical in
theorem gram_slotSum_lower_bound {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) (B : SignedDigitExpansion) (hB : norm2 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -Setup2.galoisMomentSum sc a γ - o ≤ pairing2 (w.selectorSlotSum stepSet2 J γ X) (B.neg2 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have hBoxSumEq2 : w.selectorSlotSum stepSet2 J γ X = coneSum Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hGramBound7 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -totalWeight5 sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ pairing2 (B.neg2 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ stepSet2
    · rw [hy]; simp only [dif_pos h]
      rw [inner_comm]
      exact Setup2.VanishingWeights.gram_signedDigit_lower_bound w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, inner_zero_right2, ha0 _ h, SlotGramEstimates.totalWeight_zero]
      have := sc.tPowInvPos
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum hGramBound7).trans (SlotGramEstimates.sum_gram_le_finsetBoxSum w (B.neg2 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (SlotGramEstimates.scaled_errors_le_quadratic_bound sc _ hg).2
  rw [hBoxSumEq2, inner_comm]
  unfold Setup2.galoisMomentSum
  linarith

end ZeroEstimates.Field.Quantitative2.SlotExtension
