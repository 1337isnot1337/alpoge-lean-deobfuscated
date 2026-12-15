/- Reading edition
Defines Galois-summed moments and pairings of level profiles, families of good partial
points, and uniform scale families, showing combined sums are good points with squared
norm near the total moment.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisVanishingWeightGramBounds
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def galoisMomentSum (sc : InfiniteDepthScaling) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, totalWeight5 sc.n (a (γ, τ'))

def galoisPairingSum (sc : InfiniteDepthScaling) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, crossEnergy sc.n (a (γ, τ')) (a (γ, τ'))

structure StructuralData (sc : InfiniteDepthScaling) (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (SampleDomain → ResidueVector w.D (AlgNumbers γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  outputNode : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X → InFixedPolar (part γ X)
  fix : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X → PrimeCoordinates.Invariant2 X (part γ X)
  mem_all : ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), (∀ γ, Uniform2 (X γ)) →
    w.IsGoodCombinedPoint sc a (fun γ => w.galoisIntegerLift 1 (X γ)) (coneSum Finset.univ fun γ => part γ (X γ))
  gram_error_le : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X → |pairing2 (part γ X) (partitionValue w.W X) - galoisMomentSum sc a γ| ≤ o
  neg_le : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X → ∀ B : SignedDigitExpansion, norm2 (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -galoisMomentSum sc a γ - o ≤ pairing2 (part γ X) (B.neg2 w.W)
  gram : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X → |norm2 (part γ X) ^ 2 - galoisPairingSum sc a γ| ≤ o
  norm_sq_eq_weighted_step_sum : ∀ γ (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)), Uniform2 X →
    norm2 (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem pairing_zero_left3 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : crossEnergy n 0 b = 0 := by
  simp [crossEnergy]

private theorem pairing_zero_right (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : crossEnergy n b 0 = 0 := by
  simp [crossEnergy]

private theorem moment_zero (n : ℕ) : totalWeight5 n 0 = 0 := by
  simp [totalWeight5]

private theorem pairing_self_of_indicator (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    crossEnergy n b b = totalWeight5 n b := by
  unfold crossEnergy totalWeight5
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem pairingSum_eq_momentSum_of_indicator (sc : InfiniteDepthScaling) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hPairZeroOne : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : galoisPairingSum sc a γ = galoisMomentSum sc a γ := by
  classical
  have hg : ∀ τ' τ'', crossEnergy sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then totalWeight5 sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', pairing_self_of_indicator _ _ (hPairZeroOne γ)]
    · rw [hβ γ τ' h', pairing_zero_left3]
    · rw [hβ γ τ'' h, pairing_zero_right]
  unfold galoisPairingSum galoisMomentSum
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, moment_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def StructuralData.point2 (Λ : w.StructuralData sc ν AlgNumbers a o) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) : w.W.M.F :=
  coneSum Finset.univ fun γ => Λ.part γ (X γ)

theorem StructuralData.isGoodCombinedPoint_sum (Λ : w.StructuralData sc ν AlgNumbers a o) {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : ∀ γ, Uniform2 (X γ)) :
    w.IsGoodCombinedPoint sc a (fun γ => w.galoisIntegerLift 1 (X γ)) (Λ.point2 X) :=
  Λ.mem_all X hX

theorem StructuralData.abs_normSq_sum_sub_le (Λ : w.StructuralData sc ν AlgNumbers a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hPairZeroOne : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)}
    (hX : Uniform2 (fun t γ => X γ t)) :
    |norm2 (Λ.point2 X) ^ 2 - ∑ γ, galoisMomentSum sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := nondegenerate_family_iff.mp hX
  have hx : ∀ γ, InFixedPolar (Λ.part γ (X γ)) ∧ PrimeCoordinates.Invariant2 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.outputNode γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : norm2 (Λ.point2 X) ^ 2 = ∑ γ, norm2 (Λ.part γ (X γ)) ^ 2 :=
    (splitPowerCoordinates (h := w.toLocalExpansionData) hI hx hx).2.1
  have hg : ∀ γ, galoisPairingSum sc a γ = galoisMomentSum sc a γ := pairingSum_eq_momentSum_of_indicator sc β hβ hPairZeroOne
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (norm2 (Λ.part γ (X γ)) ^ 2 - galoisMomentSum sc a γ)|
      ≤ ∑ γ, |norm2 (Λ.part γ (X γ)) ^ 2 - galoisMomentSum sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ term2 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure UniformScaleFamily (scale11 : InfiniteDepthScaling) (σ : L ≃ₐ[ℚ] L) (κ : Type) (weights7 : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  familyOfModulus : ∀ (α : κ) (N : ℕ) [NeZero N], scale11.Y ^ scale11.n * (β * scale11.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ scale11.T → w.VanishingWeights scale11 σ N (weights7 α)

variable {w}

def UniformScaleFamily.IsAdmissibleExtension {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.UniformScaleFamily scale11 σ κ weights7 β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ scale11.Y ^ scale11.n * (β * scale11.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ scale11.T

def UniformScaleFamily.sumAdmissibleExtensions {scale11 : InfiniteDepthScaling} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {weights7 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.UniformScaleFamily scale11 σ κ weights7 β c) (N : κ → ℕ) (hN : U.IsAdmissibleExtension N) (X : ∀ α, SampleDomain → ResidueVector w.D (N α)) : w.W.M.F :=
  coneSum Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.familyOfModulus α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end Setup2

end ZeroEstimates.Field.Quantitative2
