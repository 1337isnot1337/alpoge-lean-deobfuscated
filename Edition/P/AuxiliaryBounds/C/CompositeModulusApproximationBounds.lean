/- Reading edition
Defines a composite approximant from residue profiles and digit partitions, then combines
band, perturbation and rectangle estimates to obtain Gram and squared norm bounds.
-/

module
public import P.AuxiliaryBounds.P.PrimeComponentConstruction
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.V.VanishingWeightsFromBandApproximantsPart2
public import P.AuxiliaryBounds.C.CompositeModulusDigitComparison
public import P.AuxiliaryBounds.C.CompositeModulusNormalization
public import P.AuxiliaryBounds.C.CompositeModulusOverflow
public import P.AuxiliaryBounds.C.CompositeModulusPolarEnergyBound
public import P.AuxiliaryBounds.C.CompositeModulusSplitDistance
public import P.AuxiliaryBounds.I.IndependentBoxGramIdentities
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusData

def compositeApproximant (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) : w.W.M.F :=
  (w.combinedApproximant (fun i : κ × Fin D.N => D.weightsA i.1) (fun i o => reduceCoords (targetModulus i.1) (X i o)) ⊞₂
      (w.combinedApproximant (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ partitionValue w.W (fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)))) ⊞₂
    partitionValue w.W (fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o))

end CompositeModulusData

open Classical in
theorem CompositeModulusData.exists_bounded_composite_approximants (hH : BandApproximantExists L) (hR : PerturbationDistanceBound L) (hAuxBound13 : TruncatedRectangleEstimate L) :
    ∃ cG : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus, Uniform2 (fun o i => X i o) →
    ∃ (ŷ basePoint6 : w.W.M.F) (targetType : Type) (_ : Fintype targetType) (Z : SampleDomain → targetType),
      Uniform2 (fun o => ((fun i => X i o), Z o)) ∧
      InFixedPolar ŷ ∧ ŷ.mean2 = 0 ∧ Invariant2 (fun o i => X i o) ŷ ∧
      dist (D.compositeApproximant X) ŷ ≤ (D.innerScale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      InFixedPolar basePoint6 ∧ basePoint6.mean2 = 0 ∧ Invariant2 Z basePoint6 ∧
      w.PathApproximation basePoint6 (D.innerScale.T ^ cG) (D.g.β * D.innerScale.T ^ cG) (D.innerScale.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.stageFactor p).b (ŷ ⊞₂ basePoint6) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ResiduePair i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.innerScale.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.innerScale.T) ∧
      pairing2 (ŷ ⊞₂ basePoint6) (D.jointPartitionElement X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ResiduePair i.1)) +
        Fintype.card κ * D.N / D.innerScale.T ∧
      norm2 (ŷ ⊞₂ basePoint6) ^ 2 ≤ D.innerScale.T ^ 9 := by
  obtain ⟨constC, hC⟩ := CompositeModulusEstimates.exists_threshold_local_error_bound hAuxBound13
  obtain ⟨cF, hF⟩ := CompositeModulusEstimates.exists_threshold_gram_le_inv hH hR
  obtain ⟨pushConst, hPushforward⟩ := CompositeModulusEstimates.exists_compatible_family hH (max (max constC cF) 20)
  refine ⟨max (max pushConst (4 * max (max constC cF) 20 + 4)) (max constC cF), ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ D hC1Large hk hc X hX
  set a := max (max constC cF) 20 with hAEq6
  have hPushConstLe : pushConst ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC1Large
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC1Large
  have hOffsetLe : constC ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC1Large
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC1Large
  have hTwentyLeA : 20 ≤ a := le_max_right _ _
  have hOffsetLeA : constC ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := CompositeModulusEstimates.neZero_m0 D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := CompositeModulusEstimates.exists_scale_triple D a hTwentyLeA ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, hSqrtBound, -, -, hse, hsAux⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.hInnerScale.2.1
  have hYEq : s.Y = D.sc.Y := hsY.trans D.hInnerScale.2.2.2.1
  have hEEq : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨weightsA, JB, hLimitData, J, hExists, hJB⟩ := hPushforward D hPushConstLe hk hc s s₁ hs h₁
  have hPushAux := CompositeModulusEstimates.composite_digit_comparison_bound D hTwentyLeA hs h₁ hU weightsA JB hLimitData J
  have hPlainLimit := Setup2.dist_composite_split_le_sqrt_card (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.hConstants2 i.1)
    (fun i => D.iA i.1) (fun i => D.tA i.1) (m0 := w.m0) (v₁ := D.v₁) (q := commonModulus) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (targetModulus := fun i => targetModulus i.1)
    (fun i => by rw [D.hModulusProduct i.1]; simp only [CompositeModulusData.M, CompositeModulusData.N₀]; ring) (fun i => D.hQFactorization i.1)
    (fun i => weightsA i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => hPushAux i.1 Y hY) X hX
  obtain ⟨targetType, hLogQ, Z, basePoint6, hXZ, hMReal, hIndependence, hProductAux, hS, hSAux, hSn, hSA, hSAuxTail⟩ :=
    hC D hOffsetLe hk hc s hsn' hYEq hSqrtBound (Setup2.HasBalancedWitness.mono w hOffsetLeA hsAux) J X hX
  have hFApplied := hF D hcF hk hc s hsn' hYEq hSqrtBound (Setup2.HasBalancedWitness.mono w haF hsAux) J X hX
  obtain ⟨hClosed, hMean, hPointCount, hyAux⟩ := CompositeModulusEstimates.composite_polar_and_energy_bound D (by omega) hk hSqrtBound J X hX
  have hswap := Setup2.generator_section_swap_of_indep w (fun i : κ × Fin D.N => J i.1) (CompositeModulusEstimates.reduceToModulus D X)
    (fun i o => D.fineDigits X i o) Z basePoint6 hMReal hIndependence ⟨hProductAux, hSAux⟩
  have hHundredLeT : (100 : ℝ) ≤ D.innerScale.T := D.innerScale.hundred_le_T
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.innerScale.T ^ 5)⁻¹ := by
    rw [hEEq, hse, hSqrtBound]
    have hTPowPos : 0 < D.innerScale.T ^ a := by positivity
    have hTEightLe : D.innerScale.T ^ 8 ≤ D.innerScale.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.innerScale.T ^ 2) * D.innerScale.T ^ 5 ≤ D.innerScale.T ^ 8 := by
      have : 50 + 50 * D.innerScale.T ^ 2 ≤ D.innerScale.T ^ 3 := by nlinarith
      calc (50 + 50 * D.innerScale.T ^ 2) * D.innerScale.T ^ 5 ≤ D.innerScale.T ^ 3 * D.innerScale.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.innerScale.T ^ 8 := by ring
    rw [show 50 * (D.innerScale.T ^ a)⁻¹ + 50 * (D.innerScale.T ^ 2 * (D.innerScale.T ^ a)⁻¹) =
        (50 + 50 * D.innerScale.T ^ 2) / D.innerScale.T ^ a by ring, div_le_iff₀ hTPowPos, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.combinedConjugateBoxSum (fun i : κ × Fin D.N => J i.1) (CompositeModulusEstimates.reduceToModulus D X) ⊞₂
      partitionValue w.W (fun o i => D.fineDigits X i o), basePoint6, targetType, hLogQ, Z, hXZ, hClosed, hMean, hPointCount, ?_, hProductAux, hS, hSAux,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.compositeApproximant X = (w.combinedApproximant (fun i : κ × Fin D.N => weightsA i.1) (fun i o => reduceCoords (targetModulus i.1) (X i o)) ⊞₂
          (w.combinedApproximant (fun i : κ × Fin D.N => JB i.1) X ⊞₂ partitionValue w.W (fun o i => highResidues (targetModulus i.1) (D.v' i.1) (X i o)))) ⊞₂
        partitionValue w.W (fun o i => lowOuterResidues w.m0 (D.M i.1) D.v₁ (targetModulus i.1) (X i o)) := by
      simp only [CompositeModulusData.compositeApproximant, Setup2.combinedApproximant, hExists, hJB]
    rw [e1]
    refine hPlainLimit.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact hSAuxTail p hp
  · rw [hswap]
    have h := Setup2.gram_reduced_generator_le w (fun i : κ × Fin D.N => J i.1) (CompositeModulusEstimates.reduceToModulus D X)
      (fun i o => D.fineDigits X i o) Z basePoint6 hMReal hIndependence ⟨hProductAux, hSAux⟩ D.N₀ (θ := 1 / s.T) hFApplied
    clear hC hF hPushforward hPushAux hPlainLimit
    rw [hSqrtBound] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, Setup2.norm_sq_generator_section w (fun i : κ × Fin D.N => J i.1) (CompositeModulusEstimates.reduceToModulus D X)
      (fun i o => D.fineDigits X i o) Z basePoint6 hMReal hIndependence ⟨hProductAux, hSAux⟩]
    have h0 := normOf_nonneg basePoint6
    have hNormSqLe : norm2 basePoint6 ^ 2 ≤ D.innerScale.T ^ 8 := by
      calc norm2 basePoint6 ^ 2 ≤ (D.innerScale.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.innerScale.T ^ 8 := by ring
    linarith

end ZeroEstimates.Field.Quantitative2
