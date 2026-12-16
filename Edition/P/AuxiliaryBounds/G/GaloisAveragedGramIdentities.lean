/- Reading edition
Shows that summing the Gram pairing over all Galois conjugates of a finite filtration
factors as the field degree times the product of first moments, for disjointly generated
or globally fixed inputs.
-/

module
public import P.AuxiliaryBounds.G.GaloisActionOnFiltrations
public import P.AuxiliaryBounds.G.GeneratedRestrictionTransfer
public import P.AuxiliaryBounds.C.ConjugatePairingDimension
public import P.AuxiliaryBounds.G.GaloisAveragedGramIdentity
public import P.AuxiliaryBounds.S.SupportedApproximationAndConjugatePairing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset CoordSlot) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit S) (hT : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteRankModel.size2 (S ⊓ h.galoisAct3 σ Unit T) = Fintype.card h.D * FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := ConjugatePairing.dim_pairing_eq_card_mul_sum h S T
  have h2 := DisjointDimensionProduct.linear_independent_of_cover h.A.prod hIJ (h.e Unit S) (ConjugatePairing.generated_restriction_of_generated h I S hS) (h.e Unit T)
    (ConjugatePairing.generated_restriction_of_generated h J T hT)
  rw [h2, h.eqMap, h.eqMap] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteRankModel.size2 (S ⊓ h.galoisAct3 σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * FiniteRankModel.size2 S * FiniteRankModel.size2 T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem sum_gram_conj_of_disjoint (I J : Finset CoordSlot) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.isFiniteBasic y) (hu : h.isFiniteBasic u)
    (hyI : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F I) Unit (y.step a))
    (hStepGen : ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, pairing2 y (h.galoisAction4 σ u) = Fintype.card h.D * y.mean2 * u.mean2 := by
  exact ConjugatePairing.finsum_gram_conj_eq_card_mul_moments h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI hStepGen

theorem sum_gram_conj_of_globally_fixed (p : h.W.M.F) (hp : GloballyFixed p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, pairing2 y (h.galoisAction4 σ p) = Fintype.card h.D * y.mean2 * p.mean2 := by
  exact ConjugatePairing.conjugate_pairing_eq_of_supported h (fun I J hIJ y u hy hu hyI hStepGen => h.sum_gram_conj_of_disjoint I J hIJ y u hy hu hyI hStepGen) p hp y

end Ext

end ZeroEstimates.Field
