/- Reading edition
Combines box estimates, a field hypothesis and bounded Gaussian charts with the respective
frame hypotheses to derive two lifted pair height bounds.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Arithmetic.A.AdmissibleDerivationBasisChange
public import P.Arithmetic.E.ExceptionalOrDiscriminantHeightBound
public import P.Arithmetic.S.SharpDiscriminantHeightBoundCore

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open MvPolynomial LiftedPairHeightBounds

theorem lifted_pair_height_bounds : LiftedPairHeightBounds := by
  intro G G' hL hHypFirst hHypSecond hHypThird
  refine ⟨fun hSecondFamily4 => ?_, fun hSecondFamily4 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, hSpec⟩ := exists_admissible_basis_change P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact exceptional_or_height_bound hL hHypFirst hHypSecond hHypThird hSecondFamily4 g (withDerivationBasis P b) T m k N _ p _ hD
          (form_family_bounded_of_basis_change hSpec hB) (gaussian_rank_of_basis_change hSpec hF) hq' F y hy
      | exact exceptional_or_sharp_height_bound hL hHypFirst hHypSecond hHypThird hSecondFamily4 g (withDerivationBasis P b) T m k N _ p _
          hD
          (form_family_bounded_of_basis_change hSpec hB) (gaussian_rank_of_basis_change hSpec hF) hq' F y hy

end ArithmeticCore.EffectiveHeights
