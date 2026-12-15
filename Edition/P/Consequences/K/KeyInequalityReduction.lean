/- Reading edition
Combines a preliminary logarithmic cotangent result with an auxiliary hypothesis to derive
the required conclusion under the key inequality.
-/

module
public import P.Consequences.F.FieldOfDefinitionOfSubgroupCoordinates
public import P.Consequences.F.FiniteCosetCoverByPrimeIdealReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

theorem reduce_key_inequality_of_aux : BaseSpanAndClosureReduction := by
  intro hD hBase
  refine derive_finite_coset_cover _ ?_ hBase
  intro k _ _ r ι ρ hρ ω G hS hKeyIneq hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ hGammaExtra
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, hFSpec⟩ := fg_subgroup_field_of_definition k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS hKeyIneq hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := hGammaExtra q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, hFSpec γ hγ x o hx hxo, hxq, hx'⟩

end ArithmeticResults.LogCotangent2
