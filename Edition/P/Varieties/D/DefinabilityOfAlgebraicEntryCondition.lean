/- Reading edition
Proves that the condition asserting bounded algebraicity of transforming matrix entries
for Gaussian filtration data is uniformly expressible by a formula, using sheared
filtrations and coefficient closure.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableScalarSetCharacterization

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi FermionicMatrices

theorem algebraic_entry_condition_is_formula : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → UniformOverData StabilizerEntriesBounded := by
  intro f hMem _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.toGaloisBasis
  have t := sort_fin2 K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have hMapFiltration := (hMem.1 Γ _ (sort_fin2 K hT)).1 _ hy
  have c := (hMem.1 Γ _ (lift6 K (sort_fin2 K (isNat_add2 K hs (constants6 1))) t)).2
  have a1 := isFormula_ne_zero K (f.more.2.2.2 Γ _ _ hN hg)
  have hEntryVal : IsFormula Γ fun z => ∀ i j, HasBoundedAlgebraicRelation (k z) (D z).y ((D z).g i j) := by
    refine hActive K t fun Δ σ m i hi => hActive K (hOrth3 K m t :) fun Θ τ m' j hj => ?_
    have M := computable_comp3 K m m'
    exact ((f.denominatorInput Θ _ (hOrth3 K M (sort_fin2 K hT) :) _ _ _ (is_nat_comp K M hk :) (isVector_pullback K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (hSizeBound17 K m' hi :) hj :)).2.2 :)
  exact (isFormula_imp K a1 (isFormula_imp K p.2.2 (isFormula_imp K (c _ _ _ hMapFiltration hF hk).1 (isFormula_imp K (c _ _ _ hMapFiltration (p.1 (fun z => (D z).g) hg).1 hk).1 hEntryVal))) :)

end ProjectiveVarieties2.E
