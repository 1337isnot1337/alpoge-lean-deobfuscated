/- Reading edition
Shows uniformly that some integrally invertible matrix makes transformed form coefficients
satisfy bounded annihilating polynomials, establishing label symmetry definability.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableScalarSetCharacterization

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi FermionicMatrices

theorem hRelAdd.isFormula_exists_bounded_coordinate_change (K : GaloisBasis) (hBoundedValues : BoundedValueFormulas) (hCoeffLaws : CoefficientLaws) (pl : FormOperationLaws) {Γ : EncodedContext} {s N T p e : Γ.α → ℕ} {F : ∀ a, MultiForm (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : bigN Γ s) (hN : bigN Γ N) (hT : bigN Γ T) (hp : bigN Γ p) (he : bigN Γ e)
    (hF : IsDefinablePolynomialFamily Γ F) (hy : Vec2 Γ y) (hw : Vec2 Γ w) : IsFormula Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, HasBoundedAlgebraicRelation (e a) (y a) (g i j)) ∧
        ∀ α, (linearSubst4 g (F a)).coeff α ∈ {t | HasBoundedAlgebraicRelation (e a) (w a) t} := by
  have t := sort_fin2 K hN
  refine isFormula_exists_matrix2 K t t fun Δ σ μ g hg => isFormula_exists_matrix2 K (hOrth3 K μ t :) (hOrth3 K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := computable_comp3 K μ μ'
  have a1 := isFormula_mul_eq_one K (hOrth3 K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (isVector_pullback K μ' hg :) hg'
  have hClosed : IsSizeBounded2 Δ fun b => {t | HasBoundedAlgebraicRelation (e (σ b)) (w (σ b)) t} := local_expansion_of_pointwise_membership K (Z := fun b => {t | HasBoundedAlgebraicRelation (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((hBoundedValues Ξ _ (hOrth3 K (computable_comp3 K μ μ'' :) (sort_fin2 K hp) :) _ _ c (is_nat_comp K (computable_comp3 K μ μ'' :) he :) (isVector_pullback K (computable_comp3 K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((hCoeffLaws.1 Δ _ (hOrth3 K μ (lift6 K (sort_fin2 K (isNat_add2 K hs (constants6 1))) t) :)).2 _ _ _ hClosed
    (((pl Δ _ _ (is_nat_comp K μ hs :) (is_nat_comp K μ hN :)).2 _ (isPolynomial_pullback K μ hF :)).1 g hg).1 (is_nat_comp K μ he :)).1
  have a2 : IsFormula Δ fun b => ∀ i j, HasBoundedAlgebraicRelation (e (σ b)) (y (σ b)) (g b i j) := by
    refine hActive K (hOrth3 K μ t :) fun Ξ ρ m i hi => hActive K (hOrth3 K (computable_comp3 K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := computable_comp3 K (computable_comp3 K μ m :) m'
    exact ((hBoundedValues Ψ _ (hOrth3 K M' (sort_fin2 K hT) :) _ _ _ (is_nat_comp K M' he :) (isVector_pullback K M' hy :) (e2 K (computable_comp3 K m m' :) hg (hSizeBound17 K m' hi :) hj :)).2.2 :)
  exact (isFormula_and2 K a1 (isFormula_comp K μ' (isFormula_and2 K a2 a3) :) :)

theorem label_symmetry_laws_hold : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → LabelSymmetryDefinable :=
  fun f hCoeffLaws _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (hRelAdd.isFormula_exists_bounded_coordinate_change f.toGaloisBasis f.denominatorInput hCoeffLaws pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end ProjectiveVarieties2.E
