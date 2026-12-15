/- Reading edition
Establishes uniform definability of the coordinate index type and of the canonical
reduction data witnessing invertibility of the infinitesimal action and power membership.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableScalarSetCharacterization

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi
namespace FermionicMatrices

variable (K : GaloisBasis) (hClosure29 : CoefficientLaws) (pf : PolynomialClosureLaws) (pl : FormOperationLaws) {Γ : EncodedContext} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, MultiForm (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → CoordIndex (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : bigN Γ s) (hN : bigN Γ N) (he : bigN Γ e)
include K hs hN

theorem coordIdx_finiteType : IsPrimrecBoundedIndex Γ fun a => CoordIndex (s a) (N a) := lift6 K (sort_fin2 K (isNat_add2 K hs (constants6 1))) (sort_fin2 K hN)

include he

theorem one2 (hDataZ : IsSizeBounded2 Γ Z) (hz : Vec2 Γ fun a (u : Fin (e a) × CoordIndex (s a) (N a)) => z a u.1 u.2)
    (hm : Vec2 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    IsFormula Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine hActive K (sort_fin2 K he) fun Δ σ μ t ht => isFormula_and2 K (hActive K (hOrth3 K μ (coordIdx_finiteType K hs hN) :) fun Θ τ μ' q hq => ?_)
    (hActive K (hOrth3 K μ (lift6 K (sort_fin2 K hN) (sort_fin2 K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (isFormula_mem_of_admissible K (computable_comp3 K μ μ' :) hDataZ (e2 K (computable_comp3 K μ μ' :) hz (hSizeBound17 K μ' ht :) hq :) :)
  · exact (isFormula_mem_of_admissible K (computable_comp3 K μ μ' :) hDataZ (e2 K (computable_comp3 K μ μ' :) hm hu (hSizeBound17 K μ' ht :) :) :)

include pf pl

theorem isFormula_dual_evaluation (hF : IsDefinablePolynomialFamily Γ F) (hz : Vec2 Γ fun a (u : Fin (e a) × CoordIndex (s a) (N a)) => z a u.1 u.2)
    (hm : Vec2 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    IsFormula Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (matrixAction2 Y (F a)) = Y u.1 u.2 := by
  refine isFormula_forall_matrix2 K (sort_fin2 K hN) (sort_fin2 K hN) fun Δ σ μ Y hY => hActive K (hOrth3 K μ (lift6 K (sort_fin2 K hN) (sort_fin2 K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (is_nat_comp K μ hs :) (is_nat_comp K μ hN :)).2 _ (isPolynomial_pullback K μ hF :)).1 Y hY).2
  have M := computable_comp3 K μ μ'
  refine eq K (admissible_sum_of_pointwise K (hOrth3 K M (sort_fin2 K he) :) fun Ξ ρ μ'' t ht => ?_) (definable_comp_apply2 K μ' hY hu :)
  have M' := computable_comp3 K M μ''
  have hA' := isPolynomial_pullback K (computable_comp3 K μ' μ'' :) hA
  exact (segmentProfile K (e2 K M' hm (hSizeBound17 K μ'' hu :) ht :)
    (((pf.1 Ξ _ (hOrth3 K M' (coordIdx_finiteType K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include hClosure29

theorem isFormula_bounded_power_representation (hc : bigN Γ c) (hDataZ : IsSizeBounded2 Γ Z) (hF : IsDefinablePolynomialFamily Γ F) (hz : Vec2 Γ fun a (u : Fin (e a) × CoordIndex (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : Datum2 Γ l) :
    IsFormula Γ fun a => HasBoundedIdealRepresentation (Z a) (e a) (withJacobianMinors (c a) fun t => specializeForm (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : HasScaledHomogeneousFamily Γ fun a t => specializeForm (F a) (z a t) := hasExpansion_family_of_pointwise K (G := fun a t => specializeForm (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (is_nat_comp K μ hs :) (is_nat_comp K μ hN :)).2 _ (isPolynomial_pullback K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (sort_fin2 K hN)).1 l hl
  exact (hClosure29.2.1 Γ _ (is_index_sum K (sort_fin2 K he) (lift6 K (isType_fin_arrow K (sort_fin2 K he) hc) (isType_fin_arrow K (sort_fin2 K hN) hc))) N _ hN
    ((pf.2 Γ _ (sort_fin2 K he) N _ hN hG).2 c hc) Z e _ hDataZ he (((pf.1 Γ _ (sort_fin2 K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem isFormula_hasIntegralGoodData (hc : bigN Γ c) (hDataZ : IsSizeBounded2 Γ Z) (hF : IsDefinablePolynomialFamily Γ F) : IsFormula Γ fun a => HasIntegralGoodData (Z a) (c a) (e a) (F a) := by
  unfold HasIntegralGoodData
  refine isFormula_and2 K ((hClosure29.1 Γ _ (coordIdx_finiteType K hs hN)).2 Z F e hDataZ hF he).1 (isFormula_exists_matrix2 K (coordIdx_finiteType K hs hN) (sort_fin2 K he) fun Δ σ μ z hz =>
    isFormula_exists_matrix2 K (hOrth3 K μ (sort_fin2 K he) :) (hOrth3 K μ (lift6 K (sort_fin2 K hN) (sort_fin2 K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := computable_comp3 K μ μ'
  have hz' := isVector_pullback K μ' hz
  have a1 := one2 K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (is_nat_comp K M hs :) (is_nat_comp K M hN :) (is_nat_comp K M he :) (pS K M hDataZ :) hz' hm
  have a2 := isFormula_dual_evaluation K pf pl (z := fun b => z (τ b)) (is_nat_comp K M hs :) (is_nat_comp K M hN :) (is_nat_comp K M he :) (isPolynomial_pullback K M hF :) hz' hm
  refine isFormula_and2 K a1 (isFormula_and2 K a2 (hActive K (hOrth3 K M (sort_fin2 K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := computable_comp3 K M μ''
  exact (isFormula_bounded_power_representation K hClosure29 pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (is_nat_comp K M' hs :) (is_nat_comp K M' hN :) (is_nat_comp K M' he :)
    (is_nat_comp K M' hc :) (pS K M' hDataZ :) (isPolynomial_pullback K M' hF :) (isVector_pullback K μ'' hz' :) hl :)

end FermionicMatrices

theorem canonical_data_definable : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → CanonicalDataDefinable :=
  fun f hClosure29 pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (FermionicMatrices.isFormula_hasIntegralGoodData f.toGaloisBasis hClosure29 pf pl hs hN he hk ((hClosure29.1 Γ _ (sort_fin2 f.toGaloisBasis hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end ProjectiveVarieties2.E
