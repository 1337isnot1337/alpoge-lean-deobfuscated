/- Reading edition
Combines polynomial definability, coefficient closure and formula rules for approximation
predicates to show the approximation condition on Gaussian filtration data is uniformly
expressible by a formula over parameter families.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableFamilyQuantifierLemmas

set_option autoImplicit false
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi DiagonalCoefficientSums

theorem DiagonalCoefficientSums.isFormula_goodHomogeneousSystem (K : GaloisBasis) (mem : CoefficientLaws) (right_base_of_compatible_forms : PolynomialClosureLaws) (determinantForm : FormOperationLaws) (can : AdaptedKernelDefinable) (hAuxInput19 : SmoothnessDataDefinable) {Γ : EncodedContext} (D : Γ.α → SystemData3) {e : Γ.α → ℕ} (hs : bigN Γ fun z => (D z).s)
    (hN : bigN Γ fun z => (D z).N) (hn : bigN Γ fun z => (D z).n) (hd : bigN Γ fun z => (D z).d) (ha : bigN Γ fun z => (D z).a) (hb : bigN Γ fun z => (D z).b) (he : bigN Γ e)
    (hG : HasScaledHomogeneousFamily Γ fun z => (D z).G) : IsFormula Γ fun z => GoodHomogeneousSystem (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := sort_fin2 K (bigN_succ K hs)
  have V := sort_fin2 K hN
  have c := isNat_sub K hN (bigN_succ K hn)
  have s := hAuxInput19 Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := isFormula_and2 K (hLogNorm3 K (constants6 1) hd) (hLogNorm3 K (bigN_succ K hn) hN)
  have h2 := hActive K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (hOrth3 K m V)).2 (fun _ => Set.univ) _ _ (unit_univ_local_expansion K Θ) (hPointwise6 K (fun z => (D z).G) m hG hj) (is_nat_comp K m hd)).2.2.1
  have h3 := ((determinantForm Γ _ _ hs hN).2 _ ((determinantForm Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (right_base_of_compatible_forms.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := hActive K V (Φ := fun z l => HasBoundedIdealRepresentation Set.univ (e z) (withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (right_base_of_compatible_forms.1 Θ _ (hOrth3 K m V)).1 l hl
    exact mem.2.1 Θ _ (hOrth3 K m (is_index_sum K J (lift6 K (isType_fin_arrow K J c) (isType_fin_arrow K V c)))) _ (fun b => withJacobianMinors ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (is_nat_comp K m hN)
      (expansion_reindex_family K (fun z => withJacobianMinors ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (unit_univ_local_expansion K Θ) (is_nat_comp K m he) (((right_base_of_compatible_forms.1 Θ _ (hOrth3 K m V)).2.2.1 _ _ x x).2.2.2.1 _ (is_nat_comp K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (isFormula_and2 K h1 (isFormula_and2 K h2 (isFormula_and2 K h3 (isFormula_and2 K s.1 (isFormula_and2 K s.2 (isFormula_imp K h4 h5))))) :)

theorem approximation_condition_is_formula : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → AdaptedKernelDefinable → SmoothnessDataDefinable → GeometricPointDefinable := by
  intro f mem right_base_of_compatible_forms determinantForm can hAuxInput19 Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.toGaloisBasis
  exact forall_le_definable K hk (Φ := fun z e => GoodHomogeneousSystem (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => DiagonalCoefficientSums.isFormula_goodHomogeneousSystem K mem right_base_of_compatible_forms determinantForm can hAuxInput19 (fun b => D (σ b)) (is_nat_comp K m hs :) (is_nat_comp K m hN :)
    (is_nat_comp K m hn :) (is_nat_comp K m hd :) (is_nat_comp K m ha :) (is_nat_comp K m hb :) he (expansion_reindex_family K (fun z => (D z).G) m hG)
end ProjectiveVarieties2.E
