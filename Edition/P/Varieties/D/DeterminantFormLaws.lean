/- Reading edition
Establishes the laws for the determinant form built from s+1 polynomials, including
homogeneity, sign change under permutations, and a Leibniz rule for derivations, via
coefficient extraction identities.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.I.InterleavedDeterminantPolynomials

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2
open SubstitutionDerivativeSystem in
theorem determinant_form_laws : DeterminantFormLaws := by
  intro s N d A _ G h
  have t : ∀ β, components3 d (determinantForm G) β = _ := fun β => coeff_eval_separatedDet G β.1
  refine ⟨fun γ m => ?_, rename_perm_separatedDet G, fun β => ?_, fun γ r => ?_, fun α => ⟨combineExponents α, (coeff_separatedDet G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, separatedDet_linear_combination G, fun _ _ => map_separatedDet G, ac G,
    fun _ _ _ D => coeffDerivation_separatedDet G D⟩
  · have e := indexWeight G h (((coeff_separatedDet G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (determinantForm G).coeff γ = _ from coeff_separatedDet G γ]
    by_cases z : (coeffMatrix16 G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [det_smul_eq_cofactor_expansion]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨combineExponents fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (combineExponents fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (interleave_curry (fun i => γ.curry (l.succAbove i)) i) x).trans (indexWeight G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [coeffMatrix16, Matrix.of_apply, interleave_curry, Matrix.of_apply]
end ProjectiveVarieties2
