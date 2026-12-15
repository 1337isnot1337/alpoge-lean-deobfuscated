/- Reading edition
Proves finiteness of fixed-degree forms with coefficients in a finite set, preservation of
homogeneity under linear substitution, and finiteness for bounded number-field heights.
-/

import Mathlib

namespace SmoothHypersurfaces2.BoundedHomogeneousForms
open MvPolynomial
variable {K : Type} [Field K] {n d : ℕ}
theorem fin {s : Set K} (h : s.Finite) : {F : MvPolynomial (Fin n) K | F.IsHomogeneous d ∧ ∀ α, F.coeff α ∈ s}.Finite :=
  Set.Finite.of_finite_image (f := fun F (α : Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d) => F.coeff α)
    ((Set.Finite.pi' fun _ => h).subset (Set.image_subset_iff.2 fun _ m α => m.2 α)) fun F m G m' e => MvPolynomial.ext _ _ fun α => by
      by_cases u : α.degree = d
      · exact congrFun e ⟨α, Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans u, Finset.subset_univ _⟩⟩
      · rw [m.1.coeff_eq_zero u, m'.1.coeff_eq_zero u]
theorem hom {F : MvPolynomial (Fin n) K} (h : F.IsHomogeneous d) (a : K) (g : Matrix (Fin n) (Fin n) K) :
    (C a * aeval (fun i => ∑ j, C (g i j) * X j) F : MvPolynomial (Fin n) K).IsHomogeneous d :=
  (one_mul d ▸ h.aeval _ fun _ => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X K j).C_mul _).C_mul a
theorem left_combined_of_linear_input [NumberField K] (B : ℝ) : {x : K | Height.logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
end SmoothHypersurfaces2.BoundedHomogeneousForms
