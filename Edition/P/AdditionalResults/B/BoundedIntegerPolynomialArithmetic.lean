/- Reading edition
Derives closure of bounded integer polynomials under monotonicity, variables, constants,
subtraction, multiplication, powers, renaming, substitution, finite sums and products,
determinants and coefficient extraction from a single packaged lemma.
-/

import P.AdditionalResults.D.DefinableFamiliesAndAlgebraicHeightStatements
import P.AdditionalResults.P.ParameterSpecializationEvaluationIdentities
set_option autoImplicit false

namespace SupplementaryConsequences.C.Construction16
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem bounded_mono184 (h : g ≤ g') (p : Bounded2 g P) : Bounded2 g' P := (shiftedVertexProduct σ σ g g' P P).1 h p
theorem busemann_zero_left : Bounded2 g (0 : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ g g 0 0).2.1
theorem bounded_X8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ 0 0 0 0).2.2.1 i
theorem bounded_one6 : Bounded2 0 (1 : MvPolynomial σ ℤ) := (shiftedVertexProduct σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem bounded_sub7 (p : Bounded2 g P) (q : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (shiftedVertexProduct σ σ g g P (-Q)).2.2.2.2.2.1 p ((shiftedVertexProduct σ σ g g Q Q).2.2.2.2.1 q)
theorem bounded_mul50 (p : Bounded2 g P) (q : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (shiftedVertexProduct σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem bounded_pow3 (p : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := (shiftedVertexProduct σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem bounded_rename42 (p : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) := (shiftedVertexProduct σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem bounded_aeval2 (p : Bounded2 g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (shiftedVertexProduct σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem bounded_sum_and_prod2 [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, Bounded2 g (f i)) :
    Bounded2 (g + card τ) (∑ i, f i) ∧ Bounded2 (card τ * g) (∏ i, f i) :=
  (shiftedVertexProduct σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem bounded_det5 [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (shiftedVertexProduct σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem bounded_coeff_sumAlgEquiv2 {R : MvPolynomial (σ ⊕ τ) ℤ} (q : Bounded2 g R) (a) : Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (shiftedVertexProduct σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end SupplementaryConsequences.C.Construction16
