/- Reading edition
Proves by induction on the iteration count that applying a polynomial self-map i times
agrees with evaluating the recursively composed coordinate forms.
-/

module
public import P.Consequences.P.ProjectiveDynamicsAndPrimitiveDivisors

@[expose] public section

namespace ArithmeticResults

open MvPolynomial ProjectiveDynamics

theorem iterate_forms_evaluation : IterateFormsEvaluation := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [iterateForms]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.iterateForms i) (f.form e)).symm

end ArithmeticResults
