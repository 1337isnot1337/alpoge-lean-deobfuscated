/- Reading edition
Transfers polynomial evaluation to an algebraic closure and uses the common-zero condition
to show that the homogeneous lift preserves nonzero vectors.
-/

module
public import P.Arithmetic.B.BasicPreperiodicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

variable {F : Type} [Field F]

private theorem aeval_algebraicClosure_eq_map_eval (x : Fin 2 → F) (p : MvPolynomial (Fin 2) F) :
    aeval (algebraMap F (AlgebraicClosure F) ∘ x) p = algebraMap F (AlgebraicClosure F) (eval x p) := by
  rw [aeval_algebraMap_apply, ← coe_aeval_eq_eval]
  rfl

private theorem HomogeneousMap2.eq_zero_of_lift_eq_zero {δ : ℕ} (f : HomogeneousMap2 F δ) (x : Fin 2 → F)
    (hx : f.lift x = 0) : x = 0 := by
  have hZeroTerm := f.coprime (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [aeval_algebraicClosure_eq_map_eval]
    have he : f.lift x e = 0 := by rw [hx]; rfl
    simp only [HomogeneousMap2.lift] at he
    rw [he, map_zero]
  funext e
  have he := congrFun hZeroTerm e
  simpa using he

theorem lift_ne_zero_of_ne_zero : LiftNonvanishing := fun _ _ _ f x hx hlift => hx (f.eq_zero_of_lift_eq_zero x hlift)

end ArithmeticCore.UniformDegreeBound2
