/- Reading edition
Establishes descent of elements fixed by all base-field automorphisms of an algebraic
closure and applies it coefficientwise to invariant polynomials.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart3

@[expose] public section

namespace ArithmeticResults

variable {F : Type} [Field F] [CharZero F]

theorem mem_base_range_of_galois_fixed {x : AlgebraicClosure F}
    (hx : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

theorem polynomial_descends_of_galois_fixed {p : Polynomial (AlgebraicClosure F)}
    (hp : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      p.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = p) :
    ∃ q : Polynomial F, q.map (algebraMap F (AlgebraicClosure F)) = p := by
  refine (Polynomial.lifts_iff_set_range p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
  refine mem_base_range_of_galois_fixed fun g ↦ ?_
  simpa using congrArg (Polynomial.coeff · n) (hp g)

end ArithmeticResults
