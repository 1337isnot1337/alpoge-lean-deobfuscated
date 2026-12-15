/- Reading edition
Expresses the explicit polynomial coefficient in the logarithmic discriminant bound using
addition and multiplication to establish primitive recursiveness.
-/

module
public import P.Arithmetic.E.ExplicitBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

namespace ExportedConstPrimrec

theorem primrec_square : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem primrec_discr_const_expansion :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_square)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_square primrec_square) primrec_square) Primrec.id))
    primrec_square

end ExportedConstPrimrec

open ExportedConstPrimrec in
theorem primrec_exportedConst : ExportedConstPrimrec :=
  Primrec.of_eq primrec_discr_const_expansion fun d => by unfold sexticDegreeBound; ring

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
