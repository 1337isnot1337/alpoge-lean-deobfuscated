/- Reading edition
Proves computability of the explicit polynomial counting constant by expressing its
threshold and arithmetic operations as primitive recursive functions.
-/

module
public import P.Arithmetic.C.ComputablePowerFreeErrorDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

private theorem primrec_pow7 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_window_threshold :
    Primrec fun x : ℕ × ℕ × ℕ => windowThreshold x.1 x.2.1 x.2.2 :=
  primrec_pow7.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem primrec_polynomial_count_constant :
    Primrec fun x : ℕ × ℕ × ℕ => polynomialCountConstant x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) primrec_window_threshold))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem polynomial_count_constant_computable : PolynomialCountConstantComputable :=
  primrec_polynomial_count_constant.to_comp

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
