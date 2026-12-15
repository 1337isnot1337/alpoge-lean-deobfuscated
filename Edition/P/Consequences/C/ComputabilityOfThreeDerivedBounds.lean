/- Reading edition
Derives computability of three two-variable bounds from the computable seventh auxiliary
constant using projections, addition and multiplication.
-/

module
public import P.Consequences.E.EllipticDivisibilityExplicitStatements
public import P.Consequences.C.ComputabilityOfAuxiliaryConstants

@[expose] public section

namespace ArithmeticResults

variable {α : Type} [Primcodable α]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_seventhAuxConst_fst : Computable fun p : ℕ × ℕ => heightDenominator p.1 :=
  auxiliary_constants_computable.1.comp Computable.fst

private theorem computable_fifthAuxConst : Computable₂ integralMultipleConstant :=
  show Computable fun p : ℕ × ℕ => (p.2 + heightDiffConstant) * heightDenominator p.1 from
    computable_nat_mul2 (computable_nat_add2 Computable.snd (Computable.const _)) computable_seventhAuxConst_fst

private theorem computable_firstFurtherConst : Computable₂ sIntegralMultipleConstant :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + heightDiffConstant) * heightDenominator p.1 from
    computable_nat_mul2
      (computable_nat_add2 (computable_nat_mul2 (Computable.const 7) Computable.snd) (Computable.const _))
      computable_seventhAuxConst_fst

private theorem computable_fifthExtraConst : Computable₂ primitiveDivisorConstant :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * heightDenominator p.1 * (2 * p.2 + 20) + 1) + 1 from
    computable_nat_add2 (computable_nat_mul2 (Computable.const 2)
      (computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const 8)
        computable_seventhAuxConst_fst)
        (computable_nat_add2 (computable_nat_mul2 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem computable_three_derived_bounds : ExplicitConstantsComputable :=
  ⟨computable_fifthAuxConst, computable_firstFurtherConst,
    computable_fifthExtraConst⟩

end ArithmeticResults
