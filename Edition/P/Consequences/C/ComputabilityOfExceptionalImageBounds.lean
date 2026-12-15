/- Reading edition
Uses primitive recursive arithmetic to prove computability of the invariant threshold and
the exceptional height, coefficient and counting bounds for computable input functions.
-/

module

public import P.Consequences.E.EffectiveExceptionalGaloisImageBounds

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

private theorem primrec_pow3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_coefficient_bound : Primrec₂ exponentialCoefficientBound :=
  primrec_pow3.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_pow3.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem primrec_joint_input : Primrec₂ coefficientCountBound :=
  Primrec.nat_mul.comp Primrec.fst
    (primrec_pow3.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem primrec_invariant_power_threshold : Primrec invariantPowerThreshold :=
  Primrec.nat_mul.comp (Primrec.const _) (primrec_pow3.comp Primrec.id (Primrec.const 13))

theorem computable_exceptional_image_bounds : ComputableHeightBounds := by
  refine ⟨primrec_invariant_power_threshold.to_comp, fun A hA => ?_⟩
  have hI : Computable (exceptionalJHeightConstant A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (linearHeightBound A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (exceptionalJCoefficientBound A) :=
    primrec_coefficient_bound.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, primrec_joint_input.to_comp.comp Computable.fst hC⟩

end ArithmeticResults.EllipticArithmetic
