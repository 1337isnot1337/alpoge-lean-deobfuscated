/- Reading edition
Shows that two parameter transformations preserve computability, including the
specialization sending r to T(3r+1, 3).
-/

module
public import P.Arithmetic.C.ComputablePowerFreeErrorDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace DerivedHeightParametersComputable

theorem computable_succ_first_argument {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computable_scaled_degree_transform {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (uniformRadicalExponent T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (computable_succ_first_argument hT)

theorem computable_degree_parameter {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (powerFreeHeightParameter T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end DerivedHeightParametersComputable

open DerivedHeightParametersComputable in
theorem computable_parameter_transforms : DerivedHeightParametersComputable := fun _ hT =>
  ⟨computable_scaled_degree_transform hT, computable_degree_parameter hT⟩

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
