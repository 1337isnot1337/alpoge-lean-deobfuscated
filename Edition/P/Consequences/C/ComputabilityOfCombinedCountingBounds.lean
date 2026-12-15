/- Reading edition
Establishes primitive recursiveness of explicit exponential bounds and combines
computability of two input functions to obtain the required counting bound computability.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => by
    simp [mul_left_iterate]

private theorem primrec_three_mul_add_two : Primrec fun n : ℕ => 3 * n + 2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 2)

private theorem primrec_double_exponential : Primrec primeFactorPowerConstant :=
  primrec_nat_pow.comp (Primrec.const 2) (primrec_nat_pow.comp (Primrec.const 2) Primrec.succ)

private theorem primrec_scaled_exponential_cube : Primrec zeroCoefficientCountConstant :=
  Primrec.nat_mul.comp (Primrec.const 104)
    (primrec_nat_pow.comp (primrec_double_exponential.comp primrec_three_mul_add_two) (Primrec.const 3))

private theorem computable_combined_bound {C₁ C₂ : ℕ → ℕ} (h₁ : Computable C₁)
    (h₂ : Computable C₂) : Computable (explicitCountingErrorBound C₁ C₂) := by
  have hs := primrec_three_mul_add_two.to_comp
  have hω : Computable fun n => primeFactorPowerConstant (3 * n + 2) ^ 2 :=
    (primrec_nat_pow.comp (primrec_double_exponential.comp primrec_three_mul_add_two)
      (Primrec.const 2)).to_comp
  have ht : Computable fun n => combinedCountingBound2 C₁ C₂ (3 * n + 2) :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_scaled_exponential_cube.comp primrec_three_mul_add_two)).to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8)
        (Primrec.nat_add.to_comp.comp (h₁.comp hs) (h₂.comp hs)))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const (48 + 2 * fixedCountingBound))
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 9) hω) ht))
    primrec_scaled_exponential_cube.to_comp) h₁

theorem counting_computability_of_inputs : FinalCountImplication := by
  intro hc K C hK hC
  obtain ⟨hS, hN, -⟩ := hc K C hK hC
  exact computable_combined_bound hS hN

end ArithmeticResults.ConductorCount2
