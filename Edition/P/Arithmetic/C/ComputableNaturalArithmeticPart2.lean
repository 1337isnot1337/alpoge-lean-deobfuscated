/- Reading edition
Shows that computable natural-valued functions are closed under pointwise addition,
multiplication, and exponentiation, and that constant functions are computable.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

section

noncomputable section
namespace ArithmeticCore
open HeightElimination

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem computable_nat_add (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_nat_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_nat_pow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_nat_const (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end ArithmeticCore
