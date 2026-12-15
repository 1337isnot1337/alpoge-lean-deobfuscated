/- Reading edition
Proves computability of explicit unary bounds by composing affine substitutions, products,
powers, and maxima, including a bound depending on an arbitrary computable function.
-/

module

public import P.Consequences.E.ExplicitLevelOnlyDegreeConstants

@[expose] public section

namespace ArithmeticResults

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow4 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow4.to_comp.comp hf hg

private theorem computable_nat_max {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_nat_affine (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computable_nat_add2 (computable_nat_mul2 (Computable.const a) Computable.id) (Computable.const b)

private theorem computable_nat_succ : Computable fun n : ℕ => n + 1 :=
  computable_nat_add2 Computable.id (Computable.const 1)

private theorem computable_comp_nat_affine {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (computable_nat_affine a b)

private theorem computable_double_exp_bound : Computable doubleSuccPowTwoPowSucc :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_nat_pow2 (computable_nat_mul2 (Computable.const 2) computable_nat_succ)
      (computable_nat_pow2 (Computable.const 2) computable_nat_succ)

private theorem computable_odd_argument_square {C : ℕ → ℕ} (hC : Computable C) :
    Computable (stripBoundConstant C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computable_nat_pow2 (computable_comp_nat_affine hC 2 1) (Computable.const 2)

private theorem computable_scaled_affine_product {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (peterssonBoundConstant S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    computable_nat_mul2 (computable_nat_mul2 (Computable.const 64) (computable_comp_nat_affine hS 4 3))
      (computable_comp_nat_affine hC 4 3)

private theorem computable_double_exp_product_bound : Computable explicitPeterssonConstant :=
  computable_scaled_affine_product (computable_odd_argument_square computable_double_exp_bound)
    computable_double_exp_bound

private theorem computable_quadratic_odd_product (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (degreeBoundConstant c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    computable_nat_mul2 (computable_nat_mul2 (Computable.const _)
      (computable_nat_pow2 computable_nat_succ (Computable.const 2)))
      (computable_comp_nat_affine hP 2 1)

private theorem computable_scaled_quadratic_bound : Computable explicitDegreeBoundConstant :=
  computable_quadratic_odd_product explicitPeriodMultiplierConstant computable_double_exp_product_bound

private theorem computable_third_primary_const {K : ℕ → ℕ} (hK : Computable K) :
    Computable (sizeConstant2 K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    computable_nat_mul2 (Computable.const _)
      (computable_nat_pow2 (computable_nat_max (computable_comp_nat_affine hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computable_combined_primary_bound (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (levelDegreeConstant c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const _)
      (computable_nat_mul2 (Computable.const 72)
        (computable_nat_pow2 computable_nat_succ (Computable.const 2))))
      (computable_comp_nat_affine hP 3 2)) (computable_nat_add2 hS (Computable.const 1))

theorem unary_bounds_computable : DegreeConstantsComputable :=
  ⟨computable_double_exp_bound, computable_double_exp_product_bound, computable_scaled_quadratic_bound,
    fun _ hK => computable_combined_primary_bound explicitPeriodMultiplierConstant computable_double_exp_product_bound
      (computable_third_primary_const hK)⟩

end ArithmeticResults
