/- Reading edition
Establishes primitive recursiveness of factorials, powers and auxiliary bounds to prove
computability of the explicit five-parameter sieve error constant.
-/

module
public import P.Arithmetic.C.ComputablePowerFreeErrorDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace SieveErrorConstantComputable

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem primrec_pow8 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem nat_rec_mul_eq_factorial (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem primrec_factorial9 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq nat_rec_mul_eq_factorial

theorem primrec_reduced_discriminant_size (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => factorialPowerBound2 (f a) (g a) :=
  Primrec.nat_mul.comp (primrec_factorial9.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (primrec_pow8.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem primrec_root_count_factor (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => rootCountFactor (f a) (g a) (h a) :=
  primrec_pow8.comp (Primrec.nat_mul.comp (primrec_reduced_discriminant_size hf hg) hg) hh

theorem primrec_iteratedPowerBound (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => iteratedPowerBound (f a) (g a) :=
  primrec_pow8.comp (Primrec.succ.comp hf) (primrec_pow8.comp (Primrec.succ.comp hf) hg)

theorem primrec_value_divisor_factor (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => valueDivisorFactor (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (primrec_iteratedPowerBound (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end SieveErrorConstantComputable

open SieveErrorConstantComputable in
theorem sieve_error_constant_computable : SieveErrorConstantComputable := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (primrec_root_count_factor hr hH (Primrec.const 2)) (primrec_iteratedPowerBound hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (primrec_root_count_factor hr hH hk) (primrec_iteratedPowerBound hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (primrec_value_divisor_factor hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
