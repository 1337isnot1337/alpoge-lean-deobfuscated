/- Reading edition
Establishes computability of three two-variable natural number functions using primitive
recursion for powers and factorials and closure under arithmetic operations.
-/

module

public import P.Consequences.E.ExplicitAnalyticConstantsAndStatements

@[expose] public section

namespace ArithmeticResults

variable {α : Type} [Primcodable α]

private theorem primrec_nat_pow4 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem factorial_eq_nat_rec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem primrec_nat_factorial : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (factorial_eq_nat_rec n).symm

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

private theorem computable_nat_factorial4 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial.to_comp.comp hf

private theorem computable_nat_add_one {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computable_nat_add2 hf (Computable.const 1)

private theorem computable_double_exp_bound : Computable doubleSuccPowTwoPowSucc :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_nat_pow2 (computable_nat_mul2 (Computable.const 2) (computable_nat_add_one Computable.id))
      (computable_nat_pow2 (Computable.const 2) (computable_nat_add_one Computable.id))

private theorem computable_binary_aux_bound : Computable₂ nearOneConst := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computable_nat_add_one Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computable_nat_add_one Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computable_nat_pow2 hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    computable_nat_mul2 (computable_nat_mul2 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    computable_nat_mul2 (computable_nat_mul2 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computable_nat_add2
      (computable_nat_add2
        (computable_nat_mul2 (Computable.const 3)
          (computable_nat_add2 (computable_nat_add_one hA) (hsq hA)))
        (Computable.const 6))
      (computable_nat_mul2 (Computable.const _) (computable_nat_pow2 hQ hE))
  exact computable_nat_pow2 (Computable.const 3) hB

private theorem computable_binary_combined_bound : Computable₂ derivativeConstValue := by
  have hL : Computable fun p : ℕ × ℕ => nearOneConst lFunctionGrowthValue p.2 :=
    computable_binary_aux_bound.comp (Computable.const lFunctionGrowthValue) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => nearOneLevelConst doubleSuccPowTwoPowSucc p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * doubleSuccPowTwoPowSucc p.2 from
      computable_nat_mul2 (Computable.const _) (computable_double_exp_bound.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (nearOneConst lFunctionGrowthValue p.2 * (6 * (lFunctionGrowthValue + 1) * (p.2 + 1)) ^ p.1)
        (nearOneLevelConst doubleSuccPowTwoPowSucc p.2 * (p.2 + 4) ^ p.1) :=
    computable_nat_mul2 (computable_nat_factorial4 Computable.fst)
      (computable_nat_max
        (computable_nat_mul2 hL
          (computable_nat_pow2
            (computable_nat_mul2 (Computable.const _) (computable_nat_add_one Computable.snd))
            Computable.fst))
        (computable_nat_mul2 hV
          (computable_nat_pow2 (computable_nat_add2 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computable_tripled_binary_bound : Computable₂ periodDerivativeConst :=
  show Computable fun p : ℕ × ℕ => 3 * derivativeConstValue p.1 p.2 from
    computable_nat_mul2 (Computable.const 3) computable_binary_combined_bound

theorem binary_bounds_computable : ConstantsComputable3 :=
  ⟨computable_binary_aux_bound, computable_binary_combined_bound, computable_tripled_binary_bound⟩

end ArithmeticResults
