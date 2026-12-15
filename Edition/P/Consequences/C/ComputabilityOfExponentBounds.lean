/- Reading edition
Combines computability of natural arithmetic and finite sums to prove computability of the
auxiliary degree bound and the resulting exponent threshold.
-/

module
public import P.Consequences.E.EffectiveFermatOverNumberFields

@[expose] public section

namespace ArithmeticResults

variable {α : Type} [Primcodable α]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem sum_range_eq_rec (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem computable_sum_range_succ {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computable_nat_add2 (hf.comp (computable_nat_add2 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (sum_range_eq_rec f d).symm

private theorem computable_ninthAuxConst : Computable₂ boundedHeightCount :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    computable_nat_mul2 (computable_nat_pow2 (Computable.const 3) Computable.snd)
      (computable_nat_mul2 Computable.fst
        (computable_nat_pow2
          (computable_nat_add2
            (computable_nat_mul2
              (computable_nat_pow2 (Computable.const 2)
                (computable_nat_add2 Computable.fst (Computable.const 1)))
              (computable_nat_pow2 (Computable.const 9)
                (computable_nat_mul2 Computable.fst Computable.snd)))
            (Computable.const 1))
          (computable_nat_add2 Computable.fst (Computable.const 1))))

private theorem computable_fourthAuxConst {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (lehmerConst B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    computable_nat_mul2 (computable_nat_add2 Computable.id (Computable.const 1))
      (computable_nat_add2 (computable_sum_range_succ (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computable_degree_bound_sum {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (summedConst A C) :=
  computable_sum_range_succ (computable_nat_add2 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computable_quadratic_height_bound {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (fermatScale A C) :=
  have hM := computable_degree_bound_sum hA hC
  show Computable fun d =>
      2 * (5 + summedConst A C d + summedConst A C d * summedConst A C d * d) from
    computable_nat_mul2 (Computable.const 2)
      (computable_nat_add2 (computable_nat_add2 (Computable.const 5) hM)
        (computable_nat_mul2 (computable_nat_mul2 hM hM) Computable.id))

private theorem computable_firstAuxConst {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (fermatExponentConst A C g) :=
  have hK := computable_quadratic_height_bound hA hC
  show Computable fun d => fermatScale A C d * g d + fermatScale A C d + 1 from
    computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 hK hg) hK) (Computable.const 1)

theorem computable_aux_and_exponent_bounds : ConstantsComputable :=
  ⟨computable_fourthAuxConst computable_ninthAuxConst, fun _ _ hA hC =>
    computable_firstAuxConst hA hC (computable_fourthAuxConst computable_ninthAuxConst)⟩

end ArithmeticResults
