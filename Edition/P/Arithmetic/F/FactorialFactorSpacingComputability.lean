/- Reading edition
Establishes primitive recursiveness of the fixed cardinality factorial product bound and
computability of the spacing threshold obtained by summing these bounds.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace FactorialSpacingBoundsComputable

variable {α : Type*} [Primcodable α]

theorem primrec_nat_pow6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem primrec_pow_comp {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  primrec_nat_pow6.comp hf hg

theorem primrec_shift_error_factor {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => shiftErrorFactor (m a) (k a) :=
  primrec_pow_comp (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem primrec_factorial_exp_factor {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => factorialExpFactor (m a) (k a) (c a) := by
  have hS := primrec_shift_error_factor hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (primrec_pow_comp
      (Primrec.nat_mul.comp (primrec_pow_comp (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (primrec_pow_comp (Primrec.nat_mul.comp hS (primrec_pow_comp hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem primrec_factorial_power_base {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => factorialPowerBase (k a) :=
  primrec_pow_comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem primrec_factorial_product_bound {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => factorialProductBound2 (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrec_factorial_exp_factor hm hk hc))
      (primrec_pow_comp (primrec_factorial_power_base hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (primrec_pow_comp hk hk))

theorem computable_factorial_bound_sum {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, factorialProductBound2 p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => factorialProductBound2 r.1 r.2.1 r.2.2 :=
    (primrec_factorial_product_bound Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have hPairComp : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have hComputableBound : Computable fun q : ℕ × ℕ => factorialProductBound2 q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => factorialProductBound2 r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound hPairComp
  have hComputableProj : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hComputableAux : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + factorialProductBound2 x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => factorialProductBound2 q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) hComputableBound hComputableProj)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + factorialProductBound2 p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) hComputableAux.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end FactorialSpacingBoundsComputable

open FactorialSpacingBoundsComputable in
theorem factorial_spacing_bounds_computable : FactorialSpacingBoundsComputable := by
  refine ⟨primrec_factorial_product_bound Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := computable_factorial_bound_sum hK
  have hPairComp : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have hComputableSum : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), factorialProductBound2 m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, factorialProductBound2 p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum hPairComp
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) hComputableSum

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
