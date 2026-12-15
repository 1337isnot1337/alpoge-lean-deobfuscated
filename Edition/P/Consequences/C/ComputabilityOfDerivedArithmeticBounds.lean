/- Reading edition
Combines computability of natural number arithmetic and auxiliary functions to establish
computability of eight bounds derived from a computable input function.
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements
public import P.Consequences.C.ComputabilityOfBinaryArithmeticBounds
public import P.Consequences.C.ComputabilityOfUnaryArithmeticBounds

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

private theorem computable_nat_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_nat_div2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem computable_nat_affine {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computable_nat_add2 (computable_nat_mul2 (Computable.const a) hf) (Computable.const b)

private theorem computable_two_pow_choose_two {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computable_nat_pow2 (Computable.const 2)
    (computable_nat_div2 (computable_nat_mul2 hf (computable_nat_sub hf (Computable.const 1)))
      (Computable.const 2))

private theorem computable_sixth_primary_const {K : ℕ → ℕ} (hK : Computable K) :
    Computable (periodConstant K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    computable_nat_mul2 (Computable.const 3888)
      (computable_nat_pow2 (computable_nat_max (hK.comp (computable_nat_affine Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computable_choose_two_power_product (d s : ℕ) : Computable (regulatorBoundConstant d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    computable_nat_mul2 (computable_two_pow_choose_two Computable.id)
      (computable_nat_pow2 (Computable.const _) Computable.id)

private theorem computable_triple_bound_of_cpr {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => levelDerivativeConstant C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    computable_nat_affine (Computable.snd.comp Computable.snd) 2 1
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computable_unary_bound_of_cp (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (centralNumeratorConstant m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := computable_nat_affine Computable.id 4 3
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const _)
    (computable_nat_pow2 (computable_nat_add2 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computable_binary_bound_of_ternary {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (levelBasisHeightConstant S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact computable_nat_mul2 (computable_nat_mul2 (computable_two_pow_choose_two Computable.fst) hS')
    (computable_nat_pow2 (Computable.const _) (computable_nat_sub Computable.fst (Computable.const 1)))

private theorem computable_choose_two_pred_power (d : ℕ) :
    Computable (regulatorBasisHeightConstant d) :=
  computable_nat_mul2 (computable_two_pow_choose_two Computable.id)
    (computable_nat_pow2 (Computable.const _) (computable_nat_sub Computable.id (Computable.const 1)))

private theorem computable_parametric_bound_of_cpr (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => mixedRadicalLevelConstant m l C P R t p.1 p.2.1 p.2.2 :=
  computable_nat_add2 (computable_nat_add2 (Computable.const 1) (computable_triple_bound_of_cpr hC hP hR t))
    ((computable_unary_bound_of_cp m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computable_scaled_bound2 {D : ℕ → ℕ} (hD : Computable D) :
    Computable (radicalDegreeConstant D) :=
  computable_nat_mul2 hD (Computable.const _)

private theorem computable_derived_ternary_bound2 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => radicalDerivativeConstant S p.1 p.2.1 p.2.2 :=
  computable_nat_mul2 hS (Computable.const _)

theorem computable_derived_arithmetic_bounds : ExplicitConstantsComputable2 := by
  intro K hK
  have hC : Computable₂ derivativeConstValue := binary_bounds_computable.2.1
  have hP := computable_sixth_primary_const hK
  have hR : Computable (explicitRegulatorConstant K) := computable_choose_two_power_product _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => explicitLevelDerivativeConstant K p.1 p.2.1 p.2.2 :=
    computable_triple_bound_of_cpr hC hP hR _
  exact ⟨hS, computable_unary_bound_of_cp _ _ hC hP, computable_binary_bound_of_ternary hS _, hR,
    computable_choose_two_pred_power _, computable_parametric_bound_of_cpr _ _ hC hP hR _,
    computable_scaled_bound2 (unary_bounds_computable.2.2.2 K hK),
    computable_derived_ternary_bound2 hS⟩

end ArithmeticResults
