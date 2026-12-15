/- Reading edition
Defines prefix totals of counts by variable index, an admissibility window condition and
the resulting power-of-two loss weight, then relates it to exponent polynomials and to
admissible multiplicity extraction from products of monomials.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Encoder
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def prefixTotal (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def WithinPrefixBounds (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  prefixTotal vr (fun (_ : G) _ => D) j < H 0 + prefixTotal vr n j ∧ H 0 + prefixTotal vr n j ≤ H j + prefixTotal vr (fun (_ : G) _ => D) j

def prefixWeight2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if WithinPrefixBounds H D vr n then 2 ^ (prefixTotal vr (fun (_ : G) _ => D) (.last r) - prefixTotal vr n (.last r)) else 0

lemma prefix_total_le (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    prefixTotal vr n j ≤ card G * (card C * m) := by
  unfold prefixTotal
  refine (sum_le_card_nsmul _ _ (card C * m) fun g _ => ?_).trans (by simp [card_univ])
  refine (sum_le_card_nsmul _ _ m fun c _ => h g c).trans ?_
  exact Nat.mul_le_mul_right m (card_filter_le _ _)

def to_exp_poly (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : ExponentVector :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma sum_exponent_prefix_eq (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), to_exp_poly h D vr n k = h + prefixTotal vr n j - prefixTotal vr (fun (_ : G) _ => D) j := by
  simp only [to_exp_poly, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_add_distrib,
    sum_ite_eq, mem_range, Nat.succ_pos, ite_true]
  rw [sum_comm, sum_congr rfl fun g _ => sum_comm]
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, Fin.val_fin_le, ← sum_filter, prefixTotal, Nat.cast_sum,
    sum_sub_distrib]
  ring

lemma upper_stack_exponent_eq (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    exponentSum (to_exp_poly h D vr n) = h + prefixTotal vr n (.last r) - prefixTotal vr (fun (_ : G) _ => D) (.last r) := by
  have hs : (to_exp_poly h D vr n).support ⊆ range (r + 1) := fun k hk => by
    rw [mem_range]; by_contra hk'
    refine Finsupp.mem_support_iff.1 hk ?_
    simp only [to_exp_poly, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [sum_eq_zero fun g _ => sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; intro; have := (vr c).isLt; omega]
    simp; omega
  rw [exponentSum, Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl]
  simpa using sum_exponent_prefix_eq (D := D) h vr n (.last r)

lemma prefix_bounded_iff_total_bounds (vr : C → Fin r) (n : G → C → ℕ) : PrefixBounded H r (to_exp_poly (H 0) D vr n) ↔ WithinPrefixBounds H D vr n := by
  refine ⟨fun hw j => ?_, fun hw j hj => ?_⟩
  · have := hw j j.isLt; rw [sum_exponent_prefix_eq] at this; omega
  · have := hw ⟨j, hj⟩; rw [sum_exponent_prefix_eq (j := ⟨j, hj⟩)]; simp only at this ⊢; omega

lemma scaled_monomial_count_eq_loss_weight (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * frameEval H (r + 1) (monomialOf (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * prefixWeight2 H D vr n : ℤ) : ℚ) := by
  have hSingleMulProdEq : monomialOf (Finsupp.single 0 (H 0 : ℤ)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c) =
      AddMonoidAlgebra.single (to_exp_poly (H 0) D vr n) (∏ g, ∏ c, z g c) := by
    simp only [AddMonoidAlgebra.prod_single, monomialOf, AddMonoidAlgebra.single_mul_single, one_mul, to_exp_poly]
  rw [hSingleMulProdEq, frameEval, weightedEval_single, upper_stack_exponent_eq, prefixWeight2]
  by_cases hw : WithinPrefixBounds H D vr n
  · have hle : prefixTotal vr n (.last r) ≤ prefixTotal vr (fun (_ : G) _ => D) (.last r) := by
      have := (hw (.last r)).2; simp only [Fin.val_last, hH] at this; omega
    simp only [(prefix_bounded_iff_total_bounds vr n).2 hw, hw, ite_true]
    push_cast
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 2
    push_cast [hle]; ring
  · simp [mt (prefix_bounded_iff_total_bounds vr n).1 hw, hw]

end
end AuxiliaryTheory.SignedSumProduct.Encoder
