/- Reading edition
Shows that the table conditions on encoded algebraic number lists, including level
divisibility and nonvanishing requirements, are computable predicates.
-/

import P.Periods.E.EncodedThetaValueTableRelations
import P.AdditionalResults.C.ComputableAlgebraicNumberKernelData
import P.AdditionalResults.C.ComputableGaloisOrbitEnumeration

namespace PeriodLatticeRealization

open AbelianVarietyGalois Polynomial Computable2.tailComplementSum

attribute [local irreducible] Computable

variable [Primcodable AlgNumbers] [ComputableArith]

theorem computable_table_entry_condition : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers) × ℕ) × ℕ =>
    ThetaTableEntryRelation x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold ThetaTableEntryRelation encodeTorsionDigits firstTorsionDigit secondTorsionDigit
  exact pred_eq (by fun_prop) (by fun_prop)

theorem computable_good_table_condition : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ IsThetaValueTable (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (torsionPairIndex l) []).getD (torsionPairIndex b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := exists_computable_theta_table_bounds
  obtain ⟨e, he⟩ := AbelianVarietyArithmetic.exists_computable_kernel_data ComputableArith.add ComputableArith.mul
  obtain ⟨R, hR, mem⟩ := Computable2.GaloisConjugacy.exists_computable_bounded_root_enum
  let y (x : (ℕ × ℕ × ℕ) × List (List AlgNumbers)) : List AlgNumbers := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (encodeTorsionDigits (x.1.2.1 * x.1.2.2) x.1.1 (firstTorsionDigit x.1.2.2 x.1.1 j) (secondTorsionDigit x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y encodeTorsionDigits firstTorsionDigit secondTorsionDigit
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    pred_and (pred_eq (by fun_prop) (.const 1)) (pred_forall_mem_list (pred_imp (pred_eq (by fun_prop) (.const 1)) (pred_eq .snd (.const 0))) (by fun_prop))
  have null := pred_comp (ListEncoding.computable_level_and_matrices he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          ThetaTableEntryRelation x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine pred_forall_mem_list ?_ (by fun_prop)
    refine pred_forall_mem_list ?_ (by fun_prop)
    exact computable_table_entry_condition
  have some {P : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers → Prop} (k : ComputablePred P) := pred_exists_mem_list (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List AlgNumbers) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgNumbers) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgNumbers) => x.1.2.2 := by fun_prop
  refine (pred_and (pred_eq c₂ (.const 0)).not (pred_and (pred_nat_dvd (.const 8) c₁) (pred_and (pred_nat_dvd c₁ c₂)
    (some (pred_and root (pred_and null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun hCond =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ hCond hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end PeriodLatticeRealization
