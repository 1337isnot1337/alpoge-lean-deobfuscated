/- Reading edition
Shows that checking a theta value table certificate and its vanishing-weight condition is
a computable predicate whenever the parameter functions are computable.
-/

import P.Periods.C.ComputableThetaTableRealizability
import P.Periods.D.DecidableHeightTableConditions
import P.Periods.C.ComputableAlgebraicSpanTests
import P.Periods.T.ThreeTorsionTestsAndPeriodEnumeration

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum IntermediateField ComputableFormRepresentationBound

variable [Primcodable AlgNumbers] [ComputableArith] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → AlgNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgNumbers)} {ν O : α → List AlgNumbers}

attribute [local irreducible] Computable in
private theorem computablePred_theta_table_check : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      IsThetaValueTable2 z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (torsionPairIndex l) []).getD (torsionPairIndex b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := exists_computable_theta_table
  obtain ⟨e, he⟩ := AbelianVarietyArithmetic.exists_computable_kernel_data ComputableArith.add ComputableArith.mul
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
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgNumbers)) × AlgNumbers => x.1.1.2.2 := by fun_prop
  refine (pred_and (pred_eq c₂ (.const 0)).not (pred_and (pred_nat_dvd (.const 8) c₁) (pred_and (pred_nat_dvd c₁ c₂) (pred_and root (pred_and null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun hCond => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ hCond hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := primitive_root_iff_exists_embedding.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := primitive_root_iff_exists_embedding.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem computablePred_certificate_vanishing (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (certificateOfLists (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).TableCompatibility2 (β a) (q a) (d a) := by
  have x := computablePred_forall_mem_list (pred_imp (computablePred_lift_divisible (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (pred_list_mem .snd (hC.comp .fst))) (computable_torsion_index_range hg hk)
  refine (pred_and (pred_nat_dvd (mul (mul hq hq) (factorial2 hd)) hk) (pred_and x (pred_comp computablePred_theta_table_check
    (pair2 (pair2 (pair2 hg (pair2 (mul (const 16) hk) (computable_certificate_denominator hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← forall_equiv_iff_forall_range (torsionIndexEquiv _ _), ← up_eq_lift2]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [certificateDenominator, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [certificateDenominator, relationDegree2, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end PeriodLatticeRealization
