/- Reading edition
Shows integer scalings of tower-representable divisors remain representable and that
rational multiples of single points arise via nth roots, proving every rational divisor
splits as a difference of closures.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace divisor_induction_of_closed

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem budget_int_smul (a : ℤ) (D : RationalDivisor K) (V : ValuationSubring K) :
    divisorValue ((a : ℚ) • D) V = divisorValue D V ^ a := by
  cases a with
  | ofNat m => simpa using budget_nsmul m D V
  | negSucc m =>
    have h := budget_nsmul (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, budget_neg, zpow_negSucc, h]

theorem tower_int_smul {N : RationalDivisor K} (h : IsPrincipalDifference L Ω K N) (a : ℤ) : IsPrincipalDifference L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.nat_cast_smul m
  | negSucc m =>
    have h' := (h.nat_cast_smul (m + 1)).neg2
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem exists_root_divisor (S : Scheme2 K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, HasNonzero2 R ∧
    ∀ V : ValuationSubring K, divisorValue (finsetDivisor K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : HasNonzero2 (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := exists_valuation_eq_budget_valClosure (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := valuation_le_budget_valClosure (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem tower_single (S : Scheme2 K) (q : ℚ) : IsPrincipalDifference L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := exists_root_divisor S q.den_nz
  refine (tower_int_smul (towerSubmodules_valClosure (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply pow_left_injective2 q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← budget_nsmul, h1, budget_int_smul, budget_single, budget_int_smul, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end divisor_induction_of_closed

theorem divisor_induction_of_closed : SplitStatement := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D towerSubmodules_zero fun S q D _ _ ih => (divisor_induction_of_closed.tower_single S q).add ih

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
