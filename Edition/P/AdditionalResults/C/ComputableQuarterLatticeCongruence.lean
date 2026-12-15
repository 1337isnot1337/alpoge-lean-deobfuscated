/- Reading edition
Encodes torsion characteristics as natural numbers and defines a digitwise divisibility
predicate. Proves it matches the condition that four times a difference lies in the
integer lattice, and that it is computable.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

def encodedQuarterCongr (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem four_smul_frac_sub_int_iff {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have hrNe : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff hrNe, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem four_smul_torsion_sub_mem_iff {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (hpq2 ((clampIndex g r).symm b) - hpq2 ((clampIndex g r).symm a)) ∈ intLattice (Fin g) ↔ encodedQuarterCongr g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (four_smul_frac_sub_int_iff (((clampIndex g r).symm b).1 i) (((clampIndex g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (four_smul_frac_sub_int_iff (((clampIndex g r).symm b).2 i) (((clampIndex g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem computable_encodedQuarterCongr : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => encodedQuarterCongr x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold encodedQuarterCongr
  refine tailComplementSum.pred_forall_mem_list ?_ (by fun_prop)
  exact tailComplementSum.pred_and (tailComplementSum.pred_int_dvd (by fun_prop) (by fun_prop)) (tailComplementSum.pred_int_dvd (by fun_prop) (by fun_prop))

end diagonalEqualizer.K

end
