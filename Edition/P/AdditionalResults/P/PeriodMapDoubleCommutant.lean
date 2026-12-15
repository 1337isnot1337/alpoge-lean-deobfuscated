/- Reading edition
Defines the commutant of rational linear maps realized by complex matrices and proves a
converse characterization through the double commutant under a hypothesis on the period
matrix.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.C.ComplexMatrixRealizability
import P.AdditionalResults.R.RationalProjectionsOfComplexStructures
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
import P.AdditionalResults.S.SymplecticPeriodMatrixTransformation

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : ComplexSubfield} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ Torsion5.intLattice n)} {θ' : RatCharSpace n' → AlgNumbers}
  {Φ' : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n' ⧸ Torsion5.intLattice n')} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def inPeriodMapCommutant (Ω : Matrix n n ℂ) (y : RatCharSpace n →ₗ[ℚ] RatCharSpace n) : Prop :=
  ∀ φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n, UniformizationHoms Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → RatCharSpace n →ₗ[ℚ] RatCharSpace n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → RatCharSpace n' →ₗ[ℚ] RatCharSpace n'}

theorem PeriodComplexStructure.mem_periodMapCommutant (h : PeriodComplexStructure Ω P J j) (l) : inPeriodMapCommutant Ω (j l) := fun _ k =>
  LinearMap.ext ((h.ratio_scalar_descends h).1 k l)

theorem exists_int_matrix_multiple (y : RatCharSpace n →ₗ[ℚ] RatCharSpace n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ Torsion5.intLattice n, N • y a ∈ Torsion5.intLattice n' := by
  obtain ⟨-, b, -, hb⟩ := exists_compatible_integral_bases (n := n)
  choose m m0 hm using fun i => RationalLattice.exists_int_matrix_multiple (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem realizable_of_mem_double_commutant (h : CellAssignment Ω) {φ : RatCharSpace n →ₗ[ℚ] RatCharSpace n} (k : ∀ y, inPeriodMapCommutant Ω y → Commute φ y) : UniformizationHoms Ω φ := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h
  exact (t.ratio_scalar_descends t).2 fun l => LinearMap.congr_fun (k _ (t.mem_periodMapCommutant l)).eq

end Jacobian2
