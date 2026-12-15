/- Reading edition
Rewrites a finite sum over tuples of torsion indices as an explicit list sum over
natural-number codes. This makes the summation effectively computable by base-expansion
decoding.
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
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

section
variable {Ω : Type} [Field Ω] (e : AlgNumbers →+* Ω)

theorem sum_index_tuples_eq_list_sum (g r l : ℕ) (F : List ℕ → Ω) :
    ∑ m : Fin l → LayeredIndex (Fin g) r, F (List.ofFn fun j => clampIndex g r (m j)) =
      ((List.range ((r ^ g * r ^ g) ^ l)).map fun j =>
        F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g))).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range
    (fun j => F ((List.range l).map fun i => j / (r ^ g * r ^ g) ^ i % (r ^ g * r ^ g)))]
  refine Fintype.sum_equiv (((Equiv.refl _).arrowCongr (clampIndex g r)).trans finFunctionFinEquiv) _ _
    fun m => congrArg F (List.ext_getElem (by simp) fun i a _ => ?_)
  have a' : i < l := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [← finFunctionFinEquiv_symm_apply_val _ (⟨i, a'⟩ : Fin l)]
  simp

end

end diagonalEqualizer.K

end
