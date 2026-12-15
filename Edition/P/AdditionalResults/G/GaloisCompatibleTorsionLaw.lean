/- Reading edition
States that a computable level exists such that any field automorphism fixing a root of
unity and normalized theta nulls acts compatibly on torsion, through lattice-congruent
affine maps.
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
import P.AdditionalResults.G.GaloisAutomorphismsOnThetaNulls
import P.AdditionalResults.C.CharacterizingThetaNullsByRelations

open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

theorem extendedGroupLaw : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), CellAssignment Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : LayeredIndex (Fin g) (R g), σ (thetaChar Ω (withTensor (hpq2 b)) / c) = thetaChar Ω (withTensor (hpq2 b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, ThetaArithmetic.IsCompatibleTorsionAction (fun t : ℚ => ex t) (fun a => thetaChar Ω (withTensor a) / c) σ N U ∧
        ∀ l ∈ Torsion5.intLattice (Fin g), ∃ l' ∈ Torsion5.intLattice (Fin g), U l = l + 32 • l' :=
  compatible_law_of_relation_bound (exists_computable_relation_degree.imp fun _ h g r => h.2 g r ℂ)

end diagonalEqualizer.K.IsFormulaDefinable

end
