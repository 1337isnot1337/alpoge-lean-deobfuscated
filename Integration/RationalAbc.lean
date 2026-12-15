import RationalAbc
import Statements.AbcInequalityRationals
import Integration.UniformSelection
import Integration.LocalEstimate
import Integration.Lifts
import Integration.AuxiliaryPolynomial
import Integration.Elimination
import Integration.Construction
import Integration.Contradiction
import Integration.FirstStage
import Integration.SubstitutionWeights
import Integration.CoordinateSubstitution
import Integration.FactorMembership
import Integration.SecondStage
import Integration.PolynomialBounds
import Integration.PointWeights
import Integration.WeightTransfer

/-!
# Connecting the reading edition to the original project

This optional integration file requires the original project 11 modules.
It imports the public statement and the lemmas used in P.M51623. The original
final theorem is deliberately absent from the import graph. The three
remaining inputs are supplied by upstream proofs, pending translation.
-/

namespace RationalAbcReading.Original

open MvPolynomial
open w357961.w080701 renaming w702044 → ResidueClosure
open w357961.w560388.w846893 renaming
  w317477 → wittVariables,
  w199037 → frobeniusLift,
  ev → evalWitt,
  w664217 → integerWittPoint
open w439130 renaming null → nullFiltration
open w439130.w564828 renaming w838412 → OriginalHomogeneousCertificate

-- Project 11 · P.M56484 · lines 99–101 · adapted
-- Restore the terminal submodule condition at the selected prime.
def terminalVanishing (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) (hp : Fact p.Prime) : Prop :=
  letI := hp
  ∀ F ∈ nullFiltration p (ResidueClosure p) n k
      (fun i => aeval (wittVariables p (fun _ : ι => n) (ResidueClosure p)) (ρ i)) τ γ
      (fun j f => frobeniusLift p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
    evalWitt (ResidueClosure p) (fun _ : ι => n) (integerWittPoint p (ResidueClosure p) z) F = 0

abbrev homogeneousCertificate : Certificate := OriginalHomogeneousCertificate

-- Project 11 · P.M51623 · lines 26–29 · adapted
theorem construct : CertificateFromBalance homogeneousCertificate :=
  certificate_of_elimination Auxiliary.auxiliary_polynomial Elimination.eliminate

theorem radicalBound :
    LogBoundFromCertificate homogeneousCertificate (PrimeSelection terminalVanishing) := by
  have pointAndWeights := point_and_weights factorization_data
  have factorMembership := factor_membership coordinate_substitution substitution_weights
  have firstStage := first_stage_membership weight_transfer factorMembership
  have secondStage := second_stage_membership weight_transfer firstStage
  exact radical_bound_of_membership polynomial_bounds pointAndWeights secondStage

-- Project 11 · P.M95433 · lines 17–19 · adapted
theorem uniformSelection :
    UniformFiniteBound (PrimeSelection terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_selection_of_inputs @local_estimate @provide_lifts

-- Verify that the public target is definitionally equal to the reading target.
set_option smartUnfolding false in
theorem statement_eq : AbcInequalityRationals.Statement = AbcInequality := rfl

theorem rationalAbc : AbcInequalityRationals.Statement :=
  statement_eq.mpr
    (abc_and_logGap_of_prime_selection terminalVanishing construct radicalBound uniformSelection).1

#print axioms rationalAbc

end RationalAbcReading.Original
