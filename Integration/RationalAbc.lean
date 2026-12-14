import RationalAbc
import Statements.AbcInequalityRationals
import P.M95433
import P.M02305
import P.M98521
import Integration.Construction
import Integration.Contradiction
import P.M10113
import P.M41035
import P.M77618
import P.M12917
import P.M34862
import P.M94397
import P.M63695
import P.M53227
import P.M65465

/-!
# Connecting the reading edition to the original project

This optional integration file requires the original project 11 modules.
It imports the public statement and the lemmas used in P.M51623. The original
final theorem is deliberately absent from the import graph. The three
remaining inputs are supplied by upstream proofs, pending translation.
-/

namespace RationalAbcReading.Original

open w439130 w357961 w357961.w560388.w846893 MvPolynomial
open w403962.w233010.w854193

-- Project 11 · P.M56484 · lines 99–101 · adapted
-- Restore the terminal submodule condition at the selected prime.
def terminalVanishing (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) (hp : Fact p.Prime) : Prop :=
  letI := hp
  ∀ F ∈ w439130.null p (w080701.w702044 p) n k
      (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
      (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
    ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F = 0

abbrev homogeneousCertificate : Certificate := w564828.w838412

-- Project 11 · P.M51623 · lines 26–29 · adapted
theorem construct : CertificateFromBalance homogeneousCertificate :=
  certificate_of_elimination w286904.w199459 w846084.elim

theorem radicalBound :
    LogBoundFromCertificate homogeneousCertificate (PrimeSelection terminalVanishing) := by
  have pointAndWeights := w970533 w533247
  have factorMembership := w591879 w121350 w026491
  have firstStage := w441499 w439643 factorMembership
  have secondStage := w483675 w439643 firstStage
  exact radical_bound_of_membership w814634 pointAndWeights secondStage

-- Project 11 · P.M95433 · lines 17–19 · adapted
theorem uniformSelection :
    UniformFiniteBound (PrimeSelection terminalVanishing) (heightEnvelope explicitGrowth) :=
  w873140.w586686 @w873140.w457980 @E.w969710.w323943

-- Verify that the public target is definitionally equal to the reading target.
set_option smartUnfolding false in
theorem statement_eq : AbcInequalityRationals.Statement = AbcInequality := rfl

theorem rationalAbc : AbcInequalityRationals.Statement :=
  statement_eq.mpr
    (abc_and_logGap_of_prime_selection terminalVanishing construct radicalBound uniformSelection).1

#print axioms rationalAbc

end RationalAbcReading.Original
