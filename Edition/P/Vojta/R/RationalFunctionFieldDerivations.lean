/- Reading edition
Defines the rational function field in k variables, records its field and étale instances,
and builds the basis of derivations dual to Kähler differentials, acting as partial
derivatives on variables.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

namespace ArithmeticCore.V.PairHeightApplications

open MvPolynomial

variable (k : ℕ)

def RationalFunctionField : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (RationalFunctionField k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (RationalFunctionField k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (RationalFunctionField k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (RationalFunctionField k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def rationalFunctionDifferentialBasis : Module.Basis (Fin k) (RationalFunctionField k) Ω[RationalFunctionField k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (RationalFunctionField k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def partialDerivBasis :
    Module.Basis (Fin k) (RationalFunctionField k) (Derivation ℚ (RationalFunctionField k) (RationalFunctionField k)) :=
  (rationalFunctionDifferentialBasis k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (RationalFunctionField k))

theorem partial_deriv_basis_X (i j : Fin k) :
    partialDerivBasis k j (algebraMap (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, partialDerivBasis k j y = (rationalFunctionDifferentialBasis k).dualBasis j (KaehlerDifferential.D ℚ (RationalFunctionField k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (RationalFunctionField k) (algebraMap (MvPolynomial (Fin k) ℚ) (RationalFunctionField k) (X i)) =
      rationalFunctionDifferentialBasis k i := by
    rw [rationalFunctionDifferentialBasis, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end ArithmeticCore.V.PairHeightApplications
