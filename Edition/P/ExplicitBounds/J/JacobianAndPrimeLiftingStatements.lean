/- Reading edition
Defines statements only and proves nothing. It defines the restricted Jacobian
determinant over indices outside a finset. Three propositions assume Jacobian
nonvanishing, a smaller prime preserving the free variables, and a point lift at a
prime ideal. A fourth proposition assumes those three imply the regular system
lift. Warning: that implication is assumed, not proved.
-/

import P.ExplicitBounds.R.RegularSystemsAndExtensionReductions

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.StripLift
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

def restrictedJacobianDet {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def RegularJacobianNonvanishing : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), IsRegularSystemAt T ρ x → aeval x (restrictedJacobianDet T ρ) ≠ 0

def PrimePreservingFreeVariables : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
    restrictedJacobianDet T ρ ∉ P → ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def PrimeQuotientPointLift : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : ArithmeticCore.V.RationalPoint2 K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : ArithmeticCore.V.RationalPoint2 K' F),
      IsLocalPoint z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def RegularLiftOfPrimeLifting : Prop := RegularJacobianNonvanishing → PrimePreservingFreeVariables → PrimeQuotientPointLift →
    RationalExtensions.RegularSystemLift

end ArithBounds.DifferentialSpecialization.StripLift
