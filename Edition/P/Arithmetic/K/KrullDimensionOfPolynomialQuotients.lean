/- Reading edition
States dimension facts for quotients of rational polynomial rings, including dimension
drop by a hypersurface section, principal prime ideals of irreducibles, and invariance
under adjoining graph variables.
-/

module
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.CellDecomposition
open MvPolynomial

def hypersurfaceSectionDimDrop : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (H : MvPolynomial (Fin m) ℚ), I.IsPrime →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I) ≤ 2 → H ∉ I →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ (I ⊔ Ideal.span {H})) ≤ 1

def IrreducibleHypersurfaceDimension : Prop := ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℚ), Irreducible F →
  (Ideal.span {F}).IsPrime ∧ ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) = (m - 1 : ℕ)

def graphIdeal {m k : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Ideal (MvPolynomial (Fin (m + k)) ℚ) :=
  Ideal.map (rename (Fin.castAdd k)) I ⊔
    Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))

def GraphIdealPrimeAndDimension : Prop := ∀ (m k : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ),
  ((graphIdeal I P).IsPrime ↔ I.IsPrime) ∧
    ringKrullDim (MvPolynomial (Fin (m + k)) ℚ ⧸ graphIdeal I P) = ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I)

end ArithmeticCore.IntegralPointCounting2.CellDecomposition
