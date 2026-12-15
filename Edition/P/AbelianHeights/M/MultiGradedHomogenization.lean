/- Reading edition
Defines the degree of a monomial within each variable group, a homogenization padding each
group to a prescribed degree via chosen variables, and the proposition stating its
dehomogenization, scaling and homogeneity properties.
-/

module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.ForGenericSequence
open MvPolynomial

variable {ι B : Type} [Fintype ι]

def groupDegree [DecidableEq B] (β : ι → B) (b : B) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => β i = b), m i

def homogenizeByGroups [Fintype B] [DecidableEq B] {R : Type} [CommSemiring R] (β : ι → B) (o : B → ι) (D : B → ℕ)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m + ∑ b, (D b - groupDegree β b m) • Finsupp.single (o b) 1) (P.coeff m)

def homogenizationProperties : Prop :=
  ∀ (ι B R K : Type) [Fintype ι] [Fintype B] [DecidableEq B] [CommRing R] [Field K] [Algebra R K]
    (β : ι → B) (o : B → ι) (D : B → ℕ) (P : MvPolynomial ι R), (∀ b, β (o b) = b) →
    (∀ m ∈ P.support, ∀ b, groupDegree β b m ≤ D b) →
    (∀ y : ι → K, (∀ b, y (o b) ≠ 0) → aeval y (homogenizeByGroups β o D P) =
      (∏ b, y (o b) ^ D b) * aeval (fun i => y i / y (o (β i))) P) ∧
    (∀ (κ : B → K) (y : ι → K), aeval (fun i => κ (β i) * y i) (homogenizeByGroups β o D P) =
      (∏ b, κ b ^ D b) * aeval y (homogenizeByGroups β o D P)) ∧
    (homogenizeByGroups β o D P).IsHomogeneous (∑ b, D b)

end ArithmeticCore.AbelianHeights2.Dual.ForGenericSequence
