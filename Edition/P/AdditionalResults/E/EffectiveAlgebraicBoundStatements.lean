/- Reading edition
States growth, counting, height, discriminant, algebraic size transfer, and valuation
specialization conditions for algebraic numbers and finitely indexed tuples.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.A.AlgebraicSizeAndValuationModels
set_option autoImplicit false
open IntermediateField ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace BoundConditions

def GrowthHierarchyBounds : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, SupplementaryConsequences.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def ExceptionalNumberAndFieldBounds : Prop := ∀ g, {a | IsExceptionalNumber g a}.encard ≤ (SupplementaryConsequences.T 10 g : ℕ) ∧ (∀ a, IsExceptionalNumber g a → affineHeight3 a ≤ g + 1) ∧
  (∀ a ∈ exceptionalField g, affineHeight3 a ≤ g → IsExceptionalNumber (SupplementaryConsequences.T 20 g) a) ∧ (∀ a, Size2 g a → IsExceptionalNumber (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → IsExceptionalNumber (g + 1) q) ∧
  (∀ a, (∀ s : AlgNumbers ≃ₐ[ℚ] AlgNumbers, (∀ c, IsExceptionalNumber g c → s c = c) → s a = a) → a ∈ exceptionalField g) ∧
  ∃ _ : NumberField (exceptionalField g), Module.finrank ℚ (exceptionalField g) ≤ SupplementaryConsequences.T 15 g ∧ (NumberField.discr (exceptionalField g)).natAbs ≤ SupplementaryConsequences.T 20 g
def HeightArithmeticAndEvaluationBounds : Prop := (∀ a b : AlgNumbers, 0 ≤ affineHeight3 a ∧ affineHeight3 (a + b) ≤ affineHeight3 a + affineHeight3 b + 1 ∧ affineHeight3 (a * b) ≤ affineHeight3 a + affineHeight3 b ∧ ∀ n : ℤ, affineHeight3 (a ^ n) = n.natAbs * affineHeight3 a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → AlgNumbers), (∀ P, Bounded2 g P → affineHeight3 (aeval w P) ≤ g * (∑ l, affineHeight3 (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : AlgNumbers), BoundedPolynomial g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → affineHeight3 a ≤ (2 * g + 2) * (∑ l, affineHeight3 (w l) + 1)
def AlgebraicSizeClosure : Prop := ∀ (L τ κ : Type) [Field L] [Algebra AlgNumbers L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent AlgNumbers y → card τ ≤ g → card κ ≤ g → (∀ l, BoundedAlgebraicPresentation y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), BoundedPolynomial g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → BoundedAlgebraicPresentation y (SupplementaryConsequences.T 20 g) a) ∧ (∀ a, QuotOfSize2 g w a → BoundedAlgebraicPresentation y (SupplementaryConsequences.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent AlgNumbers w → BoundedAlgebraicPresentation w g a → BoundedAlgebraicPresentation y (SupplementaryConsequences.T 20 g) a) ∧
  (¬ AlgebraicIndependent AlgNumbers w → Exceptional2 (SupplementaryConsequences.T 20 g) w) ∧ (1 ≤ g → ∀ t, BoundedAlgebraicPresentation y g (y t)) ∧ ∀ c, IsExceptionalNumber g c → BoundedAlgebraicPresentation y g (algebraMap AlgNumbers L c)
def SpecializationAndRootLifting : Prop := On2 fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → BoundedAlgebraicPresentation M.y g u → M.HasSpecialization u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.HasSpecialization (w l)) → (∀ P : MvPolynomial κ AlgNumbers, M.HasSpecialization (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.HasSpecialization (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.HasSpecialization u → M.val u ≠ 0 → M.HasSpecialization u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial AlgNumbers) (c : AlgNumbers), (∀ i, M.HasSpecialization (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.HasSpecialization z ∧ M.val z = c
end BoundConditions
