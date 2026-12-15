/- Reading edition
Defines iterated tower exponentials, CM points of bounded discriminant, special double
points on curves, and the effective counting and height statements for curves in modular
coordinates.
-/

import Mathlib
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.B.BivariateDescentToAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

open UpperHalfPlane ModularUnlikelyIntersections

noncomputable section

def slotDegree : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ slotDegree k x

def ackermannBound2 (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def Control (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (slotDegree 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def KernelTestBounds (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * Control n δ B e A D) ^ ackermannBound2 B

def BoundedAlgebraicDegree {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def idealDefinedOver {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def HasBoundedCMDisc (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = jScaled τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def Small2 {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (ModularUnlikelyIntersections.C.DescentData t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCM2 (x i) → HasBoundedCMDisc X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCM2 (x i) → IsModularRelated N (x i) (x k) → (N : ℝ) ≤ X

def SpecialPairCountBound : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → BoundedAlgebraicDegree δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsModularlyGeneric {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (doublyModularPoints p i k i' k' X).Finite ∧
          ((doublyModularPoints p i k i' k' X).ncard : ℝ) ≤
            (slotDegree 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def doubleSpecialPoints {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ complexZeroLocus p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsSpecialCoordinatePair x i k ∧ IsSpecialCoordinatePair x i' k'}

def LiftedFinitenessCount : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ModularUnlikelyIntersections.C.DescentData t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) K₀ → Module.finrank (ModularUnlikelyIntersections.C.DescentData t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → BoundedAlgebraicDegree δ p →
      idealDefinedOver (K₀ : Set ℂ) p → IsNonSpecialIdeal p →
        (doubleSpecialPoints p).Finite ∧ ((doubleSpecialPoints p).ncard : ℝ) ≤ Control n δ B e A D ∧
          ∀ x ∈ doubleSpecialPoints p, Small2 K₀ (Control n δ B e A D) (KernelTestBounds n δ B e A D) x

def CMPairFinitenessStatement : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ModularUnlikelyIntersections.C.DescentData t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) K₀ → Module.finrank (ModularUnlikelyIntersections.C.DescentData t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → BoundedAlgebraicDegree δ p →
      idealDefinedOver (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ complexZeroLocus p, ∃ y ∈ complexZeroLocus p, x i ≠ y i) → (∃ x ∈ complexZeroLocus p, ∃ y ∈ complexZeroLocus p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ complexZeroLocus p, ¬ IsModularRelated N (x i) (x k)) →
        {x | x ∈ complexZeroLocus p ∧ IsCM2 (x i) ∧ IsCM2 (x k)}.Finite ∧
          (({x | x ∈ complexZeroLocus p ∧ IsCM2 (x i) ∧ IsCM2 (x k)}.ncard : ℕ) : ℝ) ≤ Control n δ B e A D ∧
            ∀ x ∈ complexZeroLocus p, IsCM2 (x i) → IsCM2 (x k) →
              Small2 K₀ (Control n δ B e A D) (KernelTestBounds n δ B e A D) x

theorem slot_degree_zero (x : ℕ) : slotDegree 0 x = x := rfl
theorem tower_succ2 (k x : ℕ) : slotDegree (k + 1) x = 2 ^ slotDegree k x := rfl
theorem slotDegree_two_three : slotDegree 2 3 = 256 := by decide
theorem HasBoundedCMDisc.to_isCM {X : ℝ} {x : ℂ} (h : HasBoundedCMDisc X x) : IsCM2 x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem isDefinedOver_univ {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : idealDefinedOver Set.univ p := by
  unfold idealDefinedOver
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end EffectiveZilberPink
