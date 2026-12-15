/- Reading edition
Defines a defect using the minimum number of modular coordinate representatives and
formulates effective bounds on optimal prime ideals, defining relations and modular
levels.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.E.EffectiveBoundsDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial

noncomputable section

variable {n : ℕ}

def IsCutOutByThetaEquations (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def HasBoundedThetaRelations (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = quotientTranscendenceDegree q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def hasModularCoordinateCover (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, IsModularRelated N (x a) (x i)

def modularCoordinateDefect (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | hasModularCoordinateCover (complexZeroLocus q) r} : ℕ) : ℤ) - (quotientTranscendenceDegree q : ℤ)

def OptimalWithin2 (logDetDefect : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → logDetDefect q < logDetDefect q'

def ex (n : ℕ) : ℕ := slotDegree 3 (n + 8)

def EffectiveDomainAndChartBounds : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → IsCutOutByThetaEquations Set.univ δ p → OptimalWithin2 modularCoordinateDefect p q →
    HasBoundedThetaRelations Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complexZeroLocus q, ∃ y ∈ complexZeroLocus q, x i ≠ y i) →
      (∀ x ∈ complexZeroLocus q, IsModularRelated N (x i) (x k)) → N ≤ δ ^ ex n

def SampleDomain (n δ A B D : ℕ) : ℕ := slotDegree ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def FewOptimal2 (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | OptimalWithin2 sectionMassDefect p q}.Finite ∧ {q | OptimalWithin2 sectionMassDefect p q}.ncard ≤ ω ∧ ∀ q, OptimalWithin2 sectionMassDefect p q → HasBoundedThetaRelations K ω q ∧
    (∀ i c, IsCM2 c → (∀ x ∈ complexZeroLocus q, x i = c) → HasBoundedCMDisc ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complexZeroLocus q, ¬ IsCM2 (x i)) → (∀ x ∈ complexZeroLocus q, IsModularRelated N (x i) (x k)) → N ≤ ω

def effectiveOptimalLociBound : Prop :=
  ∀ A B : ℕ, 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ModularUnlikelyIntersections.C.DescentData t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) K₀ → Module.finrank (ModularUnlikelyIntersections.C.DescentData t) K₀ ≤ D →
      IsCutOutByThetaEquations K₀ δ p → FewOptimal2 K₀ (SampleDomain n δ A B D) p

end

end EffectiveModularRelations
