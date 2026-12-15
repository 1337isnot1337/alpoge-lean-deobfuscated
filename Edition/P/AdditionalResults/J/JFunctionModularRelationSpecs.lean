/- Reading edition
Defines primitive integer matrices, the CM endomorphism matrix of a quadratic, and
propositions for modular polynomials, Smith forms, isogeny relations and CM
characterizations, and computes basic determinants.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def IsPrimitiveMatrix (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def continuous_level_four_map (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def degree4 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def cmMatrix (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def LevelOneFormsPolynomialInJ : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (jScaled τ)

def ModularPolynomialExists : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ IsModularRelated N x y

def ModularRelationProperties : Prop := LevelOneFormsPolynomialInJ ∧ ModularPolynomialExists

def SmithFormOfPrimitive : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, IsPrimitiveMatrix g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * degree4 g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def IsogenyRelatedOfMobius : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ upperHalf → IsPosDetMobiusImage g z w →
    IsModularRelated (g.det / (continuous_level_four_map g : ℤ) ^ 2).toNat (jComplex z) (jComplex w)

def MobiusOfIsogenyRelated : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ upperHalf → w ∈ upperHalf → IsModularRelated N (jComplex z) (jComplex w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, IsPrimitiveMatrix g ∧ g.det = (N : ℤ) ∧ IsPosDetMobiusImage g z w

def IsogenyMobiusCorrespondence : Prop := IsogenyRelatedOfMobius ∧ MobiusOfIsogenyRelated

def IsogenyRelationSymmetric : Prop := ∀ (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsModularRelated N y x

def IsogenyRelationTransitive : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), IsModularRelated N x y → IsModularRelated M y w → ∃ K : ℕ, IsModularRelated K x w

def IsogenyPreservesCM : Prop := ∀ (N : ℕ) (x y : ℂ), IsModularRelated N x y → (IsCM2 x ↔ IsCM2 y)

def IsogenyRelationProperties : Prop := IsogenyRelationSymmetric ∧ IsogenyRelationTransitive ∧ IsogenyPreservesCM

def CMSelfIsogenyBound : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ upperHalf → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      IsPosDetMobiusImage (cmMatrix a b c κ) τ τ ∧ IsPrimitiveMatrix (cmMatrix a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((cmMatrix a b c κ).det : ℝ) ∧
          (cmMatrix a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def CMIffSelfIsogeny : Prop := ∀ x : ℂ, IsCM2 x ↔ ∃ N : ℕ, 2 ≤ N ∧ IsModularRelated N x x

def CMIffExtraLatticeEndomorphism : Prop :=
  ∀ x : ℂ, IsCM2 x ↔ ∃ L : PeriodPair, ModularUnlikelyIntersections.P.periodJInvariant L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def CMCharacterizations : Prop := CMSelfIsogenyBound ∧ CMIffSelfIsogeny ∧ CMIffExtraLatticeEndomorphism

def hProj4 : Prop := SmithFormOfPrimitive ∧ IsogenyMobiusCorrespondence ∧ IsogenyRelationProperties ∧ CMCharacterizations

def JFunctionFoundations : Prop := ModularUnlikelyIntersections.P.JInvariantProperties ∧ ModularUnlikelyIntersections.P.JSurjective ∧ ModularUnlikelyIntersections.P.LatticeAndJFiberProperties ∧ ModularRelationProperties ∧ hProj4

theorem isPrimitive_one2 : IsPrimitiveMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem entryGcd_one : continuous_level_four_map (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [continuous_level_four_map]

theorem det_degree_matrix (N : ℤ) : (degree4 N).det = N := by
  simp [degree4, Matrix.det_fin_two_of]

theorem cmMatrix_det (a b c κ : ℤ) : (cmMatrix a b c κ).det = κ * (κ + b) + a * c := by
  simp [cmMatrix, Matrix.det_fin_two_of]
  ring

theorem cmMatrix_gaussian_det : (cmMatrix 1 0 1 1).det = 2 := by
  rw [cmMatrix_det]; norm_num

theorem cmMatrix_gaussian_fixes_I : IsPosDetMobiusImage (cmMatrix 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [cmMatrix_gaussian_det]; norm_num, ?_⟩
  simp [cmMatrix]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end ModularUnlikelyIntersections.J
