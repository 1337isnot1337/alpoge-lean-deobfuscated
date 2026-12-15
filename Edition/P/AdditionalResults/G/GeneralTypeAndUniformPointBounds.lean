/- Reading edition
Formulates general-type fiber-power, tower, and special-fiber lifting properties alongside
uniform degree-bounded algebraic cutting, covering, rational-point counting, and
hyperelliptic curve point bounds over algebraic number fields.
-/

import P.AdditionalResults.G.GeneralTypeForDynamicalModuli

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open MvPolynomial IntermediateField Coordinates4 GT

def PrimeDefects (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def FinitenessOverClosure (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def IsIndependentCompositum {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def HighFiberPowerGeneralType : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => FinitenessOverClosure Ω R → GeneralType2 Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), IsIndependentCompositum ι →
    ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def GeneralTypeTower : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => GeneralType2 k Ω → GeneralType2 Ω R → GeneralType2 k R
def GeneralTypeFromSpecialFiber : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → GeneralType2 k S → GeneralType2 Ω R

section
variable {N : ℕ}
def CutOutInWeight2 (δ : ℕ) (X : Set (Fin N → Qbar)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) Qbar), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def Dominates2 (δ : ℕ) (X : Set (Fin N → Qbar)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra Qbar L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) Qbar) (b : MvPolynomial (Fin N) Qbar)
    (W : IntermediateField Qbar L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin Qbar (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType2 Qbar W
def points2 (K : IntermediateField ℚ Qbar) (X : Set (Fin N → Qbar)) : Set (Fin N → Qbar) := {x ∈ X | ∀ i, x i ∈ K}
end
def Uniformly2 (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ Qbar → Set (Fin N → Qbar) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ Qbar, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → Qbar), CutOutInWeight2 δ X → p δ B K X

def Uniform3 : Prop := Uniformly2 fun δ B K X => Dominates2 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points2 K X, eval x P = 0
def PeriodRepresentation : Prop := ∀ μ : ℕ → ℕ, Uniformly2 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e ≤ B, CutOutInWeight2 e Z ∧ ¬ Dominates2 (μ e) Z
def Count2 : Prop := Uniformly2 fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra Qbar L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType2 Qbar (adjoin Qbar (Set.range ξ))) → (points2 K X).encard ≤ B
def UniformHyperellipticPointBound : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def MainResults3 : Prop := HighFiberPowerGeneralType ∧ GeneralTypeTower ∧ GeneralTypeFromSpecialFiber
def Quantitative2 : Prop := MainResults3 ∧ Uniform3 ∧ PeriodRepresentation ∧ Count2 ∧ UniformHyperellipticPointBound

end UniformBounds2
