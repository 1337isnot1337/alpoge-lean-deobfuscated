/- Reading edition
Defines the vanishing ideal, stabilizing vector fields with an sl2-style bracket, SL2(ℤ)
push actions and the step propositions whose conjunction yields analytic uniformization,
plus a trivial one-dimensional example setup.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open Metric
open scoped MatrixGroups

noncomputable section

def upperHalfProduct (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => upperHalf

def actedBranch {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) : ℂ → Fin n → ℂ :=
  fun u => act2 γ (P.β u)

def IsModularCurveFamily {n : ℕ} (C : AlgebraicCurveData n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), Over P C ∧ α = actedBranch γ P

def Good {n : ℕ} (α0 : UpperHalfPlaneParametrization n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (upperHalfProduct n) →
    ((∀ u ∈ upperHalf, F (α u) = 0) ↔ ∀ u ∈ upperHalf, F (α0.β u) = 0)

def IsClassPreserving {n : ℕ} (α0 : UpperHalfPlaneParametrization n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, Good α0 α → Good α0 (fun u => act2 γ (α u))

structure MarkedCurveParametrization (n : ℕ) where
  C : AlgebraicCurveData n
  α0 : UpperHalfPlaneParametrization n
  S0 : Finset (Fin n)
  overBase : Over α0 C
  indicesNonempty : S0.Nonempty
  indicesSubset : S0 ⊆ C.S

def OverlapDeterminesClass : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (α0 : UpperHalfPlaneParametrization n) (α α' : ℂ → Fin n → ℂ), IsModularCurveFamily C α → IsModularCurveFamily C α' →
    ¬ (α '' upperHalf ∩ α' '' upperHalf).Countable → (Good α0 α ↔ Good α0 α')

def FibresCountable : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (α : ℂ → Fin n → ℂ), IsModularCurveFamily C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ upperHalf ∧ α u = z}.Countable

def CountableExceptionalSet : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (α0 : UpperHalfPlaneParametrization n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → IsModularCurveFamily C α →
    Good α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, IsModularCurveFamily C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ upperHalf →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ upperHalf, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ Good α0 (A (pick u)))}.Countable

def SingleTranslateInvariance : Prop :=
  ∀ (n : ℕ) (α0 : UpperHalfPlaneParametrization n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    Good α0 α → Good α0 (fun u => act2 γ (α u)) → IsClassPreserving α0 γ

def ShiftByTPreservesClass : Prop :=
  ∀ (n : ℕ) (α0 : UpperHalfPlaneParametrization n) (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n),
    Good α0 (actedBranch γ P) →
      Good α0 (actedBranch (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def GrowthCoordinateDensity : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n) (i : Fin n), i ∈ X.C.S →
    upperHalf ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : IsModularCurveFamily X.C α ∧ Good X.α0 α), (fun u => α u i) '' upperHalf)

def monoElt (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def quadPoly (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def quadraticAtVariable {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def shiftDerivation {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => quadraticAtVariable (ξ k) k

def bracketField {σ : Type} (ξ baseHom2 : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => monoElt (ξ k) (baseHom2 k)

def vanishingSet2 {n : ℕ} (α0 : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ upperHalf, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def stabilizingFields {n : ℕ} (α0 : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ vanishingSet2 α0 S0, shiftDerivation ξ Q ∈ vanishingSet2 α0 S0}

def exists_lattice_matrix_factorization (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def translationField {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • exists_lattice_matrix_factorization (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def DerivationBracketHom : Prop :=
  ∀ (σ : Type) (ξ baseHom2 : σ → Fin 3 → ℚ), shiftDerivation (bracketField ξ baseHom2) = ⁅shiftDerivation ξ, shiftDerivation baseHom2⁆

def StabilizerIsLieSubalgebra : Prop :=
  ∀ (n : ℕ) (α0 : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)),
    0 ∈ stabilizingFields α0 S0 ∧ (∀ ξ ∈ stabilizingFields α0 S0, ∀ baseHom2 ∈ stabilizingFields α0 S0, ξ + baseHom2 ∈ stabilizingFields α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ stabilizingFields α0 S0, q • ξ ∈ stabilizingFields α0 S0) ∧
        ∀ ξ ∈ stabilizingFields α0 S0, ∀ baseHom2 ∈ stabilizingFields α0 S0, bracketField ξ baseHom2 ∈ stabilizingFields α0 S0

def TranslationFieldStabilizes : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n) (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), Over P X.C →
    Good X.α0 (actedBranch γ P) → translationField γ P X.S0 ∈ stabilizingFields X.α0 X.S0

def ExtremeFieldsExist : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), Over P X.C ∧ Good X.α0 (actedBranch γ P) ∧
      ∃ e : ℚ, 0 < e ∧ translationField γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n), Over P X.C ∧ Good X.α0 (actedBranch γ P) ∧
      ∃ e : ℚ, 0 < e ∧ translationField γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def StabilizerSurjectiveAt {n : ℕ} (X : MarkedCurveParametrization n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨i, hi⟩ = p

def StabilizerSurjectiveAll : Prop := ∀ (n : ℕ) (X : MarkedCurveParametrization n), StabilizerSurjectiveAt X

def SlTwoIsSimple : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, monoElt r p ∈ J) → J ≠ ⊥ → J = ⊤

def IndependenceOfSeparatingFields : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n), StabilizerSurjectiveAt X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def CoupledCoordinatesIsomorphism : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n), StabilizerSurjectiveAt X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) ∧
          ∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def linearFactorProductCoeffs (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def applyLinearComplex (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def evalQuadratic (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def exponentialTransportMatrix (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  evalQuadratic (applyLinearComplex θ ![z ^ 2, -2 * z, 1]) w

def discriminantFn (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def constrainedValue (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := exponentialTransportMatrix θ z w ^ 6 * discriminantFn z * discriminantFn w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def AutomorphismMiddleBasis : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • exists_lattice_matrix_factorization a c → θ ![0, 0, 1] = mu • exists_lattice_matrix_factorization a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • linearFactorProductCoeffs a c a' c'

def AutomorphismQuadraticFormula : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • exists_lattice_matrix_factorization a c → θ ![0, 0, 1] = mu • exists_lattice_matrix_factorization a' c' →
        ∀ z w : ℂ, exponentialTransportMatrix θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def PushIsLieAction : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (monoElt p r) = monoElt (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (translationField γ P S0 k) = translationField (γ' * γ) P S0 k

def AutomorphismIntertwinesPush : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) →
      (∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), IsClassPreserving X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def ConstrainedValueInvariant : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ upperHalf, ∀ w ∈ upperHalf, constrainedValue θ (mobius_action g z) (mobius_action h w) = constrainedValue θ z w

def LinearDependence : Prop :=
  ∀ (n : ℕ) (X : MarkedCurveParametrization n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) →
      (∀ ξ ∈ stabilizingFields X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ upperHalf, constrainedValue θ (X.α0.β u i) (X.α0.β u k) = 0

def AnalyticUniformization : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (α0 : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ upperHalf, IsPosDetMobiusImage g (α0.β u k) (α0.β u i)

def UniformizationStatement : Prop := AnalyticUniformization

def AllUniformizationSteps : Prop :=
  (OverlapDeterminesClass ∧ FibresCountable ∧ CountableExceptionalSet ∧ SingleTranslateInvariance ∧ ShiftByTPreservesClass) ∧ GrowthCoordinateDensity ∧ (DerivationBracketHom ∧ StabilizerIsLieSubalgebra ∧ TranslationFieldStabilizes ∧ ExtremeFieldsExist ∧ StabilizerSurjectiveAll) ∧ (SlTwoIsSimple ∧ IndependenceOfSeparatingFields ∧ CoupledCoordinatesIsomorphism) ∧
    (AutomorphismMiddleBasis ∧ AutomorphismQuadraticFormula ∧ PushIsLieAction ∧ AutomorphismIntertwinesPush ∧ ConstrainedValueInvariant) ∧ LinearDependence ∧ UniformizationStatement

def StepsFromParameterInputs : Prop := ModularUnlikelyIntersections.P.JInvariantProperties → ModularUnlikelyIntersections.P.LatticeAndJFiberProperties → ModularUnlikelyIntersections.P.LocalCurveParametrizations → ModularUnlikelyIntersections.P.FiniteCurveCover → AllUniformizationSteps

theorem changeCoordinates_eq_smul (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    mobius_action g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mobius_action]

theorem same_class_refl {n : ℕ} (α0 : UpperHalfPlaneParametrization n) : Good α0 α0.β := fun _ _ => Iff.rfl

theorem actedBranch_one {n : ℕ} (P : UpperHalfPlaneParametrization n) : actedBranch 1 P = P.β := by
  funext u k
  simp [actedBranch, act2, mobius_action]

theorem isAdaptedLift_base {n : ℕ} (C : AlgebraicCurveData n) (P : UpperHalfPlaneParametrization n) (h : Over P C) : IsModularCurveFamily C P.β :=
  ⟨1, P, h, (actedBranch_one P).symm⟩

theorem bracket_e0_e2 : monoElt ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e0_e1 : monoElt ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem quadPoly_bracket_eq_wronskian (p r : Fin 3 → ℚ) :
    quadPoly (monoElt p r) = quadPoly p * Polynomial.derivative (quadPoly r) -
      Polynomial.derivative (quadPoly p) * quadPoly r := by
  simp only [quadPoly, monoElt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem refl_satisfies_automorphism_data :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (monoElt p r) =
      monoElt ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • exists_lattice_matrix_factorization 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • exists_lattice_matrix_factorization 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [exists_lattice_matrix_factorization])

def trivialFiltration2 : AlgebraicCurveData 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  relationPoly3 := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  relationPolyNeZero := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  relationPolyEval := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def trivialSectorPiece : UpperHalfPlaneParametrization 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  hyPos := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  hBoundPos := one_pos
  hBoundSpec := fun _ _ _ => by simp

theorem trivial_over : Over trivialSectorPiece trivialFiltration2 := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [upperHalf])
    have h2 := hz (2 * Complex.I) (by simp [upperHalf])
    simp only [UpperHalfPlaneParametrization.β, trivialSectorPiece, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def trivialSetup : MarkedCurveParametrization 1 where
  C := trivialFiltration2
  α0 := trivialSectorPiece
  S0 := Finset.univ
  overBase := trivial_over
  indicesNonempty := Finset.univ_nonempty
  indicesSubset := fun x _ => Finset.mem_univ x

theorem setup_nonempty : Nonempty (MarkedCurveParametrization 1) := ⟨trivialSetup⟩

end

end ModularUnlikelyIntersections.I
