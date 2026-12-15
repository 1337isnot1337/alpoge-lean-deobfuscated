/- Reading edition
Defines alternating wedge forms of functions, normalized theta Wronskians and weights, and
propositions on wedge identities, base change, theta evaluation and rational or integral
algebraic relations satisfied by Wronskians.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

def wedgeOfFunctions (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def normalizedWronskian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M) : ℂ :=
  thetaWronskianDet M τ z I / ((2 * Real.pi * Complex.I) ^ g * thetaConstant M τ b ^ 2)

def thetaWeight (g M : ℕ) : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def integralWronskianEquation (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → ThetaCharacteristic g M) (b : ThetaCharacteristic g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (thetaWeight g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → thetaConstant M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * normalizedWronskian M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => thetaConstant M τ c / thetaConstant M τ b)
            (fun c => thetaSeries M τ z c)) (d j) *
            (N₁ * normalizedWronskian M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def integralWronskianRelationsExist : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    integralWronskianEquation g M N₁

def wedgeQuotientFormula : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        wedgeOfFunctions L' f

def wedgeMultilinearExpansion : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    wedgeOfFunctions L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        wedgeOfFunctions L' (fun j => r (e j))

def topFormsAreMultiples : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : ImportedTopFormModel L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.formIn2 L K

def wedgeBaseChange : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : ImportedTopFormModel L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    wedgeOfFunctions L f = e • m.formIn2 L K →
      wedgeOfFunctions L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.formIn2 L' K'

def thetaEvalInjective : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), sourceSiegel τ → isThetaRealization L i τ M F ρ →
    ∀ k : thetaFunctionField hM ρ,
      (∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def thetaEvalCompatible : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), sourceSiegel τ → isThetaRealization L i τ M F ρ →
    (∀ c, ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (thetaRatio2 hM ρ c : F) z =
      thetaSeries M τ z c / thetaSeries M τ z (zeroCharacteristic hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → thetaFunctionField hM ρ),
      ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : thetaFunctionField hM ρ) : F)
        z = eval₂ i (fun j => evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def wronskianEvalFormula : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) (κ : ℂ),
      thetaConstant M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m₀ : ImportedTopFormModel L (thetaFunctionField hM ρ) g,
          (∀ᵐ z, modelJacobianFunction hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : ThetaCharacteristic g M) (e : Fin (g + 1) → ThetaCharacteristic g M)
            (V : thetaFunctionField hM ρ), y b ≠ 0 →
            wedgeOfFunctions L (fun j => thetaRatio2 hM ρ (e j)) =
              V • (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) • m₀.formIn2 L _) →
            ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              normalizedWronskian M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                thetaSeries M τ z (zeroCharacteristic hM) ^ (g + 1)

def scaledRefFormFromRelation : Prop :=
  wedgeQuotientFormula → wedgeMultilinearExpansion → topFormsAreMultiples → wedgeBaseChange →
    thetaEvalInjective → thetaEvalCompatible → wronskianEvalFormula → completeSystemMonomialNonzero →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → integralWronskianEquation g M N₁ →
      ScaledIntegralRefForm g M hM N₁


def rationalWronskianRelation (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → ThetaCharacteristic g M,
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), sourceSiegel τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
            (fun c => (t : ℂ) * thetaSeries M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (thetaWronskianDet M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def rationalToIntegralRelation : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → rationalWronskianRelation g M) →
    integralWronskianRelationsExist

end ArithmeticCore.AbelianHeights2
