/- Reading edition
Defines the base characteristic, linear combinations of normalized theta generators,
integrality at a finite place, the analytic relation ideal, and evaluation of field
elements and Jacobian-weighted model functions via theta series.
-/

module
public import P.AbelianHeights.T.TopFormModelsAndLocalNormInfima

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def zeroCharacteristic (hM : 0 < M) : ThetaCharacteristic g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def thetaRatio2 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (c : ThetaCharacteristic g M) :
    thetaFunctionField hM ρ :=
  ⟨ρ (X c) / ρ (X (zeroCharacteristic hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def linearThetaCombination {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K'] (a : ThetaCharacteristic g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (thetaFunctionField hM ρ) K' (thetaRatio2 hM ρ c)

def integralAtPlace {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def thetaRelationIdeal2 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) :
    Ideal (MvPolynomial (ThetaCharacteristic g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * thetaSeries M τ z (σ c))

def evalThetaPolynomial {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * thetaSeries M τ z (σ c)) P

open Classical in
def evalFieldElement {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    evalThetaPolynomial s τ σ ε h.choose.1 z / evalThetaPolynomial s τ σ ε h.choose.2 z
  else 0

def modelJacobianFunction {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  evalFieldElement s τ σ ε ρ ((m.coeff : thetaFunctionField hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (evalFieldElement s τ σ ε ρ ((m.coord j : thetaFunctionField hM ρ) : F)) z
        (Pi.single k 1)).det

end ArithmeticCore.AbelianHeights2
