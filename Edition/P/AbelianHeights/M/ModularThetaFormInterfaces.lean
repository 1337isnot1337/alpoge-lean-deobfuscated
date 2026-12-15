/- Reading edition
Defines theta transformation data, modular transformation and uniform growth properties of
theta forms, gradient determinants, and the upper and lower height statements together
with their reductions.
-/

import P.AbelianHeights.T.ThetaConeIngredientInterfaces
import P.Periods.T.ThetaFramesAndCharacteristicTransforms
import P.Periods.S.SymplecticThetaTransformationData
import P.AdditionalResults.B.BihomogeneousFourierSystem

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype PeriodLatticeRealization HeightConstants
open scoped Nat

variable {g M : ℕ}

structure ThetaTransformationLaws (s : CharacteristicPermutation g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : thetaConstant M Ω = κ • s.null W
  gradient : ∀ e j, weightedThetaSeries2 {j} M Ω 0 e = κ * s.phase e * ∑ i, weightedThetaSeries2 {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, harmonicPairing Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    harmonicPairing W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def ThetaTransformationExists : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : ShiftCompatibleCorrespondence (Fin g), ∃ (s : CharacteristicPermutation g M)
  (π : Equiv.Perm (EvenChar g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, sourceSiegel Ω → sourceSiegel W → T.IsThetaTransformation Ω W κ → ∃ A, ThetaTransformationLaws s Ω W κ A

def HarmonicPairingExpansion : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M × ThetaCharacteristic g M),
  sourceSiegel τ → IsLinearMap ℂ (harmonicPairing τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    harmonicPairing τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (weightedThetaSeries2 (t.val.map l) M τ 0 c.1 * weightedThetaSeries2 ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def ModularTransformation (k : ℕ) : Prop := ∀ T : ShiftCompatibleCorrespondence (Fin g), ∃ (s : CharacteristicPermutation g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, sourceSiegel Ω → sourceSiegel W → T.IsThetaTransformation Ω W κ →
    thetaConstant M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure ScaledFourierBounds [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  exists_bound_comp_null_form : ∀ j, HasBoundedFourierExpansion {ξ | sourceSiegel (periodMatrixOfCoords M ξ)} A fun ξ => n * Φ (periodMatrixOfCoords M ξ) j
  norm_le : ∀ Ω, sourceSiegel Ω → ImaginaryPartLowerBound (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def HasExponentialLowerBound2 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, IsSiegelReduced3 Ω → ∃ j, c * Real.exp (-(r * PeriodLatticeRealization.imaginaryTrace2 Ω)) ≤ ‖Φ Ω j‖
end Vector

def ForAdmissibleForms (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), reductionConstant g ≤ M → 4 ∣ M → 0 < k →
    ModularTransformation M Φ k → ScaledFourierBounds M Φ n A → P g M k n A δ Φ

def gradientDet (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → EvenChar g M) : ℂ :=
  gradientThetaDet M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def ThetaFourthPowerRealization : Prop := ForAdmissibleForms fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : BihomogeneousSystem (Sym2 (Fin g)) (ThetaCharacteristic g M) Unit δ S (4 * k) 0), X.Sized2 (G (g + M + A)) ∧
    (∀ χ, IsCharacteristicCover2 χ → X.HasBaseDecay χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, HasExponentialLowerBound2 Φ r → X.HasExponentialLowerBound (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, sourceSiegel Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = thetaConstant M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def UpperHeightBound : Prop := ForAdmissibleForms fun g M k _ A δ _ Φ => ∀ τ, sourceSiegel τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ThetaCharacteristic g M → L), isScaledEmbedding i (thetaConstant M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ isScaledEmbedding i' (Φ τ) w ∧
        relativeLogHeight3 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def LowerHeightBound2 : Prop := ForAdmissibleForms fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), HasExponentialLowerBound2 Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, sourceSiegel τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) (w : δ → L), isScaledEmbedding i (thetaConstant M τ) y →
      isScaledEmbedding i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def GradientFormsModular : Prop := ∀ g M, 0 < M → 4 ∣ M → ModularTransformation M (gradientDet (g := g) M) (g + 2) ∧
  ∀ s D, ModularTransformation M (fun τ => harmonicProduct (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def GradientFormsUniform : Prop := ∀ g M, 0 < M → ScaledFourierBounds M (gradientDet (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, ScaledFourierBounds M (fun τ => harmonicProduct (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def GradientDetLowerBound (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → HasExponentialLowerBound2 (gradientDet (g := g) M) (N g / M ^ 2)

def combinedLevel3 (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (reductionConstant g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def thetaNormalFormBound : Prop := ∀ G G', Lift G G' → ThetaFourthPowerRealization G'
def UpperHeightTransfer : Prop := ∀ G G', Lift G G' → ThetaFourthPowerRealization G → UpperHeightBound G'
def LowerHeightTransfer : Prop := ∀ G G', Lift G G' → ThetaFourthPowerRealization G → LowerHeightBound2 G'
def ModularityReduction : Prop := ThetaTransformationExists → HarmonicPairingExpansion → GradientFormsModular
def UniformityReduction : Prop := HarmonicPairingExpansion → ∀ G G', Lift G G' → GradientFormsUniform G'
def SeparationHeightsReduction : Prop := thetaNormalFormBound → UpperHeightTransfer → LowerHeightTransfer → GradientFormsModular →
  (∀ G G', Lift G G' → GradientFormsUniform G') → ∀ M₁ N, HarmonicSeparation M₁ → GradientDetLowerBound N →
    SeparationWithHeights (combinedLevel3 M₁ N)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
