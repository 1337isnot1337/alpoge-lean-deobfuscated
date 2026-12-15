/- Reading edition
Defines row window indicators, the ratio (m−k)/(5m), iterated tiered profiles obtained by
capping and refilling rows, and the shear equivalence used to combine paired supply
families.
-/

module
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

def rowWindow (g : ExtendedGridPoint) (i₀ kl logTwoSteps k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.schemeTensor i).indicator 1 μ else 0

theorem windowIndicatorSum_eq_rowWindow (g : ExtendedGridPoint) {κ k : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ k) :
    windowIndicatorSum g i₀ kl logTwoSteps α = rowWindow g i₀ kl logTwoSteps k α.2 := rfl

def tierRatio (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def adjustUnitWeights (g : ExtendedGridPoint) (i₀ kl logTwoSteps m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then tierRatio m k + (1 - tierRatio m k) * rowWindow g i₀ kl logTwoSteps k row j μ else t row j μ

def iteratedTierProfile (g : ExtendedGridPoint) (i₀ kl logTwoSteps m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => rowWindow g i₀ kl logTwoSteps m
  | d + 1 => adjustUnitWeights g i₀ kl logTwoSteps m (m - (d + 1)) (iteratedTierProfile g i₀ kl logTwoSteps m d)

def unitWeightIndicator (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def capAtRatio (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then tierRatio m k else t row j μ

def subExtensionEquiv {κ m k : ℕ} (Q q' : ℕ) :
    ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) ≃ ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((extendByZero15 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((extendByZero15 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def pairFamily2 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : StructuralData w (CoordIndex2 κ m → ZMod Q)) (y₂ : StructuralData w (CoordIndex2 κ k → ZMod q')) :
    StructuralData w ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) :=
  TransferCertificate.add (TransferCertificate.comap2 Prod.fst TransferCertificate.fst_isBalanced y₁) (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced y₂)

def shearedSum2 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : StructuralData w (CoordIndex2 κ m → ZMod Q))
    (y₂ : StructuralData w (CoordIndex2 κ k → ZMod q')) : StructuralData w (CoordIndex2 κ m → ZMod Q) :=
  TransferCertificate.push (TransferCertificate.comap2 (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q') (TransferCertificate.uniform_fibers_equiv _) (pairFamily2 y₁ y₂))

end ZetaTheory.BlockIndex3.Supply
