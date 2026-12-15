/- Reading edition
Defines the shifted exponential grid for base parameters and constructs projected,
modulus-restricted, and fivefold rescaled graded families derived from the truncated base
family.
-/

module
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.S.ShiftedProfileBlockWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

variable {w : ZeroEstimates.Setup2}

def baseGrid2 (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (kl logTwoSteps : ℕ) : ExtendedGridPoint where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + logTwoSteps
  betaPos := mul_pos hh (Real.exp_pos _)
  etaPos := hη
  etaLe := eta_le_one_div_fifty

def projectedBaseFamily {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    StructuralData w (CoordIndex2 κ m → ZMod N) :=
  StructuralData.smul ((5 * m : ℝ≥0)⁻¹)
    (push (comap2 (Equiv.prodComm (CoordIndex2 κ m → ZMod N) ↥𝓔) (TransferCertificate.uniform_fibers_equiv _)
      (reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N ϖ R))))

def restrictedBaseFamily {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    StructuralData w (CoordIndex2 κ m → ZMod qs) :=
  restrict2 1 (fun _ => qs) (projectedBaseFamily (w := w) 𝓔 N ϖ R)

def scaledFamily {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : StructuralData w (CoordIndex2 κ m → ZMod qs) :=
  StructuralData.smul 5 (changeModulus (1 / 5) (fun _ => q') (restrictedBaseFamily (w := w) 𝓔 N ϖ R qs))

end ZetaTheory.Base
