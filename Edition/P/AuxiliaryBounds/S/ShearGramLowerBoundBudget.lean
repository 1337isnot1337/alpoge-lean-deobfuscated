/- Reading edition
Defines an explicit shear error budget and a ceiling grid size, then proves a lower bound
on the Gram pairing of decomposition points using profile mass sums under interlacing
weight hypotheses.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
import P.AuxiliaryBounds.S.SignedDigitSelfPairingBounds
import P.AuxiliaryBounds.S.SignedDigitGramLowerBound
import P.AuxiliaryBounds.S.SignedDigitShearFiberLowerBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

def shearErrorBudget (scale12 T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  shearErrorBound scale12 T τ card k + 100 * k ^ 2 * (e₁ + 3) * scale12 * T + 10 * scale12 ^ 2 * T + 1

def shearGridSize (scale12 T : ℝ) : ℕ := ⌈scale12 ^ 2 * T ^ 2⌉₊

theorem gram_lower_bound_of_profile_bounds (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ selfPairingSum n b ∧ √(selfPairingSum n b) ≤ scale12 * T ∧ (∀ v, norm2 (D.z v) ≤ √(selfPairingSum n b) + e₁) ∧
    (k : ℝ) ^ 2 * selfPairingSum n b - 2 * k * positiveProfileGap n (b none) (b (some (.inr j))) -
        shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ∧
    ∀ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.A.toEquivariantModel) ^ 2 ≤ 3 * T → ∀ v,
      -(profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) + (totalWeight5 n (b none) +
        profileMassSum n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        pairing2 (D.z v) (hSignedDigits.neg2 w.A.toEquivariantModel) := by
  have h1 := SignedDigitPairing.transfer_bounds_of_hyp w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3 hint hk hEval13 hlo hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogBound28 hMostPrimes3 hg hR hfin hD hCover18 hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, SignedDigitPairing.genericFiber_norm_sq_lower_bound w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3 hint hk hEval13 hlo hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogBound28 hMostPrimes3 hg hR hfin hD hCover18 hε hΛ,
    SignedDigitPairing.gram_lower_bound_signed_digit w j b V c D hT hn hcard hb hScaleLarge hLowerBound17 he₁ hScaledSqLeR hsupp hPrimeCondition3 hint hk hEval13 hlo hlh hhi hV hExistsApproximation hτ hTauLeErr hCardErrLeHalf hc hLogBound28 hMostPrimes3 hg hR hfin hD hCover18 hε hΛ⟩

end ZeroEstimates
