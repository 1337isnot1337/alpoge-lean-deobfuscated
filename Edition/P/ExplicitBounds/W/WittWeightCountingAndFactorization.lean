/- Reading edition
Defines, but does not prove, the following. `pWeightedSum` is the sum of `p ^ j * α j` over
`j`, and `weightPartitionSum` is the `ENNReal` sum over `α` of the exponential of
`-(c * pWeightedSum p α / (θ * p ^ m))`. The `Prop` conditions are `PartitionSumEstimate`,
`WeightSliceCounting`, `ExactWeightPolynomialExistence`, `WittSubstitutionFactorization`, and
`TruncatedWittPowerIdentity`, together with the implication `Prop`s
`CountingFromPartitionEstimate`, `PolynomialExistenceFromCounting`, and
`FactorizationFromPowerIdentity`. No theorem is proved in this module.
-/

import P.ExplicitBounds.W.WittInverseAndMinorReductionDefs
import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingSpecs

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore
open scoped ENNReal

def pWeightedSum (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def weightPartitionSum (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * pWeightedSum p α / (θ * p ^ m))))

def PartitionSumEstimate : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → weightPartitionSum p m θ 1 ≠ 0 ∧
    weightPartitionSum p m θ 1 ≠ ⊤ ∧
  weightPartitionSum p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * weightPartitionSum p m θ 1

def WeightSliceCounting : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S ∧
        (pWeightedSum p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S}

def ExactWeightPolynomialExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (matrixFamily : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N (matrixFamily f)) P₀ ∈
        weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {i}) ((m + 1) * (1 - 1 / X) * θ)

def WittSubstitutionFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : ι => m + 1)) (Q : CoordPolynomial K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {k}) c) →
    ∃ Q' ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => wittVariables p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.ArithBounds.SubspaceTheorem2.TruncatedWittPowerIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * truncatedBinomialPower p r m u).coeff j

def FactorizationFromPowerIdentity : Prop := TruncatedWittPowerIdentity → WittSubstitutionFactorization
def CountingFromPartitionEstimate : Prop := PartitionSumEstimate → WeightSliceCounting
def PolynomialExistenceFromCounting : Prop := WeightSliceCounting → ExactWeightPolynomialExistence

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
