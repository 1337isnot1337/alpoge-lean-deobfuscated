/- Reading edition
Defines truncated inverse and binomial expansions of Witt vectors, families from linear
combinations of Witt variables, signed minor polynomials, degree bounds, and the statement
reducing vanishing to a homogeneous binary form in two minors.
-/

import P.ExplicitBounds.S.SubspacePolynomialPresentation
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def approxInverse (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def truncatedBinomialPower (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def ApproxInverseSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * approxInverse p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def linearCombinationFamily (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => m + 1) (a b) * wittVariables p (fun _ : ι => m +
      1) K (y b i)

def signedMinorPoly {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (skipColumn j i)) :
      MvPolynomial ι K))
end Bin

def homogeneousDegreeBound (m degreeParam : ℕ) : ℕ := (degreeParam + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * degreeParam
def finalWeightBound (N m degreeParam : ℕ) : ℕ := 4 * N * (m + 1) * (homogeneousDegreeBound m degreeParam + degreeParam + 1)

def SignedMinorReductionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m degreeParam : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → homogeneousDegreeBound m degreeParam < p →
  ∀ (P₀ : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ exactWeight p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ degreeParam →
  ∀ (commonSpan : Submodule K (CoordPolynomial K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : WittMultiIndex fun _ : Fin N => m + 1), indexWeight p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (linearCombinationFamily p K m N y a) (D p K I P₀) ∈ commonSpan) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ homogeneousDegreeBound m degreeParam ∧
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (aeval ![signedMinorPoly K y j₁, signedMinorPoly K y j₂] h) ∈
        commonSpan * weightAtMost p (fun _ : ι => m + 1) K 1 (finalWeightBound N m degreeParam)

end ArithBounds.SubspaceTheorem2
