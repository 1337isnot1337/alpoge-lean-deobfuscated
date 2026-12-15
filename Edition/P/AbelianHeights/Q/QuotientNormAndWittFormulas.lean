/- Reading edition
Defines polynomial quotient multiplication matrices, norms, universal remainder
polynomials, and triangularity for polynomial systems, and states propositions for
triangular decomposition, Witt Hensel norm factorization, and first-Witt-coordinate
evaluation formulas.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

variable {R : Type*} [CommRing R]

def remCoeffs (c : R[X]) (d : ℕ) (h : R[X]) : Fin d → R := fun i => (h %ₘ c).coeff i

def quotientMulMatrix (c : R[X]) (d : ℕ) (h : R[X]) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => remCoeffs c d (X ^ (j : ℕ) * h) i

def resultantDet (c : R[X]) (d : ℕ) (h : R[X]) : R := (quotientMulMatrix c d h).det

variable (ι₀ : Type) (d : ℕ)

abbrev UniversalQuotientVar := Fin d ⊕ ι₀ × Fin d

def universalMonicPoly : (MvPolynomial (UniversalQuotientVar ι₀ d) ℤ)[X] :=
  X ^ d + ∑ k : Fin d, C (MvPolynomial.X (Sum.inl k)) * X ^ (k : ℕ)

def universalCoordPoly (v : ι₀) : (MvPolynomial (UniversalQuotientVar ι₀ d) ℤ)[X] :=
  ∑ k : Fin d, C (MvPolynomial.X (Sum.inr (v, k))) * X ^ (k : ℕ)

variable {ι₀ d}

def evalUniversalCoords (G : MvPolynomial ι₀ ℤ) : (MvPolynomial (UniversalQuotientVar ι₀ d) ℤ)[X] :=
  MvPolynomial.aeval (universalCoordPoly ι₀ d) G

def universalRemCoeffs (G : MvPolynomial ι₀ ℤ) : Fin d → MvPolynomial (UniversalQuotientVar ι₀ d) ℤ :=
  remCoeffs (universalMonicPoly ι₀ d) d (evalUniversalCoords G)


def JacobianPresentation.IsTriangular {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι) : Prop :=
  ∃ e : Fin V.dependent.card ≃ V.dependent, ∀ i : Fin V.dependent.card, ∀ v ∈ (V.eqn (e i)).vars,
    v ∉ V.dependent ∨ ∃ j : Fin V.dependent.card, j ≤ i ∧ v = (e j : ι)

def HasTriangularDecomposition : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ),
    ∃ (m : ℕ) (V : Fin m → JacobianPresentation ι), (∀ s, (V s).IsTriangular) ∧
      (∀ s j, (V s).Δ * ρ j ∈ Ideal.span (Set.range (V s).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, MvPolynomial.aeval x (ρ j) = 0) →
        ∃ s, (∀ i, MvPolynomial.aeval x ((V s).eqn i) = 0) ∧ MvPolynomial.aeval x (V s).Δ ≠ 0

def WittHenselSplittingNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [CharP S p] [IsAlgClosed S] (d : ℕ)
    (c : (WittVector p S)[X]), c.Monic → c.natDegree = d →
    (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable →
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : (WittVector p S)[X], resultantDet c d h = ∏ σ, h.eval (ρ σ)

def WittRootFirstCoeffFormula : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin d ⊕ Fin d) ⊕ Unit) ℤ,
    F.totalDegree ≤ p * (d + 2) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (c : (WittVector p S)[X])
      (θ : WittVector p S), c.Monic → c.natDegree = d → c.eval θ = 0 →
      ((derivative c).eval θ).coeff 0 ^ p * θ.coeff 1 =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin d => (c.coeff k).coeff 0)
          (fun k : Fin d => (c.coeff k).coeff 1)) fun _ => θ.coeff 0) F

def WittEvalFirstCoeffFormula : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ,
    F.IsWeightedHomogeneous
      (Sum.elim (Sum.elim (fun k : Fin (d + 1) => d - (k : ℕ)) (fun k : Fin (d + 1) => p * (d - (k : ℕ))))
        fun _ => 1) (p * d) ∧
    (∀ m ∈ F.support, ∑ k : Fin (d + 1), m (Sum.inl (Sum.inr k)) ≤ 1) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (h : (WittVector p S)[X]) (θ : WittVector p S),
      h.natDegree ≤ d →
      (h.eval θ).coeff 1 = ((derivative h).eval θ).coeff 0 ^ p * θ.coeff 1 +
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d + 1) => (h.coeff k).coeff 0)
          (fun k : Fin (d + 1) => (h.coeff k).coeff 1)) fun _ => θ.coeff 0) F

end ArithmeticCore.AbelianHeights2
