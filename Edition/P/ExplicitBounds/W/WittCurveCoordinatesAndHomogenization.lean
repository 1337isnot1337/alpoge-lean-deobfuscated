/- Reading edition
Defines weighted Witt coordinates, homogenized approximation polynomials and a corrected
derivation, then formulates a nonvanishing implication for evaluations of the homogenized
polynomial.
-/

import P.ExplicitBounds.W.WeightedCurveTowerApproximationData

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

abbrev CurveWittPolynomial (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def twoTermWittVariables (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (CurveWittPolynomial K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def renameToZerothCoordinates2 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] CurveWittPolynomial K :=
  MvPolynomial.rename fun j => (j, 0)

def curveWeights (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def curveWittWeights (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * curveWeights a v.1

def threeVariableEmbedding {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def dehomogenizeBinaryForm (Δ : ArithmeticCore.D.BinaryPolynomial K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def dehomogenize (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def dehomogenizeTernaryForm (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def weightedHomogenization2 (a e : ℕ) (u : K[X][X]) : CurveWittPolynomial K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : CurveWittPolynomial K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def wittTMinor (p : ℕ) : CurveWittPolynomial K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def weightedWittSMinor (p a : ℕ) : CurveWittPolynomial K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : CurveWittPolynomial K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def homogenizedApproximation (p a N : ℕ) (q qs lhsPoly : K[X][X]) : CurveWittPolynomial K :=
  weightedHomogenization2 a (homogenizationWeight p a N) q +
    weightedHomogenization2 a (homogenizationWeight p a N - (a + 1) * p) qs * weightedWittSMinor p a +
    weightedHomogenization2 a (homogenizationWeight p a N - 2 * p) lhsPoly * wittTMinor p

end

def scaledDerivativeIterate {B : Type} [CommRing B] (deriv4 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => deriv4 u
  | j + 2 => g * deriv4 (scaledDerivativeIterate deriv4 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (deriv4 g * scaledDerivativeIterate deriv4 g u (j + 1))

def scaledTaylorSum (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (deriv4 : Derivation K B B)
    (g w0 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w0) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * scaledDerivativeIterate deriv4 g u j

def correctedWittSDerivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (CurveWittPolynomial K) (CurveWittPolynomial K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (CurveWittPolynomial K)
    (CurveWittPolynomial K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : CurveWittPolynomial K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (CurveWittPolynomial K)
        (CurveWittPolynomial K))

structure WittCurveData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (wittPoly2 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  IsAdmissible3 : WeightedMonicFormOverRing a N wittPoly2
  exists_decomp : ∃ (α β : K) (lam : ArithmeticCore.D.BinaryPolynomial K),
    ReducedCurveData a N (wittPoly2.map (MvPolynomial.map wittReduction)) α β lam
  eval_companion : MvPolynomial.eval ![0, 1] (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map
    (MvPolynomial.map wittReduction))
    (derivative (wittPoly2.map (MvPolynomial.map wittReduction)))) ≠ 0
  isWeightedHomogeneous_of_exactWeight : C0.IsWeightedHomogeneous (curveWeights a) (p * (a * N))
  witt_eval_eq : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K)
      (threeVariableEmbedding wittPoly2)).coeff 1 =
    ∑ j, renameToZerothCoordinates2 K (MvPolynomial.pderiv j
        (MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2)) ^ p) * MvPolynomial.X (j, 1) +
      renameToZerothCoordinates2 K C0
  pderiv_eq : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map wittReduction (threeVariableEmbedding wittPoly2))

def TowerNonvanishingStatement : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (wittPoly2 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), WittCurveData p K a N wittPoly2 C0 → 12 * a * N ^ 2 < p →
  TowerCurveData p a N (dehomogenize (wittPoly2.map (MvPolynomial.map wittReduction))) b (dehomogenizeTernaryForm C0)
    (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction))
      (derivative (wittPoly2.map (MvPolynomial.map wittReduction))))) →
  ∀ q qs lhsPoly R R' : K[X][X],
    CongruenceRelations p (dehomogenize (wittPoly2.map (MvPolynomial.map wittReduction))) b
      (dehomogenizeTernaryForm C0)
      (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction))
        (derivative (wittPoly2.map (MvPolynomial.map wittReduction))))) q qs lhsPoly R R' →
    HasRemainderWeightBounds p a N (ceilDivFourN p N : ℤ) R R' →
    HasWeightedDegreeBound a (homogenizationWeight p a N : ℕ) q →
    HasWeightedDegreeBound a ((homogenizationWeight p a N : ℤ) - (a + 1) * p) qs →
    HasWeightedDegreeBound a ((homogenizationWeight p a N : ℤ) - 2 * p) lhsPoly →
    (homogenizedApproximation p a N q qs lhsPoly).IsWeightedHomogeneous (curveWittWeights a p)
      (homogenizationWeight p a N) ∧
    renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction))
          (derivative (wittPoly2.map (MvPolynomial.map wittReduction))))) ^ p *
        homogenizedApproximation p a N q qs lhsPoly ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (homogenizationWeight p a N + ceilDivFourN p N),
        renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map (MvPolynomial.map wittReduction))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K)
          (threeVariableEmbedding wittPoly2)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K (threeVariableEmbedding (wittPoly2.map
        (MvPolynomial.map wittReduction)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (twoTermWittVariables p K) (threeVariableEmbedding wittPoly2)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map
        (MvPolynomial.map wittReduction))
        (derivative (wittPoly2.map (MvPolynomial.map wittReduction)))) ≠ 0 →
      evalBivariate2 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalBivariate2 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (wittTMinor p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (homogenizedApproximation p a N q qs lhsPoly) ≠ 0

end ArithBounds.Curves2
