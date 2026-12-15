/- Reading edition
Defines weighted degree bounds, a tangential differential operator, curve hypotheses and
tower approximation congruences, and formulates arithmetic, factorization and rank bounds.
-/

import P.ExplicitBounds.E.ExplicitCurveReductionStatements

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

section
variable {K : Type} [Field K]

def HasWeightedDegreeBound (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def innerDerivative (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def curveTangentDerivative (G u : K[X][X]) : K[X][X] := derivative G * innerDerivative u - innerDerivative G * derivative u

abbrev innerXPowPred (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure TowerCurveData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  hWeightG : HasWeightedDegreeBound a (a * N) G
  irreducible : Irreducible G
  hNormEq12 : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  hDeltaDeg2 : Δ.natDegree = a * N * (N - 1)
  hWeightB : HasWeightedDegreeBound a (a * (N - 1) * (N - 1)) b
  hGDvdDeltaSub : G ∣ C Δ - b * derivative G
  hWeightC : HasWeightedDegreeBound a (p * a * N) c
  hDerivC : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  hDerivYC : innerDerivative c = innerDerivative G ^ p * innerXPowPred p - G ^ (p - 1) * innerDerivative G
  commonDivisor : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * innerDerivative G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def CongruenceRelations (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs lhsPoly R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * lhsPoly - b ^ p * innerDerivative G ^ p * qs - R'

def HasRemainderWeightBounds (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  HasWeightedDegreeBound a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    HasWeightedDegreeBound a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def evalBivariate2 (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def ceilDivFourN (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def homogenizationWeight (p a N : ℕ) : ℕ := p * (a * N + 2)

def WeightedClosureProperties : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), HasWeightedDegreeBound a n u → HasWeightedDegreeBound a m v → HasWeightedDegreeBound a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), HasWeightedDegreeBound a n u → HasWeightedDegreeBound a n v →
    HasWeightedDegreeBound a n (u + v) ∧ HasWeightedDegreeBound a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → HasWeightedDegreeBound a n u → HasWeightedDegreeBound a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeBound a n u → HasWeightedDegreeBound a (n - 1) (innerDerivative u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeBound a n u → HasWeightedDegreeBound a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → HasWeightedDegreeBound a (a * N) G →
    HasWeightedDegreeBound a n u → HasWeightedDegreeBound a n (u %ₘ G) ∧ HasWeightedDegreeBound a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (HasWeightedDegreeBound a (n + h.natDegree) (C h * u) ↔ HasWeightedDegreeBound a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), HasWeightedDegreeBound a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def WeightedFactorsStatement : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → HasWeightedDegreeBound a (a * N : ℕ) G →
  HasWeightedDegreeBound a (a * G₁.natDegree : ℕ) G₁ ∧ HasWeightedDegreeBound a (a * G₂.natDegree : ℕ) G₂

def FrobeniusRankBound : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), TowerCurveData p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (innerDerivative G ^ p)))))

end ArithBounds.Curves2
