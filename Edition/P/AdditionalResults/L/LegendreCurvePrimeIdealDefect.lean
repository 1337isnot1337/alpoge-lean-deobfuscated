/- Reading edition
Defines Legendre elliptic curves with period lattices, Weierstrass coordinates, relation
dimension and defect of prime ideals, and states finiteness of defect-minimal subvarieties
under a uniform height bound for implicit partial-derivative ratios.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticZilberPink

open NumberField MvPolynomial

noncomputable section

def partialRatio {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def LegendreRatioHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          CyclicIsogenyBounds.affineHeight2 (partialRatio F x y i) ≤ ε * ∑ j, CyclicIsogenyBounds.affineHeight2 (x j) +
            A * (CyclicIsogenyBounds.normalizedLogDiscriminant K + (Module.finrank ℚ K : ℝ) ^ B)

structure LegendreCurve where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  hLNeZero : l ≠ 0
  hLNeOne : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  hG3_2 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : LegendreCurve)

def shiftedWeierstrassX3 (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def weierstrassY3 (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def weierstrassCoords2 {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => shiftedWeierstrassX3 E (z i)) fun i => weierstrassY3 E (z i)

def IsRelationOn {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → weierstrassCoords2 E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def relationRankOfSet {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | IsRelationOn E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def sectionMassDefect (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (relationRankOfSet E (ModularUnlikelyIntersections.complexZeroLocus q) : ℤ) - (ModularFiniteness.quotientTranscendenceDegree q : ℤ)

def FiniteCoverBelowDefect : Prop :=
  LegendreRatioHeightBound → ∀ (E : LegendreCurve) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ sectionMassDefect E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → sectionMassDefect E n q < e → ∃ q' ∈ Qs, q' ≤ q

def OptimalSubgroupDescent : Prop :=
  LegendreRatioHeightBound → ∀ (E : LegendreCurve) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → sectionMassDefect E n q < sectionMassDefect E n q'}.Finite

def LegendreCurvesExist : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : LegendreCurve, E.l = l

end

end EllipticZilberPink
