/- Reading edition
Defines propositions describing Legendre coordinate changes, point addition formulas,
torsion bounds, valuation properties and arithmetic identities for finite subgroups.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def PointMapInjective : Prop :=
  ∀ (SampleDomain TargetField : Type) [Field SampleDomain] [Field TargetField] [CharZero SampleDomain] [DecidableEq SampleDomain] [DecidableEq TargetField]
    (φ : SampleDomain →+* TargetField) (l : SampleDomain),
    ∃ m : (CellSide l).toAffine.Point →+ (CellSide (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : SampleDomain) (h : (CellSide l).toAffine.Nonsingular x y),
        ∃ h' : (CellSide (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def frameLambdaNondegenerate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def frameModelAdditiveBijection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (CellSide fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : CoordinateFamily W, fr.point2 (P + Q) = fr.point2 P + fr.point2 Q) ∧ Function.Bijective fr.point2

def frameGaloisCoordinateAction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : CoordinateFamily W,
      xc (fr.point2 (is_galois_of_algebraic_alg_closed W σ P)) = σ (xc (fr.point2 P)) ∧
        F.hInvLogMulLe (fr.point2 (is_galois_of_algebraic_alg_closed W σ P)) = σ fr.s / fr.s * σ (F.hInvLogMulLe (fr.point2 P))

def frameJInvariantFormula : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (CellSide fr.lam).c₄ ^ 3 / (CellSide fr.lam).Δ

def legendreAddSubIdentities : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ S T : (CellSide l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      xc (S + T) * xc (S - T) * (xc S - xc T) ^ 2 = (xc S * xc T - l) ^ 2 ∧
        (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
          2 * (xc S + xc T) * (xc S * xc T + l) + 4 * alpha_vanishes_on_grade_two l * xc S * xc T

def DuplicationIdentity : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] (l activeSlot coord9 : SampleDomain),
    2 * (activeSlot + coord9) * (activeSlot * coord9 + l) + 4 * alpha_vanishes_on_grade_two l * activeSlot * coord9 =
      2 * coord9 * (activeSlot - coord9) ^ 2 + 2 * (derivative (f l)).eval coord9 * (activeSlot - coord9) + 4 * (f l).eval coord9

def legendreDoublingFormula : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ T : (CellSide l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (xc T) ≠ 0 ∧ xc (2 • T) = (xc T ^ 2 - l) ^ 2 / (4 * (f l).eval (xc T))

def legendreTwoTorsionTranslation : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (CellSide l).toAffine.Point, T ≠ 0 → T ≠ falseTaggedIndex l hl → xc (T + falseTaggedIndex l hl) = l / xc T

def reciprocalAddSubFactorization : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ S T : (CellSide l).toAffine.Point, S ≠ 0 → T ≠ 0 → xc S * xc T ≠ l →
      (S + T ≠ 0 → xc (S + T) ≠ 0) ∧ (S - T ≠ 0 → xc (S - T) ≠ 0) ∧
        Polynomial.C ((xc S * xc T - l) ^ 2) * (X - Polynomial.C (xc (S + T))⁻¹) *
            (X - Polynomial.C (xc (S - T))⁻¹) =
          Polynomial.C ((xc S * xc T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * alpha_vanishes_on_grade_two l * xc S * xc T) * X +
            Polynomial.C ((xc S - xc T) ^ 2)

def torsionXValuationBound : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation SampleDomain Γ₀) (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (T : (CellSide l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (xc T) * v (n : SampleDomain) ^ 2 ≤ max 1 (v l)

def torsionXComplexBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (CellSide l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def torsionCoordinatesIntegral : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (O : ValuationSubring SampleDomain) (l : SampleDomain)
    (n : ℕ), 0 < n → O.valuation (2 * (n : SampleDomain)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (CellSide l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (xc T) ≤ 1 ∧ O.valuation (V.hInvLogMulLe T) ≤ 1

def torsionYUnitAwayFromTwoTorsion : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (O : ValuationSubring SampleDomain) (l : SampleDomain)
    (n : ℕ), 0 < n → O.valuation (2 * (n : SampleDomain)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (CellSide l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.hInvLogMulLe T) = 1

def torsionXDifferenceUnit : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (O : ValuationSubring SampleDomain) (l : SampleDomain)
    (n : ℕ), 0 < n → O.valuation (2 * (n : SampleDomain)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (CellSide l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (xc S - xc T) = 1

def ValuativeCertificate : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (w : AddValuation SampleDomain (WithTop ℤ))
    (l : SampleDomain) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (K0 : Subfield SampleDomain) (e wl : ℕ),
      w (2 * (ord2 l C : SampleDomain)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (Lower2 l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (CellSide l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (xc T) = 0)) ∧ falseTaggedIndex l hl ∉ C0 ∧
            ord2 l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def subgroupProductSumFormula : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C], falseTaggedIndex l hl ∉ C →
      V.indicatorWeight l C = (ord2 l C : SampleDomain) * l +
        ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl) + 3 * xc (T + falseTaggedIndex l hl) ^ 2)

def subgroupProductInSubfield : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C], falseTaggedIndex l hl ∉ C →
      ∀ K0 : Subfield SampleDomain, l ∈ K0 → (∀ i : ℕ, (Lower2 l C).coeff i ∈ K0) → V.indicatorWeight l C ∈ K0

def subgroupProductValuation : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (w : AddValuation SampleDomain (WithTop ℤ))
    (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C],
      (∀ T ∈ nonzeroSubgroupPoints l C, w (xc T) = 0) → w (V.indicatorWeight l C) = ord2 l C • w l

end

end CyclicIsogenyBounds.C
