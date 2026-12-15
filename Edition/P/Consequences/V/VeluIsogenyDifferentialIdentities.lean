/- Reading edition
Defines a rational differential operator, Vélu coefficient and coordinate formulas, and
propositions relating isogeny identities to differential reduction over fields and Laurent
series.
-/

module
public import P.Consequences.S.SpecialJQuotientInvariantReductions

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

noncomputable def ratFuncDerivative3 {L : Type} [Field L] (r : RatFunc L) : RatFunc L :=
  (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num) *
        algebraMap L[X] (RatFunc L) r.denom -
      algebraMap L[X] (RatFunc L) r.num *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)) /
    algebraMap L[X] (RatFunc L) r.denom ^ 2

noncomputable def weierstrassCubic2 {L : Type} [Field L] (A B : L) : RatFunc L :=
  RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B

noncomputable def weierstrassDifferentialOperator {L : Type} [Field L] (A B : L) (h : RatFunc L) : RatFunc L :=
  weierstrassCubic2 A B * ratFuncDerivative3 h + (3 * RatFunc.X ^ 2 + RatFunc.C A) / 2 * h

def veluCoeffA {R : Type} [CommRing R] (A : R) (p : ℕ) (x : ℕ → R) : R :=
  A - 5 * ∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)

def veluCoeffB {R : Type} [CommRing R] (A B : R) (p : ℕ) (x : ℕ → R) : R :=
  B - 7 * ∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)

noncomputable def veluXMap {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  RatFunc.X + ∑ k ∈ Finset.Ico 1 p,
    (RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) +
      2 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 2)

def VeluDifferentialIdentity {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : Prop :=
  weierstrassCubic2 A B * ratFuncDerivative3 (veluXMap A B p x) ^ 2 =
    veluXMap A B p x ^ 3 + RatFunc.C (veluCoeffA A p x) * veluXMap A B p x +
      RatFunc.C (veluCoeffB A B p x)

def VeluIdentityForPrimeOrderPoint : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ) (T : W.toAffine.Point),
    W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 → W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      VeluDifferentialIdentity W.a₄ W.a₆ p (fun k => (k • T).xRep 0)

def VeluParameterDerivativeReduction : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧),
    VeluDifferentialIdentity (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) →
      ∃ h : RatFunc (LaurentSeries K),
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (veluCoeffA A p x))) *
              veluXMap (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
            RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (veluCoeffB A B p x)))) /
          (2 * (veluXMap (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                  (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (veluCoeffA A p x)) *
                  veluXMap (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (veluCoeffB A B p x)))) =
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A)) * RatFunc.X +
              RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B))) /
            (2 * weierstrassCubic2 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B)) +
          weierstrassDifferentialOperator (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) h

def LinearDifferentialImageVanishing : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B a b : L) (h : RatFunc L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    RatFunc.C a + RatFunc.C b * RatFunc.X = weierstrassDifferentialOperator A B h → a = 0 ∧ b = 0

def WeierstrassLinearReduction : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B α β : L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ (a b : L) (U : L[X]),
      Polynomial.C α * Polynomial.X + Polynomial.C β =
          2 * (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.derivative U) -
            U * (3 * Polynomial.X ^ 2 + Polynomial.C A) ∧
        2 * (4 * A ^ 3 + 27 * B ^ 2) * b = 3 * (2 * A * β - 3 * B * α)

def VeluSummandDifferentialIdentity : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B e : L),
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.X - RatFunc.C e + weierstrassDifferentialOperator A B (-2 / (RatFunc.X - RatFunc.C e))

def IsogenyDifferentialPullback : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B A' B' : L) (I : RatFunc L) (U : L[X]),
    weierstrassCubic2 A B * ratFuncDerivative3 I ^ 2 = I ^ 3 + RatFunc.C A' * I + RatFunc.C B' →
    ratFuncDerivative3 I ≠ 0 →
      weierstrassDifferentialOperator A B
          (Polynomial.aeval I U / (I ^ 3 + RatFunc.C A' * I + RatFunc.C B') * ratFuncDerivative3 I) =
        Polynomial.aeval I (Polynomial.derivative U) -
          Polynomial.aeval I U * (3 * I ^ 2 + RatFunc.C A') /
            (2 * (I ^ 3 + RatFunc.C A' * I + RatFunc.C B'))

def VeluDifferentialReductionImplication : Prop :=
  SpecialJTorsionSpecialization → SpecialJQuotientInvariants → TorsionQuotientDiscriminantIdentity → VeluIdentityForPrimeOrderPoint →
    VeluParameterDerivativeReduction → LinearDifferentialImageVanishing → WeierstrassLinearReduction → VeluSummandDifferentialIdentity →
      IsogenyDifferentialPullback → SpecialJQuotientLinearCoefficients

end ArithmeticResults
