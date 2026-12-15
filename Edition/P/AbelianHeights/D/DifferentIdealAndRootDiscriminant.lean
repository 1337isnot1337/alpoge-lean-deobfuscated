/- Reading edition
States trace congruences and local valuation facts bounding the different of a Galois
extension by its degree and ramified primes, yielding a logarithmic norm bound toward root
discriminant estimates.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

def rootDiscriminantBound : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L], finrank ℚ F = d → finrank F L ≤ D →
    ∀ S : Finset (Ideal (𝓞 F)),
      (∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤
        Real.log |(discr F : ℝ)| / finrank ℚ F +
          (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + C

def traceCongruenceLocal : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (P : Ideal (𝓞 L)) [P.IsPrime] (N : ℕ) (s : 𝓞 L),
    s - 1 ∈ P ^ N →
    (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ N) →
    ∃ (c : ℕ) (t : 𝓞 F), c ∣ finrank F L ∧ (t : F) = Algebra.trace F L (s : L) ∧
      algebraMap (𝓞 F) (𝓞 L) t - (c : 𝓞 L) ∈ P ^ N

def traceDivisibleOfDifferent : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (I : Ideal (𝓞 L)) (a : 𝓞 F) (s : 𝓞 L), a ≠ 0 →
    I ∣ differentIdeal (𝓞 F) (𝓞 L) →
    (∀ x ∈ I, s * x ∈ Ideal.span {algebraMap (𝓞 F) (𝓞 L) a}) →
    ∃ u : 𝓞 F, ((a * u : 𝓞 F) : F) = Algebra.trace F L (s : L)

def comapPowLeUnderPow : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → ∀ j m : ℕ,
    P ^ m ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    ¬ P ^ (m + 1) ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    (P ^ m).comap (algebraMap (𝓞 F) (𝓞 L)) ≤ P.under (𝓞 F) ^ j

def existsLocalUniformizerElem : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → ∀ j m : ℕ,
    P ^ m ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    ¬ P ^ (m + 1) ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    ∃ a : 𝓞 F, a ≠ 0 ∧ a ∈ P.under (𝓞 F) ^ j ∧ ∃ I : Ideal (𝓞 L), ¬ I ≤ P ∧
      Ideal.span {algebraMap (𝓞 F) (𝓞 L) a} = P ^ m * I

def notDvdDifferentOfNotMem : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → ∀ j m : ℕ,
    ((finrank F L : ℕ) : 𝓞 F) ∉ P.under (𝓞 F) ^ j →
    P ^ m ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    ¬ P ^ (m + 1) ∣ (P.under (𝓞 F) ^ j).map (algebraMap (𝓞 F) (𝓞 L)) →
    ¬ P ^ m ∣ differentIdeal (𝓞 F) (𝓞 L)

def differentExponentBound : Prop :=
  traceCongruenceLocal → traceDivisibleOfDifferent → comapPowLeUnderPow → existsLocalUniformizerElem →
    notDvdDifferentOfNotMem

def differentDvdDegreeConductor : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (S : Finset (Ideal (𝓞 F))),
    (∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) →
    differentIdeal (𝓞 F) (𝓞 L) ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))

def differentDvdOfExponent : Prop := notDvdDifferentOfNotMem → differentDvdDegreeConductor

def logNormDifferentBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (S : Finset (Ideal (𝓞 F))), (∀ w ∈ S, w ≠ ⊥) →
    (∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) →
    Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) ≤
      finrank ℚ L * Real.log (finrank F L) +
        finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)

def logDifferentOfDvd : Prop := differentDvdDegreeConductor → logNormDifferentBound

end ArithmeticCore.AbelianHeights2
