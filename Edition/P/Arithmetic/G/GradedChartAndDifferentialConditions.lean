/- Reading edition
Defines homogeneous relations, chartwise detection and gluing modulo ideals, and
differential data relating coordinate minors, derivations and Kähler differentials.
-/

module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace ArithmeticCore.VarietyChartAndMorphismExistence

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def chart2 (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def gradedPiece (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def HasHomogeneousRelations (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def ChartRestrictionInjectiveMod (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ gradedPiece B y m, (∀ c, b / y c ^ m ∈ I • (chart2 B y c).toSubmodule) → b ∈ I • gradedPiece B y m

variable (B) in
def ChartGluingSurjectiveMod (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ chart2 B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (chart2 B y c ⊔ chart2 B y c').toSubmodule) →
      ∃ b ∈ gradedPiece B y m, ∀ c, b / y c ^ m - t c ∈ I • (chart2 B y c).toSubmodule

variable (B ν g) in
structure ChartDerivationData (y : ι → K) where
  deriv : Fin g → Derivation B K K
  coordinates2 : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  rootSpec : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => coordinates2 (E i) j).det
  minorsSpanTop : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ gradedPiece B y 2, ∃ e, v = w • coordinates2 e}
  gradient : ∀ c e, y c ^ 4 • coordinates2 e ∈
    Submodule.span B {v | ∃ w ∈ gradedPiece B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace ChartDerivationData

variable {y : ι → K} (P : ChartDerivationData B ν g y)

def scaledCofactor (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.coordinates2 (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.scaledCofactor E i j • P.deriv j

def jacobianDet6 (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def DerivationsDetectDifferentials (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → chart2 B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (chart2 B y c) (v i) = 0

end ChartDerivationData

end ArithmeticCore.VarietyChartAndMorphismExistence
