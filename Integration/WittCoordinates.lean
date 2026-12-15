module
public import Mathlib
public import Q.M97701

@[expose] public section

/-!
# Polynomials in finitely many Witt coordinates

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M36453.

The function dep assigns a depth to each slot. A polynomial sees only the
coefficients below that depth, even though the Witt vectors themselves
have infinitely many coefficients. Two choices organize the later argument.
A weight on each slot induces a filtration on polynomials. Witt addition
gives translation, coefficient derivatives and a test for weighted vanishing.
-/

-- Project 11 · P.M36453 · lines 7–30
noncomputable section
namespace RationalAbcReading.Original.WittCoordinates
open MvPolynomial

-- The pair (l, j) names the j-th coefficient of the Witt vector in slot l.
def WittCoordIdx {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (WittCoordIdx dep) := Subtype.instDecidableEq

-- Inject the indices into the disjoint union of the finite coordinate ranges.
theorem finite_wittCoordIdx {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (WittCoordIdx dep) :=
  Finite.of_injective (fun v : WittCoordIdx dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (WittCoordIdx dep) := @Fintype.ofFinite _ (finite_wittCoordIdx dep)

-- Polynomials use one variable per retained coefficient. A monomial is indexed
-- by its finitely supported family of exponents.
abbrev WittCoordinatePolynomial (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (WittCoordIdx dep) K

abbrev WittMultiIndex {ι : Type} (dep : ι → ℕ) : Type := WittCoordIdx dep →₀ ℕ

abbrev WittFamily (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

-- Project 11 · P.M36453 · lines 32–55
variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

-- At prime p, a slot of depth three has coordinate weights 1/p², 1/p and 1.
def coordWeight (v : WittCoordIdx dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

-- Multiply each coordinate weight by its slot weight ω and sum with multiplicity.
def indexWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * coordWeight p v) a

-- The unnormalized p-degree in slot l counts a level-j variable as p^j.
def slotDegree [DecidableEq ι] (a : WittMultiIndex dep) (l : ι) : ℕ := Finsupp.weight (fun v : WittCoordIdx dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section WeightSpaces
variable (K : Type) [CommRing K] (dep)

-- These conditions apply to every monomial with a nonzero coefficient.
def weightAtMost (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := restrictSupport K {a | indexWeight p ω a ≤ γ}
def weightBelow (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := restrictSupport K {a | indexWeight p ω a < γ}
def weightAtLeast (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := restrictSupport K {a | γ ≤ indexWeight p ω a}
def weightAbove (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := restrictSupport K {a | γ < indexWeight p ω a}
def exactWeight (ω : ι → ℝ) (γ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := restrictSupport K {a | indexWeight p ω a = γ}

-- Use unit slot weights and keep only monomials of weight strictly below T.
abbrev truncatedSpace (T : ℝ) : Submodule K (WittCoordinatePolynomial K dep) := weightBelow p dep K 1 T

abbrev truncatedDual (T : ℝ) : Type := Module.Dual K (truncatedSpace p dep K T)

-- These functionals vanish on the part of N inside the truncated space.
def truncatedAnnihilator (T : ℝ) (N : Submodule K (WittCoordinatePolynomial K dep)) : Submodule K (truncatedDual p dep K T) :=
  (N.comap (truncatedSpace p dep K T).subtype).dualAnnihilator
end WeightSpaces

-- Project 11 · P.M36453 · lines 57–93
variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

-- Substitute the retained coefficients of an actual family of Witt vectors.
def evalWitt (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : WittFamily p ι S) : WittCoordinatePolynomial K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def mapWittFamily {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : WittFamily p ι S) : WittFamily p ι S' :=
  fun l => WittVector.map f (z l)

-- The universal family uses independent variables below the cutoff and zeros above it.
variable (p dep) in
def wittVariables : WittFamily p ι (WittCoordinatePolynomial K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : WittCoordIdx dep) else 0

-- Substitute the Witt sum of two generic families. The first family lives in
-- the coefficient ring and the second supplies the outer variables.
variable (p dep) in
def wittAdditionPullback : WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep :=
  evalWitt K dep (mapWittFamily (C : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) (wittVariables p dep K) + wittVariables p dep (WittCoordinatePolynomial K dep))

-- Extract the coefficient of the outer monomial I. This defines the derivative
-- without division by any factorial.
variable (p) in
def wittDerivative (I : WittMultiIndex dep) : Module.End K (WittCoordinatePolynomial K dep) :=
  ((lcoeff (WittCoordinatePolynomial K dep) I).restrictScalars K).comp (wittAdditionPullback p dep K).toLinearMap

-- Translation substitutes y plus the generic family using Witt addition.
variable (dep) in
def translateWitt (y : WittFamily p ι K) : WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep :=
  evalWitt K dep (mapWittFamily (C : K →+* WittCoordinatePolynomial K dep) y + wittVariables p dep K)

-- After translation, every surviving monomial must have weight strictly above θ.
variable (dep) in
def weightedVanishingAt (y : WittFamily p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  (weightAbove p dep K ω θ).comap (translateWitt dep K y).toLinearMap

-- Cast each integer into the Witt ring before extracting any coefficients.
variable (p) in
def integerWittPoint (y : ι → ℤ) : WittFamily p ι K := fun l => (y l : WittVector p K)

-- The iteration count can vary from one slot to the next.
def iterateFrobenius {S : Type} [CommRing S] (i : ι → ℕ) (z : WittFamily p ι S) : WittFamily p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

-- Project 11 · P.M36453 · lines 95–106
def indicatorWeight [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

-- The first six slots have depth n. The seventh has only its zeroth coefficient.
def sevenSlotDepth (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def firstSixCoordinate {n : ℕ} (v : Fin 6 × Fin n) : WittCoordIdx (sevenSlotDepth n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [sevenSlotDepth, this]⟩

def lastSlotCoordinate (n : ℕ) : WittCoordIdx (sevenSlotDepth n) := ⟨(6, 0), by simp [sevenSlotDepth]⟩

end RationalAbcReading.Original.WittCoordinates
