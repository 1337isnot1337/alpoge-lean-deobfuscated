/- Reading edition
Defines quartic theta identities, dyadic torsion, nonvanishing and proportionality
conditions, and matrix equations encoding polynomial relations among theta coordinates.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure RiemannThetaRelations (E : ℚ → k) (θ : RatCharSpace n → k) : Prop where
  thetaRel : AbstractTheta 2 E θ
  exists_torsion_shift_prod_norm_le : ∀ a : Fin 4 → RatCharSpace n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : LayeredIndex n 2, E (hyPolar (hpq2 b) (∑ j, a j)) * ∏ i, θ (a i + hpq2 b)

def hYBound8 (a : RatCharSpace n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ intLattice n

def SubFamily (θ : RatCharSpace n → k) : Prop := ∀ a, hYBound8 a → ∃ b, 2 • b ∈ intLattice n ∧ θ (a + b) ≠ 0

def ThetaCompatible (E : ℚ → k) (θ θ' : RatCharSpace n → k) (a a' : RatCharSpace n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ levelThetaCoord 4 E θ a = c • levelThetaCoord 4 E θ' a'

def HoldsOnEveryCoset (P : LayeredIndex n r → Prop) : Prop := ∀ b : LayeredIndex n r, ∃ b', 4 • (hpq2 b' - hpq2 b) ∈ intLattice n ∧ P b'

def IsThetaNullValues {R : Type} [CommRing R] (e : R →+* ℂ) (y : LayeredIndex n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ CellAssignment Ω ∧ ∀ b, thetaChar Ω (withTensor (hpq2 b)) = c * e (y b)

def IsNondegenerateTheta {p : ℕ} [Fact p.Prime] (ε : AlgNumbers →+* PadicAlgCl p) (y : LayeredIndex n r → AlgNumbers) : Prop :=
  HoldsOnEveryCoset fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def matrixActPair (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : RatCharSpace n) : RatCharSpace n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → LayeredIndex (Fin g) r) (f : Fin l → Fin g → ℤ)

def shiftedGramEntry (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with shiftedGramEntry m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def SatisfiesThetaRelations (ζ : k) (D : ℕ) (N : ℕ∞) (y : LayeredIndex (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → LayeredIndex (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def clampIndex (g r : ℕ) : LayeredIndex (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end diagonalEqualizer.K

end
