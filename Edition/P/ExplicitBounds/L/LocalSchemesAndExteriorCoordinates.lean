/- Reading edition
Defines local matrix schemes over number fields, successive minima subject to finite place
constraints, exterior coordinates, subspace heights, and a rigidity predicate.
-/

import P.Roth.S.SubspaceTheoremEffectiveStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure LocalFormMatrices (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def LocalFormMatrices.ofLinearForms {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infiniteRowIndex : InfinitePlace K → Fin n → Fin R) (finiteRowIndex : FinitePlace K → Fin n → Fin R) : LocalFormMatrices K n where
  T := T
  inf w := Matrix.of fun i j => L (infiniteRowIndex w i) j
  fin v := Matrix.of fun i j => L (finiteRowIndex v i) j

def HasIntegralHouseBound {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def heightDiscriminantBound (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def placeNorm2 (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def locallyAdmissibleVectors (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ placeNorm2 v ^ (-(a v i : ℤ))}

def weightedInfiniteNorm (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def logVolume (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v)

def spanFirstVectors (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def IsSuccessiveMinimaFamily (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ locallyAdmissibleVectors A a ∧ lam k = weightedInfiniteNorm A b (x k) ∧
    ∀ z ∈ locallyAdmissibleVectors A a, z ∉ spanFirstVectors x k.val → lam k ≤ weightedInfiniteNorm A b z

def initialFamily (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev FixedCardSubset (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def fixedCardSubsetEquivFin (n s : ℕ) : FixedCardSubset n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def minorIndices (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((fixedCardSubsetEquivFin n s).symm I).1.orderEmbOfFin ((fixedCardSubsetEquivFin n s).symm I).2

def compoundMatrix {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (minorIndices n s I) (minorIndices n s J)).det

def wedge2 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (minorIndices n s I a)).det

def subspaceBasis (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def subspaceAffineHeight (U : Submodule K (Fin n → K)) : ℝ := absoluteLogProjectiveHeight (wedge2 (subspaceBasis U))

def selectedWedge {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  wedge2 fun a => L (J a)

def wedgeRelationSpace {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {omega2 | ∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ om = 0 → selectedWedge L J ⬝ᵥ omega2 = 0}
  add_mem' := by
    intro p q hp hq J hMinorPairingZero
    simp [dotProduct_add, hp J hMinorPairingZero, hq J hMinorPairingZero]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J hMinorPairingZero
    simp [dotProduct_smul, hp J hMinorPairingZero]

def IsDeterminedByWedgeRelations {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ wedgeRelationSpace L (wedge2 (subspaceBasis T)) = Submodule.span K {wedge2 (subspaceBasis T)}

end ArithBounds.SubspaceTheorem2
