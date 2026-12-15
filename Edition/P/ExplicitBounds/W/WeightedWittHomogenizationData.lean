/- Reading edition
Defines integer weights, homogenization and specialization maps, truncated inverse powers
and auxiliary Witt families for transforming polynomial relations and Frobenius lifts.
-/

import P.ExplicitBounds.L.LoweredSystemConstruction

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def liftedWeight (n k : ℕ) (τ : ι → ℝ) : LiftedVar ι φ s → ℝ
  | Sum.inl l => scaledWeight n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def homogenizingCoord (n : ℕ) (hn : 0 < n) : CoordIndex (fun _ : LiftedVar ι φ s => n) := ⟨(homogVar, 0), hn⟩

def tupleSlotWeight (n k : ℕ) (τ : ι → ℝ) : LiftedVar ι φ s → ℕ
  | Sum.inl l => scaledWeight n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def tupleWeight (n k : ℕ) (τ : ι → ℝ) (a : WittMultiIndex (fun _ : LiftedVar ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : LiftedVar ι φ s => n) =>
    tupleSlotWeight n k τ v.1.1 * p ^ v.1.2) a

def homogenizeToWeight (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) : CoordPolynomial K (fun _ : LiftedVar ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (homogenizingCoord n hn) (N - tupleWeight p n k τ a)) (F.coeff a)

def homogenizeToDegree (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) : CoordPolynomial K (fun _ : LiftedVar ι φ s => n) :=
  homogenizeToWeight p K n k hn τ (p ^ (n - 1) * E) F

def homogenizingTail (n : ℕ) : WittVector p (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(homogVar, j), h.2⟩ else 0

def truncatedInversePower (n m : ℕ) : WittVector p (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    homogenizingTail (ι := ι) (φ := φ) (s := s) p K n ^ i

def weightedHomogenization (n k : ℕ) (τ : ι → ℝ) :
    CoordPolynomial K (fun _ : ι => n) →ₐ[K] CoordPolynomial K (fun _ : LiftedVar ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    wittVariables p (fun _ : LiftedVar ι φ s => n) K (Sum.inl l) *
      truncatedInversePower p K n (scaledWeight n k τ l))

def roundedStageDegree (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(scaleFactor2 n k : ℝ) * γ j⌉₊ + n * k

def relationFamily (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)

def liftPowers (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def extendedRelationFamily (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    CoordinateFamily p (LiftedEqIdx κ φ s) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : LiftedVar ι φ s => n) :=
  fun i => aeval (wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p))
    (loweredSystem n k τ ρ u i)

def auxiliaryLiftPowers (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : LiftedVar ι φ s => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (factorVar s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def tupleWeightAtMost (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :=
  restrictSupport K {a | tupleWeight p n k τ a ≤ N}

def tupleWeightExact (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (CoordPolynomial K (fun _ : LiftedVar ι φ s => n)) :=
  restrictSupport K {a | tupleWeight p n k τ a = N}

open Classical in
def dehomogenize (n : ℕ) (hn : 0 < n) :
    CoordPolynomial K (fun _ : LiftedVar ι φ s => n) →ₐ[K] CoordPolynomial K (fun _ : LiftedVar ι φ s => n) :=
  aeval fun v => if v = homogenizingCoord n hn then 1 else X v

def auxiliaryWeight : LiftedVar ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def homogenizingPower (n : ℕ) (hn : 0 < n) : CoordPolynomial K (fun _ : LiftedVar ι φ s => n) :=
  X (homogenizingCoord n hn) ^ p ^ (n - 1)

def specializedVariables (n : ℕ) : CoordinateFamily p (LiftedVar ι φ s) (CoordPolynomial K (fun _ : LiftedVar ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + homogenizingTail p K n
  | l => wittVariables p (fun _ : LiftedVar ι φ s => n) K l

end

def extendedDegreeBound (n k : ℕ) : ℕ := 3 * scaleFactor2 n k * k ^ 3

end ArithBounds.WeightedHomogenization
