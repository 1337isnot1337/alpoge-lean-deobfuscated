/- Reading edition
Defines locally monomial boundary ideals and orders invariants by increasing rank,
decreasing value, and lexicographic position lists, then states smooth pullback and
reindexing conditions.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

def isLocallyMonomial {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure MonomialInput (T : ResolutionProblem.{u}) : Prop where
  valid : T.Valid3
  monomial : isLocallyMonomial T.boundary T.ideal

def sortedPositions {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sorted_positions_def {n : ℕ} (J : Finset (Fin n)) :
    sortedPositions J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sorted_positions_iff {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ sortedPositions J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [sortedPositions, List.mem_map, Finset.mem_sort]

structure Invariant3 (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def Invariant3.sortedPositions {n : ℕ} (K : Invariant3 n) : List ℕ :=
  _root_.SchemeGeometry.MonomialInvariant.sortedPositions K.positions

def Invariant3.LexLT {n n' : ℕ} (K : Invariant3 n) (K' : Invariant3 n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.sortedPositions K'.sortedPositions)))

def Invariant3.Le {n n' : ℕ} (K : Invariant3 n) (K' : Invariant3 n') : Prop :=
  K.LexLT K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.sortedPositions = K'.sortedPositions)

def Invariant3.extend2 {n : ℕ} (K : Invariant3 n) : Invariant3 (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def ofIdeal {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Invariant3 L.length where
  positions := selectedBoundaryIndices I m L
  rank := minBoundaryCardinality I m L
  value := maxGenericOrder I m L

@[simp] theorem invariant_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (ofIdeal I m L).positions = selectedBoundaryIndices I m L := rfl

@[simp] theorem invariant_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (ofIdeal I m L).rank = minBoundaryCardinality I m L := rfl

@[simp] theorem invariant_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (ofIdeal I m L).value = maxGenericOrder I m L := rfl

@[simp] theorem invariant_sorted_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (ofIdeal I m L).sortedPositions = sortedPositions (selectedBoundaryIndices I m L) := rfl

def smoothPullbackInvariantComparison : Prop :=
  ∀ (T : ResolutionProblem.{u}), MonomialInput T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      MonomialInput (T.pullbackAlong Y q h) →
      ((minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (ofIdeal T.ideal T.mult T.boundary).Le
            (ofIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((ofIdeal T.ideal T.mult T.boundary).rank =
              (ofIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (ofIdeal T.ideal T.mult T.boundary).value =
              (ofIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (ofIdeal T.ideal T.mult T.boundary).sortedPositions =
              (ofIdeal (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedPositions) →
          selectedBoundaryCenter (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (selectedBoundaryCenter T.ideal T.mult T.boundary).comap h) ∧
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap h = ⊤ →
          (ofIdeal T.ideal T.mult T.boundary).LexLT
              (ofIdeal (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def sortedPositionsLexReindexing : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (sortedPositions J) (sortedPositions J') ↔
        List.Lex (· < ·) (sortedPositions (J.image f)) (sortedPositions (J'.image f)))

end MonomialInvariant

end SchemeGeometry

end
