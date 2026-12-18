/- Reading edition
Data2 records a matrix, filtration and radius for each branch. Intersect the transformed
coefficient spaces to obtain sections. Span their monomial shifts and pull back by
multiplication by the product of the first-row forms raised to twice their radii.
-/

module

public import P.Auxiliary.S.SaturatedFiltrationsAndJetPairings

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure Data2 (M : FiniteRankModel.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, IsIntegerStep (z v) (R v)

namespace Data2
variable {k : ℕ} (D : Data2 M k)
def totalRadius : ℕ := ∑ v, D.R v
def formValue (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def IsAdapted (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.formValue v p ≠ 0
def sectionSpace (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (productSub fun j : Fin e => (D.z v).step (D.R v - j)).map (symPowMatrix (D.g v) e)
def shiftSpan (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.sectionSpace e).map
    (multMatrix (X ^ (i : ℕ)) e e')
def denominatorPolynomial : K[X] := ∏ v, linearForm (D.g v) 0 ^ (2 * D.R v)
def saturatedFamilyAt (e : ℕ) : GradedSubspaceFamily M := fun e' =>
  (D.shiftSpan (min e (2 * D.totalRadius + 1)) (e' + 2 * D.totalRadius)).comap2 (multMatrix D.denominatorPolynomial e'
      (e' + 2 * D.totalRadius))
def sectionLengthIncrement (e : ℕ) : ℝ := FiniteRankModel.relativeDimension (D.sectionSpace e) - FiniteRankModel.relativeDimension (D.sectionSpace (e - 1))
def stepIndex (a : ℝ) : ℕ := ((D.totalRadius : ℤ) - ⌈a⌉ + 1).toNat

def familyScore (𝔟 : SaturatedFamily M) : ℝ := ∑ v, 𝔟.truncatedLocalPairing (D.g v) (D.z v) (D.R v) - 𝔟.degree4
def filtrationScore (c : SaturatedFiltration M) : ℝ := ∑ v, c.truncatedLocalPairing (D.g v) (D.z v) (D.R v) - c.degree4
end Data2
end LocalModels
end AuxiliaryTheory
