/- Reading edition
Defines locally integral vector sets, archimedean sizes and successive minima bases over a
number field, and states finiteness, existence, monotonicity, height and logarithmic sum
properties with implications between them.
-/

import P.NumberFields.I.IntegralScalingFromIdealPlaceBounds
import P.Arithmetic.T.TangentChartsAndHeightReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.One (lead)
open ArithmeticCore.NumberFields (fieldConstant2 IntegralScalingEstimates)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def integralLattice2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def archimedeanSize (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def isAdmissibleLocalData (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def isSuccessiveMinimaBasis (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ integralLattice2 V Φ ∧ ∀ a ∈ integralLattice2 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      archimedeanSize V (fun i => C i k) ≤ archimedeanSize V a
end Defs

def LocalLatticeDenominatorBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ integralLattice2 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def boundedSizeFinitenessStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S →
  ∀ R : ℝ, {a | a ∈ integralLattice2 V Φ ∧ archimedeanSize V a ≤ R}.Finite

def existsMinimaBasisStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∃ C, isSuccessiveMinimaBasis V Φ C

def archimedeanSizePropertiesStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ archimedeanSize V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < archimedeanSize V a)

def minimaMonotoneStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), isSuccessiveMinimaBasis V Φ C →
  Monotone fun k => archimedeanSize V (fun i => C i k)

def minimaHeightBoundStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∀ C, isSuccessiveMinimaBasis V Φ C → ∀ k,
  archimedeanSize V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * fieldConstant2 F)

def minimaLogSumBoundStatement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), isAdmissibleLocalData V Φ S → ∀ C, isSuccessiveMinimaBasis V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (archimedeanSize V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def integralityImpliesFiniteness : Prop := LocalLatticeDenominatorBound → boundedSizeFinitenessStatement
def finitenessImpliesMinimaBasis : Prop := boundedSizeFinitenessStatement → existsMinimaBasisStatement
def scalingImpliesMinimaHeightBound : Prop := IntegralScalingEstimates → minimaHeightBoundStatement

end ArithmeticCore.FixedDegree2
