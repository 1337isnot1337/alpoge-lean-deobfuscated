/- Reading edition
Defines dimension preserving realizations, section families with evaluation constraints,
relative size and slope quantities, and matrices for polynomial division and arithmetic
progression evaluation.
-/

module
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure DimensionRealization (M : FiniteRankModel.{0} 𝔽) (T : Closed2) where
  placeImage : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.isIntegralSaturated (placeImage S) ∧ T.growthRate (placeImage S) = FiniteRankModel.size2 S
  bot : ∀ {ι : Type} [Fintype ι], placeImage (⊥ : M.Sub ι) = ⊥
  blockSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S.blockSum S' : M.Sub (ι ⊕ κ)) = (placeImage S).blockSum (placeImage S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S ⊓ S'.comap2 (intMatrixCast 𝔽 t)) = placeImage S ⊓ (placeImage S').comap2 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (placeImage S).map t ≤ placeImage (S.map (intMatrixCast 𝔽 t))

structure GradedSectionData (M : FiniteRankModel.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  dimLe : ∀ N : ℕ, FiniteRankModel.size2 (S N) ≤ N * rk
  dim_lower_bound : ∀ N : ℕ, N * rk - dg ≤ FiniteRankModel.size2 (S N)
  hDimStep : ∀ N : ℕ, FiniteRankModel.size2 (S (N + 1)) - FiniteRankModel.size2 (S N) ≤ rk
  inf_step_eq : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).comap2 (intMatrixCast 𝔽 (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) (-u) N))
  mapLeFiber : ∀ (N : ℕ) (u : ℤ), (S N).map (intMatrixCast 𝔽 (evalRow ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  dim_eval_eq_growthRate : ∀ u : ℤ, FiniteRankModel.size2 (fib u) = rk

variable {M : FiniteRankModel.{0} 𝔽} {T : Closed2}

def cut2 (b : DimensionRealization M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.scale2 (-E) (b.placeImage S)

def relativeSectionSize (b : DimensionRealization M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (cut2 b n E S) (cut2 b T.o E S)).toReal

def lam (b : DimensionRealization M T) (n : T.Sub Unit) (E : ℝ) (G : GradedSectionData M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((cut2 b n E (G.S N)).map (evalRow ((u, 1) : ℤ × ℤ) N)) (T.scale2 t n)).toReal

def tau2 (b : DimensionRealization M T) (n : T.Sub Unit) (E : ℝ) (G : GradedSectionData M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def progressionRootPolynomial (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def remainderMatrix (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def quotientMatrix (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def coeffInclusionMatrix (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def progressionEvalMatrix (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def interpolationDenominator (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end ZeroEstimates.Field.SlopeEstimates
