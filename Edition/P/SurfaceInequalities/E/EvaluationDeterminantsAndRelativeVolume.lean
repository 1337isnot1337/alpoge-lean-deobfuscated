/- Reading edition
Defines a supremum of weighted evaluation determinants at selected places and formulates
auxiliary and volume estimates relative to a lower bound from weight one.
-/

import P.SurfaceInequalities.C.CoreBoundStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def EnumeratesPlacesWithValues (Q : Place5 k K) : Prop := Q.OrderAtLeast3 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def evaluationDetSup (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → Place5 k K // ∀ j, EnumeratesPlacesWithValues X b N (Q j)}, weightedEvaluationDet v X b w f Q.1

end

def HodgeIndexProperty {K : Type} [Field K] [Algebra Qbar K] (X : Frame Qbar K) {s : ℕ} (b : Fin s → Qbar) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset Qbar), LinearIndependent Qbar f ∧ Submodule.span Qbar (.range f) = X.R 1 0 ∧
  ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, IsInBaseField E a) →
    finrank ℚ E * V ≤ T.total_layout_size_le fun v => -Real.log (evaluationDetSup v X b N 1 f)

def RelativeAuxiliaryFrameExistence : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
    ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      HasArithmeticBounds C g n₀ n₁ N₀ X b e A₀ ∧ HodgeIndexProperty X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → Qbar), IsRegularLocalData p b u → ∀ ε > 0,
        Auxiliary5 g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def RelativeVolumeBound : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
    (C : GaloisEquivariantPlaneModel F K n), finrank ℚ F ≤ d → genus2 Qbar K = g → ∃ (Y : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ),
      SectionPairData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ HodgeIndexProperty Y b g ((N₀ + 1) ^ 2) V ∧ ForallNumberField fun E _ _ _ =>
        ∀ (X : Frame Qbar K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          IsInBaseField F ≤ IsInBaseField E → C.IsDefinedOver F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, ExistsAdaptedRationalGenerators C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent Qbar f → Submodule.span Qbar (.range f) = X.R m 0 → AdmissibleLocalBasisMatrices C X m f γ γ' →
            determinantNorm γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2 + ε) * logAbsDiscriminant2 F) / finrank ℚ F + ε * C.H) + A)

end ArithmeticCore.BogomolovMiyaokaYauTheory
