/- Reading edition
Computes block columns of a matrix product and shows the symmetric coordinate matrix has
zero derivative when the point map does, deducing vanishing of the tangent evaluation of
the logarithmic derivative.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma mul_fromRows_zero_one {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma sym_deriv_eq_zero_of_fderiv_zero {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → Point3 g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    hNoPrimeFactor ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : archimedeanSum g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [hNoPrimeFactor, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [hNoPrimeFactor, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem local_matrix_bound_holds : FlagDerivativeVanishingFromInputs := by
  intro hU g d _ matrixFun σ w z hgm hσ hB hAnalytic hz
  set G := matrixFun w with hG
  set S := sym (σ w) with hS
  set derivMatrix := hNoPrimeFactor ℂ matrixFun w z with hDLeG
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have hSymm : matrixAnalyticOn ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : archimedeanSum g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have hBlock22 : matrixAnalyticOn ℂ (fun y => (matrixFun y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have hUApplied := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ hSymm hBlock22).2 w rfl z
  have hBlockRel : derivMatrix.toBlocks₁₂ = S * derivMatrix.toBlocks₂₂ := by
    have hBlocks12 : hNoPrimeFactor ℂ (fun y => (matrixFun y).toBlocks₁₂) w z =
        hNoPrimeFactor ℂ (fun y => sym (σ y) * (matrixFun y).toBlocks₂₂) w z := by
      ext i j
      simp only [hNoPrimeFactor, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [hUApplied, sym_deriv_eq_zero_of_fderiv_zero hσ hz, Matrix.zero_mul, zero_add] at hBlocks12
    have h12 : derivMatrix.toBlocks₁₂ = hNoPrimeFactor ℂ (fun y => (matrixFun y).toBlocks₁₂) w z := by ext i j; rfl
    have hBlocks22 : derivMatrix.toBlocks₂₂ = hNoPrimeFactor ℂ (fun y => (matrixFun y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, hBlocks22, hBlocks12]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 hAnalytic
  have hcol : G⁻¹ * fromRows S (1 : CoordinateFamily g) * G.toBlocks₂₂ = fromRows (0 : CoordinateFamily g) (1 : CoordinateFamily g) := by
    have hFromRows : fromRows S (1 : CoordinateFamily g) * G.toBlocks₂₂ = G * fromRows (0 : CoordinateFamily g) (1 : CoordinateFamily g) := by
      rw [mul_fromRows_zero_one, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, hFromRows, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) * G⁻¹ * fromRows S (1 : CoordinateFamily g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) * G⁻¹ * fromRows S (1 : CoordinateFamily g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have hEvZero : ev S (derivMatrix * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      mul_fromRows_zero_one, fromCols_mul_fromRows, hBlockRel]
    simp
  calc ev S (derivMatrix * G⁻¹) = ev S (derivMatrix * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) * G⁻¹ * fromRows S (1 : CoordinateFamily g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hEvZero, Matrix.zero_mul]

end Siegel2.AnalyticUniformization
