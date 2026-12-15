/- Reading edition
Combines regularity of matrix determinants with the quotient rule to express the Jacobian
determinant of regular ratios using a regular numerator and denominator power 2n.
-/

import P.GeometricBounds.L.LocalInversesAndCutOutDomains

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.LeadingScaledAuto
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem regular_det {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.IsRegularFunction fun x => A x i j) :
    U.IsRegularFunction fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact regular_finset_sum fun s _ => regular_mul2 (regular_const _) (regular_prod fun i _ => hA _ _)

theorem det_eq_det_basis_matrix (A : ComplexVec n →L[ℂ] ComplexVec n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem hasFDerivAt_div_inv_sq_smul {u v : ComplexVec n → ℂ} {ξ : ComplexVec n} (hu : DifferentiableAt ℂ u ξ)
    (hWitness : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ hWitness.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem exists_regular_ratio_jacobian_numerator (pa : RegularCoordinateDerivatives) (hU : U.IsFiniteCover) (hf : ∀ i, U.IsRegularFunction (f i)) (hh : U.IsRegularFunction h) :
    ∃ K, U.IsRegularFunction K ∧ ∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, hESpec⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    regular_det fun i j => regular_sub (regular_mul2 hh (hD i j)) (regular_mul2 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => hasFDerivAt_div_inv_sq_smul (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, hESpec O σ hσ ξ hξ j]
  rw [det_eq_det_basis_matrix, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end ArithmeticCore.MilnorWood2.ChartCover2.LeadingScaledAuto
