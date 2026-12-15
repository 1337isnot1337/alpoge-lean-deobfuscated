/- Reading edition
Proves that Witt relation combinations transfer along model morphisms with compatible
coordinates, picking up explicit powers of the scaling units and Jacobian factors.
-/

module
public import P.AbelianHeights.B.BoxCoordinateDeterminantFunctional
public import P.AbelianHeights.C.ChartNormBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

public theorem wittMorphismTransfer_holds : wittMorphismTransfer := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' hDeltaSpec hcol hc hη hEtaPrime hCompat l f e
  obtain ⟨δ, colData, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.onBase2.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.dualNumberDatum.injective p
  set W := algebraMap 𝒮.Base M.Red2 (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.Red2 := fun i => algebraMap 𝒮.Base M.Red2 (𝒮.frame f i) with hx
  set w := φ.onBase2 (M.dualNumberDatum.base W) ^ p with hw
  have hDeltaEq : ∀ b, w * δ' b = φ.onBase2 ((M.polynomialJacobianCoords f).correctedDelta p M.dualNumberDatum.base δ b) +
      ∑ i, δ' (x i) * φ.onBase2 ((M.polynomialJacobianCoords f).partialFrobenius p M.dualNumberDatum.base i b) := fun b => by
    simpa using (jacobian_delta_correction p M.Red2 T 𝒮.Coord x W (M.polynomialJacobianCoords f) M.dualNumberDatum.base δ hδ).2.2.2.2 T'
      φ.onBase2 1 δ' hEtaPrime b
  have hT := frameTwistDecomposition p 𝒮.dim 𝒮.order 𝒮.depth10 𝒮.GaussianRayAgreement M.Red2 M.Lift T M.Total M'.Red2 M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.dualNumberDatum M'.dualNumberDatum φ (fun i => i.elim (M.dualNumberDatum.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.polynomialJacobianCoords f).correctedDelta p M.dualNumberDatum.base δ) ((M.polynomialJacobianCoords f).partialFrobenius p M.dualNumberDatum.base))
    (fun i => i.elim (colData f) (ϖ f)) 1 δ' hDeltaSpec (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) hCompat (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, hDeltaEq b])
  choose z hz using hT
  have key : ∀ a, augmentedFormDet M' l (φ.push (colData f a)) + ∑ i, δ' (x i) * augmentedFormDet M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * augmentedFormDet M' l (hDeltaSpec c) := by
    intro a
    have h := congrArg (boxCoordLinear M' l) (hz a)
    simp only [map_add, map_sum, map_smul, boxCoordLinear_apply, boxCoord_derivVector_eq_zero, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have hBaseW : M.dualNumberDatum.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.hBaseCoord _
  have hMatrixSum : ∀ c, ∑ a, φ.matrix c a * φ.onBase2 (M.dualNumberDatum.base (η e a)) = s * M'.dualNumberDatum.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.onBase2 (P₀ l f e) + ∑ i, φ.onBase2 (P l f e i) * δ' (x i)
      = ∑ a, C * φ.onBase2 (M.dualNumberDatum.base (η e a)) ^ p *
          (augmentedFormDet M' l (φ.push (colData f a)) + ∑ i, δ' (x i) * augmentedFormDet M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, frameCombination, map_sum, map_mul, map_pow, map_boxCoord_of_compatible M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.onBase2 (M.dualNumberDatum.base (η e a))) ^ p * augmentedFormDet M' l (hDeltaSpec c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hMatrixSum, mul_pow, frameCombination, Finset.mul_sum, hw, hBaseW]
        exact Finset.sum_congr rfl fun _ _ => by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
