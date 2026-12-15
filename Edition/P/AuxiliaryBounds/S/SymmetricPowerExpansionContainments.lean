/- Reading edition
Shows symmetric power matrices respect inverses, expansion matrices are invertible, and
tensor powers of submodules lying under shifted steps are contained in vertex and joint
block subspaces.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.F.FrobeniusScoreUnderIntegerMatrixMap
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.G.GradedFamilySaturationByLinearProducts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace IntegralControl
open ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem sym_pow_matrix_mul_inv (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    LocalModels.symPowMatrix g e * LocalModels.symPowMatrix g⁻¹ e = 1 := by
  rw [← LocalModels.symPowMatrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), LocalModels.symPowMatrix_one]

theorem expansion_matrix_det_ne_zero (E : h.ExpansionData k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem pow_sub_le_vertex_sym_pow (E : h.ExpansionData k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : SubmoduleModel.Sub.pow (Fin e) U ≤ vertexSymPowSub E v a e := by
  rw [← SubmoduleModel.Sub.map_pow_of_mul_eq_one (sym_pow_matrix_mul_inv (E.g v) (expansion_matrix_det_ne_zero E v) e) U]
  refine SubmoduleModel.Sub.map_mono2 _ ?_
  rw [← LocalModels.LinearProducts.productSub_const]
  exact LocalModels.sigmaTensor_mono hU

theorem pow_le_joint_block_sum (E : h.ExpansionData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.StepSandwich E s W) (n : ℤ) :
    SubmoduleModel.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum
        (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [SubmoduleModel.Sub.pow_sum_eq_block_sum]
  refine SubmoduleModel.Sub.prod_mono2 (le_iInf fun v => pow_sub_le_vertex_sym_pow E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← LocalModels.LinearProducts.productSub_const]
    refine LocalModels.sigmaTensor_mono fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end IntegralControl
end ZeroEstimates.Field
