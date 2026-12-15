/- Reading edition
Studies subspaces cut out by expansion matrix data, showing they are generated, become
full at negative multiples, and that the generic fiber has integer steps and a height
given by summed scores.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.A.AdaptedSectionFiniteness
public import P.Auxiliary.M.MatrixSplittingsAndSubmoduleExactness
public import P.Auxiliary.I.IntegerStepFiltrationBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.G.GradedShiftSpanSaturation
public import P.Auxiliary.G.GradedProductCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem jointVertexSub_generated (E : h.ExpansionData k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.Generated (jointVertexSub E s n e) := by
  unfold jointVertexSub vertexSymPowSub
  exact LocalModels.Determinant2.generated_iInf fun v =>
    SubmoduleModel.Generated.map _ (LocalModels.FiltrationTheory2.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem jointVertexSub_neg_eq_top (E : h.ExpansionData k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, LocalModels.IsIntegerStep (E.z v) (m * s v)) (e : ℕ) : jointVertexSub E s (-(m : ℤ)) e = ⊤ := by
  simp only [jointVertexSub, vertexSymPowSub]
  refine iInf_eq_top.mpr fun v => ?_
  have hStepEqTop : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [hStepEqTop, LocalModels.sigmaTensor_top]
  apply SubmoduleModel.Sub.map_top_of_surjective2
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (LocalModels.det_symPowMatrix_ne_zero (E.det v) e)

def withIntegerRadii (E : h.ExpansionData k) (R : Fin k → ℕ) (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v)) : LocalModels.Data2 h.W.M k where
  g := E.g
  det := E.det
  pairwise_first_rows_independent := E.pairwise_first_rows_independent
  z := E.z
  R := R
  int := hR

theorem withIntegerRadii_genericFiber (E : h.ExpansionData k) (R : Fin k → ℕ) (hR : ∀ v, LocalModels.IsIntegerStep (E.z v) (R v))
    (h₀ : E.IsAdapted (0, 1)) : (withIntegerRadii E R hR).eval2 (0, 1) = E.eval2 (0, 1) := by
  have h₀' : (withIntegerRadii E R hR).IsAdapted (0, 1) := h₀
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀', ← LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀]
  have key := LocalModels.support_genericFiber_reindex_translate E.toData2 (withIntegerRadii E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [withIntegerRadii]⟩) (fun v => by simp [withIntegerRadii])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem genericFiber_isFiniteBasic (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) : h.isFiniteBasic (E.eval2 (0, 1)) := by
  exact AdaptedSectionFiniteness.finite_basic_data_fiber h E h₀

theorem genericFiber_isIntegerStep (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, LocalModels.IsIntegerStep (E.z v) (m * s v)) : LocalModels.IsIntegerStep (E.eval2 (0, 1)) (m * ∑ v, s v) := by
  have key := LocalModels.Data2.supportFiltration_eval_boundedBy (withIntegerRadii E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (withIntegerRadii E (fun v => m * s v) hm).IsAdapted (0, 1) := h₀
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted _ h₀', withIntegerRadii_genericFiber E _ hm h₀] at key
  have hScaledSum : (withIntegerRadii E (fun v => m * s v) hm).degree2 = m * ∑ v, s v := by
    simp [LocalModels.Data2.degree2, withIntegerRadii, Finset.mul_sum]
  rwa [hScaledSum] at key

theorem frobeniusFamilyScore_step_eq_zero_outside {y : h.W.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.normalizedDegreeScore (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.score_top]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.score_bot]

theorem height_eq_neg_sum_scores {y : h.W.M.F} (hy : h.isFiniteBasic y) {R : ℕ} (hR : LocalModels.IsIntegerStep y R) :
    h.negativeDegreeIntegral y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.normalizedDegreeScore (y.step i) := by
  show -∫ a, h.normalizedDegreeScore (y.step a) = _
  rw [hR.integral_eq_sum (fun S => h.normalizedDegreeScore S) h.score_bot h.score_top]

theorem dim_sub_unit_le_one (S : h.W.M.Sub Unit) : FiniteRankModel.size2 S ≤ 1 := by
  calc _ ≤ FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
    _ = 1 := by rw [FiniteRankModel.dim_top, h.W.mass]; simp

end ExpansionMatrix
end ZeroEstimates.Field
