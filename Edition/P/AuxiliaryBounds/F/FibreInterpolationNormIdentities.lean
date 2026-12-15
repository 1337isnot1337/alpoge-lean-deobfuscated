/- Reading edition
Computes squared norms of fibre interpolations after adding weighted indicator profiles,
using admissibility of weighted sums and vanishing products of disjointly supported
profiles to express the result as an integral.
-/

module
public import P.AuxiliaryBounds.F.FibreInterpolationOfIndicatorShift
public import P.ZeroEstimates.F.FibreNormSquaredIntegrandProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem fibre_interp_norm_sq_indicator {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, SlotIndex B γ (y v)) (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => (ω v • ImportedGap.ratio_scalar_descends B γ v ⊞₂ β v • ImportedGap.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limitDensity N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + norm2 (fibreInterp p N y s) ^ 2 := by
  rw [PerturbedInterpolationNorm.fibre_interp_shift_indicator B hγ hI N ω β hy s]
  have hV : Filtration2.IsOpposite (V B γ) (V' B γ) := opposite_V B hγ
  set Y := fibreInterp p N y s with hYDef
  set u := limitSlopeMap N ω s
  set δ := limitDensity N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨hFamily, hFamilyMem2, hValuationAux, hFamilyAux⟩ := PerturbedInterpolationNorm.fibreInterp_gram_eq_zero B hγ hy s u
  obtain ⟨t, ht⟩ := PerturbedInterpolationNorm.exists_ne_projective_point hγ u
  obtain ⟨family, hFamilyMem, -, -⟩ := PerturbedInterpolationNorm.fibreInterp_gram_eq_zero B hγ hy s t
  have hEvalZero : pairing2 Y (coordinateSetoid B γ u) = 0 := PerturbedInterpolationNorm.gram_coordinate_eq_zero B hγ ht hFamily hFamilyMem2 family hFamilyMem
  obtain ⟨hGramZero, hGramHalf⟩ := PerturbedInterpolationNorm.gram_coordinate_vertical_eq_zero B hγ u
  have hOrthogonal : MetricCone.Orthogonal2 (V B γ) (V' B γ) (δ • coordinateSetoid B γ u ⊞₂ Y) :=
    PerturbedInterpolationNorm.orthogonal_boxAdd_of_opposite hV (PerturbedInterpolationNorm.orthogonal_smul_left (orthogonal_plane_pair B hγ hγ u).1 _) (orthogonal_fibre_interp N s hV fun v hWitness => SlotIndex.orthogonal_plane_pair hγ (hy v hWitness))
  have hWV : pairing2 (δ • coordinateSetoid B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := inner_box_left_of_compatible (V B γ) (δ • coordinateSetoid B γ u) Y
    have h2 := inner_box_left_of_compatible (V' B γ) (δ • coordinateSetoid B γ u) Y
    rw [inner_comm (V B γ) (δ • coordinateSetoid B γ u), inner_comm (V B γ) Y, inner_comm (V B γ) (_ ⊞₂ _), inner_smul_left2, hGramZero, hValuationAux] at h1
    rw [inner_comm (V' B γ) (δ • coordinateSetoid B γ u), inner_comm (V' B γ) Y, inner_comm (V' B γ) (_ ⊞₂ _), inner_smul_left2, hGramHalf, hFamilyAux] at h2
    unfold MetricCone.Orthogonal2 at hOrthogonal
    linarith
  have hZeroNeInfty2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hNormSqV : norm2 (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(plane_pair_eq_projective_sums B hγ hZeroNeInfty2).1, normOf_box_sq, ← inner_self, ← inner_self, gram_point_point B hγ hγ, gram_point_point B hγ hγ,
      gram_point_point B hγ hγ, if_pos rfl, if_pos rfl, if_neg hZeroNeInfty2]
    ring
  have hNormSqCoord : norm2 (coordinateSetoid B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => norm2 x ^ 2) (midpoint_box_half_plane B hγ u).1
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, hGramZero, ← inner_self (ImportedGap.ratio_scalar_descends B γ u), gram_point_point B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, hNormSqV] at h
    push_cast at h
    linarith
  rw [normOf_box_sq, normOf_box_sq, normOf_smul, normOf_smul, inner_smul_right2, hWV, inner_smul_left2, inner_comm (coordinateSetoid B γ u) Y, hEvalZero,
    mul_pow, mul_pow, hNormSqV, hNormSqCoord, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem admissible_sum {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, isAdmissibleWeight p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    isAdmissibleWeight p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact isAdmissibleWeight.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem disjoint_profile_mul_sum_eq_zero {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem vertical_zero : V B 0 = 0 := by
  have hZeroNeInfty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : isAdmissibleWeight p (0 : ℝ → ℝ≥0) := isAdmissibleWeight.const 0
  rw [(plane_pair_eq_projective_sums B h0 hZeroNeInfty).1]
  have hz : ∀ t, B.F 0 (projectiveVector t) = 0 := fun t => F_eq_zero_of_zero_on_interval B h0 (projective_vector_ne_zero t) (fun _ _ => rfl)
  show B.F 0 (projectiveVector _) ⊞₂ B.F 0 (projectiveVector _) = 0
  rw [hz, hz, box_zero]

theorem fibre_density_zero_profiles (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    normSqIntegrand N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [normSqIntegrand, limitDensity_zero]

theorem fibre_interp_norm_sq_disjoint_sum {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, normSqIntegrand N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        norm2 (fibreInterp p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (ratio_scalar_descends B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (projectiveVector v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : isAdmissibleWeight p (0 : ℝ → ℝ≥0) := isAdmissibleWeight.const 0
      rw [F_eq_zero_of_zero_on_interval B h0 (projective_vector_ne_zero v) (fun _ _ => rfl), vertical_zero, box_zero, box_comm,
        box_zero]
    rw [projective_op_congr N s e]
    simp only [fibre_density_zero_profiles, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hAdmissibleA : ∀ v, isAdmissibleWeight p (∑ j ∈ S, a v j • γ j) := fun v => admissible_sum γ hγ (a v) S
    have hAdmissibleB : ∀ v, isAdmissibleWeight p (∑ j ∈ S, b v j • γ j) := fun v => admissible_sum γ hγ (b v) S
    have e1 : fibreInterp p N (fun v => (ratio_scalar_descends B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        fibreInterp p N (fun v => (a v i • ratio_scalar_descends B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((ratio_scalar_descends B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      projective_op_congr N s fun v hWitness => splitPowerCoordinates B (hγ i) (hγ i) (hAdmissibleA v) (hAdmissibleB v) _ _ (hy v hWitness) v
    have hy' : ∀ v ∈ N, SlotIndex B (γ i) ((ratio_scalar_descends B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v hWitness => orth_add_line_V_of_disjoint B (hγ i) (hAdmissibleA v) (hAdmissibleB v) (disjoint_profile_mul_sum_eq_zero γ hdisj (a v) hi)
        (disjoint_profile_mul_sum_eq_zero γ hdisj (b v) hi) (hy v hWitness) v
    have h2 := fibre_interp_norm_sq_indicator B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have hIntegralEq : ∫ μ, normSqIntegrand N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (limitDensity N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, normSqIntegrand N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((integrable_mul_comp (hγ i) (hγ i) B.measure_compl_support_eq_zero).const_mul _)
        (integrable_norm_sq_integrand B N hAdmissibleA hAdmissibleB)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        norm_sq_integrand_add_disjoint N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => disjoint_profile_mul_sum_eq_zero γ hdisj (a v) hi μ) (fun v μ => disjoint_profile_mul_sum_eq_zero γ hdisj (b v) hi μ) μ)
    rw [hIntegralEq]
    ring

end ZeroEstimates.Cone.PerturbedInterpolationNorm
