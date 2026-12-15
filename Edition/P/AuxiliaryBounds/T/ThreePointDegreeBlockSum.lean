/- Reading edition
Expresses the degree block sum via interpolation at 0, 1, ∞, proving norm invariance,
equivariance, additivity under opposite pairs, and a norm identity 4(‖x1‖² + ‖x2‖² +
‖x3‖²) for orthogonal inputs.
-/

module
public import P.AuxiliaryBounds.G.GenericFiberInterpolationProperties
public import P.Auxiliary.F.FourPointTripleNormInequality

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
export _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm (degree_blockSum_ge)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem blockSum_eq_interp_infty (x y z : M.F) : degree_blockSum_ge p x y z = projectiveInterp p (zeroOneInfinity K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (zeroOneInfinity K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [zeroOneInfinity, Fin.exists_fin_succ, eq_comm]
  unfold degree_blockSum_ge projectiveInterp
  convert (supportFiberLimit_congr p _ _ _ _ fun v hVMem => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hVMem
  have e := fun i => zeroOneInfinity_injective.extend_apply (f := zeroOneInfinity K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases hVMem with rfl | rfl | rfl
  · simpa [zeroOneInfinity] using e 0
  · simpa [zeroOneInfinity] using e 1
  · simpa [zeroOneInfinity] using e 2

theorem norm_interp_eq_blockSum (hM : M.mass2 = 1) (x y z : M.F) (s : OnePoint K) :
    MetricCone.norm2 (projectiveInterp p (zeroOneInfinity K) ![x, y, z] s) = MetricCone.norm2 (degree_blockSum_ge p x y z) := by
  rw [blockSum_eq_interp_infty]
  exact norm_projectiveInterp_const hM p zeroOneInfinity_injective _ s _

theorem smul_blockSum2 (W : EquivariantModel K) (g : finiteRenamingGroup) (x y z : W.M.F) : g • degree_blockSum_ge p x y z = degree_blockSum_ge p (g • x) (g • y) (g • z) := by
  rw [blockSum_eq_interp_infty, blockSum_eq_interp_infty, smul_projectiveInterp p W g zeroOneInfinity_injective]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem blockSum_zero : degree_blockSum_ge p (0 : M.F) 0 0 = 0 := by
  unfold degree_blockSum_ge
  simp only [ite_self]
  exact supportFiberLimit_zero p _ _

theorem blockSum_box_smul {n n' x y z : M.F} (hn : Filtration2.IsOpposite n n') (hx : Filtration2.CancelsOnSteps n n' x) (hy : Filtration2.CancelsOnSteps n n' y)
    (hz : Filtration2.CancelsOnSteps n n' z) (a b c : ℝ≥0) :
    degree_blockSum_ge p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = degree_blockSum_ge p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold degree_blockSum_ge
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have hThreePointSet := support_fiber_add_smul p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at hThreePointSet
  rw [← hThreePointSet]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem cancelsOnSteps_zero {n n' : M.F} (h : Filtration2.IsOpposite n n') : Filtration2.CancelsOnSteps n n' 0 := h.compatible_iff_params_ok.2 (compatible_zero n n')

theorem blockSum_pairwise_box {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Filtration2.IsOpposite x₁ y₁) (o₂ : Filtration2.IsOpposite x₂ y₂) (hThirdOpposite : Filtration2.IsOpposite x₃ y₃)
    (hCancelSecondFirst2 : Filtration2.CancelsOnSteps x₂ y₂ x₁) (hCancelThirdFirst : Filtration2.CancelsOnSteps x₃ y₃ x₁) (hCancelThirdSecond2 : Filtration2.CancelsOnSteps x₃ y₃ x₂) :
    degree_blockSum_ge p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : Filtration2.CancelsOnSteps x₃ y₃ (x₁ ⊞₂ x₂) :=
    hThirdOpposite.compatible_iff_params_ok.2 (Orthogonal2.box hThirdOpposite (hThirdOpposite.compatible_iff_params_ok.1 hCancelThirdFirst) (hThirdOpposite.compatible_iff_params_ok.1 hCancelThirdSecond2))
  have s₃ := blockSum_box_smul p hThirdOpposite hCancelThirdFirst hCancelThirdSecond2 k₃ 1 1 0
  have s₂ := blockSum_box_smul p o₂ hCancelSecondFirst2 (cancelsOnSteps_zero o₂) hCancelSecondFirst2 0 1 1
  have s₁ := blockSum_box_smul p o₁ (cancelsOnSteps_zero o₁) (cancelsOnSteps_zero o₁) (cancelsOnSteps_zero o₁) 1 0 1
  simp only [one_smul, MetricCone.zero_smul2, box_zero, zero_box, blockSum_zero, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem norm_sq_blockSum_pairwise {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Filtration2.IsOpposite x₁ y₁) (o₂ : Filtration2.IsOpposite x₂ y₂) (hThirdOpposite : Filtration2.IsOpposite x₃ y₃)
    (hCancelSecondFirst2 : Filtration2.CancelsOnSteps x₂ y₂ x₁) (hCancelThirdFirst : Filtration2.CancelsOnSteps x₃ y₃ x₁) (hCancelThirdSecond2 : Filtration2.CancelsOnSteps x₃ y₃ x₂)
    (i₁₂ : MetricCone.pairing2 x₁ x₂ = 0) (hOrthThirdFirst : MetricCone.pairing2 x₃ x₁ = 0) (hOrthThirdSecond : MetricCone.pairing2 x₃ x₂ = 0) :
    MetricCone.norm2 (degree_blockSum_ge p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (MetricCone.norm2 x₁ ^ 2 + MetricCone.norm2 x₂ ^ 2 + MetricCone.norm2 x₃ ^ 2) := by
  rw [blockSum_pairwise_box p o₁ o₂ hThirdOpposite hCancelSecondFirst2 hCancelThirdFirst hCancelThirdSecond2]
  have e : MetricCone.pairing2 x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [Orthogonal2.inner_box_of_compatible hThirdOpposite ((hThirdOpposite.compatible_iff_params_ok.1 hCancelThirdFirst).smul 2) ((hThirdOpposite.compatible_iff_params_ok.1 hCancelThirdSecond2).smul 2),
      inner_smul_right2, inner_smul_right2, hOrthThirdFirst, hOrthThirdSecond]
    simp
  rw [normOf_box_sq, normOf_box_sq, inner_comm _ ((2 : ℝ≥0) • x₃), inner_smul_left2 2 x₃, e, inner_smul_smul, i₁₂,
    normOf_smul, normOf_smul, normOf_smul]
  push_cast
  ring

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
