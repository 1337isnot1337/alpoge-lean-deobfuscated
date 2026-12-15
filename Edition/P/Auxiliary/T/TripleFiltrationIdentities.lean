/- Reading edition
Identifies the triple operation with evaluation at infinity, establishes equivariance and
translation identities, and computes its squared norm on orthogonal pairwise sums.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.Auxiliary.T.ThreePointNormAndFourVertexInequality

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem triple_eq_eval_infty (x y z : M.F) : degree_blockSum_ge p x y z = perfectFieldFiltration p (zeroOneInfinity K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (zeroOneInfinity K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, zeroOneInfinity]
  rw [degree_blockSum_ge, perfectFieldFiltration, nodes]
  refine supportFiberLimit_congr p _ _ _ _ fun v hVMemNodes => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hVMemNodes)
  rw [standardThreePoints_injective.extend_apply]
  fin_cases i <;> simp [zeroOneInfinity]

theorem norm_eval_eq_norm_triple (hM : M.mass2 = 1) (x y z : M.F) (s : OnePoint K) :
    MetricCone.norm2 (perfectFieldFiltration p (zeroOneInfinity K) ![x, y, z] s) = MetricCone.norm2 (degree_blockSum_ge p x y z) := by
  rw [triple_eq_eval_infty, norm_charPGlued_const hM p standardThreePoints_injective _ s]

theorem smul_triple_eq (W : EquivariantModel K) (g : finiteRenamingGroup) (x y z : W.M.F) : g • degree_blockSum_ge p x y z = degree_blockSum_ge p (g • x) (g • y) (g • z) := by
  rw [triple_eq_eval_infty, triple_eq_eval_infty, smul_charPGlued p W g standardThreePoints_injective]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem triple_zero : degree_blockSum_ge p (0 : M.F) 0 0 = 0 := by
  simp only [degree_blockSum_ge, ite_self, supportFiberLimit_zero]

theorem triple_add_common_direction {n n' x y z : M.F} (hn : Filtration2.IsOpposite n n') (hx : Filtration2.CancelsOnSteps n n' x) (hy : Filtration2.CancelsOnSteps n n' y)
    (hz : Filtration2.CancelsOnSteps n n' z) (a b c : ℝ≥0) :
    degree_blockSum_ge p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = degree_blockSum_ge p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := support_fiber_add_smul p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [degree_blockSum_ge, degree_blockSum_ge]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem triple_pair_sums_eq_double {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Filtration2.IsOpposite x₁ y₁) (o₂ : Filtration2.IsOpposite x₂ y₂) (hOppThird : Filtration2.IsOpposite x₃ y₃)
    (hCancelSecondFirst : Filtration2.CancelsOnSteps x₂ y₂ x₁) (hCancelThirdFirst : Filtration2.CancelsOnSteps x₃ y₃ x₁) (hCancelThirdSecond : Filtration2.CancelsOnSteps x₃ y₃ x₂) :
    degree_blockSum_ge p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, Filtration2.IsOpposite n n' → Filtration2.CancelsOnSteps n n' 0 := fun h => h.compatible_iff_params_ok.2 (compatible_zero _ _)
  have e₁ := triple_add_common_direction p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triple_add_common_direction p o₂ hCancelSecondFirst (zero o₂) hCancelSecondFirst 0 1 1
  have e₃ := triple_add_common_direction p hOppThird hCancelThirdFirst hCancelThirdSecond (hOppThird.compatible_box hCancelThirdFirst hCancelThirdSecond) 1 1 0
  simp only [one_smul, MetricCone.zero_smul2, box_zero, zero_box, triple_zero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem norm_triple_pair_sums_sq {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : Filtration2.IsOpposite x₁ y₁) (o₂ : Filtration2.IsOpposite x₂ y₂) (hOppThird : Filtration2.IsOpposite x₃ y₃)
    (hCancelSecondFirst : Filtration2.CancelsOnSteps x₂ y₂ x₁) (hCancelThirdFirst : Filtration2.CancelsOnSteps x₃ y₃ x₁) (hCancelThirdSecond : Filtration2.CancelsOnSteps x₃ y₃ x₂)
    (i₁₂ : MetricCone.pairing2 x₁ x₂ = 0) (hGramThirdFirst : MetricCone.pairing2 x₃ x₁ = 0) (hGramThirdSecond : MetricCone.pairing2 x₃ x₂ = 0) :
    MetricCone.norm2 (degree_blockSum_ge p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (MetricCone.norm2 x₁ ^ 2 + MetricCone.norm2 x₂ ^ 2 + MetricCone.norm2 x₃ ^ 2) := by
  rw [triple_pair_sums_eq_double p o₁ o₂ hOppThird hCancelSecondFirst hCancelThirdFirst hCancelThirdSecond, ← smul_box, ← smul_box, normOf_smul, mul_pow, normOf_box_sq, normOf_box_sq,
    MetricCone.inner_comm _ x₃, hOppThird.inner_box_of_compatible hCancelThirdFirst hCancelThirdSecond, i₁₂, hGramThirdFirst, hGramThirdSecond]
  push_cast
  ring

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TripleFiltration
