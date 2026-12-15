/- Reading edition
Defines the residual filtration family obtained by adding an opposite of the invariant
base component, establishes its equivariance, orthogonality, norm-squared difference, and
nonpositive Gram pairings, and proves a projective star-norm comparison bound.
-/

module

public import P.PrimeCoordinates.I.InvariantLimitCancellationAndOrthogonality
public import P.PrimeCoordinates.C.ConjugationLimitExtensions
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ResidualDecomposition
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)
variable {a' : GroupAction2 (finitaryGL p) N} (c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a') (b' : N.F)

def Place2 (v : CoordSpace p) : N.F := c.toDimensionPreservingMap.toFiltration3 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem action_residual (hb' : ∀ g, a'.toFiltration3 g b' = b') (g : finitaryGL p) {v : CoordSpace p} (hWitness : v ≠ 0) :
    a'.toFiltration3 g (Place2 Φ c b' v) = Place2 Φ c b' (g.1 v) := by
  rw [Place2, action_box, hb', Place2, ← Φ.G_equivariant g v hWitness]
  exact congrArg (· ⊞₂ b') (c.toFiltration_equivariant g _).symm
theorem gram_residual_projective_eq (hb' : ∀ g, a'.toFiltration3 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    pairing2 (Place2 Φ c b' (projectiveVector s)) (Place2 Φ c b' (projectiveVector t)) = pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_finitaryGL_projective_pair h
  rw [← gram_action2 a' g (Place2 Φ c b' (e p 0)), action_residual Φ hb' g (e_ne_zero2 0), action_residual Φ hb' g (e_ne_zero2 1), hg₀, hg₁]

variable (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b')
include hc
theorem residual_box_base (v : CoordSpace p) : Place2 Φ c b' v ⊞₂ c.toDimensionPreservingMap.toFiltration3 Φ.b = c.toDimensionPreservingMap.toFiltration3 (Φ.H v) :=
  hc.of_equiv2.symm.box_opposite_cancel (hc.eval_pairing_cancels _).symm
theorem cancelsOnSteps_base_residual (v : CoordSpace p) : Filtration2.CancelsOnSteps (c.toDimensionPreservingMap.toFiltration3 Φ.b) b' (Place2 Φ c b' v) :=
  hc.of_equiv2.compatible_box (hc.eval_pairing_cancels _) hc.of_equiv2.compatible_right
theorem gram_map_residual (z : M.F) (v : CoordSpace p) :
    pairing2 (c.toDimensionPreservingMap.toFiltration3 z) (Place2 Φ c b' v) = pairing2 (c.toDimensionPreservingMap.toFiltration3 z) (c.toDimensionPreservingMap.toFiltration3 (Φ.H v)) - pairing2 z Φ.b := by
  have h₁ := hc.of_equiv2.symm.inner_box_left_of_compatible (hc.eval_pairing_cancels (Φ.H v)).symm (hc.eval_pairing_cancels z).symm
  rw [hc.of_equiv2.inner_opposite_eq_neg (hc.eval_pairing_cancels z), hc.inner_eq_integral_mul] at h₁
  exact h₁
theorem gram_residual_base_eq_zero {v : CoordSpace p} (hWitness : v ≠ 0) : pairing2 (Place2 Φ c b' v) (c.toDimensionPreservingMap.toFiltration3 Φ.b) = 0 := by
  rw [inner_comm, gram_map_residual Φ hc, inner_comm, inner_self]
  exact sub_eq_zero.2 ((hc.inner_eq_integral_mul _).trans (gram_H_base_eq_norm_sq Φ hWitness))
theorem normFromZero_sq_residual {v : CoordSpace p} (hWitness : v ≠ 0) : norm2 (Place2 Φ c b' v) ^ 2 = norm2 Φ.H₀ ^ 2 - norm2 Φ.b ^ 2 := by
  have h₁ := normOf_box_sq (Place2 Φ c b' v) (c.toDimensionPreservingMap.toFiltration3 Φ.b)
  rw [residual_box_base Φ hc, gram_residual_base_eq_zero Φ hc hWitness, norm_toFiltration, norm_toFiltration, norm_H_eq Φ hWitness] at h₁
  linarith
theorem firstMoment_residual_e_zero : (Place2 Φ c b' (e p 0)).mean2 = 0 := by
  have h₁ := Filtration2.degree_box (Place2 Φ c b' (e p 0)) (c.toDimensionPreservingMap.toFiltration3 Φ.b)
  rw [residual_box_base Φ hc, firstMoment_toFiltration, firstMoment_toFiltration, firstMoment_base_eq_H_zero] at h₁
  linarith
theorem gram_residual_eventually_fixed_nonpos (hb' : ∀ g, a'.toFiltration3 g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.toFiltration3 (swapCoords p 0 n) ξ = ξ) :
    pairing2 (Place2 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, hEmbeddingSpec⟩ := Φ.pairwise_H_basis.subsequence_symmetric_same_limit (addRightEmbedding m)
  have hc' : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap (vertexProduct ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [hEmbeddingSpec]
  have bound := fun n => (ex.centered_filtration_sum_norm_sq_le hc' n).trans_eq (mul_comm _ _)
  refine inner_lower_bound_nonpos_of_growth (ξ := ξ) bound fun i => ?_
  rw [← gram_action2 a' (swapCoords p 0 (i + m)), hm _ (Nat.le_add_left m i), action_residual Φ hb' _ (e_ne_zero2 0), swapCoords_e,
    Equiv.swap_apply_left]
  rfl
theorem gram_residual_e_zero_e_one_nonpos (hb' : ∀ g, a'.toFiltration3 g b' = b') : pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) ≤ 0 := by
  refine gram_residual_eventually_fixed_nonpos Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [action_residual Φ hb' _ (e_ne_zero2 1), swapCoords_e, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem cancelsOnSteps_and_gram_residual {x x' : M.F} (ho : Filtration2.IsOpposite x x') (hb : Filtration2.CancelsOnSteps x x' Φ.b) {v : CoordSpace p}
    (hH : Filtration2.CancelsOnSteps x x' (Φ.H v)) : Filtration2.CancelsOnSteps (c.toDimensionPreservingMap.toFiltration3 x) (c.toDimensionPreservingMap.toFiltration3 x') (Place2 Φ c b' v) ∧
      pairing2 (Place2 Φ c b' v) (c.toDimensionPreservingMap.toFiltration3 x) = pairing2 (Φ.H v) x - pairing2 Φ.b x := by
  obtain ⟨o, -, k⟩ := opposite_cancels_map hc ho hb
  obtain ⟨k', e, -⟩ := map_cancellation_and_gram c.toDimensionPreservingMap o hH
  refine ⟨o.compatible_box k' k, ?_⟩
  rw [inner_comm, gram_map_residual Φ hc, inner_comm, inner_comm x]
  exact congrArg (· - _) e

theorem sq_projective_bound_le_residual_add [IsAlgClosed K] (hM : M.mass2 = 1) (hl : X.cancelsAt 0 Φ.H₀) (t : ℝ≥0) :
    projectiveStarNorm (fun s => Φ.H (projectiveVector s) ⊞₂ t • X.h 0) ^ 2 ≤ projectiveStarNorm (fun s => Place2 Φ c b' (projectiveVector s)) ^ 2 +
      (p + 1) ^ 2 * (norm2 Φ.b ^ 2 + t ^ 2 * norm2 (X.f 0) ^ 2 - 2 * t * pairing2 Φ.b (X.f 0)) := by
  have l := (isOpposite_f_h X 0).symm
  have lb := (cancelsAt_zero_base Φ hl).symm
  have hPointSymm := fun s : OnePoint (ZMod p) => (cancelsAt_zero_H Φ hl (projectiveVector_ne_zero s)).symm
  obtain ⟨o, hOppositeSpec, kb'⟩ := opposite_cancels_map hc l lb
  have hPointAux := fun s => cancelsOnSteps_and_gram_residual Φ hc l lb (hPointSymm s)
  have hSmulOpposite := o.smul t
  have label : ∀ s, c.toDimensionPreservingMap.toFiltration3 (Φ.H (projectiveVector s) ⊞₂ t • X.h 0) =
      Place2 Φ c b' (projectiveVector s) ⊞₂ (c.toDimensionPreservingMap.toFiltration3 Φ.b ⊞₂ t • c.toDimensionPreservingMap.toFiltration3 (X.h 0)) := fun s => by
    rw [← hSmulOpposite.box_assoc_of_compatible (o.compatible_smul_pair (hPointAux s).1 t) (o.compatible_smul_pair hOppositeSpec t), residual_box_base Φ hc, toFiltration_box_of_gram_le,
      toFiltration_smul]
    rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, (map_cancellation_and_gram c.toDimensionPreservingMap o (hPointSymm s)).2.1]
  have hPairingZero : ∀ s, pairing2 (Place2 Φ c b' (projectiveVector s)) (c.toDimensionPreservingMap.toFiltration3 Φ.b ⊞₂ t • c.toDimensionPreservingMap.toFiltration3 (X.h 0)) = 0 := fun s => by
    have h₁ : pairing2 Φ.H₀ (X.h 0) = pairing2 Φ.b (X.h 0) := by
      rw [l.symm.inner_opposite_eq_neg hl, l.symm.inner_opposite_eq_neg lb.symm, gram_base_f_zero_eq Φ hl]
    rw [o.inner_box_smul_of_cancels hOppositeSpec (hPointAux s).1 t, gram_residual_base_eq_zero Φ hc (projectiveVector_ne_zero s), (hPointAux s).2,
      gram_H_of_reindexSucc_fixed Φ (action_reindexSucc_h_zero X) (projectiveVector_ne_zero s), h₁, sub_self, mul_zero, add_zero]
  have level : norm2 (c.toDimensionPreservingMap.toFiltration3 Φ.b ⊞₂ t • c.toDimensionPreservingMap.toFiltration3 (X.h 0)) ^ 2 =
      norm2 Φ.b ^ 2 + t ^ 2 * norm2 (X.f 0) ^ 2 - 2 * t * pairing2 Φ.b (X.f 0) := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, norm_toFiltration, norm_toFiltration, l.symm.norm_eq2,
      (map_cancellation_and_gram c.toDimensionPreservingMap o lb).2.1, l.symm.inner_opposite_eq_neg lb.symm]
    ring
  have split := projectiveStarNorm_box_const_sq ((mass_eq_of_dimensionMap c.toDimensionPreservingMap).trans hM) (fun s => Place2 Φ c b' (projectiveVector s))
    (hSmulOpposite.box hc.of_equiv2 (o.compatible_smul_pair hOppositeSpec t) (o.compatible_smul_pair kb' t))
    (fun s => hSmulOpposite.cancels_on_steps_box hc.of_equiv2 (o.compatible_smul_pair hOppositeSpec t) (o.compatible_smul_pair kb' t) (o.compatible_smul_pair (hPointAux s).1 t)
      (cancelsOnSteps_base_residual Φ hc _)) (Finset.sum_eq_zero fun s _ => hPairingZero s)
  have up := projectiveStarNorm_le_map hM c.toDimensionPreservingMap fun s => Φ.H (projectiveVector s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (normOf_nonneg _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => projectiveStarNorm z ^ 2) (funext label)

end AuxiliaryTheory.PrimeCoordinates.ResidualDecomposition
