/- Reading edition
Defines a residual vector by box-summing an embedded H value with a fixed correction, then
proves equivariance, Gram identities, orthogonality, norm formulas, zero first moment and
a projective norm estimate.
-/

module

public import P.PrimeCoordinates.F.FixedVectorGramComparisons
public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedCopies
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)
variable {a' : GroupAction2 (finitaryGL p) N} (c : EquivariantDimensionMap (a.comp (reindexHom p succEmbedding)) a') (b' : N.F)

def Place2 (v : CoordSpace p) : N.F := c.toDimensionPreservingMap.toFiltration3 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem action_residual (hb' : ∀ g, a'.toFiltration3 g b' = b') (g : finitaryGL p) {v : CoordSpace p} (hWitness : v ≠ 0) :
    a'.toFiltration3 g (Place2 Φ c b' v) = Place2 Φ c b' (g.1 v) := by
  unfold Place2
  rw [action_box, hb', ← Φ.H_equivariant g v hWitness]
  exact congrArg (· ⊞₂ b') (c.toFiltration_equivariant g _).symm
theorem gram_residual_projective_eq (hb' : ∀ g, a'.toFiltration3 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    pairing2 (Place2 Φ c b' (projectiveVector s)) (Place2 Φ c b' (projectiveVector t)) =
      pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := exists_finitaryGL_projective_pair h
  rw [← h₀, ← h₁, ← action_residual Φ hb' g (e_ne_zero2 0), ← action_residual Φ hb' g (e_ne_zero2 1), gram_action2]
variable (hc : FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap Φ.b b')
include hc
theorem residual_box_base (v : CoordSpace p) : Place2 Φ c b' v ⊞₂ c.toDimensionPreservingMap.toFiltration3 Φ.b = c.toDimensionPreservingMap.toFiltration3 (Φ.H v) :=
  hc.of_equiv2.symm.box_opposite_cancel (hc.eval_pairing_cancels _).symm
theorem cancelsOnSteps_base_residual (v : CoordSpace p) : Filtration2.CancelsOnSteps (c.toDimensionPreservingMap.toFiltration3 Φ.b) b' (Place2 Φ c b' v) :=
  hc.of_equiv2.compatible_box (hc.eval_pairing_cancels _) hc.of_equiv2.compatible_right
theorem gram_map_residual (z : M.F) (v : CoordSpace p) :
    pairing2 (c.toDimensionPreservingMap.toFiltration3 z) (Place2 Φ c b' v) =
      pairing2 (c.toDimensionPreservingMap.toFiltration3 z) (c.toDimensionPreservingMap.toFiltration3 (Φ.H v)) - pairing2 z Φ.b := by
  rw [Place2, hc.of_equiv2.symm.inner_box_left_of_compatible (hc.eval_pairing_cancels _).symm (hc.eval_pairing_cancels z).symm]
  linarith [(hc.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels z), hc.inner_eq_integral_mul z]
theorem gram_residual_base_eq_zero {v : CoordSpace p} (hWitness : v ≠ 0) : pairing2 (Place2 Φ c b' v) (c.toDimensionPreservingMap.toFiltration3 Φ.b) = 0 := by
  rw [inner_comm, gram_map_residual Φ hc, inner_comm (c.toDimensionPreservingMap.toFiltration3 Φ.b), hc.inner_eq_integral_mul, gram_H_base_eq_norm_sq Φ hWitness, inner_self, sub_self]
theorem normFromZero_sq_residual {v : CoordSpace p} (hWitness : v ≠ 0) :
    norm2 (Place2 Φ c b' v) ^ 2 = norm2 Φ.H₀ ^ 2 - norm2 Φ.b ^ 2 := by
  rw [Place2, normOf_box_sq, norm_toFiltration, norm_H_eq Φ hWitness, (norm_inner_dist_of_box_eq_zero hc.of_equiv2).1, norm_toFiltration]
  linarith [(hc.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels (Φ.H v)), hc.inner_eq_integral_mul (Φ.H v), gram_H_base_eq_norm_sq Φ hWitness]
theorem firstMoment_residual_e_zero : (Place2 Φ c b' (e p 0)).mean2 = 0 := by
  rw [Place2, Filtration2.degree_box, hc.of_equiv2.mean2, firstMoment_toFiltration, firstMoment_toFiltration, firstMoment_base_eq_H_zero]
  exact add_neg_cancel _
theorem gram_residual_eventually_fixed_nonpos (hb' : ∀ g, a'.toFiltration3 g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.toFiltration3 (swapCoords p 0 n) ξ = ξ) : pairing2 (Place2 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, hInjProp⟩ := Φ.swap_action.subsequence_symmetric_same_limit ⟨(k + ·), add_right_injective k⟩
  refine inner_lower_bound_nonpos_of_growth (ξ := ξ) (x := fun i => Place2 Φ c b' (e p (k + i)))
    (fun n => (hx.centered_filtration_sum_norm_sq_le (hInjProp ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← gram_action2 a' (swapCoords p 0 (k + i)), action_residual Φ hb' _ (e_ne_zero2 0), swapCoords_e,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem gram_residual_e_zero_e_one_nonpos (hb' : ∀ g, a'.toFiltration3 g b' = b') :
    pairing2 (Place2 Φ c b' (e p 0)) (Place2 Φ c b' (e p 1)) ≤ 0 :=
  gram_residual_eventually_fixed_nonpos Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [action_residual Φ hb' _ (e_ne_zero2 1), swapCoords_e, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem cancelsOnSteps_and_gram_residual {x x' : M.F} (ho : Filtration2.IsOpposite x x') (hb : Filtration2.CancelsOnSteps x x' Φ.b) {v : CoordSpace p}
    (hH : Filtration2.CancelsOnSteps x x' (Φ.H v)) : Filtration2.CancelsOnSteps (c.toDimensionPreservingMap.toFiltration3 x) (c.toDimensionPreservingMap.toFiltration3 x') (Place2 Φ c b' v) ∧
      pairing2 (Place2 Φ c b' v) (c.toDimensionPreservingMap.toFiltration3 x) = pairing2 (Φ.H v) x - pairing2 Φ.b x := by
  obtain ⟨o, -, kb'⟩ := opposite_cancels_map hc ho hb
  obtain ⟨hCond, hCondTwo, -⟩ := map_cancellation_and_gram _ o hH
  refine ⟨o.compatible_box hCond kb', ?_⟩
  rw [Place2, inner_comm, o.inner_box_of_compatible hCond kb', inner_comm (c.toDimensionPreservingMap.toFiltration3 x), hCondTwo, inner_comm Φ.b]
  linarith [(hc.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hc.eval_pairing_cancels x), hc.inner_eq_integral_mul x]
theorem sq_projective_bound_le_residual_add [IsAlgClosed K] (hM : M.mass2 = 1) (hl : X.cancelsAt 0 Φ.H₀) (t : ℝ≥0) :
    projectiveStarNorm (fun s => Φ.H (projectiveVector s) ⊞₂ t • X.h 0) ^ 2 ≤ projectiveStarNorm (fun s => Place2 Φ c b' (projectiveVector s)) ^ 2 +
      (p + 1) ^ 2 * (norm2 Φ.b ^ 2 + t ^ 2 * norm2 (X.f 0) ^ 2 - 2 * t * pairing2 Φ.b (X.f 0)) := by
  have hBase := isOpposite_f_h X 0
  have hOrderInput := cancelsAt_zero_base Φ hl
  obtain ⟨o, hOrder, kb'⟩ := opposite_cancels_map hc hBase hOrderInput
  have o' := o.symm.smul t
  have par := fun {z} (k : Filtration2.CancelsOnSteps (c.toDimensionPreservingMap.toFiltration3 (X.h 0)) (c.toDimensionPreservingMap.toFiltration3 (X.f 0)) z) =>
    (o.symm.compatible_iff_params_ok.1 k).smul_left2 t
  have hCompatAt := fun s => cancelsOnSteps_and_gram_residual Φ hc hBase.symm hOrderInput.symm (cancelsAt_zero_H Φ hl (projective_vector_ne_zero s)).symm
  obtain ⟨hOppositeLeft, hOppositeRight⟩ := box_opposite_pairs_compatible o' hc.of_equiv2 (par hOrder.symm) (par kb'.symm)
  have hGramEq : pairing2 Φ.b (X.h 0) = pairing2 Φ.H₀ (X.h 0) := by
    linarith [gram_base_f_zero_eq Φ hl, (hBase.compatible_iff_inner_add_eq_zero _).1 hOrderInput, (hBase.compatible_iff_inner_add_eq_zero _).1 hl]
  have key : ∀ s, c.toDimensionPreservingMap.toFiltration3 (Φ.H (projectiveVector s) ⊞₂ t • X.h 0) =
      Place2 Φ c b' (projectiveVector s) ⊞₂ (c.toDimensionPreservingMap.toFiltration3 Φ.b ⊞₂ t • c.toDimensionPreservingMap.toFiltration3 (X.h 0)) := fun s => by
    rw [toFiltration_box_of_gram_le, toFiltration_smul, ← residual_box_base Φ hc (projectiveVector s), Orthogonal2.box_assoc2 o' (par (hCompatAt s).1) (par hOrder.symm)]
    rw [toFiltration_smul, inner_smul_right2, inner_smul_right2,
      (map_cancellation_and_gram _ o (cancelsAt_zero_H Φ hl (projective_vector_ne_zero s))).2.2]
  have hn : norm2 (c.toDimensionPreservingMap.toFiltration3 Φ.b ⊞₂ t • c.toDimensionPreservingMap.toFiltration3 (X.h 0)) ^ 2 =
      norm2 Φ.b ^ 2 + t ^ 2 * norm2 (X.f 0) ^ 2 - 2 * t * pairing2 Φ.b (X.f 0) := by
    rw [normOf_box_sq, norm_toFiltration, normOf_smul, norm_toFiltration, inner_smul_right2, inner_comm (c.toDimensionPreservingMap.toFiltration3 Φ.b),
      hc.inner_eq_integral_mul, inner_comm (X.h 0), (norm_inner_dist_of_box_eq_zero hBase).1]
    linear_combination 2 * (t : ℝ) * (hBase.compatible_iff_inner_add_eq_zero _).1 hOrderInput
  have e1 := projectiveStarNorm_box_const_sq ((mass_eq_of_dimensionMap c.toDimensionPreservingMap).trans hM) (fun s => Place2 Φ c b' (projectiveVector s)) hOppositeLeft
    (fun s => (Filtration2.IsOpposite.compatible_iff_params_ok hOppositeLeft).2 (hOppositeRight _ (par (hCompatAt s).1)
      (hc.of_equiv2.compatible_iff_params_ok.1 (cancelsOnSteps_base_residual Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [Orthogonal2.inner_box_left_of_compatible o' (par hOrder.symm) (par (hCompatAt s).1), gram_residual_base_eq_zero Φ hc (projective_vector_ne_zero s),
        inner_smul_right2, (hCompatAt s).2, gram_H_of_reindexSucc_fixed Φ (action_reindexSucc_h_zero X) (projective_vector_ne_zero s), hGramEq]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (normOf_nonneg _) (projectiveStarNorm_le_map hM _ _) 2
end AuxiliaryTheory.PrimeCoordinates.WeightedCopies
