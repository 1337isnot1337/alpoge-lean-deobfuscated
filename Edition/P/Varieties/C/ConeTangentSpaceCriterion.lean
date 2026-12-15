/- Reading edition
Proves the ideal-cone criterion input using rank-one projectors, vanishing of generators
and their directional derivatives at cone points, and Euler identities for homogeneous
polynomials.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.P.ProjectorRankOneAndChartLifts
import P.Varieties.P.ProjectorEmbeddingStability
set_option autoImplicit false

open MvPolynomial Filter Topology SmoothHypersurfaces2
open Matrix hiding vec

namespace ProjectiveVarieties2.OperatorModel
namespace ConeTangentCriterion
variable {N : ℕ} {J : Type} {G : J → ComplexPolynomial N} {x : E N}

theorem trace_projection_mul (x z : E N) : trace (projectorMatrix x * projectorMatrix z) = pairing2 z x * pairing2 x z / (pairing2 x x * pairing2 z z) := by
  show ∑ i, ∑ j, x i * star (x j) / pairing2 x x * (z j * star (z i) / pairing2 z z) =
    (∑ i, star (z i) * x i) * (∑ j, star (x j) * z j) / _
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tangent_condition_transfer (h : ∀ j, eval x (G j) = 0) {w : E N} (hw : dirDerivAt G x w = 0) {f : ComplexPolynomial N} (hf : f ∈ gen G) :
    eval x f = 0 ∧ ∑ i, eval x (pderiv i f) * w i = 0 := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    exact ⟨h j, congrFun hw j⟩
  | zero => simp
  | add f g _ _ a b =>
    refine ⟨by rw [map_add, a.1, b.1, add_zero], ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, a.2, b.2, add_zero]
  | smul g f _ a =>
    refine ⟨by rw [smul_eq_mul, map_mul, a.1, mul_zero], ?_⟩
    simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum,
      a.2, mul_zero]

theorem eulerDefect_self_eq_zero {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d) (h : ∀ j, eval x (G j) = 0) : dirDerivAt G x x = 0 := by
  refine _root_.funext fun j => ?_
  have := congrArg (eval x) (hG j).sum_X_mul_pderiv
  rw [map_nsmul, h j, smul_zero, map_sum] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [map_mul, eval_X, mul_comm]

end ConeTangentCriterion

theorem cone_tangent_criterion_holds : ProjectiveConeFacts := fun N J G x => by
  refine ⟨⟨fun h => ⟨h.1, fun j => h.2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩,
    fun h w => ⟨fun hw => _root_.funext fun j => hw _ (Ideal.subset_span ⟨j, rfl⟩), fun hw f hf => (ConeTangentCriterion.tangent_condition_transfer h.2 hw hf).2⟩,
    fun a ha => ?_, fun h => ⟨FamilyProjectorStability.continuousAt_projector h, commutatorTerm2.herm_inner_self_ne_zero h, fun z hz => ⟨fun e => FamilyProjectorStability.eq_smul_ne_zero_of_projector_eq hz e.symm, ?_⟩⟩,
    fun d hG h => ⟨ConeTangentCriterion.eulerDefect_self_eq_zero hG h.2, fun a ha => ⟨⟨smul_ne_zero ha h.1, fun j => ?_⟩, fun w => ?_⟩⟩⟩
  · exact (ConeTangentCriterion.tangent_condition_transfer (w := 0) h.2 (_root_.funext fun j => by simp [dirDerivAt]) hf).1
  · by_cases h : x = 0
    · rw [h, smul_zero]
    · exact FamilyProjectorStability.projector_smul h ha
  · have e : pairing2 z x = star (pairing2 x z) := by simp [pairing2, dotProduct, mul_comm]
    rw [ConeTangentCriterion.trace_projection_mul, e]
    simp [commutatorTerm2.herm_inner_self_ne_zero h, commutatorTerm2.herm_inner_self_ne_zero hz]
  · rw [commutatorTerm2.eval_smul_of_isHomogeneous26 (hG j), h.2 j, mul_zero]
  · rw [commutatorTerm2.jacobian_apply_smul hG, smul_eq_zero_iff_right (pow_ne_zero _ ha)]

end ProjectiveVarieties2.OperatorModel
