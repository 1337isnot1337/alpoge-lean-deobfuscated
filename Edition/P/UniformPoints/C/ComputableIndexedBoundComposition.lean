/- Reading edition
Builds a computable function from given data by evaluating a component at shifted indices
4σ plus an offset, and proves computability by composing primitive recursive addition with
the given computable maps.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.S.SpecializationAndFieldTransferLemmas

set_option autoImplicit false
namespace UniformPoints2.FieldTransfer
open MvPolynomial IntermediateField
theorem top : UniformPoints2.uniformFromCore := fun ⟨D, hD, chartData⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) hD), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := exists_spanning_family_of_rank_le F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, hrSpec, m, lm, η, f, hfSpec, s, g⟩ := (chartData σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (UniformBounds2.GeneralPosition2.points2 (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, hxMem, hx⟩ := exists_interpolating_family o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := exists_pair_coeffs_of_span κ x fun i j => Submodule.span_mono s (a _ ((hxMem i).2 j))
  have hPointEq : ∀ i, point2 N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) hfSpec (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (nonempty_algHom_to_rat (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [hPointEq]
      exact (g P).1 p _ (hxMem i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => hPointEq i ▸ z i w)⟩
end UniformPoints2.FieldTransfer
