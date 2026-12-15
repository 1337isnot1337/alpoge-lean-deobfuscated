/- Reading edition
Combines canonical height, Galois integrality, Frobenius norm and valuation matrix bounds
to show stabilizer elements fix the relevant algebraic quantities over the chosen
generators.
-/

import P.PureShimura.G.GaloisFixingSubgroupsAndLevels
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
namespace PureShimura2.E7.pointAtSix
open PureShimura2.LinearGroup PureShimura2.GeometricPointStabilizers

theorem stabilizer_fixed_of_congruence_lift (lv : F.CanonicalHeights2) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) : ExistsTrivializingField := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.exists_finite_valuation_conditions lv c2 m0 zilber_pink_of_orthogonal_to_both h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact sameValueAt_trans ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (sameValueAt_of_dvd ⟨3, mul_comm _ _⟩ (e σ (R.mem_fixing_subgroup_iff2.2 fun x hx => s x (b hx)) u m))

end PureShimura2.E7.pointAtSix
