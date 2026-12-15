/- Reading edition
Combines a degree bound on finite extensions with height Noether normalization to prove
linear descent for algebraic sets with trivial torsion fibers.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.I.IsolatedPointIntegrality
set_option autoImplicit false
namespace UniformPoints2.ScaledLocalCharts.S
open MvPolynomial

theorem first_joint_of_inputs (finrank_adjoin_image_bound_holds : UniformPoints2.S.polynomialMapDegreeBound) (generic_point_principle_of_framework : UniformPoints2.heightNoetherNormalization) : UniformPoints2.S.BezoutIsolatedPoints := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine encard_le_of_finset_card_le fun P h => reduction_main (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (generic_point_principle_of_framework k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := finrank_adjoin_image_bound_holds k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end UniformPoints2.ScaledLocalCharts.S
