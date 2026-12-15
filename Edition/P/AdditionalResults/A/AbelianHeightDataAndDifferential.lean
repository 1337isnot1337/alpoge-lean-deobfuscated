/- Reading edition
Combines a discriminant bound for logarithmic heights with the dual arithmetic input to
obtain auxiliary data and a qualifying differential for each abelian variety.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.AdditionalResults.A.AffineOpenPointExtensionality
import P.AbelianHeights.C.ConductorDiscriminantHeightBounds
import P.Periods.C.ConstantBoundConsequences
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open ArithmeticCore.AbelianHeights2.AbelianVariety2 (sectionValue2) in
theorem CanonicalHeights2.P.vertexAtPlace (top : ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (mem : ArithmeticCore.AbelianHeights2.Dual.AllVarietiesOccurInFamilies2) : CanonicalHeights2.EmbeddingAndRegularFormExist := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : AbelianVarietyGalois.AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (PeriodLatticeRealization.goodReduction_almost_everywhere K X).1
  obtain ⟨H, R, -, -, h⟩ := PeriodLatticeRealization.constant_bound_of_hypothesis (.inr top) (Module.finrank ℚ K + AbelianVarietyGalois.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.ratio_self2, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (AffinePoint.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : sectionValue2 (toMul P).left _ s = sectionValue2 (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold sectionValue2 at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
