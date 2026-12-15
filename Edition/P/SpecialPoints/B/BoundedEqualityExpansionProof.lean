/- Reading edition
Combines finiteness, frame, algebraicity, local expansion and supplement inputs to prove
that arithmetic subgroups have bounded equality expansions and closed definable structure.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.A.ArithmeticSaturationUnderSubgroups

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.EqualityExpansion
open PureShimura2 PureShimura2.HasLocalProductExpansion

theorem exists_bezout_on_zero_locus (n1 : Siegel2.F.hNPos4) (hApproxQuadratic : Siegel2.F.ApproximateQuadraticFormPrinciple) (hFieldAux20 : Siegel2.F.QuotientByGroupTransfer) (tensor2 : Siegel2.F.ModelDimensionFormula) (p2 : Siegel2.F.BinaryPolynomial2) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism)
    (al : PureShimura2.ThetaAlgebraicityFromTorsion) (algRoot : CharacterizationStatement) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (coordForm : AnalyticFrameCoordinates) (sp : HomogeneousHeightComparison) (hDistLe6 : PureShimura2.ThetaBaseExistence) : HasBoundedEqualityExpansion := fun D Γ ar => by
  have s := (intStep n1 hApproxQuadratic hFieldAux20 tensor2 p2 lv overflow_le_bucket_capacity map_arithmeticAction2 al algRoot finiteIndex ho hOrderAux coordForm sp).1 hDistLe6 D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := hDistLe6 D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := exists_auxiliaryLevel n1 tensor2 p2 lv algRoot finiteIndex ho hOrderAux coordForm sp B ar
  have c : ∀ W, Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) W ↔ Siegel2.F.Closed2 D.X (adjugateTracePairing D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, act2 γ x ∈ W := fun W => by
    rw [k.c'.cl, saturation_eq_orbitSet, orbit_eq_saturation]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold PureShimura2.chains2 PureShimura2.Subvariety2 at b
  rw [k.e] at b
  exact b

end PureShimuraBounds2.B.EqualityExpansion
