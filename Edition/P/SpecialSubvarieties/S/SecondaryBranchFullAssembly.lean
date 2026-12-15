/- Reading edition
Combines many analytic, algebraic, embedding and orbit inputs on the secondary branch to
prove its target statement, whose exact meaning depends on predicates defined elsewhere.
-/

import P.SpecialSubvarieties.Z.ZilberPinkReductionStatements
import P.SpecialSubvarieties.U.UnipotentTranslateCoreClosure
import P.SpecialSubvarieties.B.BottomUnipotentDimensionShift

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsSaturated2
open PureShimura2 MixedShimura3 Set
open Siegel4.FiniteIndexZilberPink (subset_of_closed3 dim_saturation chains_eq_of_saturated chains_mono exists_preimage_optimal)

theorem hom_isSaturated (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (thetaBase : ThetaBaseExistence) (l1 : SpecialSubvarietyAxioms) (emb : coordinateEmbeddingExists) (domainCorr : embeddingDomainCorrespondence) (convex_frame_parametrization : convexFrameParametrization) (aut : MixedShimura3.domainAutomorphismProperties) (hOrderAux : formClosureAndSeparation) (grp : compatibleLevelsExist)
    (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed) (hPrimeCase : FormClosedImpliesCoordinateClosed) (auxInput4 : distinguishedSetsAreSubvarieties) (mod : ProductModelAndOrbitCriterion) (alg : SliceSubvarietyAndDimension) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) : ComponentBoundsDescend := fun n D μ₀ p Γ C a' h V v => by
  have c := productCoeff.hcLe2 convex_frame_parametrization aut p
  have n1 := a.G.f.hNSucc
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := exists_lattice_dim_shift_of_bot a heights_statement_holds thetaBase l1 emb domainCorr hOrderAux grp coordinate_closed_implies_growth_closed hPrimeCase mod alg quadratic_limit_of_bounded_defect p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := HasLocalProductExpansion.period_representation_of_normal_subgroup aut hOrderAux p a₀ b (l.trans inf_le_right) nm
  have c₁' := HasLocalProductExpansion.period_representation_of_normal_subgroup aut hOrderAux p a' b (l.trans inf_le_left) nm
  have c₀ := HasLocalProductExpansion.period_representation_of_normal_subgroup (D := D.trivialValue2) aut hOrderAux p a₀ b (l.trans inf_le_right) nm
  have hAutSpec := HasLocalProductExpansion.period_representation_of_normal_subgroup (D := D.trivialValue2) aut hOrderAux p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.closed_set_dimension_axioms n₁.wf n₁.bdd
  have hBaseCondition := c₀.closed_set_dimension_axioms n₀.wf n₀.bdd
  have st := c.closed_iff_bot_closed_and_hull a'
  have hVSubset : V ⊆ MixedShimura3.hermitianDomain2 D μ₀ := subset_of_closed3 (𝓕 := MixedShimura3.forms2 D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
  have op : ∀ W, OptimalWithin2 D μ₀ Γ V W → OptimalWithin2 D.trivialValue2 μ₀ Γ V W := fun W o => optimal_transfer_of_closed_le (X := MixedShimura3.hermitianDomain2 D μ₀) (𝓕 := MixedShimura3.forms2 D.trivialValue2 μ₀ Γ)
    (𝓖 := MixedShimura3.forms2 D μ₀ Γ) (SubFamily := MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ) (ReducedFourVertexData := MixedShimura3.IsSpecialSet D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => subvariety_of_bot c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := exists_preimage_optimal c₁'.cl n1 o₁ c₁'.act c₁'.finite_top w
      have hPointCondition := subvariety_of_bot c b y
      exact ⟨(dim_saturation hAutSpec.cl n1 hBaseCondition hAutSpec.act hAutSpec.finite_top hPointCondition).trans ((dim_saturation c₀.cl n1 hBaseCondition c₀.act c₀.finite_top hPointCondition).symm.trans
        ((du _ (c₁.sub2 y).1 (c₀.sub2 hPointCondition)).trans (congrArg (· + k) ((dim_saturation c₁.cl n1 o₁ c₁.act c₁.finite_top y).trans
          (dim_saturation c₁'.cl n1 o₁ c₁'.act c₁'.finite_top y).symm)))), hBaseCondition.bdd.mono ((chains_eq_of_saturated hAutSpec.cl n1 hBaseCondition hAutSpec.act hAutSpec.finite_top
            (Siegel4.FiniteIndexZilberPink.orbit_orbit_of_le hAutSpec.act (subset_of_closed3 y.1)).subset).subset.trans (chains_mono (subset_of_closed3 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, htPos2.ge (mem_connectedComponentIn p)⟩, by
      rw [htPos2, ((st (MixedShimura3.hermitianDomain2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨heightLeftTail_of_bot aut p s, auxInput4 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => left_tail_of_bot_of_stable aut p a' s (HasLocalProductExpansion.stable_of_hull_eq ((st W).1 w.1).2) m (subset_of_closed3 w.1 m) l) v o
  refine ⟨⟨δ, (core_subset (D := D) (μ₀ := μ₀)).antisymm (subset_core_of_stable hVSubset (HasLocalProductExpansion.stable_of_hull_eq v1) subset_rfl) ▸ core_cut_out_of_bot c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, hExistsForOpen⟩ := h2 δ (homogeneous_vanishes_at_point t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, hZCondition, hZSpec⟩ := hExistsForOpen W (op W o)
  exact ⟨_, core_cut_out_of_bot c hZCondition, ⟨o.1, subset_core_of_stable (o.2.1.trans hVSubset) (HasLocalProductExpansion.stable_of_hull_eq ((st W).1 o.1.1).2) hZSpec.1.2⟩,
    fun Y y l => hZSpec.2 ⟨subvariety_of_bot c a' y.1, y.2.trans core_subset⟩ l⟩

end ShimuraComponentBounds.IsSaturated2
