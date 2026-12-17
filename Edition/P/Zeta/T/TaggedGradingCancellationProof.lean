/- Reading edition
Shows that cancellation on steps is preserved by finite box sums, computes renamed
line filtrations, and proves positive homogeneity for a single basis linear
combination. These combine to prove the transported grading step cancellation
specification. The namespace name `WittCoordinates2` describes no Witt coordinates
in this file, and `TransportedGradingStepCancellation` names both the local namespace
and the imported specification.
-/

module

public import P.Zeta.T.TransportedGradingSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.CoordinateModels.R.RestrictedCoordinateForms
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace TransportedGradingStepCancellation

theorem cancels_on_steps_finset_box_sum {K : Type} [Field K] {M : FiniteRankModel.{0} K} (N : GradingRep M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.CancelsOnSteps (u α)) : N.CancelsOnSteps (PrimeCoordinates.coneSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.CancelsOnSteps (u α)) → N.CancelsOnSteps ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.of_equiv2.compatible_smul N.of_equiv2.compatible_left 0
    | cons a l ih =>
      intro hl
      exact N.of_equiv2.compatible_box (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem positivelyHomogeneous_single_basisLinearCombo {p m : ℕ} (a c : ℕ) (i : ℕ) :
    PositivelyHomogeneous (Finsupp.single a 1) (linearCombo (basisVector c : LevelVector p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => linearCombo (basisVector c : LevelVector p m) i ⊓ levelSet p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Dg : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : withinBounds p (indicatorWeight U) lam)
include ok

private theorem smul_extended_rep_linear_combo6 {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

end TransportedGradingStepCancellation

open TransportedGradingStepCancellation in
theorem transported_grading_cancels_on_steps : TransportedGradingStepCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hAux a
  refine cancels_on_steps_finset_box_sum _ _ _ fun k _ => cancels_on_steps_finset_box_sum _ _ _ fun j _ => (transportedCoordGrading R h g (positiveIndexEmbedding A l)).of_equiv2.compatible_smul ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (indicatorWeight U) (m + 1) ((j : ℕ) + 1) (Z k) = FiniteRankModel.mapFiltration _ ((R.hφ.comp (W.hActDim h)) Unit)
      (R.X.act.toFiltration3 g (R.X.ζ (linearCombo (basisVector (positiveIndexEmbedding A k)) ((j : ℕ) + 1)))) := by
    rw [← hAux k, ← smul_extended_rep_linear_combo6 S ok _ h (basis_isPrimitive g _) hj, ← R.val _ (.inl (linePoint_fg _ _)),
      R.X.hEquivariant g _ (.inl (linePoint_fg _ _)), act_linePoint]
    rfl
  rw [e]
  refine (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff _ _).2 ((PrimeCoordinates.mapFiltration_cancelsOnSteps_iff _ _).2 ?_)
  exact R.X.gradingOf_cancels_zeta (.inl (linePoint_fg _ _)) (positivelyHomogeneous_single_basisLinearCombo _ _ _)

end ZetaTheory.WittFrameConstruction.WittCoordinates2
