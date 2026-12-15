/- Reading edition
Shows Witt column scaling preserves frames and renamed torus elements transport controlled
approximations, then proves that column torus compatibility is invariant under renaming
the coordinate functions.
-/

module

public import P.Zeta.F.FiltrationAndTorusRenamingStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem is_frame_scale_teichmuller_column {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (PrimeFieldClosure p)ˣ) {w : Matrix σ A (WittRing2 p)} (hw : HasIndependentResidueRows w) : HasIndependentResidueRows (scaleTeichmullerColumn l t w) := by
  let f : (A → PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (A → PrimeFieldClosure p) :=
    { toFun := fun v k => if k = l then (t : PrimeFieldClosure p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have hCoeffEq := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using hCoeffEq
    · simpa [f, hk] using hCoeffEq
  have hCoeffComp : (fun α k => (scaleTeichmullerColumn l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, scaleTeichmullerColumn, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, scaleTeichmullerColumn, hk]
  unfold HasIndependentResidueRows
  rw [hCoeffComp]
  exact hw.map' f ker

private theorem controlled_approx_map_torus_action {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (h : finiteRenamingGroup) (N : GradingRep W.M) (D : ℕ)
    (t : (PrimeFieldClosure p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : ControlledApprox (unitAction2 (N.tor p D t) • x) y c) :
    ControlledApprox (unitAction2 ((GradingRep.map (W.hActDim h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FiniteRankModel.PreservesDim (W.act.hom h) := W.hActDim h
  change ControlledApprox (unitAction2 ((GradingRep.map hk N).tor p D t) • mapFilt hk x) (mapFilt hk y) c
  rw [← GradingRep.map_tor N hk, ← mapFilt_unitAction hk, approx_mapFilt_iff hk]
  exact hxy

theorem compatible_coordinate_grading_rename : CompatibleGradingRenaming := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨hStruct, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FiniteRankModel.PreservesDim (W.act.hom h) := W.hActDim h
    show (GradingRep.map hk N).CancelsOnSteps (ζ (fun α => rename2 h (Z α)) a)
    rw [← hζ a]
    exact FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ (hk Unit) N.of_equiv2 (hStruct a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have hTransfer := controlled_approx_map_torus_action W h N D (inverseFrobeniusUnit2 D t) hD
    rw [hξ w a hw, hξ (scaleTeichmullerColumn l t w) a (is_frame_scale_teichmuller_column l t hw)] at hTransfer
    exact hTransfer

end ZetaTheory.WittFrameConstruction.WittCoordinates2
