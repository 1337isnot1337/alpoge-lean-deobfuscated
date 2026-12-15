/- Reading edition
Shows lifted actions are linear and generators fixing the first basis vector and
hyperplane preserve line filtrations and compatibility, then proves the line law is
preserved by such generators.
-/

module

public import P.Zeta.O.OrbitLineLemmaStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.PrimeCoordinates.E.EvenOddShearCompatibilityPart2
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace LineLawGeneratorEquivariance

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem lifted_generator_action_smul3 (g : LinearGroup p m) (c : WittRing2 p) (v : WittCoordinateVector p) : liftedGeneratorAction g (c • v) = c • liftedGeneratorAction g v := by
  unfold liftedGeneratorAction
  rw [Finsupp.sum_smul_index (h := fun l x => x • liftLevelVector (g.1 (basisVector l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem modular_action_linear_combo_basis_zero (g : LinearGroup p m) (hg : g.1 (basisVector 0) = basisVector 0) (k : ℕ) : modularAction g (linearCombo (basisVector 0) k) = linearCombo (basisVector 0) k := by
  rw [act_linePoint, hg]

theorem modular_action_to_family_basis_zero (g : LinearGroup p m) (hg : g.1 (basisVector 0) = basisVector 0) : modularAction g (toFamily2 (basisVector 0 : LevelVector p m)) = toFamily2 (basisVector 0) := by
  rw [toFamily2, act_span, Set.image_singleton, hg]

theorem compatible_at_modular_action {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (hh : modularAction g (hyp 1 0) = hyp 1 0) {N : Condition p m}
    (h : compatibleAt 1 0 N) : compatibleAt 1 0 (modularAction g N) := by
  have hgApp := h.modularAction g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← act_hyp, hh]
  unfold compatibleAt at hgApp ⊢
  rw [hyp_eq] at hgApp
  simp only [PrimeCoordinates.survives, mul_one, hg] at hgApp
  exact hgApp

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem map_filt_smul_eq_map_filt_comp (g : LinearGroup p m) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (x : Ω.F) :
    mapFilt h (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp h) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem over_smul_of_fixes_basis_and_hyp {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0) (hh : modularAction g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | compatibleAt 1 0 N} y) : X.Over {N | compatibleAt 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [map_filt_smul_eq_map_filt_comp]
  refine hy M _ _ n fun N hN => ?_
  rw [← map_filt_smul_eq_map_filt_comp, X.action_smul_zeta g (compatibleAt.is_tame hN)]
  exact hn _ (compatible_at_modular_action hg hh hN)

end LineLawGeneratorEquivariance

open LineLawGeneratorEquivariance in
theorem line_law_generator_equivariance : LineLawGeneratorEquivariance := by
  intro p _ m Ω κ X O g v j y hyProp hg hh hy
  obtain ⟨hyMem, law⟩ := hy
  refine ⟨over_smul_of_fixes_basis_and_hyp hg hh hyMem, ?_⟩
  have off : ((p : WittRing2 p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, hyProp, _root_.smul_zero]
  have hXInl := X.action_smul_zeta g (.inl (linePoint_fg (basisVector 0) (m + 1 - j)))
  have hXSpan := X.action_smul_zeta g (.inl (Submodule.fg_span_singleton (basisVector 0 : LevelVector p m)))
  rw [modular_action_linear_combo_basis_zero g hg] at hXInl
  rw [modular_action_to_family_basis_zero g hg] at hXSpan
  rw [← lifted_generator_action_smul3, ← O.move g _ off hg hh, ← hXInl, ← hXSpan, ← ValPreservingAut.smul_box, ← ValPreservingAut.smul_box, ← ValPreservingAut.smul_box, law]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
