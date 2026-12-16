/- Reading edition
Transfers basic height and rationality facts for finite basic points through modular
actions, scaling, truncation and discretization, and combines reduction estimates to
approximate box sums of rational points with controlled height.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability
import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight
import P.AuxiliaryBounds.F.FiltrationReductionCompatibility
import P.AuxiliaryBounds.E.EquivariantStageFactorsOnBasicFiltrations
import P.AuxiliaryBounds.R.ReductionDefectsAndRationalApproximants

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem integrable_score_step (hy : h.isFiniteBasic y) : Integrable fun a => h.normalizedDegreeScore (y.step a) := ExtHeight.integrable_score_step h hy

theorem height_nonneg30 (hy : h.isFiniteBasic y) : 0 ≤ h.negativeDegreeIntegral y := ExtHeight.height_nonneg30 h hy

theorem height_zero2 : h.negativeDegreeIntegral 0 = 0 := ExtHeight.height_zero2 h

theorem height_modularAction (g : finiteRenamingGroup CoordSlot) (hy : h.isFiniteBasic y) : h.negativeDegreeIntegral (h.W.modularAction g y) = h.negativeDegreeIntegral y := ExtHeight.height_modularAction h g hy

theorem height_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.negativeDegreeIntegral ((ξ • y).translate2 c) = ξ * h.negativeDegreeIntegral y :=
  ExtHeight.height_smul_translate h ξ c y

theorem exists_dyadic_approx (hy : h.isFiniteBasic y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.negativeDegreeIntegral (y.discretize δ θ hδ) ≤ h.negativeDegreeIntegral y := ExtHeight.exists_dyadic_approx h hy hδ

theorem height_truncate_le (hy : h.isFiniteBasic y) (a : ℝ≥0) : h.negativeDegreeIntegral (y.truncate2 a) ≤ h.negativeDegreeIntegral y := ExtHeight.height_truncate_le h hy a

theorem isFiniteBasic_modularAction (g : finiteRenamingGroup CoordSlot) (hy : h.isFiniteBasic y) : h.isFiniteBasic (h.W.modularAction g y) := ExtHeight.isFiniteBasic_modularAction h g hy

theorem isFiniteBasic_smul_translate (ξ : ℝ≥0) (c : ℝ) (hy : h.isFiniteBasic y) : h.isFiniteBasic ((ξ • y).translate2 c) := ExtHeight.isFiniteBasic_smul_translate h ξ c hy

theorem isFiniteBasic_discretize {δ θ : ℝ} (hδ : 0 < δ) (hy : h.isFiniteBasic y) : h.isFiniteBasic (y.discretize δ θ hδ) := ExtHeight.isFiniteBasic_discretize h hδ hy

theorem isFiniteBasic_truncate (a : ℝ≥0) (hy : h.isFiniteBasic y) : h.isFiniteBasic (y.truncate2 a) := ExtHeight.isFiniteBasic_truncate h a hy

theorem is_finite_basic_box (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) : h.isFiniteBasic (y ⊞₂ z) := ExtHeight.is_finite_basic_box h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  ExtHeight.mono hr hR hB

theorem topPath : h.IsRat 0 0 0 := ExtHeight.topPath

theorem modularAction (hr : h.IsRat y R B) (g : finiteRenamingGroup CoordSlot) : h.IsRat (h.W.modularAction g y) R B := ExtHeight.modularAction hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := ExtHeight.smul hr c

theorem center2 (hy : h.isFiniteBasic y) (hR : IsBoundedBy y R) : h.IsRat y.center2 (R + |y.mean2|) (h.negativeDegreeIntegral y) := ExtHeight.center2 hy hR

theorem truncate2 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.truncate2 a).center2 (a + |(y.truncate2 a).mean2|) B := ExtHeight.truncate2 hr a

theorem discretize (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.isFiniteBasic w ∧ IsDiscreteBounded w δ R' ∧ h.negativeDegreeIntegral w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mean2| ≤ 2 * δ :=
  ExtHeight.discretize hr hδ hR

end IsRat

end Ext

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L) {y z : h.W.M.F}

theorem reduce_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : h.restrictValue p (h.W.modularAction g y) = (h.A.res p.1.P).modularAction g (h.restrictValue p y) :=
  ReductionCompatibility3.reduce_action h p g y

theorem degree_reduce (y : h.W.M.F) : (h.restrictValue p y).mean2 = y.mean2 ∧ norm2 (h.restrictValue p y) = norm2 y :=
  ReductionCompatibility3.degree_reduce h p y

theorem lipschitz_reduce (y z : h.W.M.F) : dist (h.restrictValue p y) (h.restrictValue p z) ≤ dist y z :=
  ReductionCompatibility3.lipschitz_reduce h p y z

theorem reduce_range_and_grid {δ R : ℝ} :
    (IsBoundedBy y R → IsBoundedBy (h.restrictValue p y) R) ∧ (IsDiscreteBounded y δ R → IsDiscreteBounded (h.restrictValue p y) δ R) :=
  ReductionCompatibility3.reduce_range_and_grid h p

theorem reduce_filtration_of_adapted (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) : h.restrictValue p (h.W.F x) = (h.A.res p.1.P).F x :=
  ReductionCompatibility3.reduce_filtration_of_adapted h p x hx

theorem nu_action (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) :
    (h.stageFactor p).nu2 (h.W.modularAction g y) = (h.localAction p).actOnChains g ((h.stageFactor p).nu2 y) :=
  StageEquivariance.nu_action h p g y

theorem pairing_action_invariant (g : finiteRenamingGroup CoordSlot) (z : h.W.M.F) (n : (h.stageFactor p).T.toMeasuredLattice.X) :
    (h.stageFactor p).b (h.W.modularAction g z) ((h.localAction p).actOnChains g n) = (h.stageFactor p).b z n :=
  StageEquivariance.pairing_action_invariant h p g z n

theorem dist_nu_eq_dist_centered {x x' : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    dist ((h.stageFactor p).nu2 (h.W.F x)) ((h.stageFactor p).nu2 (h.W.F x')) = dist (h.W.F x).center2 (h.W.F x').center2 :=
  StageEquivariance.dist_nu_eq_dist_centered h p hx hx'

theorem gram_centered_le_pairing (y z : h.W.M.F) : pairing2 y.center2 z.center2 ≤ (h.stageFactor p).b y ((h.stageFactor p).nu2 z) :=
  StageEquivariance.gram_centered_le_pairing h p y z

theorem gram_centered_le_reduce (y z : h.W.M.F) : pairing2 y.center2 z.center2 ≤ pairing2 (h.restrictValue p y).center2 (h.restrictValue p z).center2 :=
  StageEquivariance.gram_centered_le_reduce h p y z

theorem reduce_add_defect_identity (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) {R : ℝ} (hR : 0 < R) :
    dist (h.restrictValue p (y ⊞₂ z)) (h.restrictValue p y ⊞₂ h.restrictValue p z) ^ 2 +
        2 * (pairing2 (h.restrictValue p y).center2 (h.restrictValue p z).center2 - pairing2 y.center2 z.center2) = 8 * R * h.reductionDefectTerm p y z R :=
  ReductionDefects.reduce_add_defect_identity h p hy hz hR

theorem exists_approximants_reduction_bounds {supportedSet : ℝ} (hB : h.BoxDefectLowerBound supportedSet) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : Place2 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.isFiniteBasic (y' ⊞₂ z') ∧ IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.negativeDegreeIntegral (y' ⊞₂ z') ≤ B + B' + supportedSet * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (Place2 L), ∑ q ∈ T, f q * h.logPrimeWeight q ≤ B + B' + supportedSet * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.restrictValue q (y' ⊞₂ z')) (h.restrictValue q y' ⊞₂ h.restrictValue q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.restrictValue q y') (h.restrictValue q z') ^ 2 + 8 * S * f q :=
  ReductionDefects.exists_approximants_reduction_bounds h hB hy hz hδ hR hR'

end LocalExpansionData

end ZeroEstimates.Field
