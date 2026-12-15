/- Reading edition
Combines centered Gram identities and a box defect lower bound to construct rational
filtration approximants with controlled height, reduction errors and weighted total
defect.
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
import P.Auxiliary.B.BoxMidpointGramIdentities
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.ReductionDefects
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) (p : Place2 L) {y z : h.W.M.F}

theorem unit_mass_eq_one : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans h.W.mass

theorem mass_res_unit_eq_one (q : Place2 L) : AuxiliaryTheory.mass2 ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  FiniteRankModel.lattice_unitDim_eq.trans (h.A.res q.1.P).mass

theorem dist_sq_eq_norm_sq_sub_inner {X : Type*} [MetricSpace X] [MetricCone X] (a b : X) :
    dist a b ^ 2 = norm2 a ^ 2 + norm2 b ^ 2 - 2 * pairing2 a b := by
  unfold pairing2; ring

theorem reduce_add_centered_gram_identity (q : Place2 L) (y z : h.W.M.F) :
    dist (h.restrictValue q (y ⊞₂ z)) (h.restrictValue q y ⊞₂ h.restrictValue q z) ^ 2 +
        2 * (pairing2 (h.restrictValue q y).center2 (h.restrictValue q z).center2 - pairing2 y.center2 z.center2) =
      2 * (norm2 (h.restrictValue q y ⊞₂ h.restrictValue q z).center2 ^ 2 -
        pairing2 (h.restrictValue q (y ⊞₂ z)).center2 (h.restrictValue q y ⊞₂ h.restrictValue q z).center2) := by
  have hW := unit_mass_eq_one h
  have hR := mass_res_unit_eq_one h q
  obtain ⟨m1, n1⟩ := ReductionCompatibility3.degree_reduce h q y
  obtain ⟨hMeasureEq2, hHouseNonneg3⟩ := ReductionCompatibility3.degree_reduce h q z
  obtain ⟨hMomentEq, hReduceSpec⟩ := ReductionCompatibility3.degree_reduce h q (y ⊞₂ z)
  have mv : (h.restrictValue q y ⊞₂ h.restrictValue q z).mean2 = y.mean2 + z.mean2 := by rw [Filtration2.degree_box, m1, hMeasureEq2]
  have hMomentAdd : (h.restrictValue q (y ⊞₂ z)).mean2 = y.mean2 + z.mean2 := by rw [hMomentEq, Filtration2.degree_box]
  have hNormSqYZ := MetricCone2.normOf_box_sq y z
  have hNormSqReduced := MetricCone2.normOf_box_sq (h.restrictValue q y) (h.restrictValue q z)
  rw [n1, hHouseNonneg3] at hNormSqReduced
  simp only [Filtration2.inner_truncation hR, Filtration2.inner_truncation hW, Filtration2.normOf_truncation_sq hR, mv, hMomentAdd, m1, hMeasureEq2]
  rw [dist_sq_eq_norm_sq_sub_inner, hReduceSpec, hNormSqYZ]
  linear_combination -hNormSqReduced

theorem reduce_add_defect_identity (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) {R : ℝ} (hR : 0 < R) :
    dist (h.restrictValue p (y ⊞₂ z)) (h.restrictValue p y ⊞₂ h.restrictValue p z) ^ 2 +
        2 * (pairing2 (h.restrictValue p y).center2 (h.restrictValue p z).center2 - pairing2 y.center2 z.center2) = 8 * R * h.reductionDefectTerm p y z R := by
  rw [reduce_add_centered_gram_identity, LocalExpansionData.reductionDefectTerm]
  field_simp
  ring

theorem dist_sq_reduce_eval_le (q : Place2 L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.restrictValue q y) (h.restrictValue q z) ^ 2 +
      2 * (pairing2 (h.restrictValue q y).center2 (h.restrictValue q z).center2 - pairing2 y.center2 z.center2) := by
  obtain ⟨m1, n1⟩ := ReductionCompatibility3.degree_reduce h q y
  obtain ⟨hMeasureEq2, hHouseNonneg3⟩ := ReductionCompatibility3.degree_reduce h q z
  rw [Filtration2.inner_truncation (mass_res_unit_eq_one h q), Filtration2.inner_truncation (unit_mass_eq_one h), m1, hMeasureEq2]
  unfold pairing2
  rw [n1, hHouseNonneg3]
  ring

theorem reduction_defect_bounds (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.reductionDefectTerm p y z R ∧
      dist (h.restrictValue p (y ⊞₂ z)) (h.restrictValue p y ⊞₂ h.restrictValue p z) ^ 2 ≤ 8 * R * h.reductionDefectTerm p y z R ∧
        dist y z ^ 2 ≤ dist (h.restrictValue p y) (h.restrictValue p z) ^ 2 + 8 * R * h.reductionDefectTerm p y z R := by
  have e := reduce_add_defect_identity h p hy hz hR
  have i := StageEquivariance.gram_centered_le_reduce h p y z
  have d := dist_sq_reduce_eval_le h p y z
  have s := sq_nonneg (dist (h.restrictValue p (y ⊞₂ z)) (h.restrictValue p y ⊞₂ h.restrictValue p z))
  have hScaledNonneg : 0 ≤ 8 * R * h.reductionDefectTerm p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 hScaledNonneg, by linarith, by linarith⟩

theorem height_nonneg29 (hy : h.isFiniteBasic y) : 0 ≤ h.negativeDegreeIntegral y := by
  unfold Ext.negativeDegreeIntegral
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.frobeniusFamilyScore_nonpos _ (hy.2 a)

theorem is_finite_basic_merge (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) : h.isFiniteBasic (y ⊞₂ z) :=
  ⟨Filtration2.merge_finite_range hy.1 hz.1, Filtration2.merge_step_mem (𝒟 := {U | h.W.Generated U})
    (fun s hs hsub => FiniteRankModel.generated_sSup hs hsub) (fun s hs hsub => FiniteRankModel.generated_sInf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem grid_bounded_of_discrete_bounded {x : h.W.M.F} {δ r S : ℝ} (hx : IsDiscreteBounded x δ r) (hr : r ≤ S) : GridBounded x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def emptyPointData : h.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun q => (h.stageFactor q).height_origin⟩

theorem adjustedD_empty_eq_height2 (x : h.W.M.F) : h.adjustedD (emptyPointData h) x = h.negativeDegreeIntegral x := by
  simp [LocalExpansionData.adjustedD, emptyPointData]

theorem exists_approximants_reduction_bounds {supportedSet : ℝ} (hB : h.BoxDefectLowerBound supportedSet) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : Place2 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.isFiniteBasic (y' ⊞₂ z') ∧ IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.negativeDegreeIntegral (y' ⊞₂ z') ≤ B + B' + supportedSet * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (Place2 L), ∑ q ∈ T, f q * h.logPrimeWeight q ≤ B + B' + supportedSet * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.restrictValue q (y' ⊞₂ z')) (h.restrictValue q y' ⊞₂ h.restrictValue q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.restrictValue q y') (h.restrictValue q z') ^ 2 + 8 * S * f q := by
  have hW := unit_mass_eq_one h
  have hRNonneg : 0 ≤ R := hy.range.radius_nonneg2 hW
  have hS : 0 < S := by linarith
  obtain ⟨y', hyPartition, my, hScaledY, hyBound, -⟩ := ExtHeight.discretize hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', hzPartition, hzVanishes, hzStable, hzDist, -⟩ := ExtHeight.discretize hz hδ (le_refl (R' + 2 * δ))
  have fb := is_finite_basic_merge h hyPartition hzPartition
  have key : ∀ s : Finset (Place2 L), h.negativeDegreeIntegral (y' ⊞₂ z') + ∑ q ∈ s, h.logPrimeWeight q * h.reductionDefectTerm q y' z' S ≤
      h.negativeDegreeIntegral y' + h.negativeDegreeIntegral z' + supportedSet * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) hyPartition hzPartition (grid_bounded_of_discrete_bounded h my hR) (grid_bounded_of_discrete_bounded h hzVanishes hR')
      (emptyPointData h) s (by intro _ _ _ hq; simp [emptyPointData] at hq)
    simpa only [adjustedD_empty_eq_height2] using k
  refine ⟨y', z', fun q => h.reductionDefectTerm q y' z' S, hyBound, hzDist, fb, ?_, ?_, fun q => (reduction_defect_bounds h q hyPartition hzPartition hS).1,
    ?_, fun q => (reduction_defect_bounds h q hyPartition hzPartition hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box hzVanishes.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := height_nonneg29 h fb
    have e : ∑ q ∈ T, h.reductionDefectTerm q y' z' S * h.logPrimeWeight q = ∑ q ∈ T, h.logPrimeWeight q * h.reductionDefectTerm q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end ZeroEstimates.Field.ReductionDefects
