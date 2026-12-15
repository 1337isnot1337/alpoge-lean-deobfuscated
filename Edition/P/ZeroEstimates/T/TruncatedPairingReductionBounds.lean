/- Reading edition
Upper-bounds the truncated local pairing at infinity minus degree plus finite-place error
sums by the Gram pairing of reduced filtrations for saturated families and saturated
filtrations.
-/

module
public import P.ZeroEstimates.R.ReducedDegreeJetDefectInequalities
public import P.ZeroEstimates.T.TruncatedLocalPairingReductionBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.S.SaturatedFiltrationApproximation
public import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem sub_degree_add_sum_local_defect_le_gram {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) (V : Finset (OnePoint (algClosureZMod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - 𝔟.degree4 + ∑ x ∈ V, Z.localDefect2 𝔟 x q ≤
      pairing2 (Filtration2.indicator2 ((Z.reducedSaturatedFamily 𝔟).eval2 p)) (Z.restrictValue y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.reduced_saturated_family_spec h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with hgDef
  have hg : g.det = 1 := by simp [hgDef, Matrix.det_fin_two]
  have hgx : g.map ι = chartMatrix OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgDef, chartMatrix]
  have hToFEqChartInfty : toF g = chartMatrix (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgDef, chartMatrix, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.family_truncatedLocalPairing_le h hg hgx hy (q := q') (le_max_right _ _)
  rw [hToFEqChartInfty] at hG
  classical
  have hB := Z.degree_add_sum_local_defect_le h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.localDefect2 𝔟 x q ≤ ∑ x ∈ V, Z.localDefect2 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.local_defect_monotone h x (le_max_left _ _)
  have hChartInftyDetNeZero : (chartMatrix (OnePoint.infty : OnePoint (algClosureZMod P))).det ≠ 0 := by
    rw [det_chartMatrix]; exact one_ne_zero
  let D : Data2 R 1 :=
    { g := fun _ => chartMatrix OnePoint.infty
      det := fun _ => hChartInftyDetNeZero
      pairwise_first_rows_independent := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.restrictValue y
      R := fun _ => n
      int := fun _ => Z.isIntegerStep_reduce hy }
  have hD := D.familyScore_le_inner hfd hp
  rw [supportFiltration_eval_one D p hp] at hD
  have hPairingDiffEq : D.familyScore (Z.reducedSaturatedFamily 𝔟) =
      (Z.reducedSaturatedFamily 𝔟).truncatedLocalPairing (chartMatrix OnePoint.infty) (Z.restrictValue y) n - (Z.reducedSaturatedFamily 𝔟).degree4 := by
    simp [Data2.familyScore, D]
  rw [hPairingDiffEq] at hD
  linarith

theorem filtration_truncated_pairing_le_gram (c : SaturatedFiltration M) {y : M.F} {n : ℕ} (hy : IsIntegerStep y n) (V : Finset (OnePoint (algClosureZMod P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    c.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - c.degree4 + ∑ x ∈ V, Z.filtrationDefect c x q ≤ pairing2 (Z.restrictValue y) (Z.filtrationFiber c p) := by
  have hg : (chartMatrix (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y n - if a < 0 then y.mean2 else 0 :=
    DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y n)
      (by rw [DataLemmas.truncated_local_pairing_const hg hy, FiltrationCost.gram_indicator_bot])
      (by rw [DataLemmas.truncated_local_pairing_const hg hy, Filtration2.inner_indicator_top])
  have hD : MeasureTheory.Integrable fun a => (c.step a).degree4 := StepIntegrability.integrable_step_degree c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.localDefect2 (c.step a) x q :=
    fun x _ => Z.integrable_jetDefect c x q
  obtain ⟨hG, hip⟩ := DataLemmas.inner_eq_integral_centered_step (Z.filtrationFiber c p) (Z.restrictValue y)
  have hm : (Z.restrictValue y).mean2 = y.mean2 := (Z.degree_reduce y).1
  have hStepEq : ∀ a, (Z.filtrationFiber c p).step a = (Z.reducedSaturatedFamily (c.step a)).eval2 p := fun a => by
    simp only [filtrationFiber, SaturatedFiltration.eval2, IsFiltration.toFiltration_step, reduceSaturatedFiltration]
  have hStepPairingDiff : ∀ a, ((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y n - if a < 0 then y.mean2 else 0) -
      (c.step a).degree4 + ∑ x ∈ V, Z.localDefect2 (c.step a) x q ≤
      pairing2 (Filtration2.indicator2 ((Z.filtrationFiber c p).step a)) (Z.restrictValue y) - if a < 0 then (Z.restrictValue y).mean2 else 0 := by
    intro a
    have h := Z.sub_degree_add_sum_local_defect_le_gram (c.deg a) hy V hV q hp
    rw [hStepEq a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.localDefect2 (c.step a) x q = ∑ x ∈ V, Z.filtrationDefect c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [inner_comm]
  calc c.truncatedLocalPairing (chartMatrix OnePoint.infty) y n - c.degree4 + ∑ x ∈ V, Z.filtrationDefect c x q
      = ∫ a, (((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y n - if a < 0 then y.mean2 else 0) -
          (c.step a).degree4 + ∑ x ∈ V, Z.localDefect2 (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have hPairingEqIntegral : c.truncatedLocalPairing (chartMatrix OnePoint.infty) y n =
            ∫ a, ((c.step a).truncatedLocalPairing (chartMatrix OnePoint.infty) y n - if a < 0 then y.mean2 else 0) := rfl
        have hDegreeIntegral : c.degree4 = ∫ a, (c.step a).degree4 := rfl
        rw [e1, e2, hsum, hPairingEqIntegral, hDegreeIntegral]
    _ ≤ ∫ a, (pairing2 (Filtration2.indicator2 ((Z.filtrationFiber c p).step a)) (Z.restrictValue y) - if a < 0 then (Z.restrictValue y).mean2 else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG hStepPairingDiff
    _ = pairing2 (Z.filtrationFiber c p) (Z.restrictValue y) := hip.symm

end ReductionData6

end ZeroEstimates.Field
