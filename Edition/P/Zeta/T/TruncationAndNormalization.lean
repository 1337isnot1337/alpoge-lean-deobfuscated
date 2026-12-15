/- Reading edition
Shows truncation fixes bounded elements and normalization moves integer step elements by
at most one, then builds a nearby integer step approximant of a scaled path approximable
element.
-/

module
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.WittInputsSetup

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

private theorem truncate_of_bounded {w : ZeroEstimates.Setup2} {u : w.A.M.F} {R : ℕ} (hu : IsBoundedBy u (R : ℝ)) :
    u.truncate2 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem dist_normalize_le {w : ZeroEstimates.Setup2} {u x : w.A.M.F} {R : ℕ} (hu : LocalModels.IsIntegerStep u R) {e : ℝ}
    (hDistUXLe : dist u x ≤ e) : dist u (LocalModels.normalizeTrunc R x) ≤ e + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hDistLeOne : dist (x.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R x) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.truncate2 (R : ℝ≥0)) ≤ e := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul u x
    rw [truncate_of_bounded (ZeroEstimates.bounded_of_integerStep2 hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hDistUXLe
  linarith [dist_triangle u (x.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R x)]

theorem exists_integer_step_of_path_approximation {w : ZeroEstimates.Setup2} {x : w.A.M.F} {ρ B o : ℝ} (h : w.PathApproximation x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, LocalModels.IsIntegerStep z R ∧ w.A.isFiniteBasic z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (LocalModels.normalizeTrunc R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  obtain ⟨y, hy, hyx⟩ := h
  have hOneLeT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hTPos : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg hTPos.le ho
  have hScaledRadiusLeR : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, hUSpec, hD, hdist, -⟩ := IsRat.discretize w.additionLawsExistIff (hy.smul w.additionLawsExistIff t) (δ := 1)
    (R' := (R : ℝ)) one_pos hScaledRadiusLeR
  have hz : LocalModels.IsIntegerStep u R := by
    obtain ⟨hs, hr⟩ := hUSpec
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have hDistUSmulX : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := dist_normalize_le hz hDistUSmulX
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end ZetaTheory.IsAdmissibleZeta.WittInputsSetup
