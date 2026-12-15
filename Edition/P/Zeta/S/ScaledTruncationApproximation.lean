/- Reading edition
Bounds the distance introduced by truncating and normalizing a rescaled element near a
bounded target, then constructs a finite basic integer-step approximation with controlled
degree and error.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
public import P.ZeroEstimates.P.ProjectiveRepresentativesAndGenericFibers
public import P.ZeroEstimates.P.ProjectiveRowZerosAndPrimeExclusions
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.PrimeCoordinates.C.ChartSupportFrobeniusData
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.PrimeCoordinates.T.ThreePointIntegralFiberApproximation
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FiberTransferBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem truncate_smul_eq_self_of_bounded3 {A : ArithmeticModel} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hTPos : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hTPos, neg_mul, div_mul_cancel₀ _ hTPos.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hTPos

theorem dist_truncate_smul_le {A : ArithmeticModel} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).truncate2 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncate_smul_eq_self_of_bounded3 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem dist_normalize_trunc_smul_le3 {A : ArithmeticModel} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (A.M.Sub Unit) = 1 := mass_sub_eq_one A
  have hDistLeOne : dist ((t • x).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := dist_truncate_smul_le ht hu hud
  have h3 := dist_triangle (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0))]

theorem exists_finiteBasic_integerStep_approx (w : ZeroEstimates.Setup2) {x u : w.A.M.F} (hx0 : x.mean2 = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) (ha : w.PathApproximation x G D e) :
    ∃ roundedPoint : w.A.M.F, w.A.isFiniteBasic roundedPoint ∧ LocalModels.IsIntegerStep roundedPoint (2 * R + 2) ∧ w.d.D roundedPoint ≤ t * D ∧
      dist roundedPoint (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  obtain ⟨a, hARat, hae⟩ := ha
  have hSmulRat := IsRat.smul w.additionLawsExistIff hARat t
  have hc := IsRat.truncate2 w.additionLawsExistIff hSmulRat (R : ℝ≥0)
  set y := (t • a).truncate2 (R : ℝ≥0) with hy
  have hAbsFirstMomentLeR : |y.mean2| ≤ R := by
    have h1 := Filtration2.abs_firstMoment_le_norm_of_mass_one hm y
    have h2 := Filtration2.SupportedIn.norm_le_of_boundedBy (Filtration2.truncate_supportedIn (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.center2 (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨roundedPoint, hApproxSpec, hSpec15, hApproxAux, hDist11, -⟩ :=
    IsRat.discretize w.additionLawsExistIff hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : LocalModels.IsIntegerStep roundedPoint (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := hSpec15
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨roundedPoint, hApproxSpec, hint, hApproxAux, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).truncate2 (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := dist_truncate_smul_le ht hu hud
    linarith [dist_triangle y ((t • x).truncate2 (R : ℝ≥0)) (t • x)]
  have hSmulFirstMomentZero : (t • x).mean2 = 0 := by rw [Filtration2.degree_smul, hx0, mul_zero]
  have hyc : dist y y.center2 ≤ |y.mean2| := by
    have h1 := Filtration2.dist_sq_eq_truncation_add_degree hm y y.center2
    rw [Filtration2.truncation_idempotent hm, Filtration2.degree_truncation hm, dist_self, sub_zero] at h1
    have h2 : dist y y.center2 ^ 2 ≤ |y.mean2| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have hAbsFirstMomentLeDist : |y.mean2| ≤ dist y (t • x) := by
    have := Filtration2.abs_degree_sub_le_dist hm y (t • x)
    rwa [hSmulFirstMomentZero, sub_zero] at this
  have := dist_triangle roundedPoint y.center2 (t • x)
  have := dist_triangle y.center2 y (t • x)
  linarith [dist_comm y y.center2]

end ZetaTheory.FiberTransferBounds
