/- Reading edition
Collects basic facts for local point data, including unit mass, nonnegative prime weights,
the empty datum, pairing Lipschitz bounds, support lemmas, and norm bounds for fixed
projections.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.E.EventualBoxDefectLowerBound
public import P.AuxiliaryBounds.G.GeneratedApproximantsAndPolarCorrections
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
public import P.AuxiliaryBounds.G.GridDiscretizationOfFinitePoints
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals
import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace GaloisBounds2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mass_eq_one (h : Ext L) : mass2 (h.W.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass

theorem weight_nonneg2 (h : Ext L) (p : Place2 L) : 0 ≤ h.logPrimeWeight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def emptyPointData (h : LocalExpansionData L) : h.LocalPointData := ⟨∅, fun _ => ImportedChain.o, fun p => (h.stageFactor p).height_origin⟩

theorem adjustedD_empty_eq_height (h : LocalExpansionData L) (y : h.W.M.F) : h.adjustedD (emptyPointData h) y = h.negativeDegreeIntegral y := by
  simp [LocalExpansionData.adjustedD, emptyPointData]

theorem abs_sub_b_le_dist_mul_dist_of_volume_zero (h : LocalExpansionData L) (p : Place2 L) (y y' : h.W.M.F) (n : (h.stageFactor p).T.toMeasuredLattice.X)
    (hn : (h.stageFactor p).volume3 n = 0) :
    |(h.stageFactor p).b y n - (h.stageFactor p).b y' n| ≤ dist y y' * dist n ImportedChain.o := by
  have key := ((h.stageFactor p).center_properties y y').2.2.2.2 n ImportedChain.o hn (h.stageFactor p).height_origin
  simp only [(h.stageFactor p).busemann_origin, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le (mass_eq_one h.toExt) y y') dist_nonneg)

theorem adjustedD_le_of_height_le (h : LocalExpansionData L) (ν : h.LocalPointData) (y y' : h.W.M.F) (K : ℝ) (hK : h.negativeDegreeIntegral y' ≤ h.negativeDegreeIntegral y + K) :
    h.adjustedD ν y' ≤ h.adjustedD ν y + K + dist y' y * h.supportWeight ν := by
  unfold LocalExpansionData.adjustedD LocalExpansionData.supportWeight
  have key : ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := abs_sub_b_le_dist_mul_dist_of_volume_zero h p y y' (ν.n p) (ν.volume3 p)
    rw [dist_comm y y'] at hb
    have hw := weight_nonneg2 h.toExt p
    calc h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p) - h.logPrimeWeight p * (h.stageFactor p).b y' (ν.n p)
        = h.logPrimeWeight p * ((h.stageFactor p).b y (ν.n p) - (h.stageFactor p).b y' (ν.n p)) := by ring
      _ ≤ h.logPrimeWeight p * (dist y' y * dist (ν.n p) ImportedChain.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by ring
  linarith

theorem supportedOn_mono3 {h : Ext L} {K K' : Finset CoordSlot} {x : h.W.M.F} (hK : K ⊆ K') (hx : SupportedOn K x) :
    SupportedOn K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem supportedOn_centered {h : Ext L} {K : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn K x) : SupportedOn K x.center2 := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  simp only [Filtration2.center2, EquivariantModel.actOn_shift, EquivariantModel.degree_actOn, e]

theorem supportedOn_add {h : Ext L} {K K' : Finset CoordSlot} {x x' : h.W.M.F} (hx : SupportedOn K x) (hx' : SupportedOn K' x') :
    SupportedOn (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := supportedOn_mono3 Finset.subset_union_left hx g I' hg hd
  have e' := supportedOn_mono3 Finset.subset_union_right hx' g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e e' ⊢
  rw [EquivariantModel.actOn_add, e, e']

theorem norm_fixedProj_le (h : Ext L) (y : h.W.M.F) : norm2 (fixedProj y) ≤ norm2 y := by
  obtain ⟨hN, hYAux, -⟩ := h.polar_part_decomposition y
  have hip := (h.fixed_polar_iff_fixed_proj_eq_zero (h.normalizedFiltration y)).1 hN _ (h.fixed_proj_properties y y 0 1).1
  have hsq := normOf_box_sq (h.normalizedFiltration y) (fixedProj y)
  rw [← hYAux, hip] at hsq
  nlinarith [normOf_nonneg (fixedProj y), normOf_nonneg y, sq_nonneg (norm2 (h.normalizedFiltration y))]

theorem norm_fixedProj_le_add_dist (h : Ext L) (u u' : h.W.M.F) : norm2 (fixedProj u) ≤ norm2 (fixedProj u') + dist u u' :=
  EquivariantPartitions.norm_global_proj_le_add_dist u u'

end GaloisBounds2

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_thresholdProjectionBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.thresholdProjectionBound supportedSet := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_polar_correction
  obtain ⟨boxThreshold, hBoxEstimate⟩ := h.box_estimate_of_components
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set cardFactor : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with hConstDef
  have hEightLeCardFactor : 8 ≤ cardFactor := by nlinarith
  set boxConstant := max boxThreshold 0 with hPosPartDef
  have hBoxConstantNonneg : 0 ≤ boxConstant := le_max_right _ _
  have hB0 : h.BoxDefectLowerBound boxConstant := hBoxEstimate boxConstant (le_max_left _ _)
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (cardFactor + 1)) / Real.log 2 with hMDef
  have hLogFactorNonneg : 0 ≤ Real.log (8 * (cardFactor + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := boxConstant * (cardFactor + 1) * M + |c0| / Real.log 2 with hKEq
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * cardFactor + 3 + K, fun supportedSet hConstantLarge => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value cardFactor boxConstant M K
  have hm := GaloisBounds2.mass_eq_one h.toExt
  have hRNonneg : 0 ≤ R := by linarith
  set projNorm := norm2 (fixedProj y) with hEqDef
  have hProjNormNonneg : 0 ≤ projNorm := normOf_nonneg _
  have hProjNormLeR : projNorm ≤ R :=
    (GaloisBounds2.norm_fixedProj_le h.toExt y).trans (GenericFiberSampling.norm_le_of_bounded2 hm hRNonneg hy.range)
  obtain ⟨φ, J, hPhiEq, hPhiAux, hJSpec, hJNonneg, hMemR, hN, hPhiJSpec⟩ := hc0 y I₀ hy.mean
  rw [← hEqDef] at hMemR hPhiJSpec
  set ε := δ / 8 with hDeltaDef4
  have hε : 0 < ε := by positivity
  set radius := cardFactor * R + 2 * ε with hRPrimeDef
  obtain ⟨yr, hYrMem, hYrBound, hYrDist, hYrHeight, hYrSpec⟩ :=
    GridDiscretization.exists_gridBounded_approx h.toExt (R' := radius) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨pt, hPtMem, hPtBound, hPtDist, hPtHeight, hPtSpec⟩ :=
    GridDiscretization.exists_gridBounded_approx h.toExt (R' := radius) hε hPhiEq hMemR (by nlinarith) hJSpec
  have hEpsLeRadius : ε ≤ radius := by nlinarith
  clear_value projNorm ε radius
  have hBoxBound := hB0 yr pt ε radius hε hEpsLeRadius hYrMem hPtMem hYrBound hPtBound (GaloisBounds2.emptyPointData h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, GaloisBounds2.adjustedD_empty_eq_height] at hBoxBound
  set z := yr ⊞₂ pt with hzDef
  have hZMem : h.isFiniteBasic z := h.is_finite_basic_box hYrMem hPtMem
  have hZBound : IsBoundedBy z (2 * radius) := IsBoundedBy.box_same_radius ⟨hYrBound.2.1, hYrBound.2.2⟩ ⟨hPtBound.2.1, hPtBound.2.2⟩
  have hYrFirstMomentLe : |yr.mean2| ≤ 2 * ε := by
    have e := Filtration2.abs_degree_sub_le_dist hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have hPtFirstMomentLe : |pt.mean2| ≤ 2 * ε := by
    have e := Filtration2.abs_degree_sub_le_dist hm pt φ
    rw [hPhiAux, sub_zero] at e
    linarith
  have hZFirstMomentLe : |z.mean2| ≤ 4 * ε := by
    rw [hzDef, Filtration2.degree_box]
    have := abs_add_le yr.mean2 pt.mean2
    linarith
  have hr := Ext.IsRat.center2 (h := h.toExt) hZMem hZBound
  set x := y ⊞₂ φ with hxDef
  have hxm : x.mean2 = 0 := by rw [hxDef, Filtration2.degree_box, hy.mean, hPhiAux, add_zero]
  have hDistZX : dist z x ≤ 4 * ε := by
    have := dist_box_eq_of_compatible yr pt y φ
    linarith
  have hDistCenteredZX : dist z.center2 x ≤ 4 * ε := ((PrimeCoordinates.dist_truncation_le hm z hxm).1).trans hDistZX
  have hPhiNormLe : norm2 φ ≤ cardFactor * projNorm := GenericFiberSampling.norm_le_of_bounded2 hm (by positivity) hMemR
  have hDistXYEqPhiNorm : dist x y = norm2 φ := by rw [dist_comm]; exact dist_self_box y φ
  have hdist : dist z.center2 y ≤ cardFactor * projNorm + 4 * ε := by
    have := dist_triangle z.center2 x y
    linarith
  have hFixedProjXZero : fixedProj x = 0 := (PrimeCoordinates.fixed_polar_iff_fixed_proj_eq_zero x).1 hN
  have hCenteredProjNormLe : norm2 (fixedProj z.center2) ≤ 4 * ε := by
    have := GaloisBounds2.norm_fixedProj_le_add_dist h.toExt z.center2 x
    rw [hFixedProjXZero, normOf_zero] at this
    linarith
  set Λ := Real.log (2 * R / δ) with hLambdaDef
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hLambdaNonneg : 0 ≤ Λ := hLogTwoPos.le.trans hΛ
  clear_value Λ
  have hTwoEpsLeR : 2 * ε ≤ R := by rw [hDeltaDef4]; linarith
  have hRadiusLe : radius ≤ (cardFactor + 1) * R := by rw [hRPrimeDef]; linarith
  have hRadiusPos : 0 < radius := hε.trans_le hEpsLeRadius
  have hLogRatioLe : Real.log (2 * radius / ε) ≤ Real.log (8 * (cardFactor + 1)) + Λ := by
    rw [hLambdaDef, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * radius / ε = 16 * radius / δ := by rw [hDeltaDef4]; field_simp; ring
      _ ≤ 16 * ((cardFactor + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (cardFactor + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (cardFactor + 1)) ≤ Real.log (8 * (cardFactor + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos]
    exact mul_le_mul_of_nonneg_left hΛ hLogFactorNonneg
  have hL : Real.log (2 * radius / ε) ≤ M * Λ := by
    calc Real.log (2 * radius / ε) ≤ Real.log (8 * (cardFactor + 1)) + Λ := hLogRatioLe
      _ ≤ Real.log (8 * (cardFactor + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [hMDef]; ring
  have hLogRatioNonneg : 0 ≤ Real.log (2 * radius / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hFactorAddOneNonneg : 0 ≤ cardFactor + 1 := by linarith only [hEightLeCardFactor]
  have hRadiusLogProductLe : boxConstant * radius * Real.log (2 * radius / ε) ≤ boxConstant * (cardFactor + 1) * M * (R * Λ) := by
    calc boxConstant * radius * Real.log (2 * radius / ε) ≤ boxConstant * ((cardFactor + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRadiusLe hBoxConstantNonneg) hL hLogRatioNonneg (mul_nonneg hBoxConstantNonneg (mul_nonneg hFactorAddOneNonneg hRNonneg))
      _ = boxConstant * (cardFactor + 1) * M * (R * Λ) := by ring
  have hPtHeightLe : h.negativeDegreeIntegral pt ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * projNorm ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hProjNormNonneg).trans (mul_le_mul_of_nonneg_left hProjNormLeR (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) hRNonneg)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, hPtHeight, hPhiJSpec]
  have hRLambdaNonneg : 0 ≤ R * Λ := mul_nonneg hRNonneg hLambdaNonneg
  have hKLeConstant : K ≤ supportedSet := by linarith only [hConstantLarge, hEightLeCardFactor, hK]
  have hZHeightLe : h.negativeDegreeIntegral z ≤ h.negativeDegreeIntegral y + supportedSet * R * Λ := by
    have e2 : K * (R * Λ) ≤ supportedSet * (R * Λ) := mul_le_mul_of_nonneg_right hKLeConstant hRLambdaNonneg
    have hKProductExpand : K * (R * Λ) = boxConstant * (cardFactor + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [hKEq]; ring
    have : supportedSet * R * Λ = supportedSet * (R * Λ) := by ring
    rw [this]
    linarith only [e2, hKProductExpand, hBoxBound, hYrHeight, hPtHeightLe, hRadiusLogProductLe]
  have hCenteredZHeightLe : h.negativeDegreeIntegral z.center2 ≤ h.negativeDegreeIntegral y + supportedSet * R * Λ := hr.ht.trans hZHeightLe
  have hcR : (2 * cardFactor + 3) * R ≤ supportedSet * R := mul_le_mul_of_nonneg_right (by linarith only [hConstantLarge, hK]) hRNonneg
  have hScaledProjNormLe : cardFactor * projNorm ≤ supportedSet * projNorm := mul_le_mul_of_nonneg_right (by linarith only [hConstantLarge, hK, hEightLeCardFactor]) hProjNormNonneg
  have hEightEpsEqDelta : 8 * ε = δ := by rw [hDeltaDef4]; ring
  refine ⟨z.center2, J, hJNonneg, GaloisBounds2.supportedOn_centered (GaloisBounds2.supportedOn_add hYrDist hPtDist), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * radius = 2 * (cardFactor * R) + 4 * ε := by rw [hRPrimeDef]; ring
      linarith only [e, hZFirstMomentLe, hcR, hEightEpsEqDelta, hδ1, hR]
    · linarith only [hy.ht, hZHeightLe]
  · linarith only [hdist, hScaledProjNormLe, hEightEpsEqDelta, hε]
  · linarith only [hCenteredProjNormLe, hEightEpsEqDelta, hε]
  · intro ν
    exact GaloisBounds2.adjustedD_le_of_height_le h ν y z.center2 _ hCenteredZHeightLe

end LocalExpansionData


end ZeroEstimates.Field
