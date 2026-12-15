/- Reading edition
Shows that site reduction preserves opposite filtration pairs and step cancellation,
bounds the reduced Gram pairing by the negated opposite pairing, and distributes reduction
over cancelling box sums.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.Zeta.B.BoolIndicatorPairingAndHeight
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.S.SaturatedGradedFamilyReduction
public import P.ZeroEstimates.E.EntropyErrorDistanceBounds
public import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.OppositeReductionProperties
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem gram_reduce_le_neg_gram_opposite {u u' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (y : h.W.M.F) : pairing2 (S.reduce2 u) (S.reduce2 y) ≤ -pairing2 u' y := by
  have hu0 := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu
  have hUPrimeSpec := Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hu'
  have hmM : mass2 (h.W.M.Sub Unit) = 1 := S.stageFactor.mass_eq_one
  have hMassOne : mass2 (S.R.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact S.res.residueMass
  have hReducedMomentZero : (S.res.restrictValue u).mean2 = 0 := (ReductionData6.degree_reduce S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, pairing2 (Filtration2.indicator2 (S.res.red U)) (S.res.restrictValue u) ≤ -pairing2 (Filtration2.indicator2 U) u' := by
    intro U
    have e := b_nu_boolIndicator_eq_gram_centered S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' hTopNegCompatible (S.stageFactor.nu2 (Filtration2.indicator2 U)) (S.stageFactor.center_properties (Filtration2.indicator2 U) (Filtration2.indicator2 U)).2.1
    have hStageFactorSpec := (S.stageFactor.inner_le_busemann (h.W.F x') (Filtration2.indicator2 U)).1
    have c1 := Filtration2.inner_truncation hMassOne (S.res.restrictValue (h.W.F x)) (Filtration2.indicator2 (S.res.red U))
    have c2 := Filtration2.inner_truncation hmM (h.W.F x') (Filtration2.indicator2 U)
    rw [hReducedMomentZero, zero_mul, sub_zero] at c1
    rw [hUPrimeSpec, zero_mul, sub_zero] at c2
    rw [inner_comm (Filtration2.indicator2 (S.res.red U)), inner_comm (Filtration2.indicator2 U)]
    change S.stageFactor.b (h.W.F x) (S.stageFactor.nu2 (Filtration2.indicator2 U)) + S.stageFactor.b (h.W.F x') (S.stageFactor.nu2 (Filtration2.indicator2 U)) ≤ 0 at hl
    linarith
  have ftop : pairing2 (Filtration2.indicator2 (S.res.red ⊤)) (S.res.restrictValue u) = 0 := by
    rw [S.res.red_top, Filtration2.inner_indicator_top, hReducedMomentZero]
  have hNegGramTopZero : -pairing2 (Filtration2.indicator2 (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [Filtration2.inner_indicator_top, hUPrimeSpec, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → pairing2 (S.res.restrictValue u) (S.res.restrictValue z) ≤ -pairing2 u' z := by
    intro z hz
    have e1 : Filtration2.integratedDegree (fun T => pairing2 (Filtration2.indicator2 T) (S.res.restrictValue u)) (S.res.restrictValue z) =
        Filtration2.integratedDegree (fun T => pairing2 (Filtration2.indicator2 (S.res.red T)) (S.res.restrictValue u)) z := by
      unfold Filtration2.integratedDegree
      simp only [ReductionData6.step_reduce, S.res.red_top]
    have e2 : Filtration2.integratedDegree (fun T => -pairing2 (Filtration2.indicator2 T) u') z = -Filtration2.integratedDegree (fun T => pairing2 (Filtration2.indicator2 T) u') z := by
      unfold Filtration2.integratedDegree
      have hr : ∀ a : ℝ, -pairing2 (Filtration2.indicator2 (z.step a)) u' - -pairing2 (Filtration2.indicator2 ⊤) u' =
          -(pairing2 (Filtration2.indicator2 (z.step a)) u' - pairing2 (Filtration2.indicator2 ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := FiltrationCost.integratedDegree_le_of_step_le (f := fun T => pairing2 (Filtration2.indicator2 (S.res.red T)) (S.res.restrictValue u))
      (g := fun T => -pairing2 (Filtration2.indicator2 T) u')
      (by simp only [ReductionData6.red_bot, Filtration2.indicator_bot, gram_zero_left4])
      (by simp only [Filtration2.indicator_bot, gram_zero_left4, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, hNegGramTopZero, sub_zero]; exact pt (z.step a))
    rw [inner_comm (S.res.restrictValue u), Filtration2.inner_eq_indicator_extension, e1, inner_comm u', Filtration2.inner_eq_indicator_extension, ← e2]
    exact hm
  show pairing2 (S.res.restrictValue u) (S.res.restrictValue y) ≤ -pairing2 u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm2 u + norm2 u' + 1 with hK
  have hK0 : 0 < K := by have := normOf_nonneg u; have := normOf_nonneg u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp Filtration2.dense_finite_range y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have hDistNonneg : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := ZeroEstimates.inner_sub_le_norm_mul_dist (S.res.restrictValue y) (S.res.restrictValue y₀) (S.res.restrictValue u)
  have hdr : dist (S.res.restrictValue y) (S.res.restrictValue y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact ReductionData6.reduceFiltration_dist_le S.res y y₀
  rw [(ReductionData6.degree_reduce S.res u).2] at h1
  have h2 := ZeroEstimates.inner_sub_le_norm_mul_dist y y₀ u'
  rw [dist_comm y y₀] at h2
  have hNormUNonneg := normOf_nonneg u
  have h3 : dist (S.res.restrictValue y) (S.res.restrictValue y₀) * norm2 u ≤ dist y₀ y * norm2 u := mul_le_mul_of_nonneg_right hdr hNormUNonneg
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [inner_comm (S.res.restrictValue u) (S.res.restrictValue y), inner_comm (S.res.restrictValue u) (S.res.restrictValue y₀)] at *
  rw [inner_comm u' y, inner_comm u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * norm2 u + dist y₀ y * norm2 u' + dist y₀ y := by rw [hK]; ring
  have hReducedGramDiffLe : pairing2 (S.res.restrictValue y) (S.res.restrictValue u) - pairing2 (S.res.restrictValue y₀) (S.res.restrictValue u) ≤
      dist (S.res.restrictValue y) (S.res.restrictValue y₀) * norm2 u := h1
  have h2' : pairing2 y u' - pairing2 y₀ u' ≤ dist y₀ y * norm2 u' := h2
  have hReducedGramBaseLe : pairing2 (S.res.restrictValue y₀) (S.res.restrictValue u) ≤ -pairing2 y₀ u' := h0
  have s1 : pairing2 (S.res.restrictValue y) (S.res.restrictValue u) ≤ pairing2 (S.res.restrictValue y₀) (S.res.restrictValue u) + dist y₀ y * norm2 u := by
    linarith [hReducedGramDiffLe, h3]
  have s2 : -pairing2 y₀ u' ≤ -pairing2 y u' + dist y₀ y * norm2 u' := by linarith [h2']
  have hDistNormSumLeEps : dist y₀ y * norm2 u + dist y₀ y * norm2 u' ≤ ε := by linarith [h4, h5, hDistNonneg]
  show pairing2 (S.res.restrictValue y) (S.res.restrictValue u) ≤ -pairing2 y u' + ε
  linarith [s1, s2, hDistNormSumLeEps, hReducedGramBaseLe]

theorem isOpposite_reduce {u u' : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u') :
    Filtration2.IsOpposite (S.reduce2 u) (S.reduce2 u') := by
  have hReducedGramUPrimeLe : pairing2 (S.res.restrictValue u) (S.res.restrictValue u') ≤ -pairing2 u' u' := gram_reduce_le_neg_gram_opposite S hu hu' hTopNegCompatible u'
  have hk := (hTopNegCompatible.compatible_iff_inner_add_eq_zero u').1 hTopNegCompatible.compatible_right
  unfold ReductionData6.restrictValue at hReducedGramUPrimeLe
  have key := (Filtration2.inner_le_map_and_norm_map (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top u u').1
  have e : pairing2 (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top u)
      (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top u') = pairing2 u u' := by
    rw [inner_comm u' u] at hk
    linarith
  show Filtration2.IsOpposite (S.res.restrictValue u) (S.res.restrictValue u')
  unfold ReductionData6.restrictValue
  exact hTopNegCompatible.map2 _ _ _ (Filtration2.dist_map_eq_of_inner_eq _ _ _ e)

theorem reduce_preserves_cancel_gram_box {u u' y : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hk : Filtration2.CancelsOnSteps u u' y) :
    Filtration2.CancelsOnSteps (S.reduce2 u) (S.reduce2 u') (S.reduce2 y) ∧ pairing2 (S.reduce2 y) (S.reduce2 u) = pairing2 y u ∧
      S.reduce2 (y ⊞₂ u) = S.reduce2 y ⊞₂ S.reduce2 u := by
  have hr : Filtration2.IsOpposite (S.res.restrictValue u) (S.res.restrictValue u') := isOpposite_reduce S hu hu' hTopNegCompatible
  show Filtration2.CancelsOnSteps (S.res.restrictValue u) (S.res.restrictValue u') (S.res.restrictValue y) ∧ pairing2 (S.res.restrictValue y) (S.res.restrictValue u) = pairing2 y u ∧
    S.res.restrictValue (y ⊞₂ u) = S.res.restrictValue y ⊞₂ S.res.restrictValue u
  unfold ReductionData6.restrictValue at hr ⊢
  have key : ∀ a b : h.W.M.F, pairing2 a b ≤ pairing2 (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top a)
      (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top b) :=
    fun a b => (Filtration2.inner_le_map_and_norm_map _ (fun U => S.res.dim_red U) S.res.red_top a b).1
  have hYSpec := (hTopNegCompatible.compatible_iff_inner_add_eq_zero y).1 hk
  have hle := hr.inner_add_inner_nonpos (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top y)
  have h1 := key y u
  have h2 := key y u'
  have hip : pairing2 (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top y)
      (Filtration2.map2 (S.res.red (κ := Unit)) (fun U => S.res.dim_red U) S.res.red_top u) = pairing2 y u := by linarith
  refine ⟨(hr.compatible_iff_inner_add_eq_zero _).2 (by linarith), hip, ?_⟩
  exact Filtration2.map_box_of_inner_eq _ (fun U => S.res.dim_red U) S.res.red_top y u hip

end ZetaTheory.ImportedHeightTransferSite.OppositeReductionProperties
