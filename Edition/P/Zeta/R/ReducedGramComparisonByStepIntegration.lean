/- Reading edition
Expresses a reduced Gram difference as an integral over step indicators and converts
pointwise Busemann comparisons into a Gram bound with error 2Rc.
-/

module

public import P.Zeta.B.BoolIndicatorPairingAndHeight
public import P.Zeta.L.LocalIndependenceSetupData
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.S.SaturatedGradedFamilyReduction
public import P.ZeroEstimates.E.EntropyErrorDistanceBounds
public import P.Auxiliary.F.FiltrationIntegralLimits
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart2

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.IndicatorFacts

open MeasureTheory Set
open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L}

theorem gram_sub_eq_integral_reduced_steps {cp : PermutingSymmetry h.toExt} (S : ImportedHeightTransferSite h cp p) {x z : h.W.M.F} (hxz : x.mean2 = z.mean2)
    {v : h.W.M.F} {R : ℝ} (hWitness : Filtration2.SupportedIn v R) (hfin : (range v.step).Finite) :
    pairing2 (S.reduce2 x) (S.reduce2 v) - pairing2 (S.reduce2 z) (S.reduce2 v) =
      ∫ a, (pairing2 (Filtration2.indicator2 (S.res.red (v.step a))) (S.reduce2 x) - pairing2 (Filtration2.indicator2 (S.res.red (v.step a))) (S.reduce2 z)) := by
  have hXFirstMoment : (S.reduce2 x).mean2 = x.mean2 := (S.res.degree_reduce x).1
  have hZFirstMoment : (S.reduce2 z).mean2 = z.mean2 := (S.res.degree_reduce z).1
  have hanti : Antitone (S.reduce2 v).step := (S.reduce2 v).anti
  have hfr : (range (S.reduce2 v).step).Finite := by
    have : range (S.reduce2 v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.step_reduce]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.reduce2 v).step a = ⊤ := fun a ha => by
    rw [ReductionData6.step_reduce, hWitness.low a ha]; exact S.res.red_top
  have high : ∀ a ≥ R + 1, (S.reduce2 v).step a = ⊥ := fun a ha => by
    rw [ReductionData6.step_reduce, hWitness.high a (by linarith)]; exact ReductionData6.red_bot S.res
  have hGramIndicatorXIntegrable := integrable_comp_of_eventually_const hanti hfr low high (fun T => pairing2 (Filtration2.indicator2 T) (S.reduce2 x))
    (by simp only [Filtration2.indicator_bot, gram_zero_left4])
  have hGramIndicatorZIntegrable := integrable_comp_of_eventually_const hanti hfr low high (fun T => pairing2 (Filtration2.indicator2 T) (S.reduce2 z))
    (by simp only [Filtration2.indicator_bot, gram_zero_left4])
  rw [inner_comm (S.reduce2 x), inner_comm (S.reduce2 z), Filtration2.inner_eq_indicator_extension (S.reduce2 v) (S.reduce2 x),
    Filtration2.inner_eq_indicator_extension (S.reduce2 v) (S.reduce2 z), Filtration2.integratedDegree_eq_integral_of_int hGramIndicatorXIntegrable, Filtration2.integratedDegree_eq_integral_of_int hGramIndicatorZIntegrable,
    ← integral_sub hGramIndicatorXIntegrable hGramIndicatorZIntegrable]
  congr 1
  funext a
  simp only [ReductionData6.step_reduce, Filtration2.inner_indicator_top, hXFirstMoment, hZFirstMoment, hxz]
  split_ifs <;> ring

theorem hIntegral13 {cp : PermutingSymmetry h.toExt} (S : ImportedHeightTransferSite h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : Filtration2.SupportedIn w R) (hxz : x.mean2 = z.mean2) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.nu2 (Filtration2.indicator2 (w.step a))) ≤ S.b z (S.nu2 (Filtration2.indicator2 (w.step a))) + c) :
    pairing2 (S.reduce2 x) (S.reduce2 w) ≤ pairing2 (S.reduce2 z) (S.reduce2 w) + 2 * R * c := by
  have hMassOne : mass2 (S.R.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact S.res.residueMass
  have hmM : mass2 (h.W.M.Sub Unit) = 1 := S.stageFactor.mass_eq_one
  have hXFirstMoment : (S.reduce2 x).mean2 = x.mean2 := (S.res.degree_reduce x).1
  have hZFirstMoment : (S.reduce2 z).mean2 = z.mean2 := (S.res.degree_reduce z).1
  have hχ : ∀ a, pairing2 (Filtration2.indicator2 (S.res.red (w.step a))) (S.reduce2 x) -
      pairing2 (Filtration2.indicator2 (S.res.red (w.step a))) (S.reduce2 z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.red_top, Filtration2.inner_indicator_top, Filtration2.inner_indicator_top, hXFirstMoment, hZFirstMoment, hxz, sub_self]; exact hc
    · rw [hb, ReductionData6.red_bot, Filtration2.indicator_bot, gram_zero_left4, gram_zero_left4, sub_self]; exact hc
    have e1 := ImportedHeightTransferSite.b_nu_boolIndicator_eq_gram_centered S.res x (w.step a)
    have e2 := ImportedHeightTransferSite.b_nu_boolIndicator_eq_gram_centered S.res z (w.step a)
    change S.matrixBlock.stageFactor.b x (S.matrixBlock.stageFactor.nu2 (Filtration2.indicator2 (w.step a))) ≤
      S.matrixBlock.stageFactor.b z (S.matrixBlock.stageFactor.nu2 (Filtration2.indicator2 (w.step a))) + c at s
    rw [e1, e2, Filtration2.inner_truncation hMassOne, Filtration2.inner_truncation hMassOne] at s
    change pairing2 (S.reduce2 x) _ - (S.reduce2 x).mean2 * _ ≤ pairing2 (S.reduce2 z) _ - (S.reduce2 z).mean2 * _ + c at s
    rw [hXFirstMoment, hZFirstMoment, hxz, inner_comm (S.reduce2 x), inner_comm (S.reduce2 z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm2 x + norm2 z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := normOf_nonneg x; have := normOf_nonneg z; positivity
  set δ : ℝ := ε / K with hDeltaDef
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.discretize δ 0 hδ with hvDef
  have hWitness : Filtration2.SupportedIn v (R + δ) := hw.discretize hδ
  have hfin : (range v.step).Finite := hw.finite_range_discretize hδ
  have hStepExists : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := gram_sub_eq_integral_reduced_steps S hxz hWitness hfin
  have J := Filtration2.SupportedIn.integrable_and_integral_le_of_nonneg hWitness (by positivity) hfin
    (fun T => pairing2 (Filtration2.indicator2 (S.res.red T)) (S.reduce2 x) - pairing2 (Filtration2.indicator2 (S.res.red T)) (S.reduce2 z))
    (by simp only [ReductionData6.red_bot, Filtration2.indicator_bot, gram_zero_left4, sub_self])
    (by simp only [S.res.red_top, Filtration2.inner_indicator_top, hXFirstMoment, hZFirstMoment, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := hStepExists a; rw [hb]; exact hχ b)
  have hd : dist (S.reduce2 w) (S.reduce2 v) ≤ δ := by
    refine (S.res.reduceFiltration_dist_le w v).trans ?_
    have := Filtration2.FiltrationCalculus.dist_discretize_le hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := ZeroEstimates.inner_sub_le_norm_mul_dist (S.reduce2 w) (S.reduce2 v) (S.reduce2 x)
  have hGramDecompVWZ := ZeroEstimates.inner_sub_le_norm_mul_dist (S.reduce2 v) (S.reduce2 w) (S.reduce2 z)
  rw [dist_comm] at hGramDecompVWZ
  rw [(S.res.degree_reduce x).2] at l1
  rw [(S.res.degree_reduce z).2] at hGramDecompVWZ
  rw [inner_comm (S.reduce2 x) (S.reduce2 w), inner_comm (S.reduce2 z) (S.reduce2 w)]
  rw [inner_comm (S.reduce2 x) (S.reduce2 v), inner_comm (S.reduce2 z) (S.reduce2 v)] at I
  have hx0 := normOf_nonneg x
  have hNormZNonneg := normOf_nonneg z
  have m1 : dist (S.reduce2 w) (S.reduce2 v) * norm2 x ≤ δ * norm2 x := mul_le_mul_of_nonneg_right hd hx0
  have hDistMulNormZLe : dist (S.reduce2 w) (S.reduce2 v) * norm2 z ≤ δ * norm2 z := mul_le_mul_of_nonneg_right hd hNormZNonneg
  have hDeltaMulKEqEps : δ * K = ε := by rw [hDeltaDef]; field_simp
  have : δ * norm2 x + δ * norm2 z + 2 * δ * c ≤ ε := by
    rw [← hDeltaMulKEqEps, hK]; nlinarith
  nlinarith [I, J]

end ZetaTheory.ScalarExtensionEquiv.IndicatorFacts
