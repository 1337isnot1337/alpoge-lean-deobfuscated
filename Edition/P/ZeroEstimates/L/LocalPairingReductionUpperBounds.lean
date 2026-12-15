/- Reading edition
Establishes integrability and reduction commutation for shift-discretized filtrations to
upper-bound local pairings of saturated families and saturated filtrations by their
reductions plus a local defect term.
-/

module
public import P.ZeroEstimates.T.TruncatedLocalPairingReductionBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.Auxiliary.L.LocalPairingProperties
public import P.Auxiliary.L.LocalPairingDiscretizationAndLimits
public import P.Auxiliary.P.PairingScoreShiftAveraging
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem isIntegerStep_shiftDiscretize {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStep (shiftDiscretize z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [shiftDiscretize_step, shiftDiscretize_step, Int.ceil_intCast]
  · rw [shiftDiscretize_step]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [shiftDiscretize_step]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem intervalIntegrable_localPairing_shift {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.localPairing G (shiftDiscretize z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, hGZeroEqSmul⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • chartMatrix v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [chartMatrix, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [chartMatrix]
      field_simp
  have hDetNeZero : (chartMatrix v).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have e : (fun θ => 𝔟.localPairing G (shiftDiscretize z θ)) = fun θ => 𝔟.localPairing (chartMatrix v) (ShiftDiscretize.shiftDiscretize θ z) := by
    funext θ
    exact SaturatedFamily.localPairing_eq_of_first_row_smul hDetNeZero 𝔟 hG hGZeroEqSmul _
  rw [e]
  exact ShiftDiscretize.intervalIntegrable_localPairing 𝔟 v z

theorem toF_det_of_det_eq_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem reduceFiltration_shiftDiscretize (z : M.F) (θ : ℝ) : Z.restrictValue (shiftDiscretize z θ) = shiftDiscretize (Z.restrictValue z) θ := by
  apply Filtration2.ext
  funext a
  rw [step_reduce, shiftDiscretize_step, shiftDiscretize_step, step_reduce]

theorem localPairing_le_reduced_add_defect {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.localPairing (toF g) z ≤ (Z.reducedSaturatedFamily 𝔟).localPairing (chartMatrix x) (Z.restrictValue z) + Z.localDefect2 𝔟 x q := by
  have hMatrixProperty := toF_det_of_det_eq_one (𝔽 := 𝔽) hg
  have hdx : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hi1 := intervalIntegrable_localPairing_shift 𝔟 hMatrixProperty z
  have hZEstimate := intervalIntegrable_localPairing_shift (Z.reducedSaturatedFamily 𝔟) hdx (Z.restrictValue z)
  have hCoeffBound15 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.localPairing (toF g) (shiftDiscretize z θ) ≤
      (Z.reducedSaturatedFamily 𝔟).localPairing (chartMatrix x) (shiftDiscretize (Z.restrictValue z) θ) + Z.localDefect2 𝔟 x q := by
    intro θ hθ
    have hz := isIntegerStep_shiftDiscretize hlo hhi hθ
    have hz' := Z.isIntegerStep_reduce hz
    rw [Z.reduceFiltration_shiftDiscretize] at hz'
    have hs := Z.family_truncatedLocalPairing_le h hg hgx hz hq
    rw [Z.reduceFiltration_shiftDiscretize] at hs
    rw [SaturatedFamily.localPairing_eq_truncated hMatrixProperty 𝔟 hz, SaturatedFamily.localPairing_eq_truncated hdx (Z.reducedSaturatedFamily 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (hZEstimate.add intervalIntegrable_const) hCoeffBound15
  rw [intervalIntegral.integral_add hZEstimate intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [SaturatedFamily.localPairing_eq_integral_discretize hMatrixProperty 𝔟 z, SaturatedFamily.localPairing_eq_integral_discretize hdx (Z.reducedSaturatedFamily 𝔟) (Z.restrictValue z)]
  simpa using hmono

theorem filtration_localPairing_le_reduced (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algClosureZMod P)} (hgx : g.map ι = chartMatrix x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.localPairing (toF g) z ≤ (Z.reduceSaturatedFiltration c).localPairing (chartMatrix x) (Z.restrictValue z) + Z.filtrationDefect c x q := by
  have hMatrixProperty := toF_det_of_det_eq_one (𝔽 := 𝔽) hg
  have hdx : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).localPairing (toF g) z - if a < 0 then z.mean2 else 0 :=
    DataLemmas.integrable_step c (fun 𝔟 => 𝔟.localPairing (toF g) z)
      (by rw [SaturatedFamily.localPairing_const hMatrixProperty, FiltrationCost.gram_indicator_bot])
      (by rw [SaturatedFamily.localPairing_const hMatrixProperty, Filtration2.inner_indicator_top])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.reduceSaturatedFiltration c).step a).localPairing (chartMatrix x) (Z.restrictValue z) - if a < 0 then (Z.restrictValue z).mean2 else 0 :=
    DataLemmas.integrable_step (Z.reduceSaturatedFiltration c) (fun 𝔟 => 𝔟.localPairing (chartMatrix x) (Z.restrictValue z))
      (by rw [SaturatedFamily.localPairing_const hdx, FiltrationCost.gram_indicator_bot])
      (by rw [SaturatedFamily.localPairing_const hdx, Filtration2.inner_indicator_top])
  have hO := Z.integrable_jetDefect c x q
  have hm : (Z.restrictValue z).mean2 = z.mean2 := (Z.degree_reduce z).1
  have hCoeffBound15 : ∀ a, ((c.step a).localPairing (toF g) z - if a < 0 then z.mean2 else 0) ≤
      (((Z.reduceSaturatedFiltration c).step a).localPairing (chartMatrix x) (Z.restrictValue z) - if a < 0 then (Z.restrictValue z).mean2 else 0) +
        Z.localDefect2 (c.step a) x q := by
    intro a
    have hs := Z.localPairing_le_reduced_add_defect (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.reduceSaturatedFiltration c).step a = Z.reducedSaturatedFamily (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.localPairing (toF g) z = ∫ a, ((c.step a).localPairing (toF g) z - if a < 0 then z.mean2 else 0) := rfl
    _ ≤ ∫ a, ((((Z.reduceSaturatedFiltration c).step a).localPairing (chartMatrix x) (Z.restrictValue z) -
          if a < 0 then (Z.restrictValue z).mean2 else 0) + Z.localDefect2 (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) hCoeffBound15
    _ = (Z.reduceSaturatedFiltration c).localPairing (chartMatrix x) (Z.restrictValue z) + Z.filtrationDefect c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end ReductionData6

end ZeroEstimates.Field
