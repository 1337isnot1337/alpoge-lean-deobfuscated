/- Reading edition
Checks height approximation for each frame modulus and bounds the Gram pairing of the
transformed u0 and normalized residual sum above by 1/Zᵏ under weight stability.
-/

module

public import P.Zeta.R.ResidualSumNormalization
public import P.Zeta.G.GatherProfileResidueStability
public import P.Zeta.N.NondegenerateResidueApproximation
public import P.Zeta.R.ResidualPartitionStabilizerBounds
public import P.Zeta.G.GramBoundAgainstStabilizerFixedElements
public import P.Zeta.M.ModularCascadeMainProperties
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem height_approx_frame_modulus {E : ZeroDensityData2 L} (F : E.DescentStepData) (j : Fin F.S.r) : E.AdmissibleModulus F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have hOneLeY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.weightSum3
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.primeGe P hP
    linarith [(E.sc.bounded2 P hP).2]
  have hNrLeNj : F.S.N F.r ≤ F.S.N j := by
    unfold Local2.ModularCascade.ScaleConditions.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.hPEq8]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.hUpsilonMulLeN
  have hFrameSpec := F.hFrameDetLower
  have hOneLePPowR : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have hOneLeYPow : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hOneLeY
  have hUpsilonSqNonneg : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have hFrameBoundLeNj : (F.S.sizeBound3 : ℝ) ≤ F.S.N j := by
    have h1 : F.S.sizeBound3 ≤ E.Υ * F.S.sizeBound3 := Nat.le_mul_of_pos_left _ hOneLeUpsilon
    exact_mod_cast h1.trans (hU.trans hNrLeNj)
  have hProductLeNj : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := hFrameSpec.trans hFrameBoundLeNj
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOneLePPowR (by linarith)) hUpsilonSqNonneg
      _ ≤ F.S.N j := hProductLeNj
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOneLeYPow (by positivity)) hUpsilonSqNonneg
        _ ≤ F.S.N j := hProductLeNj
    exact_mod_cast this

theorem trace_zero_on_real_span (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) → pairing2 (E.S.reduce2 (u₀ F)) (E.S.reduce2 (normalizedDifferencePartitionSum F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, tThreshold, hT⟩ := HeightLemmas2.residual_flat_bounded_fixed (L := L)
  obtain ⟨k₁, rangeThreshold, hO⟩ := gram_le_of_fixed_and_approx_reduction (L := L) (κ + 1) k
  obtain ⟨rThreshold, hR⟩ := HeightLemmas2.gather_profile_residue_stable (L := L) hH k₁
  obtain ⟨cH, hDeriv⟩ := HeightLemmas2.exists_nondegenerate_residue_approx (L := L)
  refine ⟨0, max (max tThreshold rangeThreshold) (max rThreshold cH), fun E hE F _ => ?_⟩
  have hWithinTThreshold : E.withinBounds tThreshold := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hWithinRangeThreshold : E.withinBounds rangeThreshold := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hWithinRThreshold : E.withinBounds rThreshold := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinDerivThreshold : E.withinBounds cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, hTSpec⟩ := hT E hWithinTThreshold F
  obtain ⟨Ê, hEHat, hDerivSpec⟩ := hDeriv E hWithinDerivThreshold F
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hMPrimeLeZ2 : (F.m' : ℝ) ≤ E.Z := F.hMPrimeLeZ
  have hRLeZ : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) hMPrimeLeZ2
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact hRLeZ.trans (le_self_pow₀ hOneLeZ (Nat.succ_ne_zero κ))
  have hRLeZCube : (F.r : ℝ) ≤ E.Z ^ 3 := hRLeZ.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hN' : norm2 (normalizedDifferencePartitionSum F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ hOneLeZ (Nat.le_succ κ))
  have hFrameIndexSpec : ∀ j : Fin F.S.r, E.SizeParams F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, hMPrimeLeZ2, Auxiliary28.AdjacentStep.profile_on_grid F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have hXFamilySpec : E.jointlyNondegenerate (fun j : Fin F.S.r => F.X.X' j) := Uniform2.toPaired (F.X.nondegenerate_prefix_suffix F.S.r le_rfl)
  exact hO E hWithinRangeThreshold F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => residualDigit F j ω) (normalizedDifferencePartitionSum F) hcard hMPrimeLeZ2 hRLeZCube hFrameIndexSpec (fun j => hR E hWithinRThreshold F j) (height_approx_frame_modulus F) hXFamilySpec hEHat hDerivSpec
    hTi hN' hTSpec

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ResidualGramBounds

end
