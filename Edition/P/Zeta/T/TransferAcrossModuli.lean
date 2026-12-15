/- Reading edition
Transfers a pairing estimate between assembled sums built from one modulus family to the
corresponding estimate for a second modulus family, up to an inverse power error.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.L.LiftedReductionGramComparisons

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (G : Matrix ι ι ℤ)
      (q q' multiplicity2 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (multiplicity2 i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
      (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.SizeParams m s (q i)) → (∀ i, E.SizeParams m s (multiplicity2 i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i, E.SizeParams m (c i) E.top) → E.liftStable m r (E.Z ^ k')⁻¹ s → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → (∀ i, E.AdmissibleModulus m r (multiplicity2 i)) → (∀ i, E.P ^ r ∣ multiplicity2 i) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W → Uniform2 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H))) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hcOne⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 2)
  obtain ⟨c₂, hcTwo⟩ := LiftComparison.exists_realization4 (L := L) κ
  obtain ⟨c₃, hN⟩ := LiftComparison.norm_gather_sum_le (L := L) κ
  obtain ⟨c₄, hcFour2⟩ := LiftComparison.gram_eq_of_same_distribution (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' multiplicity2 _ _ _ X W D H hcard hr hqBound hDetAux hFs hFcBound hFc hCountHyp hRs hWeighted hSBound hRest hIndexBound6
    hQuotientEq hX hW hDProp hres
  have hWithinFirstBound : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinSecondBound : E.withinBounds c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hcThree : E.withinBounds c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hcFour : E.withinBounds c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hrLe : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨newD, newH, hWitnessNondeg, hAgree⟩ := hcTwo E hWithinSecondBound r q multiplicity2 X D H hcard hr (fun i => (hSBound i).2.1) hQuotientEq hX hDProp
  rw [hcFour2 E hcFour m r G s c multiplicity2 D newD H newH hFcBound hCountHyp hDetAux hrLe hQuotientEq hDProp hWitnessNondeg]
  have hWitnessPaired : E.jointlyNondegenerate newD := AuxiliaryTheory.PrimeCoordinates.Uniform2.toPaired hWitnessNondeg
  have hApprox : E.jointlyNondegenerate (hGApprox E G r newD newH) := LiftComparison.assembleLift_nondegenerate E G r newD newH hrLe hQuotientEq hDetAux hWitnessNondeg
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 newD)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine hcOne E hWithinFirstBound m r (fun _ => s) q multiplicity2 X newD hcard hFs hFcBound (fun _ => hRs) hSBound hIndexBound6 hX hWitnessPaired ?_
    intro i
    have hp := hAgree i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra hNegReal
      have hneg := lt_of_not_ge hNegReal
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [AuxiliaryTheory.PrimeCoordinates.Locality.prob_nonneg (fun ω => E.upper_companion r (newD i) ω ≠ E.upper_companion r (X i) ω)]
    calc prob (fun o => E.upper_companion r (X i) o ≠ E.upper_companion r (newD i) o)
        = prob (fun ω => E.upper_companion r (newD i) ω ≠ E.upper_companion r (X i) ω) := AuxiliaryTheory.PrimeCoordinates.Locality.prob_congr (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r newD newH))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine hcOne E hWithinFirstBound m r c q' (fun _ => E.top) W (hGApprox E G r newD newH) hcard hFc hCountHyp hWeighted hRest
      (fun i => LiftComparison.admissible_top_of_admissible E (hIndexBound6 i)) hW hApprox ?_
    intro i
    rw [LiftComparison.reduction_assembleLift E G r newD newH hrLe hQuotientEq i]
    exact LiftComparison.exception_rate_trans E κ G r X W newD hcard hres hAgree i
  have hn1 : norm2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E hcThree m (fun _ => s) q X hcard hFs hX
  have hn2 : norm2 (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r newD newH))) ≤ E.Z ^ (κ + 1) :=
    hN E hcThree m c (fun _ => E.top) (hGApprox E G r newD newH) hcard hCountHyp hApprox
  have hDistBound := LiftComparison.gram_le_gram_add_dist_terms (E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 newD))
    (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r newD newH)))
    (E.S.reduce2 (E.combinedOutput c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have hDistNonneg := dist_nonneg (x := E.S.reduce2 (E.combinedOutput (fun _ => s) multiplicity2 newD)) (y := E.S.reduce2 (E.combinedOutput (fun _ => s) q X))
  have hDistNonneg2 := dist_nonneg (x := E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r newD newH)))
    (y := E.S.reduce2 (E.combinedOutput c q' W))
  have hNormNonneg : 0 ≤ norm2 (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) := dist_nonneg
  have hNormNonneg2 : 0 ≤ norm2 (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r newD newH))) := dist_nonneg
  have hPowIneq : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have hPowSplit : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [hPowSplit]
    have hZkPos : 0 < E.Z ^ k := pow_pos hZPos _
    have hZKappaPos : 0 < E.Z ^ (κ + 1) := pow_pos hZPos _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 hNormNonneg2 (by positivity)
  have e2 := mul_le_mul hn1 h2 hDistNonneg2 (by positivity)
  nlinarith [hDistBound, e1, e2, hPowIneq]

end Moduli

end ZetaTheory.ZeroDensityData2

end
