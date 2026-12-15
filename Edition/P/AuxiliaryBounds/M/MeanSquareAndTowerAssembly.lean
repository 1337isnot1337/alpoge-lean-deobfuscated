/- Reading edition
Proves the mean of nonnegative reals is at most their root mean square, and assembles
tower data with general position into a downstream estimate.
-/

module
public import P.AuxiliaryBounds.S.ScaledSupportFibresAndPairedDigitSums
public import P.AuxiliaryBounds.N.NumberFieldScaleAndDefectEstimates
public import P.AuxiliaryBounds.G.GeneralPositionFiberErrorBounds
public import P.AuxiliaryBounds.G.GeneralPositionCountingBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.AuxConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

theorem mean_le_sqrt_mean_sq {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem fiber_average_estimate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ}
    {ζ : ℝ} (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 (pair2 (E 0) (E 1)))
    {G : Subgroup RenamingGroup} [Fintype G] {ε₁ δ' δ η errorTerm9 ζ' : ℝ}
    (F : GeneralPosition2.GeneralPositionData (w.sys P h7) n (E 0) (T.rescale6 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.branchIndexSet Y N') G
      (T.avoidingResidues β P n (w.branchBoxWidth Y S) k) (w.decodeTaggedCoefficients β (H' := w.branchBoxWidth Y S)) (w.taggedSample β (H' := w.branchBoxWidth Y S))
      (T.shiftedBranchLabel β P (H' := w.branchBoxWidth Y S)) (T.normalizedBranchResidue P n) (T.integerBranchValue β N') ε₁ δ' δ S η errorTerm9 ζ' (1 / (w.branchBoxWidth Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.branchBoxWidth Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (hHouseLeYSq : ∀ b : Bool × (w.D → Fin (w.branchBoxWidth Y S)),
      NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hBranchNeZero : ∀ b : Bool × (w.D → Fin (w.branchBoxWidth Y S)), T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0)
    (hSqrtLe15 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.branchBoxWidth Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (hRatioLe15 : (k : ℝ) * (k + 1) / w.branchBoxWidth Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.branchBoxWidth Y S))) × G =>
        ¬ (T.branchTestFamily β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).Good P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.branchBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.branchBoxWidth Y S))) × G,
        if (T.branchTestFamily β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).Good P then
          dist ((T.branchTestFamily β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).branchAverage P
              (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] E))
            (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, ZeroEstimates.lowerThreshold2 e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.branchBoxWidth Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.branchBoxWidth Y S with hHPos3
  set construction := T.branchTestFamily (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero with hCoeff2
  set goodConfig : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    IsInjectiveInSet (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G) (GeneralPosition2.excludedProjectivePoints (P : ℕ) (T.avoidingResidues β P n H' k)) x
    with hGEq3
  have hGoodImpliesGrowth : ∀ x, goodConfig x → (construction x).Good P := fun x hx =>
    (T.growth_iff_injective_orbit β hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero hIn hP hn F.lifts.off x).2
      (by rw [T.injectiveOrDefault_eq_self β hk hx]; exact hx)
  have hGeneralPosition := GeneralPosition2.bad_tuple_fraction_le (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.nonemptyTheta
  have hConfigCardPos : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hKRatioNonneg : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hKRatioLeHalfInvSEight : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right hKRatioNonneg hS2
      _ ≤ S⁻¹ ^ 8 / 2 := hRatioLe15
  have hBadConfigFraction : ((Finset.univ.filter fun x => ¬ goodConfig x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine hGeneralPosition.trans (le_of_eq ?_)
    rw [mul_one_div]
  have hNonGrowthCardLe : ((Finset.univ.filter fun x => ¬ (construction x).Good P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ goodConfig x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (hGoodImpliesGrowth x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (construction x).Good P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ goodConfig x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right hNonGrowthCardLe hConfigCardPos.le
      _ ≤ (k : ℝ) * (k + 1) / H' := hBadConfigFraction
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.hNBound5
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.tPowInvPos; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : IsDecreasingProfile n om := ZeroEstimates.Cone.MidpointGeometry.isDecreasingProfile_mono2 F.hyps.toBoundedStep hi₀
    have hst := ZeroEstimates.ProfileSteps.aux_profiles_decreasing F.hyps
    set boxSum := layeredDigitSum (w.sys P h7) n (ZeroEstimates.LogIntegration.boundedXProfile t ((k : ℝ) * t) e om) (E 0) ⊞₂
      layeredDigitSum (w.sys P h7) n (ZeroEstimates.LogIntegration.sideLengthProfile e om) (T.rescale6 P n (E 1)) with hRewrite10
    have hFamilyEvalEq : w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, ZeroEstimates.lowerThreshold2 e om] E =
        (w.core P).shiftIncrement boxSum := by
      rw [T.pair_eval_eq_digit_sum_add h7 hIn hP hn hst.1 hst.2 hE, hRewrite10, (w.core P).shift_increment_box]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (sampledProjectiveLimit (P : ℕ) (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G)
          (GeneralPosition2.orbitFieldElement (w.sys P h7) n om (E 0) (T.rescale6 P n (E 1)) t e (w.branchIndexSet Y N') G (T.integerBranchValue β N' ∘ w.decodeTaggedCoefficients β))
            y).eval2 ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) boxSum with hd
    have hGrowthDistBound : ∀ x, (construction x).Good P → dist ((construction x).branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] E))
        (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, ZeroEstimates.lowerThreshold2 e om] E) =
          d (T.injectiveOrDefault β hk x) := by
      intro x hx
      rw [hCoeff2, T.branch_fiber_estimate β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x hx, hFamilyEvalEq,
        (w.core P).isometry_shift_increment.dist_eq]
    have hDistLeTwentySSq : ∀ y, d y ≤ 20 * S ^ 2 := fun y => GeneralPosition2.fiber_dist_le_uniform F y
    have hDNonneg : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have hTwentySSqNonneg : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have hConditionalDistBound : ∀ x, (if (construction x).Good P then dist ((construction x).branchAverage P (w.A.res P) (w.toBase5.coneSum2 P n ![om, om] E))
        (w.toBase5.coneSum2 P n ![ZeroEstimates.upperThreshold2 (signedRampDifference t ((k : ℝ) * t)) e om, ZeroEstimates.lowerThreshold2 e om] E) else 0) ≤
        (if goodConfig x then d x else 0) + (if goodConfig x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (construction x).Good P <;> by_cases hx : goodConfig x
      · rw [if_pos hg, if_pos hx, if_pos hx, hGrowthDistBound x hg, T.injectiveOrDefault_eq_self β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, hGrowthDistBound x hg, zero_add]; exact hDistLeTwentySSq _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact hDNonneg x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact hTwentySSqNonneg
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => hConditionalDistBound x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if goodConfig x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ goodConfig x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have hExpectEq := GeneralPosition2.expected_fiber_dist_sq_le F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at hExpectEq
    have hj := mean_le_sqrt_mean_sq (fun x => if goodConfig x then d x else 0)
      (fun x => by by_cases hx : goodConfig x <;> simp only [hx, if_true, if_false] <;> [exact hDNonneg x; exact le_rfl])
    have hsq : ∀ x, (if goodConfig x then d x else 0) ^ 2 = if goodConfig x then d x ^ 2 else 0 := fun x => by
      by_cases hx : goodConfig x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if goodConfig x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans hSqrtLe15)
      rw [← e1]
      exact hExpectEq
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodConfig x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodConfig x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hBadConfigFraction hTwentySSqNonneg
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := hRatioLe15
    calc _ ≤ ((∑ x, if goodConfig x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ goodConfig x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum hConfigCardPos.le
      _ = (∑ x, if goodConfig x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ goodConfig x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end ZeroEstimates.Field.Quantitative2.AuxConstruction
