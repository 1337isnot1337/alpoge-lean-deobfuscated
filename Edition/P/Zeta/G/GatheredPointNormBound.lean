/- Reading edition
Bounds the norm of a gathered point by T under the shift chain, admissible extension, and
nondegeneracy hypotheses.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatherAt
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)
theorem norm_gather_at_le_scale {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) : norm2 (R.evalOrZero a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, hGSpec⟩, -, hGConclusion⟩ := id ha
  obtain ⟨-, -, hMostGoodPrimes⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  obtain ⟨P, hPIn, hP⟩ := PrimeWeights2.ForMostGoodPrimes.exists (InfiniteDepthScaling.depth sc m).ω hMostGoodPrimes (by norm_num)
  have hPMemS : P ∈ sc.ω.S := hPIn
  rw [hn] at hP
  obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hPMemS
  have hτ := sc.tauPos
  have hPDepthCondition : w.conjugatesNearResidues P m (InfiniteDepthScaling.depth sc m).τ E (fun _ => w.galoisIntegerLift 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.reduce2 P (R.evalOrZero a q X)) (w.toBase5.coneSum2 P m (fun p => a p.2) E) ≤ sc.e := hP E hPDepthCondition
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPMemS
  have hPActionSpec := w.toBase5.norm_cone_sum_le P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (hGConclusion p.2).1) (fun p μ _ => (hGConclusion p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have hNormFromZeroEq : norm2 (w.reduce2 P (R.evalOrZero a q X)) = norm2 (R.evalOrZero a q X) := (w.reduceAt_firstMoment_and_norm (hIn hPMemS) _).2
  have hGatherNormBound : norm2 (R.evalOrZero a q X) ≤ sc.e + norm2 (w.toBase5.coneSum2 P m (fun p => a p.2) E) := by
    rw [← hNormFromZeroEq]
    calc norm2 (w.reduce2 P (R.evalOrZero a q X)) = dist (w.reduce2 P (R.evalOrZero a q X)) 0 := rfl
      _ ≤ dist (w.reduce2 P (R.evalOrZero a q X)) (w.toBase5.coneSum2 P m (fun p => a p.2) E) +
          dist (w.toBase5.coneSum2 P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + norm2 (w.toBase5.coneSum2 P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hT := sc.hundred_le_T
  have hFourCardDLeT : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supportedSet 25 with h | h
    · linarith
    · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hSevenLeP : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPMemS).2
  have hLogPNonneg : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hLogPLeLogY : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPLeY
  have hMLogPLeT : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' hLogPLeLogY hLogPNonneg (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.depthBound2
  have hCardMLogPLeHalfTSq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) hMLogPLeT (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hCardMLogPLeHalfTSq
  have hC : norm2 (w.toBase5.coneSum2 P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := hPActionSpec
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.power_bound]
  linarith

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatherAt
