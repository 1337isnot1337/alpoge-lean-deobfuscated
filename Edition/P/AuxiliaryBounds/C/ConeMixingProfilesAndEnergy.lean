/- Reading edition
Analyzes upper and lower mixtures of interlacing decreasing profile families, proving
monotonicity, interlacing, sum and difference identities, Lipschitz stability, an energy
identity, and explicit formulas for constant families with transfer shifts.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints
public import P.AuxiliaryBounds.I.InterlacedProfileIntegralEstimates
public import P.AuxiliaryBounds.C.ConeProfileExcessEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ProfileExcess

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def transferAmount (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem twice_increment_le_gap_and_le {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + transferAmount N.card a₀ c₀ m μ + transferAmount N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (transferAmount N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have hCardNe2 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hOneLeCard : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold transferAmount
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨hBoundLeft, -⟩ := hd.resolve_left he
    have hShiftLift2 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [hShiftLift2]; exact div_le_self h0.le hOneLeCard

theorem isDecreasingProfile_upperMix (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsDecreasingProfile n (upperProjectiveProfile N a c) := by
  have hSetEq10 : MeasurableSet (admissibleInterval p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose firstWeight hBa using fun v => (ha v).2.1
  choose GaloisTransferData hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * firstWeight v + GaloisTransferData v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (measurable_weight_difference_aggregate ha hc m)).div_const 2) hSetEq10
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [upperProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      have hg := excess_le_sum (N := N) (a - c) m (pos_of_mem_admissible_window hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ firstWeight v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (hBa v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have hTermLe12 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ firstWeight v + GaloisTransferData v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (hBa v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have hSumLe52 := Finset.sum_le_sum hTermLe12
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ firstWeight v := fun v _ => NNReal.coe_nonneg _
      have hSumNonneg30 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have hExpEqPow2 : ∑ v ∈ N, (2 * (firstWeight v : ℝ) + GaloisTransferData v) = 2 * ∑ v ∈ N, (firstWeight v : ℝ) + ∑ v ∈ N, (GaloisTransferData v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hSumSplit5 : ∑ v ∈ N, ((firstWeight v : ℝ) + GaloisTransferData v) = ∑ v ∈ N, (firstWeight v : ℝ) + ∑ v ∈ N, (GaloisTransferData v : ℝ) :=
        Finset.sum_add_distrib
      have hCoeSumNonneg := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (GaloisTransferData v)
      linarith
    · simp [upperProjectiveProfile, ZeroEstimates.cut2, hμ]
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [upperProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hDiff21 := sum_succ_add_excess_change_le (N := N) ha hc m μ
      have h1 := le_abs_self ((positiveWeightExcess N (a - c) (m + 1) μ : ℝ) - positiveWeightExcess N (a - c) m μ)
      have h2 := neg_abs_le ((positiveWeightExcess N (a - c) (m + 1) μ : ℝ) - positiveWeightExcess N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [upperProjectiveProfile, ZeroEstimates.cut2, hμ]
  · funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · obtain ⟨hg, hz⟩ := excess_and_profiles_eq_zero_of_le (N := N) ha hc hm hμ
      simp [upperProjectiveProfile, ZeroEstimates.cut2, hμ, hg, hz]
    · simp [upperProjectiveProfile, ZeroEstimates.cut2, hμ]

theorem isDecreasingProfile_lowerMix (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsDecreasingProfile n (lowerProjectiveProfile N a c) := by
  have hSetEq10 : MeasurableSet (admissibleInterval p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose firstWeight hBa using fun v => (ha v).2.1
  choose GaloisTransferData hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * firstWeight v + GaloisTransferData v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (measurable_weight_difference_aggregate ha hc m)).div_const 2) hSetEq10
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      have hg := excess_le_sum (N := N) (a - c) m (pos_of_mem_admissible_window hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ firstWeight v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (hBa v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have hTermLe12 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ firstWeight v + GaloisTransferData v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (hBa v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have hSumLe52 := Finset.sum_le_sum hTermLe12
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ firstWeight v := fun v _ => NNReal.coe_nonneg _
      have hSumNonneg30 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have hExpEqPow2 : ∑ v ∈ N, (2 * (firstWeight v : ℝ) + GaloisTransferData v) = 2 * ∑ v ∈ N, (firstWeight v : ℝ) + ∑ v ∈ N, (GaloisTransferData v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hSumSplit5 : ∑ v ∈ N, ((firstWeight v : ℝ) + GaloisTransferData v) = ∑ v ∈ N, (firstWeight v : ℝ) + ∑ v ∈ N, (GaloisTransferData v : ℝ) :=
        Finset.sum_add_distrib
      have hCoeSumNonneg := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (GaloisTransferData v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - positiveWeightExcess N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (positiveWeightExcess N (a - c) m μ)]) hS
      linarith
    · simp [lowerProjectiveProfile, ZeroEstimates.cut2, hμ]
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hDiff21 := sum_succ_add_excess_change_le (N := N) ha hc m μ
      have h1 := le_abs_self ((positiveWeightExcess N (a - c) (m + 1) μ : ℝ) - positiveWeightExcess N (a - c) m μ)
      have h2 := neg_abs_le ((positiveWeightExcess N (a - c) (m + 1) μ : ℝ) - positiveWeightExcess N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [lowerProjectiveProfile, ZeroEstimates.cut2, hμ]
  · funext μ
    by_cases hμ : μ ∈ admissibleInterval p
    · obtain ⟨hg, hz⟩ := excess_and_profiles_eq_zero_of_le (N := N) ha hc hm hμ
      simp [lowerProjectiveProfile, ZeroEstimates.cut2, hμ, hg, hz]
    · simp [lowerProjectiveProfile, ZeroEstimates.cut2, hμ]

theorem lowerMix_upperMix_interlace (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ admissibleInterval p, lowerProjectiveProfile N a c m μ ≤ upperProjectiveProfile N a c m μ ∧ upperProjectiveProfile N a c (m + 1) μ ≤ lowerProjectiveProfile N a c m μ := by
  intro m μ hμ
  have hμ0 := (pos_of_mem_admissible_window hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := excess_le_sum (N := N) (a - c) m hμ0
  have g2 := excess_le_sum (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [upperProjectiveProfile, lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem upperMix_add_lowerMix (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ admissibleInterval p, upperProjectiveProfile N a c m μ + lowerProjectiveProfile N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := excess_sub_le_sum_add (N := N) (a := a) (c := c) m (pos_of_mem_admissible_window hμ).le
  simp only [upperProjectiveProfile, lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem upperMix_sub_lowerMix (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ admissibleInterval p, upperProjectiveProfile N a c m μ - lowerProjectiveProfile N a c m μ = positiveWeightExcess N (a - c) m μ := by
  intro m μ hμ
  have hg := excess_sub_le_sum_add (N := N) (a := a) (c := c) m (pos_of_mem_admissible_window hμ).le
  simp only [upperProjectiveProfile, lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - positiveWeightExcess N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + positiveWeightExcess N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem deficit_le_cap (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    positiveWeightExcess N d m μ ≤ scaledNormalizedWeight N d m μ := by
  have h0 := pos_of_mem_admissible_window hμ
  rw [← NNReal.coe_le_coe, excess_eq_mul_normalized_pos_part d m h0, scaledNormalizedWeight, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (ZeroEstimates.WeightSum.identityScore_posPart_le_limitDensity N _) h0.le

theorem deficit_sub_le_sum (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(positiveWeightExcess N d m μ : ℝ) - positiveWeightExcess N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [positiveWeightExcess, positiveWeightExcess, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => abs_sub_folded_min_le _ _ _)

theorem mix_lipschitz_stability (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, IsDecreasingProfile n (a' v)) →
      (∀ v, IsDecreasingProfile n (c' v)) → (∀ v i, ∀ μ ∈ admissibleInterval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ admissibleInterval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |integratedSquareDifference p n N a' c' - integratedSquareDifference p n N a c| ≤ K * δ ∧
        logDistanceSq2 p n (upperProjectiveProfile N a' c') (upperProjectiveProfile N a c) ≤ K * δ ∧ logDistanceSq2 p n (lowerProjectiveProfile N a' c') (lowerProjectiveProfile N a c) ≤ K * δ := by
  exact InterlacedProfileEstimates.mix_lipschitz_stability hW ha hc hac

theorem mix_energy_identity (hW : StandardWindowConventions) (ha : ∀ v, IsDecreasingProfile n (a v)) (hc : ∀ v, IsDecreasingProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    blockMinGram p n (upperProjectiveProfile N a c) (upperProjectiveProfile N a c) + blockMinGram p n (lowerProjectiveProfile N a c) (lowerProjectiveProfile N a c) + integratedSquareDifference p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in admissibleInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledNormalizedWeight N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p := by
  exact InterlacedProfileEstimates.mix_energy_identity hW ha hc hac

theorem constant_mix_formula (hW : StandardWindowConventions) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a₀) (hc : IsDecreasingProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    integratedSquareDifference p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ admissibleInterval p, upperProjectiveProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - transferAmount N.card a₀ c₀ m μ) ∧
        lowerProjectiveProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + transferAmount N.card a₀ c₀ m μ) := by
  have hCardNe2 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [integratedSquareDifference]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := excess_formulas_of_constant_gap (N := N) hk m (pos_of_mem_admissible_window hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := pos_of_mem_admissible_window hμ
    obtain ⟨h1, -⟩ := excess_formulas_of_constant_gap (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [upperProjectiveProfile, lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ, transferAmount]
    split_ifs at h1 ⊢ with he
    · have hg : positiveWeightExcess N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨hBoundLeft, hMuEq⟩ := (hd m μ hμ).resolve_left he
      have hTwoMuLe : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ hCardNe2).mp hBoundLeft; linarith
      have hShiftLift2 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, hShiftLift2, div_le_iff₀ hCardNe2]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : positiveWeightExcess N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, hShiftLift2]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, hShiftLift2]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem constant_mix_shifted_admissible (hW : StandardWindowConventions) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a₀) (hc : IsDecreasingProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    IsDecreasingProfile n (fun m => ZeroEstimates.cut2 p (a₀ m - transferAmount N.card a₀ c₀ m)) ∧
      IsDecreasingProfile n (fun m => ZeroEstimates.cut2 p (c₀ m + transferAmount N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ admissibleInterval p, ZeroEstimates.cut2 p (c₀ m + transferAmount N.card a₀ c₀ m) μ ≤ ZeroEstimates.cut2 p (a₀ m - transferAmount N.card a₀ c₀ m) μ ∧
        ZeroEstimates.cut2 p (a₀ (m + 1) - transferAmount N.card a₀ c₀ (m + 1)) μ ≤ ZeroEstimates.cut2 p (c₀ m + transferAmount N.card a₀ c₀ m) μ := by
  have hSetEq10 : MeasurableSet (admissibleInterval p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hMeasurable : ∀ m, Measurable (transferAmount N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ admissibleInterval p, c₀ m μ + transferAmount N.card a₀ c₀ m μ + transferAmount N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (transferAmount N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    twice_increment_le_gap_and_le (N := N) hk m (pos_of_mem_admissible_window hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ admissibleInterval p, transferAmount N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have hStepCases : ∀ m μ, transferAmount N.card a₀ c₀ (m + 1) μ = 0 ∨
      transferAmount N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold transferAmount; split_ifs <;> simp
  have hValueCases : ∀ m μ, transferAmount N.card a₀ c₀ m μ = 0 ∨ transferAmount N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold transferAmount; split_ifs <;> simp
  obtain ⟨firstWeight, hBa⟩ := ha.2.1
  obtain ⟨GaloisTransferData, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (hMeasurable m)).indicator hSetEq10, ⟨firstWeight, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (hMeasurable m)).indicator hSetEq10, ⟨GaloisTransferData + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (hBa m μ)
    · simp [ZeroEstimates.cut2, hμ]
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases hStepCases m μ with hs | hs <;> rcases hValueCases m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [ZeroEstimates.cut2, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [ZeroEstimates.cut2, transferAmount, h1, h2]
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [ZeroEstimates.cut2, hμ]
  · by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases hStepCases m μ with hs | hs <;> rcases hValueCases m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [ZeroEstimates.cut2, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [ZeroEstimates.cut2, transferAmount, h1, h2]
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end ZeroEstimates.Cone
