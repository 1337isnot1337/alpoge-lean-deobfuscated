/- Reading edition
Defines a κ-fold fibre-interpolated sum of window-scaled cone elements and proves a lower
bound κ·binom(r+2,3)·λ·(constant − ε) on a Gram pairing for 0/1 signed tables.
-/

module
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.D.DigitwiseInterpolationEnergy
public import P.Zeta.S.ShiftStableGramComparison
public import P.Zeta.E.ExtendedDegreeSawtoothIntegral
public import P.Zeta.W.WeightedSupportPartition
public import P.Zeta.W.WindowPieceGramBounds
public import P.Zeta.C.ConeGramMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

def scaledWindowFibreSum {κ : ℕ} (level2 : ℝ≥0) (𝒥 : Set ℝ) (Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k : Fin κ =>
    nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0))

theorem gram_lower_bound_of_binary_table (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hEpsPrimeBound : 20 / ε < p) {level2 : ℝ≥0} (hModPos3 : 1 ≤ level2)
    {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * level2) (level2 : ℝ) ⊆ 𝒥) (hWindowMeas2 : 𝒥 ⊆ admissibleWindow p)
    {sg : ProfileFamily r} (hsg : IsDecreasingTable n sg) (hPairZeroOne : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((level2 : ℝ) / 2) level2 → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * level2) ((level2 : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : Invariant2 Z x')
    (hx' : ∀ t : ProfileFamily r, IsDecreasingTable n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : IntegralProjectivePoint,
      pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u) -
               level2 * r * κ * hCellDim p n t ≤
        pairing2 x' (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n t (fun ω => Z ω k) u)) :
    κ * (tetrahedralNumber r : ℝ) * level2 * (indicatorWeight - ε) ≤
      pairing2 x' (coneSum Finset.univ fun k : Fin κ => nodeShellPoint S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have hOneLeScale : (1 : ℝ) ≤ level2 := by exact_mod_cast hModPos3
  have hScalePos : (0 : ℝ) < level2 := by linarith
  obtain ⟨E, hmeas, hsum⟩ := TransportedFamily.exists_realization3 hε hScalePos
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → ProfileFamily r := fun e =>
    if e = one then TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e) else TransportedFamily.constantTable r (TransportedFamily.digitPartition ε level2 e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → IsDecreasingTable n (TransportedFamily.staircaseTable r U) := fun U hU i =>
    TransportedFamily.is_decreasing_profile_glue (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → IsDecreasingTable n (TransportedFamily.constantTable r U) := fun U hU _ =>
    TransportedFamily.is_decreasing_profile_glue hrn hU
  have hTValid : ∀ e, IsDecreasingTable n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = TransportedFamily.constantTable r (TransportedFamily.digitPartition ε level2 e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have hWeightedIntegralLe : ∀ e, (κ : ℝ) * (tetrahedralNumber r : ℝ) * level2 * (∫ μ in TransportedFamily.digitPartition ε level2 e, extendedDegree (μ / level2) / μ) ≤
      pairing2 x' (TransportedFamily.kappaWindowSum S n (T e) Z (some 0)) := by
    intro e
    have hSupportTermLeOne : ∀ i j μ, TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e) i j μ ≤ 1 := fun i j μ =>
      TransportedFamily.glue_le_one _ _ j μ
    by_cases he : e = one
    · have hT : T e = TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e) := if_pos he
      rw [hT]
      have hSupportSubsetUpperHalf : TransportedFamily.digitPartition ε level2 e ⊆ Set.Ioc ((level2 : ℝ) / 2) level2 := by
        rw [he]; exact TransportedFamily.weightedSupport_one_subset hScalePos
      have h1 : (level2 : ℝ) * r * κ * hCellDim p n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) +
          κ * (tetrahedralNumber r : ℝ) * level2 * (∫ μ in TransportedFamily.digitPartition ε level2 e, extendedDegree (μ / level2) / μ) ≤
          pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z (some 0)) :=
        TransportedFamily.gram_bound_upper_half_window S hW hp hrp hn hrn hDataZ hε hε' hEpsPrimeBound hModPos3 hMeasurable3 hsub hWindowMeas2 (hmeas e) hSupportSubsetUpperHalf
          (fun μ hμ => hμ.2.2)
      have h2 : pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z (some 0)) -
          (level2 : ℝ) * r * κ * hCellDim p n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) ≤
          pairing2 x' (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) hSupportTermLeOne (some 0)
      linarith
    · have hT : T e = TransportedFamily.constantTable r (TransportedFamily.digitPartition ε level2 e) := if_neg he
      rw [hT]
      have hSupportSubsetLowerInterval : TransportedFamily.digitPartition ε level2 e ⊆ Set.Ioc (ε * level2) (2 / 5 * level2) := TransportedFamily.weightedSupport_ne_one_subset hScalePos he
      obtain ⟨t, ht⟩ := TransportedFamily.gram_bound_lower_window S hW hp hrp hn hrn hDataZ hε hε' hEpsPrimeBound hModPos3 hMeasurable3 hsub hWindowMeas2
        (hmeas e) hSupportSubsetLowerInterval (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (level2 : ℝ) * r * κ * hCellDim p n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) +
          κ * (tetrahedralNumber r : ℝ) * level2 * (∫ μ in TransportedFamily.digitPartition ε level2 e, extendedDegree (μ / level2) / μ) ≤
          pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z t) := ht
      have h2 : pairing2 (scaledWindowFibreSum S level2 𝒥 Z) (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z t) -
          (level2 : ℝ) * r * κ * hCellDim p n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) ≤
          pairing2 x' (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z t) :=
        hx' _ (hH _ (hmeas e)) hSupportTermLeOne t
      have hle : ∀ i j μ, TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e) i j μ ≤ ZeroEstimates.glue2 r (TransportedFamily.digitPartition ε level2 e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [TransportedFamily.staircaseTable, ZeroEstimates.glue2, ite_apply, h1, h2]
        · simp [TransportedFamily.staircaseTable, ZeroEstimates.glue2, ite_apply, h1]
      have h3 : pairing2 x' (TransportedFamily.kappaWindowSum S n (TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 e)) Z t) ≤
          pairing2 x' (TransportedFamily.kappaWindowSum S n (TransportedFamily.constantTable r (TransportedFamily.digitPartition ε level2 e)) Z (some 0)) :=
        TransportedFamily.gram_kappaSum_le_uniform S hDataZ (hH _ (hmeas e)) (TransportedFamily.is_decreasing_profile_glue hrn (hmeas e)) hle t hDataZ.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ admissibleWindow p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have hTZeroOffEval : ∀ e, e ≠ ev (μ / level2) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ TransportedFamily.digitPartition ε level2 e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [TransportedFamily.staircaseTable, TransportedFamily.constantTable, ZeroEstimates.glue2, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have hTEvalLeSg : T (ev (μ / level2)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ TransportedFamily.digitPartition ε level2 (ev (μ / level2))
      · by_cases he : ev (μ / level2) = one
        · have hT : T (ev (μ / level2)) = TransportedFamily.staircaseTable r (TransportedFamily.digitPartition ε level2 (ev (μ / level2))) := if_pos he
          rw [hT]
          have hs : TransportedFamily.digitPartition ε level2 (ev (μ / level2)) ⊆ Set.Ioc ((level2 : ℝ) / 2) level2 := by
            rw [he]; exact TransportedFamily.weightedSupport_one_subset hScalePos
          have hμ := hs hm
          simp only [TransportedFamily.staircaseTable, ZeroEstimates.glue2, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / level2)) = TransportedFamily.constantTable r (TransportedFamily.digitPartition ε level2 (ev (μ / level2))) := if_neg he
          rw [hT]
          have hs := TransportedFamily.weightedSupport_ne_one_subset (ε := ε) hScalePos he hm
          have hμ : μ ∈ Set.Ioc (ε * level2) ((level2 : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [TransportedFamily.constantTable, ZeroEstimates.glue2, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [TransportedFamily.staircaseTable, TransportedFamily.constantTable, ZeroEstimates.glue2, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / level2)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / level2)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => hTZeroOffEval e he)
      _ ≤ sg i j μ := hTEvalLeSg
  have hsup := TransportedFamily.sum_gram_kappaSum_le S hDataZ E (t := T) (fun e _ => hTValid e) (some 0) x'
  have hmono := TransportedFamily.gram_kappaSum_mono S hDataZ (TransportedFamily.decreasingTable_sum E (fun e _ => hTValid e)) hsg hab hDataZ.1 hfix
  have hI := integral_extendedDegree_lower hε
  have hc : (0 : ℝ) ≤ κ * (tetrahedralNumber r : ℝ) * level2 := by positivity
  have hWeightedIntegralSumLe : ∑ e ∈ E, (κ : ℝ) * (tetrahedralNumber r : ℝ) * level2 * (∫ μ in TransportedFamily.digitPartition ε level2 e, extendedDegree (μ / level2) / μ) ≤
      ∑ e ∈ E, pairing2 x' (TransportedFamily.kappaWindowSum S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => hWeightedIntegralLe e
  rw [← Finset.mul_sum, hsum] at hWeightedIntegralSumLe
  show _ ≤ pairing2 x' (TransportedFamily.kappaWindowSum S n sg Z (some 0))
  calc (κ : ℝ) * (tetrahedralNumber r : ℝ) * level2 * (indicatorWeight - ε) ≤ κ * (tetrahedralNumber r : ℝ) * level2 * ∫ x in Set.Ioc ε 1, extendedDegree x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := hWeightedIntegralSumLe
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end ZetaTheory.Filter
