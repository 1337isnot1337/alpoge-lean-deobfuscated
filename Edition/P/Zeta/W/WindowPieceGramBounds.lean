/- Reading edition
Proves comparisons between the fibre-interpolated window sum and staircase-table sums on
window pieces with fixed exponent patterns, separately for the upper half window and the
lower window.
-/

module
public import P.Zeta.C.ConeGramMonotonicity
public import P.Zeta.D.DigitwiseInterpolationEnergy

public import P.Zeta.C.CompatiblePairExistence
public import P.Zeta.A.AdmissibleWindowGramEstimate
public import P.Zeta.S.StaircaseTableInvariants
public import P.Zeta.C.CappedWeightTableProperties
public import P.Zeta.S.SplitWeightIntegralBound
public import P.Zeta.E.ExtendedDegreeSawtoothIntegral
public import P.Zeta.C.ConeGramMonotonicity
public import P.Zeta.D.DigitwiseInterpolationEnergy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TransportedFamily

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

open Polynomial in
private theorem gram_bound_of_fixed_exponents (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {ε : ℝ} (hε : 0 < ε) {level2 : ℝ≥0} (hModPos3 : 1 ≤ level2)
    {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * level2) (level2 : ℝ) ⊆ 𝒥) (hWindowMeas2 : 𝒥 ⊆ admissibleWindow p)
    {U : Set ℝ} (hU : MeasurableSet U) (hUSubset4 : U ⊆ Set.Ioc (ε * level2) (level2 : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / level2) = e ∧ 0 < extendedDegree (μ / level2))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : IntegralProjectivePoint} (hCoeCutWeight : ValuationCompatibleWeights.HasPrescribedRamificationAndValue p f g e' t)
    (hOneLeE4 : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((pairDegree f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    level2 * r * κ * hCellDim p n (staircaseTable r U) + κ * (tetrahedralNumber r : ℝ) * level2 * ∫ μ in U, extendedDegree (μ / level2) / μ ≤
      pairing2 (fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k : Fin κ =>
               nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
        (kappaWindowSum S n (staircaseTable r U) Z t) := by
  have hSubgroupPos : (0 : ℝ) < level2 := by
    have : (1 : ℝ) ≤ level2 := by exact_mod_cast hModPos3
    linarith
  have hUSub2 : U ⊆ admissibleWindow p := fun μ hμ => hWindowMeas2 (hsub (hUSubset4 hμ))
  have hT := fun v : Fin 3 => ValuationCompatibleWeights.capped_weight_table_properties (p := p) hrn hMeasurable3 (level2 * (complementWeight v).toNNReal) (e' v)
  have hFunEq : (fun x => coneSum Finset.univ fun k : Fin κ =>
      nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) =
      fun x => kappaWindowSum S n (descendingProfileFamily r r (ValuationCompatibleWeights.cappedLinearWeight (level2 * (complementWeight (nodeIndex p x)).toNNReal) (e' (nodeIndex p x)) 𝒥) +
        descendingProfileFamily r r (ValuationCompatibleWeights.linearDeficitWeight (level2 * (complementWeight (nodeIndex p x)).toNNReal) (e' (nodeIndex p x)) 𝒥)) Z (nodeOfIndex2 (nodeIndex p x)) := by
    funext x
    rw [kappaWindowSum, (hT (nodeIndex p x)).2.2.2.2.2.2.1]
  rw [hFunEq]
  obtain ⟨-, -, hDecomp, hMeas, hσ, hSpec⟩ := ValuationCompatibleWeights.staircase_table_invariants (n := n) hW hrn hU hUSub2 (hT 0).2.2.2.2.2.2.2.1
  have hB := ValuationCompatibleWeights.window_mass_sub_le_gram S hW hp hn hDataZ hCoeCutWeight hσ hSpec
    (fun v => descendingProfileFamily r r (ValuationCompatibleWeights.cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥))
    (fun v => descendingProfileFamily r r (ValuationCompatibleWeights.linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, tableGram p n (descendingProfileFamily r r (ValuationCompatibleWeights.cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥)) (staircaseTable r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + tetrahedralNumber r) / 2 *
        ∫ μ in U, (ValuationCompatibleWeights.cappedLinearWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ValuationCompatibleWeights.staircase_table_invariants (n := n) hW hrn hU hUSub2 (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, tableGramRev p n (descendingProfileFamily r r (ValuationCompatibleWeights.linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥)) (staircaseTable r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - tetrahedralNumber r) / 2 *
        ∫ μ in U, (ValuationCompatibleWeights.linearDeficitWeight (level2 * (complementWeight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (ValuationCompatibleWeights.staircase_table_invariants (n := n) hW hrn hU hUSub2 (hT v).2.2.2.2.2.2.2.2).2.1
  have hMulti := ValuationCompatibleWeights.integral_bound_of_split_weights (level2 := level2) (by exact_mod_cast hSubgroupPos) (b := ε * level2) (mul_pos hε hSubgroupPos) hU hUSubset4
    (fun μ hμ => hsub (hUSubset4 hμ)) he hOneLeE4 hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (tetrahedralNumber r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left hMulti (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, hDecomp, hMeas]
  convert hk using 1 <;> ring

theorem gram_bound_upper_half_window (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hEpsPrimeBound : 20 / ε < p) {level2 : ℝ≥0} (hModPos3 : 1 ≤ level2)
    {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * level2) (level2 : ℝ) ⊆ 𝒥) (hWindowMeas2 : 𝒥 ⊆ admissibleWindow p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hUSubset4 : U ⊆ Set.Ioc ((level2 : ℝ) / 2) level2) (hD : ∀ μ ∈ U, 0 < extendedDegree (μ / level2)) :
    level2 * r * κ * hCellDim p n (staircaseTable r U) + κ * (tetrahedralNumber r : ℝ) * level2 * ∫ μ in U, extendedDegree (μ / level2) / μ ≤
      pairing2 (fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k : Fin κ =>
               nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
        (kappaWindowSum S n (staircaseTable r U) Z (some 0)) := by
  have hSubgroupPos : (0 : ℝ) < level2 := by
    have : (1 : ℝ) ≤ level2 := by exact_mod_cast hModPos3
    linarith
  obtain ⟨hCoeCutWeight, hIndexWeightEq⟩ := ValuationCompatibleWeights.base_pair_compatible hp
  have hIocSub : U ⊆ Set.Ioc (ε * level2) (level2 : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (hUSubset4 hμ).1, (hUSubset4 hμ).2⟩
  refine gram_bound_of_fixed_exponents S hW hp hn hrn hDataZ hε hModPos3 hMeasurable3 hsub hWindowMeas2 hU hIocSub (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    hCoeCutWeight (fun _ => le_rfl) ?_
  · funext v
    apply ev_eq_one_of_large
    have h1 := (hUSubset4 hμ).1
    rw [lt_div_iff₀ hSubgroupPos]
    linarith
  · rw [hIndexWeightEq]
    simp

theorem gram_bound_lower_window (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : SampleDomain → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hEpsPrimeBound : 20 / ε < p) {level2 : ℝ≥0} (hModPos3 : 1 ≤ level2)
    {𝒥 : Set ℝ} (hMeasurable3 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * level2) (level2 : ℝ) ⊆ 𝒥) (hWindowMeas2 : 𝒥 ⊆ admissibleWindow p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (hUSubset4 : U ⊆ Set.Ioc (ε * level2) (2 / 5 * level2)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / level2) = e)
    (hD : ∀ μ ∈ U, 0 < extendedDegree (μ / level2)) :
    ∃ t : IntegralProjectivePoint, level2 * r * κ * hCellDim p n (staircaseTable r U) + κ * (tetrahedralNumber r : ℝ) * level2 * ∫ μ in U, extendedDegree (μ / level2) / μ ≤
      pairing2 (fibreInterp p (nodeLevels p) (fun x => coneSum Finset.univ fun k : Fin κ =>
               nodeShellPoint S n ((level2 * (complementWeight (nodeIndex p x)).toNNReal) • descendingProfileFamily r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                 (fun ω => Z ω k) (nodeOfIndex2 (nodeIndex p x))) (IntegralProjectivePoint.weightLevelSet p (some 0)))
        (kappaWindowSum S n (staircaseTable r U) Z t) := by
  have hSubgroupPos : (0 : ℝ) < level2 := by
    have : (1 : ℝ) ≤ level2 := by exact_mod_cast hModPos3
    linarith
  have hIocSub : U ⊆ Set.Ioc (ε * level2) (level2 : ℝ) := fun μ hμ =>
    ⟨(hUSubset4 hμ).1, le_trans (hUSubset4 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with hUEmpty | ⟨μ₀, hμ₀⟩
  · obtain ⟨hCoeCutWeight, hIndexWeightEq⟩ := ValuationCompatibleWeights.base_pair_compatible hp
    refine ⟨some 0, gram_bound_of_fixed_exponents S hW hp hn hrn hDataZ hε hModPos3 hMeasurable3 hsub hWindowMeas2 hU hIocSub (e := fun _ => 1)
      (fun μ hμ => by rw [hUEmpty] at hμ; exact absurd hμ (Set.notMem_empty μ)) hCoeCutWeight (fun _ => le_rfl) ?_⟩
    rw [hIndexWeightEq]
    simp
  have hx : 0 < μ₀ / level2 := div_pos (lt_trans (mul_pos hε hSubgroupPos) (hUSubset4 hμ₀).1) hSubgroupPos
  have hex : ev (μ₀ / level2) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / level2)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / level2)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / level2)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / level2)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have hSumE : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / level2)⌋ + 3 := by rw [← hex]; exact ev_sum_eq _
  have hSumToNat : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / level2)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / level2)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), hSumE, hd]
      ring
    exact_mod_cast this
  have hPairLt : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / level2)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := floor_sum_lt_ev_pair hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / level2)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, hCoeCutWeight, hle, hsum'⟩ := ValuationCompatibleWeights.exists_compatible_pair hp (fun v => (e v).toNat) _ hSumToNat hPairLt
  refine ⟨t, gram_bound_of_fixed_exponents S hW hp hn hrn hDataZ hε hModPos3 hMeasurable3 hsub hWindowMeas2 hU hIocSub (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) hCoeCutWeight (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * pairDegree f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end ZetaTheory.Filter.TransportedFamily
