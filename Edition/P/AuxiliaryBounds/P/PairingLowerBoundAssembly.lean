/- Reading edition
Combines interlacing profiles, frame conditions and independence into a uniform lower
bound. Weighted local pairings dominate a Gram term minus a windowed profile gap penalty
and a δ error.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.D.DyadicWindowApproximation
public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.L.LocalPairingLowerBounds
public import P.AuxiliaryBounds.W.WeightedIndicatorMassIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingLowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : SampleDomain → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : SampleDomain → ZMod (p ^ n)}


def windowedProfileGap (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m))

set_option maxHeartbeats 800000 in
theorem pairing_lower_bound_assembly (hW : StandardWindowConventions) (ha : ∀ w, IsDecreasingProfile n (a w)) (hc : ∀ w, IsDecreasingProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ admissibleInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (hWitness : v ∉ N) (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : SampleDomain → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = admissibleInterval p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, IsDecreasingProfile n (a' w) ∧ IsDecreasingProfile n (c' w)) →
      (∀ w m, ∀ μ ∈ admissibleInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ admissibleInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → IsDecreasingProfile n φ →
      (∀ m, ∀ μ ∈ admissibleInterval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U γ m μ = positiveWeightExcess N (a' - c') m μ ∧
        tailProfile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ = lowerProjectiveProfile N a' c' m μ) →
      t * mass2 p n (lowerProjectiveProfile N a c) +
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
          N.card * t * pairing2 (partitionValue W (pair2 L Z')) y₀ - 3 * t * windowedProfileGap p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • partitionValue W (pair2 L Z')) (averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) +
          pairing2 (t • partitionValue W (pair2 L Z')) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          pairing2 (t • partitionValue W (pair2 L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with hKEqCard
  set Λ : ℝ := (logMeasure p).real Set.univ with hLambdaDef
  set G : ℝ := windowedProfileGap p n N a c with hGEq2
  have hThreeLeK : (3 : ℝ) ≤ k := by rw [hKEqCard]; exact_mod_cast hk
  have hLambdaNonneg : 0 ≤ Λ := measureReal_nonneg
  have htNonneg : (0 : ℝ) ≤ t := t.2
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ hMeasSet hUAux hUc hUProp hst haPrime hcPrime hγ hφ hrel
  have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo hLoPos3 hlo using hUProp
  have ha' : ∀ w, IsDecreasingProfile n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, IsDecreasingProfile n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with heDef
  have he0 : 0 ≤ e := by positivity
  have heMulK : e * k = 1 := by rw [heDef]; field_simp
  have hThreeELeOne : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left hThreeLeK he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [heDef, hKEqCard]
  have hTwoInvCardLeOne : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← hKEqCard, ← heDef]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub hTwoInvCardLeOne]; push_cast; rw [← hKEqCard, ← heDef]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with hHiDef
  set ℓ : ι → ℝ := fun i => weightMass p (indicatorWeight (U i)) with hEllDef
  set hiTrunc : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with hLowerDef
  have hEllNonneg : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ hiTrunc i ∧ hiTrunc i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [hLowerDef, NNReal.coe_min]; exact min_le_left _ _⟩
  have hMuLeHi : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have hHiNonneg : ∀ i, 0 ≤ hi i := fun i => by simp only [hHiDef]; nlinarith [hLoPos3 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := hLoPos3 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [hHiDef]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • partitionValue W (pair2 L Z') with hxDef
  have hIndexPairs : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + hiTrunc q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) x (averagedProjectiveFiltration S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := lower_bound_local_pairing S (N := N) hW (hMeasSet q.2) (hUI q.2) (hLoPos3 q.2) (hHiNonneg q.2) (hlo q.2) hm hk hE hWitness hF t hZ'
    rw [← hKEqCard, ← heDef] at h
    have hGammaNonneg15 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hGammaNonneg15
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : hiTrunc q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc hiTrunc q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (hEllNonneg q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg htNonneg (hEllNonneg q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [hEllDef, hLowerDef] at h hb ⊢
    linarith
  have hSumLe := Finset.sum_le_sum hIndexPairs
  rw [Finset.sum_sub_distrib] at hSumLe
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set weightedSum : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with hSumDef2
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with hS0_3
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * hiTrunc q.2 * ℓ q.2 with hStDef
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + hiTrunc q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * weightedSum + (1 - 3 * e) * St := by
    rw [hSumDef2, hStDef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [hS0_3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at hSumLe
  have hS0Nonneg : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (hEllNonneg q.2)
  have hStLeTS0 : St ≤ t * S0 := by
    rw [hStDef, hS0_3, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (hEllNonneg q.2)
      have hGammaNonneg15 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 hGammaNonneg15
      linarith
  have hτ : ∀ m, weightMass p (weightedIndicatorSum2 U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (integrable_weightedIndicatorSum hW hMeasSet hUI γ m).2
  have hWeightedSumEq : ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (weightedIndicatorSum2 U γ m) = weightedSum := by
    rw [hSumDef2, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSumEqS0 : ∑ m ∈ Finset.range n, weightMass p (weightedIndicatorSum2 U γ m) = S0 := by
    rw [hS0_3, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have hMassEq : mass2 p n (lowerProjectiveProfile N a' c') = mass2 p n φ + weightedSum + e * S0 := by
    rw [mass_add_weightedIndicator hW hMeasSet hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := lowerProjectiveProfile N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hWeightedSumEq, hSumEqS0]
    ring
  have hG' : windowedProfileGap p n N a' c' = (1 - 2 * e) * S0 := by
    unfold windowedProfileGap
    rw [← hSumEqS0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [logIntegral_cut_eq hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have hTruncSumPrimeLe : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a' - c') m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [hStDef, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := cutDist_min_le hW hMeasSet hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t hMuLeHi
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with hDDef3
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have hMassLePrimeAdd : mass2 p n (lowerProjectiveProfile N a c) ≤ mass2 p n (lowerProjectiveProfile N a' c') + D' := by
    have hScaled8 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hDDef3]; ring
    unfold ZeroEstimates.Cone.mass2
    rw [← hScaled8, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, hC1Le⟩ := meanProfile_measurable_bounded (N := N) ha hc j
    obtain ⟨hmPrime, cPrime, hCPrimeLe⟩ := meanProfile_measurable_bounded (N := N) ha' hc' j
    refine logIntegral_le_of_le_add hm1 hmPrime hC1Le hCPrimeLe hD0 fun μ hμ => ?_
    have := meanProfile_lipschitz (N := N) j μ fun w => hcPrime w j μ hμ
    rw [← hKEqCard] at this
    linarith [le_abs_self ((lowerProjectiveProfile N a c j μ : ℝ) - lowerProjectiveProfile N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, IsDecreasingProfile n (a₁ w)) → (∀ w, IsDecreasingProfile n (c₁ w)) →
      ∀ m, Measurable (positiveWeightExcess N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_excessProfile m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have hTruncSumLe : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a - c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N (a' - c') m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have hScaled8 : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hDDef3]; ring
    rw [← hScaled8, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := logInner_min_le_of_le_add (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => excessProfile_le_card_mul (N := N) hW _ m hμ)
      (fun μ hμ => excessProfile_le_card_mul (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := excessProfile_lipschitz (N := N) m μ fun w => hcPrime w m μ hμ
        rw [← hKEqCard] at this
        linarith [le_abs_self ((positiveWeightExcess N (a - c) m μ : ℝ) - positiveWeightExcess N (a' - c') m μ)]) t
    exact h
  have hLeGAddDPrime : windowedProfileGap p n N a' c' ≤ G + D' := by
    rw [hGEq2]
    have hScaled8 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hDDef3]; ring
    unfold windowedProfileGap
    rw [← hScaled8, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine logIntegral_le_of_le_add (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => excessProfile_le_card_mul (N := N) hW _ m hμ)
      (fun μ hμ => excessProfile_le_card_mul (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := excessProfile_lipschitz (N := N) m μ fun w => hcPrime w m μ hμ
    rw [← hKEqCard] at this
    linarith [neg_abs_le ((positiveWeightExcess N (a - c) m μ : ℝ) - positiveWeightExcess N (a' - c') m μ)]
  have hSAux := mass_mul_le_gram_pair S hφ hE hF t hZ'
  have hy : pairing2 x ((N.card : ℝ≥0) • y₀) = k * t * pairing2 (partitionValue W (pair2 L Z')) y₀ := by
    rw [hxDef, inner_smul_smul, NNReal.coe_natCast, ← hKEqCard]; ring
  have hOneLeKSubTwo : 1 ≤ k - 2 := by linarith
  have hOneSubTwoE : 1 - 2 * e = e * (k - 2) := by linarith [heMulK]
  have hDivKSubTwoEq : 3 * t * windowedProfileGap p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', hOneSubTwoE]; field_simp
  have hDivKSubTwoLe : 3 * t * windowedProfileGap p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * windowedProfileGap p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (windowedProfileGap p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (windowedProfileGap p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hLeGAddDPrime]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have hDPrimeDivLe : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) hOneLeKSubTwo
    linarith
  have hS0Bound : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ hLeGAddDPrime
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [hDDef3]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) hS0Nonneg
      linarith
    linarith
  have hDPrimeEq : D' = 2 * n * k * Λ * δ := by rw [hDDef3]; ring
  have hDeltaS0TermLe : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left hS0Bound h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have hDPrimeTermsLe : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [hDPrimeEq]; ring)
  have hTES0Nonneg : 0 ≤ t * e * S0 := by positivity
  have hEStLe : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left hStLeTS0 he0
    linarith
  have hA1 : t * mass2 p n (lowerProjectiveProfile N a c) ≤ t * (mass2 p n φ + weightedSum + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [hMassLePrimeAdd, hMassEq]) htNonneg
  rw [← hxDef] at hSAux
  linarith [hSumLe, hSAux, hy, hTruncSumLe, hTruncSumPrimeLe, hDivKSubTwoLe, hDivKSubTwoEq, hDeltaS0TermLe, hDPrimeTermsLe, hEStLe, hTES0Nonneg, hA1]


end ZeroEstimates.PairingLowerBounds
