/- Reading edition
Builds a cone family from weighted window splittings plus a constant base lift, and proves
Gram comparisons and profile summation identities showing the family has finite degree and
stabilizer-fixed fibres.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.PrimeCoordinates.T.ThreeBranchFrameLocalPairings
public import P.AuxiliaryBounds.D.DecreasingProfileToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.ProfileToolkit

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def coneFamily (S : Scheme2 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) : FrobeniusProjectiveFiltration p W.M :=
  coneSum (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    ProjectiveFiltration.constantLift _ (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def weightedIndicatorSum2 (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * indicatorWeight (U i) μ

def tailProfile (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U γ m μ


private theorem gram_split_le_window_gram {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : Uniform2 (pair2 E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ admissibleInterval p)
    (hUPrimeSubset : U' ⊆ admissibleInterval p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (hNonzero : m ≠ m' ∨ weightInner p (indicatorWeight U) (indicatorWeight U') = 0)
    (s : OnePoint (ZMod p)) :
    pairing2 (pairedCone S n (complementaryLayerProfile U m (N'.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (pairedCone S n (complementaryLayerProfile U' m' (N'.card : ℝ≥0)⁻¹) (partialLayerProfile U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      pairing2 (averagedProjectiveFiltration S n N' U m E₁ E₂) (averagedProjectiveFiltration S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with hEpsDef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hThreeLeK3 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hEpsEqInvK : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [hEpsDef, NNReal.coe_inv, NNReal.coe_natCast]
  have hEpsLeInvThree : (ε : ℝ) ≤ 3⁻¹ := by rw [hEpsEqInvK]; exact inv_anti₀ (by norm_num) hThreeLeK3
  have hkAux4 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hEpsLeComplement : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hkAux4]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile j (indicatorWeight V) i μ ≤ prefixProfile (j + 1) (indicatorWeight V) i μ := by
    intro V j i μ _
    unfold prefixProfile
    split_ifs <;> first | omega | simp
  have hStepLe14 := ProfileToolkit.isDecreasingProfile_truncatedRamp hU hUI (show m + 1 ≤ n by omega)
  have hCurrentBound := ProfileToolkit.isDecreasingProfile_truncatedRamp hU hUI hm.le
  have hUSuccAux := ProfileToolkit.isDecreasingProfile_truncatedRamp hU' hUPrimeSubset (show m' + 1 ≤ n by omega)
  have hUAux := ProfileToolkit.isDecreasingProfile_truncatedRamp hU' hUPrimeSubset hm'.le
  rw [gram_projectiveForm_same S (isDecreasingProfile_upperSplit hU hUI hm) (isDecreasingProfile_upperSplit hU' hUPrimeSubset hm') (isDecreasingProfile_lowerSplit hU hUI hm hkAux4)
    (isDecreasingProfile_lowerSplit hU' hUPrimeSubset hm' hkAux4) (fun i μ _ => lowerSplit_le_upperSplit hEpsLeComplement i μ)
    (fun i μ _ => lowerSplit_le_upperSplit hEpsLeComplement i μ) hE s]
  simp only [averagedProjectiveFiltration]
  rw [inner_smul_smul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (double_sum_gram_le_filtration N' _ _) (by positivity))
  rw [sum_sum_diag_offdiag N' _ (blockMinGram p n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile (m' + 1) (indicatorWeight U')) +
      blockMinGram p n (prefixProfile m (indicatorWeight U)) (prefixProfile m' (indicatorWeight U')))
    (blockMinGram p n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m' (indicatorWeight U')) + blockMinGram p n (prefixProfile m (indicatorWeight U)) (prefixProfile (m' + 1) (indicatorWeight U')))
    (fun v _ => gram_projectiveForm_same S hStepLe14 hUSuccAux hCurrentBound hUAux (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => gram_projectiveForm_distinct S hStepLe14 hUSuccAux hCurrentBound hUAux (hle U m) (hle U' m') hE hvw)]
  simp only [upperSplit_eq, lowerSplit_eq, truncatedRamp_eq, blockGram_smul_smul, cutOut_rampIndicator hUI, cutOut_rampIndicator hUPrimeSubset]
  rcases hNonzero with hNonzero | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub hkAux4, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [hEpsEqInvK] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (weightInner p (indicatorWeight U) (indicatorWeight U')) * hs
  · rw [hP]
    simp

private theorem gram_base_le_window_gram (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : Uniform2 (pair2 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : IsDecreasingProfile n φ) (s : OnePoint (ZMod p)) :
    pairing2 (pairedCone S n φ φ E₁ E₂ s) (pairedCone S n (complementaryLayerProfile U m (N'.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      pairing2 (ProjectiveFiltration.constantLift _ (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (averagedProjectiveFiltration S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with hEpsDef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hThreeLeK3 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hEpsEqInvK : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [hEpsDef, NNReal.coe_inv, NNReal.coe_natCast]
  have hEpsLeInvThree : (ε : ℝ) ≤ 3⁻¹ := by rw [hEpsEqInvK]; exact inv_anti₀ (by norm_num) hThreeLeK3
  have hkAux4 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hEpsLeComplement : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hkAux4]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hStepLe14 := ProfileToolkit.isDecreasingProfile_truncatedRamp hU hUI (show m + 1 ≤ n by omega)
  have hCurrentBound := ProfileToolkit.isDecreasingProfile_truncatedRamp hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ admissibleInterval p, prefixProfile m (indicatorWeight U) i μ ≤ prefixProfile (m + 1) (indicatorWeight U) i μ := by
    intro i μ _
    unfold prefixProfile
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (avg_gram_le_gram_averaged S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', pairing2 (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ w) =
        blockMinGram p n φ (prefixProfile (m + 1) (indicatorWeight U)) + blockMinGram p n φ (prefixProfile m (indicatorWeight U)) := by
    intro w _
    rw [← projectiveForm_diag_const S hφ hE w]
    exact gram_projectiveForm_same S hφ hStepLe14 hφ hCurrentBound (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    gram_projectiveForm_same S hφ (isDecreasingProfile_upperSplit hU hUI hm) hφ (isDecreasingProfile_lowerSplit hU hUI hm hkAux4) (fun _ _ _ => le_rfl)
      (fun i μ _ => lowerSplit_le_upperSplit hEpsLeComplement i μ) hE s]
  simp only [upperSplit_eq, lowerSplit_eq, truncatedRamp_eq, blockGram_smul_right, cutOut_rampIndicator hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub hkAux4, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem sum_range_ite_eq_filter_add (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem sum_lower_split_add_eq {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • complementaryLayerProfile (U q.2) q.1 ε) + φ =
      fun m μ => tailProfile n U γ φ m μ + weightedIndicatorSum2 U γ m μ - ε * weightedIndicatorSum2 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → weightedIndicatorSum2 U γ j μ = 0 := fun h => by simp [weightedIndicatorSum2, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * complementaryLayerProfile (U i) m ε j μ =
      if j < m then weightedIndicatorSum2 U γ m μ else if j = m then (1 - ε) * weightedIndicatorSum2 U γ m μ else 0 := by
    intro m
    unfold complementaryLayerProfile weightedIndicatorSum2
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_range_ite_eq_filter_add j _ hτ, tsub_mul, one_mul]
  simp only [tailProfile]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem sum_upper_split_add_eq {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • partialLayerProfile (U q.2) q.1 ε) + φ =
      fun m μ => tailProfile n U γ φ m μ + ε * weightedIndicatorSum2 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → weightedIndicatorSum2 U γ j μ = 0 := fun h => by simp [weightedIndicatorSum2, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * partialLayerProfile (U i) m ε j μ =
      if j < m then weightedIndicatorSum2 U γ m μ else if j = m then ε * weightedIndicatorSum2 U γ m μ else 0 := by
    intro m
    unfold partialLayerProfile weightedIndicatorSum2
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_range_ite_eq_filter_add j _ hτ]
  simp only [tailProfile]
  ring

theorem cone_family_properties (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : Uniform2 (pair2 E₁ E₂))
    {U : ι → Set ℝ} (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ admissibleInterval p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : IsDecreasingProfile n φ) :
    (coneFamily S n N' U γ φ E₁ E₂).HasFiniteDegree2 ∧ (∀ s', Invariant2 (pair2 E₁ E₂) ((coneFamily S n N' U γ φ E₁ E₂).eval2 s')) ∧
      (∀ s : OnePoint (ZMod p), (coneFamily S n N' U γ φ E₁ E₂).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
        pairedCone S n (fun m μ => tailProfile n U γ φ m μ + weightedIndicatorSum2 U γ m μ - (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ)
          (fun m μ => tailProfile n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * ProjectiveFiltration.filtrationScore N z (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂)) +
            ProjectiveFiltration.filtrationScore N z (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          ProjectiveFiltration.filtrationScore N z (coneFamily S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with hEpsDef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hThreeLeK3 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hEpsEqInvK : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [hEpsDef, NNReal.coe_inv, NNReal.coe_natCast]
  have hEpsLeInvThree : (ε : ℝ) ≤ 3⁻¹ := by rw [hEpsEqInvK]; exact inv_anti₀ (by norm_num) hThreeLeK3
  have hkAux4 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hEpsLeComplement : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right hkAux4]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → FrobeniusProjectiveFiltration p W.M, ξ = fun q => γ q.1 q.2 • averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : FrobeniusProjectiveFiltration p W.M,
      c₀ = ProjectiveFiltration.constantLift _ (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have hXiEqSmul : ∀ q, ξ q = γ q.1 q.2 • averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : coneFamily S n N' U γ φ E₁ E₂ = coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have hFstLtN : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).HasFiniteDegree2 := fun q hq => by
    rw [hXiEqSmul]
    exact (averaged_filtration_hasFiniteDegree S hW (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hk hE).smul _
  have hCZeroProp : c₀.HasFiniteDegree2 := by
    rw [hc₀]
    exact AbcCriteria.constant_lift_has_finite_degree _
  have hBoxSumProp : (coneSum (Finset.range n ×ˢ Finset.univ) ξ).HasFiniteDegree2 := (score_box_sum_superadditive _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ hBoxSumProp.box hCZeroProp, ?_, ?_, ?_⟩
  · intro s' g hg
    have hActEqSmul : ∀ y : W.M.F, FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit) y = g • y := fun y => rfl
    have hActBoxSumAddEq : ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) (coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [map_join, toFiltration_zero]
      congr 1
      · refine DigitPartitionGeometry.finsetBoxSum_congr fun q hq => ?_
        rw [hXiEqSmul, averagedProjectiveFiltration, hEval6, toFiltration_smul2, toFiltration_smul2, ← projective_limit_map_filtration]
        have hz : (fun v => FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit)
            (pairedCone S n (prefixProfile (q.1 + 1) (indicatorWeight (U q.2))) (prefixProfile q.1 (indicatorWeight (U q.2))) E₁ E₂
              (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) =
            fun v => pairedCone S n (prefixProfile (q.1 + 1) (indicatorWeight (U q.2))) (prefixProfile q.1 (indicatorWeight (U q.2))) E₁ E₂
              (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v) := by
          funext v
          rw [hActEqSmul]
          exact Invariance2.Invariant2.of_pairedCone S (ProfileToolkit.isDecreasingProfile_truncatedRamp (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq))
            (ProfileToolkit.isDecreasingProfile_truncatedRamp (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq).le) hE _ g hg
        rw [hz]
      · refine ProjectiveFiltration.ext_genericFiber _ _ fun t => ?_
        rw [ProjectiveFiltration.generic_fiber_hom, hc₀, ProjectiveFiltration.genericFiber_constantLift, hActEqSmul]
        exact Invariance2.Invariant2.of_pairedCone S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).eval2 s' =
        FiniteRankModel.mapFiltration (W.act.hom g) (W.hActDim g Unit) ((coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).eval2 s') :=
          (hActEqSmul _).symm
      _ = (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) (coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).eval2 s' :=
          (ProjectiveFiltration.generic_fiber_hom _ _ _ _).symm
      _ = (coneSum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).eval2 s' := by rw [hActBoxSumAddEq]
  · intro s
    obtain ⟨ℒ, hFamily, hmem⟩ := exists_flat_cone_containing S hE s
    have hFirstTermSpec : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), IsDecreasingProfile n (complementaryLayerProfile (U q.2) q.1 ε) :=
      fun q hq => isDecreasingProfile_upperSplit (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq)
    have hSecondTermSpec : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), IsDecreasingProfile n (partialLayerProfile (U q.2) q.1 ε) :=
      fun q hq => isDecreasingProfile_lowerSplit (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hkAux4
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
        γ q.1 q.2 • pairedCone S n (complementaryLayerProfile (U q.2) q.1 ε) (partialLayerProfile (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [hXiEqSmul, ProjectiveFiltration.eval_smul_of_ne_zero, averaged_filtration_genericFiber S hW (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hk hE s]
    have hIndexPairs : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • pairedCone S n (complementaryLayerProfile (U q.2) q.1 ε) (partialLayerProfile (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => hFamily.smul _ _ (hmem _ _ (hFirstTermSpec q hq) (hSecondTermSpec q hq))
    have hB : (coneSum (Finset.range n ×ˢ Finset.univ) ξ).eval2 (embed2 (K := PrimeFieldClosure p) p s) =
        coneSum (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • pairedCone S n (complementaryLayerProfile (U q.2) q.1 ε) (partialLayerProfile (U q.2) q.1 ε) E₁ E₂ s := by
      rw [generic_fiber_box_sum _ ξ _ ⟨ℒ, hFamily, fun q hq => (hfq q hq).symm ▸ hIndexPairs q hq⟩ ?_]
      · exact DigitPartitionGeometry.finsetBoxSum_congr hfq
      · intro q hq q' hq' hNonzero
        rw [hfq q hq, hfq q' hq', hXiEqSmul, hXiEqSmul, inner_smul_smul, inner_smul_smul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine gram_split_le_window_gram S hk hE (hUMeasurable2 q.2) (hUMeasurable2 q'.2) (hUI q.2) (hUI q'.2) (hFstLtN q hq) (hFstLtN q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (logInner_rampIndicator_disjoint (hPairwiseDisjoint2 fun h => hNonzero (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.eval2 (embed2 (K := PrimeFieldClosure p) p s) = pairedCone S n φ φ E₁ E₂ s := by
      rw [hc₀, ProjectiveFiltration.genericFiber_constantLift, projectiveForm_diag_const S hφ hE s]
    have hBoxSumGram : pairing2 ((coneSum (Finset.range n ×ˢ Finset.univ) ξ).eval2 (embed2 (K := PrimeFieldClosure p) p s))
        (c₀.eval2 (embed2 (K := PrimeFieldClosure p) p s)) ≤ pairing2 (coneSum (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, inner_comm, DigitPartitionGeometry.gram_finset_box_sum hFamily (hmem _ _ hφ hφ) hIndexPairs,
        inner_comm (coneSum (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (sum_gram_le_gram_boxSum2 c₀ _ ξ)
      rw [hXiEqSmul, inner_smul_right2, inner_smul_right2, hc₀]
      exact mul_le_mul_of_nonneg_left (gram_base_le_window_gram S hW hk hE (hUMeasurable2 q.2) (hUI q.2) (hFstLtN q hq) hφ s)
        (by positivity)
    rw [hsum, ProjectiveFiltration.genericFiber_box_of_gram_le _ _ _ hBoxSumGram, hB, hr, boxSum_shearPair S hE s _ _ _ _ hFirstTermSpec hSecondTermSpec,
      ← projectiveForm_add_profiles S (isDecreasingProfile_sum _ fun q hq => isDecreasingProfile_smul3 (hFirstTermSpec q hq) _) hφ
        (isDecreasingProfile_sum _ fun q hq => isDecreasingProfile_smul3 (hSecondTermSpec q hq) _) hφ hE s,
      sum_lower_split_add_eq hγ φ hkAux4, sum_upper_split_add_eq hγ φ]
  · intro N z
    have h1 := (score_box_sum_superadditive _ ξ hfin N z).2
    have h2 := ProjectiveFiltration.finiteDegree_box_and_score_le N z hBoxSumProp hCZeroProp
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ProjectiveFiltration.filtrationScore N z (ξ q) =
        (γ q.1 q.2 : ℝ) * ProjectiveFiltration.filtrationScore N z (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [hXiEqSmul]
      exact ProjectiveFiltration.filtrationScore_smul N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end ZeroEstimates.Cone
