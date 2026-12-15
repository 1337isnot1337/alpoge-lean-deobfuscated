/- Reading edition
Proves monotonicity and box-sum scaling for bounded strips and establishes flatness for
weighted box sums combining gathered terms with partition elements under polynomial
cardinality bounds.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.S.SingleGatheredTermStripBound
public import P.Zeta.B.BoundedStripsForGatheredPoints
public import P.Zeta.L.LocalPartitionStripBound
import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GatheredSumEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem boundedStrip_mono {w : Quantitative2.Setup2 L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : NearBoundedPoint w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : NearBoundedPoint w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', IsBoundedBy.mono hz' hρ, hd.trans ho⟩

private theorem boundedStrip_finsetBoxSum {w : Quantitative2.Setup2 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, NearBoundedPoint w.toExt ρ o (u i)) : NearBoundedPoint w.toExt (s.card * ρ) (s.card * o) (coneSum s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, NearBoundedPoint w.toExt ρ o (u i)) →
      NearBoundedPoint w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, GenericFiberSampling.isBoundedBy_zero (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact RealizationSystem.bounded_strip_box_add hx hr
  unfold coneSum
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem first_moment_finset_box_sum_eq_zero3 {w : Quantitative2.Setup2 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).mean2 = 0) : (coneSum s u).mean2 = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).mean2 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, Filtration2.degree_box, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold coneSum
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem norm_from_zero_le_norm_add_dist {w : Quantitative2.Setup2 L} (x y : w.W.M.F) : norm2 x ≤ norm2 y + dist x y := by
  have h0 : ∀ z : w.W.M.F, norm2 z = dist 0 z := fun z => by rw [← dist_self_box (0 : w.W.M.F) z, zero_box]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem isFlatAt_boxSum_gather_partition : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → GaloisWeightFamily L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, SampleDomain → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, Uniform2 (X i)) → (∀ j, Uniform2 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.IsFlatAt ((coneSum Finset.univ fun i => s i • E.ℛ.evalOrZero (a i) (q i) (X i)) ⊞₂
        coneSum Finset.univ fun j => t j • partitionValue E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := boundedStrip_gatherAt (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have hWithinBoundsZero : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZNonneg : (0 : ℝ) ≤ E.Z := zero_le_one.trans hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hZPowLeT : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneLeZ (hk.trans (le_max_right _ _))).trans hZT
  have hTenPowEightLeT : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.hundred_le 4
      _ ≤ E.sc.T := hZPowLeT 4 (by omega)
  have hFourZPowLeSqrtT : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.hundred_le]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := hZPowLeT _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have hZPowLeFourthRootT : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hFourthRootTNonneg : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hTPos.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZNonneg κ) hFourthRootTNonneg (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZPowLeT _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt hOneLeT
  have hSqrtTMulSelf : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt hTPos.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      NearBoundedPoint E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.evalOrZero (a i) (q i) (X i)) :=
    fun i _ => RealizationSystem.bounded_strip_smul_of_le_one (hs i) (hc₀ E hWithinBoundsZero m (q i) (a i) (X i) (hF i) (hX i))
  have hScaledPartitionEstimate : ∀ j ∈ (Finset.univ : Finset μ),
      NearBoundedPoint E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • partitionValue E.w.W (Y j)) := by
    intro j _
    refine RealizationSystem.bounded_strip_smul_of_le_one (ht j) (LocalPartitionStrip.partition_bounded_strip_of_entropy_le E.w (hY j).1 hTenPowEightLeT ?_)
    rw [(hY j).H]
    exact (hΓ j).trans hZPowLeFourthRootT
  have hCombinedEstimate := RealizationSystem.bounded_strip_box_add (boundedStrip_finsetBoxSum _ _ hrd) (boundedStrip_finsetBoxSum _ _ hScaledPartitionEstimate)
  rw [Finset.card_univ, Finset.card_univ] at hCombinedEstimate
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have hCardSumLeT : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hCardSumLeT (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)).trans (by linarith)
  unfold ZeroDensityData2.IsFlatAt Small2
  refine ⟨⟨?_, ?_⟩, boundedStrip_mono hCombinedEstimate (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.evalOrZero (a i) (q i) (X i)).mean2 = 0 := by
      intro i _
      have hmem : (E.ℛ.evalOrZero (a i) (q i) (X i), E.ℛ.evalOrZero (a i) (q i) (X i)) ∈ gatheredPairSet E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.evalOrZero (a i) (q i) (X i)).mean2 = 0 := (E.indep.size _ _ hmem).1.1
      rw [Filtration2.degree_smul, h0, mul_zero]
    have hScaledFirstMomentZero : ∀ j ∈ (Finset.univ : Finset μ), (t j • partitionValue E.w.W (Y j)).mean2 = 0 := by
      intro j _
      have h0 : (partitionValue E.w.W (Y j)).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted (hY j).1)).1
      rw [Filtration2.degree_smul, h0, mul_zero]
    rw [Filtration2.degree_box, first_moment_finset_box_sum_eq_zero3 _ _ hm1, first_moment_finset_box_sum_eq_zero3 _ _ hScaledFirstMomentZero, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := hCombinedEstimate
    have hMassOne : AuxiliaryTheory.mass2 (E.w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact E.w.W.mass
    have hZPrimeEstimate := GenericFiberSampling.norm_le_of_bounded2 hMassOne (by positivity) hz'
    refine (norm_from_zero_le_norm_add_dist _ z').trans ?_
    linarith

end ZetaTheory.GatheredSumEstimates

end
