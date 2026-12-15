/- Reading edition
Establishes band-constancy, support, and measurability of the glued band profile,
decomposes partition elements as box sums, and transfers prime-level cone Gram upper
bounds to the limit space.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.L.LocalToGlobalGramTransfer
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.I.IndependentPartitionRowMixtures
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.ZeroEstimates.G.GluedIndicatorWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

private theorem false_of_mem_bands_of_lt {g : ExtendedGridPoint} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) : False := by
  unfold ExtendedGridPoint.schemeTensor at hi hj
  obtain ⟨hi1, hIRight⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem band_index_eq_of_mem {g : ExtendedGridPoint} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i)
    (hj : μ ∈ g.schemeTensor j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (false_of_mem_bands_of_lt hβ h hi hj).elim
  · exact h
  · exact (false_of_mem_bands_of_lt hβ h hj hi).elim

private theorem mem_bandUnion_iff_mem_Ico {g : ExtendedGridPoint} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.schemeTensor i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.schemeTensor k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [band_index_eq_of_mem hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem isBandConstant_bandUnionProfile {g : ExtendedGridPoint} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.IsBandConstant (bandUnionProfile g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold bandUnionProfile ZeroEstimates.glue2
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((mem_bandUnion_iff_mem_Ico hβ hμ).2 h), Set.indicator_of_mem ((mem_bandUnion_iff_mem_Ico hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((mem_bandUnion_iff_mem_Ico hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((mem_bandUnion_iff_mem_Ico hβ hμ').1 h'))]
    · rfl
  · unfold bandUnionProfile ZeroEstimates.glue2
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem bandUnionProfile_support_subset {g : ExtendedGridPoint} {m l L : ℕ} :
    ∀ j μ, bandUnionProfile g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i := by
  intro j μ h
  unfold bandUnionProfile ZeroEstimates.glue2 at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem measurableSet_bandUnion2 (g : ExtendedGridPoint) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold ExtendedGridPoint.schemeTensor; exact measurableSet_Ioc

private theorem wideScaleParameters_pow {c k j : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hW : GridParameters c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : GridParameters j sc g (sc.T ^ k) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hW.2.2.1
  have hTLeTPowK : sc.T ≤ sc.T ^ k := le_self_pow₀ hOneLeT5 (by omega)
  have hTPowKPowJLeTPowC : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLeT5 hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hOneLeBeta3 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5) hkj
  obtain ⟨h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound⟩ := hW
  refine ⟨h1.trans hTLeTPowK, h2.trans hTLeTPowK, hTPowKPowJLeTPowC.trans h3, hb.trans h4, hb.trans h5, hDepthExpLower, fun P hP => ?_, hAuxBound⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) hTPowKPowJLeTPowC
  gcongr

private theorem partitionElement_eq_finsetBoxSum {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : SampleDomain → Box Q} (hB : Uniform2 B') :
    partitionValue w.A.toEquivariantModel B' = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun α o => B' o α)).1 hB
  have h := partition_subfamily_eq_mixRows w.A.toEquivariantModel ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold ZeroEstimates.mixRows
  refine finsetBoxSum_congr fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem gram_partitionElement_le_of_cone (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.ForMostGoodPrimes (1 / 4) (fun P =>
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
          (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 fun o => liftAdd (B' o) (Z o) α) ω) ≤ sc.τ) →
          pairing2 (w.A.restrictValue P x) (partitionValue (w.A.res P) B') ≤
            pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n (bandUnionProfile g m l L) (E α)) (partitionValue (w.A.res P) B') + δ) →
      pairing2 x (partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, hcf2⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hS (c₁ + 1)
  obtain ⟨cF, hcF⟩ := exists_exponent_vanishing_weights2 hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ hQZeroLeT hK hExp hm hqBound hNUpper hLogQ hQLe hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have hExponentProductLeC : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, hEnvAux⟩, hW⟩ := hR'
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hW.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P₀ hP₀).2
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ hOneLeT5 hc1))
  have hInvTPowPos : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have hInvTPowLeOneDivT : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ hTPos (le_self_pow₀ hOneLeT5 (by omega))
  have hTauLeE : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      have := sc.power_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT5
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.tPowInvPos.le hTPos.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT5
  have hTauLeFourthPow : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.tauBound2
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    hTauLeFourthPow.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le)
      (div_le_div_of_nonneg_right hee' hTPos.le) 4)
  have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
  have hGRatioPowLeLambda : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg hGNonneg hInvTPowPos.le)
      (div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos hee') 20) sc.lambdaLe
  let sc' : InfiniteDepthScaling := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.bounded2,
    sc.one_le_n, sc.depthBound2, sc.hundred_le_T, sc.threshold_le_half, hInvTPowPos, hInvTPowLeOneDivT, sc.tauPos, hτ', hGRatioPowLeLambda⟩
  have hBetaTPowBound : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hOneLeBeta3 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hOneLeBetaMulT hExponentProductLeC
  have hStepSpec : IsDecreasingProfile sc.n (bandUnionProfile g m l L) := glue_isBounded hm (measurableSet_bandUnion2 g l L)
  have hon : g.IsBandConstant (bandUnionProfile g m l L) := isBandConstant_bandUnionProfile (by linarith) hK
  have hStepLeOne : ∀ j μ, bandUnionProfile g m l L j μ ≤ 1 := fun j μ => glue_le_one _ _ _ _
  have hVanishingWeights : ∀ α, Nonempty (w.VanishingWeights sc' (Q α) (bandUnionProfile g m l L)) := fun α => by
    refine hcF w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ hOneLeT5 (by omega)) le_rfl
      (wideScaleParameters_pow hW (by omega) hExponentProductLeC) (hBetaTPowBound.trans hG) ?_ hEnvAux _ (Q α) hStepSpec hon hStepLeOne ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ hOneLeT5 hExponentProductLeC
      exact hTauLeE.trans h1
    · exact (mul_le_mul_of_nonneg_left hBetaTPowBound hYPowNonneg).trans (hQLe α)
    · rw [← Real.exp_log (hQPos α)]
      exact Real.exp_le_exp.2 (by linarith [hLogQ α])
  let J : ∀ α, w.VanishingWeights sc' (Q α) (bandUnionProfile g m l L) := fun α => (hVanishingWeights α).some
  have hUp : Uniform2 fun ω α => (B' ω α, Z ω α) :=
    hU.comp (uniform_fibers_equiv (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨hPairCoordNondeg, hPairCoordIndep⟩ := (nondegenerate_family_iff (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have hNondegPair : ∀ α, Uniform2 (pair2 (fun o => B' o α) (fun o => Z o α)) := hPairCoordNondeg
  have hNondegBCoord : ∀ α, Uniform2 fun o => B' o α := fun α => (nondegenerate_pair_iff.1 (hNondegPair α)).1
  have hNondegCombinedCoord : ∀ α, Uniform2 fun o => liftAdd (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := nondegenerate_pair_iff.1 (hNondegPair α)
    exact (Indep.shearMatrix h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have hCombinedDependsOnPair : ∀ α, determinedBy (fun o => liftAdd (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [liftAdd, h1, h2]
  have hNondegCombinedFamily : Uniform2 fun ω α => liftAdd (B' ω) (Z ω) α := nondegenerate_of_determined hUp hCombinedDependsOnPair hNondegCombinedCoord
  have hLocB : Loc B' := (nondegenerate_pair_iff.1 hU).1.1
  have hHBLeT : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := ZeroEstimates.entropy_le_log_card hLocB
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (hQPos α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLogQ α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hOneLeBetaMulT (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (hQPos α) hD]
      nlinarith [hQLe α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have hBetaPos : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have hTenCardLeT : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := ZetaTheory.SelectedCoordinatePairs.gram_le_of_local_cone_bounds w (sc := sc') (q := Q) (s := fun _ => bandUnionProfile g m l L) J
    (B := fun α ω => liftAdd (B' ω) (Z ω) α) hNondegCombinedFamily hq hTenCardLeT hLocB hHBLeT x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, pairing2 ((J α).Y fun o => liftAdd (B' o) (Z o) α) (partitionValue w.A.toEquivariantModel fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => liftAdd (B' o) (Z o) α) = shift2 (fun o => B' o α) (lift2 fun o => Z o α) := by
      funext o
      simp [liftAdd, shift2, lift2]
    rw [heq]
    have hScalePrimeSpec : ScaleConditions2 cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega)), hEnvAux⟩, GridParameters.antitone_exponent2 hW hOneLeT5 hcf⟩
    refine hcf2 w sc' g hScalePrimeSpec ((pow_le_pow_right₀ hOneLeBetaMulT hcf).trans hG) q₀ hq₀ hQZeroLeT l L hK hExp _ m hm
        (glue_isBounded le_rfl (measurableSet_bandUnion2 g l L)) hStepLeOne hon bandUnionProfile_support_subset (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (hNondegPair α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 hcf) (by positivity)) (hqBound α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by omega)) (Nat.cast_nonneg _))
        (hNUpper α)
    · linarith [hLogQ α]
  have hNondegB : Uniform2 B' := (nondegenerate_pair_iff.1 hU).1
  have hGramBound : pairing2 (w.combinedApproximant J fun α ω => liftAdd (B' ω) (Z ω) α) (partitionValue w.A.toEquivariantModel B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => liftAdd (B' o) (Z o) α).mean2 = 0 ∧
        Invariant2 (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => liftAdd (B' o) (Z o) α) := fun α =>
      ⟨(J α).toRationalApproximantFamily.mean _ (hNondegCombinedCoord α), ((J α).toRationalApproximantFamily.fix _ (hNondegCombinedCoord α)).mono (hCombinedDependsOnPair α)⟩
    have hy : ∀ α, (partitionValue w.A.toEquivariantModel fun o => B' o α).mean2 = 0 ∧
        Invariant2 (fun ω => (B' ω α, Z ω α)) (partitionValue w.A.toEquivariantModel fun o => B' o α) := fun α =>
      ⟨ZeroEstimates.firstMoment_partitionElement _ (hNondegBCoord α).1, (partitionElement_fixedByStabilizer (hNondegBCoord α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (ZeroEstimates.splitPowerCoordinates hPairCoordIndep hx hy).2.2
    show pairing2 (coneSum Finset.univ fun α => (J α).Y fun o => liftAdd (B' o) (Z o) α) (partitionValue w.A.toEquivariantModel B') ≤ _
    rw [partitionElement_eq_finsetBoxSum (w := w) hNondegB, hreg]
    calc ∑ α, pairing2 ((J α).Y fun o => liftAdd (B' o) (Z o) α) (partitionValue w.A.toEquivariantModel fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 hTPos.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hPartitionBound : 1 * pairing2 (w.combinedApproximant J fun α ω => liftAdd (B' ω) (Z ω) α) (partitionValue w.A.toEquivariantModel B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine hGramBound.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have hScaledECardBound : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add hPartitionBound (le_refl δ)) hScaledECardBound).trans ?_)
  linarith

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound
