/- Reading edition
Combines block Gram identities and residue approximations to compare gathered norms,
distances, and Gram pairings with profile energies, giving explicit error bounds.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredEnergyEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}

theorem block_min_gram_eq_of_window_support {p : ℕ} [Fact p.Prime] (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    ZeroEstimates.Cone.blockMinGram p n a b = crossEnergy n a b := by
  unfold ZeroEstimates.Cone.blockMinGram crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cutOutInWeight_eq_self hW hlo (ha m), cutOutInWeight_eq_self hW hlo (hb m)]
  unfold AuxiliaryTheory.CoordinateModels.logInner
  refine integral_logMeasure_eq fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem gram_cone_sum_eq_sum_block_min_gram (w₀ : ZeroEstimates.Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α))
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    pairing2 (w₀.coneSum2 P n A E) (w₀.coneSum2 P n B E) = ∑ α, ZeroEstimates.Cone.blockMinGram (P : ℕ) n (A α) (B α) := by
  have hPointsEq : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.coneSum2 P n C E =
      (w₀.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold ZeroEstimates.Setup2.coneSum2 ZeroEstimates.Cone.coneSum2
    simp only [ZeroEstimates.Setup2.cone2, dif_pos hP]
    exact (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_filtration_box_sum _ _ _ _).symm
  rw [hPointsEq A, hPointsEq B, ((w₀.core P).gram_norm_pushforward _ _).1]
  exact ZeroEstimates.Cone.gram_cone_sum_eq_block_sum (w₀.sys P hP) hA hB hE

theorem combined_point_energy_estimates {ν : Type} [Fintype ν] [DecidableEq ν] (params : InfiniteDepthScaling) (hCLogTNonneg : w.supportedSet ≤ params.T) (hIn : w.Support2 params.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, IsDecreasingProfile params.n (A i)) (hA' : ∀ i, IsDecreasingProfile params.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < params.lo) (hLocalCondition7 : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < params.lo)
    {V : ν → SampleDomain → 𝓞 L} {x x' : w.W.M.F} (hx : w.IsGoodCombinedPoint params A V x) (hx' : w.IsGoodCombinedPoint params A' V x')
    (exists_nondegenerate_residue_approx : ∀ P ∈ params.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ params.n), w.conjugatesNearResidues P params.n params.τ E V) :
    0 ≤ ∑ i, crossEnergy params.n (A i) (A i) ∧ 0 ≤ ∑ i, crossEnergy params.n (A' i) (A' i) ∧
    |norm2 x - √(∑ i, crossEnergy params.n (A i) (A i))| ≤ params.e ∧
    |norm2 x' - √(∑ i, crossEnergy params.n (A' i) (A' i))| ≤ params.e ∧
    0 ≤ ∑ i, (crossEnergy params.n (A i) (A i) + crossEnergy params.n (A' i) (A' i) - 2 * crossEnergy params.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (crossEnergy params.n (A i) (A i) + crossEnergy params.n (A' i) (A' i) -
      2 * crossEnergy params.n (A i) (A' i)))| ≤ 15 * params.e := by
  classical
  set normA := ∑ i, crossEnergy params.n (A i) (A i) with hNormLe17
  set normB := ∑ i, crossEnergy params.n (A' i) (A' i) with hNB
  set normSum := ∑ i, (crossEnergy params.n (A i) (A i) + crossEnergy params.n (A' i) (A' i) -
      2 * crossEnergy params.n (A i) (A' i)) with hGramLe7
  have he := params.tPowInvPos
  have hBound : ∀ P ∈ params.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ params.n), w.conjugatesNearResidues P params.n params.τ E V →
      norm2 (w.toBase5.coneSum2 P params.n A E) = √normA ∧ norm2 (w.toBase5.coneSum2 P params.n A' E) = √normB ∧
      dist (w.toBase5.coneSum2 P params.n A E) (w.toBase5.coneSum2 P params.n A' E) = √normSum ∧ 0 ≤ normA ∧ 0 ≤ normB ∧ 0 ≤ normSum := by
    intro P hP E hE
    have h7 := params.ω.primeGe P hP
    have hlo : params.lo ≤ (P : ℝ) := (params.bounded2 P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, IsDecreasingProfile params.n (C i)) → (∀ i, IsDecreasingProfile params.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < params.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < params.lo) →
        pairing2 (w.toBase5.coneSum2 P params.n C E) (w.toBase5.coneSum2 P params.n C' E) = ∑ i, crossEnergy params.n (C i) (C' i) := by
      intro C C' hC hC' hsC hComponent3
      rw [gram_cone_sum_eq_sum_block_min_gram w.toBase5 h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction hlo (hsC i) (hComponent3 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' hLocalCondition7 hLocalCondition7
    have hApplied := g A A' hA hA' hsA hLocalCondition7
    rw [inner_self, ← hNormLe17] at g1
    rw [inner_self, ← hNB] at g2
    have hFirstNonneg3 : 0 ≤ normA := g1 ▸ sq_nonneg _
    have hTermNonneg7 : 0 ≤ normB := g2 ▸ sq_nonneg _
    have hDistSqEq : dist (w.toBase5.coneSum2 P params.n A E) (w.toBase5.coneSum2 P params.n A' E) ^ 2 = normSum := by
      have hip : pairing2 (w.toBase5.coneSum2 P params.n A E) (w.toBase5.coneSum2 P params.n A' E) =
          (norm2 (w.toBase5.coneSum2 P params.n A E) ^ 2 + norm2 (w.toBase5.coneSum2 P params.n A' E) ^ 2 -
            dist (w.toBase5.coneSum2 P params.n A E) (w.toBase5.coneSum2 P params.n A' E) ^ 2) / 2 := rfl
      rw [hGramLe7, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hNormLe17, ← hNB, ← hApplied, ← g1, ← g2,
        hip]
      ring
    have hRightNonneg : 0 ≤ normSum := hDistSqEq ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, hFirstNonneg3, hTermNonneg7, hRightNonneg⟩
    · rw [← g1, Real.sqrt_sq (normOf_nonneg _)]
    · rw [← g2, Real.sqrt_sq (normOf_nonneg _)]
    · rw [← hDistSqEq, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, hMemX⟩ := hx
  obtain ⟨-, hAxPrime, hMem11⟩ := hx'
  have hM2 := PrimeWeights2.ForMostGoodPrimes.conj2 params.ω hMemX hMem11
  obtain ⟨P0, hP0, hP0Mem, hP0Aux⟩ := PrimeWeights2.ForMostGoodPrimes.exists params.ω hM2 (by norm_num)
  obtain ⟨standardEnv, hENonneg⟩ := exists_nondegenerate_residue_approx P0 hP0
  obtain ⟨n1, hHouseNonneg, sampleDegrees, hFirstNonneg3, hTermNonneg7, hRightNonneg⟩ := hBound P0 hP0 standardEnv hENonneg
  have d1 : dist (w.reduce2 P0 x) (w.toBase5.coneSum2 P0 params.n A standardEnv) ≤ params.e := hP0Mem standardEnv hENonneg
  have d2 : dist (w.reduce2 P0 x') (w.toBase5.coneSum2 P0 params.n A' standardEnv) ≤ params.e := hP0Aux standardEnv hENonneg
  have hSp : P0 ∈ w.SubFamily := hIn hP0
  have r1 : norm2 (w.reduce2 P0 x) = norm2 x := (w.reduceAt_firstMoment_and_norm hSp x).2
  have r2 : norm2 (w.reduce2 P0 x') = norm2 x' := (w.reduceAt_firstMoment_and_norm hSp x').2
  refine ⟨hFirstNonneg3, hTermNonneg7, ?_, ?_, hRightNonneg, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← hHouseNonneg]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have hDistLe := w.local_map_dist_le P0 x x'
      have t : dist (w.toBase5.coneSum2 P0 params.n A standardEnv) (w.toBase5.coneSum2 P0 params.n A' standardEnv) ≤
          dist (w.reduce2 P0 x) (w.toBase5.coneSum2 P0 params.n A standardEnv) + dist (w.reduce2 P0 x) (w.reduce2 P0 x') +
            dist (w.reduce2 P0 x') (w.toBase5.coneSum2 P0 params.n A' standardEnv) := by
        have := dist_triangle4 (w.toBase5.coneSum2 P0 params.n A standardEnv) (w.reduce2 P0 x) (w.reduce2 P0 x') (w.toBase5.coneSum2 P0 params.n A' standardEnv)
        rw [dist_comm (w.toBase5.coneSum2 P0 params.n A standardEnv) (w.reduce2 P0 x)] at this
        exact this
      rw [sampleDegrees] at t
      linarith
    ·
      have hM : params.ω.ForMostGoodPrimes (1 / 10 + 1 / 10) fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ √normSum + 2 * params.e := by
        refine PrimeWeights2.ForMostGoodPrimes.mono params.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := exists_nondegenerate_residue_approx P hP
        obtain ⟨-, -, sampleDeg, -⟩ := hBound P hP E hE
        have e1 : dist (w.reduce2 P x) (w.toBase5.coneSum2 P params.n A E) ≤ params.e := hPQ.1 E hE
        have e2 : dist (w.reduce2 P x') (w.toBase5.coneSum2 P params.n A' E) ≤ params.e := hPQ.2 E hE
        have hDistLeE : dist (w.toBase5.coneSum2 P params.n A' E) (w.reduce2 P x') ≤ params.e := (dist_comm _ _).trans_le e2
        calc dist (w.reduce2 P x) (w.reduce2 P x')
            ≤ dist (w.reduce2 P x) (w.toBase5.coneSum2 P params.n A E) +
                dist (w.toBase5.coneSum2 P params.n A E) (w.toBase5.coneSum2 P params.n A' E) +
                dist (w.toBase5.coneSum2 P params.n A' E) (w.reduce2 P x') := dist_triangle4 _ _ _ _
          _ ≤ params.e + √normSum + params.e := add_le_add (add_le_add e1 sampleDeg.le) hDistLeE
          _ = √normSum + 2 * params.e := by ring
      have := w.dist_le_of_mostPrimes_close params hAx hAxPrime hIn hCLogTNonneg (by norm_num) hM
      linarith

theorem sum_unit_prod_snd (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem card_aut_eq_card_index2 (w : ZeroEstimates.Field.Quantitative2.Setup2 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem shift_chain_profile_energy_bounds {m : ℕ} {a : GaloisWeightFamily L} (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a) :
    (∀ τ, IsDecreasingProfile m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      totalCrossEnergy m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, hBound2⟩ := ha
  have hTY : sc.T ≤ sc.Y := ZeroEstimates.WideScale.wideScaleParameters_T_le_Y hW (by omega)
  obtain ⟨hK1, hK, hKBound, hlo, -⟩ := hW
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hKBound
  have hOneLtBetaT : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ hOneLtBetaT.le hTwoLeC3).trans hlo)
  refine ⟨fun τ => (hBound2 τ).1, fun τ => ZeroEstimates.WideScale.bandConstant_support_between (hBound2 τ).2.1 hOneLeBeta hK hlt, ?_⟩
  have hKEtaLeLog : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have hLogYNonneg : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have hMKEtaLe : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (hKEtaLeLog.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hLogYNonneg
      _ ≤ sc.T := sc.depthBound2
  unfold totalCrossEnergy
  calc ∑ τ, crossEnergy m (a τ) (a τ) ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (ZeroEstimates.selfPairing_le (hBound2 τ).2.1 (hBound2 τ).2.2 (hBound2 τ).1.1).trans hMKEtaLe
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, card_aut_eq_card_index2 w, nsmul_eq_mul]

theorem quantitative_approximation_bound (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    0 ≤ totalCrossEnergy m a a ∧ totalCrossEnergy m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ totalCrossEnergy m a' a' ∧
      totalCrossEnergy m a' a' ≤ Fintype.card w.D * sc.T ∧
      |norm2 (R.evalOrZero a q X) - √(totalCrossEnergy m a a)| ≤ sc.e ∧ |norm2 (R.evalOrZero a' q X) - √(totalCrossEnergy m a' a')| ≤ sc.e ∧
      0 ≤ energyDistanceSq m a a' ∧ |dist (R.evalOrZero a q X) (R.evalOrZero a' q X) - √(energyDistanceSq m a a')| ≤ 15 * sc.e := by
  obtain ⟨hCLogTNonneg, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨hst, hMid, hg⟩ := shift_chain_profile_energy_bounds hTwoLeC3 ha
  obtain ⟨hst', hMidPrime, hg'⟩ := shift_chain_profile_energy_bounds hTwoLeC3 ha'
  have hx := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  have hx' := GatheredPointApproximation.is_good_combined_point_gather_at R ha' hq hX
  have exists_nondegenerate_residue_approx : ∀ P ∈ (InfiniteDepthScaling.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n (InfiniteDepthScaling.depth sc m).τ E (fun _ => w.galoisIntegerLift 1 X) := by
    intro P hP
    have h := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, hEBound, hTwoLeE⟩ := h
    exact ⟨E, hEBound, fun α τ' => (hTwoLeE α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.tauPos])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, hLast⟩ := combined_point_energy_estimates (InfiniteDepthScaling.depth sc m) hCLogTNonneg hIn hA hA' (fun i => hMid i.2)
    (fun i => hMidPrime i.2) hx hx' exists_nondegenerate_residue_approx
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), crossEnergy (InfiniteDepthScaling.depth sc m).n (a i.2) (a i.2) = totalCrossEnergy m a a := by
    rw [hn, sum_unit_prod_snd (fun τ => crossEnergy m (a τ) (a τ))]; rfl
  have hSumEq : ∑ i : Unit × (L ≃ₐ[ℚ] L), crossEnergy (InfiniteDepthScaling.depth sc m).n (a' i.2) (a' i.2) = totalCrossEnergy m a' a' := by
    rw [hn, sum_unit_prod_snd (fun τ => crossEnergy m (a' τ) (a' τ))]; rfl
  have hSumAddEq : ∑ i : Unit × (L ≃ₐ[ℚ] L), (crossEnergy (InfiniteDepthScaling.depth sc m).n (a i.2) (a i.2) +
      crossEnergy (InfiniteDepthScaling.depth sc m).n (a' i.2) (a' i.2) - 2 * crossEnergy (InfiniteDepthScaling.depth sc m).n (a i.2) (a' i.2)) =
      energyDistanceSq m a a' := by
    rw [hn, sum_unit_prod_snd (fun τ => crossEnergy m (a τ) (a τ) + crossEnergy m (a' τ) (a' τ) -
      2 * crossEnergy m (a τ) (a' τ))]
    unfold energyDistanceSq totalCrossEnergy
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [hSumEq] at h2 h4
  rw [hSumAddEq] at h5 hLast
  exact ⟨h1, hg, h2, hg', h3, h4, h5, hLast⟩

theorem sq_error_le_of_sqrt_error {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (hNLe14 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem four_mul_card_index_le_scale {m : ℕ} {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, hGBound⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hT := sc.hundred_le_T
  rcases le_or_gt w.supportedSet 25 with h | h
  · linarith
  · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem norm_sq_dist_and_gram_bounds (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |norm2 (R.evalOrZero a q X) ^ 2 - totalCrossEnergy m a a| ≤ sc.e * (sc.T + 1) ∧
      |norm2 (R.evalOrZero a' q X) ^ 2 - totalCrossEnergy m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ^ 2 - energyDistanceSq m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ≤ √(energyDistanceSq m a a') + 15 * sc.e ∧ totalCrossEnergy m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨hReduce, hDistBound16, hDegreeAux, hDegree4, n1, hHouseNonneg, d0, d1⟩ := quantitative_approximation_bound R hc hTwoLeC3 ha ha' hq hX
  have h4 := four_mul_card_index_le_scale ha
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hNormLe17 : totalCrossEnergy m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : totalCrossEnergy m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := sq_error_le_of_sqrt_error (normOf_nonneg _) n1 hReduce hNormLe17 he.le (by linarith) hT
  have s2 := sq_error_le_of_sqrt_error (normOf_nonneg _) hHouseNonneg hDegreeAux hNB he.le (by linarith) hT
  have hsA : √(totalCrossEnergy m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(totalCrossEnergy m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hDistLe2 : dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ≤ norm2 (R.evalOrZero a q X) + norm2 (R.evalOrZero a' q X) := by
    have := dist_triangle (R.evalOrZero a q X) 0 (R.evalOrZero a' q X)
    rw [dist_comm 0 (R.evalOrZero a' q X)] at this
    exact this
  rw [abs_le] at n1 hHouseNonneg d1
  have hSqrtLe : √(energyDistanceSq m a a') ≤ sc.T + 1 := by linarith
  have hGramLe7 : energyDistanceSq m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc energyDistanceSq m a a' = √(energyDistanceSq m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrtLe 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have hSqrtBound6 := sq_error_le_of_sqrt_error dist_nonneg (abs_le.2 d1) d0 hGramLe7 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, hDistBound16⟩
  calc |dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ^ 2 - energyDistanceSq m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := hSqrtBound6
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem abs_gram_gather_sub_profile_gram_le (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c)
    (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : |pairing2 (R.evalOrZero a q X) (R.evalOrZero a' q X) - totalCrossEnergy m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, hSqrtBound6, -, -⟩ := norm_sq_dist_and_gram_bounds R hc hTwoLeC3 ha ha' hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hip : pairing2 (R.evalOrZero a q X) (R.evalOrZero a' q X) = (norm2 (R.evalOrZero a q X) ^ 2 + norm2 (R.evalOrZero a' q X) ^ 2 -
      dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ^ 2) / 2 := rfl
  have hG : totalCrossEnergy m a a' = (totalCrossEnergy m a a + totalCrossEnergy m a' a' - energyDistanceSq m a a') / 2 := by unfold energyDistanceSq; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 hSqrtBound6 ⊢
  have hLinLeSq : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left hLinLeSq he.le
  constructor <;> nlinarith

theorem norm_gather_sq_le2 (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    norm2 (R.evalOrZero a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, hDistBound16⟩ := norm_sq_dist_and_gram_bounds R hc hTwoLeC3 ha ha hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hETLeOne : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.power_bound (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  rw [abs_le] at s1
  nlinarith

theorem reduction_dist_sq_le_step_error_sum (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ^ 2 ≤ energyDistanceSq m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, hSqrtBound6, -, -⟩ := norm_sq_dist_and_gram_bounds R hc hTwoLeC3 ha ha' hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hLinLeSq : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left hLinLeSq he.le
  rw [abs_le] at hSqrtBound6
  nlinarith

theorem dist_gather_le_sqrt_profile_dist_sq (R : RealizationSystem w sc c B) {m q : ℕ} [NeZero q] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X) : dist (R.evalOrZero a q X) (R.evalOrZero a' q X) ≤ √(energyDistanceSq m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, hFourth, -⟩ := norm_sq_dist_and_gram_bounds R hc hTwoLeC3 ha ha' hq hX
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hLinLeSq : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hLinLeSq he.le]

end ZetaTheory.RealizationSystem.GatheredEnergyEstimates
