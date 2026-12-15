/- Reading edition
Assuming band approximants exist, constructs at most z distinct primes and index sets so
that prime products divide out moduli with controlled leftover size and logarithmic lower
bounds.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.G.GoodPrimeSelection
public import P.Zeta.P.PrimeProductSelectionForZeroDensity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem exists_prime_product_cover (hH : BandApproximantExists) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.localPairing2 (Q j) (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (primeProductOf Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (primeProductOf Q A α) := by
  obtain ⟨c0, hc0⟩ := exists_prime_pairing_lower_bound hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' hQPrimeLower hch
  have hCZeroLeCPrime : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have hFourLeCPrime : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hHundredLeLog := hm.logBound2
  have hHundredLeS : (100 : ℝ) ≤ S := hHundredLeLog.trans hm.valLeOne
  have hSFourthLeT : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hFourLeCPrime).trans hm.hSPowLeT3
  have hHundredFourthLeT : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hHundredLeS 4).trans hSFourthLeT
  have hFourMillionLeT : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at hHundredFourthLeT ⊢; linarith
  have hr := hm.width_params_exist
  simp only [ScaleConditions2, GridParameters] at hr
  have hTPowLeBeta2 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hTPowLeBeta2
  have hOneLeLogQuarterT : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have hSLogTLeEighthT : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have hSixteenSSqLeT : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := hSFourthLeT
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt hSixteenSSqLeT)
    have hSqrtTPos : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 hTPos
    have hLogTLeTwoSqrtT : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hSqrtTPos
      rw [Real.log_sqrt hTPos.le] at h1
      linarith
    have hss := Real.mul_self_sqrt hTPos.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left hLogTLeTwoSqrtT (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize huDef : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← huDef]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primesBetween (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1),
        Uniform2 (fun ω k => X k ω) →
        N * ∑ α ∈ A, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) :=
    fun A Ps hPs hPsAux => hc0 c' hCZeroLeCPrime w hw sc g S z hm σ N a q Ω hfr J A Ps hPs hPsAux
  obtain ⟨m, Q, hQSpec, hProductConfig⟩ := PrimeSelection.exists_prime_sequence_exhausting_indices ch sc.T u z S q q' _ hTPos hOneLeLogQuarterT hu hQPrimeLower
    hfr.qCondition hm.valLeOne hSLogTLeEighthT (fun E hE => sum_log_primes_avoiding_le hFourMillionLeT E hE) hG
  have hQBounds : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => PrimeSelection.mem_primesBetween_bounds hTPos.le (hQSpec.mem j)
  have hOneLeLogQ : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => hOneLeLogQuarterT.trans (Real.log_le_log (by linarith) (hQBounds j).1)
  have hParameterEstimate := PrimeSelection.log_pp_le_of_nonempty hTPos.le hu hQPrimeLower hfr.qCondition (by linarith)
    (fun j => (hQBounds j).2) hQSpec.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = PrimeSelection.pp Q j :=
    PrimeSelection.prod_filter_lt_eq_pp Q
  refine ⟨m, Q, fun j => PrimeSelection.badSet3 ch sc.T u q q' Q j, ?_, hQSpec.inj, hQBounds, ?_,
    fun j => ?_, hQSpec.auxiliary_structure_of_components, ?_⟩
  · have := PrimeSelection.nat_le_log_pp Q hOneLeLogQ m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (PrimeSelection.pp Q m) := by
      rw [PrimeSelection.pp_eq_prod_univ Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [PrimeSelection.badSet3, Finset.mem_filter, hpp]
  · intro α hα
    have hQAlphaPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hQPrimePos : (0 : ℝ) < q' α := by exact_mod_cast hQPrimeLower α
    have hu0 : 0 < u := by linarith
    have hExistsProductFailure : ∃ j, ¬ ((PrimeSelection.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, hProductConfig α hα⟩
    have hk : ¬ ((PrimeSelection.pp Q (Nat.find hExistsProductFailure) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec hExistsProductFailure
    have hFirstFailureLeM : Nat.find hExistsProductFailure ≤ m := Nat.find_min' hExistsProductFailure (hProductConfig α hα)
    have hlt : ∀ j < Nat.find hExistsProductFailure, (PrimeSelection.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min hExistsProductFailure hj)
    have hanti : ∀ i j, i ≤ j → (PrimeSelection.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (PrimeSelection.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij hProductBoundAtJ =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast PrimeSelection.pp_mono Q hij) hTPos.le) hQPrimePos.le) hu0.le) hProductBoundAtJ
    generalize Nat.find hExistsProductFailure = k at hk hFirstFailureLeM hlt
    have hProductIndexEq : primeProductOf Q (fun j => PrimeSelection.badSet3 ch sc.T u q q' Q j) α =
        PrimeSelection.pp Q k := by
      unfold primeProductOf PrimeSelection.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PrimeSelection.badSet3, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [hProductIndexEq]
    have hp0 : (0 : ℝ) < PrimeSelection.pp Q k := by exact_mod_cast PrimeSelection.pp_pos Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with hKCase | hKCase
      · subst hKCase
        simpa [PrimeSelection.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := PrimeSelection.pp_succ Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel hKCase] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ PrimeSelection.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hQBounds _).2 hp1) hQPrimePos.le) hu0.le) hF
    · push_neg at hk
      have hLogQLtLogProduct := Real.log_lt_log hQAlphaPos hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 hTPos) hQPrimePos).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 hTPos).ne' hQPrimePos.ne', Real.log_mul hp0.ne' hTPos.ne', ← huDef,
        Real.log_pow] at hLogQLtLogProduct
      have hLogTLeLogBetaT : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeBeta)
      push_cast at hLogQLtLogProduct
      linarith

end ZetaTheory
