/- Reading edition
Proves that stacks of approximants scaled by weights at most one, and weighted stacks with
coefficients r − i + ρ0, are asymptotically monotone with explicit slope and error
constants.
-/

module
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.S.ScaleConstantBounds
public import P.Zeta.C.ConeEntropyDistanceBounds
public import P.Zeta.A.AsymptoticModulusStability
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.ZeroEstimates.W.WeightedConeSumIdentities
public import P.ZeroEstimates.W.WeightedRationalApproximantSums
public import P.ZeroEstimates.C.CombinedApproximantPathBound
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.WeightedStackMonotone
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

open ZetaTheory.PrimePowerApproximation ZetaTheory.PrimePowerApproximation.ConeEntropyBounds in
set_option maxHeartbeats 800000 in
private theorem asympMonotone_stack_scaled {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (hLogQAll : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    (c : σ → ℝ≥0) (hFactorLeFour : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    AsympMonotone (StructuralData.stack fun α => StructuralData.smul (c α) (J α).toRationalApproximantFamily.toStructuralData) S 8 (PrimePowerApproximation.lowDigitSum sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ hTau hτ1 hpr
  have hKBoundNonneg : 0 ≤ hKBound6 τ S := Real.sqrt_nonneg _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hLowDigitSumOneNonneg : 0 ≤ lowDigitSum sc 1 := Real.rpow_nonneg hTPos.le _
  show dist (coneSum Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (coneSum Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ lowDigitSum sc 1 * √(Fintype.card σ) + 8 * hKBound6 τ S
  rcases isEmpty_or_nonempty σ with hEmpty | hSigmaAux6
  · have hFunEq : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [hFunEq, dist_self]; positivity
  obtain ⟨N, hNEqCard⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← hNEqCard] at hσ ⊢
  have hNPos : 0 < N := hNEqCard ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have he0 : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hG : 100 ≤ sc.G := hHundredLeT.trans sc.threshold_le_half
  have hFirst := ScaleConstantBounds.ten_pow_thousandth_le_T hT
  have hRootTNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hNLeT : (N : ℝ) ≤ sc.T := by linarith
  have hTenNLeG : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.threshold_le_half]
  have hScaleSpec := sc.tauPos
  have hSecond := ScaleConstantBounds.tau_mul_T_cube_le_e_four (sc := sc)
  have hTCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hTauBound : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left hTCube hScaleSpec.le) hSecond
  have hELe : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have hTauLeOne : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) hScaleSpec.le
    linarith
  have hTConsequence := ScaleConstantBounds.thousand_T_e_le_level_one hT
  have hLowDigitSumLeOne : lowDigitSum sc 1 ≤ 1 := by
    unfold lowDigitSum; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hNeLeTe : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNLeT he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have hXNondeg : ∀ α, Uniform2 fun o => X o α := fun α => nondegenerate_component3 (X := fun α o => X o α) hX α
  have hXPrimeNondeg : ∀ α, Uniform2 fun o => X' o α := fun α => nondegenerate_component3 (X := fun α o => X' o α) hX' α
  have hΛ := log_scale_cost_le_lambda hG he0 he1 hN1 hTenNLeG sc.lambdaLe
  obtain ⟨hA, hC⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (hNEqCard ▸ le_rfl) hNPos
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hXNondeg α))
    (fun α _ => (J α).approx _ (hXNondeg α)) (fun α _ => hFactorLeFour α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (hNEqCard ▸ le_rfl) hNPos
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hXPrimeNondeg α))
    (fun α _ => (J α).approx _ (hXPrimeNondeg α)) (fun α _ => hFactorLeFour α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hXNondeg α)
  have hM' := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hXPrimeNondeg α)
  obtain ⟨β, hBetaSpec⟩ : ∃ β : SampleDomain → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [hBetaSpec]
    exact (hX.1.pair2 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have hSqrtEntropyBound : √(H β) ≤ 2 * hKBound6 τ S := by
    rw [hBetaSpec]; exact sqrt_entropy_mismatch_le_error hX.1 hX'.1 hTau hτ1 hpr hS
  have hOmegaBound : sc.ω.ForMostGoodPrimes (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * hKBound6 τ S + 2 * sc.e) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM hC)
      (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hPowLeTauQ : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [hPowLeTauQ α, hQPos α]
      exact_mod_cast h'
    have hRatioLeTau : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (hQPos α)]; push_cast; nlinarith [hPowLeTauQ α]
    obtain ⟨E, hENondeg, hEClose⟩ := exists_reduction_close (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', hEPrimeNondeg, hEPrimeClose⟩ := exists_reduction_close (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have hEErrorSmall : ∀ α, prob (fun o => E α o ≠ project2 _ (lift2 fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (hEClose α).trans (hRatioLeTau α)
    have hEPrimeErrorSmall : ∀ α, prob (fun o => E' α o ≠ project2 _ (lift2 fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (hEPrimeClose α).trans (hRatioLeTau α)
    have h3 : dist (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y fun o => X o α))
        (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.restrictValue P ((J α).Y fun o => X o α)) (c α • w.cone2 P sc.n (a α) (E α)) :=
            dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [MetricCone.dist_smul_smul]
            exact (mul_le_of_le_one_left dist_nonneg (hFactorLeFour α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨nondegenerate_component3 hENondeg α, (hEErrorSmall α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
    have hDistBound : dist (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y fun o => X' o α))
        (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.restrictValue P ((J α).Y fun o => X' o α)) (c α • w.cone2 P sc.n (a α) (E' α)) :=
            dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [MetricCone.dist_smul_smul]
            exact (mul_le_of_le_one_left dist_nonneg (hFactorLeFour α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨nondegenerate_component3 hEPrimeNondeg α, (hEPrimeErrorSmall α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hEqOfReduce : ∀ o, (∀ α, E α o = project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o) →
        (∀ α, E' α o = project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, hBetaSpec, hf]
      split_ifs with h
      · simp [project2, lift2, h]
      · simp [project2, lift2]
    have hπ : prob (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ prob fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o ∨ E' α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o :=
            FiniteProbability.prob_mono fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (hEqOfReduce o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), prob fun o =>
              E α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o ∨ E' α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o :=
            ZeroEstimates.measure_finset_exists_le_sum _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (FiniteProbability.event_measure_le_add_of_imp_or fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (hEErrorSmall α) (hEPrimeErrorSmall α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (hENondeg.1.pair2 hEPrimeNondeg.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have hBound := entropy_le_of_approx_function hD hβ f
    have hProbNonneg := Locality.prob_nonneg fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hLogBound : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)).trans sc.depthBound2
    have hLogNonneg : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, hNEqCard]
    have hNTauLeE4 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right hNLeT hScaleSpec.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have hDiffMismatchBound : (prob fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left hLogBound (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul hNLeT hNLeT (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have hSplitBound := ScaleConstantBounds.binEntropy_add_le_sq (sc := sc) hProbNonneg (hπ.trans hNTauLeE4) hDiffMismatchBound
    have hHNonneg : 0 ≤ H β := entropy_nonneg β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * hKBound6 τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt hHNonneg, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * hKBound6 τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), (Uniform2 fun o α => F α o) →
        (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (F α)) =
          coneSum Finset.univ fun α => w.cone2 P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.cone_smul_profile P (J α).toBoundedStep (c α) (nondegenerate_component3 (X := F) hF α)).symm
    have hMain := boxSum_cone_dist_le_sqrt_entropy (w := w) P hSevenLeP (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).toBoundedStep.smul (c α)) (fun α m μ => mul_le_one' (hFactorLeFour α) ((J α).le_one m μ)) hENondeg hEPrimeNondeg
    rw [← hcone E hENondeg, ← hcone E' hEPrimeNondeg] at hMain
    rw [dist_comm] at hDistBound hc'
    have t1 := dist_triangle4 (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (E α))
      (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => c α • w.cone2 P sc.n (a α) (E' α))
      (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y fun o => X' o α))
      (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
  have hAuxBound := ScaleConstantBounds.log_size_bound_sq_le hG he0 he1 hN1 hTenNLeG sc.lambdaLe
  have hMainBound := normalized_error_le_one_tenth hG he0 he1 hN1 hTenNLeG sc.lambdaLe hAuxBound
  have hDoubleSumLe : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_le_of_reductions_close hA hA' (by positivity : (0 : ℝ) < sc.e / 64) hDoubleSumLe hDoubleSumLe hK sc.ω hOmegaBound
    (by rw [hsum]; linarith)
  have hSqrtBound : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrtBound] at key
  have hOneLeSqrtN : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have hLowSumLeMulSqrt : lowDigitSum sc 1 ≤ lowDigitSum sc 1 * √(N : ℝ) := le_mul_of_one_le_right hLowDigitSumOneNonneg hOneLeSqrtN
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem asympMonotone_weightedStack {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    AsympMonotone (GradedFlag.weightedStackFamily ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * PrimePowerApproximation.lowDigitSum sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have hLeK : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (hLeK α) bot_le
  have hKc : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := hLeK α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := TransferCertificate.asympMonotone_smul3 K (asympMonotone_stack_scaled hT hσ hLogQBound4 J c hc1 hS)
  have hY : ∀ Z, (GradedFlag.weightedStackFamily ρ₀ J).Y Z =
      ((StructuralData.stack fun α => StructuralData.smul (c α) (J α).toRationalApproximantFamily.toStructuralData).smul K).Y Z := by
    intro Z
    show (coneSum Finset.univ fun α => _) = K • coneSum Finset.univ fun α => c α • _
    rw [AuxiliaryTheory.PrimeCoordinates.smul_box_sum]
    congr 1; funext α
    rw [smul_smul, hKc]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end ZetaTheory.Full2.WeightedStackMonotone
