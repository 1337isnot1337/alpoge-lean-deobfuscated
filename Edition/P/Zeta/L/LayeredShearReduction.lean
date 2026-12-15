/- Reading edition
Shows for admissible data and most good primes that reduced sheared outputs are within
T^(−c1) of layered digit sums of shear combinations plus partition terms, using an
explicit ratio estimate.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.T.TwistedStackReductionApprox
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError
public import P.ZeroEstimates.P.PartitionPathApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.LayeredShearReduction

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

private theorem scaled_error_le_inv {G T a S Λ : ℝ} (hG : 100 ≤ G) (hTPos4 : 0 ≤ T) (hTCubedLeG : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hGPos : 0 < G := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have hGSqLarge : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have hMillionGLeGFourth : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have hScaledTSuccLeGFourth : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have hOneLeACube : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) hOneLeACube
    have hGFourthACubeAssoc : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [hGFourthACubeAssoc]
    linarith
  have hSBound3 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX hSBound3 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hPowBound32 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem reduced_shear_layered_dist_le (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ fun P => ∀ (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) →
          dist (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z)))
            ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
              (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ partitionValue (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := TwistedStackApprox.twistedStack_approx_and_reduction_le (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR hRAux Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ hQAux hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hCOneAddTwoLeC : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : Uniform2 (fun o => liftAdd (B' o) (Z o)) :=
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR hRAux e st m l L q₀ N Q hQAux hCS J u hu _ hX
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTCubedLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTPos4 : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with hAEq6
  have hOneLeA : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have hInvAPos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hInvALeOne : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeA
  have hBPrimeNondeg : Uniform2 B' := hU.toPaired
  have hBPrimeLoc : Loc B' := hBPrimeNondeg.1
  have hBPrimeHeightLeTSq : H B' ≤ sc.T ^ 2 := by
    rw [Uniform2.H hBPrimeNondeg]
    have hcard : (Fintype.card (ZetaTheory.WeightedStepFiberCompatibility.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [ZetaTheory.WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.hLogQLe6 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := pathApprox_partitionElement w hBPrimeLoc (N := sc.T) (e := a⁻¹) (by linarith) hInvAPos hInvALeOne hBPrimeHeightLeTSq
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have hTenTSqDivInvANonneg : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSBound3 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have hTenTSqDivInvAAddLeS : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have hSLeThirteenGSqA : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have hTSqLeGSq : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hTPos4.le hTCubedLeG 2
    have hGSqLarge : 1 ≤ sc.G ^ 2 := by nlinarith
    have hTSqMulALeGSqMulA : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right hTSqLeGSq ha0.le
    have hGSqLeGSqMulA : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) hOneLeA
    have hOneLeGSqMulA : 1 ≤ sc.G ^ 2 * a := le_trans hGSqLarge hGSqLeGSqMulA
    nlinarith
  have M := w.forMost_reduce_boxAdd_error_le hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) hInvAPos hSBound3 hTenTSqDivInvAAddLeS
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq hInvAPos.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.lambdaLe
    have he0 := sc.tPowInvPos
    have hELeInvTPow : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 hELeInvTPow
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hCOneAddTwoLeC
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have hLambdaEstimate := scaled_error_le_inv (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) hTPos4.le hTCubedLeG
    hOneLeA hS0 hSLeThirteenGSqA hΛ
  have hPowBound32 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have hTPowCOnePos : 0 < sc.T ^ c₁ := by positivity
    have hAEqTPowMulTSq : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [hAEq6, pow_add]
    have hFourteenLeTSq : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [hAEqTPowMulTSq]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ hPrimeGeSeven hPrimeAux E hE
  rw [reduce_partitionElement P hBPrimeLoc, hsq] at h2
  have hY : (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z) =
      (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
        partitionValue w.A.toEquivariantModel B' := by
    show (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B' = _
    rw [one_smul]
  rw [hY, (w.core P).pushforward_add, (w.core P).pushforward_partitionElement hBPrimeLoc]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((dist_box_eq_of_compatible _ _ _ _).trans
    (add_le_add (h1 hPrimeGeSeven E hE) (dist_self _).le))) ?_)
  linarith

end ZetaTheory.IsAdmissibleZeta.LayeredShearReduction
