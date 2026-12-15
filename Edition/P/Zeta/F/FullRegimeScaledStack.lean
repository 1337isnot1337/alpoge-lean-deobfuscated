/- Reading edition
Checks that the binomial matrix at zero is the identity and rewrites the framed node sum
as a box sum. With size inequalities, it shows the scaled stack lies in the full regime
and carries a transfer certificate.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.P.PartitionPathApproximationBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem binomialMatrix_zero_apply2 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomialMatrix (0 : R) Z = Z := by
  have h : pascalShiftMatrix r (0 : R) = 1 := by
    ext i l
    simp only [pascalShiftMatrix, Matrix.one_apply]
    by_cases hIL : i = l
    · subst hIL; simp
    · simp only [hIL, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hIL) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [binomialMatrix, h, Matrix.one_mulVec]

private theorem core_shift_node_sum_eq_box_sum (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsDecreasingProfile n (a' α)) {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    (w.core P).shiftIncrement (nodeFrameSum P n (fun φ l => a' (φ, l)) E (some 0)) =
      coneSum Finset.univ fun α => w.cone2 P n (a' α) (fun o => E o α) := by
  simp only [Setup2.cone2, h7, nodeFrameSum, nodeShellPoint, finiteShellPoint, Int.cast_zero, binomialMatrix_zero_apply2, ZeroEstimates.Cone.coneSum2, dite_true]
  rw [← Core.shift_finsetBoxSum]
  congr 1
  have hCoordNondeg7 := nondegenerate_coord12 (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate5 (E := fun α o => E o α) hE)
    (x := fun α => layeredDigitSum (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).outputNode _ (hCoordNondeg7 α),
      (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).eqv.perm_apply_eq_of_fixes_torsion (hCoordNondeg7 α)⟩
  rw [← Finset.univ_product_univ, ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_product hK _ _ hmem]

private theorem size_budget_inequalities {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (hkLeG : k ≤ G) (hTPos4 : 0 ≤ T)
    (hTLeG : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (hLNonneg5 : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have hGNonneg : 0 ≤ G := by linarith
  have hNPrimeNonneg : 0 ≤ N' := by linarith
  have hNPrimeLeTwoG : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hSLe : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul hNPrimeLeTwoG (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos4 hTLeG 2
  have hLLeEightGFourth : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have hGLeGSq : G ≤ G ^ 2 := by nlinarith
  have hOneLeGPow : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have hHNonneg : 0 ≤ H := by rw [hH]; positivity
  have hHUpper : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right hNPrimeLeTwoG hGNonneg
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (hOneLeGPow 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans hkLeG) (by linarith) (by positivity) hGNonneg
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans hkLeG) hHUpper hHNonneg hGNonneg
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have hNPrimeCubeLeTwoGCube : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ hNPrimeNonneg hNPrimeLeTwoG 3
    have hTCubeLeGCube : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hTPos4 hTLeG 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem scaled_stack_full_regime_cert {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, IsDecreasingProfile sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.VanishingWeights sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full2.HasPrimewiseApproximation sc (sc.τ / sc.T) (StructuralData.smul c' (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (fun P E => c' • nodeFrameSum P sc.n (fun φ l => a' (φ, l)) E (some 0)) (PrimePowerApproximation.lowDigitSum sc 6) ∧
    TransferCertificate.HasUniformPathApproximation (StructuralData.smul c' (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨hFourKLower, -, hEOverT⟩ := hScaled8
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have hkNonneg : 0 ≤ k := Real.rpow_nonneg hTPos4.le _
  have hTEqKPowThousand : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
  have hTRootEqKPowTen : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
  have hTenPowFiveLeK : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) hFourKLower (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear hFourKLower
  have hOneLeK : 1 ≤ k := le_trans (by norm_num) hTenPowFiveLeK
  have hkLeT : k ≤ sc.T := by rw [hTEqKPowThousand]; exact le_self_pow₀ hOneLeK (by norm_num)
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hkLeG : k ≤ sc.G := hkLeT.trans hTLeG
  have hHundredLeG : (100 : ℝ) ≤ sc.G := sc.hundred_le_T.trans hTLeG
  have hGNonneg : 0 < sc.G := by linarith
  have hOneLeG : 1 ≤ sc.G := by linarith
  have hFiftyKPowElevenLeT : 50 * k ^ 11 ≤ sc.T := by
    rw [hTEqKPowThousand]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ hOneLeK (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hTMulUEqOne : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.tPowInvPos
  have hELeUSq : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg hTPos4.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hEOverT
    rw [hu, div_pow, one_pow, one_div]
    exact hEOverT.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hFiftyKPowElevenLeT hu0.le
    linarith
  have hKLePowEleven : k ≤ k ^ 11 := le_self_pow₀ hOneLeK (by norm_num)
  have hFiftyKULeOne : 50 * k * u ≤ 1 := by nlinarith
  have hKSqLeKPowEleven : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ hOneLeK (by norm_num)
  have hFiftyKSqULeOne : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hInvKPowTenLeLowDigitSum : (k ^ 10)⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← hTRootEqKPowTen, ← Real.rpow_neg hTPos4.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hTwoKULeInvPow : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have hKPowTenPos : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) hKPowTenPos]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hNEq3
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have hLNonneg5 : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨hNReal, hIndexBound, hAuxEstimate⟩ := size_budget_inequalities hHundredLeG hkLeG hTPos4.le hTLeG hc' hN1 hN2 hS hL hLNonneg5 hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.lambdaLe
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine hAuxEstimate.trans (pow_le_pow_left₀ hGNonneg.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := hELeUSq.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this hGNonneg.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : SampleDomain → Φ × Fin (r + 1) → ZMod q₀, Uniform2 X →
      w.PathApproximation (coneSum Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.ForMostGoodPrimes u fun P => dist (w.A.restrictValue P (coneSum Finset.univ fun α => (J' α).Y fun o => X o α))
        (coneSum Finset.univ fun α => w.A.restrictValue P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have hCoordNondeg6 : ∀ α, Uniform2 fun o => X o α := fun α => nondegenerate_coord12 (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.PathApproximation ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => Setup2.PathApproximation.mono (w := w) ((J' α).approx _ (hCoordNondeg6 α)) le_rfl le_rfl hELeUSq
    obtain ⟨hApprox35, hBound34⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (hCoordNondeg6 α)) hx
      (fun _ _ => le_rfl) hOneLeG hGNonneg.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at hApprox35 hBound34
    rw [← hH] at hApprox35
    exact ⟨hApprox35, hBound34⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have hCoordNondeg6 : ∀ α, Uniform2 fun o => X o α := fun α => nondegenerate_coord12 (E := fun α o => X o α) hX α
    obtain ⟨-, hBound34⟩ := key X hX
    have hUniformErrorEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 fun o => X o α) →
        dist (w.A.restrictValue P ((J' α).Y fun o => X o α)) (w.cone2 P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (hCoordNondeg6 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hUniformErrorEstimate
    have hNRealLeK : (N : ℝ) ≤ k := hnm
    have hNEAddULeLowDigitSum : (N : ℝ) * sc.e + u ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
      refine le_trans ?_ (hTwoKULeInvPow.trans hInvKPowTenLeLowDigitSum)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul hNRealLeK hELeUSq he0.le hkNonneg
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 hkNonneg
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le hOneLeK
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hUniformErrorEstimate hBound34) hNEAddULeLowDigitSum ?_
    rintro P hP ⟨hn, hm⟩ E hE hECondition
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hCoordNondeg7 := nondegenerate_coord12 (E := fun α o => E o α) hE
    change dist (w.A.restrictValue P (c' • coneSum Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).shiftIncrement (c' • nodeFrameSum P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ PrimePowerApproximation.lowDigitSum sc 6
    rw [ArithmeticModel.reduce_smul, Core.pushforward_smul, core_shift_node_sum_eq_box_sum P h7 sc.n hst' hE, MetricCone.dist_smul_smul]
    have hd : dist (w.A.restrictValue P (coneSum Finset.univ fun α => (J' α).Y fun o => X o α))
        (coneSum Finset.univ fun α => w.cone2 P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (coneSum Finset.univ fun α => w.A.restrictValue P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((dist_finset_box_sum_le_sum_dist _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.restrictValue P ((J' α).Y fun o => X o α)) (w.cone2 P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨hCoordNondeg7 α, (hECondition α).trans (div_le_self sc.tauPos.le hOneLeT)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul hNRealLeK hELeUSq he0.le hkNonneg
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right hFiftyKULeOne hu0.le
          _ = u := one_mul u
      have hTwentyTwoKMulUSq : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg hkNonneg
      _ = 2 * k * u := by ring
      _ ≤ PrimePowerApproximation.lowDigitSum sc 6 := hTwoKULeInvPow.trans hInvKPowTenLeLowDigitSum
  · intro X hX
    obtain ⟨hApprox35, -⟩ := key X hX
    have h := Setup2.PathApproximation.smul w hApprox35 c'
    change w.PathApproximation (c' • coneSum Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine Setup2.PathApproximation.mono (w := w) h hNReal hIndexBound ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end ZetaTheory.GradedFlag.Approximation15
