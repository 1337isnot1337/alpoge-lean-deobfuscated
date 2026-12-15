/- Reading edition
Shows the binomial matrix at zero acts trivially, transports cone sums through the core
shift increment, and proves a filtering estimate for families whose weight profile depends
on the row.
-/

module

public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowRefinementStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem binomialMatrix_zero_apply {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) :
    binomialMatrix ((0 : ℤ) : R) Z = Z := by
  have h : pascalShiftMatrix r (0 : R) = 1 := by
    ext i l
    simp only [pascalShiftMatrix, Matrix.one_apply]
    by_cases hIL : i = l
    · subst hIL; simp
    · simp only [hIL, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hIL) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [Int.cast_zero, binomialMatrix, h, Matrix.one_mulVec]

private theorem shiftIncrement_cone_sum (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ProfileFamily m) (ha : ∀ α : CoordIndex2 κ m, IsDecreasingProfile n (a α.2)) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o α => E α o) :
    (w.core P).shiftIncrement (coneSum Finset.univ fun k : Fin κ =>
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) n a (fun o i => E (k, i) o)) =
      coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P n (a α.2) (E α) := by
  classical
  have hCoordNondeg4 := nondegenerate_coord12 hE
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate5 hE) (x := fun α => layeredDigitSum (w.sys P h7) n (a α.2) (E α))
    fun α => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).outputNode _ (hCoordNondeg4 α),
      (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).eqv.perm_apply_eq_of_fixes_torsion (hCoordNondeg4 α)⟩
  simp only [Setup2.cone2, h7, ↓reduceDIte]
  rw [← Core.shift_finsetBoxSum]
  congr 1
  rw [FlatSubcone.finsetBoxSum_prod hK (w := fun α : CoordIndex2 κ m => layeredDigitSum (w.sys P h7) n (a α.2) (E α)) hmem]
  rfl

private theorem numeric_lambda_bound {G e Λ T N : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (hNLeT2 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans hTLeG
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have hHundredLeX : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := hNLeT2.trans (hTLeG.trans hGX)
  have hNNonneg : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have hSLeTwoXSq : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have hRatioLeFourXCube : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have hLogCoeffNonneg : 0 ≤ 2000 * N * S := by positivity
  have hLogExprLeXPow : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL hLogCoeffNonneg
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX hSLeTwoXSq hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have hNCubeLeXCube : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hNNonneg hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) hNCubeLeXCube (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have hEightSNCubeNonneg : 0 ≤ 8 * S * N ^ 3 := by positivity
  have hScaledLogExprBound : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left hLogExprLeXPow hEightSNCubeNonneg).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hECubePos : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right hScaledLogExprBound hECubePos.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) hHundredLeX 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem exists_row_profile_filter : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ProfileFamily m) (J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (a α.2))
      (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : SampleDomain → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        Bounds5 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.restrictValue P ((StructuralData.stack fun α : CoordIndex2 κ m => (J α).toRationalApproximantFamily.toStructuralData).Y B))
          ((w.core P).shiftIncrement (coneSum Finset.univ fun k : Fin κ =>
            nodeShellPoint (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0))) ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g hg Θ hΘ hThetaAux κ m hm hκ Q _ a J B hB
  have ha : ∀ α : CoordIndex2 κ m, IsDecreasingProfile sc.n (a α.2) := fun α => (J α).toBoundedStep
  have hBComponentNondeg : ∀ α : CoordIndex2 κ m, Uniform2 fun o => B o α := (nondegenerate_family_iff.mp hB).1
  set x : CoordIndex2 κ m → w.A.M.F := fun α => (J α).Y (fun o => B o α) with hxDef
  set N : ℕ := Fintype.card (CoordIndex2 κ m) + 1 with hNEq3
  have hNLeTwoThetaSq : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hNEq3]; push_cast; rw [hc]; nlinarith
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have hELeInvTSix : sc.e ≤ (sc.T ^ 6)⁻¹ := hg.width_params_exist.1.1
  have hTPos : 0 < sc.T := by linarith
  have hTSixMulELeOne : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hELeInvTSix (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hTwoThetaSqLeThetaSix : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have hNLeT2 : (N : ℝ) ≤ sc.T := hNLeTwoThetaSq.trans (hTwoThetaSqLeThetaSix.trans hThetaAux)
  have hN1 : (1 : ℝ) ≤ N := by rw [hNEq3]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (CoordIndex2 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hTSqMulELeOne : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, hUnivSpec⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α).mean _ (hBComponentNondeg α)) (fun α _ => (J α).approx _ (hBComponentNondeg α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (numeric_lambda_bound hT hTLeG hep he1 hN1 hNLeT2 sc.lambdaLe)
  simp only [one_smul] at hUnivSpec
  have hUnivErrorSum := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset (CoordIndex2 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 fun o => B o α) →
      dist (w.A.restrictValue P (x α)) (w.cone2 P sc.n (a α.2) E) ≤ sc.e)
    fun α _ => (J α).names _ (hBComponentNondeg α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hUnivErrorSum
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = N - 1 := by rw [hNEq3]; push_cast; ring
  have hCardErrorLeEighth : (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNLeT2 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hUnivErrorSum hUnivSpec) hCardErrorLeEighth ?_
  rintro P _ ⟨hn, hm'⟩ h7 Z hZ
  set E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun α o => Z o α.1 α.2 with hEEq
  have hCoordNondeg4 : ∀ α, Uniform2 (E α) := nondegenerate_coord12 hZ.1
  have hBoxSumEq : (coneSum Finset.univ fun k : Fin κ =>
        nodeShellPoint (w.sys P h7) sc.n a (fun ω => Z ω k) (some 0)) =
      coneSum Finset.univ fun k : Fin κ =>
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n a (fun o i => E (k, i) o) := by
    congr 1
    funext k
    simp only [nodeShellPoint, finiteShellPoint, binomialMatrix_zero_apply, hEEq]
  rw [hBoxSumEq, shiftIncrement_cone_sum w P h7 sc.n a ha E hZ.1]
  show dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α)) _ ≤ _
  have hsum : dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α))
      (coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P sc.n (a α.2) (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α)) (coneSum Finset.univ fun α => w.A.restrictValue P (x α)) +
          dist (coneSum Finset.univ fun α => w.A.restrictValue P (x α))
            (coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P sc.n (a α.2) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : CoordIndex2 κ m, dist (w.A.restrictValue P (x α)) (w.cone2 P sc.n (a α.2) (E α)) :=
          add_le_add hm' (dist_finset_box_sum_le_sum_dist _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : CoordIndex2 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨hCoordNondeg4 α, hZ.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hfin : 21 * (N : ℝ) * sc.e ≤ sc.T * sc.e := by
    have h42 : 42 * Θ ^ 2 ≤ Θ ^ 6 := by
      have : (42 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
      nlinarith [sq_nonneg Θ]
    calc 21 * (N : ℝ) * sc.e ≤ 21 * (2 * Θ ^ 2) * sc.e := by gcongr
      _ = 42 * Θ ^ 2 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right h42 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hThetaAux hep.le
  refine hsum.trans (hfin.trans ?_)
  have hTMulELeInvT : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hTPos]
    nlinarith
  unfold PrimePowerApproximation.lowDigitSum
  refine hTMulELeInvT.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ZetaTheory.Filter.WindowRefinementStep
