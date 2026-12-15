/- Reading edition
Transports scaled cone sums with a uniform decreasing profile through the core shift
increment and proves an existence-of-exponent filtering estimate for families sharing one
weight profile across rows.
-/

module
public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.UniformProfileFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem shiftIncrement_smul_cone_sum (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ℕ → ℝ → ℝ≥0) (ha : IsDecreasingProfile n a) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o α => E α o) (c : ℝ≥0) :
    (w.core P).shiftIncrement (c • coneSum Finset.univ fun k : Fin κ =>
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o)) =
      c • coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P n a (E α) := by
  classical
  rw [Core.pushforward_smul]
  congr 1
  have hCoordNondeg4 := nondegenerate_coord12 hE
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate5 hE) (x := fun α => layeredDigitSum (w.sys P h7) n a (E α))
    fun α => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) ha).outputNode _ (hCoordNondeg4 α), (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) ha).eqv.perm_apply_eq_of_fixes_torsion (hCoordNondeg4 α)⟩
  simp only [Setup2.cone2, h7, ↓reduceDIte]
  rw [← Core.shift_finsetBoxSum]
  congr 1
  rw [FlatSubcone.finsetBoxSum_prod hK (w := fun α : CoordIndex2 κ m => layeredDigitSum (w.sys P h7) n a (E α)) hmem]
  rfl

private theorem logarithmic_error_le_lambda {G e Λ T N : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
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

theorem exists_uniform_profile_filter : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a)
      (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
        Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.restrictValue P ((StructuralData.smul ((5 * m : ℕ) : ℝ≥0)
            (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData)).Y B))
          ((w.core P).shiftIncrement (((5 * m : ℕ) : ℝ≥0) • coneSum Finset.univ fun k : Fin κ =>
            ZeroEstimates.Cone.coneSum2 (w.sys P h7) sc.n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o))) ≤
          PrimePowerApproximation.lowDigitSum sc 3 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaLeT κ m hm hκ Q _ a J B hB
  have ha : IsDecreasingProfile sc.n a := (J 0).toBoundedStep
  have hBComponentNondeg : ∀ α : CoordIndex2 κ m, Uniform2 fun o => B o α := (nondegenerate_family_iff.mp hB).1
  set x : CoordIndex2 κ m → w.A.M.F := fun α => (J α.2).Y (fun o => B o α) with hxDef
  set N : ℕ := Fintype.card (CoordIndex2 κ m) + 1 with hNEq3
  have hNLeTwoThetaSq : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hNEq3]; push_cast; rw [hc]; nlinarith
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have hELeInvTSix : sc.e ≤ (sc.T ^ 6)⁻¹ := hScaleBound.width_params_exist.1.1
  have hTPos : 0 < sc.T := by linarith
  have hTSixMulELeOne : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hELeInvTSix (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hTwoThetaSqLeThetaSix : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have hNLeT2 : (N : ℝ) ≤ sc.T := hNLeTwoThetaSq.trans (hTwoThetaSqLeThetaSix.trans hThetaLeT)
  have hN1 : (1 : ℝ) ≤ N := by rw [hNEq3]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (CoordIndex2 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hTSqMulELeOne : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, hUnivSpec⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α.2).mean _ (hBComponentNondeg α)) (fun α _ => (J α.2).approx _ (hBComponentNondeg α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (logarithmic_error_le_lambda hT hTLeG hep he1 hN1 hNLeT2 sc.lambdaLe)
  simp only [one_smul] at hUnivSpec
  have hUnivErrorSum := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset (CoordIndex2 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 fun o => B o α) →
      dist (w.A.restrictValue P (x α)) (w.cone2 P sc.n a E) ≤ sc.e)
    fun α _ => (J α.2).names _ (hBComponentNondeg α)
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
  rintro P _ ⟨hn, hm'⟩ h7 E hE
  have hCoordNondeg4 : ∀ α, Uniform2 (E α) := nondegenerate_coord12 hE.1
  rw [shiftIncrement_smul_cone_sum w P h7 sc.n a ha E hE.1]
  show dist (w.A.restrictValue P (((5 * m : ℕ) : ℝ≥0) • coneSum Finset.univ fun α => x α)) _ ≤ _
  rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
  have hsum : dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α))
      (coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P sc.n a (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α)) (coneSum Finset.univ fun α => w.A.restrictValue P (x α)) +
          dist (coneSum Finset.univ fun α => w.A.restrictValue P (x α))
            (coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P sc.n a (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : CoordIndex2 κ m, dist (w.A.restrictValue P (x α)) (w.cone2 P sc.n a (E α)) :=
          add_le_add hm' (dist_finset_box_sum_le_sum_dist _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : CoordIndex2 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨hCoordNondeg4 α, hE.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hc : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have hScaledThetaCubeLeThetaSix : 210 * Θ ^ 3 ≤ Θ ^ 6 := by
    have : (210 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 3]
    nlinarith [pow_pos (show (0:ℝ) < Θ by linarith) 3]
  have hfin : (((5 * m : ℕ) : ℝ≥0) : ℝ) * dist (w.A.restrictValue P (coneSum Finset.univ fun α => x α))
      (coneSum Finset.univ fun α : CoordIndex2 κ m => w.cone2 P sc.n a (E α)) ≤ sc.T * sc.e := by
    calc _ ≤ (5 * Θ) * (21 * N * sc.e) := mul_le_mul hc hsum dist_nonneg (by linarith)
      _ ≤ (5 * Θ) * (21 * (2 * Θ ^ 2) * sc.e) := by gcongr
      _ = 210 * Θ ^ 3 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right hScaledThetaCubeLeThetaSix hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hThetaLeT hep.le
  refine hfin.trans ?_
  have hTMulELeInvT : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hTPos]
    nlinarith
  unfold PrimePowerApproximation.lowDigitSum
  refine hTMulELeInvT.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ZetaTheory.Filter.UniformProfileFilter
