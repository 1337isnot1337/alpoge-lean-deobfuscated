/- Reading edition
Combines complex embeddings, the formula for the j-invariant in terms of c4 and c6, and
theta series symmetry under −1 in a conditional large-prime reduction.
-/

module
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma exists_admissibleParams_with_k (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, admissibleParams p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, hAuxBound⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, hAuxBound, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, hAuxBound, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma exists_algebraicClosure_lift {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma complex_j_eq_c4_c6_ratio {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (jInv2 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hSumZero3 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have hNonzero : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← hSumZero3]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => hNonzero (by rw [h, sub_self]), ?_⟩
  rw [← hSumZero3, jInv2, map_div₀, map_pow]
  field_simp

private lemma quadratic_root_eq_left_or_right {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def doubleExponential2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma hugePrimeThreshold_eq_doubleExponential : hugePrimeThreshold = doubleExponential2 160 := rfl

private lemma twenty_le_doubleExp (k : ℕ) (hk : 3 ≤ k) : 20 ≤ doubleExponential2 k := by
  unfold doubleExponential2
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma twenty_le_of_prime_threshold {p : ℕ} (h : hugePrimeThreshold ≤ p) : 20 ≤ p := by
  rw [hugePrimeThreshold_eq_doubleExponential] at h
  have := twenty_le_doubleExp 160 (by norm_num)
  omega

private lemma hundred_le_log_pow_twenty {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have hSixteenLe : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma theta_fixed_by_neg_one (hTLower : ThetaEtaTransformationAndExpansion) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hPow20 : 20 ≤ p)
    (hIter : admissibleParams p n s k) (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (τ : ℍ) :
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ := by
  have hk : Even k := by
    rcases hIter.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (hTLower p n s k κ ρ hPow20 hIter hκ hρ).1 (-1) τ
  have hMapEq12 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have hImage2 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [hMapEq12, ModularForm.SL_slash_apply] at h
  have hOff2 : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [hOff2, hden] at h
  have hPowBound8 : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [hPowBound8, mul_one] at h
  have hLin2 : tensorAction ρ (-1) (etaTwist κ s τ) x =
      tensorAction ρ (-1) (thetaComponent κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [tensorAction, etaTwist, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hLin2, etaTwist] at h
  exact (mul_right_cancel₀ hImage2 h).symm

theorem complex_j_reduction_of_theta_bounds : SplitCartanConclusionOfThetaBounds := by
  intro hThreshold6 hWeil hTLower hUniformization5 hPairing2 hSumAux truncatedSupportFiber hSum2 hCx hMinimal hTate hClassFormBounds F _ _ W p T hΔ hp hPhiAux2
    hd hValEq hnot hRewrite2
  have : Fact p.Prime := ⟨hp⟩
  have hPow20 : 20 ≤ p := twenty_le_of_prime_threshold hPhiAux2
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, hIter, hk⟩ := exists_admissibleParams_with_k p hp h5
  have hn := hIter.1
  obtain ⟨κ, hκ⟩ := hThreshold6 n hn
  obtain ⟨ρ, hρ⟩ := hWeil p h5
  have hPLe : IsGaloisStableTorsionLinePair W p T := ⟨hValEq, hnot, hRewrite2⟩
  obtain ⟨x, y, hxy⟩ := hPairing2 F W p T hΔ hp h5 hPLe
  rcases hSumAux F W p n s k κ ρ T hΔ hPhiAux2 hIter hκ hρ hPLe with hθ | hZeroTerm
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ IsScaledEisensteinPair (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (jInv2 W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = discriminantRatio2 τ a + discriminantRatio2 τ b ∧ φ y = discriminantRatio2 τ a * discriminantRatio2 τ b ∧
      averageOverNormalizer ρ J (thetaComponent κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := exists_algebraicClosure_lift φ
    obtain ⟨hNonzero, hj⟩ := complex_j_eq_c4_c6_ratio W φ hΔ
    obtain ⟨τ, μ, hfd, hCongr3, -, hlog⟩ := hUniformization5 (φ W.c₄) (φ W.c₆) hNonzero
    have hxSpec : IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact hCongr3
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, hNotMem2, hra, computable_bound_principle, hs0⟩ := hZeroTerm ι τ μ hxSpec
    refine ⟨τ, μ, J, a, b, c, hfd, hCongr3, by rw [hj]; exact hlog, hc, ha, hb, haJ, hNotMem2, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, computable_bound_principle]
    · rw [← hι, hxy.2, map_mul, hra, computable_bound_principle]
  apply hClassFormBounds F W p T x y hΔ hp hPhiAux2 hPLe hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, hCongr3, -, hc, ha, hb, haJ, hNotMem2, hsx, hsy, hs0⟩ := place φ
    exact truncatedSupportFiber p n s k κ ρ J a b c F W φ τ μ x y w hPhiAux2 hIter hκ hρ hΔ hc ha hb haJ hNotMem2 hCongr3 hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact hSum2 F W p T x y w hΔ hp hPow20 hd hPLe hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, hCongr3, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨hNonzero, hj⟩ := complex_j_eq_c4_c6_ratio W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases quadratic_root_eq_left_or_right hr with rfl | rfl
    · exact hTate p τ _ _ μ _ h5 hfd hCongr3 hNonzero ha
    · exact hTate p τ _ _ μ _ h5 hfd hCongr3 hNonzero hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, hCongr3, hlog, hc, ha, hb, haJ, hNotMem2, hsx, hsy, hs0⟩ := place φ
    obtain ⟨hNonzero, hj⟩ := complex_j_eq_c4_c6_ratio W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨discriminantRatio2 τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminantRatio2 τ a = discriminantRatio2 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminantRatio2, ha0]
        rw [hl, hj]
        exact hMinimal p τ _ _ μ h5 hfd hCongr3 hNonzero
      by_cases hNonneg6 : b 0 = 0
      · refine ⟨discriminantRatio2 τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminantRatio2 τ b = discriminantRatio2 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminantRatio2, hNonneg6]
        rw [hl, hj]
        exact hMinimal p τ _ _ μ h5 hfd hCongr3 hNonzero
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (hCx p n κ ρ J a b c τ hPhiAux2 hn hκ hρ hneg
        (theta_fixed_by_neg_one hTLower p n s k κ ρ hPow20 hIter hκ hρ τ) hc ha hb haJ hNotMem2 ha0 hNonneg6 hfd hy)
    · left
      push Not at hy
      have := hundred_le_log_pow_twenty hPow20
      linarith

end ArithmeticResults
