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
  obtain ⟨n, hn, hDvd⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, hDvd, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, hDvd, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma exists_algebraicClosure_lift {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma complex_j_eq_c4_c6_ratio {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (jInv2 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hDiscRel : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have hNonzero : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← hDiscRel]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => hNonzero (by rw [h, sub_self]), ?_⟩
  rw [← hDiscRel, jInv2, map_div₀, map_pow]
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
    have hLogLe : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma theta_fixed_by_neg_one (hThetaEta3 : ThetaEtaTransformationAndExpansion) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hTwentyLe4 : 20 ≤ p)
    (hIter : admissibleParams p n s k) (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (τ : ℍ) :
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ := by
  have hk : Even k := by
    rcases hIter.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (hThetaEta3 p n s k κ ρ hTwentyLe4 hIter hκ hρ).1 (-1) τ
  have hMapNegOne : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have hEtaPowNe : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [hMapNegOne, ModularForm.SL_slash_apply] at h
  have hNegSmul : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [hNegSmul, hden] at h
  have hNegOnePow : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [hNegOnePow, mul_one] at h
  have hSlash : tensorAction ρ (-1) (etaTwist κ s τ) x =
      tensorAction ρ (-1) (thetaComponent κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [tensorAction, etaTwist, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hSlash, etaTwist] at h
  exact (mul_right_cancel₀ hEtaPowNe h).symm

theorem complex_j_reduction_of_theta_bounds : SplitCartanConclusionOfThetaBounds := by
  intro hThreshold hWeil hThetaEta3 hUniformization hPairing hSumAux hSupportFiber hSum hCx hMinimal hTate hClassFormBounds F _ _ W p T hΔ hp hPhiAux
    hd hOrder27 hnot hStable20
  have : Fact p.Prime := ⟨hp⟩
  have hTwentyLe4 : 20 ≤ p := twenty_le_of_prime_threshold hPhiAux
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, hIter, hk⟩ := exists_admissibleParams_with_k p hp h5
  have hn := hIter.1
  obtain ⟨κ, hκ⟩ := hThreshold n hn
  obtain ⟨ρ, hρ⟩ := hWeil p h5
  have hCurveProp : IsGaloisStableTorsionLinePair W p T := ⟨hOrder27, hnot, hStable20⟩
  obtain ⟨x, y, hxy⟩ := hPairing F W p T hΔ hp h5 hCurveProp
  rcases hSumAux F W p n s k κ ρ T hΔ hPhiAux hIter hκ hρ hCurveProp with hθ | hGeneric17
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
    obtain ⟨τ, μ, hfd, hMuSpec16, -, hRelation59⟩ := hUniformization (φ W.c₄) (φ W.c₆) hNonzero
    have hUniform : IsScaledEisensteinPair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact hMuSpec16
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, hbJ, hra, hRatio, hs0⟩ := hGeneric17 ι τ μ hUniform
    refine ⟨τ, μ, J, a, b, c, hfd, hMuSpec16, by rw [hj]; exact hRelation59, hc, ha, hb, haJ, hbJ, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, hRatio]
    · rw [← hι, hxy.2, map_mul, hra, hRatio]
  apply hClassFormBounds F W p T x y hΔ hp hPhiAux hCurveProp hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, hMuSpec16, -, hc, ha, hb, haJ, hbJ, hsx, hsy, hs0⟩ := place φ
    exact hSupportFiber p n s k κ ρ J a b c F W φ τ μ x y w hPhiAux hIter hκ hρ hΔ hc ha hb haJ hbJ hMuSpec16 hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact hSum F W p T x y w hΔ hp hTwentyLe4 hd hCurveProp hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, hMuSpec16, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨hNonzero, hj⟩ := complex_j_eq_c4_c6_ratio W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases quadratic_root_eq_left_or_right hr with rfl | rfl
    · exact hTate p τ _ _ μ _ h5 hfd hMuSpec16 hNonzero ha
    · exact hTate p τ _ _ μ _ h5 hfd hMuSpec16 hNonzero hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, hMuSpec16, hRelation59, hc, ha, hb, haJ, hbJ, hsx, hsy, hs0⟩ := place φ
    obtain ⟨hNonzero, hj⟩ := complex_j_eq_c4_c6_ratio W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨discriminantRatio2 τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminantRatio2 τ a = discriminantRatio2 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminantRatio2, ha0]
        rw [hl, hj]
        exact hMinimal p τ _ _ μ h5 hfd hMuSpec16 hNonzero
      by_cases hbZero17 : b 0 = 0
      · refine ⟨discriminantRatio2 τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discriminantRatio2 τ b = discriminantRatio2 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discriminantRatio2, hbZero17]
        rw [hl, hj]
        exact hMinimal p τ _ _ μ h5 hfd hMuSpec16 hNonzero
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (hCx p n κ ρ J a b c τ hPhiAux hn hκ hρ hneg
        (theta_fixed_by_neg_one hThetaEta3 p n s k κ ρ hTwentyLe4 hIter hκ hρ τ) hc ha hb haJ hbJ ha0 hbZero17 hfd hy)
    · left
      push Not at hy
      have := hundred_le_log_pow_twenty hTwentyLe4
      linarith

end ArithmeticResults
