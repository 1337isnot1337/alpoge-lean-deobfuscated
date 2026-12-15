/- Reading edition
Rescales fiber polynomials toward Xᵏ − 1 and uses a continuous root near one to
parametrize all roots for sufficiently large parameters.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy

variable {k d : ℕ}

private def weightDeficit (p : BelowDiagonalPairs k) : ℕ := k * (k + 1) - ((p.1.1 : ℕ) * k + (p.1.2 : ℕ) * (k + 1))

private lemma weight_deficit_pos (p : BelowDiagonalPairs k) : 0 < weightDeficit p := by
  have := p.2
  unfold weightDeficit
  omega

private lemma weight_deficit_add_weight (p : BelowDiagonalPairs k) :
    weightDeficit p + ((p.1.1 : ℕ) * k + (p.1.2 : ℕ) * (k + 1)) = k * (k + 1) := by
  have := p.2
  unfold weightDeficit
  omega

private def unityPolynomialCoeffs (k : ℕ) : Fin k → ℂ := fun j => if (j : ℕ) = 0 then -1 else 0

private def scaledCoefficientError (u : WeightedPlaneAndMonicCoefficients k d) (t : ℂ) : Fin k → ℂ :=
  fun j => ∑ p : BelowDiagonalPairs k, if p.1.2 = j then u.1 p * t⁻¹ ^ weightDeficit p else 0

private def rescaledFiberCoeffs (u : WeightedPlaneAndMonicCoefficients k d) (t : ℂ) : Fin k → ℂ := unityPolynomialCoeffs k + scaledCoefficientError u t

private lemma unity_polynomial_factorization (hk : 0 < k) :
    monicPolyOfCoeffs (unityPolynomialCoeffs k) =
      ∏ i : Fin k, (X - C (Complex.exp (2 * Real.pi * Complex.I / k) ^ (i : ℕ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hζ := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have h := X_pow_sub_C_eq_prod hζ (α := 1) (a := 1) hk (one_pow _)
  simp only [mul_one, map_one] at h
  rw [Finset.prod_range] at h
  rw [← h]
  simp [monicPolyOfCoeffs, unityPolynomialCoeffs, Fin.sum_univ_succ, sub_eq_add_neg]

private lemma inverse_weight_power_identity {t : ℂ} (ht : t ≠ 0) (p : BelowDiagonalPairs k) :
    (t ^ (k + 1)) ^ k * t⁻¹ ^ weightDeficit p = (t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1)) ^ (p.1.2 : ℕ) := by
  have h := weight_deficit_add_weight p
  have h1 : (t ^ (k + 1)) ^ k = t ^ weightDeficit p * ((t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1)) ^ (p.1.2 : ℕ)) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    linarith
  rw [h1, mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]

private lemma eval_fiber_eq_rescaled_eval (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) {t : ℂ} (ht : t ≠ 0) (w : ℂ) :
    (u.F (t ^ k)).eval (t ^ (k + 1) * w) = (t ^ (k + 1)) ^ k * (monicPolyOfCoeffs (rescaledFiberCoeffs u t)).eval w := by
  have hU : ∑ j : Fin k, unityPolynomialCoeffs k j * w ^ (j : ℕ) = -1 := by
    rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by
      simp [unityPolynomialCoeffs, show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h)]) (by simp)]
    simp [unityPolynomialCoeffs]
  have hP : ∑ j : Fin k, scaledCoefficientError u t j * w ^ (j : ℕ) =
      ∑ p : BelowDiagonalPairs k, u.1 p * t⁻¹ ^ weightDeficit p * w ^ (p.1.2 : ℕ) := by
    simp only [scaledCoefficientError, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hT : (t ^ k) ^ (k + 1) = (t ^ (k + 1)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [WeightedPlaneAndMonicCoefficients.F, monicPolyOfCoeffs, rescaledFiberCoeffs, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib, hU, hP, hT]
  have hp : ∀ p : BelowDiagonalPairs k, u.1 p * (t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1) * w) ^ (p.1.2 : ℕ) =
      (t ^ (k + 1)) ^ k * (u.1 p * t⁻¹ ^ weightDeficit p * w ^ (p.1.2 : ℕ)) := fun p => by
    rw [mul_pow]
    linear_combination (u.1 p * w ^ (p.1.2 : ℕ)) * (inverse_weight_power_identity ht p).symm
  rw [Finset.sum_congr rfl fun p _ => hp p, ← Finset.mul_sum]
  ring

private lemma fiber_monic_and_natDegree (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ?_
      refine lt_of_le_of_lt (b := ((k - 1 : ℕ) : WithBot ℕ)) (Finset.sup_le fun p _ => ?_) (by exact_mod_cast (by omega : k - 1 < k))
      exact (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast (by omega : (p.1.2 : ℕ) ≤ k - 1))
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [WeightedPlaneAndMonicCoefficients.F]; ring
  rw [hF]
  refine ⟨monic_X_pow_add hq, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private lemma norm_scaled_coefficient_error_lt (u : WeightedPlaneAndMonicCoefficients k d) {t : ℂ} {η : ℝ} (hη : 0 < η) (ht : 1 < ‖t‖)
    (h : ∑ p, ‖u.1 p‖ < η * ‖t‖) : ‖scaledCoefficientError u t‖ < η := by
  have hTNonzero2 : 0 < ‖t‖ := one_pos.trans ht
  have hinv : ‖t⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ht.le
  have hsum : (∑ p, ‖u.1 p‖) * ‖t⁻¹‖ < η := by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hTNonzero2]; exact h
  refine (pi_norm_lt_iff hη).2 fun j => (lt_of_le_of_lt ?_ hsum)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hinv (weight_deficit_pos p).ne')
      (norm_nonneg _)
  · rw [norm_zero]; positivity

private lemma continuousOn_rescaled_fiber_coeffs :
    ContinuousOn (fun x : WeightedPlaneAndMonicCoefficients k d × ℂ => rescaledFiberCoeffs x.1 x.2) {x | x.2 ≠ 0} := by
  refine continuousOn_const.add (continuousOn_pi.2 fun j => continuousOn_finsetSum _ fun p _ => ?_)
  by_cases hp : p.1.2 = j
  · simp only [hp, ite_true]
    exact ((continuous_apply p).comp (continuous_fst.comp continuous_fst)).continuousOn.mul
      ((continuousOn_inv₀.comp continuous_snd.continuousOn fun x hx => hx).pow _)
  · simp only [hp, ite_false]
    exact continuousOn_const

private lemma exists_unity_root_separation (hk : 0 < k) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → m ≤ ‖ξ - 1‖ := by
  classical
  set S := (nthRoots k (1 : ℂ)).toFinset.erase 1 with hS4
  have hRootsInS : ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → ξ ∈ S := fun ξ hξ hNonzero =>
    Finset.mem_erase.2 ⟨hNonzero, Multiset.mem_toFinset.2 ((mem_nthRoots hk).2 hξ)⟩
  by_cases hS : S.Nonempty
  · obtain ⟨minRoot, hMinMem, hMinSpec⟩ := S.exists_min_image (fun ξ => ‖ξ - 1‖) hS
    have hpZeroNeOne : minRoot ≠ 1 := (Finset.mem_erase.1 hMinMem).1
    exact ⟨min 1 ‖minRoot - 1‖, lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 hpZeroNeOne)), min_le_left _ _,
      fun ξ hξ hNonzero => (min_le_right _ _).trans (hMinSpec ξ (hRootsInS ξ hξ hNonzero))⟩
  · exact ⟨1, one_pos, le_rfl, fun ξ hξ hNonzero => absurd ⟨ξ, hRootsInS ξ hξ hNonzero⟩ hS⟩

private lemma exists_continuous_root_near_one (hR : monicPolynomialRootFacts) (hk : 0 < k) :
    ∃ (δ η : ℝ) (r : (Fin k → ℂ) → ℂ), 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < η ∧
      (∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → 4 * δ ≤ ‖ξ - 1‖) ∧ ContinuousOn r (ball (unityPolynomialCoeffs k) η) ∧
      ∀ c ∈ ball (unityPolynomialCoeffs k) η, (monicPolyOfCoeffs c).IsRoot (r c) ∧ ‖r c - 1‖ < δ := by
  classical
  obtain ⟨m, hm, hm1, hsep⟩ := exists_unity_root_separation hk
  set δ : ℝ := m / 4 with hDeltaDef
  have hδ : 0 < δ := by positivity
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with hZetaDef2
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  set y : Fin k → ℂ := fun i => ζ ^ (i : ℕ) with hyDef2
  set i₀ : Fin k := ⟨0, hk⟩
  have hy₀ : y i₀ = 1 := by simp [hyDef2, i₀]
  have hex : ∀ (c y' : Fin k → ℂ), monicPolyOfCoeffs c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ →
      (monicPolyOfCoeffs c).IsRoot (y' i₀) ∧ ‖y' i₀ - 1‖ < δ := by
    intro c y' hc hy'
    refine ⟨?_, ?_⟩
    · rw [hc, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
    · have := norm_le_pi_norm (y' - y) i₀
      rw [Pi.sub_apply, hy₀] at this
      exact this.trans_lt hy'
  have huniq : ∀ (c y' : Fin k → ℂ), monicPolyOfCoeffs c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ →
      ∀ z, (monicPolyOfCoeffs c).IsRoot z → ‖z - 1‖ < δ → z = y' i₀ := by
    intro c y' hc hy' z hz hzCond
    rw [hc, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    have hzi : z = y' i := by simpa [sub_eq_zero] using hi
    have hDistLt10 : ‖y i - 1‖ < m := by
      have h1 := norm_le_pi_norm (y' - y) i
      rw [Pi.sub_apply] at h1
      calc ‖y i - 1‖ ≤ ‖y i - y' i‖ + ‖y' i - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖y' i - y i‖ + ‖z - 1‖ := by rw [norm_sub_rev, hzi]
        _ < δ + δ := add_lt_add (h1.trans_lt hy') hzCond
        _ < m := by rw [hDeltaDef]; linarith
    have hyi : y i = 1 := by
      by_contra hNonzero
      have hPowEq36 : y i ^ k = 1 := by
        simp only [hyDef2]
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact absurd (hsep _ hPowEq36 hNonzero) (not_le.2 hDistLt10)
    have hiEq : i = i₀ := by
      have hdvd : k ∣ (i : ℕ) := (hζ.pow_eq_one_iff_dvd _).1 hyi
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd i.2)
    rw [hzi, hiEq]
  let r : (Fin k → ℂ) → ℂ := fun c =>
    if h : ∃ z, (monicPolyOfCoeffs c).IsRoot z ∧ ‖z - 1‖ < δ then h.choose else 0
  have hrEq3 : ∀ (c y' : Fin k → ℂ), monicPolyOfCoeffs c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ → r c = y' i₀ := by
    intro c y' hc hy'
    have h : ∃ z, (monicPolyOfCoeffs c).IsRoot z ∧ ‖z - 1‖ < δ := ⟨_, hex c y' hc hy'⟩
    simp only [r, h, ↓reduceDIte]
    exact huniq c y' hc hy' _ h.choose_spec.1 h.choose_spec.2
  have hRSpec := (hR k (unityPolynomialCoeffs k)).2.2.2.2 y (unity_polynomial_factorization hk) δ hδ
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hRSpec
  refine ⟨δ, η, r, hδ, by rw [hDeltaDef]; linarith, hη, fun ξ hξ hNonzero => by rw [hDeltaDef]; linarith [hsep ξ hξ hNonzero], ?_, ?_⟩
  · intro c hc
    obtain ⟨y', hc', hy'⟩ := hball (mem_ball.1 hc)
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
    have hβ : 0 < min ε (δ - ‖y' - y‖) := lt_min hε (by linarith)
    filter_upwards [(hR k c).2.2.2.2 y' hc' _ hβ] with c' ⟨y'', hcRoots, hNearLt⟩
    have hDistLt10 : ‖y'' - y‖ < δ := by
      calc ‖y'' - y‖ = ‖(y'' - y') + (y' - y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y'' - y'‖ + ‖y' - y‖ := norm_add_le _ _
        _ < (δ - ‖y' - y‖) + ‖y' - y‖ := by linarith [min_le_right ε (δ - ‖y' - y‖)]
        _ = δ := by ring
    rw [hrEq3 c' y'' hcRoots hDistLt10, hrEq3 c y' hc' hy', dist_eq_norm]
    have := norm_le_pi_norm (y'' - y') i₀
    rw [Pi.sub_apply] at this
    exact this.trans_lt (hNearLt.trans_le (min_le_left _ _))
  · intro c hc
    obtain ⟨y', hc', hy'⟩ := hball (mem_ball.1 hc)
    rw [hrEq3 c y' hc' hy']
    exact hex c y' hc' hy'

private lemma parameter_eq_of_scaled_roots_eq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hsep : ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → 4 * δ ≤ ‖ξ - 1‖) {t₁ t₂ w₁ w₂ : ℂ} (h₁ : t₁ ≠ 0)
    (hPowEq36 : t₁ ^ k = t₂ ^ k) (hw₁ : ‖w₁ - 1‖ < δ) (hw₂ : ‖w₂ - 1‖ < δ)
    (h : t₁ ^ (k + 1) * w₁ = t₂ ^ (k + 1) * w₂) : t₁ = t₂ := by
  set ξ := t₂ / t₁ with hξ
  have ht₂ : t₂ = ξ * t₁ := by rw [hξ, div_mul_cancel₀ _ h₁]
  have hXiPow : ξ ^ k = 1 := by rw [hξ, div_pow, ← hPowEq36, div_self (pow_ne_zero _ h₁)]
  have hw : w₁ = ξ * w₂ := by
    rw [ht₂, mul_pow, pow_succ ξ, hXiPow, one_mul, mul_comm ξ, mul_assoc] at h
    exact mul_left_cancel₀ (pow_ne_zero _ h₁) h
  by_contra hNonzero
  have hXiNeOne : ξ ≠ 1 := fun h' => hNonzero (by rw [ht₂, h', one_mul])
  have h4 := hsep ξ hXiPow hXiNeOne
  have hW2NormGe : 3 / 4 ≤ ‖w₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) w₂
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hProdLt : ‖ξ - 1‖ * ‖w₂‖ < 2 * δ := by
    rw [← norm_mul, sub_one_mul, ← hw, show w₁ - w₂ = (w₁ - 1) - (w₂ - 1) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  nlinarith [norm_nonneg (ξ - 1)]

private lemma separable_and_bijOn_of_root_injection {f : ℂ[X]} (hf : f.Monic) (hdeg : f.natDegree = k) {t : ℂ}
    (ht : t ≠ 0) (hk : 0 < k) {g : ℂ → ℂ} (hmaps : MapsTo g {t' | t' ^ k = t ^ k} (f.rootSet ℂ))
    (hinj : InjOn g {t' | t' ^ k = t ^ k}) : f.Separable ∧ BijOn g {t' | t' ^ k = t ^ k} (f.rootSet ℂ) := by
  classical
  set S := (nthRoots k (t ^ k)).toFinset with hS
  have hSEq : (S : Set ℂ) = {t' | t' ^ k = t ^ k} := by
    ext t'; simp [hS, mem_nthRoots hk]
  have hprim := Complex.isPrimitiveRoot_exp k hk.ne'
  have hSCard : S.card = k := by
    rw [hS, Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup (pow_ne_zero k ht)),
      hprim.card_nthRoots]
    split_ifs with h
    · rfl
    · exact absurd ⟨t, rfl⟩ h
  have hRootSetEq2 : f.rootSet ℂ = (f.roots.toFinset : Set ℂ) := by
    simp [rootSet_def, aroots_def]
  rw [← hSEq] at hmaps hinj ⊢
  rw [hRootSetEq2] at hmaps ⊢
  have hsub : S.image g ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_coe.1 (hmaps (Finset.mem_coe.2 hx))
  have hCardLe : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hRootsCard : f.roots.card ≤ k := hdeg ▸ card_roots' f
  have hImageCard : (S.image g).card = k := by rw [Finset.card_image_of_injOn hinj, hSCard]
  have heq : S.image g = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hmaps, hinj, ?_⟩
  · rw [← nodup_roots_iff_of_splits hf.ne_zero (IsAlgClosed.splits f),
      ← Multiset.toFinset_card_eq_card_iff_nodup]
    rw [← heq] at hCardLe ⊢
    omega
  · intro y hy
    rw [Finset.mem_coe, ← heq, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩

private lemma rescaled_coeffs_mem_ball_of_large (u : WeightedPlaneAndMonicCoefficients k d) {t : ℂ} {η : ℝ} (hη : 0 < η)
    (ht : 1 + (∑ p, ‖u.1 p‖) / η < ‖t‖) : rescaledFiberCoeffs u t ∈ ball (unityPolynomialCoeffs k) η := by
  have h0 : 0 ≤ (∑ p, ‖u.1 p‖) / η := div_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _) hη.le
  rw [mem_ball, dist_eq_norm, rescaledFiberCoeffs, add_sub_cancel_left]
  refine norm_scaled_coefficient_error_lt u hη (by linarith) ?_
  have : (∑ p, ‖u.1 p‖) / η < ‖t‖ := by linarith
  rw [div_lt_iff₀ hη] at this
  linarith [mul_comm ‖t‖ η]

theorem large_roots_of_monic_root_facts : LargeRootStep := by
  intro hR k d hk
  obtain ⟨δ, η, r, hδ, hδ1, hη, hsep, hr, hRootSetEq2⟩ := exists_continuous_root_near_one hR hk
  set ρ : WeightedPlaneAndMonicCoefficients k d → ℝ := fun u => 1 + (∑ p, ‖u.1 p‖) / η with hρ
  have hmem : ∀ x ∈ {x : WeightedPlaneAndMonicCoefficients k d × ℂ | ρ x.1 < ‖x.2‖}, rescaledFiberCoeffs x.1 x.2 ∈ ball (unityPolynomialCoeffs k) η :=
    fun x hx => rescaled_coeffs_mem_ball_of_large x.1 hη hx
  have hRhoGe : ∀ u, 1 ≤ ρ u := fun u => by
    have : 0 ≤ (∑ p, ‖u.1 p‖) / η := div_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _) hη.le
    simp only [hρ]; linarith
  have hNonzero : ∀ x ∈ {x : WeightedPlaneAndMonicCoefficients k d × ℂ | ρ x.1 < ‖x.2‖}, x.2 ≠ 0 := fun x hx h => by
    have := hRhoGe x.1; simp only [mem_ofPred_eq, h, norm_zero] at hx; linarith
  refine ⟨ρ, fun x => x.2 ^ (k + 1) * r (rescaledFiberCoeffs x.1 x.2), ?_, ?_, ?_⟩
  · simp only [hρ]; fun_prop
  · refine (continuous_snd.pow _).continuousOn.mul (hr.comp ?_ hmem)
    exact continuousOn_rescaled_fiber_coeffs.mono hNonzero
  · intro u t ht
    have hTNonzero2 : t ≠ 0 := hNonzero (u, t) ht
    have hnorm : ∀ t' : ℂ, t' ^ k = t ^ k → ρ u < ‖t'‖ := fun t' h' => by
      have : ‖t'‖ = ‖t‖ := by
        have := congrArg (‖·‖) h'
        simp only [norm_pow] at this
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1 this
      rw [this]; exact ht
    have hW : ∀ t' : ℂ, t' ^ k = t ^ k →
        (monicPolyOfCoeffs (rescaledFiberCoeffs u t')).IsRoot (r (rescaledFiberCoeffs u t')) ∧ ‖r (rescaledFiberCoeffs u t') - 1‖ < δ :=
      fun t' h' => hRootSetEq2 _ (hmem (u, t') (hnorm t' h'))
    obtain ⟨rPoly, hdeg⟩ := fiber_monic_and_natDegree hk u (t ^ k)
    have hmaps : MapsTo (fun t' => (u, t').2 ^ (k + 1) * r (rescaledFiberCoeffs (u, t').1 (u, t').2))
        {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) := by
      intro t' h'
      have htNeZero2 : t' ≠ 0 := hNonzero (u, t') (hnorm t' h')
      rw [mem_rootSet, coe_aeval_eq_eval]
      refine ⟨rPoly.ne_zero, ?_⟩
      simp only
      rw [← show t' ^ k = t ^ k from h', eval_fiber_eq_rescaled_eval hk u htNeZero2, (hW t' h').1.eq_zero, mul_zero]
    have hinj : InjOn (fun t' => (u, t').2 ^ (k + 1) * r (rescaledFiberCoeffs (u, t').1 (u, t').2))
        {t' | t' ^ k = t ^ k} := by
      intro t₁ h₁ t₂ h₂ h
      exact parameter_eq_of_scaled_roots_eq hδ hδ1 hsep (hNonzero (u, t₁) (hnorm t₁ h₁))
        (h₁.trans h₂.symm) (hW t₁ h₁).2 (hW t₂ h₂).2 h
    obtain ⟨liftMap, hbij⟩ := separable_and_bijOn_of_root_injection rPoly hdeg hTNonzero2 hk hmaps hinj
    exact ⟨hTNonzero2, liftMap, hbij⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
