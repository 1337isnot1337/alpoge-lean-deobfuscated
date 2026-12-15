/- Reading edition
Obtains a uniformly bounded nonzero polynomial whose transformed constant coefficient
vanishes under compatible triangular substitutions satisfying a lower monomial weight
bound.
-/

module
public import Q.AdditionalResults.W.WeightedMultiplicityFactorization
public import Q.AdditionalResults.E.EigenFamilyCoefficientBounds
public import Q.AdditionalResults.T.TriangularPolynomialElimination

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

theorem exists_uniform_vanishing_polynomial (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, IsEigen w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegeneration w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegeneration w D H ∧
        ∀ τ, IsSplitGadget rk τ → CompatibleOppositePairs T τ → WeightedOrderAtLeast w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using WeightedDegeneration.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, hEigen, hSplitU, hSplitP, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hSplitU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hSplitU; exact hP hSplitU
    have hN₁ := hN.of_dvd3 hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := exists_rel_prime_companion (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRadius, hRatio, hs'', hMCast, hDet⟩ :=
      elim hT.hPos6 hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN hs' hM'
    obtain ⟨H', hHReal, hMulVec, hRest2⟩ := hD hT R N' s' hR hRadius hRatio hs'' hMCast
    refine ⟨H * H', mul_ne_zero hH hHReal, hEigen.mul hMulVec, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSplitP
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hSplitU, map_mul] at h
      have h₁ := h.of_const_mul_error hU
      rw [hRest2 τ ht hc (hDet τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end WittAuxiliary
