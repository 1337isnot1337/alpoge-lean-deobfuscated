import RationalAbc.RecursiveGrid.EliminateRank
import RationalAbc.RecursiveGrid.CoprimeShift

/-!
# A degree bound independent of the polynomial

Project 11, Q.M77866. Reading of Alpöge–Anonymous–Claude.
First account for the high multiplicities with a factor H
of degree at most 2M. Where the removed factor has nonzero constant
term, order survives cancellation. A relatively prime partner and
a resultant remove one rank at a new ratio 8(2M + 1)². Multiply H by
the witness from the smaller problem. Here the bound is existential.
P.M81580 makes this recursion explicit.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

theorem exists_uniform_witness_degree (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, ShiftLaws w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → UpperWeight w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ UpperWeight w D H ∧
        ∀ τ, Triangular rk τ → CommutesWithShift T τ → LowerOrder w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using UpperWeight.C (w := w) 0 (1 : k)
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
    obtain ⟨H, U, P₁, r, hH, hHdegree, hfactor, hdivides, hmul⟩ := split_large_powers w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hfactor, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hfactor; exact hP hfactor
    have hN₁ := hN.of_dvd hP hd
    have hl₁ := supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := choose_relatively_prime (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRsupport, hRdegree, hs'', hRratio, hRorder⟩ :=
      eliminate_top_rank hT.weight_pos hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN hs' hM'
    obtain ⟨H', hHne, hrecDegree, hrecZero⟩ := hD hT R N' s' hR hRsupport hRdegree hs'' hRratio
    refine ⟨H * H', mul_ne_zero hH hHne, hHdegree.mul hrecDegree, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hdivides
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hfactor, map_mul] at h
      have h₁ := h.cancel_left hU
      rw [hrecZero τ ht hc (hRorder τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end RationalAbcReading.Preliminary.GridShift
