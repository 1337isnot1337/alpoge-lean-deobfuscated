import RationalAbc.RecursiveGrid
import RationalAbc.RecursiveGrid.UniformWitness
import RationalAbc.RecursiveGrid.WittShifts

/-!
# Extending vanishing from the recursive grid

Project 11, P.M81580. Reading of Alpöge–Anonymous–Claude.
The rank induction of Q.M77866 now returns gridRecurrence (P.M35199).
Under ShiftLaws and N ≤ M s with s positive, split_large_powers
(Q.M28478) spends 2M of the witness degree on high multiplicities.
The coprime partner loses at most ⌊(s − 1)/2⌋ units of order. This
at most doubles the ratio, so eliminate_top_rank (Q.M54146) bounds
the next ratio by 8(2M + 1)².
Witt shifts supply the laws. The resulting witness works for every
translation. In RecursiveGrid.lean, zero_of_grid handles rounding and
interpolation, then recursive_grid_extension pulls back derivatives.
-/

open MvPolynomial
open scoped Polynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint
open RationalAbcReading.LocalEstimate (translatedWeightAbove)

noncomputable section

namespace RationalAbcReading.Preliminary

namespace GridShift

-- P.M81580:39–80
theorem explicit_witness_degree (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : ShiftLaws w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : UpperWeight w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ UpperWeight w (gridRecurrence l M) H ∧
      ∀ τ, Triangular rk τ → CommutesWithShift T τ → LowerOrder w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show UpperWeight w 0 1 by simpa using UpperWeight.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, hHdegree, hfactor, hdivides, hmul⟩ := split_large_powers w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hfactor, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using hfactor)
    have hN₁ := hN.of_dvd hP hd
    have hl₁ := supported_of_dvd hl hP hd
    -- The remaining multiplicities are at most ⌊(s − 1)/2⌋.
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := choose_relatively_prime (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, hRsupport, hRdegree, hs'', hRratio, hRorder⟩ :=
      eliminate_top_rank hT.weight_pos hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN (by omega) hM'
    obtain ⟨H', hHne, hrecDegree, hrecZero⟩ := ih _ R N' s' hR hRsupport hRdegree hs'' hRratio
    refine ⟨H * H', mul_ne_zero hH hHne, hHdegree.mul hrecDegree, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    -- One of the two witness factors must vanish after translation.
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hdivides
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hfactor, map_mul] at h
      have h₁ := h.cancel_left hU
      rw [hrecZero τ ht hc (hRorder τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end GridShift

namespace RecursiveGrid

-- P.M81580:98–108. The same H works at every z with the required order.
theorem elimination_witness : EliminationWitness := by
  intro d n M p _ K _ _ _ P D s hP hsupport hD hs hM
  obtain ⟨H, hH, hdeg, hzero⟩ := GridShift.explicit_witness_degree (n * d) M
    (GridShift.witt_shift_laws (p := p) (n := d) (k := K)) P D s hP hsupport hD hs hM
  refine ⟨H, hH, hdeg, fun z hz => ?_⟩
  have h := hzero (GridShift.trans z) (GridShift.trans_triangular z) (GridShift.trans_commutes z) hz
  rw [GridShift.constantCoeff_trans] at h
  exact h

-- P.M81580:84–109. Supply the witness in the rounding and interpolation argument.
theorem zero_on_recursive_grid (d n M p : ℕ) [Fact p.Prime]
    (hp : recursiveGridBound d n M < p) (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (N θ : ℝ) (Q : WittCoordinatePolynomial K (constantDepth d n))
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ weightAtMost p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ recursiveGridBound d n M) →
      Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) : Q = 0 :=
  zero_of_grid elimination_witness d n M p hp K N θ Q hθ hN hQ hω

end RecursiveGrid

-- P.M81580:111–124. The substitution proof now has its final hypothesis.
theorem recursive_grid_extension_holds : GridExtension recursiveGridBound :=
  recursive_grid_extension RecursiveGrid.elimination_witness

end RationalAbcReading.Preliminary
