/- Reading edition
Proves that finitely many complex numbers of modulus one have arbitrarily large positive
powers simultaneously within any prescribed positive distance of one.
-/

module
public import P.Roth.T.TorusApproximationAndHeightConditions

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem simultaneous_unit_circle_recurrence : ArbitrarilyLateTorusReturns := by
  intro n x hx η hη M
  have hNormPowOne : ∀ (l : Fin n) (q : ℕ), ‖(x l ^ (M + 1)) ^ q‖ = 1 := by
    intro l q
    simp [norm_pow, hx l]
  let Y : ℕ → (Fin n → ℂ) := fun q l => (x l ^ (M + 1)) ^ q
  have hmem : ∀ q, Y q ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => (hNormPowOne l q).le
  obtain ⟨_a, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq η hη
  have hd := hN (N + 1) (Nat.le_succ N)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨(M + 1) * (φ (N + 1) - φ N), ?_, ?_, ?_⟩
  · have h1 : 1 ≤ φ (N + 1) - φ N := by omega
    nlinarith
  · exact Nat.mul_pos (Nat.succ_pos M) (by omega)
  · intro l
    have key : ‖(x l ^ (M + 1)) ^ φ (N + 1) - (x l ^ (M + 1)) ^ φ N‖ < η := by
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt (norm_le_pi_norm (Y (φ (N + 1)) - Y (φ N)) l) hd
    have hsplit : (x l ^ (M + 1)) ^ φ (N + 1) - (x l ^ (M + 1)) ^ φ N =
        (x l ^ (M + 1)) ^ φ N * ((x l ^ (M + 1)) ^ (φ (N + 1) - φ N) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplit, norm_mul, hNormPowOne, one_mul] at key
    rwa [pow_mul]

end ArithmeticCore.Roth2.Subspace2
