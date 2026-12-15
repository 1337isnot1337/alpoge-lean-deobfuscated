/- Reading edition
Defines a monotone primitive recursive bound by taking the maximum of three thresholds and
proves a strict bound on k under the stated hypotheses.
-/

module
public import P.Consequences.P.ProgressionEndpointRadicalThreshold
public import P.Consequences.S.SquareProgressionLengthBound
public import P.Consequences.A.ArithmeticProgressionLengthBound

@[expose] public section

namespace ArithmeticResults

open StatementData Polynomial

def combinedKBound (c : ℕ) : ℕ := max (progressionLengthThreshold c) (max squareProgressionLengthBound 64)

theorem monotone_combinedKBound : Monotone combinedKBound :=
  fun _ _ hab => max_le_max (progression_length_threshold_mono hab) le_rfl

theorem primrec_combinedKBound : Primrec combinedKBound :=
  Primrec.nat_max.comp progression_length_threshold_primrec (Primrec.const _)

theorem k_lt_combinedKBound {K : ℕ → ℕ → ℕ → ℕ} (hK : HomogeneousRadicalBound K) {n d k y l : ℕ}
    (h : IsPerfectPowerProgression n d k y l) : k < combinedKBound (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := progression_endpoint_sq_lt_cube hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with hLogBound9 | hLogBound9
  · obtain rfl : l = 2 := by omega
    have h2 := length_lt_bound_of_square_progression        hn hd hnd hy hH
    have : squareProgressionLengthBound ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := k_lt_64_of_last_term_sq_lt_cube ⟨hn, hd, hnd, hl, hy⟩ hLogBound9 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end ArithmeticResults
