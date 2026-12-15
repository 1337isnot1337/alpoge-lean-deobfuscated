/- Reading edition
Combines the binary form radical estimate with separate bounds for squares and higher
powers with small last term to bound progression length uniformly.
-/

module
public import P.Consequences.P.ProgressionEndpointSquareBound
public import P.Consequences.P.PowerProductLengthWithSmallLastTerm
public import P.Consequences.S.SquareProgressionProductLengthBound

@[expose] public section

namespace ArithmeticResults

theorem bounded_length_of_binary_form_bound (hF : BinaryFormRadicalLowerBound) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, IsPerfectPowerProgression n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := eventually_endpoint_sq_lt_cube hF
  obtain ⟨K₃, h₃⟩ := bounded_length_of_small_last_term
  obtain ⟨K₂, h₂⟩ := bounded_length_of_square_product
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with hLogBound9 | hLogBound9
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ hLogBound9 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end ArithmeticResults
