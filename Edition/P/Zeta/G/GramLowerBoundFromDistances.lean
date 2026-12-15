/- Reading edition
Derives the lower bound ‖a‖² − ‖a‖δ − ‖a⊞p‖ε ≤ ⟨p,s⟩ from two distance estimates, three
Gram identities, and equality of the norms of a and b.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem gram_lower_bound_of_close_sums {w : ZeroEstimates.Setup2} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : pairing2 (a ⊞₂ p) (a ⊞₂ s) = norm2 a ^ 2 + pairing2 p s) (h2 : pairing2 (a ⊞₂ p) a = norm2 a ^ 2)
    (h3 : pairing2 (b ⊞₂ p) b = norm2 b ^ 2) (hab : norm2 b = norm2 a) :
    norm2 a ^ 2 - norm2 a * δ - norm2 (a ⊞₂ p) * ε ≤ pairing2 p s := by
  have hDistTri := inner_box_left_of_compatible (a ⊞₂ p) a b
  have hInnerB := abs_inner_sub_le_norm_mul_dist b (a ⊞₂ p) (b ⊞₂ p)
  have hInnerA := abs_inner_sub_le_norm_mul_dist (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [inner_comm b (a ⊞₂ p), inner_comm b (b ⊞₂ p), h3, hab] at hInnerB
  have hNormNonneg := normOf_nonneg a
  have hδ : norm2 a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ norm2 a * δ := mul_le_mul_of_nonneg_left hd hNormNonneg
  have hε : norm2 (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ norm2 (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (normOf_nonneg _)
  have a2 := abs_le.1 hInnerB
  have a3 := abs_le.1 hInnerA
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
