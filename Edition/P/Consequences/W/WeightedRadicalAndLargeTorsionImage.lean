/- Reading edition
Computes the weighted radical of a curve with coprime discriminant and c4 as the product
of primes dividing Δ, and derives large torsion image from small image height bounds.
-/

module
public import P.Consequences.C.CorollaryImplicationChains

@[expose] public section

namespace ArithmeticResults

private theorem weighted_radical_eq_prod_primes_of_coprime (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : curveWeightedRadical W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold curveWeightedRadical weightedRadical
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have hBase4 : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' hBase4
  simp [hnot]

theorem small_image_bounds_imply_large_torsion : LargeTorsionImageChain := by
  intro hInvariants K hK hParameterBounds3 W p hΔ hcop hN hp hComboSwap13
  have hCompare : 3 ^ 350 * K ^ 7 ≤ curveWeightedRadical W := by
    rwa [weighted_radical_eq_prod_primes_of_coprime W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, hGalois2⟩ := hInvariants.2 K hK hParameterBounds3 W p hΔ hcop hCompare hp hComboSwap13
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := hGalois2 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end ArithmeticResults
