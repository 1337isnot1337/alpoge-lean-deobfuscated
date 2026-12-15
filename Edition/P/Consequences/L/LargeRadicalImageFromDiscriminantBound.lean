/- Reading edition
Uses the inequality rad(|Δ|) ≤ |Δ| to deduce the SL2 image threshold M + 1 from an
exceptional invariant bound M.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData WeierstrassCurve

private lemma radical_eq_of_coprime {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    curveWeightedRadical W = abcRadical W.Δ.natAbs := by
  unfold curveWeightedRadical weightedRadical abcRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have hpDvdDelta : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' hpDvdDelta hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma natural_radical_le_self4 {n : ℕ} (hn : n ≠ 0) : abcRadical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem large_image_of_integral_bounds : LargeImageFromIntegralBounds := by
  intro M hM W p hΔ hcop hN hp hComboSwap13
  by_contra hPowLe
  obtain ⟨-, hDeltaM⟩ := hM W p hΔ hcop hp hComboSwap13 hPowLe
  rw [radical_eq_of_coprime hcop] at hN
  have := natural_radical_le_self4 (Int.natAbs_ne_zero.mpr hΔ)
  omega

end ArithmeticResults.EllipticArithmetic
