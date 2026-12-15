/- Reading edition
Shows that an automorphism acting trivially modulo a prime away from 6p has exponent one
on a primitive pth root of unity.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma not_mem_prime_of_order_six_mul_eq_zero {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} (hp : p ≠ 0) (hw : projectiveVanishingOrder w (6 * p : L) = 0) :
    (p : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  have hSixPMem : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [Nat.cast_mul]
    exact w.asIdeal.mul_mem_left _ hmem
  have hcast : algebraMap (𝓞 L) L ((6 * p : ℕ) : 𝓞 L) = (6 * p : L) := by
    rw [map_natCast]; push_cast; rfl
  have hValNeZero : w.valuation L (6 * p : L) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp)
  have hValEqOne : w.valuation L (6 * p : L) = 1 := by
    unfold projectiveVanishingOrder at hw
    rw [← WithZero.exp_log hValNeZero, neg_eq_zero.mp hw, WithZero.exp_zero]
  rw [← hcast] at hValEqOne
  exact (w.valuation_eq_one_iff_notMem (K := L)).mp hValEqOne hSixPMem
theorem inertia_root_exponent_eq_one {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)} (hw : projectiveVanishingOrder w (6 * p : L) = 0)
    {s : L ≃ₐ[ℚ] L} (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) {t : ZMod p}
    (ht : s ζ = ζ ^ t.val) : t = 1 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨z, rfl⟩ : ∃ z : 𝓞 L, algebraMap (𝓞 L) L z = ζ := ⟨⟨ζ, hζ.isIntegral hpp.pos⟩, rfl⟩
  have hz : IsPrimitiveRoot z p :=
    hζ.of_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  set I := w.asIdeal
  have hPowSubMem : z ^ t.val - z ∈ I := by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    change w.valuation L (algebraMap (𝓞 L) L (z ^ t.val - z)) < 1
    rw [map_sub, map_pow, ← ht]
    exact hs _ (w.valuation_le_one z)
  by_contra hNotOne3
  have htNeOne : t.val ≠ 1 := fun h => hNotOne3 (by rw [← ZMod.natCast_zmod_val t, h, Nat.cast_one])
  have hlt : t.val < p := ZMod.val_lt t
  obtain ⟨k, hkPos, hkp, hk⟩ : ∃ k, 0 < k ∧ k < p ∧ Ideal.Quotient.mk I (z ^ k) = 1 := by
    have hu : IsUnit (Ideal.Quotient.mk I z) := (hz.isUnit hpp.ne_zero).map _
    have hq : Ideal.Quotient.mk I z ^ t.val = Ideal.Quotient.mk I z := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hPowSubMem
    rcases Nat.eq_zero_or_pos t.val with h0 | hpos
    · refine ⟨1, one_pos, hpp.one_lt, ?_⟩
      rw [h0, pow_zero] at hq
      rw [pow_one, ← hq]
    · refine ⟨t.val - 1, by omega, by omega, ?_⟩
      rw [map_pow]
      apply hu.mul_left_cancel
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel hpos, hq]
  have hη : IsPrimitiveRoot (z ^ k) p :=
    hz.pow_of_coprime k (Nat.coprime_of_lt_prime hkPos.ne' hkp hpp).symm
  have hsum := congrArg (Ideal.Quotient.mk I) (hη.geom_sum_eq_zero hpp.one_lt)
  rw [map_sum, map_zero] at hsum
  simp_rw [map_pow (Ideal.Quotient.mk I) (z ^ k), hk, one_pow] at hsum
  apply not_mem_prime_of_order_six_mul_eq_zero hpp.ne_zero hw
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  simpa using hsum

end ArithmeticResults.DegreeTheory
