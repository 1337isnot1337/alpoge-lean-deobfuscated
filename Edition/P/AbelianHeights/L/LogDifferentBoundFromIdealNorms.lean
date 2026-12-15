/- Reading edition
Computes absolute norms of extended ideals and the principal ideal of the extension degree
to turn divisibility of the different into a logarithmic norm bound.
-/

module
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

attribute [local instance] FractionRing.liftAlgebra in
private theorem abs_norm_map_eq_pow_finrank (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

private theorem abs_norm_degree_mul_mapped_product (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, abs_norm_map_eq_pow_finrank,
    map_prod]

theorem log_different_bound_of_dvd : logDifferentOfDvd := by
  intro hdvd F L _ _ _ _ _ _ S hS hRam
  have hDivEq2 := map_dvd Ideal.absNorm (hdvd F L S hRam)
  rw [abs_norm_degree_mul_mapped_product] at hDivEq2
  have hn : 0 < finrank F L := finrank_pos
  have hw : ∀ w ∈ S, (Ideal.absNorm w : ℝ) ≠ 0 := fun w hwAux4 ↦ by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (hS w hwAux4))
  have hProdBound : (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hw
  have hpos : (0 : ℝ) < finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
      finrank F L := by
    have : (0 : ℝ) < finrank F L := by exact_mod_cast hn
    positivity
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) ≤
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) hDivEq2
    exact_mod_cast this
  calc Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      ≤ Real.log (finrank F L ^ finrank ℚ L * (∏ w ∈ S, (Ideal.absNorm w : ℝ)) ^
          finrank F L) := Real.log_le_log hD hle
    _ = finrank ℚ L * Real.log (finrank F L) +
          finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ hProdBound), Real.log_pow, Real.log_pow,
        Real.log_prod hw]

end ArithmeticCore.AbelianHeights2
