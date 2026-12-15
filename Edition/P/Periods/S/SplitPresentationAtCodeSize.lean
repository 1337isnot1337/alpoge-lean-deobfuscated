/- Reading edition
Shows that a number field with integral multiplication table admits a bounded split
presentation with bound given by the certificate code size function.
-/

import P.Periods.P.PowerBasisCoordinateBounds
import P.Periods.G.GaloisFieldForBoundedAlgebraicNumbers
import P.Periods.S.SplitPresentationFromGaloisClosure
import P.Periods.P.PartialPeriodEncodingEnumeration

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois BoundedHeightSearch Finset Module

theorem hasSplitPresentation_codeSize {n : ℕ} {K : ComplexSubfield} [NumberField K] {β : Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (H : ℕ) :
    existsBoundedSplitPresentation T H (fieldSearchBound T H) fun _ => True := by
  have basis := fun i => (bounded_root_of_multiplication_table table i).of_le2 (Nat.le_add_left _ H)
  have hH := Nat.le_add_right H (n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)
  have A₀ : H + (n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n) ≠ 0 := by positivity
  rw [fieldSearchBound, add_assoc, enumerationBound2]
  generalize H + _ = A at basis hH A₀
  obtain ⟨L, _, _, N, z, hN, hD, short, mem, top⟩ := exists_galois_field_of_bounded_roots A
  replace hD := hD.trans (Nat.pow_le_pow_right A₀.bot_lt hN)
  generalize (2 * A + 1) ^ (A + 1) * A = N' at hN hD
  generalize A ^ N' = D at hD
  have c₀ : (A.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 A.factorial_ne_zero
  have int {x : L} (h : IsHeightBounded A x) : IsIntegral ℤ (A.factorial * x) :=
    (isIntegral_algHom_iff L.val.toRingHom.toIntAlgHom Subtype.val_injective).1 h.is_integral_factorial_mul
  obtain ⟨t, ht, pb, gen⟩ := exists_primitive_element_bounded (z := fun i => A.factorial * z i) (top_unique (top.ge.trans
    (IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      simpa [c₀] using div_mem (IntermediateField.subset_adjoin ℚ (Set.range fun i => A.factorial * z i) ⟨i, rfl⟩)
        (natCast_mem _ A.factorial))))) hD
  have hGenInt : IsIntegral ℤ pb.gen := gen ▸ IsIntegral.sum _ fun i _ => ((isIntegral_natCast t).pow _).mul (int (short i))
  have size (σ : L →+* ℂ) :
      ‖σ pb.gen‖ ≤ ((N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) : ℕ) := by
    rw [gen, map_sum]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (((N' * D ^ 2 + 1) ^ N' : ℕ) * (A.factorial * (A + 1)) : ℝ)
      fun i _ => ?_).trans ?_)
    · rw [map_mul, map_mul, ← Nat.cast_pow, map_natCast, map_natCast, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast]
      refine mul_le_mul (Nat.cast_le.2 ?_) (mul_le_mul_of_nonneg_left ((short i).norm_le_bound σ) (Nat.cast_nonneg _))
        (by positivity) (Nat.cast_nonneg _)
      exact (Nat.pow_le_pow_left (ht.trans ((Nat.mul_le_mul_right _ hN).trans (Nat.le_succ _))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (i.2.le.trans hN))
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      push_cast
      gcongr
      exact_mod_cast hN.trans (Nat.le_succ _)
  have low : A + 1 ≤ (N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) :=
    (Nat.le_mul_of_pos_left _ A.factorial_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))
  generalize (N' + 1) * (N' * D ^ 2 + 1) ^ N' * (A.factorial * (A + 1)) = R at size low
  have dim : pb.dim ≤ D := pb.finrank.ge.trans hD
  have coord {x : L} := powerBasis_repr_mem_boundedRationals pb hGenInt dim (by omega) size A.factorial_ne_zero
    (Nat.le_add_left _ (D + (2 * R) ^ D)) (x := x)
  have coord' {x : L} (h : IsHeightBounded A x) := coord (int h) fun σ => (h.norm_le_bound σ).trans (by exact_mod_cast low)
  obtain ⟨s, hs, f, hf, κ, hκ, h⟩ := isSplitAlong_of_galois_powerBasis table pb hGenInt (H := H) (fun x hx => by
      rw [show x = (⟨x, hx⟩ : K) from rfl, ← β.sum_repr ⟨x, hx⟩]
      push_cast
      exact sum_mem fun i _ => L.smul_mem (mem _ (basis i)))
    (fun x hx => mem x (hx.of_le2 hH)) (dim.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (fun i => (minpoly_coeff_natAbs_le hGenInt hD (by omega) size i).trans
      ((Nat.le_add_left _ D).trans (Nat.le_add_right _ (coordinateBound2 D R A.factorial)))) (by
      rintro x (⟨σ, rfl⟩ | ⟨i, e⟩ | h)
      · exact coord ((isIntegral_natCast _).mul (hGenInt.map σ.toRingEquiv.toRingHom.toIntAlgHom))
          fun τ => size (τ.comp σ.toRingEquiv.toRingHom)
      · exact coord' (e ▸ basis i)
      · exact coord' (h.of_le2 hH))
  exact ⟨s, hs, f, hf, κ, hκ, h, trivial⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
