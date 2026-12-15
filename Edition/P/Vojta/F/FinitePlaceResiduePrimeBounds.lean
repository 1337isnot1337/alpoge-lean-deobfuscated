/- Reading edition
Identifies the rational prime below each finite place through its residue characteristic
and relates its absolute value to the ideal norm and ramification index.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open NumberField Module

namespace FinitePlaceResiduePrime

variable {F : Type} [Field F] [NumberField F]

def residueChar (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem nat_cast_mem_iff_residue_char_dvd (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ residueChar w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

theorem residue_char_dvd_abs_norm (w : FinitePlace F) :
    residueChar w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (nat_cast_mem_iff_residue_char_dvd w _).1 (Ideal.absNorm_mem _)

theorem one_lt_abs_norm_maximal_ideal3 (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem residue_char_prime (w : FinitePlace F) : (residueChar w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (residueChar w)).resolve_right ?_
  intro h
  have := residue_char_dvd_abs_norm w
  rw [h, zero_dvd_iff] at this
  exact absurd this (one_lt_abs_norm_maximal_ideal3 w).ne_bot

theorem residue_char_le_abs_norm (w : FinitePlace F) : residueChar w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := one_lt_abs_norm_maximal_ideal3 w; omega) (residue_char_dvd_abs_norm w)

theorem nat_cast_mul_abs_norm_pow_multiplicity (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem multiplicity_residue_char_eq_ramification (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((residueChar w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (residueChar w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_prime w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(residueChar w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (nat_cast_mem_iff_residue_char_dvd w (residueChar w)).2 dvd_rfl)
  have hSpanIntMap : (Ideal.span {(residueChar w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((residueChar w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hNonzero : (Ideal.span {(residueChar w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hSpanIntMap, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (residue_char_prime w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hNonzero, hSpanIntMap]

theorem finite_place_residue_char_eq_inv_norm_pow (w : FinitePlace F) :
    w (residueChar w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := nat_cast_mul_abs_norm_pow_multiplicity w (residue_char_prime w).ne_zero
  rw [multiplicity_residue_char_eq_ramification] at h
  exact eq_inv_of_mul_eq_one_left h

end FinitePlaceResiduePrime

open FinitePlaceResiduePrime in
theorem finite_place_residue_characteristic_bounds : finitePlacePrimeAndLogBound := by
  intro F _ _
  refine ⟨residueChar, fun w => ⟨residue_char_prime w, residue_char_le_abs_norm w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [finite_place_residue_char_eq_inv_norm_pow]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (one_lt_abs_norm_maximal_ideal3 w).le
    have hq : (0 : ℝ) < (residueChar w : ℝ) := by exact_mod_cast (residue_char_prime w).pos
    apply inv_anti₀ hq
    calc (residueChar w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast residue_char_le_abs_norm w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' hNonzero
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [nat_cast_mem_iff_residue_char_dvd]
      intro hd
      exact hNonzero ((Nat.prime_dvd_prime_iff_eq (residue_char_prime w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (residueChar w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_prime w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (nat_cast_mem_iff_residue_char_dvd w (residueChar w)).2 dvd_rfl)
    rw [finite_place_residue_char_eq_inv_norm_pow, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end ArithmeticCore.V.AuxiliaryTower
