/- Reading edition
Defines the residue characteristic of a finite place and proves it is a prime dividing the
absolute norm. Place values of natural numbers are computed through norms and ramification
indices. The final package also bounds the place value at the residue prime, gives value one
at other primes, and bounds a sum of logarithms of place values. In that package `hNonzero`
states that another prime differs from the residue prime, not that a quantity is nonzero.
-/

import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section

namespace ArithBounds.IdealPrimes

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def residueChar (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem natCast_mem_iff_residue_char_dvd (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ residueChar w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

private theorem residue_char_dvd_absNorm (w : FinitePlace F) :
    residueChar w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (natCast_mem_iff_residue_char_dvd w _).1 (Ideal.absNorm_mem _)

private theorem one_lt_abs_norm_maximal_ideal (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem residue_char_prime (w : FinitePlace F) : (residueChar w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) _).resolve_right fun h ↦ ?_
  have := residue_char_dvd_absNorm w
  rw [residueChar, h, zero_dvd_iff] at this
  exact (one_lt_abs_norm_maximal_ideal w).ne_bot this

private theorem residue_char_le_absNorm (w : FinitePlace F) :
    residueChar w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (zero_lt_one.trans (one_lt_abs_norm_maximal_ideal w)) (residue_char_dvd_absNorm w)

private theorem residue_char_mem (w : FinitePlace F) :
    ((residueChar w : ℕ) : 𝓞 F) ∈ w.maximalIdeal.asIdeal :=
  (natCast_mem_iff_residue_char_dvd w _).2 dvd_rfl

theorem multiplicity_residue_char_eq_ramificationIdx (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((residueChar w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (residueChar w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_prime w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(residueChar w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using residue_char_mem w)
  have hSpanIntMap : (Ideal.span {(residueChar w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((residueChar w : ℕ) : 𝓞 F)} := by
    simp [Ideal.map_span]
  have hNonzero : (Ideal.span {(residueChar w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hSpanIntMap, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (residue_char_prime w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hNonzero, hSpanIntMap]

private theorem place_natCast_mul_absNorm_pow (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  simpa using FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)

theorem place_residue_char_eq (w : FinitePlace F) :
    w (residueChar w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := place_natCast_mul_absNorm_pow w (residue_char_prime w).ne_zero
  rw [multiplicity_residue_char_eq_ramificationIdx] at h
  exact eq_inv_of_mul_eq_one_left h

theorem absNorm_ge_two_and_value_pow (F : Type) [Field F] [NumberField F]
    (w : FinitePlace F) :
    2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
      ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e) := by
  refine ⟨one_lt_abs_norm_maximal_ideal w, fun x hx ↦ ?_⟩
  have hValuationNe : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero hValuationNe).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hValuationNe, NNReal.coe_zpow, NNReal.coe_natCast]

theorem exists_residue_prime_data (F : Type) [Field F] [NumberField F] :
    ∃ q : FinitePlace F → ℕ,
    (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
      (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
      (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
    ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 →
      ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m := by
  refine ⟨residueChar, fun w ↦ ⟨residue_char_prime w, residue_char_le_absNorm w, ?_, ?_, ?_⟩, ?_⟩
  · have := w.maximalIdeal.isPrime
    rw [place_residue_char_eq]
    have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := mod_cast (one_lt_abs_norm_maximal_ideal w).le
    refine inv_anti₀ (mod_cast (residue_char_prime w).pos) ?_
    calc (residueChar w : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
          mod_cast residue_char_le_absNorm w
      _ ≤ _ := le_self_pow₀ hN (Ideal.ramificationIdx_pos _ ℤ).ne'
  · intro q' hq' hNonzero
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [natCast_mem_iff_residue_char_dvd]
      exact fun hd ↦ hNonzero ((Nat.prime_dvd_prime_iff_eq (residue_char_prime w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) _).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  · intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (residueChar w : ℤ) := Nat.prime_iff_prime_int.mp (residue_char_prime w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using residue_char_mem w)
    rw [place_residue_char_eq, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  · intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle (w : FinitePlace F) : w (m : F) ≤ 1 := by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
    have hpos (w : FinitePlace F) : 0 < w (m : F) := FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F ↦ w (m : F))
      (s := U) fun w hw ↦
        Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [FinitePlace.prod_eq_inv_abs_norm hm0, hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod fun w _ ↦ (hpos w).ne', ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow, neg_neg]
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end ArithBounds.IdealPrimes
