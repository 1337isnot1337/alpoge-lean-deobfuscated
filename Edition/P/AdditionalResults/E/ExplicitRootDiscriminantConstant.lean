/- Reading edition
Defines an explicit ramification constant in n and combines a discriminant estimate for
relative extensions with factorial wild ramification bounds to give an explicit root
discriminant growth inequality.
-/

import P.AdditionalResults.R.RootDiscriminantGrowthBound

namespace FieldOfDefinitionBounds

open NumberField Module Real AbelianVarietyGalois Finset IsDedekindDomain

def ramificationConst (n : ℕ) : ℕ := (n ^ n * n) ^ (2 * (n ^ n) ^ 2) * (n * n.factorial)

open Computable2 in
theorem log_abs_discr_le_of_unramified_outside (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hn : finrank ℚ E ≤ n)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∉ S → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    logAbsDiscr E ≤ finrank F E * logAbsDiscr F + (finrank F E - 1) * ∑ v ∈ S, logAbsNorm2 v + ramificationConst n := by
  have N (w : HeightOneSpectrum (𝓞 E)) : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot
  have h1 := map_dvd Ideal.absNorm (different_dvd_prod_over_ramified_set hn h)
  simp only [map_mul, map_prod, map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h1
  have p := Finset.prod_ne_zero_iff.2 fun w (_ : w ∈ (finite_places_above2 (E := E) S).toFinset) =>
    pow_ne_zero (w.asIdeal.ramificationIdx (𝓞 F) - 1) (N w)
  have f := n.factorial_pos
  have h2 := log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot)))
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) h1))
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 p) (by positivity), Nat.cast_prod,
    log_prod fun w _ => Nat.cast_ne_zero.2 (pow_ne_zero _ (N w)), Nat.cast_pow, log_pow, Nat.cast_pow n.factorial,
    log_pow] at h2
  obtain ⟨s₁, -, s₂, -⟩ := primeLog_sum_bounds_over_set S (finite_places_above2 (E := E) S).toFinset fun w => (finite_places_above2 S).mem_toFinset
  have h3 : ∑ w ∈ (finite_places_above2 (E := E) S).toFinset,
      log ((Ideal.absNorm w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 F) - 1) : ℕ) : ℝ) =
        ∑ w ∈ (finite_places_above2 (E := E) S).toFinset, w.asIdeal.ramificationIdx (𝓞 F) * logAbsNorm2 w -
          ∑ w ∈ (finite_places_above2 (E := E) S).toFinset, logAbsNorm2 w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.cast_pow, log_pow, Nat.cast_pred (Ideal.ramificationIdx_pos _ _), sub_one_mul, logAbsNorm2]
  have h4 : (((n ^ n * n) ^ (2 * (n ^ n) ^ 2) : ℕ) : ℝ) * (finrank ℚ E * log n.factorial) ≤ ramificationConst n := by
    rw [ramificationConst, Nat.cast_mul _ (n * _), Nat.cast_mul n]
    gcongr
    exact log_le_self (Nat.cast_nonneg _)
  rw [logDiscr_eq_log_different_add (F := F)]
  linarith

theorem root_discr_le_explicit (K L : ComplexSubfield) [NumberField K] [NumberField L] (n : ℕ) (S : Finset (FinitePlace6 K)) (le : K ≤ L)
    (hn : finrank ℚ L ≤ n) (h : ∀ w ∉ S, ¬ placeDividesInt w n.factorial → ∀ g, isInertiaAt w g → ∀ z ∈ L, g.1 z = z) :
    log |(discr L : ℝ)| / finrank ℚ L ≤ (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K +
      (n.factorial + ramificationConst n : ℕ) := by
  classical
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have fin : {w : FinitePlace6 K | placeDividesInt w n.factorial}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((n.factorial : ℤ) : 𝓞 K)}) (by simpa using n.factorial_ne_zero)).subset
      fun v => Ideal.dvd_span_singleton.2
  have h₁ := log_abs_discr_le_of_unramified_outside K L n (S ∪ fin.toFinset) hn fun v hvMem => ramificationIdx_eq_one_of_inertia_trivial (fun _ => rfl) v
    (h _ (mt (mem_union_left _) hvMem) fun c => hvMem (mem_union_right _ (fin.mem_toFinset.2 c)))
  have h₂ := (sum_log_absNorm_le_finrank_mul_log2 n.factorial_ne_zero _ fun w => fin.mem_toFinset.1).trans
    (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h₃ := sum_union_inter (s₁ := S) (s₂ := fin.toFinset) (f := fun w => log (Ideal.absNorm w.asIdeal))
  have h₄ (T : Finset (FinitePlace6 K)) : 0 ≤ ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) := by positivity
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  simp only [Computable2.logAbsDiscr, Computable2.logAbsNorm2] at h₁
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_le_iff₀ (by positivity), add_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), Nat.cast_add]
  nlinarith [h₄ (S ∪ fin.toFinset), mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (h₄ _)).trans
    (h₃.trans_le (add_le_add_right h₂ _))) (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK hL) (ramificationConst n).cast_nonneg]

end FieldOfDefinitionBounds
