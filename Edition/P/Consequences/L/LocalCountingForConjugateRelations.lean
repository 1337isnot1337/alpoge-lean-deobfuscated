/- Reading edition
Uses valuation congruences and parity of square products to control local contributions
when a point approaches a prescribed zero of a conjugate polynomial relation.
-/

module
public import P.Consequences.C.ConjugateInterpolationAndDistanceGeometry

@[expose] public section

namespace ArithmeticResults.AuxiliaryLemmas

open NumberField IsDedekindDomain Polynomial WithZero

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)

private theorem valuation_pow_sub_pow_lt_one [Nontrivial Γ₀] {x y : R} (hx : v x ≤ 1)
    (hy : v y ≤ 1) (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hx).trans_lt ih
    · exact (mul_le_of_le_one_right' ((v.map_pow _ _).trans_le (pow_le_one' hy _))).trans_lt hxy

private theorem valuation_eval_le_one {P : R[X]} (hP : ∀ k, v (P.coeff k) ≤ 1) {x : R}
    (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP k) (pow_le_one' hx _)

private theorem valuation_eval_sub_eval_lt_one2 [Nontrivial Γ₀] {P : R[X]}
    (hP : ∀ k, v (P.coeff k) ≤ 1) {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v (P.eval x - P.eval y) < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun k _ ↦ ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hP k)).trans_lt (valuation_pow_sub_pow_lt_one v hx hy hxy k)

end Congruence

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem log_neg_of_ne_zero_of_lt_one {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem log_nonpos_of_le_one {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem one_le_numeratorMultiplicity {y : F} (hy0 : y ≠ 0) (hy : v.valuation F y < 1) :
    1 ≤ numeratorMultiplicity v y := by
  have := log_neg_of_ne_zero_of_lt_one ((Valuation.ne_zero_iff _).2 hy0) hy
  rw [numeratorMultiplicity]
  omega

private theorem log_valuation_add_of_mul_eq_sq {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

private theorem conjugate_pole_or_relation_vanishes {τ : F ≃ₐ[ℚ] F} {A B : F[X]} {z a : F}
    (ha : v.valuation F a ≤ 1) (hTauAValLeOne : v.valuation F (τ a) ≤ 1)
    (hA : ∀ k, v.valuation F (A.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (hLinearEvalZero2 : linearFirstEval A B a (τ a) = 0) (hsq : ∃ q : ℚ, (z - a) * τ (z - a) = (q : F) ^ 2)
    (hza : z ≠ a) (hLogValSubNegOne : log (v.valuation F (z - a)) = -1) :
    1 < v.valuation F (τ z) ∨ v.valuation F (linearFirstEval A B z (τ z)) < 1 := by
  obtain ⟨q, hq⟩ := hsq
  have hTauNe : τ (z - a) ≠ 0 := (map_ne_zero τ).2 (sub_ne_zero.2 hza)
  have heven := log_valuation_add_of_mul_eq_sq v (sub_ne_zero.2 hza) hTauNe hq
  rw [map_sub τ] at heven
  rcases lt_trichotomy (v.valuation F (τ z - τ a)) 1 with hlt | heq | hgt
  · right
    have hValSubLtOne : v.valuation F (z - a) < 1 := by
      have h := (log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hza))).1
        (show log (v.valuation F (z - a)) < 0 by omega)
      simpa using h
    have hImTauSub : v.valuation F (τ z) ≤ 1 := by
      simpa using Valuation.map_add_le _ hlt.le hTauAValLeOne
    have hL : linearFirstEval A B z (τ z) = (z - a) * A.eval (τ z) +
        a * (A.eval (τ z) - A.eval (τ a)) + (B.eval (τ z) - B.eval (τ a)) := by
      rw [← sub_zero (linearFirstEval A B z (τ z)), ← hLinearEvalZero2, linearFirstEval, linearFirstEval]
      ring
    rw [hL]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (valuation_eval_le_one _ hA hImTauSub)).trans_lt hValSubLtOne
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ha).trans_lt
        (valuation_eval_sub_eval_lt_one2 _ hA hImTauSub hTauAValLeOne hlt)
    · exact valuation_eval_sub_eval_lt_one2 _ hB hImTauSub hTauAValLeOne hlt
  · rw [heq, log_one] at heven
    omega
  · left
    by_contra h
    exact absurd hgt (not_lt.2 (Valuation.map_sub_le _ (not_lt.1 h) hTauAValLeOne))

open scoped Classical in
theorem conjugate_relation_local_count_bound : ConjugateRelationLocalCountBound := by
  intro F _ _ τ M p A B v z hR _ hA hB hL hsq hzNotMem15 hzCond hInf
  have hpMem : ∀ i, p i ∈ pointsAndConjugates τ p := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hImageMem22 : ∀ i, τ (p i) ∈ pointsAndConjugates τ p := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ τ (p j)) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p,
      (if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have hIndNonneg : 0 ≤ (if 1 < v.valuation F z then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have hIndicatorNonneg2 : 0 ≤ (if 1 < v.valuation F (τ z) then (1 : ℝ) else 0) :=
    ite_nonneg zero_le_one le_rfl
  have hMultNonneg : (0 : ℝ) ≤ numeratorMultiplicity v (linearFirstEval A B z (τ z)) := Nat.cast_nonneg _
  have hSumNonneg : (0 : ℝ) ≤ ∑ i, (numeratorMultiplicity v (z - p i) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hz : 1 < v.valuation F z
  · simp only [hz, ↓reduceIte]
    linarith
  obtain ⟨ρ, hRhoMem, hρ⟩ := hInf.resolve_left hz
  by_cases hRatioBound8 : ρ ∈ Finset.univ.image p
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hRatioBound8
    have hzi : z ≠ p i := fun h ↦ hzNotMem15 (h ▸ hpMem i)
    have hi : (numeratorMultiplicity v (z - p i) : ℝ) ≤ ∑ j, (numeratorMultiplicity v (z - p j) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (numeratorMultiplicity v (z - p j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have h1 := one_le_numeratorMultiplicity v (sub_ne_zero.2 hzi) hρ
    by_cases h2 : 2 ≤ numeratorMultiplicity v (z - p i)
    · have h2' : (2 : ℝ) ≤ numeratorMultiplicity v (z - p i) := by exact_mod_cast h2
      linarith
    have hLogValSubNegOne : log (v.valuation F (z - p i)) = -1 := by
      have := log_nonpos_of_le_one hρ.le
      rw [numeratorMultiplicity] at h1 h2
      omega
    rcases conjugate_pole_or_relation_vanishes v (hR _ (hpMem i)) (hR _ (hImageMem22 i)) hA hB (hL i) (hsq i) hzi
      hLogValSubNegOne with hImTauSub | hvProp
    · simp only [hImTauSub, ↓reduceIte]
      linarith
    · have hOneLeMult : (1 : ℝ) ≤ numeratorMultiplicity v (z - p i) := by exact_mod_cast h1
      have hOneLeMultEval : (1 : ℝ) ≤ numeratorMultiplicity v (linearFirstEval A B     z (τ z)) := by
        exact_mod_cast one_le_numeratorMultiplicity v hzCond hvProp
      linarith
  · have hSingleLe := Finset.single_le_sum
      (f := fun ρ ↦ if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (Finset.mem_sdiff.2 ⟨hRhoMem, hRatioBound8⟩)
    simp only [hρ, ↓reduceIte] at hSingleLe
    linarith

end ArithmeticResults.AuxiliaryLemmas
