/- Reading edition
Computes pole bounded spaces of a quadratic twist of an elliptic function field by
polynomial degree bounds, showing the genus equals deg H + 1 and that the twisting element
is not a lower power.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace QuadraticTwistGenus

variable {κ : Type} [Field κ]

theorem isIntegral_of_mem_subalgebra4 {E : Type} [Field E] [Algebra κ E] (R : Subalgebra κ E) {z : E} (h : z ∈ R) :
    IsIntegral R z :=
  isIntegral_algebraMap (R := R) (A := E) (x := ⟨z, h⟩)

theorem mem_of_isIntegral_of_inv_mem {E : Type} [Field E] [Algebra κ E] (R : Subalgebra κ E) {z : E}
    (hz : IsIntegral R z) (hi : z⁻¹ ∈ R) : z ∈ R := by
  by_cases h0 : z = 0
  · rw [h0]; exact R.zero_mem
  obtain ⟨p, hm, hp⟩ := hz
  rw [hm.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at hp
  have hn : p.natDegree ≠ 0 := by
    intro h
    rw [h] at hp
    simp at hp
  have e1 : z ^ p.natDegree * z⁻¹ ^ (p.natDegree - 1) = z := by
    have : z ^ p.natDegree = z ^ (p.natDegree - 1) * z := by rw [← pow_succ]; congr 1; omega
    rw [this, mul_comm (z ^ (p.natDegree - 1)) z, mul_assoc, ← mul_pow, mul_inv_cancel₀ h0,
      one_pow, mul_one]
  have hS : ∀ i ∈ Finset.range p.natDegree,
      eval₂ (algebraMap R E) z (C (p.coeff i) * X ^ i) * z⁻¹ ^ (p.natDegree - 1) =
        algebraMap R E (p.coeff i) * z⁻¹ ^ (p.natDegree - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e2 : z⁻¹ ^ (p.natDegree - 1) = z⁻¹ ^ i * z⁻¹ ^ (p.natDegree - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, e2, mul_assoc, ← mul_assoc (z ^ i), ← mul_pow,
      mul_inv_cancel₀ h0, one_pow, one_mul]
  have key : z = -∑ i ∈ Finset.range p.natDegree,
      algebraMap R E (p.coeff i) * z⁻¹ ^ (p.natDegree - 1 - i) := by
    calc z = z ^ p.natDegree * z⁻¹ ^ (p.natDegree - 1) := e1.symm
      _ = _ := by
        rw [eq_neg_of_add_eq_zero_left hp, neg_mul, Finset.sum_mul, Finset.sum_congr rfl hS]
  rw [key]
  exact R.neg_mem (R.sum_mem fun i _ => R.mul_mem (p.coeff i).2 (R.pow_mem hi _))

theorem aeval_div_pow_mem_adjoin_inv {E : Type} [Field E] [Algebra κ E] {t : E} (ht : t ≠ 0) (A : κ[X]) (N : ℕ)
    (hA : A.natDegree ≤ N) : aeval t A / t ^ N ∈ Algebra.adjoin κ {t⁻¹} := by
  have key : ∀ i ∈ Finset.range (N + 1),
      aeval t (monomial i (A.coeff i)) / t ^ N ∈ Algebra.adjoin κ {t⁻¹} := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : aeval t (monomial i (A.coeff i)) / t ^ N =
        algebraMap κ E (A.coeff i) * t⁻¹ ^ (N - i) := by
      have e2 : t ^ N = t ^ i * t ^ (N - i) := by rw [← pow_add]; congr 1; omega
      rw [aeval_monomial, e2, inv_pow, mul_div_assoc, div_mul_eq_div_div,
        div_self (pow_ne_zero _ ht), one_div]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hs := A.as_sum_range' (N + 1) (by omega)
  rw [hs, map_sum, Finset.sum_div]
  exact Subalgebra.sum_mem _ key

theorem not_mem_adjoin_inv_of_transcendental {E : Type} [Field E] [Algebra κ E] {t : E} (ht : Transcendental κ t) :
    t ∉ Algebra.adjoin κ {t⁻¹} := by
  intro h
  have h0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨C', hC⟩ := h
  let _ := invertibleOfNonzero (inv_ne_zero h0)
  have e := eval₂_reflect_mul_pow (algebraMap κ E) t⁻¹ C'.natDegree C' le_rfl
  rw [invOf_eq_inv, inv_inv] at e
  change aeval t⁻¹ C' = t at hC
  rw [← aeval_def, ← aeval_def, hC] at e
  apply ht
  refine ⟨X ^ (C'.natDegree + 1) - reflect C'.natDegree C', fun h => ?_, ?_⟩
  · have := congrArg (fun q => q.coeff (C'.natDegree + 1)) h
    simp only [coeff_sub, coeff_X_pow, ite_true, coeff_reflect, coeff_zero] at this
    rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)] at this
    simp at this
  · rw [map_sub, map_pow, aeval_X]
    have e' : aeval t (reflect C'.natDegree C') = t ^ (C'.natDegree + 1) := by
      have := congrArg (fun s => s * t ^ C'.natDegree) e
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one] at this
      rw [this, pow_succ]; ring
    rw [e', sub_self]

theorem integral_aeval_div_pow_iff_nat_degree_le {E : Type} [Field E] [Algebra κ E] {t : E} (ht : Transcendental κ t) (A : κ[X])
    (N : ℕ) : IsIntegral (Algebra.adjoin κ {t⁻¹}) (aeval t A / t ^ N) ↔ A.natDegree ≤ N := by
  have h0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  refine ⟨fun hI => ?_, fun hA => isIntegral_of_mem_subalgebra4 _ (aeval_div_pow_mem_adjoin_inv h0 A N hA)⟩
  by_contra hlt
  rw [not_le] at hlt
  have hANe : A ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hlt
    omega
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hANe
  have hPowMem : t⁻¹ ^ (A.natDegree - 1 - N) ∈ Algebra.adjoin κ {t⁻¹} :=
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have hI2 := hI.mul (isIntegral_of_mem_subalgebra4 _ hPowMem)
  have e : aeval t A / t ^ N * t⁻¹ ^ (A.natDegree - 1 - N) =
      aeval t A.eraseLead / t ^ (A.natDegree - 1) + algebraMap κ E A.leadingCoeff * t := by
    have e1 : t ^ A.natDegree = t ^ (A.natDegree - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    have e2 : t ^ (A.natDegree - 1) = t ^ N * t ^ (A.natDegree - 1 - N) := by
      rw [← pow_add]; congr 1; omega
    have hSquare7 : aeval t A =
        aeval t A.eraseLead + algebraMap κ E A.leadingCoeff * t ^ A.natDegree := by
      conv_lhs => rw [← A.eraseLead_add_C_mul_X_pow]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
    rw [hSquare7, e1, e2, inv_pow]
    have h1 : t ^ N ≠ 0 := pow_ne_zero _ h0
    have h2 : t ^ (A.natDegree - 1 - N) ≠ 0 := pow_ne_zero _ h0
    field_simp
  rw [e] at hI2
  have hm := aeval_div_pow_mem_adjoin_inv h0 A.eraseLead (A.natDegree - 1) (A.eraseLead_natDegree_le)
  have hIntegralLcT : IsIntegral (Algebra.adjoin κ {t⁻¹}) (algebraMap κ E A.leadingCoeff * t) := by
    have := hI2.sub (isIntegral_of_mem_subalgebra4 _ hm)
    rwa [add_sub_cancel_left] at this
  have htIntegral : IsIntegral (Algebra.adjoin κ {t⁻¹}) t := by
    have hSplit30 : t = algebraMap κ E (A.leadingCoeff⁻¹) * (algebraMap κ E A.leadingCoeff * t) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]
    have := (isIntegral_of_mem_subalgebra4 _ (Subalgebra.algebraMap_mem _ (A.leadingCoeff⁻¹))).mul hIntegralLcT
    rwa [← hSplit30] at this
  exact not_mem_adjoin_inv_of_transcendental ht (mem_of_isIntegral_of_inv_mem _ htIntegral (Algebra.subset_adjoin (Set.mem_singleton _)))

theorem exists_linear_repr_of_sq_mem_base {K L : Type} [Field K] [Field L] [Algebra K L] {w : L} {h0 : K}
    (hw : w ^ 2 = algebraMap K L h0) (htop : K⟮w⟯ = ⊤) (f : L) :
    ∃ c d : K, f = algebraMap K L c + algebraMap K L d * w := by
  have halg : IsAlgebraic K w := ⟨X ^ 2 - C h0, X_pow_sub_C_ne_zero two_pos h0, by simp [hw]⟩
  have hf : f ∈ Algebra.adjoin K {w} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg, htop]
    trivial
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + b * d * h0, a * d + b * c, by
      simp only [map_add, map_mul]
      linear_combination (algebraMap K L b * algebraMap K L d) * hw⟩

theorem coeffs_eq_zero_of_quadratic_relation {K L : Type} [Field K] [Field L] [Algebra K L] {w : L}
    (hrank : finrank K L = 2) (htop : K⟮w⟯ = ⊤) {c d : K}
    (h : algebraMap K L c + algebraMap K L d * w = 0) : c = 0 ∧ d = 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [map_zero, zero_mul, add_zero, map_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hd' : algebraMap K L d ≠ 0 := by simpa using hd
    have hw : w = algebraMap K L (-c / d) := by
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
    have hb : K⟮w⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr
      (hw ▸ IntermediateField.algebraMap_mem _ _)
    rw [htop] at hb
    rw [← IntermediateField.finrank_top', hb, IntermediateField.finrank_bot] at hrank
    omega

section saturated_of_lift_base
variable {K : Type} [Field K] [Algebra κ K] {G : κ[X]} {x y : K}

theorem exists_polynomial_repr_of_integral_sq
    (hIntegralIff2 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {c : K} (h : IsIntegral (Algebra.adjoin κ {x}) (c ^ 2)) :
    ∃ p q : κ[X], c = aeval x p + aeval x q * y :=
  (hIntegralIff2 c).mp (IsIntegral.of_pow two_pos h)

theorem exists_repr_of_sq_mul_integral (hx : Transcendental κ x) (hy : y ^ 2 = aeval x G)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (hIntegralIff2 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {H : κ[X]} (hH : Squarefree H) (hcop : IsCoprime H G) (h2 : (2 : κ) ≠ 0) {d : K}
    (h : IsIntegral (Algebra.adjoin κ {x}) (d ^ 2 * aeval x H)) :
    ∃ p q : κ[X], d = aeval x p + aeval x q * y := by
  have hHNe13 : H ≠ 0 := by rintro rfl; exact not_squarefree_zero hH
  have hAevalNe : aeval x H ≠ 0 := fun h0 => hx ⟨H, hHNe13, h0⟩
  have hAevalIntegral : IsIntegral (Algebra.adjoin κ {x}) (aeval x H) := (hIntegralIff2 _).mpr ⟨H, 0, by simp⟩
  have h1 : IsIntegral (Algebra.adjoin κ {x}) ((d * aeval x H) ^ 2) := by
    rw [show (d * aeval x H) ^ 2 = d ^ 2 * aeval x H * aeval x H by ring]
    exact h.mul hAevalIntegral
  obtain ⟨p, q, hpq⟩ := (hIntegralIff2 _).mp (IsIntegral.of_pow two_pos h1)
  obtain ⟨P, Q, hPQ⟩ := (hIntegralIff2 _).mp h
  have key : aeval x (p ^ 2 + q ^ 2 * G - H * P) + aeval x (2 * p * q - H * Q) * y = 0 := by
    have e : (d * aeval x H) ^ 2 = aeval x H * (d ^ 2 * aeval x H) := by ring
    rw [hpq, hPQ] at e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - (aeval x q) ^ 2 * hy
  obtain ⟨hA, hB⟩ := hN2 _ _ key
  have hB' : H ∣ p * q := by
    have h3 : H ∣ 2 * (p * q) := ⟨Q, by linear_combination hB⟩
    have hu : IsUnit (2 : κ[X]) := by
      rw [show (2 : κ[X]) = C 2 from (map_ofNat C 2).symm]
      exact isUnit_C.mpr h2.isUnit
    exact hu.dvd_mul_left.mp h3
  have hA' : H ∣ p ^ 2 + q ^ 2 * G := ⟨P, by linear_combination hA⟩
  have hDvdPow : H ∣ p ^ 4 := by
    have e : p ^ 4 = p ^ 2 * (p ^ 2 + q ^ 2 * G) - (p * q) * (p * q * G) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hA' _) (dvd_mul_of_dvd_left hB' _)
  have hq4 : H ∣ (q * G) ^ 4 := by
    have e : (q * G) ^ 4 =
        G ^ 2 * (q ^ 2 * G * (p ^ 2 + q ^ 2 * G) - (p * q) * (p * q * G)) := by ring
    rw [e]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right hA' _) (dvd_mul_of_dvd_left hB' _)) _
  have hp : H ∣ p := (hH.dvd_pow_iff_dvd (by norm_num)).mp hDvdPow
  have hq : H ∣ q := hcop.dvd_of_dvd_mul_right ((hH.dvd_pow_iff_dvd (by norm_num)).mp hq4)
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  refine ⟨p', q', mul_right_cancel₀ hAevalNe ?_⟩
  rw [hpq]
  simp only [map_mul]
  ring

theorem aeval_not_power_of_separable (hy : y ^ 2 = aeval x G)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (hIntegralIff2 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    {H : κ[X]} (hsep : (G * H).Separable) (hDegThree : G.natDegree = 3) (hHNe13 : 0 < H.natDegree)
    (h2 : (2 : κ) ≠ 0) : HasNoLowerEvenPowerRelation 2 (aeval x H) := by
  intro n h hnPos hn2 heq
  obtain rfl : n = 1 := by omega
  have hsq : (h ^ 2) ^ 2 = (aeval x H) ^ 2 := by rw [← pow_mul]; simpa using heq
  have key : ∀ e : κ, e ≠ 0 → h ^ 2 = aeval x (C e * H) → False := by
    intro e he hh
    obtain ⟨p, q, rfl⟩ :=
      (hIntegralIff2 h).mp (IsIntegral.of_pow two_pos ((hIntegralIff2 _).mpr ⟨C e * H, 0, by simp [hh]⟩))
    have hEvalSum : aeval x (p ^ 2 + q ^ 2 * G - C e * H) + aeval x (2 * p * q) * y = 0 := by
      rw [← sub_eq_zero] at hh
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hh ⊢
      linear_combination hh - (aeval x q) ^ 2 * hy
    obtain ⟨hpCond, hqCond⟩ := hN2 _ _ hEvalSum
    have hpq : p * q = 0 := by
      have h5 : (2 : κ[X]) * (p * q) = 0 := by rw [← hqCond]; ring
      rcases mul_eq_zero.mp h5 with hZero | hZero
      · exact absurd hZero (by
          rw [show (2 : κ[X]) = C 2 from (map_ofNat C 2).symm]
          exact C_ne_zero.mpr h2)
      · exact hZero
    rcases mul_eq_zero.mp hpq with hp | hq
    · subst hp
      have hEq102 : H = C e⁻¹ * (q ^ 2 * G) := by
        have h' : q ^ 2 * G = C e * H := by linear_combination hpCond
        rw [h', ← mul_assoc, ← C_mul, inv_mul_cancel₀ he, C_1, one_mul]
      have hu : IsUnit G := hsep.squarefree G (mul_dvd_mul_left G ⟨C e⁻¹ * q ^ 2, by
        rw [hEq102]; ring⟩)
      rw [natDegree_eq_zero_of_isUnit hu] at hDegThree
      omega
    · subst hq
      have hEq102 : H = C e⁻¹ * p ^ 2 := by
        have h' : p ^ 2 = C e * H := by linear_combination hpCond
        rw [h', ← mul_assoc, ← C_mul, inv_mul_cancel₀ he, C_1, one_mul]
      have hu : IsUnit p := (Separable.of_mul_right hsep).squarefree p ⟨C e⁻¹, by rw [hEq102]; ring⟩
      rw [hEq102, natDegree_C_mul (inv_ne_zero he), natDegree_pow,
        natDegree_eq_zero_of_isUnit hu] at hHNe13
      omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · exact key 1 one_ne_zero (by simp [h1])
  · exact key (-1) (by norm_num) (by simp [h1])

theorem degree_bounds_of_cubic_sum_sq_mul {H p q : κ[X]} (hG : G.natDegree = 3) (hH : H ≠ 0) {M : ℕ}
    (h : ((p ^ 2 + q ^ 2 * G) * H).natDegree ≤ M) :
    (p ≠ 0 → 2 * p.natDegree + H.natDegree ≤ M) ∧
      (q ≠ 0 → 2 * q.natDegree + 3 + H.natDegree ≤ M) := by
  have hGNe18 : G ≠ 0 := by rintro rfl; simp at hG
  have hDegSq : ∀ p : κ[X], (p ^ 2).natDegree = 2 * p.natDegree := fun p => by
    rw [natDegree_pow]
  have hDegSqG : ∀ q : κ[X], q ≠ 0 → (q ^ 2 * G).natDegree = 2 * q.natDegree + 3 := fun q hq => by
    rw [natDegree_mul (pow_ne_zero _ hq) hGNe18, natDegree_pow, hG]
  by_cases hp : p = 0
  · subst hp
    refine ⟨fun h' => absurd rfl h', fun hq => ?_⟩
    have hSqGNe : q ^ 2 * G ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) hGNe18
    rw [zero_pow two_ne_zero, zero_add, natDegree_mul hSqGNe hH, hDegSqG q hq] at h
    exact h
  by_cases hq : q = 0
  · subst hq
    refine ⟨fun _ => ?_, fun h' => absurd rfl h'⟩
    rw [zero_pow two_ne_zero, zero_mul, add_zero, natDegree_mul (pow_ne_zero _ hp) hH, hDegSq] at h
    exact h
  have hDegNe : (p ^ 2).natDegree ≠ (q ^ 2 * G).natDegree := by rw [hDegSq, hDegSqG q hq]; omega
  have hS : (p ^ 2 + q ^ 2 * G).natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) ∧
      p ^ 2 + q ^ 2 * G ≠ 0 := by
    rcases lt_or_gt_of_ne hDegNe with hl | hl
    · have e := natDegree_add_eq_right_of_natDegree_lt hl
      rw [hDegSq, hDegSqG q hq] at hl
      rw [hDegSqG q hq] at e
      refine ⟨by rw [e]; omega, fun h0 => ?_⟩
      rw [h0, natDegree_zero] at e
      omega
    · have e := natDegree_add_eq_left_of_natDegree_lt hl
      rw [hDegSq, hDegSqG q hq] at hl
      rw [hDegSq] at e
      refine ⟨by rw [e]; omega, fun h0 => ?_⟩
      rw [h0, natDegree_zero] at e
      have : p.natDegree ≠ 0 := by omega
      omega
  rw [natDegree_mul hS.2 hH, hS.1] at h
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem nat_degree_sq_mul_le (q S : κ[X]) {M : ℕ} (h : q ≠ 0 → 2 * q.natDegree + S.natDegree ≤ M) :
    (q ^ 2 * S).natDegree ≤ M := by
  by_cases hq : q = 0
  · simp [hq]
  · refine (natDegree_mul_le).trans ?_
    have := natDegree_pow_le (p := q) (n := 2)
    have := h hq
    omega

theorem natDegree_bounds_of_integral_inv (par : RootExpansionIntegralityCriterion) (hLimitAux2 : IsHyperellipticPresentation G x y) (hrank : finrank κ⟮x⟯ K = 2)
    (h2 : (2 : κ) ≠ 0) (P Q : κ[X]) (N : ℕ)
    (h : IsIntegral (Algebra.adjoin κ {x⁻¹}) ((aeval x P + aeval x Q * y) / x ^ N)) :
    (P ^ 2).natDegree ≤ 2 * N ∧ (Q ^ 2 * G).natDegree ≤ 2 * N := by
  set x' := IntermediateField.AdjoinSimple.gen κ x
  have hGenEq : algebraMap κ⟮x⟯ K x' = x := IntermediateField.AdjoinSimple.algebraMap_gen κ x
  have hx' : Transcendental κ x' := by
    intro ha
    apply hLimitAux2.1
    rw [← hGenEq]
    exact ha.algHom (IsScalarTower.toAlgHom κ κ⟮x⟯ K)
  have hRadical14 : IsPureRadicalExtension 2 (aeval x' G) y := by
    refine ⟨?_, ?_, hrank⟩
    · rw [← aeval_algebraMap_apply, hGenEq, hLimitAux2.2.1]
    · rw [eq_top_iff]
      intro z _
      have hle : κ⟮x, y⟯ ≤ (κ⟮x⟯⟮y⟯).restrictScalars κ := by
        rw [IntermediateField.adjoin_le_iff]
        intro v hvMem
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        rcases hvMem with rfl | hvMem
        · rw [← hGenEq]; exact IntermediateField.algebraMap_mem _ x'
        · rw [Set.mem_singleton_iff.mp hvMem]; exact IntermediateField.mem_adjoin_simple_self _ _
      have hz : z ∈ κ⟮x, y⟯ := by rw [hLimitAux2.2.2]; trivial
      exact (IntermediateField.mem_restrictScalars _).mp (hle hz)
  have hP := par κ κ⟮x⟯ K 2 (aeval x' G) x'⁻¹ y ![aeval x' P / x' ^ N, aeval x' Q / x' ^ N]
    (by exact_mod_cast h2) hRadical14
  have hsum : (∑ i : Fin 2, ![aeval x' P / x' ^ N, aeval x' Q / x' ^ N] i • y ^ (i : ℕ)) =
      (aeval x P + aeval x Q * y) / x ^ N := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Algebra.smul_def, mul_one, map_div₀, map_pow,
      ← aeval_algebraMap_apply, hGenEq]
    ring
  have hinv : algebraMap κ⟮x⟯ K x'⁻¹ = x⁻¹ := by rw [map_inv₀, hGenEq]
  rw [hinv, hsum] at hP
  have h' := hP.mp h
  have i0 := h' 0
  have hOne := h' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, mul_one] at i0 hOne
  have e0 : (aeval x' P / x' ^ N) ^ 2 = aeval x' (P ^ 2) / x' ^ (2 * N) := by
    rw [map_pow, div_pow, ← pow_mul, mul_comm N 2]
  have e1 : (aeval x' Q / x' ^ N) ^ 2 * aeval x' G = aeval x' (Q ^ 2 * G) / x' ^ (2 * N) := by
    rw [map_mul, map_pow, div_pow, ← pow_mul, mul_comm N 2]
    ring
  rw [e0] at i0
  rw [e1] at hOne
  exact ⟨(integral_aeval_div_pow_iff_nat_degree_le hx' _ _).mp i0, (integral_aeval_div_pow_iff_nat_degree_le hx' _ _).mp hOne⟩

end saturated_of_lift_base

section PureRadical
variable {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra κ L]
  [IsScalarTower κ K L] {G H : κ[X]} {x y : K} {w : L}

theorem mem_poleBoundedSpace_twist_iff [PerfectField κ] (B : CurveArithmeticPrerequisites) (par : RootExpansionIntegralityCriterion) (h2 : (2 : κ) ≠ 0)
    (hsep : (G * H).Separable) (hDegThree : G.natDegree = 3) (hLimitAux2 : IsHyperellipticPresentation G x y)
    (hRadical14 : IsPureRadicalExtension 2 (aeval x H) w) (hTranscendental12 : Transcendental κ (algebraMap K L x))
    (hfd : FiniteDimensional κ⟮algebraMap K L x⟯ L) (m : ℕ) (f : L) :
    f ∈ polePowerSpace κ (algebraMap K L x) m ↔ ∃ p1 qCoeff p2 hSecondProduct : κ[X], p1.natDegree ≤ m ∧
      (qCoeff ≠ 0 → 2 * qCoeff.natDegree + 3 ≤ 2 * m) ∧ (p2 ≠ 0 → 2 * p2.natDegree + H.natDegree ≤ 2 * m) ∧
      (hSecondProduct ≠ 0 → 2 * hSecondProduct.natDegree + 3 + H.natDegree ≤ 2 * m) ∧
      f = algebraMap K L (aeval x p1 + aeval x qCoeff * y) +
        algebraMap K L (aeval x p2 + aeval x hSecondProduct * y) * w := by
  obtain ⟨-, -, -, hClosure, -⟩ := B.closure κ L (algebraMap K L x) hTranscendental12 hfd
  rw [hClosure]
  obtain ⟨hN1, hN2, hN⟩ := B.normal κ K G x y h2 (Separable.of_mul_left hsep) (by omega) hLimitAux2
  have hIntegralIff2 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y := fun f => (hN f).2
  have hx := hLimitAux2.1
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hy := hLimitAux2.2.1
  have hH : Squarefree H := (Separable.of_mul_right hsep).squarefree
  have hHNe13 : H ≠ 0 := by rintro rfl; exact not_squarefree_zero hH
  have hGNe18 : G ≠ 0 := by rintro rfl; simp at hDegThree
  have hcop : IsCoprime H G := (Separable.isCoprime hsep).symm
  have hn2 : ((2 : ℕ) : κ) ≠ 0 := by exact_mod_cast h2
  have parts : ∀ φ c d : K, IsIntegral (Algebra.adjoin κ {algebraMap K L φ})
      (algebraMap K L c + algebraMap K L d * w) ↔ IsIntegral (Algebra.adjoin κ {φ}) (c ^ 2) ∧
        IsIntegral (Algebra.adjoin κ {φ}) (d ^ 2 * aeval x H) := by
    intro φ c d
    have := par κ K L 2 (aeval x H) φ w ![c, d] hn2 hRadical14
    simp only [Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, Algebra.smul_def] at this
    exact this
  have hMapInv : algebraMap K L x⁻¹ = (algebraMap K L x)⁻¹ := map_inv₀ _ _
  have ediv : ∀ c d : K, (algebraMap K L c + algebraMap K L d * w) / (algebraMap K L x) ^ m =
      algebraMap K L (c / x ^ m) + algebraMap K L (d / x ^ m) * w := by
    intro c d
    simp only [map_div₀, map_pow]
    ring
  have e2 : ∀ p2 hSecondProduct : κ[X], ((aeval x p2 + aeval x hSecondProduct * y) / x ^ m) ^ 2 * aeval x H =
      (aeval x ((p2 ^ 2 + hSecondProduct ^ 2 * G) * H) + aeval x (2 * p2 * hSecondProduct * H) * y) / x ^ (2 * m) := by
    intro p2 hSecondProduct
    rw [div_pow, ← pow_mul, mul_comm m 2, div_mul_eq_mul_div]
    congr 1
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (aeval x hSecondProduct ^ 2 * aeval x H) * hy
  constructor
  · rintro ⟨hI, hRestProp⟩
    obtain ⟨c, d, rfl⟩ := exists_linear_repr_of_sq_mem_base hRadical14.1 hRadical14.2.1 f
    obtain ⟨hc, hd⟩ := (parts x c d).mp hI
    obtain ⟨p1, qCoeff, rfl⟩ := exists_polynomial_repr_of_integral_sq hIntegralIff2 hc
    obtain ⟨p2, hSecondProduct, rfl⟩ := exists_repr_of_sq_mul_integral hx hy hN2 hIntegralIff2 hH hcop h2 hd
    rw [ediv, ← hMapInv, parts] at hRestProp
    obtain ⟨hJ1, hJ2⟩ := hRestProp
    have hc' := natDegree_bounds_of_integral_inv par hLimitAux2 hN1 h2 p1 qCoeff m (IsIntegral.of_pow two_pos hJ1)
    rw [e2] at hJ2
    have hd' := (natDegree_bounds_of_integral_inv par hLimitAux2 hN1 h2 _ _ (2 * m) hJ2).1
    rw [natDegree_pow] at hd'
    have growthLabelVertex := degree_bounds_of_cubic_sum_sq_mul (M := 2 * m) hDegThree hHNe13 (p := p2) (q := hSecondProduct) (by omega)
    refine ⟨p1, qCoeff, p2, hSecondProduct, ?_, ?_, growthLabelVertex.1, growthLabelVertex.2, rfl⟩
    · have := hc'.1
      rw [natDegree_pow] at this
      omega
    · intro hq
      have := hc'.2
      rw [natDegree_mul (pow_ne_zero _ hq) hGNe18, natDegree_pow, hDegThree] at this
      omega
  · rintro ⟨p1, qCoeff, p2, hSecondProduct, h1, h2', h3, h4, rfl⟩
    refine ⟨(parts x _ _).mpr ⟨((hIntegralIff2 _).mpr ⟨p1, qCoeff, rfl⟩).pow 2, (hIntegralIff2 _).mpr
      ⟨(p2 ^ 2 + hSecondProduct ^ 2 * G) * H, 2 * p2 * hSecondProduct * H, ?_⟩⟩, ?_⟩
    · simp only [map_add, map_mul, map_pow, map_ofNat]
      linear_combination (aeval x hSecondProduct ^ 2 * aeval x H) * hy
    rw [ediv, ← hMapInv, parts]
    refine ⟨IsIntegral.pow ?_ 2, ?_⟩
    · have s1 := isIntegral_of_mem_subalgebra4 _ (aeval_div_pow_mem_adjoin_inv hx0 p1 m h1)
      have s2 : IsIntegral (Algebra.adjoin κ {x⁻¹}) (aeval x qCoeff / x ^ m * y) := by
        refine IsIntegral.of_pow two_pos ?_
        have hSquare7 : (aeval x qCoeff / x ^ m * y) ^ 2 = aeval x (qCoeff ^ 2 * G) / x ^ (2 * m) := by
          rw [mul_pow, div_pow, hy, ← pow_mul, mul_comm m 2, map_mul, map_pow]
          ring
        rw [hSquare7]
        exact isIntegral_of_mem_subalgebra4 _ (aeval_div_pow_mem_adjoin_inv hx0 _ _ (nat_degree_sq_mul_le qCoeff G (by rw [hDegThree]; exact h2')))
      have hSplit30 : (aeval x p1 + aeval x qCoeff * y) / x ^ m =
          aeval x p1 / x ^ m + aeval x qCoeff / x ^ m * y := by
        ring
      rw [hSplit30]
      exact s1.add s2
    · rw [e2]
      have b1 : (p2 ^ 2 * H).natDegree ≤ 2 * m := nat_degree_sq_mul_le p2 H h3
      have b2 : (hSecondProduct ^ 2 * (G * H)).natDegree ≤ 2 * m :=
        nat_degree_sq_mul_le hSecondProduct (G * H) (by
          intro hq
          have := h4 hq
          have := natDegree_mul_le (p := G) (q := H)
          omega)
      have s1 := isIntegral_of_mem_subalgebra4 _ (aeval_div_pow_mem_adjoin_inv hx0 _ _ b1)
      have s2 := isIntegral_of_mem_subalgebra4 _ (aeval_div_pow_mem_adjoin_inv hx0 _ _ b2)
      have hSumEstimate3 : IsIntegral (Algebra.adjoin κ {x⁻¹}) (aeval x (p2 * hSecondProduct * H) / x ^ (2 * m) * y) := by
        refine IsIntegral.of_pow two_pos ?_
        have hRelBound : (aeval x (p2 * hSecondProduct * H) / x ^ (2 * m) * y) ^ 2 =
            aeval x (p2 ^ 2 * H) / x ^ (2 * m) * (aeval x (hSecondProduct ^ 2 * (G * H)) / x ^ (2 * m)) := by
          simp only [map_mul, map_pow]
          rw [mul_pow, div_pow, hy]
          ring
        rw [hRelBound]
        exact s1.mul s2
      have hSix2 : (aeval x ((p2 ^ 2 + hSecondProduct ^ 2 * G) * H) + aeval x (2 * p2 * hSecondProduct * H) * y) /
          x ^ (2 * m) =
          aeval x (p2 ^ 2 * H) / x ^ (2 * m) + aeval x (hSecondProduct ^ 2 * (G * H)) / x ^ (2 * m) +
            algebraMap κ K 2 * (aeval x (p2 * hSecondProduct * H) / x ^ (2 * m) * y) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [hSix2]
      exact (s1.add s2).add ((isIntegral_of_mem_subalgebra4 _ (Subalgebra.algebraMap_mem _ _)).mul hSumEstimate3)

theorem mem_degree_lt_of_nat_degree_lt_of_ne_zero {p : κ[X]} {n : ℕ} (h : p ≠ 0 → p.natDegree < n) : p ∈ degreeLT κ n := by
  by_cases h0 : p = 0
  · rw [h0]; exact Submodule.zero_mem _
  · exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h0).mp (h h0))

theorem nat_degree_lt_of_mem_degree_lt {p : κ[X]} {n : ℕ} (h : p ∈ degreeLT κ n) (h0 : p ≠ 0) : p.natDegree < n :=
  (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp h)

theorem finrank_bounded_quadratic_expansions (d m : ℕ) (hm : d + 3 ≤ 2 * m)
    (hN2 : ∀ p q : κ[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0)
    (hrank : finrank K L = 2) (htop : K⟮w⟯ = ⊤) (S : Submodule κ L)
    (hS : ∀ f, f ∈ S ↔ ∃ p1 qCoeff p2 hSecondProduct : κ[X], p1.natDegree ≤ m ∧
      (qCoeff ≠ 0 → 2 * qCoeff.natDegree + 3 ≤ 2 * m) ∧ (p2 ≠ 0 → 2 * p2.natDegree + d ≤ 2 * m) ∧
      (hSecondProduct ≠ 0 → 2 * hSecondProduct.natDegree + 3 + d ≤ 2 * m) ∧
      f = algebraMap K L (aeval x p1 + aeval x qCoeff * y) +
        algebraMap K L (aeval x p2 + aeval x hSecondProduct * y) * w) :
    finrank κ S = 4 * m - d := by
  let ev : ∀ (b : L) (n : ℕ), degreeLT κ n →ₗ[κ] L := fun b n =>
    (LinearMap.mulRight κ b) ∘ₗ ((aeval (algebraMap K L x)).toLinearMap ∘ₗ (degreeLT κ n).subtype)
  let Ψ := (ev 1 (m + 1)).coprod ((ev (algebraMap K L y) (m - 1)).coprod
    ((ev w ((2 * m + 2 - d) / 2)).coprod (ev (algebraMap K L y * w) ((2 * m - 1 - d) / 2))))
  have hΨ : ∀ a, Ψ a = algebraMap K L (aeval x (a.1 : κ[X]) + aeval x (a.2.1 : κ[X]) * y) +
      algebraMap K L (aeval x (a.2.2.1 : κ[X]) + aeval x (a.2.2.2 : κ[X]) * y) * w := by
    intro a
    simp only [Ψ, ev, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, Submodule.coe_subtype, map_add, map_mul, aeval_algebraMap_apply]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [hΨ] at ha
    obtain ⟨h1, h2⟩ := coeffs_eq_zero_of_quadratic_relation hrank htop ha
    obtain ⟨a1, a2⟩ := hN2 _ _ h1
    obtain ⟨a3, hMulLeftLe⟩ := hN2 _ _ h2
    exact Prod.ext (Subtype.ext a1) (Prod.ext (Subtype.ext a2)
      (Prod.ext (Subtype.ext a3) (Subtype.ext hMulLeftLe)))
  have hrange : LinearMap.range Ψ = S := by
    ext f
    rw [LinearMap.mem_range, hS]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, hΨ a⟩
      · by_cases h0 : (a.1 : κ[X]) = 0
        · rw [h0, natDegree_zero]; omega
        · have := nat_degree_lt_of_mem_degree_lt a.1.2 h0; omega
      · have := nat_degree_lt_of_mem_degree_lt a.2.1.2 h0; omega
      · have := nat_degree_lt_of_mem_degree_lt a.2.2.1.2 h0; omega
      · have := nat_degree_lt_of_mem_degree_lt a.2.2.2.2 h0; omega
    · rintro ⟨p1, qCoeff, p2, hSecondProduct, h1, h2, h3, h4, rfl⟩
      refine ⟨(⟨p1, mem_degree_lt_of_nat_degree_lt_of_ne_zero fun _ => by omega⟩, ⟨qCoeff, mem_degree_lt_of_nat_degree_lt_of_ne_zero fun h0 => ?_⟩,
        ⟨p2, mem_degree_lt_of_nat_degree_lt_of_ne_zero fun h0 => ?_⟩, ⟨hSecondProduct, mem_degree_lt_of_nat_degree_lt_of_ne_zero fun h0 => ?_⟩), hΨ _⟩
      · have := h2 h0; omega
      · have := h3 h0; omega
      · have := h4 h0; omega
  have hfin : ∀ n, Module.Finite κ (degreeLT κ n) := fun n =>
    Module.Finite.equiv (degreeLTEquiv κ n).symm
  have hfr : ∀ n, finrank κ (degreeLT κ n) = n := fun n =>
    (degreeLTEquiv κ n).finrank_eq.trans (Module.finrank_fin_fun κ)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  simp only [Module.finrank_prod, hfr]
  omega

end PureRadical

end QuadraticTwistGenus

theorem quadratic_twist_genus_holds : QuadraticTwistGenusReduction := by
  intro B par κ K L _ _ _ _ _ _ _ G H x y hPerfect h2 hsep hDegThree hHNe13 hLimitAux2
  obtain ⟨hN1, hN2, hN⟩ := B.normal κ K G x y h2 (Separable.of_mul_left hsep) (by omega) hLimitAux2
  have hIntegralIff2 : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f ↔
      ∃ p q : κ[X], f = aeval x p + aeval x q * y := fun f => (hN f).2
  refine ⟨QuadraticTwistGenus.aeval_not_power_of_separable hLimitAux2.2.1 hN2 hIntegralIff2 hsep hDegThree hHNe13 h2, fun w g hRadical14 hgen => ?_⟩
  have hX' : algebraMap K L x ∉ (algebraMap κ L).range := by
    rintro ⟨c, hc⟩
    rw [IsScalarTower.algebraMap_apply κ K L] at hc
    apply hLimitAux2.1
    rw [← (algebraMap K L).injective hc]
    exact isAlgebraic_algebraMap c
  obtain ⟨hTranscendental12, hfd, hRealization⟩ := hgen.2 _ hX'
  have hdim : ∀ m, H.natDegree + 3 ≤ 2 * m →
      finrank κ (polePowerSpace κ (algebraMap K L x) m) = 4 * m - H.natDegree := fun m hm =>
    QuadraticTwistGenus.finrank_bounded_quadratic_expansions H.natDegree m hm hN2 hRadical14.2.2 hRadical14.2.1 _
      (fun f => QuadraticTwistGenus.mem_poleBoundedSpace_twist_iff B par h2 hsep hDegThree hLimitAux2 hRadical14 hTranscendental12 hfd m f)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hRealization
  set N := finrank κ⟮algebraMap K L x⟯ L
  have e1 := hM (M + H.natDegree + 3) (by omega)
  have e2 := hM (M + H.natDegree + 3 + 1) (by omega)
  rw [hdim _ (by omega)] at e1
  rw [hdim _ (by omega)] at e2
  have hSquare7 : (M + H.natDegree + 3 + 1) * N = (M + H.natDegree + 3) * N + N := by ring
  rw [hSquare7] at e2
  have hNFour2 : N = 4 := by
    generalize (M + H.natDegree + 3) * N = P at e1 e2
    omega
  rw [hNFour2] at e1
  omega

end ArithmeticCore.MilnorWood2.Algebra3
