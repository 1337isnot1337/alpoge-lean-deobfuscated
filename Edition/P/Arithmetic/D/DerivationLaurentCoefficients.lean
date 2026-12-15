/- Reading edition
Derives the coefficient formula for a derivation applied to a function in terms of Laurent
expansions at a place, using the power rule for derivations and the vanishing-coefficient
criterion for order bounds.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem derivation_zpow (D : Derivation ℤ F F) {z : F} (hz : z ≠ 0) (m : ℤ) :
    D (z ^ m) = (m : F) * z ^ (m - 1) * D z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  · rw [zpow_neg, zpow_natCast, D.leibniz_inv, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases n with _ | n
    · simp
    · have he : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private theorem laurent_coeff_zero2 (hU : laurentCoeffsOfExpansion) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (i : ℤ) :
    P.laurentCoeff z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (Or.inl rfl) le_rfl (by simp)).1 i
    (by omega)

private theorem expansionCoeff_eq_embedding_coeff (hO : laurentLeadingCoeff) (hU : laurentCoeffsOfExpansion) (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f) (f : F)
    (i : ℤ) : P.laurentCoeff z i f = (φ f).coeff i := by
  have hSupportPWO : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    by_cases hf : f = 0
    · subst hf
      simp [laurent_coeff_zero2 hU P hz]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.order3 f, fun j hj => ?_⟩)
      by_contra hlt
      exact hj ((hO k F P z f hz hf).1 j (by omega))
  simp [hφ, Place5.laurentExpansion, hSupportPWO]

private theorem orderGe_iff_coeffs_vanish2 (hO : laurentLeadingCoeff) (hU : laurentCoeffsOfExpansion) (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) (n : ℤ) (f : F) : P.OrderAtLeast3 n f ↔ ∀ i < n, P.laurentCoeff z i f = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ i _ => laurent_coeff_zero2 hU P hz i, fun _ => Or.inl rfl⟩
  constructor
  · rintro (h | h) i hi
    · exact absurd h hf
    · exact (hO k F P z f hz hf).1 i (by omega)
  · intro h
    refine Or.inr (not_lt.mp fun hlt => (hO k F P z f hz hf).2 (h _ hlt))

private theorem order_at_least_mul2 (hM : OrderMul) (P : Place5 k F) {n m : ℤ} {x y : F} (hx : P.OrderAtLeast3 n x)
    (hy : P.OrderAtLeast3 m y) : P.OrderAtLeast3 (n + m) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [hM k F P x y hx0 hy0]; omega)

omit [IsCurveFunctionField k F] in
private theorem order_at_least_of_le (P : Place5 k F) {n m : ℤ} {x : F} (h : P.OrderAtLeast3 m x) (hnm : n ≤ m) :
    P.OrderAtLeast3 n x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem derivation_expansion_step : DerivationExpansionStep := by
  intro hB hO hU hH _ _ hM hA _ hR _ k F _ _ _ _ P z a b hz hab
  obtain ⟨φ, hφ, hPhiSpec⟩ := hH k F P z hz
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hPhiSpec
    exact HahnSeries.single_ne_zero one_ne_zero hPhiSpec.symm
  have hc : ∀ f i, P.laurentCoeff z i f = (φ f).coeff i := expansionCoeff_eq_embedding_coeff hO hU P hz φ hφ
  have hPhiZpow : ∀ m : ℤ, φ (z ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, hPhiSpec, ← RatFunc.single_zpow]
  have hφc : ∀ (r : k) (x : F) (j : ℤ),
      (φ (algebraMap k F r * x)).coeff j = r * (φ x).coeff j := fun r x j => by
    rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
  have hZPowVal : ∀ m : ℤ, P.OrderAtLeast3 m (z ^ m) := fun m => by
    rw [orderGe_iff_coeffs_vanish2 hO hU P hz]
    intro i hi
    rw [hc, hPhiZpow, HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨c, hcb⟩ := hB k F P a b hab
  have hDerivTail : ∀ f, P.OrderAtLeast3 0 f → P.OrderAtLeast3 (-max c 0) (a f) := fun f hf =>
    order_at_least_of_le P (hcb f hf) (by omega)
  have hDerivZTail : P.OrderAtLeast3 (-max c 0) (a z) := hDerivTail z (Or.inr (by omega))
  have key : ∀ (f : F) (i : ℤ), P.laurentCoeff z i (a f) = b (P.laurentCoeff z i f) +
      ∑ j ∈ Finset.Icc (P.order3 (a z)) (i + 1 - P.order3 f),
        P.laurentCoeff z j (a z) * ((i - j + 1 : ℤ) : k) * P.laurentCoeff z (i - j + 1) f := by
    intro f i
    by_cases hf : f = 0
    · subst hf
      simp only [map_zero, laurent_coeff_zero2 hU P hz, mul_zero, Finset.sum_const_zero, add_zero]
    set L := P.order3 (a z) with hL
    set M := P.order3 f with hMDef
    obtain ⟨N, hN⟩ : ∃ N : ℕ, |i| + |L| + max c 0 + |M| + 2 ≤ N :=
      ⟨(|i| + |L| + max c 0 + |M| + 2).toNat, Int.self_le_toNat _⟩
    have := le_abs_self i; have := neg_abs_le i; have := le_abs_self L; have := neg_abs_le L
    have := le_abs_self M; have := neg_abs_le M; have := le_max_right c 0
    set T := ∑ m ∈ Finset.Ico M (N : ℤ), algebraMap k F (P.laurentCoeff z m f) * z ^ m with hT
    have hTruncCoeff : ∀ i', (φ T).coeff i' = if i' ∈ Finset.Ico M (N : ℤ) then P.laurentCoeff z i' f else 0 := by
      intro i'
      rw [hT, map_sum, HahnSeries.coeff_sum]
      simp_rw [hφc, hPhiZpow, HahnSeries.coeff_single, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hRemTail : P.OrderAtLeast3 N (f - T) := by
      rw [orderGe_iff_coeffs_vanish2 hO hU P hz]
      intro i' hi'
      rw [hc, map_sub, HahnSeries.coeff_sub, hTruncCoeff, ← hc]
      split_ifs with hm
      · ring
      · rw [Finset.mem_Ico] at hm
        rw [(hO k F P z f hz hf).1 i' (by omega), sub_zero]
    set g := (f - T) * z ^ (-(N : ℤ)) with hg
    have hg0 : P.OrderAtLeast3 0 g := by
      have h := order_at_least_mul2 hM P hRemTail (hZPowVal (-(N : ℤ)))
      rwa [add_neg_cancel] at h
    have hRemFactor : f - T = z ^ (N : ℤ) * g := by
      rw [hg, mul_comm, mul_assoc, ← zpow_add₀ hZNeZero]
      simp
    have hDerivRemTail : P.OrderAtLeast3 (N - 1 - max c 0) (a (f - T)) := by
      rw [hRemFactor, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_zpow a hZNeZero]
      refine hA k F P _ _ _ (order_at_least_of_le P (order_at_least_mul2 hM P (hZPowVal N) (hDerivTail g hg0)) (by omega)) ?_
      have hNF : P.OrderAtLeast3 0 ((N : ℤ) : F) := (hR k F P _).1 (intCast_mem _ _)
      have h3 := order_at_least_mul2 hM P (order_at_least_mul2 hM P (order_at_least_mul2 hM P hg0 hNF) (hZPowVal ((N : ℤ) - 1))) hDerivZTail
      exact order_at_least_of_le P (by simpa only [mul_assoc] using h3) (by omega)
    have hCoeffZero : (φ (a (f - T))).coeff i = 0 := by
      rw [← hc]
      exact (orderGe_iff_coeffs_vanish2 hO hU P hz _ _).1 hDerivRemTail i (by omega)
    have hTermCoeff : ∀ m : ℤ, (φ (a (algebraMap k F (P.laurentCoeff z m f) * z ^ m))).coeff i =
        P.laurentCoeff z m f * (m : k) * P.laurentCoeff z (i - m + 1) (a z) +
          (if i = m then b (P.laurentCoeff z m f) else 0) := by
      intro m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_zpow a hZNeZero, hab,
        ← map_intCast (algebraMap k F) m]
      rw [show algebraMap k F (P.laurentCoeff z m f) * (algebraMap k F (m : k) * z ^ (m - 1) * a z) =
          algebraMap k F (P.laurentCoeff z m f * m) * (z ^ (m - 1) * a z) by rw [map_mul]; ring,
        mul_comm (z ^ m), map_add, HahnSeries.coeff_add, hφc, hφc, map_mul, hPhiZpow, hPhiZpow,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, one_mul,
        show i - (m - 1) = i - m + 1 by ring, ← hc, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hsplit : a f = a T + a (f - T) := by rw [← map_add, add_sub_cancel]
    rw [hc, hsplit, map_add, HahnSeries.coeff_add, hCoeffZero, add_zero, hT, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp_rw [hTermCoeff]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, add_comm]
    congr 1
    · split_ifs with hMapAux4
      · rfl
      · rw [Finset.mem_Ico] at hMapAux4
        rw [(hO k F P z f hz hf).1 i (by omega), map_zero]
    · symm
      rw [Finset.sum_nbij' (fun j => i - j + 1) (fun m => i - m + 1)
        (t := Finset.Icc M (i + 1 - L)) (g := fun m => P.laurentCoeff z m f * (m : k) *
          P.laurentCoeff z (i - m + 1) (a z))]
      · refine Finset.sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          omega
        · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hm hn
          rw [(orderGe_iff_coeffs_vanish2 hO hU P hz L (a z)).1 (Or.inr le_rfl) _ (by omega), mul_zero]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j _
        ring
      · intro m _
        ring
      · intro j _
        simp only [show i - (i - j + 1) + 1 = j by ring]
        ring
  refine ⟨⟨fun h => h z ((hR k F P z).2 (Or.inr (by omega))), fun hTailCond f hf => ?_⟩, key⟩
  have hfMem := (hR k F P f).1 hf
  have ha0 := (hR k F P (a z)).1 hTailCond
  rw [hR, orderGe_iff_coeffs_vanish2 hO hU P hz]
  intro i hi
  rw [key, (orderGe_iff_coeffs_vanish2 hO hU P hz 0 f).1 hfMem i hi, map_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [(orderGe_iff_coeffs_vanish2 hO hU P hz 0 _).1 ha0 j hj]
    ring
  by_cases hij : i - j + 1 = 0
  · rw [hij]
    simp
  · rw [(orderGe_iff_coeffs_vanish2 hO hU P hz 0 f).1 hfMem (i - j + 1) (by omega)]
    ring

end ArithmeticCore.ValuedFunctionFields
