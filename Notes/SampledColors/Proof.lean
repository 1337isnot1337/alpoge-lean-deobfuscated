import P.Auxiliary.P.PolynomialDiagonalCoefficientExtraction

open Finset Polynomial AuxiliaryTheory AuxiliaryTheory.TensorDegeneration

namespace SampledColors

-- Project 11, P.M36926:61–73 (w572821). Interpolate only terms visible at i.
theorem visibleMoments {N τ : ℕ} (k a b m i : ℕ) (Q : ℚ[X])
    (visible : ∀ w, a + b + m * w = i → τ + w < N) :
    (∑ ρ : Fin N, C ((lagrangeBasis ρ).coeff k) * X ^ a *
      (C (rationalNode ρ ^ τ) * X ^ b * Q.comp (C (rationalNode ρ) * X ^ m))).coeff i =
    ∑ w ∈ range (Q.natDegree + 1),
      (if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0).coeff i := by
  simp only [comp_eq_sum_left, sum_over_range Q (f := fun e a => C a * _ ^ e) (by simp), mul_sum]
  rw [sum_comm, finsetSum_coeff]
  refine sum_congr rfl fun w _ => ?_
  have factor :
      (∑ ρ : Fin N, C ((lagrangeBasis ρ).coeff k) * X ^ a *
        (C (rationalNode ρ ^ τ) * X ^ b * (C (Q.coeff w) * (C (rationalNode ρ) * X ^ m) ^ w))) =
      C (∑ ρ : Fin N, (lagrangeBasis ρ).coeff k * rationalNode ρ ^ (τ + w)) *
        (C (Q.coeff w) * X ^ (a + b + m * w)) := by
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [map_mul, map_pow, mul_pow, pow_add, ← pow_mul]
    ring
  rw [factor]
  by_cases hit : a + b + m * w = i
  · rw [sum_basis_coeff_mul_node_pow (visible w hit)]
    split_ifs <;> simp
  · rw [coeff_C_mul]
    split_ifs <;> simp [Ne.symm hit]

-- The excess over the target degree is (h-τ)² + 2(M-τ)(τ+w-h-D).
theorem visibleBelow {M D τ h w : ℕ} (hτ : τ < M) (hh : h < M)
    (hi : (M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w ≤
      2 * M * D + M ^ 2) : τ + w ≤ h + D := by
  by_contra! large
  have hi' := Int.ofNat_le.mpr hi
  push_cast [Nat.cast_sub hτ.le, Nat.cast_sub hh.le] at hi'
  nlinarith [sq_nonneg ((h : ℤ) - τ),
    mul_pos (show 0 < (M : ℤ) - τ by omega) (show 0 < (τ : ℤ) + w - h - D by omega)]

-- Project 11, P.M36926:75–97 (w963588). No degree hypothesis on Q is needed.
theorem filterAt {N M D τ h : ℕ} (hτ : τ < M) (hh : h < M) (Q : ℚ[X])
    (hN : h + D < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((lagrangeBasis ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
      (C (rationalNode ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
        Q.comp (C (rationalNode ρ) * X ^ (2 * (M - τ))))).coeff i =
    if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [visibleMoments _ _ _ _ _ Q fun w hw =>
    (visibleBelow hτ hh (w := w) (hw.trans_le hi)).trans_lt hN]
  by_cases e : τ = h
  · subst e
    have hE := quadratic_exponent_eq hτ.le hτ.le (rfl : τ + D = τ + D)
    rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
    rw [sum_eq_single D, ite_eq_left rfl, ite_eq_left rfl, hE, coeff_C_mul_X_pow]
    · intro w _ hw
      rw [ite_eq_right (by omega), coeff_zero]
    · intro hD
      rw [ite_eq_left rfl, coeff_eq_zero_of_natDegree_lt (p := Q) (by simpa using hD)]
      simp
  · rw [ite_eq_right e, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hE := quadratic_exponent_eq hτ.le hh.le hw
      have hpos : 0 < ((h : ℤ) - τ) ^ 2 := sq_pos_of_ne_zero (by omega)
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · exact coeff_zero _

-- With fewer nodes the coefficient read at q vanishes for every basis polynomial.
theorem missingMoment {k N : ℕ} (hk : N ≤ k) (ρ : Fin N) :
    (lagrangeBasis ρ).coeff k = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [lagrangeBasis, Lagrange.natDegree_basis node_injective.injOn (mem_univ _),
    card_univ, Fintype.card_fin]
  have := ρ.isLt
  omega

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V]

-- Project 11, P.M52881:72–92 (w061046). Keep the same local weights.
theorem indicator {M N : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S)
    (c : ∀ v, X v → Fin M) (x : ∀ v, X v × Fin M)
    (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1)
    {D : ℕ} (hD : D = (S.erase s₀).card * M) (hN : S.card * M ≤ N)
    {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, ∏ v ∈ insert q S, degenerationFactor N D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  rw [← card_erase_add_one hs, add_mul, one_mul, ← hD] at hN
  have enough : (x q).2.val + D < N := by have := (x q).2.isLt; omega
  simp only [prod_weights_of_constant_label _ D hq hs c x fun s h => hc s h s₀ hs]
  rw [filterAt (c s₀ (x s₀).1).isLt (x q).2.isLt _ enough hi]
  subst hD
  have hτ : (c s₀ (x s₀).1 : ℕ) = (x q).2 ↔ ∀ u ∈ S, c u (x u).1 = (x q).2 :=
    ⟨fun h u hu => (hc u hu s₀ hs).trans (Fin.ext h), fun h => congrArg Fin.val (h s₀ hs)⟩
  simp only [coeff_prod_selector_eq_indicator hs fun s => (x s).2, ite_and, hτ]
  split_ifs <;> rfl

-- Project 11, P.M86327:41–57 (w426217, w553637).
def copiedColor {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2
  then T fun v => (z v).1 else 0

variable [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem copyWith (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M)
    (N : ℕ) [NeZero N] (hN : S.card * M ≤ N) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin N → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        DegeneratesWith A e (copiedColor S q c T)
          (tensor2 T (diagonalIndicator (A := Fin N) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  let D := (S.erase s₀).card * M
  refine ⟨extendedLocalWeight (insert q S) (degenerationFactor N D q s₀ c),
    2 * M * D + M ^ 2, fun v hv a b => ite_eq_right hv, fun T hT x i hi => ?_⟩
  rw [sum_extendedWeight_tensor_diagonal (mem_insert_self q S), coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [copiedColor, h0]
  · rw [indicator hq hs c x (hT _ h0) rfl hN hi]
    simp only [D, copiedColor, ite_mul, one_mul, zero_mul]

end SampledColors
