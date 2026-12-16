/- Reading edition
Describes uniformizers of discrete valuation rings, proves the chain rule for derivations
of polynomial expressions, and shows that a derivation maps the uniformizer into O under
compatibility hypotheses.
-/

import Mathlib
set_option autoImplicit false

namespace UniformPoints2.DiscreteValuationDerivation
open MvPolynomial Set
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

theorem exists_uniformizer_factorization (O : ValuationSubring K) [IsDiscreteValuationRing O] : ∃ π : K, (π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π) ∧
    ∀ f ∈ O, f ≠ 0 → ∃ (e : ℕ) (w : K), O.valuation w = 1 ∧ f = w * π ^ e := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  have f : ∀ f ∈ O, f ≠ 0 → ∃ (e : ℕ) (w : K), O.valuation w = 1 ∧ f = w * π ^ e := fun f m n => by
    obtain ⟨e, w, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨f, m⟩ : O)) (fun q => n (congrArg Subtype.val q)) h
    exact ⟨e, w, O.valuation_unit w, congrArg Subtype.val q⟩
  have l : O.valuation π < 1 := (O.valuation_lt_one_iff π).1 h.not_isUnit
  refine ⟨π, ⟨fun q => h.ne_zero (Subtype.ext q), l, fun a c => ?_⟩, f⟩
  rcases eq_or_ne a 0 with rfl | n
  · rw [map_zero]
    exact zero_le
  obtain ⟨e, w, q, rfl⟩ := f a ((O.valuation_le_one_iff a).1 c.le) n
  rw [map_mul, q, one_mul, map_pow] at c ⊢
  exact pow_le_of_le_one zero_le l.le fun z => by simp [z] at c

theorem derivation_uniformizer_mem [CharZero k] {O : ValuationSubring K} {π : K} (hPiNe15 : π ≠ 0) (hValLtOne21 : O.valuation π < 1) (fac : ∀ f ∈ O, f ≠ 0 → ∃ (e : ℕ) (w : K), O.valuation w = 1 ∧ f = w * π ^ e)
    {A : Subalgebra k K} (hSubO2 : ∀ a ∈ A, a ∈ O) (fr : ∃ a ∈ A, ∃ b ∈ A, π = a / b) (δ : Derivation k K K) (dA : ∀ a ∈ A, δ a ∈ A)
    (h : ∀ a ∈ O, ∃ b ∈ O, δ a - δ π * b ∈ O) : δ π ∈ O := by
  by_contra n
  have c1 : 1 < O.valuation (δ π) := not_le.1 fun q => n ((O.valuation_le_one_iff _).1 q)
  have c0 := one_pos.trans c1
  have p0 : 0 < O.valuation π := (Valuation.pos_iff _).2 hPiNe15
  have hValLe : ∀ a ∈ O, O.valuation (δ a) ≤ O.valuation (δ π) := fun a m => by
    obtain ⟨b, hMeasB, q⟩ := h a m
    rw [← sub_add_cancel (δ a) (δ π * b)]
    refine O.valuation.map_add_le (((O.valuation_le_one_iff _).2 q).trans c1.le) ?_
    rw [map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hMeasB)
  have hNatVal : ∀ e : ℕ, O.valuation ((e + 1 : ℕ) : K) = 1 := fun e => by
    have q : ((e + 1 : ℕ) : K) * algebraMap k K ((e + 1 : ℕ) : k)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap k K), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 e.succ_ne_zero), map_one]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ?_
    rw [← map_one O.valuation, ← q, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hSubO2 _ (A.algebraMap_mem _)))
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * O.valuation (δ π) = O.valuation π := ⟨_, div_mul_cancel₀ _ c0.ne'⟩
  have hGammaPos : 0 < γ := zero_lt_iff.2 (left_ne_zero_of_mul (hγ.trans_ne p0.ne'))
  have hGammaLt : γ < O.valuation π := hγ ▸ lt_mul_of_one_lt_right hGammaPos c1
  have key : ∀ (e : ℕ) (w : K), O.valuation w = 1 → w * π ^ e ∈ A → ∃ n, O.valuation (w * π ^ e) = γ ^ n := fun e => Nat.strong_induction_on e fun e ih w q m => by
    rcases e with _ | e
    · exact ⟨0, by rw [pow_zero, pow_zero, mul_one, q]⟩
    have a : O.valuation (w * (((e + 1 : ℕ) : K) * (π ^ e * δ π))) = O.valuation π ^ e * O.valuation (δ π) := by simp only [map_mul, q, hNatVal, one_mul, map_pow]
    have b : O.valuation (δ (w * π ^ (e + 1))) = O.valuation π ^ e * O.valuation (δ π) := by
      rw [δ.leibniz, δ.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, O.valuation.map_add_eq_of_lt_left, a]
      rw [a, map_mul, map_pow]
      exact (mul_le_mul_right (hValLe w ((O.valuation_le_one_iff _).1 q.le)) _).trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ p0 hValLtOne21 e.lt_succ_self) c0)
    obtain ⟨e', w', q', r⟩ := fac _ (hSubO2 _ (dA _ m)) ((Valuation.ne_zero_iff _).1 (b.trans_ne (mul_pos (pow_pos p0 e) c0).ne'))
    have l : e' < e + 1 := by
      rw [r, map_mul, q', one_mul, map_pow] at b
      exact Nat.lt_succ_of_le ((pow_le_pow_iff_right_of_lt_one₀ p0 hValLtOne21).1 ((le_mul_of_one_le_right' c1.le).trans b.ge))
    obtain ⟨n, s⟩ := ih e' l w' q' (r ▸ dA _ m)
    exact ⟨n + 1, by rw [pow_succ γ, ← s, ← r, b, map_mul, q, one_mul, map_pow, pow_succ, mul_assoc, mul_comm _ γ, hγ]⟩
  obtain ⟨a, haMem23, b, hMeasB, q⟩ := fr
  obtain ⟨a0, hDenNe⟩ := div_ne_zero_iff.1 (q.symm.trans_ne hPiNe15)
  obtain ⟨e, w, r, rfl⟩ := fac a (hSubO2 a haMem23) a0
  obtain ⟨e', w', r', rfl⟩ := fac b (hSubO2 b hMeasB) hDenNe
  obtain ⟨n, s⟩ := key e w r haMem23
  obtain ⟨n', s'⟩ := key e' w' r' hMeasB
  have t := congrArg O.valuation ((eq_div_iff hDenNe).1 q)
  rw [s, map_mul, s'] at t
  have g1 := hGammaLt.trans hValLtOne21
  have t1 : n' < n := (pow_lt_pow_iff_right_of_lt_one₀ hGammaPos g1).1 (t ▸ mul_lt_of_lt_one_left (pow_pos hGammaPos n') hValLtOne21)
  have t2 : n < n' + 1 := (pow_lt_pow_iff_right_of_lt_one₀ hGammaPos g1).1 (by rw [← t, pow_succ']; exact mul_lt_mul_of_pos_right hGammaLt (pow_pos hGammaPos n'))
  omega

variable [Fintype ι]
theorem chain_of_normal (δ : Derivation k K K) (ξ : ι → K) (F : MvPolynomial ι k) : δ (aeval ξ F) = ∑ l, aeval ξ (pderiv l F) * δ (ξ l) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp => simp [hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, Pi.single_apply, apply_ite (aeval ξ)]

theorem mul_derivation_mem_adjoin (D : Derivation k K K) {ξ : ι → K} {T : Set ι} {Δ : K} (m : Δ ∈ Algebra.adjoin k (range ξ)) (hT : ∀ l ∈ T, D (ξ l) ∈ Algebra.adjoin k (range ξ))
    (h : ∀ i ∉ T, ∃ F : MvPolynomial ι k, aeval ξ F = 0 ∧ aeval ξ (pderiv i F) = Δ ∧ ∀ l ∉ T, l ≠ i → aeval ξ (pderiv l F) = 0) :
    ∀ a ∈ Algebra.adjoin k (range ξ), Δ * D a ∈ Algebra.adjoin k (range ξ) := by
  classical
  have am : ∀ P : MvPolynomial ι k, aeval ξ P ∈ Algebra.adjoin k (range ξ) := fun P => (Algebra.adjoin_range_eq_range_aeval k ξ).ge ⟨P, rfl⟩
  intro a haMem23
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k ξ).le haMem23
  show Δ * D (aeval ξ P) ∈ _
  rw [chain_of_normal, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  refine mul_mem (am _) ?_
  by_cases c : i ∈ T
  · exact mul_mem m (hT i c)
  obtain ⟨F, a, b, d⟩ := h i c
  have q := chain_of_normal D ξ F
  rw [a, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), b] at q
  rw [eq_neg_of_add_eq_zero_left q.symm]
  refine neg_mem (sum_mem fun l n => ?_)
  by_cases c' : l ∈ T
  · exact mul_mem (am _) (hT l c')
  · rw [d l c' (Finset.ne_of_mem_erase n), zero_mul]
    exact zero_mem _

end UniformPoints2.DiscreteValuationDerivation
