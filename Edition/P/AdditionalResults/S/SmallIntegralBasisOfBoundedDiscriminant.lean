/- Reading edition
Proves that number fields of bounded degree and discriminant admit an integral basis of
the ring of integers whose elements all satisfy a computable size bound.
-/

import P.AdditionalResults.S.SizeBoundsVersusNumberFieldHeights
import P.AdditionalResults.C.CosetWalkWordDecomposition
import P.AdditionalResults.C.CoordinateAndNormHeightBounds

namespace Computable2

open NumberField Module

theorem exists_small_integral_basis2 : ∃ Φ, IsGrowthFunction2 Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    (discr F).natAbs ≤ n → ∃ b : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F), ∀ i, IsBoundedAlgebraic2 (Φ n) (b i : F) := by
  obtain ⟨G, cG, hG⟩ := exists_small_integral_generator_of_discr_le
  obtain ⟨R, hRSpec, hR⟩ := exists_bound_field_ops
  obtain ⟨E, hFlipTheta, hE⟩ := exists_bound_of_bounded_embeddings
  obtain ⟨P, -, hP⟩ := exists_basis_coord_bound
  have hCGFst := cG.1
  have hFstAux := hRSpec.1
  have hFlipFst := hFlipTheta.1
  obtain ⟨Φ, c, h⟩ := exists_growth_bound2 (Φ := fun n => E (n + n * (R (G n + n) + 1))) (by fun_prop)
  refine ⟨Φ, c, fun F _ _ n d e => ?_⟩
  obtain ⟨a, i, g, s⟩ := hG F n d e
  obtain ⟨v, hvPow⟩ : ∃ v : Basis (Fin (finrank ℚ F)) ℚ F, ∀ j, v j = a ^ j.1 := by
    let B := PowerBasis.ofAdjoinEqTop (i.tower_top (A := ℚ)) (by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl)
    exact ⟨B.basis.reindex (finCongr B.finrank.symm), fun j => by
      rw [Basis.reindex_apply, B.basis_eq_pow]; rfl⟩
  have hvBound : ∀ j, IsBoundedAlgebraic2 (R (G n + n)) (v j) := fun j => hvPow j ▸
    (hR F _ a a (s.mono le_self_add) (s.mono le_self_add)).2.2.2.2 j (by omega)
  have hvIntegral : ∀ j, IsIntegral ℤ (v j) := fun j => hvPow j ▸ i.pow _
  have n1 : 1 ≤ n := finrank_pos.trans_le d
  have l := h n n le_rfl
  generalize R (G n + n) = N at hvBound l
  have key : ∀ q : Fin (finrank ℚ F) → ℚ, (∀ j, |q j| ≤ 1) → IsIntegral ℤ (∑ j, q j • v j) →
      IsBoundedAlgebraic2 (E (n + n * (N + 1))) (∑ j, q j • v j) := fun q l k =>
    hE F _ 1 _ (by omega) one_ne_zero (by omega) (by simpa using k) fun σ => by
      rw [map_sum]
      refine (norm_sum_le_of_le _ (n := fun _ => (N + 1 : ℝ)) fun j _ => ?_).trans ?_
      · rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast l j)).trans ((hvBound j).norm_bounds σ).1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast (Nat.mul_le_mul_right _ d).trans le_add_self
  obtain ⟨D, hDNe, hD⟩ : ∃ D : ℕ, D ≠ 0 ∧ ∀ x : F, IsIntegral ℤ x → ∀ j, ∃ z : ℤ, v.repr x j = z / D := by
    refine ⟨(P (n + N + E (n + n * (N + 1)))).factorial, Nat.factorial_ne_zero _, fun x k j => ?_⟩
    have := hP F (n + N + E (n + n * (N + 1))) _ v _ (by omega) (fun j => (hvBound j).mono (by omega))
      ((key (fun j => Int.fract (v.repr x j)) (fun j => by
        rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le) (by
        simp only [Int.fract, sub_smul, Finset.sum_sub_distrib, v.sum_repr, Int.cast_smul_eq_zsmul]
        exact k.sub (.sum _ fun j _ => (hvIntegral j).smul _))).mono le_add_self) j
    rw [v.repr_sum_self] at this
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Rat.den_pos _) this.1
    refine ⟨⌊v.repr x j⌋ * (P (n + N + E (n + n * (N + 1)))).factorial + (Int.fract (v.repr x j)).num * r, ?_⟩
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), hr]
    push_cast
    rw [← Rat.mul_den_eq_num, Int.fract]
    ring
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hDNe
  let ψ : (Fin (finrank ℚ F) → ℤ) →ₗ[ℤ] F := Fintype.linearCombination ℤ fun j => (D : ℚ)⁻¹ • v j
  have hψ : ∀ y, ψ y = ∑ j, ((y j : ℚ) / D) • v j := fun y => by
    simp only [ψ, Fintype.linearCombination_apply, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨b, lb, sp⟩ := exists_bounded_spanning_family _ D hDNe ((integralClosure ℤ F).toSubmodule.comap ψ) fun j => by
    change IsIntegral ℤ (ψ _)
    rw [Fintype.linearCombination_apply_single, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      mul_inv_cancel₀ D1, one_smul]
    exact hvIntegral j
  have m : ∀ j, IsIntegral ℤ (ψ (b j)) := fun j => sp.le (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨w, hw⟩ : ∃ w : _ → 𝓞 F, ∀ j, algebraMap (𝓞 F) F (w j) = ψ (b j) := ⟨fun j => ⟨_, m j⟩, fun _ => rfl⟩
  refine ⟨basisOfTopLeSpanOfCardEqFinrank w (fun x _ => ?_)
    (by rw [Fintype.card_fin, RingOfIntegers.rank]), fun j => ?_⟩
  · choose y hy using hD x x.isIntegral_coe
    have q : ψ y = x := by simp only [hψ, ← hy, v.sum_repr]
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (sp.ge (show IsIntegral ℤ (ψ y) from q ▸ x.isIntegral_coe))
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨t, RingOfIntegers.coe_injective ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ q
    rw [← ht, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, map_zsmul, hw]
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    change IsBoundedAlgebraic2 _ (algebraMap (𝓞 F) F (w j))
    rw [hw, hψ]
    refine (key _ (fun k => ?_) (hψ _ ▸ m j)).mono ?_
    · rw [abs_div, Nat.abs_cast, div_le_one (by positivity), ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast lb j k
    · exact l

end Computable2
