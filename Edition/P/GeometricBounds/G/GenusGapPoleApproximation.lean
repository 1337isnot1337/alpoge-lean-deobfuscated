/- Reading edition
Shows that every pole order at least twice the genus occurs, derives a Laurent series
approximation bound and identifies genus zero algebras as singly generated.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ}

theorem HasGapCount.exists_monicPole_of_two_mul_le (h : HasGapCount A γ) {j : ℕ} (hj : 2 * γ ≤ j) : ∃ y ∈ A, IsMonicPole j y := by
  by_contra hNonzero
  set G := {i : ℕ | ∀ y ∈ A, y.order ≠ -i}
  have hsub : (Finset.range (j + 1) : Set ℕ) ⊆ G ∪ (fun i => j - i) '' G := fun i hi => by
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    by_contra hmem
    rw [mem_union, not_or] at hmem
    obtain ⟨y, hy, hy'⟩ := not_not.1 (mt no_order_iff_no_monic_pole.2 hmem.1)
    obtain ⟨z, hz, hz'⟩ := not_not.1 (mt (no_order_iff_no_monic_pole (j := j - i)).2 fun e => hmem.2 ⟨j - i, e, Nat.sub_sub_self hi'⟩)
    exact hNonzero ⟨y * z, mul_mem hy hz, Nat.add_sub_cancel' hi' ▸ hy'.mul hz'⟩
  have hle := (encard_le_encard hsub).trans ((encard_union_le _ _).trans (add_le_add le_rfl (encard_image_le _ _)))
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range, h.2, ← Nat.cast_add, Nat.cast_le] at hle
  omega

private theorem approx_of_eventual_monic_poles {m : ℕ} (h : ∀ j ≥ m, ∃ y ∈ A, IsMonicPole j y) (y : ℂ⸨X⸩) :
    ∃ y' ∈ A, PoleOrderLe (m - 1) (y - y') := by
  obtain ⟨n, hn⟩ := exists_nat2 y
  replace hn : PoleOrderLe ((m + (n + 1) : ℕ) - 1) y := hn.mono (by omega)
  generalize n + 1 = l at hn
  induction l generalizing y with
  | zero => exact ⟨0, zero_mem _, by simpa using hn⟩
  | succ l ih =>
    obtain ⟨z, hz, hz'⟩ := h (m + l) (by omega)
    obtain ⟨w, hw, hw'⟩ := ih _ (hz'.reduce_leading_term (hn.mono (by omega)))
    exact ⟨_, add_mem (smul_mem4 _ hz) hw, sub_sub y _ w ▸ hw'⟩

theorem HasGapCount.exists_approx_pole_le_twice_genus_sub_one (h : HasGapCount A γ) (y : ℂ⸨X⸩) : ∃ y' ∈ A, PoleOrderLe (2 * γ - 1) (y - y') := by
  exact_mod_cast approx_of_eventual_monic_poles (fun _ => h.exists_monicPole_of_two_mul_le) y

theorem HasGapCount.eq_adjoin_of_zero_gaps (h : HasGapCount A 0) : ∃ T, IsMonicPole 1 T ∧ A = Algebra.adjoin ℂ {T} := by
  obtain ⟨T, hT, hT'⟩ := h.exists_monicPole_of_two_mul_le (j := 1) (by omega)
  have hle : Algebra.adjoin ℂ {T} ≤ A := Algebra.adjoin_le (singleton_subset_iff.2 hT)
  refine ⟨T, hT', le_antisymm (fun y hy => ?_) hle⟩
  obtain ⟨z, hz, hz'⟩ := approx_of_eventual_monic_poles (A := Algebra.adjoin ℂ {T}) (m := 0)
    (fun j _ => ⟨T ^ j, pow_mem (Algebra.self_mem_adjoin_singleton ℂ T) j, by simpa using hT'.pow j⟩) y
  rwa [sub_eq_zero.1 (h.projector_eq_zero_of_radius_lt (sub_mem hy (hle hz)) (by simpa using hz'))]

end ArithmeticCore.MilnorWood2.LaurentBasics
