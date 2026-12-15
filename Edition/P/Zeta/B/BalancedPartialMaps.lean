/- Reading edition
Characterises natural division by interval membership, constructs partial maps onto a
finite type with equal fiber sizes, and rewrites sums along such maps as fiber size times
sums over targets.
-/

module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open Finset

theorem nat_div_eq_iff {i q j : ℕ} (hq : 0 < q) :
    i / q = j ↔ q * j ≤ i ∧ i < q * j + q := by
  constructor
  · rintro rfl
    refine ⟨Nat.mul_div_le i q, ?_⟩
    have h := Nat.lt_mul_div_succ i hq
    rw [mul_add, mul_one] at h
    exact h
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hq).2
        (by rw [Nat.add_mul, one_mul, mul_comm]; exact h2))
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [mul_comm]; exact h1)

theorem exists_balanced_partial_map (α K : Type*) [Fintype α] [Fintype K] [DecidableEq K]
    (hK : 0 < Fintype.card K) : ∃ ρ : α → Option K, ∀ t : K,
      (univ.filter fun y => ρ y = some t).card = Fintype.card α / Fintype.card K := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card α / Fintype.card K = q := ⟨_, rfl⟩
  rw [hq]
  have hBlockSizeLeCard : q * Fintype.card K ≤ Fintype.card α := hq ▸ Nat.div_mul_le_self _ _
  have hpos : ∀ i : ℕ, i < q * Fintype.card K → 0 < q := fun i hi =>
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hi; exact Nat.not_lt_zero _ hi
  have hDivLtCard : ∀ i : ℕ, i < q * Fintype.card K → i / q < Fintype.card K := fun i hi =>
    (Nat.div_lt_iff_lt_mul (hpos i hi)).2 (by rwa [mul_comm] at hi)
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let ρ : α → Option K := fun y =>
    if h : (e y).val < q * Fintype.card K then some (f.symm ⟨(e y).val / q, hDivLtCard _ h⟩) else none
  refine ⟨ρ, fun t => ?_⟩
  have hBlockEndLe : q * (f t).val + q ≤ q * Fintype.card K := by
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (f t).isLt)
    rwa [Nat.mul_succ] at h
  have hsub : q * (f t).val + q ≤ Fintype.card α := hBlockEndLe.trans hBlockSizeLeCard
  have key : ∀ y, ρ y = some t ↔ (e y).val ∈ Ico (q * (f t).val) (q * (f t).val + q) := by
    intro y
    rw [Finset.mem_Ico]
    by_cases h : (e y).val < q * Fintype.card K
    · simp only [ρ, dif_pos h, Option.some.injEq]
      rw [Equiv.symm_apply_eq, Fin.ext_iff]
      exact nat_div_eq_iff (hpos _ h)
    · simp only [ρ, dif_neg h]
      constructor
      · intro h'
        exact absurd h' (by simp)
      · rintro ⟨_, h2⟩
        exact absurd (lt_of_lt_of_le h2 hBlockEndLe) h
  rw [Finset.filter_congr (fun y _ => key y)]
  calc (univ.filter fun y => (e y).val ∈ Ico (q * (f t).val) (q * (f t).val + q)).card
      = (Ico (q * (f t).val) (q * (f t).val + q)).card := by
        apply Finset.card_bij (fun y _ => (e y).val)
        · intro y hy
          exact (Finset.mem_filter.mp hy).2
        · intro a _ b _ hab
          exact e.injective (Fin.ext hab)
        · intro n hn
          have hn' : n < Fintype.card α := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hsub
          refine ⟨e.symm ⟨n, hn'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
            rw [Equiv.apply_symm_apply]
          exact hn
    _ = q := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

theorem sum_balanced_partial_map {α K : Type*} [Fintype α] [Fintype K] [DecidableEq K] {ρ : α → Option K}
    {m : ℕ} (hρ : ∀ t : K, (univ.filter fun y => ρ y = some t).card = m) (g : Option K → ℝ)
    (hg : g none = 0) : ∑ y, g (ρ y) = m * ∑ t, g (some t) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := ρ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_option]
  have h1 : ∀ o : Option K, ∑ y ∈ univ.filter (fun y => ρ y = o), g (ρ y) =
      (univ.filter fun y => ρ y = o).card * g o := by
    intro o
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const,
      nsmul_eq_mul]
  simp only [h1, hg, mul_zero, zero_add, hρ, Finset.mul_sum]

end ZetaTheory.ParameterEstimates
