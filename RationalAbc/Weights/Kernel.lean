import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From weighted counts to a nonzero solution

Rows and columns can both be infinite. Let σ give column weights and
τ row weights. A nonzero entry in row c and column a requires τ c ≤ σ a.
For a cutoff s, columns of weight at most s therefore affect only rows
of weight at most s.

The geometric series identity below turns the strict inequality of
weighted sums into a strict inequality of counts for some s. The smaller
count must be finite. A finite subset of the columns already outnumbers
those rows, so the restricted matrix has a nonzero kernel vector.
Extending it by zero solves every equation, including the omitted rows.
-/

open scoped ENNReal

namespace RationalAbcReading.WeightedCount

-- Project 11 · Q.M49862 · lines 13–30 · adapted
-- Use the current name ite_true.
-- A column of weight d contributes x^s for every s ≥ d.
lemma tsum_geometric_from (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, ite_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

-- Sum first over cutoffs, then over columns.
open Classical in
lemma tsum_cumulative_count {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1 : ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← tsum_geometric_from x (σ a)]
  congr 1; ext s; split_ifs <;> simp

-- Project 11 · Q.M49862 · lines 34–91 · adapted
-- Use ite_eq_left and ite_eq_right for the two indicator cases.
theorem exists_nonzero_kernel_of_weighted_lt {A C k : Type*} [Field k] (σ : A → ℕ) (τ : C → ℕ) {x : ℝ≥0∞} (_hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ τ c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → τ c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set columnCount : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1 : ℝ≥0∞) else 0 with hColumns
  set rowCount : ℕ → ℝ≥0∞ := fun s => ∑' c, if τ c ≤ s then (1 : ℝ≥0∞) else 0 with hRows
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hGeometricFinite : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  -- Multiplication by the finite positive geometric factor preserves strictness.
  have hlt : ∑' s, x ^ s * rowCount s < ∑' s, x ^ s * columnCount s := by
    simp only [hColumns, hRows]
    rw [tsum_cumulative_count, tsum_cumulative_count]; exact ENNReal.mul_lt_mul_right h1x hGeometricFinite h
  -- If every cutoff had at least as many rows, the weighted sums would be reversed.
  obtain ⟨s, hs⟩ : ∃ s, rowCount s < columnCount s := by
    by_contra hContra; push Not at hContra
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hContra s) _)
  -- The row count is strictly less than an extended real, hence finite.
  have hfin : {c | (1 : ℝ≥0∞) ≤ if τ c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set rows := hfin.toFinset with hRowsDef
  have hCs : ∀ c, c ∈ rows ↔ τ c ≤ s := by
    intro c; simp only [hRowsDef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have hRowCard : rowCount s = rows.card := by
    simp only [hRows]
    rw [tsum_eq_sum (s := rows)]
    · rw [Finset.sum_congr rfl (fun c hc => ite_eq_left ((hCs c).1 hc))]; simp
    · intro c hc; rw [ite_eq_right (fun h' => hc ((hCs c).2 h'))]
  rw [hRowCard] at hs
  simp only [hColumns] at hs
  -- Even if the column count is infinite, a finite partial sum suffices.
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set columns := t.filter (fun a => σ a ≤ s) with hColumnsDef
  have hcard : rows.card < columns.card := by exact_mod_cast ht
  -- Restrict to the selected columns and all the rows up to s.
  let ψ : (columns → k) →ₗ[k] (rows → k) :=
    { toFun := fun v c => ∑ a : columns, v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have hKernel := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, hvKernel, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKernel
  -- Extend the kernel vector by zero to the original column type.
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ columns))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply hvNe
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    -- Rows above the cutoff vanish on every selected column.
    by_cases hc : c ∈ rows
    · have := congrFun (LinearMap.mem_ker.1 hvKernel) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra hContra
        exact hc ((hCs c).2 ((hM c a.1 hContra).trans ha))
      simp [this]

end RationalAbcReading.WeightedCount
