/- Reading edition
Extends coefficient identities and multiplication checks through index 4g + 1 to prove
standardness of a recursively generated filtration with a valid gap set.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

variable {R : Type} [CommRing R] {g : ℕ}

private lemma coeff_single_neg_mul (k : ℕ) (y : R⸨X⸩) (n : ℤ) :
    (HahnSeries.single (-(k : ℤ)) (1 : R) * y).coeff n = y.coeff (n + k) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := y) (a := n + k) (b := -(k : ℤ))
  rwa [show n + k + -(k : ℤ) = n by ring, one_mul] at h

private lemma low_index_coeff_zero_below_two_genus {C : SaturatedFiltration R g} (hT : C.IsRecursivelyGenerated) {l : ℕ}
    (hl : l < 2 * g) {n : ℤ} (hn : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  have hsum := (hT.low l hl).1
  have hchain := (hT.chain (2 * g) ⟨le_rfl, by omega⟩).1
  have hsplit : (C.f l).coeff n = (C.f (2 * g + 1) + C.f l).coeff n - (C.f (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]; ring
  rw [hsplit]
  rcases lt_or_eq_of_le (show n ≤ -((2 * g + 1 : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
  · rw [hsum.2 n h, hchain.2 n h, sub_zero]
  · rw [h, hsum.1, hchain.1, sub_self]

private lemma coeff_two_genus_mul {C : SaturatedFiltration R g} (hT : C.IsRecursivelyGenerated) (j : ℕ) (n : ℤ) :
    (C.f (2 * g) * C.f j).coeff n = (C.f j).coeff (n + (2 * g : ℕ)) := by
  rw [hT.base.2.2]; exact coeff_single_neg_mul _ _ _

private lemma monic_pole_of_two_genus_le2 {C : SaturatedFiltration R g} (hg : 0 < g) (hT : C.IsRecursivelyGenerated) :
    ∀ j, 2 * g ≤ j → IsMonicPole j (C.f j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hjEq9 : j = 2 * g
  · subst hjEq9
    rw [hT.base.2.2]
    refine ⟨by simp, fun n hn => ?_⟩
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · exact absurd h hn.ne
    · rfl
  by_cases hj₁ : j ≤ 4 * g + 1
  · have h := (hT.chain (j - 1) ⟨by omega, by omega⟩).1
    rwa [show j - 1 + 1 = j by omega] at h
  have hCoeffZero : ∀ l ∈ Finset.range j, ∀ n : ℤ, n ≤ -(j : ℤ) → (C.f l).coeff n = 0 := by
    intro l hl n hn
    rw [Finset.mem_range] at hl
    by_cases hl₂ : l < 2 * g
    · exact low_index_coeff_zero_below_two_genus hT hl₂ (by push_cast; omega)
    · exact (ih l hl (by omega)).2 n (by omega)
  have hIh := ih (j - 2 * g) (by omega) (by omega)
  have hcast : ((j - 2 * g : ℕ) : ℤ) = (j : ℤ) - ((2 * g : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 2 * g ≤ j by omega)]; ring
  rw [hT.high j (by omega)]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, coeff_two_genus_mul hT,
      show -(j : ℤ) + ((2 * g : ℕ) : ℤ) = -((j - 2 * g : ℕ) : ℤ) by rw [hcast]; ring, hIh.1]
    intro l hl
    rw [HahnSeries.coeff_smul, hCoeffZero l hl _ le_rfl, smul_zero]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, coeff_two_genus_mul hT,
      hIh.2 _ (by rw [hcast]; omega)]
    intro l hl
    rw [HahnSeries.coeff_smul, hCoeffZero l hl n hn.le, smul_zero]

private lemma coeff_f_eq_zero_of_lt {C : SaturatedFiltration R g} (hg : 0 < g) (hT : C.IsRecursivelyGenerated) {l : ℕ} {n : ℤ}
    (hl : n < -(l : ℤ)) (h2 : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hl₂ : l < 2 * g
  · exact low_index_coeff_zero_below_two_genus hT hl₂ h2
  · exact (monic_pole_of_two_genus_le2 hg hT l (by omega)).2 n hl

private lemma nongap_coeff_identity_of_finite {C : SaturatedFiltration R g} (hg : 0 < g) (hT : C.IsRecursivelyGenerated)
    (he : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.order_nonpos_and_gap_encard_eq → i ∉ C.order_nonpos_and_gap_encard_eq →
      (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ j ∉ C.order_nonpos_and_gap_encard_eq, ∀ i ∉ C.order_nonpos_and_gap_encard_eq, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj i hi
  by_cases hj₁ : j ≤ 4 * g + 1
  · by_cases hi₁ : i ≤ 4 * g + 1
    · exact he j hj₁ i hi₁ hj hi
    · rw [ite_eq_right (by omega), coeff_f_eq_zero_of_lt hg hT (by omega) (by push_cast; omega)]
  have hPrev := monic_pole_of_two_genus_le2 hg hT j (by omega)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, hT.high j (by omega), HahnSeries.coeff_sub, HahnSeries.coeff_sum,
      Finset.sum_eq_single i, HahnSeries.coeff_smul, ih i hij hi i hi, ite_eq_left rfl, smul_eq_mul, mul_one,
      sub_self]
    · intro l hl hli
      by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
      · simp [hT.base.2.1 l hlg]
      · rw [HahnSeries.coeff_smul, ih l (Finset.mem_range.mp hl) hlg i hi, ite_eq_right (Ne.symm hli), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hij) h
  · rw [ite_eq_left rfl, hPrev.1]
  · rw [ite_eq_right hij.ne', hPrev.2 _ (by omega)]

private lemma mul_mem_span_of_combined_eq_zero {C : SaturatedFiltration R g} (hg : 0 < g) (hT : C.IsRecursivelyGenerated)
    (hCombZero : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.combined_hypotheses i j = 0) :
    ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f) := by
  let V := Submodule.span R (Set.range C.f)
  have hf : ∀ l, C.f l ∈ V := fun l => Submodule.subset_span ⟨l, rfl⟩
  have hProdMem : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.f i * C.f j ∈ V := by
    intro i hi j hj
    have h := hCombZero i hi j hj
    rw [SaturatedFiltration.combined_hypotheses, sub_eq_zero] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l)
  have htwo : ∀ v ∈ V, C.f (2 * g) * v ∈ V := by
    intro v hvSpan
    induction hvSpan using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hj : j ≤ 4 * g + 1
      · exact hProdMem _ (by omega) j hj
      · have h := hT.high (j + 2 * g) (by omega)
        rw [Nat.add_sub_cancel] at h
        rw [← eq_sub_iff_add_eq.mp h]
        exact add_mem (hf _) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l))
    | zero => rw [mul_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
      exact V.smul_mem a hy
  have hExtend : ∀ x, (∀ j ≤ 4 * g + 1, x * C.f j ∈ V) → ∀ j, x * C.f j ∈ V := by
    intro x hx j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · exact hx j hj
    rw [hT.high j (by omega), mul_sub, Finset.mul_sum, mul_left_comm x]
    refine sub_mem (htwo _ (ih _ (by omega))) (Submodule.sum_mem _ fun l hl => ?_)
    rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
    exact Submodule.smul_mem _ _ (ih l (Finset.mem_range.mp hl))
  have hProdMemAll : ∀ i ≤ 4 * g + 1, ∀ j, C.f i * C.f j ∈ V := fun i hi => hExtend _ (hProdMem i hi)
  intro i
  exact hExtend _ fun j hj => by rw [mul_comm]; exact hProdMemAll j hj i

theorem finite_standardness_criterion : FiniteStandardnessCriterion := by
  intro R _ g C hg hcell hT he hCombZero
  exact { card := hcell.1, range := hcell.2, one := hT.base.1, zero := hT.base.2.1,
          coeffSingle := nongap_coeff_identity_of_finite hg hT he, mul := mul_mem_span_of_combined_eq_zero hg hT hCombZero }

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
