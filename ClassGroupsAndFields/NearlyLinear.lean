import ClassGroupsAndFields.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Summing over discriminants

Reading edition of project 11, `P.M58567` (lines 12–51). A field with `|disc K| ≤ X` has
discriminant `D` for some integer `1 ≤ D ≤ ⌊X⌋`. Each of these at most `X` values contributes
at most `C d g D ^ ε ≤ C d g X ^ ε` fields, so the total is at most `C d g X ^ (1 + ε)`.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

open NumberField Module

-- Project 11 · P.M58567 · line 12
def fieldsWithDiscriminant (d D : ℕ) : Set EmbeddedField := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

-- Project 11 · P.M58567 · lines 14–22
theorem boundedDiscriminant_subset_iUnion (d : ℕ) (X : ℝ) :
    {K : EmbeddedField | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
      ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, fieldsWithDiscriminant d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

-- Project 11 · P.M58567 · lines 26–51
theorem nearlyLinear_of_multiplicity : NearlyLinearOfMultiplicity := by
  intro C hC d g X hX
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  have hC0 : (0 : ℝ) ≤ C d g := Nat.cast_nonneg _
  have hsub := boundedDiscriminant_subset_iUnion d X
  have hfin : (⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, fieldsWithDiscriminant d D).Finite :=
    (Finset.Icc 1 ⌊X⌋₊).finite_toSet.biUnion fun D hD => (hC d g D (Finset.mem_Icc.1 hD).1).1
  refine ⟨hfin.subset hsub, ?_⟩
  have hsum : ∀ D ∈ Finset.Icc 1 ⌊X⌋₊, ((fieldsWithDiscriminant d D).ncard : ℝ) ≤ C d g * X ^ ε :=
      fun D hD => by
    have hDX : (D : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hD).2).trans
        (Nat.floor_le (by linarith))
    exact (hC d g D (Finset.mem_Icc.1 hD).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hDX hε) hC0)
  calc (({K : EmbeddedField | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}).ncard : ℝ)
      ≤ ((⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, fieldsWithDiscriminant d D).ncard : ℝ) :=
        Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)
    _ ≤ ∑ D ∈ Finset.Icc 1 ⌊X⌋₊, ((fieldsWithDiscriminant d D).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _D ∈ Finset.Icc 1 ⌊X⌋₊, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum hsum
    _ = (⌊X⌋₊ : ℝ) * (C d g * X ^ ε) := by simp
    _ ≤ X * (C d g * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (mul_nonneg hC0 (by positivity))
    _ = C d g * X ^ (1 + ε) := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

end ClassGroupsAndFieldsReading
