import ClassGroupsAndFields.Basic

/-!
# Removing the discriminant cutoff

Reading edition of project 11, `P.M09632` (lines 11–59). Assume `DiscrDvdPow` and `CutoffCount`.
If every discriminant prime divides `m`, then `|disc K|` divides `m ^ (d ^ 2)`, so `|disc K| ≤ m ^ (d ^ 2 + 1)`. Applying the cutoff count
with `M = m ^ (d ^ 2 + 1)` and saving `(d ^ 2 + 1)(g + 1)` makes the powers cancel and leaves
`m ^ (1 / (g + 1))`.
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

open NumberField Module

-- Project 11 · P.M09632 · lines 11–20
theorem discr_natAbs_le_pow_of_primes_dvd (dvd : DiscrDvdPow) (K : Type) [Field K]
    [NumberField K] (m : ℕ)
    (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

-- Project 11 · P.M09632 · lines 22–27
theorem cutoff_cast_add_one (n g : ℕ) :
    (((n + 1) * (g + 1) - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * ((g : ℝ) + 1) := by
  have h : 1 ≤ (n + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Nat.cast_sub h]
  push_cast
  ring

-- Project 11 · P.M09632 · lines 29–36
theorem cutoff_rpow_pow_eq (m n g : ℕ) :
    ((m ^ (n + 1) : ℕ) : ℝ) ^ (1 / (((n + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) =
        (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [cutoff_cast_add_one, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1
  field_simp

-- Project 11 · P.M09632 · lines 43–59
theorem unramifiedOutside_of_cutoff : UnramifiedOutsideOfCutoff := by
  intro C dvd core d g m hm
  have hmM : m ≤ m ^ (d ^ 2 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) m
  obtain ⟨hfin, hcard⟩ := core d ((d ^ 2 + 1) * (g + 1) - 1) m (m ^ (d ^ 2 + 1)) hm hmM
  have hsub : {K : EmbeddedField | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} ⊆
      {K : EmbeddedField | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ m ^ (d ^ 2 + 1) ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} := by
    rintro K ⟨hK, hp⟩
    refine ⟨hK, ?_, hp⟩
    have := discr_natAbs_le_pow_of_primes_dvd dvd K.1 m hm hp
    rwa [hK] at this
  refine ⟨hfin.subset hsub, ?_⟩
  calc (Set.ncard _ : ℝ) ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub hfin
    _ ≤ C d ((d ^ 2 + 1) * (g + 1) - 1) *
        ((m ^ (d ^ 2 + 1) : ℕ) : ℝ) ^ (1 / (((d ^ 2 + 1) * (g + 1) - 1 : ℕ) + 1 : ℝ)) := hcard
    _ = cutoffConstant C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)) := by
      rw [cutoff_rpow_pow_eq]; rfl

end ClassGroupsAndFieldsReading
