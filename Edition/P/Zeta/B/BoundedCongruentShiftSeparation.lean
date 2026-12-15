/- Reading edition
Constructs bounded natural-number shifts satisfying a congruence modulo f so that two
shifted indices have nonzero integer difference at most half of f times m1 with bounded
P-powers.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ShiftSeparation

theorem exists_bounded_congruent_shifts (P m₁ f index7 c j j' : ℕ) (Z : ℝ) (hP : 2 ≤ P) (hf : 1 ≤ f) (hm : 1 ≤ m₁) (hj : j < index7)
    (hj' : j' < index7) (hPf : (P : ℝ) ^ f ≤ Z) (hPK : (P : ℝ) ^ (index7 / m₁) ≤ Z)
    (hNonzero : ¬ ((f * m₁ : ℕ) : ℤ) ∣ ((j : ℤ) - j' - c * m₁)) :
    ∃ b b' : ℕ, (b' : ℤ) ≡ b + c [ZMOD f] ∧
      0 < |((j + b * m₁ : ℕ) : ℤ) - ((j' + b' * m₁ : ℕ) : ℤ)| ∧
      2 * |((j + b * m₁ : ℕ) : ℤ) - ((j' + b' * m₁ : ℕ) : ℤ)| ≤ f * m₁ ∧
      (P : ℝ) ^ b ≤ Z ^ 3 ∧ (P : ℝ) ^ b' ≤ Z ^ 3 := by
  obtain ⟨D, k, hx, hD0, hDUpper⟩ : ∃ D k : ℤ, ((j : ℤ) - j' - c * m₁) = D + k * ((f * m₁ : ℕ) : ℤ) ∧
      0 < |D| ∧ 2 * |D| ≤ ((f * m₁ : ℕ) : ℤ) := by
    have hM : (0 : ℤ) < ((f * m₁ : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hf hm
    generalize ((f * m₁ : ℕ) : ℤ) = M at hM hNonzero ⊢
    generalize ((j : ℤ) - j' - c * m₁) = x at hNonzero ⊢
    have h1 := Int.emod_nonneg x hM.ne'
    have h2 := Int.emod_lt_of_pos x hM
    have h3 := Int.emod_def x M
    have h0 : x % M ≠ 0 := fun h => hNonzero (Int.dvd_of_emod_eq_zero h)
    generalize x % M = r at h1 h2 h3 h0
    generalize x / M = q at h3
    by_cases h : 2 * r ≤ M
    · refine ⟨r, q, by linear_combination (-1 : ℤ) * h3, ?_, ?_⟩
      · exact abs_pos.mpr h0
      · rw [abs_of_nonneg h1]; exact h
    · refine ⟨r - M, q + 1, by linear_combination (-1 : ℤ) * h3, ?_, ?_⟩
      · exact abs_pos.mpr (by omega)
      · rw [abs_of_neg (by omega)]; omega
  push_cast at hx hDUpper
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = c + k * f := ⟨_, rfl⟩
  have hSubEqD : (j : ℤ) - j' - s * m₁ = D := by
    rw [hs]; linear_combination hx
  have hSToNatSub := Int.toNat_sub_toNat_neg s
  have hdiff : ((j + (-s).toNat * m₁ : ℕ) : ℤ) - ((j' + s.toNat * m₁ : ℕ) : ℤ) = D := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    linear_combination hSubEqD - (m₁ : ℤ) * hSToNatSub
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = index7 / m₁ := ⟨_, rfl⟩
  rw [← hN] at hPK
  have hKN : index7 < (N + 1) * m₁ := by rw [hN, add_mul, one_mul]; exact Nat.lt_div_mul_add hm
  have hKNInt : (index7 : ℤ) < ((N : ℤ) + 1) * m₁ := by exact_mod_cast hKN
  have hm' : (1 : ℤ) ≤ m₁ := by exact_mod_cast hm
  have hj1 : (j : ℤ) < index7 := by exact_mod_cast hj
  have hj2 : (j' : ℤ) < index7 := by exact_mod_cast hj'
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hJNonneg : (0 : ℤ) ≤ j' := by positivity
  have hFNonneg : (0 : ℤ) ≤ f := by positivity
  have hNNonneg : (0 : ℤ) ≤ N := by positivity
  have hNegAbsDLe := neg_abs_le D
  have hDLeAbsD := le_abs_self D
  have hSUpper : s ≤ f + N + 1 := by
    by_contra h
    push_neg at h
    have h' : ((f : ℤ) + N + 1 + 1) * (m₁ : ℤ) ≤ s * m₁ :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have hNegSUpper : -s ≤ f + N + 1 := by
    by_contra h
    push_neg at h
    have h' : s * (m₁ : ℤ) ≤ -((f : ℤ) + N + 1 + 1) * m₁ :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have hb : (-s).toNat ≤ f + N + 1 := Int.toNat_le.mpr (by push_cast; exact hNegSUpper)
  have hb' : s.toNat ≤ f + N + 1 := Int.toNat_le.mpr (by push_cast; exact hSUpper)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have hOneLeZ : (1 : ℝ) ≤ Z := le_trans (one_le_pow₀ hP1) hPf
  have hPLeZ : (P : ℝ) ≤ Z := le_trans (by simpa using pow_le_pow_right₀ hP1 hf) hPf
  have hPPowLeZCube : ∀ e : ℕ, e ≤ f + N + 1 → (P : ℝ) ^ e ≤ Z ^ 3 := by
    intro e he
    calc (P : ℝ) ^ e ≤ (P : ℝ) ^ (f + N + 1) := pow_le_pow_right₀ hP1 he
      _ = (P : ℝ) ^ f * (P : ℝ) ^ N * P := by rw [pow_succ, pow_add]
      _ ≤ Z * Z * Z :=
        mul_le_mul (mul_le_mul hPf hPK (by positivity) (by linarith)) hPLeZ (by positivity)
          (by positivity)
      _ = Z ^ 3 := by ring
  refine ⟨(-s).toNat, s.toNat, ?_, ?_, ?_, hPPowLeZCube _ hb, hPPowLeZCube _ hb'⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-k, by linear_combination (-1 : ℤ) * hSToNatSub - hs⟩
  · rw [hdiff]; exact hD0
  · rw [hdiff]; exact hDUpper

end ZetaTheory.ShiftSeparation

end
