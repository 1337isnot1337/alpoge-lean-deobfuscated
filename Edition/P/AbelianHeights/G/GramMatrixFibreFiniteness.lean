/- Reading edition
Shows that integer vector families indexed by multiplicity data have finitely many members
with a prescribed rational Gram matrix and linear part, using symmetry and integrality
after scaling by M².
-/

module
public import P.AbelianHeights.T.ThetaDerivativeFourierGaloisCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

private theorem scaled_vectors_mem_set (hM : 0 < M) {m : ThetaDerivativeIndex g M →₀ ℕ}
    (n : ThetaMonomialSlot m → Fin g → ℤ) : monomialCharacteristicPhase n ∈ levelSquaredCyclotomicField M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, shiftedSlotFrequency n s j *
        (((thetaIndexCharacteristic s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((thetaIndexCharacteristic s.1).1 j : ℕ)) *
        ((thetaIndexCharacteristic s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [shiftedSlotFrequency]
    field_simp
  rw [monomialCharacteristicPhase, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((thetaIndexCharacteristic s.1).1 j : ℕ)) *
    ((thetaIndexCharacteristic s.1).2 j : ℕ)
  have hExpEq : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      rootOfUnityLevelSq M 1 ^ r := by
    rw [rootOfUnityLevelSq, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hExpEq]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem finite_of_gram_eq (hM : 0 < M) (m : ThetaDerivativeIndex g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : ThetaMonomialSlot m → Fin g → ℤ | monomialQuadraticFrequency n = A} := by
  refine (Set.Finite.pi (t := fun _ : ThetaMonomialSlot m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : shiftedSlotFrequency n s j * shiftedSlotFrequency n s j ≤ A j j := by
    rw [← hn, monomialQuadraticFrequency, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => shiftedSlotFrequency n s j * shiftedSlotFrequency n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M := by positivity
  have hFracLtOne : (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((thetaIndexCharacteristic s.1).1 j).isLt
  have hu : shiftedSlotFrequency n s j =
      n s j + (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |shiftedSlotFrequency n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (shiftedSlotFrequency n s j), abs_nonneg (shiftedSlotFrequency n s j),
      sq_nonneg (|shiftedSlotFrequency n s j| - 1)]
  have h1 := le_abs_self (shiftedSlotFrequency n s j)
  have h2 := neg_abs_le (shiftedSlotFrequency n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem gram_isSymm {m : ThetaDerivativeIndex g M →₀ ℕ}
    (n : ThetaMonomialSlot m → Fin g → ℤ) : (monomialQuadraticFrequency n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [monomialQuadraticFrequency, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem scaled_gram_entry_den_eq_one (hM : 0 < M) {m : ThetaDerivativeIndex g M →₀ ℕ}
    (n : ThetaMonomialSlot m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * monomialQuadraticFrequency n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * monomialQuadraticFrequency n j k =
      ((∑ s, (n s j * M + ((thetaIndexCharacteristic s.1).1 j : ℕ)) *
        (n s k * M + ((thetaIndexCharacteristic s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [monomialQuadraticFrequency, Matrix.sum_apply, Matrix.of_apply, shiftedSlotFrequency]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem scaled_linear_entry_den_eq_one (hM : 0 < M) {m : ThetaDerivativeIndex g M →₀ ℕ}
    (n : ThetaMonomialSlot m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * monomialLinearFrequency n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * monomialLinearFrequency n j =
      ((∑ s, if thetaIndexUsesVariable s.1 then
        (M : ℤ) * (n s j * M + ((thetaIndexCharacteristic s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [monomialLinearFrequency, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [shiftedSlotFrequency]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem finite_fibres_of_gram_and_linear (g M : ℕ) : thetaMonomialCoeffArithmetic g M := by
  intro hM m A v
  have hfin : Set.Finite {n : ThetaMonomialSlot m → Fin g → ℤ |
      monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} :=
    (finite_of_gram_eq hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun hRight => ?_⟩
  · have : Finite {n : ThetaMonomialSlot m → Fin g → ℤ //
        monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} := hfin
    have := Fintype.ofFinite {n : ThetaMonomialSlot m → Fin g → ℤ //
        monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v}
    rw [thetaMonomialFourierCoeff, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (scaled_vectors_mem_set hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, hNSpec⟩⟩ : Nonempty {n : ThetaMonomialSlot m → Fin g → ℤ //
        monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hRight (by rw [thetaMonomialFourierCoeff, tsum_empty])
    subst hA hNSpec
    exact ⟨gram_isSymm n, scaled_gram_entry_den_eq_one hM n,
      scaled_linear_entry_den_eq_one hM n⟩

end ArithmeticCore.AbelianHeights2
