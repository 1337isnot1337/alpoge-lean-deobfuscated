/- Reading edition
Shows the Fourier coefficients of theta monomials lie in the cyclotomic field of level M,
and that nonzero ones come from symmetric matrices and vectors with M²-integral entries.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

private lemma scaled_characteristic_shift (hM : 0 < M) {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) (j : Fin g) :
    (M : ℚ) * slotShiftedVector n s j =
      (((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [slotShiftedVector]
  push_cast
  field_simp

private lemma phase_product_eq_root_zpow (hM : 0 < M) {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) :
    characteristicPhase3 n = rootOfUnityLevelSq M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        (((slotCharacteristic s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, slotShiftedVector n s j * (((slotCharacteristic s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        (((slotCharacteristic s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := scaled_characteristic_shift hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [characteristicPhase3, hq, rootOfUnityLevelSq, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma phaseFactor_mem_cyclotomic (hM : 0 < M) {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : characteristicPhase3 n ∈ levelSquaredCyclotomicField M := by
  rw [phase_product_eq_root_zpow hM]
  exact Subfield.zpow_mem (levelSquaredCyclotomicField M)
    (Subfield.subset_closure (Set.mem_singleton (rootOfUnityLevelSq M 1))) _

private lemma quadraticMatrix_isSymm {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : (quadraticExponent n).IsSymm := by
  ext j k
  simp [quadraticExponent, Matrix.sum_apply, mul_comm]

private lemma scaled_quadraticMatrix_integral (hM : 0 < M)
    {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * quadraticExponent n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * quadraticExponent n j k =
      ((∑ s, ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((slotCharacteristic s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [quadraticExponent, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := scaled_characteristic_shift hM n s j
    have hk := scaled_characteristic_shift hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma scaled_linearVector_integral (hM : 0 < M)
    {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * linearExponent n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * linearExponent n j =
      ((∑ s : MonomialSlot m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((slotCharacteristic s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [linearExponent, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := scaled_characteristic_shift hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem fourier_coeff_integrality : coeff_cyclotomic_and_integral g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : MonomialSlot m → Fin g → ℤ | quadraticExponent n = A ∧ linearExponent n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : MonomialSlot m → Fin g → ℤ //
      quadraticExponent n = A ∧ linearExponent n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : MonomialSlot m → Fin g → ℤ //
      quadraticExponent n = A ∧ linearExponent n = v}
  refine ⟨?_, fun hConverse => ?_⟩
  · rw [monomialFourierCoeff, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => phaseFactor_mem_cyclotomic hM n.1
  · obtain ⟨n, hA, hLiftSpec⟩ : ∃ n : MonomialSlot m → Fin g → ℤ,
        quadraticExponent n = A ∧ linearExponent n = v := by
      by_contra h
      apply hConverse
      have : IsEmpty {n : MonomialSlot m → Fin g → ℤ //
          quadraticExponent n = A ∧ linearExponent n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [monomialFourierCoeff, tsum_empty]
    subst hA hLiftSpec
    exact ⟨quadraticMatrix_isSymm n, scaled_quadraticMatrix_integral hM n,
      scaled_linearVector_integral hM n⟩

end ArithmeticCore.AbelianHeights2
