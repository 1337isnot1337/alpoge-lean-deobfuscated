/- Reading edition
Tracks how characteristic phases of theta monomials transform under a slot permutation and
a field automorphism sending a primitive M²-th root of unity to its k-th power, producing
explicit twist phases.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def factorIndexEquiv (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) :
    MonomialSlot m ≃ MonomialSlot (m.mapDomain (Sum.map σ σ)) :=
  Equiv.sigmaCongr (Equiv.sumCongr σ σ) fun x =>
    finCongr (Finsupp.mapDomain_apply_of_injective
      (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m x).symm

private theorem slotCharacteristic_transfer (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (s : MonomialSlot m) :
    slotCharacteristic (factorIndexEquiv σ m s) = σ (slotCharacteristic s) := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem transfer_isRight (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (s : MonomialSlot m) :
    (factorIndexEquiv σ m s).1.isRight = s.1.isRight := by
  obtain ⟨x, i⟩ := s
  cases x <;> rfl

private theorem slotShifted_transfer (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) :
    slotShiftedVector (n ∘ (factorIndexEquiv σ m).symm) (factorIndexEquiv σ m s) = slotShiftedVector n s := by
  funext j
  simp [slotShiftedVector, slotCharacteristic_transfer, hσ]

private theorem quadraticExponent_transfer (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) :
    quadraticExponent (n ∘ (factorIndexEquiv σ m).symm) = quadraticExponent n := by
  unfold quadraticExponent
  exact (Fintype.sum_equiv (factorIndexEquiv σ m) _ _ fun s => by
    rw [slotShifted_transfer σ hσ]).symm

private theorem linearExponent_transfer (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (hσ : ∀ c, (σ c).1 = c.1) (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ)
    (n : MonomialSlot m → Fin g → ℤ) :
    linearExponent (n ∘ (factorIndexEquiv σ m).symm) = linearExponent n := by
  unfold linearExponent
  exact (Fintype.sum_equiv (factorIndexEquiv σ m) _ _ fun s => by
    rw [slotShifted_transfer σ hσ, transfer_isRight]).symm

private theorem characteristicPhase_eq_pow (hM : 0 < M)
    {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ) :
    characteristicPhase3 n = rootOfUnityLevelSq M 1 ^ (∑ s, ∑ j, ((M : ℤ) * n s j +
      (((slotCharacteristic s).1 j : ℕ) : ℤ)) * (((slotCharacteristic s).2 j : ℕ) : ℤ)) := by
  have hMPos10 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [characteristicPhase3, rootOfUnityLevelSq, ← Complex.exp_int_mul]
  congr 1
  simp only [slotShiftedVector, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  field_simp

private theorem ringEquiv_rootPow (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k) (t : ℤ) :
    φ (rootOfUnityLevelSq M 1 ^ t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))) := by
  rw [map_zpow₀, hφ, rootOfUnityLevelSq, Complex.exp_int_mul]

private theorem exponent_split_identity (M k a b r d : ℕ) (t : ℤ) (hMPos10 : (M : ℂ) ≠ 0)
    (h : r + M * d = k * b) :
    ((M : ℂ) * t + a) * b * (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * d / M) +
        2 * Real.pi * Complex.I * (((t : ℂ) + (a : ℂ) / M) * r / M) +
          (t * d : ℂ) * (2 * Real.pi * Complex.I) := by
  have h' : (r : ℂ) = k * b - M * d := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [h']
  push_cast
  field_simp
  ring

private theorem ringEquiv_characteristicPhase (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k)
    {m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ) :
    φ (characteristicPhase3 n) = (∏ s : MonomialSlot m, galoisTwistPhase M k (slotCharacteristic s)) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ s, ∑ j, slotShiftedVector n s j *
        ((k * ((slotCharacteristic s).2 j : ℕ) % M : ℕ) : ℚ) / M : ℚ) : ℂ)) := by
  have hMPos10 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [characteristicPhase_eq_pow hM, ringEquiv_rootPow φ k hφ]
  simp only [galoisTwistPhase, ← Complex.exp_sum, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ s, ∑ j, n s j * ((k * ((slotCharacteristic s).2 j : ℕ) / M : ℕ) : ℤ), ?_⟩
  simp only [slotShiftedVector, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_intCast,
    Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact exponent_split_identity M k _ _ _ _ _ hMPos10 (Nat.mod_add_div _ _)

private theorem prod_support_eq_prod_slots (k : ℕ)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) :
    ∏ x ∈ m.support, Sum.elim (galoisTwistPhase M k) (galoisTwistPhase M k) x ^ m x =
      ∏ s : MonomialSlot m, galoisTwistPhase M k (slotCharacteristic s) := by
  rw [Fintype.prod_sigma]
  simp only [slotCharacteristic, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hx, pow_zero]
  · refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> rfl

theorem galois_twist_phase_transform (g M : ℕ) (hM : 0 < M) : galois_twist_monomialCoeff g M hM := by
  intro hfin φ k _ hφ σ hσ m A v
  have hσ1 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  let e := factorIndexEquiv σ m
  let E : (MonomialSlot m → Fin g → ℤ) ≃
      (MonomialSlot (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hE : ∀ n, E n = n ∘ e.symm := fun n => rfl
  have hFibreFinite : Finite {n : MonomialSlot m → Fin g → ℤ //
      quadraticExponent n = A ∧ linearExponent n = v} :=
    Set.Finite.to_subtype ((hfin hM m A).subset fun n hn => hn.1)
  let _ := Fintype.ofFinite {n : MonomialSlot m → Fin g → ℤ //
      quadraticExponent n = A ∧ linearExponent n = v}
  have hcoeff : monomialFourierCoeff (m.mapDomain (Sum.map σ σ)) A v =
      ∑' n : {n : MonomialSlot m → Fin g → ℤ // quadraticExponent n = A ∧ linearExponent n = v},
        characteristicPhase3 (E n.1) := by
    have key : ∀ n, (quadraticExponent n = A ∧ linearExponent n = v) ↔
        (quadraticExponent (E n) = A ∧ linearExponent (E n) = v) := fun n => by
      rw [hE, quadraticExponent_transfer σ hσ1, linearExponent_transfer σ hσ1]
    exact (Equiv.tsum_eq (E.subtypeEquiv key) fun n' : {n' : MonomialSlot
      (m.mapDomain (Sum.map σ σ)) → Fin g → ℤ // quadraticExponent n' = A ∧
        linearExponent n' = v} => characteristicPhase3 n'.1).symm
  rw [hcoeff, monomialFourierCoeff, tsum_fintype, tsum_fintype, map_sum, Finset.mul_sum,
    prod_support_eq_prod_slots]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ringEquiv_characteristicPhase hM φ k hφ, hE, characteristicPhase3]
  congr 4
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp only [e, slotShifted_transfer σ hσ1, slotCharacteristic_transfer, hσ, scaleCharacteristic]

end ArithmeticCore.AbelianHeights2
