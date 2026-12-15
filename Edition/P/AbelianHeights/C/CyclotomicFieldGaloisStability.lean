/- Reading edition
Proves that exp(2πi/M²) is a primitive M²-th root of unity, that its generated subfield of
ℂ is stable under ring endomorphisms, and that theta-constant phase factors lie in it.
-/

module
public import P.AbelianHeights.T.ThetaAutomorphismReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private theorem zetaSq_eq_pow (M k : ℕ) :
    rootOfUnityLevelSq M k = rootOfUnityLevelSq M 1 ^ k := by
  unfold rootOfUnityLevelSq
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem zetaSq_isPrimitiveRoot {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (rootOfUnityLevelSq M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold rootOfUnityLevelSq
  convert h using 2
  push_cast
  ring

private theorem zetaSq_mem_cyclotomicField (M : ℕ) :
    rootOfUnityLevelSq M 1 ∈ levelSquaredCyclotomicField M :=
  Subfield.subset_closure rfl

private theorem ringHom_zetaSq_mem {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (rootOfUnityLevelSq M 1) ∈ levelSquaredCyclotomicField M := by
  have hω := zetaSq_isPrimitiveRoot hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hPsiPow : ψ (rootOfUnityLevelSq M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one hPsiPow
  rw [← hi]
  exact Subfield.pow_mem _ (zetaSq_mem_cyclotomicField M) i

private theorem ringHom_mem_cyclotomicField {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ levelSquaredCyclotomicField M) : ψ x ∈ levelSquaredCyclotomicField M := by
  have hle : levelSquaredCyclotomicField M ≤ (levelSquaredCyclotomicField M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact ringHom_zetaSq_mem hM ψ
  exact hle hx

private theorem phaseFactor_eq_zetaSq_pow {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : ThetaCharacteristic g M) :
    galoisTwistPhase M k c = rootOfUnityLevelSq M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold galoisTwistPhase rootOfUnityLevelSq
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem phaseFactor_mem_cyclotomicField {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : ThetaCharacteristic g M) :
    galoisTwistPhase M k c ∈ levelSquaredCyclotomicField M := by
  rw [phaseFactor_eq_zetaSq_pow hM]
  exact Subfield.pow_mem _ (zetaSq_mem_cyclotomicField M) _

theorem cyclotomic_field_stability : CyclotomicEndomorphismAndPhaseClosure := fun _ _ hM =>
  ⟨fun ψ _ hx => ringHom_mem_cyclotomicField hM ψ hx, fun k c => phaseFactor_mem_cyclotomicField hM k c⟩

end ArithmeticCore.AbelianHeights2
