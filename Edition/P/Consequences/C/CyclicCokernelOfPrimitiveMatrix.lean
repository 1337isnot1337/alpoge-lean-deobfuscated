/- Reading edition
Shows that a primitive two by two integer matrix of positive determinant has cyclic
cokernel of that order and transfers the result to homomorphic images.
-/

module
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix

private lemma dvd_scalar_of_dvd_primitive_entries {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) {n e : ℤ} (hn : n ≠ 0)
    (h : ∀ i j, n ∣ e * A i j) : n ∣ e := by
  obtain ⟨g, n', e', hg, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left e hn)
  have hCoprime : IsCoprime n' e' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hDividesEntries : ∀ i j, n' ∣ A i j := fun i j ↦ by
    have h' : n' * g ∣ e' * A i j * g := by
      rw [mul_right_comm]
      exact h i j
    exact hCoprime.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right hg0).mp h')
  exact mul_dvd_mul_right (hprim n' hDividesEntries).dvd _

theorem exists_generator_primitive_cokernel {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : 0 < A.det)
    (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) :
    ∃ g : (Fin 2 → ℤ) ⧸ LinearMap.range (toLin' A), (addOrderOf g : ℤ) = A.det ∧
      ∀ x, x ∈ AddSubgroup.zmultiples g := by
  set N := LinearMap.range (toLin' A)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hA.le
  have hNNeZero : n ≠ 0 := by rintro rfl; simp [hn] at hA
  have hMulAdj : ∀ v, A *ᵥ (A.adjugate *ᵥ v) = A.det • v := fun v ↦ by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hinj : Function.Injective (toLin' A) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hvZero ↦ ?_
    rw [toLin'_apply] at hvZero
    have h := congrArg (A.adjugate *ᵥ ·) hvZero
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hA.ne'
  have hcard : Nat.card ((Fin 2 → ℤ) ⧸ N) = n := by
    rw [← Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective _ hinj)]
    have : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap
        ((LinearEquiv.ofInjective _ hinj : (Fin 2 → ℤ) ≃ₗ[ℤ] N) : (Fin 2 → ℤ) →+ N) = toLin' A := by
      ext v : 1
      rfl
    rw [this, LinearMap.det_toLin', hn, Int.natAbs_natCast]
  have : Finite ((Fin 2 → ℤ) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hNNeZero)
  have hQuotientExponent : AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) = n := by
    refine Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ ?_) ?_
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨A.adjugate *ᵥ v, ?_⟩
      rw [toLin'_apply, hMulAdj, hn, natCast_zsmul]
    · have hcol : ∀ j, ∃ m, A *ᵥ m = (AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) : ℤ) • Pi.single j 1 :=
        fun j ↦ by
          have h0 := AddMonoid.exponent_nsmul_eq_zero (Submodule.Quotient.mk (p := N)
            (Pi.single j (1 : ℤ)))
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
          obtain ⟨m, hm⟩ := h0
          exact ⟨m, by rw [← toLin'_apply, hm, natCast_zsmul]⟩
      have hdvd : ∀ i j, (n : ℤ) ∣ (AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) : ℤ) * A.adjugate i j :=
        fun i j ↦ by
          obtain ⟨m, hm⟩ := hcol j
          refine ⟨m i, ?_⟩
          have h1 : A.adjugate *ᵥ (A *ᵥ m) = A.det • m := by
            rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
          rw [hm, mulVec_smul] at h1
          have h2 := congrFun h1 i
          simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at h2
          rw [hn] at h2
          linarith
      have hAdjugatePrimitive : ∀ d : ℤ, (∀ i j, d ∣ A.adjugate i j) → IsUnit d := fun d hd ↦ by
        refine hprim d fun i j ↦ ?_
        have h := fun i j ↦ (dvd_neg).mpr (hd i j)
        fin_cases i <;> fin_cases j
        · simpa [adjugate_fin_two] using hd 1 1
        · simpa [adjugate_fin_two] using h 0 1
        · simpa [adjugate_fin_two] using h 1 0
        · simpa [adjugate_fin_two] using hd 0 0
      exact Int.ofNat_dvd.mp (dvd_scalar_of_dvd_primitive_entries hAdjugatePrimitive (by exact_mod_cast hNNeZero) hdvd)
  have : IsAddCyclic ((Fin 2 → ℤ) ⧸ N) := IsAddCyclic.of_exponent_eq_card (by rw [hQuotientExponent, hcard])
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := (Fin 2 → ℤ) ⧸ N)
  refine ⟨g, ?_, hg⟩
  rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard, hn]

theorem exists_generator_of_primitive_kernel {G : Type*} [AddCommGroup G] {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : 0 < A.det) (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) (φ : (Fin 2 → ℤ) →+ G)
    (hKerIff10 : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w) :
    ∃ w₀, (addOrderOf (φ w₀) : ℤ) = A.det ∧ ∀ w, φ w ∈ AddSubgroup.zmultiples (φ w₀) := by
  set N := LinearMap.range (toLin' A)
  have hle : N ≤ LinearMap.ker φ.toIntLinearMap := by
    rintro _ ⟨m, rfl⟩
    exact (hKerIff10 _).mpr ⟨m, rfl⟩
  let ψ := N.liftQ φ.toIntLinearMap hle
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun w hw ↦ ?_
    obtain ⟨m, hm⟩ := (hKerIff10 w).mp hw
    exact ⟨m, by rw [toLin'_apply, hm]⟩
  obtain ⟨g, hGOrder, hg⟩ := exists_generator_primitive_cokernel hA hprim
  obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective N g
  refine ⟨w₀, ?_, fun w ↦ ?_⟩
  · have h := addOrderOf_injective ψ.toAddMonoidHom hψ (Submodule.Quotient.mk w₀)
    change addOrderOf (φ w₀) = _ at h
    rw [← hGOrder, h]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (Submodule.Quotient.mk w))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    have h := congrArg ψ hk
    rwa [map_zsmul] at h

end ArithmeticResults.DegreeTheory
