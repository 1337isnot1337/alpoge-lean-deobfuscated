/- Reading edition
Shows that the structured function R evaluated at a + J on the diagonal (τ, τ) is nonzero
whenever the lattice of τ has only integer multipliers, for odd p.
-/

module
public import P.Consequences.S.ScalarCompatibleMatricesWithoutCMPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem ModularExpansionData.eval_ne_zero_of_no_complex_mult {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R) (hp : p ≠ 2)
    {a : ZMod p} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ≠ 0) (hIndexJ : J.trace = 0) (hJ₀ : J ≠ 0)
    (ht : (a • 1 + J).det = t) {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) → ∃ n : ℤ, α = n) :
    R (a • 1 + J) τ τ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have hJ' : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at hIndexJ
    linear_combination hIndexJ
  refine hR.ne_zero _ τ τ ht fun X hX hM => ?_
  obtain ⟨n, rfl⟩ := compatible_matrix_scalar_of_no_cm hτ hX
  have hScalarMap : (n • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) = (n : ZMod p) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hn : (n : ZMod p) = 0 := by
    unfold IsTraceOrthogonalOrScalarMod at hM
    rw [hScalarMap] at hM
    rcases hM with h | ⟨k, hk⟩
    · rw [smul_mul, one_mul, trace_smul, trace_fin_two, adjugate_fin_two] at h
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [hJ'] at h
      have h'' : (n : ZMod p) * (2 * a) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h'').resolve_right (mul_ne_zero h2 ha)
    · have hEntry00 := congrFun (congrFun hk 0) 0
      have hEntry01 := congrFun (congrFun hk 0) 1
      have hEntry10 := congrFun (congrFun hk 1) 0
      have hEntry11 := congrFun (congrFun hk 1) 1
      simp [hJ'] at hEntry00 hEntry01 hEntry10 hEntry11
      by_cases hkZero3 : k = 0
      · simpa [hkZero3] using hEntry00
      · exfalso
        apply hJ₀
        have h0 : J 0 0 = 0 := by
          have : k * (2 * J 0 0) = 0 := by linear_combination hEntry11 - hEntry00
          exact ((mul_eq_zero.mp this).resolve_left hkZero3 |> mul_eq_zero.mp).resolve_left h2
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
  exact ⟨k, 1, by rw [hk]; rfl⟩

end ArithmeticResults
