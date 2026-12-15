/- Reading edition
Shows products of Riemann–Roch spaces lie in the space of the summed divisor, extends this
to powers, checks finiteness of mixed powers, and proves the cube twist finiteness
reduction.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module

namespace RiemannRochProducts

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem riemannRoch_mul_le (hL : FunctionFieldInputs) (A B : Divisor2 k F) : riemannRochSpace2 k A * riemannRochSpace2 k B ≤ riemannRochSpace2 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.spaceMono k F] at hf hg ⊢
  intro P
  have h := P.bounded_mul67 hL.existence3 (hf P) (hg P)
  exact P.bounded_mono232 (by simp only [Finsupp.add_apply]; omega) h

omit [IsCurveFunctionField k F] in
theorem submodule_pow_eq_npow (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem npow_riemannRoch_le_nsmul (hL : FunctionFieldInputs) (A : Divisor2 k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (riemannRochSpace2 k A) ≤ riemannRochSpace2 k (n • A) := by
  rw [← submodule_pow_eq_npow]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using const_mem_rrSpace_zero (k := k) (F := F) hL.spaceMono hL.valZero 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (riemannRoch_mul_le hL _ _)

theorem finite_mixed_power (hL : FunctionFieldInputs) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ riemannRochSpace2 k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ riemannRochSpace2 k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (npow_riemannRoch_le_nsmul hL _ 95))
      ((pow_le_pow_left' hA 5).trans (npow_riemannRoch_le_nsmul hL _ 5))).trans (riemannRoch_mul_le hL _ _)
  have := hL.finiteDim k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end RiemannRochProducts

open RiemannRochProducts in
theorem mixed_power_rank_bound_of_pencil_bound : MixedPowerRankBoundOfPencilBound := by
  intro hL hFiniteFibre exists_finite_cover2 hCoverAux k F _ _ _ _ X U U₁ c E hU h₁ hdim hg hVanish h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, hGammaSpec, hcard, hΓ⟩ := hFiniteFibre k F U₁ E X.K hVanish h2
  obtain ⟨W, hWBound, hFinite, hCardLe, hWMem⟩ := exists_finite_cover2 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := hCoverAux k F s s' Γ W 95 hs0 hGammaSpec (fun P hP => (hΓ P hP).2) hFinite hWMem
  have hSpanLe : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' hSpanLe 95) hWBound
  have := finite_mixed_power hL X U U₁ hU h₁
  have e := submodule_pow_eq_npow (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key hCardLe
  omega

end ArithmeticCore.ValuedFunctionFields.Pair
