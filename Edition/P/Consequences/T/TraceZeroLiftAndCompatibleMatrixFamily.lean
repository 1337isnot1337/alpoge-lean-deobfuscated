/- Reading edition
Lifts a determinant-one residue matrix satisfying a trace condition to SL(2, ℤ) and
constructs ⌊p^{1/4}⌋ compatible integer matrices with no opposite pairs.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import all P.Consequences.S.SecondCuspOrderConstancyOnDeterminantFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open UpperHalfPlane
open scoped MatrixGroups

private theorem trace_mul_adjugate_swap {R : Type*} [CommRing R] (S ψ : Matrix (Fin 2) (Fin 2) R) :
    (S * ψ.adjugate).trace = (S.adjugate * ψ).trace := by
  simp only [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem exists_sl_lift_and_compatible_family {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hS : S.det = 1) (hTraceZero10 : (S.adjugate * ψ).trace = 0) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = S ∧ ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ),
      s.card = ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧
        ∀ X ∈ s, IsSmallModularWitness ψ X ∧ -X ∉ s ∧ ∀ τ : ℍ, IsMobiusTransform X τ (γ • τ) := by
  obtain ⟨γ, hγ⟩ := exists_SL_lift (p := p) hS
  refine ⟨γ, hγ, ?_⟩
  set K := ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hK
  have hKPowFourLeP : K ^ 4 ≤ p := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have h1 : (K : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le h0
    have h2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    have h3 : (K : ℝ) ^ 4 ≤ p := h2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
    exact_mod_cast h3
  have hDetOne7 : γ.1.det = 1 := γ.2
  have hDetSmulGamma : ∀ k : ℤ, (k • γ.1).det = k ^ 2 := fun k => by
    rw [Matrix.det_smul, hDetOne7, Fintype.card_fin, mul_one]
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • γ.1 := by
    intro a b hab
    have h := congrArg Matrix.det hab
    simp only [hDetSmulGamma] at h
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) (by exact_mod_cast h)
  refine ⟨(Finset.Icc 1 K).image fun k : ℕ => (k : ℤ) • γ.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]
  intro X hX
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨hKLower2, hKLeUpper⟩ := Finset.mem_Icc.1 hk
  have hKPowFourLeP2 : k ^ 4 ≤ p := (Nat.pow_le_pow_left hKLeUpper 4).trans hKPowFourLeP
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hkp : k < p := by
    by_contra h
    push Not at h
    have h1 : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 2 * k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hKCastNeZero : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hMapSmulGamma : ((k : ℤ) • γ.1).map ((↑) : ℤ → ZMod p) = ((k : ℤ) : ZMod p) • S := by
    rw [← hγ]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have hSmulDetPos : 0 < ((k : ℤ) • γ.1).det := by
    rw [hDetSmulGamma]
    positivity
  refine ⟨⟨?_, hSmulDetPos, Or.inl ⟨?_, ?_⟩⟩, ?_, fun τ => ⟨hSmulDetPos, ?_⟩⟩
  · rw [hMapSmulGamma]
    intro h0
    have h := congrArg Matrix.det h0
    rw [Matrix.det_smul, hS, Matrix.det_zero] at h
    simp at h
    exact hKCastNeZero (by exact_mod_cast h)
  · rw [hMapSmulGamma, Matrix.smul_mul, Matrix.trace_smul, trace_mul_adjugate_swap S ψ, hTraceZero10, smul_zero]
  · rw [hDetSmulGamma, ← pow_mul]
    exact_mod_cast hKPowFourLeP2
  · intro hneg
    obtain ⟨k', hk', hSmulEqNeg⟩ := Finset.mem_image.1 hneg
    have hKPrimeLower := (Finset.mem_Icc.1 hk').1
    have hsum : ((k' : ℤ) + k) • γ.1 = 0 := by
      rw [add_smul, hSmulEqNeg, neg_add_cancel]
    have h := congrArg Matrix.det hsum
    rw [hDetSmulGamma, Matrix.det_zero] at h
    have : (0 : ℤ) < (k' : ℤ) + k := by omega
    nlinarith
  · have hCoeGammaSmul := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hCoeGammaSmul
    have hD : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
      intro hD
      have hGammaSmulImPos := (γ • τ).im_pos
      rw [← UpperHalfPlane.coe_im, hCoeGammaSmul, hD, div_zero] at hGammaSmulImPos
      simp at hGammaSmulImPos
    rw [hCoeGammaSmul]
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_div_assoc', eq_div_iff hD]
    ring

end ArithmeticResults.DegreeTheory
