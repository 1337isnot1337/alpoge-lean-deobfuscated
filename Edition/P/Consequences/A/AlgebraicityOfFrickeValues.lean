/- Reading edition
Shows the primitive p-th root of unity and cyclotomic integers are algebraic, and deduces
that Fricke function values at τ are algebraic whenever the j-invariant of τ is algebraic.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.M.ModularValuesIntegralOverField

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev NonzeroModVector (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem sl_map_zmod_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hWitness
  have hDetModP : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, hDetModP, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance NonzeroModVector.instMulActionSL (p : ℕ) :
    MulAction SL(2, ℤ) (NonzeroModVector p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, sl_map_zmod_mul_vec_ne_zero g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem isAlgebraic_of_monic_algebraic_coeffs {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem rootOfUnity_isAlgebraic : IsAlgebraic ℚ (rootOfUnity p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem cyclotomic_mem_algebraicClosure {x : ℂ} (hx : x ∈ cyclotomicIntegers p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : cyclotomicIntegers p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (rootOfUnity_isAlgebraic (p := p))
  exact hle hx

theorem fricke_isAlgebraic (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (modularJ τ)) : IsAlgebraic ℚ (frickeFunction k p v τ) := by
  classical
  by_cases hWitness : v = 0
  · rw [hWitness, fricke_function_zero_vector]
    exact isAlgebraic_zero
  let f : NonzeroModVector p → ℍ → ℂ := fun w σ => (frickeScale k p : ℂ) * frickeFunction k p w.1 σ
  have hExistsCyclotomicCoeffs : ∀ w : NonzeroModVector p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion2 p p (f w) β := fun w => modular_polynomial_facts.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (frickeScale k p : ℂ) *
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [modular_polynomial_facts.2.1 k p g w.1 σ]
  obtain ⟨P, hP2, hPc, hPe⟩ := modular_value_root_of_monic_over_field modular_function_polynomial_in_j f p hExistsCyclotomicCoeffs hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => cyclotomic_mem_algebraicClosure hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, hWitness⟩
  have hm : (frickeScale k p : ℂ) * frickeFunction k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (isAlgebraic_of_monic_algebraic_coeffs hP2 hPc hPe)
  have hCastNeZero : (frickeScale k p : ℂ) ≠ 0 := by
    simp [frickeScale, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ hCastNeZero (frickeFunction k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end ArithmeticResults.DegreeTheory
