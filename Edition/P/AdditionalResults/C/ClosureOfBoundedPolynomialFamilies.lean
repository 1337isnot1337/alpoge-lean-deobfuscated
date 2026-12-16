/- Reading edition
Proves that polynomial families given by bounded integer polynomials in variables and
parameters satisfy all closure properties, including monotonicity, variables, parameters,
arithmetic, determinants and substitution.
-/

import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic
set_option autoImplicit false

namespace SupplementaryConsequences.C.Construction16
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

theorem bracket2 : PolyFamilyClosureProperties where
  mono h := fun ⟨R, b, e⟩ => ⟨R, bounded_mono184 h b, e⟩
  var t := ⟨X (.inl t), bounded_X8 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), bounded_X8 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, bounded_one6, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', bounded_sub7 b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', bounded_mul50 b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, bounded_pow3 b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (bounded_sum_and_prod2 b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, bounded_det5 b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, bounded_mono184 (le_of_eq (by ring)) (bounded_aeval2 (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [bounded_mono184 (Nat.le_succ _) (d t), bounded_mono184 (Nat.le_add_left _ _) (bounded_X8 _)]
    · simp only [e, f]
      exact bind_specialize_aeval c Q R
  place_polynomialFromCoefficients := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      bounded_mono184 ?_ (bounded_sum_and_prod2 (g := 1 + (N + 1) * e) fun μ => bounded_mul50 (bounded_X8 _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (bounded_sum_and_prod2 (g := e) fun i : Fin (N + 1) => bounded_mono184 (by have := (μ i).2; omega)
          (bounded_pow3 (bounded_X8 (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact busemann_zero_left
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, SupplementaryConditions.combinedGeneratorSystem]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end SupplementaryConsequences.C.Construction16
