/- Reading edition
Uses Fricke invariance and a permutation of nonzero vectors modulo p to express modular
transformations of the Kronecker polynomial as variable renamings.
-/

module
public import P.Consequences.H.HeckeRepresentativePermutationPart2
public import P.Consequences.H.HeckeActionMatrixIntertwiningPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem matrix_map_zmod_mul (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def modularVectorEquiv (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← matrix_map_zmod_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← matrix_map_zmod_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem modular_vector_equiv_apply (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    modularVectorEquiv p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem sum_nonzero_modular_vector_equiv {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (modularVectorEquiv p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (modularVectorEquiv p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : modularVectorEquiv p g 0 = 0 := by simp [modular_vector_equiv_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (modularVectorEquiv p g).injective (h.trans h0.symm)⟩

theorem kronecker_polynomial_smul_eq_rename (hW : frickeInvariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    kroneckerPolynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (kroneckerPolynomial k p l τ) := by
  obtain ⟨e, he⟩ := hecke_matrix_right_mul_perm l hl g
  change _ = rename (Option.map (modularVectorEquiv p g)) _
  simp only [kroneckerPolynomial]
  rw [map_sub (rename (R := ℂ) (Option.map (modularVectorEquiv p g))),
    map_mul (rename (R := ℂ) (Option.map (modularVectorEquiv p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X, Option.map_none, map_sum,
      ← sum_nonzero_modular_vector_equiv p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X, rename_C, Option.map_some,
      modular_vector_equiv_apply]
    congr 2
    rw [hecke_action_smul_of_matrix_eq hl.pos hγ, Matrix.mulVec_mulVec, ← matrix_map_zmod_mul, hγ,
      matrix_map_zmod_mul, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X, Option.map_none,
        map_sum, ← sum_nonzero_modular_vector_equiv p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X, rename_C,
        Option.map_some, modular_vector_equiv_apply]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (modularVectorEquiv p g))),
        map_pow (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X,
        Option.map_none, map_sum, ← sum_nonzero_modular_vector_equiv p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (modularVectorEquiv p g))),
        map_pow (rename (R := ℂ) (Option.map (modularVectorEquiv p g))), rename_X,
        rename_C, Option.map_some, modular_vector_equiv_apply, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end ArithmeticResults
