/- Reading edition
Interprets the linearized basis multiplication relations as a derivation and uses
separability to prove that every component vanishes.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module Polynomial IntermediateField

private theorem derivation_eq_zero_of_separable {F L : Type} [Field F] [Field L]
    [Algebra F L] [Algebra.IsSeparable F L] (δ : Derivation F L L) (x : L) : δ x = 0 := by
  have h := δ.map_aeval (minpoly F x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F x).aeval_derivative_ne_zero (minpoly.aeval F x))

private theorem aeval_mul_eq_gen_smul {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) (p : k[X])
    (x : K) : aeval t p * x = aeval (AdjoinSimple.gen k t) p • x := by
  rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem linearized_table_solution_eq_zero : TraceDerivationUniqueness := by
  intro k K _ _ _ _ 𝓑 v hWitness
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮𝓑.t⟯ := (algebraMap k⟮𝓑.t⟯ K).charZero
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  set δ : K →ₗ[k⟮𝓑.t⟯] K := 𝓑.ω.constr ℕ v with hδ
  have hω : ∀ l, δ (𝓑.ω l) = v l := fun l => 𝓑.ω.constr_basis ℕ v l
  have hMulAux10 : (LinearMap.mul k⟮𝓑.t⟯ K).compr₂ δ =
      (LinearMap.mul k⟮𝓑.t⟯ K).compl₂ δ + (LinearMap.mul k⟮𝓑.t⟯ K).flip.comp δ := by
    refine LinearMap.ext_basis 𝓑.ω 𝓑.ω fun l l' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', hω]
    rw [𝓑.mul_eq, map_sum]
    simp only [aeval_mul_eq_gen_smul, map_smul, hω]
    simp only [← aeval_mul_eq_gen_smul]
    rw [← hWitness l l']
    ring
  let D : Derivation k⟮𝓑.t⟯ K K := Derivation.mk' δ fun x y => by
    have := LinearMap.congr_fun₂ hMulAux10 x y
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply'] at this
    rw [this, smul_eq_mul, smul_eq_mul]
  funext l
  rw [← hω l]
  exact derivation_eq_zero_of_separable D (𝓑.ω l)

end ArithmeticResults.Curves2
