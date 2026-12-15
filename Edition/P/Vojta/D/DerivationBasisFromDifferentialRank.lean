/- Reading edition
Identifies k-derivations with ℚ-derivations of K when k is a number field, and uses finite
rank of Kähler differentials to obtain a derivation basis of matching size.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private lemma derivation_algebra_map_eq_zero2 (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : IsSeparable ℚ c := Algebra.IsSeparable.isSeparable ℚ c
  have h1 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  have h3 := congrArg δ h1
  rw [Derivation.map_aeval, map_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left h2

private noncomputable def derivationOverBaseField (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    rw [Algebra.smul_def, δ.leibniz, derivation_algebra_map_eq_zero2, smul_zero, add_zero]
    simp [Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

private noncomputable def derivationRestrictEquiv : Derivation k K K ≃ₗ[K] Derivation ℚ K K where
  toFun d := d.restrictScalars ℚ
  invFun := derivationOverBaseField
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

theorem derivation_basis_exists : DerivationBasisExists := by
  intro k K _ _ _ _ _ n hn
  have : Module.Finite K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
  have hfin : Module.finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
  exact ⟨(Module.finBasisOfFinrankEq K Ω[K⁄k] hfin).dualBasis.map
    ((KaehlerDifferential.linearMapEquivDerivation k K).trans derivationRestrictEquiv)⟩

end ArithmeticCore.V.SchemeSetting2
