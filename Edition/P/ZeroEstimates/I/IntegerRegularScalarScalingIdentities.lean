/- Reading edition
Identifies integer scalar multiplication under the regular representation with diagonal
integer scaling, evaluates it on closed submodules via the prime valuation shift, and
verifies the unit action.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem reg_intCast_smul_one [DecidableEq D] (q : ℤ) :
    reg2 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [reg2, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem regSmul_intCast_eq_padic_shift {P : Nat.Primes} (hT : T.isPadicScaling P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : regSmul T ω (q : O) S = T.scale2 (padicValInt P q) S := by
  classical
  unfold regSmul regMap
  rw [reg_intCast_smul_one ω q]
  exact hT S hS q hq

theorem regSmul_one2 (S : T.Sub (κ × D)) : regSmul T ω (1 : O) S = S := by
  classical
  unfold regSmul regMap
  have h := reg_intCast_smul_one (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact SubmoduleModel.Sub.map_one2 S

end ZeroEstimates.Field
