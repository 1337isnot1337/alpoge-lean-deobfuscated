/- Reading edition
Forms the monoid of nonzero ideals coprime to a modulus, quotients it by the ray-norm
relation, identifies its cardinality with the ray-norm index, and shows cancellation and
surjectivity of the class map.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormRelationEquivalence

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def coprimeNonzeroIdeals : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => coprime_nonzero_mul ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact top_nonzero_coprime m

def rayNormCon : Con (coprimeNonzeroIdeals K m) where
  r I J := rayNormRelation K M m I.1 J.1
  iseqv := ⟨fun I => rayNormRelation_refl I.1, fun h => rayNormRelation_symm h,
    fun h₁ h₂ => rayNormRelation_trans h₁ h₂⟩
  mul' := fun h h' => rayNormRelation_mul h h'

abbrev RayNormQuotient : Type := (rayNormCon K M m).Quotient

variable {K M m}

def rayClassMk {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : RayNormQuotient K M m :=
  (rayNormCon K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem card_rayNormQuotient_eq_index : Nat.card (RayNormQuotient K M m) = rayNormQuotientCard K M m := by
  unfold rayNormQuotientCard
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem isCancelMul_rayNormQuotient : IsCancelMul (RayNormQuotient K M m) := by
  have hl : ∀ a b c : RayNormQuotient K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : rayNormRelation K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact rayNormRelation_cancel_right x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem rayClassMk_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) :
    rayClassMk (M := M) hI = rayClassMk hIndexJ ↔ rayNormRelation K M m I J := by
  exact (rayNormCon K M m).eq

theorem rayClassMk_eq_of_rel {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) :
    rayClassMk (M := M) (coprime_nonzero_mul hI hIndexJ) = rayClassMk hI * rayClassMk hIndexJ := by
  unfold rayClassMk
  rw [← map_mul]
  rfl

theorem rayClassMk_one : rayClassMk (M := M) (top_nonzero_coprime m) = 1 := by
  unfold rayClassMk
  rw [← map_one ((rayNormCon K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem exists_rayClassMk_eq (x : RayNormQuotient K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), rayClassMk hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end ResidueRing

end RayNormReciprocity

end Deduction2
