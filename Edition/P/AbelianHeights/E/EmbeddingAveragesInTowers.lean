/- Reading edition
Counts complex embeddings of a finite extension restricting to a given embedding of the
base, and deduces that normalized embedding averages are unchanged when pulled back along
the extension.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions
public import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField Module

namespace formHeightBaseChangeInvariant

variable {K L : Type} [Field K] [Field L]

public theorem exists_common_support [Algebra K L] [NumberField K] [NumberField L] {L₁ : Type} [Field L₁]
    [NumberField L₁] (a : K →+* L₁) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (i : L →+* L₂)
      (i₁ : L₁ →+* L₂), i.comp (algebraMap K L) = i₁.comp a := by
  letI : Algebra K (AlgebraicClosure L₁) := ((algebraMap L₁ (AlgebraicClosure L₁)).comp a).toAlgebra
  let σ : L →ₐ[K] AlgebraicClosure L₁ := IsAlgClosed.lift
  let sigmaHom := σ.toRingHom.toRatAlgHom
  let closureMap := (algebraMap L₁ (AlgebraicClosure L₁)).toRatAlgHom
  haveI : FiniteDimensional ℚ sigmaHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField sigmaHom).toLinearEquiv
  haveI : FiniteDimensional ℚ closureMap.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField closureMap).toLinearEquiv
  let F := sigmaHom.fieldRange ⊔ closureMap.fieldRange
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance,
    σ.toRingHom.codRestrict F.toSubfield fun x => (le_sup_left : sigmaHom.fieldRange ≤ F) ⟨x, rfl⟩,
    (algebraMap L₁ (AlgebraicClosure L₁)).codRestrict F.toSubfield
      fun x => (le_sup_right : closureMap.fieldRange ≤ F) ⟨x, rfl⟩, ?_⟩
  ext x
  exact σ.commutes x

theorem card_embeddings_over_eq_finrank [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    (t : K →+* ℂ) :
    Nat.card {s : L →+* ℂ // s.comp (algebraMap K L) = t} = finrank K L := by
  letI : Algebra K ℂ := t.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s => { s.1 with commutes' := fun x => congrArg (· x) s.2 }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public theorem avg_sum_embeddings_comp_eq [Algebra K L] [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] (F : (K →+* ℂ) → ℝ) :
    (∑ s : L →+* ℂ, F (s.comp (algebraMap K L))) / finrank ℚ L = (∑ t, F t) / finrank ℚ K := by
  classical
  have hsum : ∑ s : L →+* ℂ, F (s.comp (algebraMap K L)) = finrank K L * ∑ t, F t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) fun s hs => by rw [(Finset.mem_filter.1 hs).2],
      Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_embeddings_over_eq_finrank,
      nsmul_eq_mul]
  have hFinrankNe : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    mul_div_mul_left _ _ hFinrankNe]

end formHeightBaseChangeInvariant

end ArithmeticCore.AbelianHeights2.Neron2
