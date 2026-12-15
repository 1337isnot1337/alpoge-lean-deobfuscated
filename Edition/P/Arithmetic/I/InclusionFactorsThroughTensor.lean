/- Reading edition
Shows that a model inclusion factors through the product map of a tensor product of
algebras, then uses this factorization to derive the stated consequence of the standard
package.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem inclusion_factors_through_tensor : SectionEmbeddingStep := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [BaseChangeData.iota_tmul]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have hInj : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have hTensorInj := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap hInj
  have hinj : Function.Injective Q.ι := fun s t h => hTensorInj (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have hjMem : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ riemannRochSpace2 k (n • X.K + 0) := hq
    have h1 := (hC.spaceMono k F _ _).1 hq'
    show Q.j q ∈ riemannRochSpace2 Q.Φ (n • Q.Y.K + 0)
    refine (hC.spaceMono Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.slot_optional_label_card_le P' with ⟨P, hP⟩ | hNone4
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases hqZero12 : q = 0
      · left; rw [hqZero12, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left hqZero12
    · have hK0 := ((hK k F X hg Q).2 P' hNone4).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact hNone4 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine box_induction_on (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [BaseChangeData.iota_tmul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hjMem n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.finiteDim k F _
    set basisR := Module.finBasis k (X.R n 0) with hProdNe3
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (basisR l : F) with hvDef
    have hvIndep : LinearIndependent k v := basisR.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hTwoLe27 l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) hvIndep
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← hTwoLe27, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have hSpanEq : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (basisR.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (basisR l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact hjMem n q hq)
    have hFinDim : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.finiteDim Q.Φ Q.G _
    have hTwoLe27 : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).indexWeight = n * (2 * genus2 k F - 2) := by
      rw [add_zero, degree_zsmul2, hC.degreeAdd Q.Φ Q.G Q.Y, Q.genus_eq]
    have d2 : (n • X.K + 0).indexWeight = n * (2 * genus2 k F - 2) := by
      rw [add_zero, degree_zsmul2, hC.degreeAdd k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * genus2 k F - 2) + 1 - genus2 k F := by
      have := hC.weightData Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.genus_eq]; nlinarith)
      rw [d1, Q.genus_eq] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * genus2 k F - 2) + 1 - genus2 k F := by
      have := hC.weightData k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [hSpanEq, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end ArithmeticCore.ValuedFunctionFields.riemannRoch
