/- Reading edition
Splits vectors into their first coordinate and tail to prove that the local preimage index
of a scalar block diagonal matrix factors multiplicatively.
-/

import P.Arithmetic.L.LocalMatrixIndexReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace LocalIndexBlockProduct

theorem relIndex_prod_eq_mul {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def finSuccEquiv2 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem scalar_block_mulVec_zero (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (scalarBlockDiagonal d B *ᵥ a) 0 = d * a 0 := by
  simp [scalarBlockDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem scalar_block_mulVec_succ (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (scalarBlockDiagonal d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [scalarBlockDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem local_integral_vectors_eq_comap_prod (w : FinitePlace F) :
    localIntegralVectors (n + 1) w = ((localIntegralVectors 1 w).prod (localIntegralVectors n w)).comap (finSuccEquiv2 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem local_preimage_block_eq_comap_prod (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    localIntegralPreimage w (scalarBlockDiagonal d B) =
      ((localIntegralPreimage w !![d]).prod (localIntegralPreimage w B)).comap (finSuccEquiv2 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((scalarBlockDiagonal d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, scalar_block_mulVec_zero, scalar_block_mulVec_succ]
  simp [Matrix.mulVec, dotProduct]

end LocalIndexBlockProduct

theorem local_index_block_product : LocalIndexBlockProduct := by
  intro F _ _ n w d B
  unfold localPreimageIndex
  change (localIntegralVectors (n + 1) w).relIndex (localIntegralPreimage w (scalarBlockDiagonal d B)) =
    (localIntegralVectors 1 w).relIndex (localIntegralPreimage w !![d]) * (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
  rw [LocalIndexBlockProduct.local_integral_vectors_eq_comap_prod, LocalIndexBlockProduct.local_preimage_block_eq_comap_prod,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (LocalIndexBlockProduct.finSuccEquiv2 F n).symm.injective,
    LocalIndexBlockProduct.relIndex_prod_eq_mul]

end ArithmeticCore.FixedDegree2
