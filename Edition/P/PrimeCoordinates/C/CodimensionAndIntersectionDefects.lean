/- Reading edition
Derives codimension formulas for inverse images and block products, then bounds the
combined intersection defects of projected families by the original intersection defect.
-/

module

public import P.Auxiliary.C.CoordinateBlockSubmoduleDimensions

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def codimProfile (A : M.Sub ι) : ℝ := size2 (⊤ : M.Sub ι) - size2 A

theorem codim_antitone {A B : M.Sub ι} (h : A ≤ B) : codimProfile B ≤ codimProfile A := sub_le_sub_left (dim_strictMono.monotone h) _

theorem codim_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    codimProfile (M := M) (B.comap2 t) = codimProfile B - codimProfile (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := dim_eq_map_add_ker t (⊤ : M.Sub ι)
  have h₂ := dim_eq_map_add_ker (M := M) t (B.comap2 t)
  have h₃ := dim_sup_add_dim_inf (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [map_comap_eq2, inf_eq_right.2 (comap_mono2 t bot_le)] at h₂
  simp only [codimProfile]
  linarith

theorem codim_difference_le_of_surjective {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (jet_block_map_eq_top : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    codimProfile B' - codimProfile (M := M) (B'.comap2 t') ≤ codimProfile B - codimProfile (M := M) (B.comap2 t) := by
  have h₁ := codim_comap (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : codimProfile (M := M) (comap2 J (map t' ⊤ ⊔ B')) ≤ codimProfile (M := M) (map t ⊤ ⊔ B) :=
    codim_antitone (map_le_iff_le_comap2.1 (by rw [SubmoduleModel.Sub.map_sup2]; exact sup_le_sup ht hB))
  rw [jet_block_map_eq_top, top_sup_eq, codimProfile.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [codim_comap, codim_comap t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem codim_block_product (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    codimProfile (PolynomialTruncation.blockProduct f A) = ∑ j, codimProfile (A j) := by
  have top : PolynomialTruncation.blockProduct f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (PolynomialTruncation.mem_blockProduct f).2 fun _ => mem_top2 _
  simp only [codimProfile, Finset.sum_sub_distrib]
  rw [← top, PolynomialTruncation.dim_blockProduct_eq_sum hf, PolynomialTruncation.dim_blockProduct_eq_sum hf]

theorem codim_stack (A : J → M.Sub ι) : codimProfile (M := M) (SubmoduleModel.Sub.stack A) = ∑ j, codimProfile (A j) := by
  have e : SubmoduleModel.Sub.stack A = PolynomialTruncation.blockProduct (fun j i => (i, j)) A :=
    ext2 fun _ => mem_pi2.trans (PolynomialTruncation.mem_blockProduct _).symm
  rw [e]
  exact codim_block_product ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sum_intersection_defects_le {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, codimProfile (B x v) - codimProfile (⨅ v, B x v)) ≤ ∑ l, codimProfile (E l) - codimProfile (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have hActionFiber (F : ι × L → M.W) (φ : X × V) :
      (fun j => act2 M.W 𝒥 F (j, φ)) = act2 M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, arithmeticAction_apply, Fintype.sum_prod_type]
  have key := codim_difference_le_of_surjective (M := M) (t := selectionMatrix K (Prod.fst : ι × L → ι))
    (t' := selectionMatrix K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := SubmoduleModel.Sub.stack E)
    (B' := SubmoduleModel.Sub.stack fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : comap2 (selectionMatrix K (Prod.fst : ι × L → ι)) (SubmoduleModel.Sub.stack E) = (⨅ l, E l : M.Sub ι) :=
      ext2 fun F => mem_comap_reindex.trans (mem_pi2.trans (PolynomialTruncation.mem_iInf_iff (x := F)).symm)
    have e' : comap2 (selectionMatrix K fun k : τ × X × V => (k.1, k.2.1)) (SubmoduleModel.Sub.stack fun φ : X × V => B φ.1 φ.2) =
        SubmoduleModel.Sub.stack fun x => (⨅ v, B x v : M.Sub τ) := ext2 fun _ => by
      simp only [mem_comap_reindex, mem_pi2, PolynomialTruncation.mem_iInf_iff, Prod.forall]
      rfl
    rwa [e, e', codim_stack, codim_stack, codim_stack, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine map_top_of_rightInverse (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine mem_map_reindex.2 ⟨fun k => act2 M.W (J k.2) F k.1, mem_top2 _, funext fun k => ?_⟩
    rw [arithmeticAction_selection_apply]
    exact (congrFun (hActionFiber (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact mem_pi2.2 fun φ => hActionFiber F φ ▸ hB φ.1 φ.2 ⟨_, mem_pi2.1 hF _, rfl⟩

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
