/- Reading edition
Defines the codimension profile of a subobject as total dimension minus its dimension.
Proves antitonicity, behaviour under matrix maps, additivity over products and a summed
comparison inequality across indexed families.
-/

module
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def codim2 (A : M.Sub ι) : ℝ := size2 (⊤ : M.Sub ι) - size2 A

theorem codim_antitone {A B : M.Sub ι} (h : A ≤ B) : codim2 B ≤ codim2 A :=
  sub_le_sub_left (FiniteRankModel.dim_strictMono.monotone h) _

theorem codim_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    codim2 (M := M) (B.comap2 t) = codim2 B - codim2 (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [FiniteRankModel.rel_toReal, FiniteRankModel.rel_toReal] at h
  simp only [ValuedLattice.rel, val_eq_dim, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [codim2]
  linarith

private theorem codimProfile_map_le_of_map_top (J : Matrix κ' κ K) (jet_block_map_eq_top : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    codim2 (C.map J) ≤ codim2 C := by
  have h1 := FiniteRankModel.dim_eq_map_add_ker J (⊤ : M.Sub κ)
  have h2 := FiniteRankModel.dim_eq_map_add_ker J C
  have h3 := FiniteRankModel.dim_strictMono.monotone (inf_le_inf_right (SubmoduleModel.Sub.comap2 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [jet_block_map_eq_top] at h1
  simp only [codim2]
  linarith

theorem codim_difference_le_of_surjective {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (jet_block_map_eq_top : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    codim2 B' - codim2 (M := M) (B'.comap2 t') ≤ codim2 B - codim2 (M := M) (B.comap2 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [SubmoduleModel.Sub.map_sup2]
    exact sup_le_sup ht hB
  have := (codim_antitone hC).trans (codimProfile_map_le_of_map_top J jet_block_map_eq_top _)
  rw [codim_comap t B, codim_comap t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem codim_block_product (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    codim2 (Truncation.blockProduct f A) = ∑ j, codim2 (A j) := by
  have htop : Truncation.blockProduct f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [Truncation.blockProduct, SubmoduleModel.Sub.comap_top2, iInf_top]
  have h := Truncation.dim_blockProduct_eq_sum hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [codim2, Finset.sum_sub_distrib, h, Truncation.dim_blockProduct_eq_sum hf A]

theorem codim_stack (A : J → M.Sub ι) : codim2 (M := M) (SubmoduleModel.Sub.stack A) = ∑ j, codim2 (A j) := by
  simp only [codim2, FiniteRankModel.dim_prod, Finset.sum_sub_distrib, FiniteRankModel.dim_top, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem sum_intersection_defects_le {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, codim2 (B x v) - codim2 (⨅ v, B x v)) ≤ ∑ l, codim2 (E l) - codim2 (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      act2 M.W J' z ((s, v), x) = act2 M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [arithmeticAction_apply, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hInvEq : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have jet_block_map_eq_top : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (SubmoduleModel.Sub.le_iff_pointwise.2 fun y _ => ⟨act2 M.W S' y, trivial, by rw [arithmeticAction_comp_apply, hInvEq, arithmeticAction_one_apply]⟩)
  have ht : map J' (map (selectionMatrix K Prod.fst) (⊤ : M.Sub ι)) ≤ map (selectionMatrix K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => act2 M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [arithmeticAction_selection_apply, hJ', Function.comp_apply]
  have hB' : (SubmoduleModel.Sub.stack E).map J' ≤ SubmoduleModel.Sub.stack fun x => SubmoduleModel.Sub.stack (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine SubmoduleModel.Sub.mem_pi2.2 fun x => SubmoduleModel.Sub.mem_pi2.2 fun v => ?_
    have := SubmoduleModel.Sub.le_iff_pointwise.1 (hB x v) ⟨_, SubmoduleModel.Sub.mem_pi2.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (SubmoduleModel.Sub.stack E).comap2 (selectionMatrix K Prod.fst) = ⨅ l, E l := SubmoduleModel.Sub.ext fun z => by
    simp only [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2, Truncation.mem_iInf_iff, Function.comp_apply]
  have h2 : (SubmoduleModel.Sub.stack fun x => SubmoduleModel.Sub.stack (B x)).comap2 (selectionMatrix K fun q : (τ × V) × X => (q.1.1, q.2)) =
      SubmoduleModel.Sub.stack fun x => ⨅ v, B x v := SubmoduleModel.Sub.ext fun z => by
    simp only [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2, Truncation.mem_iInf_iff, Function.comp_apply]
  have key := codim_difference_le_of_surjective jet_block_map_eq_top ht hB'
  rw [h1, h2] at key
  simp only [codim_stack] at key
  rw [Finset.sum_sub_distrib]
  linarith

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
