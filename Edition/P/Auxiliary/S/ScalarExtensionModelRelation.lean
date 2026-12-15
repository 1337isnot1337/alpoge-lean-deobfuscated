/- Reading edition
Defines the coordinatewise scalar extension of a submodule and a relation linking extended
submodules to finite field models, proving it is unique, monotone and compatible with
lattice operations and matrices.
-/

module

public import P.Auxiliary.S.ScalarExtensionCoordinates

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def quarterMin (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coord2 l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, coord_smul] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem one_mem_scalar_extension {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    one2 K' x ∈ quarterMin K' A := fun l => by simpa [one2, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem one_tmul_mulVec_comm (t : Matrix κ ι K) (x : ι → W) :
    one2 K' (act2 W t x) = act2 (K' ⊗[K] W) (t.map (algebraMap K K')) (one2 K' x) := by
  funext k
  simp [one2, arithmeticAction_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem coord_mulVec_map_comm (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => coord2 l (act2 _ (t.map (algebraMap K K')) z k)) = act2 W t fun i => coord2 l (z i) := by
  funext k
  simp [arithmeticAction_apply, map_sum, algebraMap_smul]

private theorem mem_of_forall_coord_one_tmul_mem {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, one2 K' (fun i => coord2 l (y i)) ∈ S) : y ∈ S := by
  refine mem_of_forall_inj_ret_mem (Module.Basis.singleton Unit K) fun π => ?_
  convert h (tripleForm (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, one2, ret]

private theorem mem_stack_iff {M : SubmoduleModel.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.stack A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.stack, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure EvalHeightRestricts {M : SubmoduleModel.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  injMem : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, ret b π y ∈ X.1

namespace EvalHeightRestricts
section PP
variable {M : SubmoduleModel.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem app_le_app_iff (h : EvalHeightRestricts b S X) (h' : EvalHeightRestricts b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := exists_linear_map_one F K'
  exact ⟨fun hS x hx => ret_inj b π hπ x ▸ h'.ret_mem _ (hS (h.injMem x hx)) π,
    fun hX y hy => mem_of_forall_inj_ret_mem b fun π => h'.injMem _ (hX (h.ret_mem y hy π))⟩

theorem eq_of_compatible (h : EvalHeightRestricts b S X) (h' : EvalHeightRestricts b S' X) : S = S' :=
  le_antisymm ((h.app_le_app_iff h').2 le_rfl) ((h'.app_le_app_iff h).2 le_rfl)

theorem values_unique (h : EvalHeightRestricts b S X) (h' : EvalHeightRestricts b S X') : X = X' :=
  le_antisymm ((h.app_le_app_iff h').1 le_rfl) ((h'.app_le_app_iff h).1 le_rfl)

theorem map_const_bot (b : Module.Basis n K F) : EvalHeightRestricts b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, inj_zero],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, ret_zero]⟩

theorem inf2 (h : EvalHeightRestricts b S X) (h' : EvalHeightRestricts b S' X') : EvalHeightRestricts b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.injMem x hx.1, h'.injMem x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem sup2 (h : EvalHeightRestricts b S X) (h' : EvalHeightRestricts b S' X') : EvalHeightRestricts b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact injective_reindexed_block_mulVec (K' := K') b a a' ▸ Submodule.add_mem_sup (h.injMem a ha) (h'.injMem a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact ret_add b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : EvalHeightRestricts b S X) (t : Matrix κ ι F) :
    EvalHeightRestricts b (S.map (act2 _ (t.map (algebraMap F K')))) (X.map (restrictMatrix b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact inj_restrict_matrix_action (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.injMem x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact ret_matrix_action b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem comap2 (h : EvalHeightRestricts b T Y) (t : Matrix κ ι F) :
    EvalHeightRestricts b (T.comap (act2 _ (t.map (algebraMap F K')))) (Y.comap2 (restrictMatrix b t)) :=
  ⟨fun x hx => (inj_restrict_matrix_action (K' := K') b t x ▸ h.injMem _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (ret_matrix_action b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem quarterMin (b : Module.Basis n K F) (A : M.Sub ι) :
    EvalHeightRestricts b (quarterMin K' A.1) (Sub.stack fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (mem_stack_iff.1 hx m),
   fun y hy π => mem_stack_iff.2 fun j => hy (tripleForm b π j)⟩

theorem eq_map_scalar_extension_inj_matrix [DecidableEq ι] (h : EvalHeightRestricts b S X) :
    S = (ScalarExtension.quarterMin K' X.1).map (act2 _ ((injMatrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_forall_inj_ret_mem b fun π => inj_matrix_action_one (K' := K') b
    (ret b π y) ▸ Submodule.mem_map_of_mem (one_mem_scalar_extension (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine mem_of_forall_inj_ret_mem b fun π => ?_
  rw [ret_matrix_action, inj_restrict_matrix_action, inj_eq_sum_smul_one, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, inj_matrix_action_one]
  exact S.smul_mem _ (h.injMem _ (mem_stack_iff.1 ((EvalHeightRestricts.quarterMin b X).ret_mem z hz π) l))
end PP

theorem up {M : FiniteRankModel.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : EvalHeightRestricts b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), EvalHeightRestricts c S Y ∧
      Fintype.card n * FiniteRankModel.size2 Y = Fintype.card m * FiniteRankModel.size2 X := by
  classical
  have hX := h.values_unique (h.eq_map_scalar_extension_inj_matrix ▸ (EvalHeightRestricts.quarterMin (K' := K') b X).map (injMatrix b ι))
  refine ⟨(Sub.stack fun _ : m => X).map (restrictMatrix c ((injMatrix b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.eq_map_scalar_extension_inj_matrix] using
      (EvalHeightRestricts.quarterMin (K' := K') c X).map ((injMatrix b ι).map φ)
  · rw [card_mul_dim_restrict_matrix_embed φ b c (injMatrix b ι) X, ← hX]
end EvalHeightRestricts

section GaloisTransferData
variable {M : SubmoduleModel.{u} K}

theorem scalar_extension_inf (A B : M.Sub ι) : quarterMin K' (A ⊓ B).1 = quarterMin K' A.1 ⊓ quarterMin K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem scalar_extension_top : quarterMin K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem scalar_extension_bot : quarterMin K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => mem_of_forall_coord_one_tmul_mem fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, one2]

theorem scalar_extension_sup (A B : M.Sub ι) : quarterMin K' (A ⊔ B).1 = quarterMin K' A.1 ⊔ quarterMin K' B.1 := by
  refine le_antisymm (fun y hy => mem_of_forall_coord_one_tmul_mem fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show one2 K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (one_mem_scalar_extension ha) (one_mem_scalar_extension ha')

theorem scalar_extension_map (t : Matrix κ ι K) (A : M.Sub ι) :
    quarterMin K' (A.map t).1 = (quarterMin K' A.1).map (act2 _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => mem_of_forall_coord_one_tmul_mem fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ one_tmul_mulVec_comm (K' := K') t a ▸ Submodule.mem_map_of_mem (one_mem_scalar_extension ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact coord_mulVec_map_comm l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem scalar_extension_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    quarterMin K' (B.comap2 t).1 = (quarterMin K' B.1).comap (act2 _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [coord_mulVec_map_comm]; rfl
end GaloisTransferData

end AuxiliaryTheory.ScalarExtension
