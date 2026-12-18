/- Reading edition
Defines scalarExtend by testing all K-linear functionals on K′. BasisCompatible relates
a submodule over K′ to its coordinates in a basis of an intermediate field. Proves order
correspondence, dimension scaling and compatibility with lattice and matrix operations.
-/

module

public import P.Auxiliary.T.TensorCoordinatesAndRetractions

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open SubmoduleModel
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def scalarExtend (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coord2 l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coord_smul] using hy _

omit [Fintype ι] in
theorem one_mem_scalar_extension {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    one2 K' x ∈ scalarExtend K' A := fun l => by simp only [one2, coord_tmul]; exact A.smul_mem (l 1) hx

structure BasisCompatible {M : SubmoduleModel.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  inj_mem : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, ret b π y ∈ X.1

namespace BasisCompatible
section PP
variable {M : SubmoduleModel.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem le_iff_le (h : BasisCompatible b S X) (h' : BasisCompatible b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => mem_of_forall_inj_ret_mem b fun π => h'.inj_mem _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := exists_linear_map_one F K'
  rw [← ret_inj b π hπ x]
  exact h'.ret_mem _ (l (h.inj_mem x hx)) π

theorem eq_of_compatible (h : BasisCompatible b S X) (h' : BasisCompatible b S' X) : S = S' :=
  le_antisymm ((h.le_iff_le h').2 le_rfl) ((h'.le_iff_le h).2 le_rfl)

theorem values_unique (h : BasisCompatible b S X) (h' : BasisCompatible b S X') : X = X' :=
  le_antisymm ((h.le_iff_le h').1 le_rfl) ((h'.le_iff_le h).1 le_rfl)

theorem bot (b : Module.Basis n K F) : BasisCompatible b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.mem_bot2.1 hx, inj_zero]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, ret_zero]; exact zero_mem _⟩

theorem inf2 (h : BasisCompatible b S X) (h' : BasisCompatible b S' X') : BasisCompatible b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.inj_mem x hx.1, h'.inj_mem x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem sup2 (h : BasisCompatible b S X) (h' : BasisCompatible b S' X') : BasisCompatible b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.mem_sup2.1 hx
    rw [inj_add]
    exact Submodule.add_mem_sup (h.inj_mem a ha) (h'.inj_mem a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [ret_add]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : BasisCompatible b S X) (t : Matrix κ ι F) :
    BasisCompatible b (S.map (matrixAction _ (t.map (algebraMap F K')))) (X.map (restrictMatrix b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.inj_mem x hx, (inj_restrict_matrix_action b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (ret_matrix_action b π t y).symm⟩

theorem comap2 (h : BasisCompatible b T Y) (t : Matrix κ ι F) :
    BasisCompatible b (T.comap (matrixAction _ (t.map (algebraMap F K')))) (Y.comap2 (restrictMatrix b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← inj_restrict_matrix_action]; exact h.inj_mem _ hx,
    fun y hy π => by rw [Sub.mem_comap2, ← ret_matrix_action]; exact h.ret_mem _ hy π⟩

theorem scalarExtend_stack (b : Module.Basis n K F) (A : M.Sub ι) : BasisCompatible b (scalarExtend K' A.1) (Sub.stack fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.mem_pi2.2 fun l => hy (coordForm b π l)⟩
  rw [inj_eq_sum_smul_one]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (one_mem_scalar_extension (Sub.mem_pi2.1 hx l))

theorem eq_map_scalar_extension_inj_matrix [DecidableEq ι] (h : BasisCompatible b S X) :
    S = (ScalarExtension.scalarExtend K' X.1).map (matrixAction _ ((injMatrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_forall_inj_ret_mem b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, one_mem_scalar_extension (h.ret_mem y hy π), inj_matrix_action_one b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => mem_of_forall_inj_ret_mem b fun π => ?_
    rw [inj_eq_sum_smul_one]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, inj_matrix_action_one]
    exact h.inj_mem _ (hy (coordForm b π l))
end PP

theorem up {M : FiniteRankModel.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : BasisCompatible b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), BasisCompatible c S Y ∧ Fintype.card n * FiniteRankModel.relativeDimension Y = Fintype.card m * FiniteRankModel.relativeDimension X := by
  classical
  have hX : (Sub.stack fun _ : n => X).map (restrictMatrix b (injMatrix b ι)) = X :=
    ((scalarExtend_stack b X).map (injMatrix b ι)).values_unique (by rwa [← h.eq_map_scalar_extension_inj_matrix])
  have e : ((injMatrix b ι).map φ).map (algebraMap E K') = (injMatrix b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (scalarExtend_stack (K' := K') c X).map ((injMatrix b ι).map φ)
  rw [e, ← h.eq_map_scalar_extension_inj_matrix] at hY
  exact ⟨_, hY, by rw [card_mul_dim_restrict_matrix_embed φ b c, hX]⟩
end BasisCompatible

section SubmoduleSystems
variable {M : SubmoduleModel.{u} K}

theorem scalar_extension_inf (A B : M.Sub ι) : scalarExtend K' (A ⊓ B).1 = scalarExtend K' A.1 ⊓ scalarExtend K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem scalar_extension_top : scalarExtend K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem scalar_extension_bot : scalarExtend K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := BasisCompatible.scalarExtend_stack (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.pi_bot] at h
  exact h.eq_of_compatible (.bot _)

theorem scalar_extension_sup (A B : M.Sub ι) : scalarExtend K' (A ⊔ B).1 = scalarExtend K' A.1 ⊔ scalarExtend K' B.1 := by
  have h := BasisCompatible.scalarExtend_stack (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.pi_sup] at h
  exact h.eq_of_compatible ((BasisCompatible.scalarExtend_stack _ A).sup2 (.scalarExtend_stack _ B))

theorem scalar_extension_map (t : Matrix κ ι K) (A : M.Sub ι) :
    scalarExtend K' (A.map t).1 = (scalarExtend K' A.1).map (matrixAction _ (t.map (algebraMap K K'))) := by
  have h := (BasisCompatible.scalarExtend_stack (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [restrict_matrix_algebra_map, map_stack_block_diagonal] at h
  exact (BasisCompatible.scalarExtend_stack _ _).eq_of_compatible h

theorem scalar_extension_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    scalarExtend K' (B.comap2 t).1 = (scalarExtend K' B.1).comap (matrixAction _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [matrixAction_apply]
end SubmoduleSystems

end AuxiliaryTheory.ScalarExtension
