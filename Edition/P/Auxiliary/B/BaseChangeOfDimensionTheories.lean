/- Reading edition
Defines base change of dimension theories along algebraic field extensions, proves
existence, compatibility with block sums and stacking, and unique extension of
dimension-preserving maps and group actions.
-/

module

public import P.Auxiliary.A.ApproximationClosureDimensionTheory
public import P.Auxiliary.U.UltraproductsOfDimensionTheories
import P.Auxiliary.E.ExtendedMeasuredSystem
import P.Auxiliary.V.ValuedLatticeHomExtension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure FiniteRankModel.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteRankModel.{u} K)
    (N : FiniteRankModel.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  hDimPreserved : ∀ ι [Fintype ι] A, FiniteRankModel.size2 (app ι A) = FiniteRankModel.size2 A
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.comap2 t) = (app κ B).comap2 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FiniteRankModel.size2 (M := N) ((app ι A).map (t.map F.val)) = FiniteRankModel.size2 (M := M)
      ((SubmoduleModel.Sub.stack fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), ValuedLattice.dist2 B ((app κ A).map t) < ε

private theorem dist_lt_of_rel_sum_lt {R : Type} [CommRing R] {N : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : ValuedLattice.dist2 C X < ε := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ← FiniteRankModel.rel_toReal, ← FiniteRankModel.rel_toReal, add_comm,
    ← ENNReal.toReal_add (FiniteRankModel.rel_ne_top _ _) (FiniteRankModel.rel_ne_top _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem FiniteRankModel.exists_algebraic_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : FiniteRankModel.{u} K) :
    ∃ N : FiniteRankModel.{u} K', Nonempty (FiniteRankModel.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := MeasuredSystem.exists_dense_strict_completion (ScalarExtension.extendedMeasuredSystem K' M)
  have hfin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    rw [← SubmoduleModel.Hom.app_top φ (ι := Unit), ← SubmoduleModel.Hom.app_bot φ (ι := Unit), hrel]
    exact ScalarExtension.rel_ne_top _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (ScalarExtension.extendScalarsLatticeHom K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← SubmoduleModel.Hom.app_bot φ (ι := ι), hrel]
    exact ScalarExtension.rel_bot_scalar_extension_eq_dim A
  · intro ι κ _ _ t A
    simp [ScalarExtension.scalar_extension_hom_map, φ.mapComm]
  · intro ι κ _ _ t C
    simp [ScalarExtension.scalar_extension_hom_comap, φ.comapComm]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.mapComm, ← SubmoduleModel.Hom.app_bot φ (ι := κ), hrel]
    exact ScalarExtension.card_mul_rel_bot_map_eq_dim b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := ScalarExtension.exists_map_scalar_extension_eq S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.mapComm]
    exact dist_lt_of_rel_sum_lt hS

namespace FiniteRankModel.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FiniteRankModel.{u} K} {N N' : FiniteRankModel.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem app_prod (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.blockSum C) = (B.app ι A).blockSum (B.app κ C) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, InfHomClass.map_inf, B.comapComm, B.comapComm, selection_map, selection_map,
    ← SubmoduleModel.Sub.prod_eq_inf_comap]

theorem app_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (SubmoduleModel.Sub.stack A) = SubmoduleModel.Sub.stack fun j => B.app ι (A j) := by
  simp only [SubmoduleModel.Sub.pi_eq_finset_inf_comap, map_finset_inf, Function.comp_def, B.comapComm, selection_map]

variable [Algebra.IsAlgebraic K K']

private theorem map_dim_eq_of_intermediate_fields (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      size2 (M := M) ((SubmoduleModel.Sub.stack fun _ : Fin n => A).map (ScalarExtension.restrictMatrix b s)) =
        size2 (M := M') ((SubmoduleModel.Sub.stack fun _ : Fin n => A').map (ScalarExtension.restrictMatrix b s))) :
    size2 (M := N) ((B.app ι A).map t) = size2 (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := ScalarExtension.exists_finite_field_lift_matrix t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (ScalarExtension.card_slotIndex b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem base_change_preserves_dim_congr (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U (a i))) =
      size2 (M := M') (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U (a i)))) =
      size2 (M := N') (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [FiniteRankModel.iSup_scaled_eq_map, FiniteRankModel.iSup_scaled_eq_map, ← B.app_pi, ← B'.app_pi]
  refine map_dim_eq_of_intermediate_fields B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [ScalarExtension.map_stack_restrict_matrix_eq_iSup, ScalarExtension.map_stack_restrict_matrix_eq_iSup]
  exact h (ScalarExtension.restrictMatrix b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U (a i))) =
      size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U (a i)))) =
      size2 (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.base_change_preserves_dim_congr B U U' h t a

theorem exists_unique_lift_preserving_dim (B' : BaseChange M' N') (ψ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hψ : PreservesDim ψ) :
    ∃! χ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have hPOnApps (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → size2 C' = size2 C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (map_dim_eq_of_intermediate_fields B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.app_pi, ← ψ.mapComm]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.blockSum A₂, Matrix.fromCols t₁ t₂,
      by rw [B.app_prod, SubmoduleModel.Sub.map_blockSum_fromCols],
      by rw [ψ.app_prod, B'.app_prod, SubmoduleModel.Sub.map_blockSum_fromCols]⟩
  have hMatrixCompat {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, SubmoduleModel.Sub.map_map2 _ _ _, SubmoduleModel.Sub.map_map2 _ _ _⟩
  have hMemProjectedSet (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ ValuedLattice.valClosure {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, hChiSpec⟩ := ScalarExtension.exists_dim_preserving_hom_of_dense hlg
    (fun ι _ => by simpa using hPOnApps ι ⊤) hsup hMatrixCompat hMemProjectedSet
  have hCommutes2 (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    hChiSpec ι _ _ (hPOnApps ι A)
  refine ⟨χ, ⟨hχ, hCommutes2⟩, fun χ' ⟨hχ', hCommutesPrime⟩ => SubmoduleModel.Hom.ext fun ι _ C => ValuedLattice.eq_of_valDist_eq_zero ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := ValuedLattice.valDist_triangle (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.dist2, χ'.mapComm, hCommutesPrime, ← hCommutes2, ← χ.mapComm, hχ.dist2, ValuedLattice.valDist_comm _ C] at h₁
  linarith

theorem exists_lifted_group_action {G : Type} [Group G] (a : GroupAction2 G M) :
    ∃ b : GroupAction2 G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.exists_unique_lift_preserving_dim B (a.hom g) (a.hom_preserves_rank g)
  choose χ hχ using fun g => (hE g).exists
  have hChiOne : χ 1 = SubmoduleModel.Hom.id2 N.toSubmoduleModel :=
    (hE 1).unique (hχ 1) ⟨PreservesDim.id2 N, fun ι _ A => by rw [SubmoduleModel.Hom.id_app2, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [SubmoduleModel.Hom.comp_app2, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [hChiOne, SubmoduleModel.Hom.id_app2], fun g h ι _ A => by
    rw [hmul, SubmoduleModel.Hom.comp_app2]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end FiniteRankModel.BaseChange

end AuxiliaryTheory
