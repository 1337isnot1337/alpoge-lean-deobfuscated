/- Reading edition
Establishes existence of dimension theory base changes along algebraic field extensions
and proves unique lifting of dimension preserving homomorphisms and existence of lifted
group actions.
-/

module

public import P.Auxiliary.S.SubsystemGeneratedByClosure
public import P.Auxiliary.M.MeasuredSystemUltraproducts
import P.Auxiliary.M.MeasuredSystemsOverAlgebraicExtensions
import P.Auxiliary.E.ExtendingDenseLatticeRelations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure FiniteRankModel.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteRankModel.{u} K) (N : FiniteRankModel.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  hDimPreserved : ∀ ι [Fintype ι] A, FiniteRankModel.relativeDimension (app ι A) = FiniteRankModel.relativeDimension A
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.comap2 t) = (app κ B).comap2 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FiniteRankModel.relativeDimension (M := N) ((app ι A).map (t.map F.val)) = FiniteRankModel.relativeDimension (M := M)
      ((SubmoduleModel.Sub.stack fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    ValuedLattice.dist2 B ((app κ A).map t) < ε
theorem FiniteRankModel.exists_algebraic_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : FiniteRankModel.{u} K) : ∃ N : FiniteRankModel.{u} K', Nonempty (FiniteRankModel.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (ScalarExtension.extendedMeasuredSystem K' M).exists_dense_strict_completion
  have fin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, ← φ.app_bot, rel]
    exact ScalarExtension.rel_ne_top _ _
  obtain ⟨N, rfl⟩ : ∃ N' : FiniteRankModel.{u} K', N'.toStrictMeasuredSystem = N := ⟨⟨N, fin⟩, rfl⟩
  have hDimRel : ∀ ι [Fintype ι] S, relativeDimension (M := N) (φ.app ι S) = ((ScalarExtension.extendedMeasuredSystem K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.app_bot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (ScalarExtension.scalarExtensionHom K' M ι)
      hDimPreserved ι _ A := (hDimRel ι _).trans (ScalarExtension.rel_bot_scalar_extension_eq_dim A)
      mapComm t A := (congrArg _ (ScalarExtension.scalar_extension_hom_map t A)).trans (φ.mapComm _ _)
      comapComm t A := (congrArg _ (ScalarExtension.scalar_extension_hom_comap t A)).trans (φ.comapComm _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.mapComm, hDimRel]
    exact ScalarExtension.card_mul_rel_bot_map_eq_dim b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := ScalarExtension.exists_map_scalar_extension_eq S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.mapComm, ValuedLattice.valDist_eq_rel_add_rel, ← rel_toReal, ← rel_toReal,
      ← ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace FiniteRankModel.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FiniteRankModel.{u} K} {N N' : FiniteRankModel.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem app_prod (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.blockSum C) = (B.app ι A).blockSum (B.app κ C) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, InfHomClass.map_inf, B.comapComm, B.comapComm, selection_map, selection_map]
theorem app_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (SubmoduleModel.Sub.stack A) = SubmoduleModel.Sub.stack fun j => B.app ι (A j) := by
  simp only [SubmoduleModel.Sub.pi_eq_finset_inf_comap, map_finset_inf, Function.comp_def, B.comapComm, selection_map]
variable [Algebra.IsAlgebraic K K']
private theorem map_dim_eq_of_intermediate_fields (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      relativeDimension (M := M) ((SubmoduleModel.Sub.stack fun _ : Fin n => A).map (ScalarExtension.restrictMatrix b s)) =
        relativeDimension (M := M') ((SubmoduleModel.Sub.stack fun _ : Fin n => A').map (ScalarExtension.restrictMatrix b s))) :
    relativeDimension (M := N) ((B.app ι A).map t) = relativeDimension (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ScalarExtension.exists_finite_extension_lift_matrix t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (ScalarExtension.basis_card_pos b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem base_change_preserves_dim_congr (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U (a i))) =
      relativeDimension (M := M') (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    relativeDimension (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U (a i)))) =
      relativeDimension (M := N') (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [iSup_scaled_eq_map, iSup_scaled_eq_map, ← B.app_pi, ← B'.app_pi]
  refine B.map_dim_eq_of_intermediate_fields B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, ScalarExtension.map_stack_restrict_matrix_eq_iSup, ScalarExtension.map_stack_restrict_matrix_eq_iSup]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U (a i))) =
      relativeDimension (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    relativeDimension (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U (a i)))) =
      relativeDimension (M := N) (⨆ i, SubmoduleModel.Sub.mapVector (fun r => t r i) (B.app Unit (U' (a i)))) := B.base_change_preserves_dim_congr B U U' h t a
theorem exists_unique_lift_preserving_dim (B' : BaseChange M' N') (ψ : M.toSubmoduleModel.Hom M'.toSubmoduleModel) (hψ : PreservesDim ψ) :
    ∃! χ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ ValuedLattice.valClosure {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have mass_eq : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → relativeDimension T' = relativeDimension T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.map_dim_eq_of_intermediate_fields B _ _ t fun F n b s => ?_
    rw [← ψ.app_pi, ← ψ.mapComm, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.blockSum A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.app_prod, SubmoduleModel.Sub.map_blockSum_fromCols]
    · rw [ψ.app_prod, B'.app_prod, SubmoduleModel.Sub.map_blockSum_fromCols]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, SubmoduleModel.Sub.map_map2 .., SubmoduleModel.Sub.map_map2 ..⟩
  obtain ⟨χ, hχ, ext⟩ := ScalarExtension.exists_dim_preserving_hom_of_dense mass_eq top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (SubmoduleModel.Sub.map_one2 _).symm, (SubmoduleModel.Sub.map_one2 _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine SubmoduleModel.Hom.ext fun ι _ => ValuedLattice.eq_of_agree_on_dense (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.dist2 S T).le) (fun S T => (hχ.dist2 S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.mapComm, e]
theorem exists_lifted_group_action {G : Type} [Group G] (a : GroupAction2 G M) :
    ∃ b : GroupAction2 G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.exists_unique_lift_preserving_dim B (a.hom g) (a.hom_preserves_rank g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (SubmoduleModel.Hom.id2 _) ⟨PreservesDim.id2 N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [SubmoduleModel.Hom.comp_app2, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end FiniteRankModel.BaseChange

end AuxiliaryTheory
