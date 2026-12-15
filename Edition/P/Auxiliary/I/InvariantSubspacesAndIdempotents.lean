/- Reading edition
Characterises submodules invariant under endomorphisms via idempotent splittings, shows
generated and approximately generated families are preserved by morphisms, and builds
invertible scaling units from idempotents.
-/

module

public import P.Auxiliary.E.EndomorphismGrowthAndProjectionCells
public import P.Auxiliary.A.ApproximationClosureDimensionTheory
public import P.Analytic.P.PairedImportBundleE
public import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.map_end_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.BoundedTensorSublattice (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmetic_action_map_end (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    act2 M.W t (fun i => f (x i)) = fun k => f (act2 M.W t x k) := by
  funext k
  simp [arithmeticAction_apply, map_sum, map_smul]

theorem Generated.bounded_images_form_sublattice {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.BoundedTensorSublattice f)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : S.BoundedTensorSublattice f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.BoundedTensorSublattice, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, arithmetic_action_map_end f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [arithmetic_action_map_end] using hB _ hx

theorem Sub.split_iff_stable_of_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.mapEnd e ⊤) ⊔ (S ⊓ Sub.mapEnd (1 - e) ⊤) ↔ S.BoundedTensorSublattice e.1 := by
  rw [← mapEnd_le_iff_split he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end SubmoduleModel

namespace FiniteRankModel
open MetricCone SubmoduleModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dimension_map_end_of_injective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    size2 (S.mapEnd f : M.Sub Unit) = size2 S := by
  have hk : SubmoduleModel.Sub.comapEnd f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [SubmoduleModel.Sub.mem_comapEnd, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [dim_eq_endo_add_ker f S, hk, inf_bot_eq, dim_bot, add_zero]

private theorem fixed_iff_steps_invariant {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : M.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : PreservesDim φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.mapEnd f) (y : M.F) :
    mapFiltration φ (hφ Unit) y = y ↔ ∀ a, (y.step a).BoundedTensorSublattice f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, isoTransfer_step, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => Filtration2.ext_of_dense dense_univ fun a _ => ?_
    rw [isoTransfer_step, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (dim_strictMono hlt).ne (happ _ ▸ hφ Unit _)

private theorem has_admissible_graph_inverse {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Bijective f.1) :
    M.toSubmoduleModel.HasAdmissibleGraph (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((SubmoduleModel.evalGraphClosure f).comap2 (selectionMatrix R Sum.swap)).1, ((SubmoduleModel.evalGraphClosure f).comap2 (selectionMatrix R Sum.swap)).2,
    fun x => ?_⟩
  change act2 M.W (selectionMatrix R Sum.swap) x ∈ (SubmoduleModel.evalGraphClosure f).1 ↔ _
  rw [SubmoduleModel.mem_endGraph, arithmeticAction_selection_apply]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def unitOfBijective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Bijective f.1) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := f
  inv := ⟨_, has_admissible_graph_inverse hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem exists_isometry_fixed_iff_stable {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).BoundedTensorSublattice f.1 := by
  obtain ⟨φ, hφ, happ⟩ := FiniteRankModel.exists_hom_of_unit (unitOfBijective hf)
  exact ⟨mapFiltration φ (hφ Unit), isometry_isoTransfer _ _, fixed_iff_steps_invariant hφ (happ Unit)⟩

private theorem generated_map_of_gen_mem {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : Generated 𝒰 ι S) : Generated 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact Generated.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ Generated.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using Generated.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using Generated.sup hA hB
  | map t _ hA => exact φ.mapComm t _ ▸ Generated.map t hA
  | comap t _ hB => exact φ.comapComm t _ ▸ Generated.comap t hB

private theorem app_eq_self_of_generated {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleModel.Hom M.toSubmoduleModel}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : Generated 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.mapComm t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.comapComm t _).trans (congrArg _ hB)

section approxClosure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_mem_closure {S : M.Sub ι} (h : Generated 𝒰 ι S) : S ∈ M.approxClosure 𝒰 ι := generated_mem_approxClosure h

theorem mem_closure_of_approx {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.approxClosure 𝒰 ι, ValuedLattice.dist2 S T < ε) : S ∈ M.approxClosure 𝒰 ι :=
  approxClosure.closure_subset2 h

theorem generated_closure_mono (h : 𝒰 ⊆ 𝒰') : M.approxClosure 𝒰 ι ⊆ M.approxClosure 𝒰' ι :=
  approxClosure.mono fun _ hU => generated_mem_approxClosure (Generated.gen (h hU))

variable {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : ∀ S : M.Sub ι, size2 (M := N) (φ.app ι S) = size2 S)
include hφ

theorem dist_app_le (S T : M.Sub ι) :
    ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ValuedLattice.dist2 S T := by
  simp only [ValuedLattice.dist2, val_eq_dim, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem app_mem_generated_closure (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.approxClosure 𝒰 ι) :
    φ.app ι S ∈ N.approxClosure 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, generated_map_of_gen_mem h hB, (dist_app_le hφ S B).trans_lt hd⟩
end approxClosure

theorem app_eq_of_fix_generators {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleModel.Hom M.toSubmoduleModel}
    (hφ : ∀ S : M.Sub ι, size2 (φ.app ι S) = size2 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.approxClosure 𝒰 ι) : φ.app ι S = S := by
  refine ValuedLattice.eq_of_valDist_eq_zero
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := app_eq_self_of_generated h hB ▸ dist_app_le hφ S B
  linarith [ValuedLattice.valDist_triangle (φ.app ι S) B S, ValuedLattice.valDist_comm B S]

private theorem split_of_approx_split {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ ValuedLattice.dist2 S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine ValuedLattice.eq_of_valDist_eq_zero
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ ValuedLattice.dist_sup_inf_le_add (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [ValuedLattice.valDist_nonneg (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), ValuedLattice.valDist_inf_le S T A,
    ValuedLattice.valDist_inf_le S T B, ValuedLattice.valDist_triangle S T ((S ⊓ A) ⊔ (S ⊓ B)),
    ValuedLattice.valDist_comm T ((S ⊓ A) ⊔ (S ⊓ B))]

section CancelsOnSteps
variable {x x' : M.F} (h : Filtration2.IsOpposite x x') (hm : x.mean2 = 0)
include h hm

theorem exists_idempotents_cell_split_iff : ∃ E : Set M.toSubmoduleModel.endomorphismAlgebra, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit x x' S ↔ ∀ e ∈ E, S.BoundedTensorSublattice e.1 := by
  refine ⟨Set.range fun p : {a // x.extendedGroupLaw {a} = 0} => (exists_idempotent_of_opposite h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (exists_idempotent_of_opposite h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [compatible_iff_inner_add_eq_zero h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (exists_idempotent_of_opposite h a ha).choose_spec
  rw [← SubmoduleModel.Sub.split_iff_stable_of_idempotent he, h1, h2]

theorem cell_split_of_mem_generated_closure {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.approxClosure 𝒰 Unit) : Filtration2.IsCellSplit x x' S := by
  rw [compatible_iff_inner_add_eq_zero h hm]
  intro a ha
  refine split_of_approx_split fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := compatible_of_generated h h𝒰 hB
  rw [filtration_pow_unit, filtration_pow_unit] at hk
  exact ⟨B, (compatible_iff_inner_add_eq_zero h hm B).1 hk a ha, hd⟩
end CancelsOnSteps

private theorem one_add_smul_idem_mul_eq_one {K : Type} [Field K] {M : FiniteRankModel.{u} K} {e : M.toSubmoduleModel.endomorphismAlgebra}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def idempotentScalingUnit {K : Type} [Field K] {M : FiniteRankModel.{u} K} (e : M.toSubmoduleModel.endomorphismAlgebra) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := one_add_smul_idem_mul_eq_one he (by field_simp; ring)
  inv_val := one_add_smul_idem_mul_eq_one he (by field_simp; ring)

private theorem invariant_scaling_unit_iff {K : Type} [Field K] {M : FiniteRankModel.{u} K} {e : M.toSubmoduleModel.endomorphismAlgebra}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.BoundedTensorSublattice (idempotentScalingUnit e he h₀).1.1 ↔ S.BoundedTensorSublattice e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [idempotentScalingUnit]

theorem compatible_proj_of_opposite_pairs {K : Type} [Field K] {M : FiniteRankModel.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : Filtration2.IsOpposite n n') (hn : n.mean2 = 0) (hm : Filtration2.IsOpposite m m')
    (km : Filtration2.CancelsOnSteps n n' m) (hmPrimeCancels : Filtration2.CancelsOnSteps n n' m')
    (equivC : Filtration2.CancelsOnSteps n n' y) : Filtration2.CancelsOnSteps n n' (CompleteCATZeroSpace.proj {z | Orthogonal2 m m' z} y) := by
  obtain ⟨E, hE, hEBound⟩ := exists_idempotents_cell_split_iff h hn
  have hK := isClosedCone_compatible hm
  refine fun a => (hEBound _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := FiniteRankModel.exists_hom_of_unit (idempotentScalingUnit e (hE e he) h₀)
  have fix : ∀ z : M.F, Filtration2.CancelsOnSteps n n' z → mapFiltration φ (hφ Unit) z = z := fun z hz =>
    (fixed_iff_steps_invariant hφ (happ Unit) z).2 fun b =>
      (invariant_scaling_unit_iff (hE e he) h₀ h₁ _).2 ((hEBound _).1 (hz b) e he)
  have hProjMem : mapFiltration φ (hφ Unit) (CompleteCATZeroSpace.proj {z | Orthogonal2 m m' z} y) ∈ {z | Orthogonal2 m m' z} := by
    show pairing2 _ m + pairing2 _ m' = 0
    rw [← fix m km, ← fix m' hmPrimeCancels, inner_isoTransfer, inner_isoTransfer, fix m km, fix m' hmPrimeCancels]
    exact CompleteCATZeroSpace.proj_mem hK y
  have d := fix y equivC ▸ (isometry_isoTransfer φ (hφ Unit)).dist_eq y (CompleteCATZeroSpace.proj {z | Orthogonal2 m m' z} y)
  exact (invariant_scaling_unit_iff (hE e he) h₀ h₁ _).1 <|
    ((fixed_iff_steps_invariant hφ (happ Unit)) _).1 (CompleteCATZeroSpace.eq_proj_of_dist_le hK hProjMem d.le) a
end FiniteRankModel

end AuxiliaryTheory
