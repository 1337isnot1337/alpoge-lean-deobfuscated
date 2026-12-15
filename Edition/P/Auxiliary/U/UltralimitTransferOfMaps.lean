/- Reading edition
Transfers dimension-preserving homomorphisms, maps and group actions from factors to an
ultralimit lattice, checking compatibility with classes and with ultralimit filtrations.
-/

module

public import P.Auxiliary.U.UltraproductsOfDimensionTheories
public import P.Auxiliary.D.DimensionPreservingMapProperties
public import P.Auxiliary.U.UltralimitOfFiltrations
import P.Auxiliary.D.DimensionPreservingUltralimitMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel.UltraLimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteRankModel.{u} R}
  {N N' : FiniteRankModel.{u} R}
  (U : UltraLimit 𝒰 M N)
open MetricCone
abbrev ultralimitFiltration (x : ∀ i, (M i).F) : N.F := (U.ultraLimitSub Unit).ultralimitFiltration x
private def ultraLimitMap (U' : UltraLimit 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N'.Sub ι :=
  U'.weightLevelSet fun i => (φ i).app ι ((U.quotient_map_surjective A).choose i)
private theorem restrictRenaming_class (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) {ι : Type} [Fintype ι] (S : ∀ i, (M i).Sub ι) :
    U.ultraLimitMap U' φ ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (φ i).app ι (S i) :=
  Ultralimit2.class_map_eq_of_preservesDim U U' h (U.quotient_map_surjective _).choose_spec
private def ultraLimitHom (U' : UltraLimit 𝒰 M' N') {φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) : N.toSubmoduleModel.Hom N'.toSubmoduleModel where
  app ι _ :=
    { toFun := U.ultraLimitMap U' φ ι
      map_sup' := U.quotient_map_surjective.forall₂.2 fun S T => by
        simp [← U.class_sup, U.restrictRenaming_class U' h, ← U'.class_sup, Pi.sup_def]
      map_inf' := U.quotient_map_surjective.forall₂.2 fun S T => by
        simp [← U.class_inf, U.restrictRenaming_class U' h, ← U'.class_inf, Pi.inf_def]
      map_top' := by simp [← U.class_top, U.restrictRenaming_class U' h, ← U'.class_top, Pi.top_def]
      map_bot' := by simp [← U.class_bot, U.restrictRenaming_class U' h, ← U'.class_bot, Pi.bot_def] }
  mapComm t := U.quotient_map_surjective.forall.2 fun S => by
    simp [← U.class_map, U.restrictRenaming_class U' h, ← U'.class_map, (φ _).mapComm]
  comapComm t := U.quotient_map_surjective.forall.2 fun S => by
    simp [← U.class_comap, U.restrictRenaming_class U' h, ← U'.class_comap, (φ _).comapComm]
theorem exists_hom_preservesDim (U' : UltraLimit 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleModel.Hom (M' i).toSubmoduleModel)
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) : ∃ Φ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (φ i).app ι (S i) := by
  refine ⟨U.ultraLimitHom U' h, fun ι _ => U.quotient_map_surjective.forall.2 fun S => ?_,
    fun _ _ => U.restrictRenaming_class U' h⟩
  simpa [ultraLimitHom, U.restrictRenaming_class U' h, U.measure_class_eq_ultralimit, U'.measure_class_eq_ultralimit] using
    ultrafilterLimit_congr (h.mono fun i hi => hi ι (S i))
private theorem exists_group_action_of_compatible {G : Type} [Group G] (φ : G → ∀ i, (M i).toSubmoduleModel.Hom (M i).toSubmoduleModel)
    (hk : ∀ g i, PreservesDim (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : GroupAction2 G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => (φ g i).app ι (S i) := by
  choose Φ hPhiBound11 hΦ using fun g => U.exists_hom_preservesDim U (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, size2 := hPhiBound11
           one := fun ι _ => U.quotient_map_surjective.forall.2 fun S => by simp [hΦ, h1]
           mul := fun g g' ι _ => U.quotient_map_surjective.forall.2 fun S => by simp [hΦ, hm] }, hΦ⟩
theorem exists_lifted_group_action {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, GroupAction2 (G i) (M i)) :
    ∃ b : GroupAction2 (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom (g i)).app ι (S i) :=
  U.exists_group_action_of_compatible (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).hom_preserves_rank (g i))
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul (g i) (g' i) ι A)
theorem exists_diagonal_groupAction {G : Type} [Group G] (a : ∀ i, GroupAction2 G (M i)) : ∃ b : GroupAction2 G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom g).app ι (S i) :=
  U.exists_group_action_of_compatible (G := G) (fun g i => (a i).hom g) (fun g i => (a i).hom_preserves_rank g)
    (fun i ι _ A => (a i).one ι A) (fun g g' i ι _ A => (a i).mul g g' ι A)
theorem exists_pushforward (U' : UltraLimit 𝒰 M' N') (d : ∀ i, DimensionPreservingMap (M i) (M' i)) : ∃ D : DimensionPreservingMap N N',
    ∀ ι [Fintype ι] S, D.inducedMap ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (d i).inducedMap ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.ultraLimitSub ι).exists_hom_of_kernel_preserving (U'.ultraLimitSub ι)
    (fun i => (d i).inducedMap ι) 1 (.of_forall fun i => ⟨(d i).inducedMap ι |>.monotone, fun A B _ => by
      simp [val_eq_dim, DimensionPreservingMap.rank_split_eq]⟩)
  simp only [lattice_ultraproduct_class] at hF
  refine ⟨⟨F, fun ι _ => U.quotient_map_surjective.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.quotient_map_surjective.forall.2 fun S => ?_, fun t => U.quotient_map_surjective.forall.2 fun S => ?_,
    U.quotient_map_surjective.forall.2 fun S => U.quotient_map_surjective.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.measure_class_eq_ultralimit, U'.measure_class_eq_ultralimit, DimensionPreservingMap.rank_split_eq]
  · simp [← U.class_top, hF, ← U'.class_top, Pi.top_def, DimensionPreservingMap.graph_subgroup_top_eq]
  · simpa [hF, ← U.class_map, ← U'.class_map] using U'.weight_level_set_mono fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.class_comap, ← U'.class_comap] using U'.weight_level_set_mono fun i => (d i).le_comap t (S i)
  · simp [← U.class_block_sum, hF, ← U'.class_block_sum, DimensionPreservingMap.split_sum]
theorem dim_ultraproduct_image {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    size2 (U.weightLevelSet fun i => (d i).inducedMap ι A) = size2 A := by simp [U.measure_class_eq_ultralimit, DimensionPreservingMap.rank_split_eq]
def pushforward2 {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) : DimensionPreservingMap M₀ N where
  inducedMap ι _ := ⟨fun A => U.weightLevelSet fun i => (d i).inducedMap ι A,
    fun _ _ h => U.weight_level_set_mono fun i => ((d i).inducedMap ι).mono h⟩
  rank_split_eq := U.dim_ultraproduct_image d
  graph_subgroup_top_eq ι _ := (congrArg U.weightLevelSet (funext fun i => (d i).graph_subgroup_top_eq ι)).trans U.class_top
  map_le t A := (U.class_map t _).symm.trans_le (U.weight_level_set_mono fun i => (d i).map_le t A)
  le_comap t B := (U.weight_level_set_mono fun i => (d i).le_comap t B).trans_eq (U.class_comap t _)
  split_sum A B := (congrArg U.weightLevelSet (funext fun i => (d i).split_sum A B)).trans (U.class_block_sum _ _)
theorem pushforward_apply {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.pushforward2 d).inducedMap ι A = U.weightLevelSet fun i => (d i).inducedMap ι A := rfl
theorem uniformlyApproximable_mapFiltration {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (x : M₀.F) :
    Filtration2.uniformlyApproximableAlong 𝒰 fun i => (d i).toFiltration3 x :=
  Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (Filter.Eventually.of_forall fun i => (d i).transfer_preserves_total x)
theorem induced_eq_graded_filtration {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) (x : M₀.F) :
    (U.pushforward2 d).toFiltration3 x = U.ultralimitFiltration fun i => (d i).toFiltration3 x :=
  (U.ultraLimitSub Unit).map_eq_ultraproduct_of_fixed _ _ _ _ _ _ (fun _ => (U.lattice_ultraproduct_class _).symm) x
theorem pushforward_isEquivariant {M₀ : FiniteRankModel.{u} R} (d : ∀ i, DimensionPreservingMap M₀ (M i)) {G : Type} [Group G] {a₀ : GroupAction2 G M₀}
    {a : ∀ i, GroupAction2 G (M i)} (h : ∀ i, (d i).IsEquivariant a₀ (a i)) {b : GroupAction2 G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.weightLevelSet S) = U.weightLevelSet fun i => ((a i).hom g).app ι (S i)) :
    (U.pushforward2 d).IsEquivariant a₀ b := fun g ι _ A =>
  (congrArg U.weightLevelSet (funext fun i => h i g ι A)).trans (hb g ι _).symm
def inducedHom {M₀ : FiniteRankModel.{u} R} (φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel) : M₀.toSubmoduleModel.Hom N.toSubmoduleModel :=
  U.hom.comp (SubmoduleModel.Hom.piLift2 φ)
theorem inducedHom_app {M₀ : FiniteRankModel.{u} R} (φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.inducedHom φ).app ι A = U.weightLevelSet fun i => (φ i).app ι A := rfl
theorem inducedHom_preservesDim {M₀ : FiniteRankModel.{u} R} {φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel}
    (h : ∀ᶠ i in (𝒰 : Filter I), PreservesDim (φ i)) : PreservesDim (U.inducedHom φ) := fun ι _ A => by
  rw [inducedHom_app, U.measure_class_eq_ultralimit, ultrafilterLimit_congr (g := fun _ => size2 A) (h.mono fun i hi => hi ι A), ultrafilterLimit_const]
theorem map_ultralimitFiltration (U' : UltraLimit 𝒰 M' N') (d : ∀ i, DimensionPreservingMap (M i) (M' i)) {D : DimensionPreservingMap N N'}
    (hD : ∀ ι [Fintype ι] S, D.inducedMap ι (U.weightLevelSet S) = U'.weightLevelSet fun i => (d i).inducedMap ι (S i)) {x : ∀ i, (M i).F}
    (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) : D.toFiltration3 (U.ultralimitFiltration x) = U'.ultralimitFiltration fun i => (d i).toFiltration3 (x i) :=
  (U.ultraLimitSub Unit).map_ultraproduct (U'.ultraLimitSub Unit) _ _ _ _ _ _ (fun a => by simpa using hD Unit a) hx
theorem action_ultralimitFiltration {G : Type} [Group G] {b : GroupAction2 G N} {g : G} {φ : ∀ i, (M i).toSubmoduleModel.Hom (M i).toSubmoduleModel}
    (h : ∀ i, PreservesDim (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.weightLevelSet S) = U.weightLevelSet fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x) :
    b.toFiltration3 g (U.ultralimitFiltration x) = U.ultralimitFiltration fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.ultraLimitSub Unit).map_ultraproduct (U.ultraLimitSub Unit) _ _ _ _ (b.size2 g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simpa using hb a) hx
end FiniteRankModel.UltraLimit

end AuxiliaryTheory
