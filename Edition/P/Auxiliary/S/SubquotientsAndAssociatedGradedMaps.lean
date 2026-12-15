/- Reading edition
Constructs rescaled structures, subquotients and finite products, builds valuation
preserving maps from descending flags to associated graded structures, and defines
compatibility with actions and asymptotic distances.
-/

module

public import P.Auxiliary.R.RankPreservingGroupActions
import P.Auxiliary.D.DimensionTheoryStructureAxioms
import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
theorem rel_axioms_scale (M : FiniteRankModel.{u} R) (c : ℝ≥0) : IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B :=
  DimensionConstructions.rel_axioms_scale M.toMeasuredSystem c
theorem structure_axioms_scale (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) (rel_axioms_scale M c)) :=
  DimensionConstructions.structure_axioms_scale M c hc _
def rescale2 (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FiniteRankModel.{u} R :=
  FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) (rel_axioms_scale M c)) (structure_axioms_scale M c hc)
theorem dimension_rescale (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    size2 (M := M.rescale2 c hc) S = c * size2 S := ENNReal.toReal_mul
end FiniteRankModel

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A)
theorem rel_axioms_subquotient : IsMeasuredSystem (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩ :=
  DimensionConstructions.rel_axioms_subquotient M.toMeasuredSystem A B hBA
theorem structure_axioms_subquotient (h : M.rel A B ≠ ∞) : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩) (rel_axioms_subquotient M A B hBA)) :=
  DimensionConstructions.structure_axioms_subquotient M A B hBA h _
def exists_lattice_matrix_factorization (h : M.rel A B ≠ ∞) : FiniteRankModel.{u} R := FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T =>
    M.rel (⟨SubmoduleModel.quotientLift A B S.1, S.2⟩ : M.toSubmoduleModel.Sub (_ × κ)) ⟨SubmoduleModel.quotientLift A B T.1, T.2⟩) (rel_axioms_subquotient M A B hBA))
  (structure_axioms_subquotient M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : M.toSubmoduleModel.Sub (ι × κ) := SubmoduleModel.quotientEmbed (hBA := hBA) S
def upper_companion (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toSubmoduleModel.Sub (ι × κ)) : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι := SubmoduleModel.quotientOf hBA X
theorem rel_eq_rel_lift (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : (M.exists_lattice_matrix_factorization A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le_lift_iff {S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubmoduleModel.quotientEmbed_le_iff
theorem lift_injective2 : Function.Injective (lift : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le_lift_iff.1 e.le) (lift_le_lift_iff.1 e.ge)
theorem lift_inf3 (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := SubmoduleModel.quotientEmbed_inf S T
theorem lift_sup2 (S T : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := SubmoduleModel.quotientEmbed_sup S T
theorem lift_top3 : lift (⊤ : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) = A.importedIteratedJumpAckermannBound ι := SubmoduleModel.quotientEmbed_top
theorem lift_bot2 : lift (⊥ : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) = B.importedIteratedJumpAckermannBound ι := SubmoduleModel.quotientEmbed_bot
open Classical in
theorem lift_map2 (t : Matrix ι' ι R) (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : lift (S.map t : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.importedIteratedJumpAckermannBound ι' := SubmoduleModel.quotientEmbed_map t S
open Classical in
theorem lift_comap (t : Matrix ι' ι R) (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι') : lift (S.comap2 t : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) =
    (lift S).comap2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.importedIteratedJumpAckermannBound ι := SubmoduleModel.quotientEmbed_comap t S
theorem lift_project (X : M.toSubmoduleModel.Sub (ι × κ)) : lift (upper_companion hBA h X) = X ⊓ A.importedIteratedJumpAckermannBound ι ⊔ B.importedIteratedJumpAckermannBound ι := SubmoduleModel.quotientEmbed_quotientOf X
theorem project_mono {X Y : M.toSubmoduleModel.Sub (ι × κ)} (l : X ≤ Y) : upper_companion hBA h X ≤ upper_companion hBA h Y := SubmoduleModel.quotientOf_mono l
theorem dimension_eq_rel_lift_bot (S : (M.exists_lattice_matrix_factorization A B hBA h).Sub ι) : FiniteRankModel.size2 S = (M.rel (lift S) (B.importedIteratedJumpAckermannBound ι)).toReal := by
  rw [FiniteRankModel.size2, rel_eq_rel_lift, lift_bot2]
end StrictMeasuredSystem

namespace FiniteRankModel
variable {R : Type} [CommRing R] (M : FiniteRankModel.{u} R)
structure DescendingFlag where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem DescendingFlag.product_succ_le_product_castSucc (C : M.DescendingFlag) : (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ) ≤
    SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc := SubmoduleModel.Sub.pi_mono2 fun j => C.anti j.castSucc_le_succ
def DescendingFlag.inducedMap (C : M.DescendingFlag) : FiniteRankModel.{u} R :=
  M.toStrictMeasuredSystem.exists_lattice_matrix_factorization (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.castSucc) (SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ) C.product_succ_le_product_castSucc
    (rel_ne_top _ _)
private def DescendingFlag.gradedRepresentative (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  DimensionConstructions.matrixBlock fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem DescendingFlag.lift_project_graded_representative (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (C.gradedRepresentative S)) = C.gradedRepresentative S := by
  refine DimensionConstructions.quotientEmbed_quotientOf_of_between ?_ ?_ <;> rw [← DimensionConstructions.matrixBlock_pow_eq_replicate_stack] <;> refine DimensionConstructions.matrix_block_mono fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (SubmoduleModel.Sub.pow_mono (C.anti j.castSucc_le_succ))
private theorem DescendingFlag.rel_graded_representative_eq_dim (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.gradedRepresentative S) ((SubmoduleModel.Sub.stack fun j : Fin C.n => C.c j.succ).importedIteratedJumpAckermannBound ι)).toReal = size2 S := by
  have hChainStep := fun j : Fin C.n => DimensionConstructions.rel_gradedPiece_eq_sub_dim S (SubmoduleModel.Sub.pow_mono (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => size2 (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => size2 (S ⊓ (C.c j).pow ι)
  rw [C.last, SubmoduleModel.Sub.pow_bot, inf_bot_eq, dim_bot] at h₁
  rw [C.first, SubmoduleModel.Sub.pow_top, inf_top_eq] at h₂
  rw [← DimensionConstructions.matrixBlock_pow_eq_replicate_stack, gradedRepresentative, DimensionConstructions.rel_matrixBlock, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]
  simp only [hChainStep, Finset.sum_sub_distrib]
  linarith
theorem DescendingFlag.exists_graded_map (C : M.DescendingFlag) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.inducedMap.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ SubmoduleModel.quotientLift _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ SubmoduleModel.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleModel.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (C.gradedRepresentative S), fun S T h => StrictMeasuredSystem.project_mono <|
    DimensionConstructions.matrix_block_mono fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (StrictMeasuredSystem.dimension_eq_rel_lift_bot _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.lift_project_graded_representative S)).trans (C.rel_graded_representative_eq_dim S))
  · refine StrictMeasuredSystem.lift_injective2 ((C.lift_project_graded_representative ⊤).trans (Eq.trans ?_ StrictMeasuredSystem.lift_top3.symm))
    rw [← DimensionConstructions.matrixBlock_pow_eq_replicate_stack]
    exact congrArg DimensionConstructions.matrixBlock (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (SubmoduleModel.Sub.pow_mono (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.lift_project_graded_representative S)).to_iff.trans DimensionConstructions.mem_matrix_block_iff
def DescendingFlag.gradedMap (C : M.DescendingFlag) (ι : Type) [Fintype ι] : M.Sub ι →o C.inducedMap.Sub ι := (C.exists_graded_map ι).choose
def DescendingFlag.gradedFiltration (C : M.DescendingFlag) (x : M.F) : C.inducedMap.F :=
  Filtration2.map2 (C.gradedMap Unit) (C.exists_graded_map Unit).choose_spec.1 (C.exists_graded_map Unit).choose_spec.2.1 x
theorem DescendingFlag.mem_lift_graded_map_iff (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (StrictMeasuredSystem.lift (C.gradedMap ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ SubmoduleModel.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleModel.Sub.pow ι (C.c j.succ)).1 := (C.exists_graded_map ι).choose_spec.2.2 S x
private theorem DescendingFlag.lift_graded_map (C : M.DescendingFlag) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (C.gradedMap ι S) = C.gradedRepresentative S := SubmoduleModel.Sub.ext fun x => (C.mem_lift_graded_map_iff S x).trans DimensionConstructions.mem_matrix_block_iff.symm
theorem DescendingFlag.map_graded_map_le (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.gradedMap ι A).map t ≤ C.gradedMap κ (A.map t) := by
  refine StrictMeasuredSystem.lift_le_lift_iff.1 ((StrictMeasuredSystem.lift_map2 t _).trans_le (sup_le ?_ (DimensionConstructions.replicate_le_quotientEmbed _)))
  rw [C.lift_graded_map, C.lift_graded_map]
  exact (DimensionConstructions.map_matrixBlock_le t _).trans (DimensionConstructions.matrix_block_mono fun j => DimensionConstructions.map_gradedPiece_le t A _ _)
theorem DescendingFlag.graded_map_comap_le (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.gradedMap ι (B.comap2 t) ≤ (C.gradedMap κ B).comap2 t :=
  SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((C.map_graded_map_le t _).trans ((C.gradedMap κ).mono (SubmoduleModel.Sub.map_comap_le2 t B)))
theorem DescendingFlag.graded_map_direct_sum (C : M.DescendingFlag) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.gradedMap (ι ⊕ κ) (A.blockSum B) = (C.gradedMap ι A).blockSum (C.gradedMap κ B) := by
  refine StrictMeasuredSystem.lift_injective2 (SubmoduleModel.Sub.ext fun x => (C.mem_lift_graded_map_iff _ x).trans (Iff.trans ?_ DimensionConstructions.mem_quotientEmbed_blockSum.symm))
  refine Iff.trans ?_ (and_congr (C.mem_lift_graded_map_iff A _) (C.mem_lift_graded_map_iff B _)).symm
  simp only [DimensionConstructions.gradedPiece_sum, SubmoduleModel.Sub.mem_prod2, forall_and]
end FiniteRankModel

namespace FiniteRankModel
variable {R : Type} [CommRing R]
open MetricCone
structure DimensionPreservingMap (M N : FiniteRankModel.{u} R) where
  inducedMap : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_split_eq : ∀ ι [Fintype ι] (A : M.Sub ι), size2 (inducedMap ι A) = size2 A
  split_top : ∀ ι [Fintype ι], inducedMap ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (inducedMap ι A).map t ≤ inducedMap κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    inducedMap ι (B.comap2 t) ≤ (inducedMap κ B).comap2 t
  split_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    inducedMap (ι ⊕ κ) (A.blockSum B) = (inducedMap ι A).blockSum (inducedMap κ B)
def DimensionPreservingMap.toFiltration3 {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) (x : M.F) : N.F :=
  Filtration2.map2 (d.inducedMap Unit) (d.rank_split_eq Unit) (d.split_top Unit) x
structure AsymptoticCompatibility {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) (V : M.F) (V' : N.F) : Prop where
  of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 V) V'
  eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (d.toFiltration3 V) V' (d.toFiltration3 x)
  inner_eq_integral_mul : ∀ x, pairing2 (d.toFiltration3 x) (d.toFiltration3 V) = pairing2 x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.toFiltration3 x) (d.toFiltration3 y)))
def DescendingFlag.pushforward2 {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) : DimensionPreservingMap M C.inducedMap where
  inducedMap ι _ := C.gradedMap ι
  rank_split_eq ι _ := (C.exists_graded_map ι).choose_spec.1
  split_top ι _ := (C.exists_graded_map ι).choose_spec.2.1
  map_le := C.map_graded_map_le
  le_comap := C.graded_map_comap_le
  split_sum := C.graded_map_direct_sum
theorem DescendingFlag.induced_eq_graded_filtration {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) (x : M.F) : C.pushforward2.toFiltration3 x = C.gradedFiltration x := rfl
def DimensionPreservingMap.comp {M N P : FiniteRankModel.{u} R} (e : DimensionPreservingMap N P) (d : DimensionPreservingMap M N) : DimensionPreservingMap M P where
  inducedMap ι _ := (e.inducedMap ι).comp (d.inducedMap ι)
  rank_split_eq ι _ A := (e.rank_split_eq ι _).trans (d.rank_split_eq ι A)
  split_top ι _ := by simp [d.split_top, e.split_top]
  map_le t A := (e.map_le t _).trans ((e.inducedMap _).mono (d.map_le t A))
  le_comap t B := ((e.inducedMap _).mono (d.le_comap t B)).trans (e.le_comap t _)
  split_sum A B := by simp [d.split_sum, e.split_sum]
theorem DimensionPreservingMap.induced_comp {M N P : FiniteRankModel.{u} R} (e : DimensionPreservingMap N P) (d : DimensionPreservingMap M N) (x : M.F) :
    (e.comp d).toFiltration3 x = e.toFiltration3 (d.toFiltration3 x) := rfl
def DimensionPreservingMap.IsEquivariant {M N : FiniteRankModel.{u} R} (d : DimensionPreservingMap M N) {G : Type} [Group G] (a : GroupAction2 G M) (b : GroupAction2 G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.inducedMap ι ((a.hom g).app ι A) = (b.hom g).app ι (d.inducedMap ι A)

def interval (M : FiniteRankModel.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FiniteRankModel.{u} R := M.toStrictMeasuredSystem.exists_lattice_matrix_factorization a b h (rel_ne_top _ _)
theorem rel_axioms_product {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) : IsMeasuredSystem (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j) := DimensionConstructions.rel_axioms_product M
theorem structure_axioms_product {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j)) (rel_axioms_product M)) := DimensionConstructions.structure_axioms_product M _
def stack {J : Type} [Fintype J] (M : J → FiniteRankModel.{u} R) : FiniteRankModel.{u} R := FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (SubmoduleModel.piComponent A j) (SubmoduleModel.piComponent B j)) (rel_axioms_product M)) (structure_axioms_product M)
def intervalMap {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.interval b a h).Sub ι where
  toFun S := StrictMeasuredSystem.upper_companion h (rel_ne_top _ _) (S.comap2 (selectionMatrix R fun i => (i, ())))
  monotone' _ _ l := StrictMeasuredSystem.project_mono (SubmoduleModel.Sub.comap_mono2 _ l)
private theorem lift_interval_map {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    StrictMeasuredSystem.lift (intervalMap h ι S) = DimensionConstructions.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := DimensionConstructions.quotientEmbed_quotientOf_up h S
theorem dimension_interval_map {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    size2 (intervalMap h ι S) = size2 (S ⊓ a.pow ι) - size2 (S ⊓ b.pow ι) := by
  refine (StrictMeasuredSystem.dimension_eq_rel_lift_bot _).trans ?_
  rw [lift_interval_map, ← DimensionConstructions.up_pow_eq_replicate, DimensionConstructions.rel_up, DimensionConstructions.rel_gradedPiece_eq_sub_dim S (SubmoduleModel.Sub.pow_mono h)]
theorem interval_map_val_sub_le {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (intervalMap h Unit S) - val (intervalMap h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := ValuedLattice.rel_inf_le S T (a.pow Unit)
  have h₂ : size2 (T ⊓ b.pow Unit) ≤ size2 (S ⊓ b.pow Unit) := dim_mono (inf_le_inf_right _ l)
  rw [ValuedLattice.rel, ValuedLattice.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [val_eq_dim, dimension_interval_map] at h₁ ⊢
  linarith
theorem interval_map_top {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    intervalMap h ι ⊤ = ⊤ := by
  refine StrictMeasuredSystem.lift_injective2 ((lift_interval_map h ⊤).trans (Eq.trans ?_ StrictMeasuredSystem.lift_top3.symm))
  rw [top_inf_eq, sup_eq_left.2 (SubmoduleModel.Sub.pow_mono h), DimensionConstructions.up_pow_eq_replicate]
theorem interval_map_bot {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    intervalMap h ι ⊥ = ⊥ := by
  refine StrictMeasuredSystem.lift_injective2 ((lift_interval_map h ⊥).trans (Eq.trans ?_ StrictMeasuredSystem.lift_bot2.symm))
  rw [bot_inf_eq, bot_sup_eq, DimensionConstructions.up_pow_eq_replicate]
def intervalFiltration {M : FiniteRankModel.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.interval b a h).F :=
  Filtration2.mapBounded (intervalMap h Unit) 1 (interval_map_val_sub_le h) (interval_map_top h Unit) (interval_map_bot h Unit) x
end FiniteRankModel

end AuxiliaryTheory
