/- Reading edition
Builds an asymptotic map preserving invariant joins via cell projections, showing
sizes of joins of cancelled steps shifted by an opposite b of a do not depend on b.
-/

module

public import P.Auxiliary.E.EquivariantAsymptoticFiltrationLimits
public import P.Auxiliary.E.EndomorphismRankAndFiltrationSplittings
import P.Auxiliary.O.OppositeFiltrationsInCommonLpSpaces
import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation
import P.Filtrations.O.OppositeFiltrationSumCompatibility

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
open MetricCone FiniteRankModel SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def IsCellProjection2 (a b : M.F) (e : M.toSubmoduleModel.endomorphismAlgebra) : Prop := e * e = e ∧ ∀ U, Filtration2.IsCellSplit a b U → U.mapEnd e ≤ U

def IsInvariantUnderPair (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsCellProjection2 a b e → S.mapEnd e ≤ S

theorem isInvariantUnderPair_bot : IsInvariantUnderPair a b (⊥ : M.Sub ι) := fun e _ => (endoMap_bot e).le

theorem IsInvariantUnderPair.sup2 {S T : M.Sub ι} (hS : IsInvariantUnderPair a b S) (hT : IsInvariantUnderPair a b T) : IsInvariantUnderPair a b (S ⊔ T) := fun e he =>
  (endoMap_sup e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem isInvariantUnderPair_mapVector (v : ι → K) {U : M.Sub Unit} (hU : Filtration2.IsCellSplit a b U) : IsInvariantUnderPair a b (U.mapVector v) := fun e he =>
  (mapEnd_map e _ U).trans_le (map_mono2 _ (he.2 U hU))

theorem exists_cellProjection_step (h : Filtration2.IsOpposite a b) (t : ℝ) : ∃ e, IsCellProjection2 a b e ∧ mapEnd e ⊤ = a.step t := by
  have comm : Filtration2.CompatibleOppositePairs (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.compatible_left, h.compatible_right⟩⟩
  obtain ⟨C, cell, hCellSplit⟩ := comm.exists_jointMeasureLattice
  obtain ⟨e, -, inter, -, image, hCellProjInv⟩ := exists_cell_projections C
  have hMeasurableUpper : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (hCellProjInv U).1 (hCellSplit U fun _ => hU) _ hMeasurableUpper⟩, (image _ hMeasurableUpper).trans (cell () t).1⟩
  rw [← inter _ _ hMeasurableUpper hMeasurableUpper, Set.inter_self]

theorem intervalMap_inf_of_projection {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e)
    (image : mapEnd e ⊤ = c') {S T : M.Sub ι} (hS : S.mapEnd e ≤ S) (hT : T.mapEnd e ≤ T) :
    intervalMap h ι S ⊓ intervalMap h ι T = intervalMap h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [mem_pow, ← image, mem_endoMap_top_iff_fixed he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have hIntervalLe : intervalMap h ι T ≤ intervalMap h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (quotient_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ hIntervalLe).trans ?_) ((intervalMap h ι).mono.map_inf_le S T)
  rw [← quotient_inf_of_le h le_sup_right, quotient_le_iff]
  rintro x ⟨⟨hxS, hxSup⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 hxSup
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have hSubProjEq : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (endoMap_le_iff.1 hS _ hxS), ?_⟩,
    sub_mem hxc (pow_mono h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [hSubProjEq]
  exact sub_mem ht (endoMap_le_iff.1 hT _ ht)

theorem relativeDimension_gradedMap_inf_eq (h : Filtration2.IsOpposite a b) (C : M.DescendingFlag) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : IsInvariantUnderPair a b S) (hT : IsInvariantUnderPair a b T) : relativeDimension (C.gradedMap ι S ⊓ C.gradedMap ι T) = relativeDimension (S ⊓ T) := by
  have hExistsStepProj : ∀ j, ∃ e, IsCellProjection2 a b e ∧ mapEnd e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (mapEnd_one U).le⟩, mapEnd_one ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (mapEnd_zero U).trans_le bot_le⟩, mapEnd_zero ⊤⟩
    · exact exists_cellProjection_step h t
  rw [← C.pushforward2.rank_split_eq ι (S ⊓ T), ← inf_idem (C.pushforward2.inducedMap ι (S ⊓ T))]
  refine (C.rank_chain_inf_eq_sum S T).trans (Eq.trans ?_ (C.rank_chain_inf_eq_sum _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := hExistsStepProj j.succ
  rw [inf_idem, intervalMap_inf_of_projection _ he.1 image (hS e he) (hT e he)]

theorem exists_asymptotic_map_preserving_sup (a : M.F) : ∃ (N : FiniteRankModel.{0} K) (d : DimensionPreservingMap M N) (a' : N.F), AsymptoticCompatibility d a a' ∧
    ∀ b, Filtration2.IsOpposite a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), IsInvariantUnderPair a b S → IsInvariantUnderPair a b T →
      d.inducedMap ι (S ⊔ T) = d.inducedMap ι S ⊔ d.inducedMap ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, hCompat, -⟩ := exists_equivariant_flag_ultralimit M a (GroupAction2.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', hCompat, fun b h ι _ S T hS hT => ?_⟩
  set d := U.pushforward2 fun i => (C i).pushforward2
  have meet : relativeDimension (d.inducedMap ι S ⊓ d.inducedMap ι T) = relativeDimension (S ⊓ T) := by
    rw [U.pushforward_apply, U.pushforward_apply, ← U.class_inf, U.measure_class_eq_ultralimit]
    exact (congrArg _ (funext fun i => relativeDimension_gradedMap_inf_eq h (C i) (hC i) hS hT)).trans (ultrafilterLimit_const _)
  refine (ValuedLattice.eq_of_le_of_val_le ((d.inducedMap ι).mono.le_map_sup S T) ?_).symm
  have := dim_sup_add_dim_inf (d.inducedMap ι S) (d.inducedMap ι T)
  rw [val_eq_dim, val_eq_dim, d.rank_split_eq]
  rw [meet, d.rank_split_eq, d.rank_split_eq] at this
  linarith [dim_sup_add_dim_inf S T]

theorem dim_mapVector_of_ne_zero {v : ι → K} (hWitness : v ≠ 0) (U : M.Sub Unit) : relativeDimension (M := M) (U.mapVector v) = relativeDimension U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hWitness
  refine dim_map_of_comap_bot (comap_bot_of_leftInverse (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem inducedMap_mapVector (d : DimensionPreservingMap M N) (v : ι → K) (U : M.Sub Unit) : d.inducedMap ι (U.mapVector v) = (d.inducedMap Unit U).mapVector v := by
  refine (ValuedLattice.eq_of_le_of_val_le (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | hWitness
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, map_zero2, map_zero2, d.split_bot]
  · exact ((d.rank_split_eq ι _).trans ((dim_mapVector_of_ne_zero hWitness U).trans ((d.rank_split_eq Unit U).symm.trans (dim_mapVector_of_ne_zero hWitness _).symm))).le

section Sum
variable {d : DimensionPreservingMap M N} (sup : ∀ S T : M.Sub ι, IsInvariantUnderPair a b S → IsInvariantUnderPair a b T → d.inducedMap ι (S ⊔ T) = d.inducedMap ι S ⊔ d.inducedMap ι T)
include sup

theorem split_and_map_iSup_mapVector {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, Filtration2.IsCellSplit a b (U i)) :
    IsInvariantUnderPair a b (⨆ i, (U i).mapVector (v i) : M.Sub ι) ∧
      d.inducedMap ι (⨆ i, (U i).mapVector (v i)) = ⨆ i, ((d.inducedMap Unit (U i)).mapVector (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨isInvariantUnderPair_bot, d.split_bot⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(isInvariantUnderPair_mapVector _ (hU i)).sup2 ih.1, by rw [sup _ _ (isInvariantUnderPair_mapVector _ (hU i)) ih.1, ih.2, inducedMap_mapVector]⟩
end Sum

section GroundRelation
variable {d : DimensionPreservingMap M N} {a' : N.F} (hCompat : AsymptoticCompatibility d a a') (h : Filtration2.IsOpposite a b)
include hCompat h

theorem toFiltration_opposite_eq : d.toFiltration3 b = a' := by
  have of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 a) (d.toFiltration3 b) :=
    d.transfer_isOpposite_of_dist_eq h (Filtration2.dist_map_eq_of_inner_eq _ _ _ ((inner_comm _ _).trans ((hCompat.pairing_preserved b).trans (inner_comm _ _))))
  exact hCompat.isOpposite.box_right_cancel (hCompat.eval_pairing_cancels b) hCompat.isOpposite.compatible_right (Eq.trans of_equiv2.symm (Eq.symm hCompat.isOpposite.symm))

theorem toFiltration_box_opposite {y : M.F} (hy : Filtration2.CancelsOnSteps a b y) : d.toFiltration3 (y ⊞₂ b) = d.toFiltration3 y ⊞₂ a' := by
  rw [d.transfer_add_of_inner_eq, toFiltration_opposite_eq hCompat h]
  rw [toFiltration_opposite_eq hCompat h, hCompat.isOpposite.inner_opposite_eq_neg (hCompat.eval_pairing_cancels y), hCompat.pairing_preserved, h.inner_opposite_eq_neg hy]
end GroundRelation

theorem dim_matrix_steps_of_common_opposites {a b b' : M.F} (h : Filtration2.IsOpposite a b) (h' : Filtration2.IsOpposite a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, Filtration2.CancelsOnSteps a b (x i) ∧ Filtration2.CancelsOnSteps a b' (x i))
    (hy : ∀ k, Filtration2.CancelsOnSteps a b (y k) ∧ Filtration2.CancelsOnSteps a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    relativeDimension (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔ (⨆ k, mapVector (v' k) ((y k ⊞₂ b).step (β k)))) =
    relativeDimension (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔ (⨆ k, mapVector (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', hCompat, sup⟩ := exists_asymptotic_map_preserving_sup a
  have read : ∀ c, Filtration2.IsOpposite a c → (∀ i, Filtration2.CancelsOnSteps a c (x i)) → (∀ k, Filtration2.CancelsOnSteps a c (y k)) →
      relativeDimension (M := M) ((⨆ i, mapVector (v i) ((x i).step (α i))) ⊔ (⨆ k, mapVector (v' k) ((y k ⊞₂ c).step (β k)))) =
      relativeDimension (M := N) ((⨆ i, mapVector (v i) ((d.toFiltration3 (x i)).step (α i))) ⊔
        (⨆ k, mapVector (v' k) ((d.toFiltration3 (y k) ⊞₂ a').step (β k)))) := fun c hc hxCancel hyCancel => by
    obtain ⟨hInvX, e₁⟩ := split_and_map_iSup_mapVector (sup c hc ρ) v fun i => hxCancel i (α i)
    obtain ⟨hCompatBox, e₂⟩ := split_and_map_iSup_mapVector (sup c hc ρ) v' fun k => hc.compatible_box (hyCancel k) hc.compatible_right (β k)
    rw [← d.rank_split_eq, sup c hc ρ _ _ hInvX hCompatBox, e₁, e₂]
    simp only [← d.toFiltration_step, toFiltration_box_opposite hCompat hc (hyCancel _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end AuxiliaryTheory.PrimeCoordinates.FiltrationGeometry2
