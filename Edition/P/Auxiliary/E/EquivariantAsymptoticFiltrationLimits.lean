/- Reading edition
For G-invariant V, flag ultralimits give equivariant maps preserving opposite pairs that
cancel on V-steps. Transferred distance is the infimum over common shifts by t • V for t
≥ 0. Additivity of pairing with V preserves distance and yields a flag pairing identity.
-/

module

public import P.Auxiliary.U.UltraproductMapsActionsAndFiltrations
import P.Auxiliary.C.ConeMetricMidpoints
import P.Auxiliary.U.UltralimitsOfFiltrationSequences

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
open MetricCone
theorem exists_equivariant_flag_ultralimit (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.actOnFiltration g V = V) : ∃ (C : ℕ → M.DescendingFlag) (𝒰 : Ultrafilter ℕ) (N : FiniteRankModel.{u} R)
      (U : UltraLimit 𝒰 (fun i => (C i).gradedModel) N) (V' : N.F) (b : GroupAction2 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V V' ∧ (U.pushforward2 fun i => (C i).pushforward2).IsEquivariant a b ∧
      (∀ g, b.actOnFiltration g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V)) (powFiltration ι V')
        ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) := exists_invariant_ultralimit M V a hV
theorem UltraLimit.isOpposite_of_eventually_isOpposite {M N : FiniteRankModel.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{u} R}
    (U : UltraLimit 𝒰 P N) (d : ∀ i, DimensionPreservingMap M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), Filtration2.IsOpposite ((d i).toFiltration3 n) ((d i).toFiltration3 n')) :
    Filtration2.IsOpposite ((U.pushforward2 d).toFiltration3 n) ((U.pushforward2 d).toFiltration3 n') := by
  rw [Filtration2.IsOpposite, U.pushforward_eq_ultralimitFiltration, U.pushforward_eq_ultralimitFiltration, ← ((U.latticeUltraproduct Unit).ultraproduct_boxplus (UltraLimit.uniformlyApproximable_mapFiltration d n) (UltraLimit.uniformlyApproximable_mapFiltration d n')).2,
    (U.latticeUltraproduct Unit).ultraproduct_congr (y := fun _ => Filtration2.const 0) h, ((U.latticeUltraproduct Unit).ultraproduct_const 0).2, Filtration2.zero_eq_const]
theorem exists_equivariant_compatible_map (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.actOnFiltration g V = V) : ∃ (N : FiniteRankModel.{u} R) (d : DimensionPreservingMap M N) (V' : N.F) (b : GroupAction2 G N),
      AsymptoticCompatibility d V V' ∧ d.IsEquivariant a b ∧ (∀ g, b.actOnFiltration g V' = V') ∧
      (∀ n n' : M.F, Filtration2.IsOpposite n n' → Filtration2.CancelsOnSteps n n' V → Filtration2.IsOpposite (d.toFiltration3 n) (d.toFiltration3 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι (d.toFiltration3 V)) (powFiltration ι V') (d.inducedMap ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := exists_equivariant_flag_ultralimit M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.isOpposite_of_eventually_isOpposite _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).isOpposite_gradedFiltration h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.compatible_elements_closed.2.1, h.compatible_elements_closed.1, hk t]
def GroupAction2.triv (G : Type) [Group G] (M : FiniteRankModel.{u} R) : GroupAction2 G M :=
  ⟨⟨fun _ => SubmoduleModel.Hom.id2 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem exists_asymptotic_compatibility (M : FiniteRankModel.{u} R) (V : M.F) :
    ∃ (N : FiniteRankModel.{u} R) (d : DimensionPreservingMap M N) (V' : N.F), AsymptoticCompatibility d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_equivariant_compatible_map M V (GroupAction2.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace AsymptoticCompatibility
variable {M N : FiniteRankModel.{u} R} {d : DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : AsymptoticCompatibility d V V')
include h
theorem transfer_add_smul (x : M.F) (t : ℝ≥0) : d.toFiltration3 (x ⊞₂ t • V) = d.toFiltration3 x ⊞₂ t • d.toFiltration3 V := by
  rw [d.transfer_add_of_inner_eq, d.transfer_smul]
  rw [d.transfer_smul, inner_smul_right2, inner_smul_right2, h.pairing_preserved]
theorem dist_transfer_eq_iInf (x y : M.F) : dist (d.toFiltration3 x) (d.toFiltration3 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_dist_shift V x y)
theorem preserves_dist_of_additivity {x y : M.F} (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) : dist (d.toFiltration3 x) (d.toFiltration3 y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_add_add_of_gram_additive (by simp only [inner_smul_left2, e, mul_add])
  simp only [h.dist_transfer_eq_iInf, flat, ciInf_const]
end AsymptoticCompatibility
theorem DescendingFlag.preserves_pairing_of_additivity {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) :
    pairing2 (C.gradedFiltration x) (C.gradedFiltration y) = pairing2 x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_add_add_of_gram_additive (by simp only [inner_smul_left2, e, mul_add])
  have ge := C.iInf_dist_add_smul_le_dist_graded hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.pushforward2.toFiltration3 x) (C.pushforward2.toFiltration3 y) = dist x y :=
    le_antisymm (by simpa using C.pushforward2.lipschitz_one_transfer.dist_le_mul x y) ge
  rw [← C.induced_eq_graded_filtration, ← C.induced_eq_graded_filtration, pairing2, pairing2, eq, C.pushforward2.normOf_transfer, C.pushforward2.normOf_transfer]
theorem dist_add_smul_eq_of_gram_add {M : FiniteRankModel.{u} R} {V x y : M.F} (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_add_add_of_gram_additive (by simp only [inner_smul_left2, e, mul_add])
end FiniteRankModel

end AuxiliaryTheory
