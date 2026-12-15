/- Reading edition
Builds dimension-preserving maps and ultralimits of descending flags that asymptotically
absorb a fixed invariant filtration, keeping group equivariance, oppositeness, and
pairing-additive distances under the transport.
-/

module

public import P.Auxiliary.U.UltralimitTransferOfMaps
import P.Auxiliary.C.ConeMetricMidpointGramIdentities
import P.Auxiliary.U.UltralimitsOfFiltrationsAndFlags

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R : Type} [CommRing R]
open MetricCone

theorem dist_add_smul_eq_of_gram_add {M : FiniteRankModel.{u} R} {V x y : M.F} (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact dist_add_add_of_gram_additive (by simp only [inner_smul_left2, e, mul_add])

private theorem ultralimitFiltration_isOpposite {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)]
    {N : Type u} [CompleteValuedLattice N] (U : CompleteValuedLattice.UltraLimit 𝒰 L N) {x x' : ∀ i, Filtration2 (L i)} (hx : Filtration2.uniformlyApproximableAlong 𝒰 x)
    (hx' : Filtration2.uniformlyApproximableAlong 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), Filtration2.IsOpposite (x i) (x' i)) :
    Filtration2.IsOpposite (U.ultralimitFiltration x) (U.ultralimitFiltration x') := by
  classical
  let y : ∀ i, Filtration2 (L i) := fun i => if Filtration2.IsOpposite (x i) (x' i) then x i else 0
  let y' : ∀ i, Filtration2 (L i) := fun i => if Filtration2.IsOpposite (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.limit_eq_of_tendsto_dist hx t, U.limit_eq_of_tendsto_dist hx' t']
  refine U.limit_equiv (hx.of_tendsto_dist t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, MetricCone.box_zero 0]

theorem exists_equivariant_flag_ultralimit (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.toFiltration3 g V = V) : ∃ (C : ℕ → M.DescendingFlag) (𝒰 : Ultrafilter ℕ) (N : FiniteRankModel.{u} R)
      (U : UltraLimit 𝒰 (fun i => (C i).inducedMap) N) (V' : N.F) (b : GroupAction2 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AsymptoticCompatibility (U.pushforward2 fun i => (C i).pushforward2) V V' ∧ (U.pushforward2 fun i => (C i).pushforward2).IsEquivariant a b ∧
      (∀ g, b.toFiltration3 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        Filtration2.IsCellSplit (powFiltration ι ((U.pushforward2 fun i => (C i).pushforward2).toFiltration3 V)) (powFiltration ι V')
        ((U.pushforward2 fun i => (C i).pushforward2).inducedMap ι S) :=
  exists_invariant_ultralimit M V a hV

theorem UltraLimit.isOpposite_of_eventually_isOpposite {M N : FiniteRankModel.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteRankModel.{u} R}
    (U : UltraLimit 𝒰 P N) (d : ∀ i, DimensionPreservingMap M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), Filtration2.IsOpposite ((d i).toFiltration3 n) ((d i).toFiltration3 n')) :
    Filtration2.IsOpposite ((U.pushforward2 d).toFiltration3 n) ((U.pushforward2 d).toFiltration3 n') := by
  rw [U.induced_eq_graded_filtration, U.induced_eq_graded_filtration]
  exact ultralimitFiltration_isOpposite (U.ultraLimitSub Unit) (UltraLimit.uniformlyApproximable_mapFiltration (𝒰 := 𝒰) d n)
    (UltraLimit.uniformlyApproximable_mapFiltration (𝒰 := 𝒰) d n') h

theorem exists_equivariant_compatible_map (M : FiniteRankModel.{u} R) (V : M.F) {G : Type} [Group G] (a : GroupAction2 G M)
    (hV : ∀ g, a.toFiltration3 g V = V) : ∃ (N : FiniteRankModel.{u} R) (d : DimensionPreservingMap M N) (V' : N.F) (b : GroupAction2 G N),
      AsymptoticCompatibility d V V' ∧ d.IsEquivariant a b ∧ (∀ g, b.toFiltration3 g V' = V') ∧
      (∀ n n' : M.F, Filtration2.IsOpposite n n' → Filtration2.CancelsOnSteps n n' V → Filtration2.IsOpposite (d.toFiltration3 n) (d.toFiltration3 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), Filtration2.IsCellSplit (powFiltration ι (d.toFiltration3 V)) (powFiltration ι V') (d.inducedMap ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := exists_equivariant_flag_ultralimit M V a hV
  refine ⟨N, U.pushforward2 fun i => (C i).pushforward2, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.isOpposite_of_eventually_isOpposite _ (Filter.Eventually.of_forall fun i => ?_)
  rw [DescendingFlag.induced_eq_graded_filtration, DescendingFlag.induced_eq_graded_filtration]
  refine (C i).chain_transfer_equiv hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.compatible_elements_closed.2.1, hn.compatible_elements_closed.1, hn' t]

def GroupAction2.triv (G : Type) [Group G] (M : FiniteRankModel.{u} R) : GroupAction2 G M :=
  ⟨⟨fun _ => SubmoduleModel.Hom.id2 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem exists_asymptotic_compatibility (M : FiniteRankModel.{u} R) (V : M.F) :
    ∃ (N : FiniteRankModel.{u} R) (d : DimensionPreservingMap M N) (V' : N.F), AsymptoticCompatibility d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := exists_equivariant_compatible_map M V (GroupAction2.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace AsymptoticCompatibility
variable {M N : FiniteRankModel.{u} R} {d : DimensionPreservingMap M N} {V : M.F} {V' : N.F} (h : AsymptoticCompatibility d V V')
include h

theorem transfer_add_smul (x : M.F) (t : ℝ≥0) : d.toFiltration3 (x ⊞₂ t • V) = d.toFiltration3 x ⊞₂ t • d.toFiltration3 V := by
  have hs : pairing2 (d.toFiltration3 x) (d.toFiltration3 (t • V)) = pairing2 x (t • V) := by
    rw [d.transfer_smul, inner_smul_right2, inner_smul_right2, h.inner_eq_integral_mul]
  rw [d.transfer_add_of_inner_eq hs, d.transfer_smul]

theorem dist_transfer_eq_iInf (x y : M.F) :
    dist (d.toFiltration3 x) (d.toFiltration3 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_dist_shift V x y)

theorem preserves_pairing_of_additivity {x y : M.F} (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) :
    dist (d.toFiltration3 x) (d.toFiltration3 y) = dist x y := by
  rw [h.dist_transfer_eq_iInf]
  simp only [dist_add_smul_eq_of_gram_add e, ciInf_const]
end AsymptoticCompatibility

theorem DescendingFlag.preserves_pairing_of_additivity {M : FiniteRankModel.{u} R} (C : M.DescendingFlag) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : pairing2 V (x ⊞₂ y) = pairing2 V x + pairing2 V y) :
    pairing2 (C.gradedFiltration x) (C.gradedFiltration y) = pairing2 x y := by
  have h1 := C.iInf_dist_add_smul_le_dist_graded hC x y
  simp only [dist_add_smul_eq_of_gram_add e, ciInf_const] at h1
  have h2 := C.pushforward2.lipschitz_one_transfer.dist_le_mul x y
  have n1 := C.pushforward2.normOf_transfer x
  have hNormAux := C.pushforward2.normOf_transfer y
  simp only [DescendingFlag.induced_eq_graded_filtration, NNReal.coe_one, one_mul] at h2 n1 hNormAux
  simp only [pairing2, n1, hNormAux, le_antisymm h2 h1]
end FiniteRankModel

end AuxiliaryTheory
