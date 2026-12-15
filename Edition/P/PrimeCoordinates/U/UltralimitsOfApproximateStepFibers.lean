/- Reading edition
Establishes ultralimit formulas for filtration operations and constructs a zero-error step
fiber from approximate fibers whose errors tend to zero.
-/

module

public import P.PrimeCoordinates.E.EquivariantStepFiberTransport
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.PrimeCoordinates.E.EquivariantEmbeddingInvariants
import P.Auxiliary.U.UniformFiltrationTruncation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open EquivariantFiltrationPair
def UltrapowerExtension.upper_companion {G G' : Type} [Group G] [Group G'] {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T) (ρ : G' →* G) :
    UltrapowerExtension 𝒰 (S.upper_companion ρ) (T.upper_companion ρ) :=
  { toExt := E.toExt.upper_companion ρ, U := E.U, U' := E.U', i_eq_const := E.i_eq_const, iPrime_eq_const := E.iPrime_eq_const, inducedMap := E.inducedMap
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem IsFlatAt.truncate2 {N : I → FiniteRankModel.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : IsFlatAt 𝒰 fun i => (x i).truncate2 A :=
  FiltrationUltraproduct.uniformlyApproximableAlong.of_bounded (.of_forall fun i => Filtration2.truncate_supportedIn (x i) A)
theorem DimensionUltraproduct.tendsto_scaled_norm {N : I → FiniteRankModel.{0} K} {Ω} (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1) {x} (hx : IsFlatAt 𝒰 x) :
    Tendsto (fun i => norm2 (x i)) 𝒰 (𝓝 (norm2 (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  rw [← lim x hx]
  exact (V.latticeUltraproduct Unit).tendsto_scaled_norm hx
namespace UltrapowerExtension
variable {G : Type} [Group G] {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T) {x : I → S.src.M.F} (hx : IsFlatAt 𝒰 x)
include hx
theorem tendsto_gram_const (y : S.src.M.F) : Tendsto (fun n => pairing2 (x n) y) 𝒰 (𝓝 (pairing2 (E.U.lim x) (E.i.toFiltration3 y))) :=
  E.source_embedding_eq_lim_const y ▸ E.U.tendsto_scaled_inner (fun _ => S.src.one) hx (IsFlatAt.const y)
theorem flat_and_lim_box_const (y : S.src.M.F) :
    IsFlatAt 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.toFiltration3 y :=
  ⟨hx.box (fun _ => S.src.one) (IsFlatAt.const y), E.source_embedding_eq_lim_const y ▸ E.U.ultraproduct_boxplus (fun _ => S.src.one) hx (IsFlatAt.const y)⟩
theorem tendsto_defect_const (y y' : S.src.M.F) :
    Tendsto (fun n => sectionMassDefect y y' (x n)) 𝒰 (𝓝 (sectionMassDefect (E.i.toFiltration3 y) (E.i.toFiltration3 y') (E.U.lim x))) :=
  ((E.tendsto_gram_const hx y).add (E.tendsto_gram_const hx y')).neg
theorem tendsto_dist_truncate2 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate2 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate2 A))) :=
  E.U.ultraproduct_truncate (fun _ => S.src.one) A hx ▸ E.U.tendsto_dist_ultraproduct (fun _ => S.src.one) hx (IsFlatAt.truncate2 x A)
end UltrapowerExtension
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendsto_projective_star_norm {N : I → FiniteRankModel.{0} K} {Ω} (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, IsFlatAt 𝒰 (z s)) :
    Tendsto (fun i => projectiveStarNorm fun s => z s i) 𝒰 (𝓝 (projectiveStarNorm fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.exists_compatible_ultralimit h
  have hProjectedFiltration : ∀ v ∈ Finset.univ.map (embed2 (K := K) p), Filtration2.uniformlyApproximableAlong 𝒰 (z (Function.invFun (embed2 p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), projectiveStarNorm, projectiveStar]
  rw [support_fiber_limit_ultralimit p _ _ V (fun i => (h i).le) _ hProjectedFiltration]
  exact (V.latticeUltraproduct Unit).tendsto_scaled_norm (uniformly_approx_support_fiber_limit p _ _ (fun i => (h i).le) _ hProjectedFiltration)
variable {S T : admissibleDefect K (finitaryGL p)} (E : UltrapowerExtension 𝒰 S T) {X : EquivariantFiltrationPair S.src.a} {ε : I → ℝ}
open EmbeddingTransfer
omit [IsAlgClosed K] in
private theorem EquivariantFamilyData.H_law_eq_H_zero_law {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {η : ℝ} (Φ : EquivariantFamilyData X η) {j} (hj : j ≠ 0) :
    (Φ.H j).extendedGroupLaw = Φ.H₀.extendedGroupLaw := by
  obtain ⟨g, rfl⟩ := ResidualDecomposition.exists_move_weighted_copies hj
  rw [← Φ.G_equivariant g _ (e_ne_zero2 0)]
  exact FiniteRankModel.isoTransfer_preserves_total _ _ _
omit [IsAlgClosed K] in
private theorem flat_H_of_ne_zero (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) {j} (hj : j ≠ 0) :
    IsFlatAt 𝒰 fun n => (Φ n).H j := by
  refine IsFlatAt.of_eventually_measure_eq (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).H_law_eq_H_zero_law hj
  obtain ⟨A, hA⟩ := IsFlatAt.const (𝒰 := 𝒰) X.vectorStarAtInfinity (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem EquivariantFamilyData.exists_zero_error_fiber_lim_H (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) :
    ∃ Φ' : EquivariantFamilyData (X.transfer3 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass2 = 1 := fun _ => S.src.one
  have h₀ := flat_H_of_ne_zero hε Φ (e_ne_zero2 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    G_equivariant g j hj := by simp only [E.action_ultralimitFiltration _ (flat_H_of_ne_zero hε Φ hj), fun n => (Φ n).G_equivariant g j hj]
    H_smul_weight c j hc := by simp only [fun n => (Φ n).H_smul_weight c j hc]
    tail A := by
      rw [transfer_vectorStarAtInfinity, dist_toFiltration_truncate]
      exact le_of_tendsto_of_tendsto' (E.tendsto_dist_truncate2 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [transfer_vectorStarAtInfinity, normFromZero_toFiltration]
      exact le_of_tendsto_of_tendsto' ((E.U.tendsto_scaled_norm one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_degree_ultraproduct one h₀).abs hε fun n => (Φ n).mean
    admissibleMultiplicityFamilies i hi := le_of_tendsto_of_tendsto' (E.tendsto_defect_const h₀ _ _) hε fun n => (Φ n).admissibleMultiplicityFamilies i hi
    compatibility := by
      simp only [transfer_F, normFromZero_toFiltration]
      exact le_of_tendsto_of_tendsto' (((E.tendsto_gram_const h₀ _).add (E.tendsto_gram_const h₀ _)).sub_const _).abs hε
        fun n => (Φ n).compatibility
    importedPlaneHeightTheorem := ?_ }, fun _ => rfl⟩
  have label := fun s => E.flat_and_lim_box_const (flat_H_of_ne_zero hε Φ (projectiveVector_ne_zero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendsto_projective_star_norm E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, toFiltration_smul2] at lim
  simp only [transfer_doubleLowerThreshold, transfer_F, normFromZero_toFiltration]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).importedPlaneHeightTheorem
theorem EquivariantFamilyData.exists_limit_of_cauchy (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) :
    ∃ Φ' : EquivariantFamilyData (X.transfer3 E.i) 0,
      (IsFlatAt 𝒰 (fun n => (Φ n).shiftedVertexProduct) ∧ Φ'.shiftedVertexProduct = E.U.lim fun n => (Φ n).shiftedVertexProduct) ∧
      (IsFlatAt 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).HasDefectBound G (ε n)) → Φ'.HasDefectBound (G.transfer3 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).SlotIndex (ε n) Z) → Φ'.SlotIndex 0 (E.i.toFiltration3 Z)) ∧
      ∀ Y, (∀ n, (Φ n).CoordIndex (ε n) Y) → Φ'.CoordIndex 0 (Y.transfer3 E.i) := by
  obtain ⟨Φ', hH⟩ := EquivariantFamilyData.exists_zero_error_fiber_lim_H E hε Φ
  have h₀ := flat_H_of_ne_zero hε Φ (e_ne_zero2 0)
  have pairwise_H_basis : IsSwapSymmetric fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.pairwise_H_basis
  obtain ⟨witness, hLiftSpec⟩ := E.U.flat_and_lim_exchangeable_mean (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).pairwise_H_basis)
    (fun k n => (Φ n).H_law_eq_H_zero_law (e_ne_zero2 k)) pairwise_H_basis
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [EquivariantFamilyData.b, hH] using hLiftSpec.symm
  obtain ⟨scaleLift, hScaleSpec3⟩ := E.flat_and_lim_box_const witness ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨baseLift, hBaseSpec2⟩ := E.flat_and_lim_box_const h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨scaleLift, ?_⟩, ⟨baseLift, ?_⟩, fun G hG i hi => ?_, fun Z hZ hk => ?_, fun Y hY hk => ?_⟩
  · rw [EquivariantFamilyData.shiftedVertexProduct, hb, EquivariantFiltrationPair.h, transfer_H, ← toFiltration_smul2]
    exact hScaleSpec3.symm
  · rw [EquivariantFamilyData.sig, EquivariantFamilyData.H₀, hH, transfer_V_prime, ← toFiltration_smul2]
    exact hBaseSpec2.symm
  · rw [EquivariantFamilyData.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendsto_defect_const h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, transfer_F, gram_toFiltration2, normFromZero_toFiltration]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendsto_gram_const h₀ Z)
      fun n => hZ n ((cancelsOnSteps_toFiltration_iff E.i).1 hk)
  · simp only [hH, transfer_doubleLowerThreshold, transfer_F, transfer_H, ← toFiltration_box, normFromZero_toFiltration]
    exact ge_of_tendsto' (((((E.tendsto_gram_const h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((cancelsOnSteps_toFiltration_iff E.i).1 hk)

end AuxiliaryTheory.PrimeCoordinates
