/- Reading edition
Combines a Pythagorean Gram bound with step-fiber transfers to construct, for compatible
families of equivariant filtration pairs, an extension where all transferred pairs are
compatible with a single extremal witness.
-/

module

public import P.PrimeCoordinates.D.DualStepFibreGramComparisons
public import P.PrimeCoordinates.U.UltrapowerLimitsOfFiltrationPairs
public import P.PrimeCoordinates.U.UniversalOppositesAndStepFibreBounds
public import P.PrimeCoordinates.V.VectorFiltrationEquivariantExtension
public import P.PrimeCoordinates.S.StepFiberGramIdentities
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing
import P.PrimeCoordinates.E.EmbeddingTransferPreservesStructure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
private theorem norm_sq_add_le_of_obtuse {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ u w : X}
    (hu : norm2 u ^ 2 ≤ pairing2 σ u) (hw : norm2 w ^ 2 ≤ pairing2 σ w) (h : pairing2 u w ≤ 0) :
    norm2 u ^ 2 + norm2 w ^ 2 ≤ norm2 σ ^ 2 := by
  nlinarith [inner_box_left_of_compatible σ u w, normOf_box_sq u w, (le_abs_self _).trans (abs_inner_le_norm_mul_norm σ (u ⊞₂ w)),
    sq_nonneg (norm2 σ - norm2 (u ⊞₂ w)), normOf_nonneg σ, normOf_nonneg (u ⊞₂ w)]

open EmbeddingTransfer in
theorem exists_stepFiber_halfBound {sourceFamily O₁ : AdmissibleData K (finitaryGL p)} (j : EquivariantEmbedding sourceFamily.a O₁.a) (hc : HasUniversalOppositesForFixedPoints sourceFamily.a)
    {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair sourceFamily.a) (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : AdmissibleData K (finitaryGL p)) (i : EquivariantEmbedding O₁.a O₂.a) (Φ : EquivariantFamilyData (((𝒢 i₀).transfer3 j).transfer3 i) 0),
      (∀ k, Φ.HasDefectBound (((𝒢 k).transfer3 j).transfer3 i) 0) ∧
      norm2 Φ.shiftedVertexProduct ^ 2 ≤ (((𝒢 i₀).transfer3 j).transfer3 i).S ^ 2 / 2 := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) O₁.scaledGermValuation
  choose Φ Ψ hst hPhiStep hCut3 using fun n : ℕ =>
    exists_step_fibers_with_defect_bounds sourceFamily.one 𝒢 h i₀ (Nat.one_div_pos_of_nat (n := n))
  have t0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨Φ', ⟨uWitness, hu⟩, ⟨sWitness, hs⟩, hk, -⟩ :=
    EquivariantFamilyData.exists_limit_of_cauchy E t0 fun n => (Φ n).map sourceFamily.one j
  obtain ⟨auxMap, ⟨vWitness, hv⟩, ⟨wWitness, hw⟩, -⟩ :=
    EquivariantFamilyData.exists_limit_of_cauchy (E.upper_companion (tau2 p)) t0 fun n => (Ψ n).map sourceFamily.one (j.upper_companion (tau2 p))
  refine ⟨T.src, E.i, Φ', fun k => hk _ fun n => (Φ n).map_defect_bound sourceFamily.one j (hPhiStep n k), ?_⟩
  set g := swapCoords p 0 1
  have tg : IsFlatAt (hyperfilter ℕ) fun n => O₁.a.toFiltration3 g ((Ψ n).map sourceFamily.one (j.upper_companion (tau2 p))).shiftedVertexProduct :=
    IsFlatAt.of_eventually_measure_eq vWitness fun n => FiniteRankModel.isoTransfer_preserves_total _ _ _
  have hFiltrationLimit : T.src.a.toFiltration3 g auxMap.shiftedVertexProduct = E.U.lim _ := hv ▸ E.action_ultralimitFiltration g vWitness
  have pr : ∀ n, pairing2 ((Φ n).map sourceFamily.one j).shiftedVertexProduct (O₁.a.toFiltration3 g ((Ψ n).map sourceFamily.one (j.upper_companion (tau2 p))).shiftedVertexProduct) =
      pairing2 (Φ n).shiftedVertexProduct (sourceFamily.a.toFiltration3 g (Ψ n).shiftedVertexProduct) := fun n => by
    rw [EquivariantFamilyData.map_shiftedVertexProduct, EquivariantFamilyData.map_shiftedVertexProduct]
    exact (congrArg _ (j.toFiltration_equivariant g _).symm).trans (gram_toFiltration2 j _ _)
  have hip : pairing2 Φ'.shiftedVertexProduct (T.src.a.toFiltration3 g auxMap.shiftedVertexProduct) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hu ▸ hFiltrationLimit ▸ E.U.tendsto_scaled_inner (fun _ => O₁.one) uWitness tg)
      (by have := t0.mul (E.U.tendsto_scaled_norm (fun _ => O₁.one) vWitness); rwa [zero_mul] at this) fun n => ?_
    rw [pr, EquivariantFamilyData.map_shiftedVertexProduct, normFromZero_toFiltration]
    exact (Φ n).gram_shifted_vertex_products_le sourceFamily.one hc (hst n) (Ψ n)
  have hNormSqLeGram : norm2 (T.src.a.toFiltration3 g auxMap.shiftedVertexProduct) ^ 2 ≤ pairing2 Φ'.sig (T.src.a.toFiltration3 g auxMap.shiftedVertexProduct) := by
    rw [WeightedCopies.normFromZero_action, ← auxMap.gram_sig_shifted]
    refine le_of_tendsto_of_tendsto'
      (by have := (hw ▸ hv ▸ E.U.tendsto_scaled_inner (fun _ => O₁.one) wWitness vWitness).sub t0; rwa [sub_zero] at this)
      (hs ▸ hFiltrationLimit ▸ E.U.tendsto_scaled_inner (fun _ => O₁.one) sWitness tg) fun n => ?_
    simp only [EquivariantFamilyData.map_sig, EquivariantFamilyData.map_shiftedVertexProduct]
    change pairing2 (j.toFiltration3 _) (j.toFiltration3 _) - _ ≤ pairing2 (j.toFiltration3 _) (O₁.a.toFiltration3 g (j.toFiltration3 _))
    rw [← j.toFiltration_equivariant, gram_toFiltration2, gram_toFiltration2]
    exact hCut3 n
  have key := norm_sq_add_le_of_obtuse (le_of_eq (Φ'.gram_sig_shifted).symm) hNormSqLeGram hip
  have hΨ := auxMap.half_S_sq_le_norm_shifted_sq T.src.one
  simp only [Φ'.norm_sig_sq T.src.one, WeightedCopies.normFromZero_action, transfer_S O₁.one, transfer_S sourceFamily.one,
    dual_S sourceFamily.one] at hΨ key ⊢
  linarith

theorem exists_extension_with_compatible_pair (O : AdmissibleData K (finitaryGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair O.a)
    (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (𝒢' : ι → EquivariantFiltrationPair O'.a) (P : EquivariantFiltrationPair O'.a),
      (∀ i, d.AffineCompatible (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible3 (𝒢' i) P) ∧ IsExtremalWitness (𝒢' i₀) P := by
  obtain ⟨O₁, sourceFamily, d, j, hIndexAux, hc, hd⟩ := exists_universal_opposites_transfer O 𝒢 h
  obtain ⟨O₂, i, Φ, hk, hb⟩ := exists_stepFiber_halfBound j hc hIndexAux
    (fun i k => (transfer_compatible_iff j).1 ((hd i).realizations_compatible (hd k) (h i k)).1) i₀
  obtain ⟨T, ⟨σ⟩⟩ := exists_shift_weighted_dist_le succEmbedding O₂.scaledGermValuation
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁, Φ₁ = Φ.map O₂.one σ.E.i := ⟨_, rfl⟩
  obtain ⟨groupElement, c, b', hg, hb'⟩ := exists_fixed_asymptotic_ext (T.src.upper_companion (reindexHom p succEmbedding)) Φ₁.b Φ₁.action_b_eq
  obtain ⟨Q, hQ, hQAux, hs, hdist, hQProperty⟩ :=
    Φ₁.exists_rounded_family T.src.one
      (by rw [hΦ₁, EquivariantFamilyData.map_shiftedVertexProduct, EmbeddingTransfer.normFromZero_toFiltration, transfer_S O₂.one]; exact hb) c hg hb'
  obtain ⟨O', d', P, hP, hPAux⟩ := VectorFiltrationSystem.exists_extension_of_support_point groupElement Q hQAux
  have step : ∀ k, ∃ G : EquivariantFiltrationPair O'.a,
      ((((d.trans i.pushforward2).trans σ.E'.i.pushforward2).trans c).trans d').AffineCompatible (𝒢 k) G ∧ Compatible3 G P ∧
      G.f 0 = d'.toFiltration3 (c.toFiltration3 (((((hIndexAux k).transfer3 j).transfer3 i).transfer3 σ.E.i).f 1)) ∧
      ((((hIndexAux k).transfer3 j).transfer3 i).transfer3 σ.E.i).S ≤ G.S := fun k => by
    obtain ⟨G', hc', hQ'⟩ := hQProperty _ (hΦ₁ ▸ Φ.map_defect_bound O₂.one σ.E.i (hk k))
    obtain ⟨G, hd', hP'⟩ := hPAux G' hQ'
    have hComposedEq := ((((hd k).trans (affine_compatible_transfer i _)).trans ((affine_compatible_transfer σ.E'.i _).congr ⟨rfl, rfl⟩
      (σ.torsion_eq_iff_mod_eq _))).trans hc').trans hd'
    exact ⟨G, hComposedEq, hP', by rw [hd'.1, hc'.1, reindex_f, succEmbedding_apply],
      ((reindex_S T.src.one _ succEmbedding).symm.le.trans (S_le_of_affine_compatible T.src.one hc')).trans
        (S_le_of_affine_compatible groupElement.one hd')⟩
  choose 𝒢' hPairErrorBound hcomp hi₀ using step
  refine ⟨O', _, 𝒢', P, hPairErrorBound, hcomp, refines_of_close_f0 O'.one (hcomp i₀)
    (x := ((((hIndexAux i₀).transfer3 j).transfer3 i).transfer3 σ.E.i).S ^ 2)
    (pow_le_pow_left₀ (normOf_nonneg _) (hi₀ i₀).2 2) ?_ ?_⟩
  · have hProjectiveVectorEq : ∀ s, P.F (projectiveVector s) = d'.toFiltration3 (Q.F (projectiveVector s)) := fun s => hP _ (projective_vector_ne_zero s)
    have hR := projectiveStarNorm_le_map groupElement.one d'.toDimensionPreservingMap fun s => Q.F (projectiveVector s)
    change _ ≤ projectiveStarNorm (fun s => P.F (projectiveVector s)) ^ 2
    rw [funext hProjectiveVectorEq, show P.f 0 = d'.toFiltration3 (Q.F (e p 0)) from hP _ (e_ne_zero2 0), EquivariantDimensionMap.toFiltration3,
      norm_toFiltration]
    exact hs.trans (pow_le_pow_left₀ (normOf_nonneg _) hR 2)
  · rw [(hi₀ i₀).1, show P.f 0 = d'.toFiltration3 (Q.F (e p 0)) from hP _ (e_ne_zero2 0), EquivariantDimensionMap.toFiltration3,
      EquivariantDimensionMap.toFiltration3, ← toFiltration_smul, ← hdist]
    exact pow_le_pow_left₀ dist_nonneg (by simpa using (lipschitz_toFiltration d'.toDimensionPreservingMap).dist_le_mul _ _) 2

end AuxiliaryTheory.PrimeCoordinates
