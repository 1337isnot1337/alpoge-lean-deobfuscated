/- Reading edition
For finite compatible pairs, builds a step fiber (shifted norm² ≤ S²/2) via ultrapower
under universal opposites and extends affine-compatibly with IsExtremalWitness.
-/

module

public import P.PrimeCoordinates.S.StepFiberGramComparison
public import P.PrimeCoordinates.U.UltralimitsOfApproximateStepFibers
public import P.PrimeCoordinates.U.UniversalOppositesAndStepFiberBounds
public import P.PrimeCoordinates.S.SupportPointEquivariantExtension
public import P.PrimeCoordinates.S.StepFiberNormIdentities
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.PrimeCoordinates.E.EquivariantEmbeddingInvariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
private theorem norm_sq_add_le_of_obtuse {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ u w : X}
    (hu : norm2 u ^ 2 ≤ pairing2 σ u) (hw : norm2 w ^ 2 ≤ pairing2 σ w) (h : pairing2 u w ≤ 0) : norm2 u ^ 2 + norm2 w ^ 2 ≤ norm2 σ ^ 2 := by
  have h₁ := inner_add_le_inner_box σ u w
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm σ (u ⊞₂ w))
  have h₃ := normOf_box_sq u w
  nlinarith [sq_nonneg (norm2 σ - norm2 (u ⊞₂ w))]
open EmbeddingTransfer in
theorem exists_stepFiber_halfBound {O0 O₁ : AdmissibleData K (finitaryGL p)} (j : EquivariantEmbedding O0.a O₁.a) (hc : HasUniversalOppositesForFixedPoints O0.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → EquivariantFiltrationPair O0.a) (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : AdmissibleData K (finitaryGL p)) (i : EquivariantEmbedding O₁.a O₂.a) (Φ : EquivariantFamilyData (((𝒢 i₀).transfer3 j).transfer3 i) 0),
      (∀ k, Φ.HasDefectBound (((𝒢 k).transfer3 j).transfer3 i) 0) ∧
      norm2 Φ.shiftedVertexProduct ^ 2 ≤ (((𝒢 i₀).transfer3 j).transfer3 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ hPhiStep hDefect cut using fun n => exists_step_fibers_with_defect_bounds O0.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => EquivariantFamilyData.gram_shifted_vertex_products_le O0.one hc (Φ n) (hPhiStep n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) O₁.identityDefect
  have one : ∀ _ : ℕ, O₁.M.mass2 = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨hLimitLeft, hbl⟩, ⟨hLim, hLimitSpec⟩, hK, -⟩ := EquivariantFamilyData.exists_zero_error_ultralimit E hε fun n => (Φ n).map O0.one j
  obtain ⟨limitPoint, ⟨hBddQ, hbq⟩, ⟨hLimQ, hLimitSpec2⟩, -⟩ :=
    EquivariantFamilyData.exists_zero_error_ultralimit (E.restrictAction (tau2 p)) hε fun n => (Ψ n).map O0.one (j.restrictAction (tau2 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).map_defect_bound O0.one j (hDefect n k), ?_⟩
  simp only [EquivariantFamilyData.map_shiftedVertexProduct, EquivariantFamilyData.map_sig, EquivariantEmbedding.toFiltration_restrict] at hLimitLeft hbl hLim hLimitSpec hBddQ hbq hLimQ hLimitSpec2
  replace hbq : limitPoint.shiftedVertexProduct = E.U.lim fun n => j.toFiltration3 (Ψ n).shiftedVertexProduct := hbq
  replace hLimitSpec2 : limitPoint.sig = E.U.lim fun n => j.toFiltration3 (Ψ n).sig := hLimitSpec2
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.toFiltration3 (swapCoords p 0 1) limitPoint.shiftedVertexProduct := ⟨_, rfl⟩
  have hLimit3 : w = E.U.lim fun n => j.toFiltration3 (O0.a.toFiltration3 (swapCoords p 0 1) (Ψ n).shiftedVertexProduct) := by
    simp only [hw, hbq, E.action_ultralimitFiltration _ hBddQ, j.toFiltration_equivariant]
  have hHyperfilterBound : UniformlyTruncatableAlong (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.toFiltration3 (O0.a.toFiltration3 (swapCoords p 0 1) (Ψ n).shiftedVertexProduct) :=
    hBddQ.of_eventually_measure_eq fun n => by rw [j.toFiltration_equivariant]; exact FiniteRankModel.marginalMeasure_mapFiltration _ _ _
  have hNormEq : norm2 w = norm2 limitPoint.shiftedVertexProduct := hw ▸ ResidualDecomposition.normFromZero_action _ _ _
  have hGramNonpos : pairing2 Φ'.shiftedVertexProduct w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_scaled_norm one hBddQ)
    rw [zero_mul] at lim
    rw [hbl, hLimit3]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_scaled_inner one hLimitLeft hHyperfilterBound) lim fun n => ?_
    simpa only [gram_toFiltration2, normFromZero_toFiltration] using indep n
  have col : norm2 w ^ 2 ≤ pairing2 Φ'.sig w := by
    have lim := (E.U.tendsto_scaled_inner one hLimQ hBddQ).sub hε
    have lim' := E.U.tendsto_scaled_inner one hLim hHyperfilterBound
    rw [sub_zero, ← hLimitSpec2, ← hbq, limitPoint.gram_sig_shifted, ← hNormEq] at lim
    rw [← hLimitSpec, ← hLimit3] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [gram_toFiltration2] using cut n
  have sum := norm_sq_add_le_of_obtuse Φ'.gram_sig_shifted.ge col hGramNonpos
  have low := limitPoint.half_S_sq_le_norm_shifted_sq T.src.one
  rw [transfer_S O₁.one, transfer_S O0.one, dual_S O0.one] at low
  rw [Φ'.norm_sig_sq T.src.one, hNormEq] at sum
  rw [transfer_S O₁.one, transfer_S O0.one] at sum ⊢
  linarith
theorem exists_compatible_extension2 (O : AdmissibleData K (finitaryGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair O.a) (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (𝒢' : ι → EquivariantFiltrationPair O'.a) (P : EquivariantFiltrationPair O'.a),
      (∀ i, d.MapsBasePair (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible3 (𝒢' i) P) ∧ IsExtremalWitness (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := exists_conjugation_limit_ext succEmbedding O.identityDefect
  obtain ⟨O₁, O0, d₁, j, family0, hc, h₁⟩ := exists_universal_opposites_transfer T.src (fun i => (𝒢 i).transfer3 σ.E.i)
    fun i k => (transfer_compatible_iff _).2 (h i k)
  have h₀ : ∀ i k, Compatible3 (family0 i) (family0 k) := fun i k =>
    (transfer_compatible_iff j).1 ((h₁ i).realizations_compatible (h₁ k) ((transfer_compatible_iff _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := exists_stepFiber_halfBound j hc family0 h₀ i₀
  obtain ⟨companion, c, b', hgr, hb'⟩ := exists_fixed_asymptotic_ext (O₂.restrictAction (reindexHom p succEmbedding)) Φ.b Φ.action_b_eq
  obtain ⟨Q, -, hQBase, hQAux, hdist, hG⟩ := Φ.exists_residual_vector_system O₂.one hb c hgr hb'
  obtain ⟨OPrime, dExt, P, hP, hG'⟩ := Q.exists_filtrationPair_extension companion hQBase
  choose G₃ hAffineRound hQ using fun k => hG _ (hK k)
  choose comparisonFamily hAffineExt hcomp using fun k => hG' _ (hQ k)
  have hCompositeMap : ∀ k, (σ.E'.i.pushforward2.trans ((d₁.restrictAction _).trans ((i₂.pushforward2.restrictAction _).trans (c.trans dExt)))).MapsBasePair
      (𝒢 k) (comparisonFamily k) := fun k =>
    ((affine_compatible_transfer σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.src_transport_eqv (𝒢 k))).trans
      (((h₁ k).reindex succEmbedding).trans (((affine_compatible_transfer i₂ _).reindex succEmbedding).trans ((hAffineRound k).trans (hAffineExt k))))
  refine ⟨OPrime, _, comparisonFamily, P, hCompositeMap, hcomp, refines_of_close_f0 OPrime.one (hcomp i₀)
    (x := (((family0 i₀).transfer3 j).transfer3 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := S_le_of_affine_compatible (O₂.restrictAction (reindexHom p succEmbedding)).one ((hAffineRound i₀).trans (hAffineExt i₀))
    rw [reindex_S O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := projectiveStarNorm_le_map companion.one dExt.toDimensionPreservingMap fun s => Q.F (projectiveVector s)
    have h₃ : P.vectorStarNormSq = projectiveStarNorm (fun s => dExt.toDimensionPreservingMap.toFiltration3 (Q.F (projectiveVector s))) ^ 2 := by
      simp only [vectorStarNormSq, vectorStarAtInfinity, projectiveStarNorm, fun s => hP _ (projectiveVector_ne_zero s)]; rfl
    have h₄ : norm2 (P.f 0) = norm2 (Q.F (e p 0)) := by
      rw [f, hP _ (e_ne_zero2 0)]; exact norm_toFiltration _ _
    rw [h₃, h₄]
    exact hQAux.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (e_ne_zero2 0), (hAffineExt i₀).1, (hAffineRound i₀).1, reindex_f]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (lipschitz_toFiltration dExt.toDimensionPreservingMap).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.toFiltration3 ((((family0 i₀).transfer3 j).transfer3 i₂).f 1))
    rw [toFiltration_smul] at h₂
    simpa [EquivariantDimensionMap.toFiltration3] using h₂

end AuxiliaryTheory.PrimeCoordinates
