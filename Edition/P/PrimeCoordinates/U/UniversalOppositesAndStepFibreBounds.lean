/- Reading edition
Transfers compatible filtration pairs to a setting with universal opposites for fixed
points and bounds Gram pairings of shifted vertex products after swapping coordinates.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData
public import P.PrimeCoordinates.C.ConjugationLimitExtensionsPart2
import P.PrimeCoordinates.E.EquivariantSubmodelGeneration
import P.PrimeCoordinates.M.MatrixSpanDimensionLimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem exists_universal_opposites_transfer (O : AdmissibleData K (finitaryGL p)) {ι : Type} (𝒢 : ι → EquivariantFiltrationPair O.a)
    (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ sourceFamily : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O₁.a) (j : EquivariantEmbedding sourceFamily.a O₁.a) (liftedPairs : ι → EquivariantFiltrationPair sourceFamily.a),
      HasUniversalOppositesForFixedPoints sourceFamily.a ∧ ∀ i, d.AffineCompatible (𝒢 i) ((liftedPairs i).transfer3 j) := by
  obtain ⟨O₁, d, hd, hOSpec⟩ := exists_minimal_opposite_preserving_map O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).of_equiv2
  let mappedFamily := fun i => (𝒢 i).map d (hd i)
  obtain ⟨sourceFamily, j, liftedPairs, heqv, hGenAux, hgen⟩ := exists_generated_equivariant_lift O₁ mappedFamily
  refine ⟨O₁, sourceFamily, d, j, liftedPairs, fun u hu => ?_, heqv⟩
  have hc k i : Compatible3 (mappedFamily k) (mappedFamily i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(map_cancellation_and_gram _ (hd i) h₁).1, (map_cancellation_and_gram _ (hd i) h₂).1, (map_cancellation_and_gram _ (hd i) h₃).1,
      (map_cancellation_and_gram _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.toFiltration3 g (j.toFiltration3 u) = j.toFiltration3 u := fun g => by rw [← j.toFiltration_equivariant, hu]
  obtain ⟨O', c, V', hVSpec, -⟩ := exists_fixed_asymptotic_ext O₁ (j.toFiltration3 u) hV
  have hFamilySpec := hOSpec O' c fun i => (opposite_cancels_map hVSpec (hd i) fun t => cell_split_of_fixed_in_approx_closure
    (fun k => hc k i) (hGenAux (u.step t)) fun g => congrArg (Filtration2.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := exists_hom_of_span_dim_eq (j.pushforward2.trans c).toDimensionPreservingMap
    (𝒰 := {S | ∃ B, d.inducedMap Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.graph_subgroup_top_eq, SubmoduleModel.Hom.app_top]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (FiniteRankModel.generated_closure_mono
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : FiniteRankModel.size2 (matrixColumnSpan t fun i => c.inducedMap Unit (d.inducedMap Unit (B i))) =
        FiniteRankModel.size2 (matrixColumnSpan t fun i => d.inducedMap Unit (B i)) := congrFun hFamilySpec ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.size2, matrixColumnSpan, FiniteRankModel.PreservesDim.app_iSup j.size2]
      simp only [SubmoduleModel.Hom.app_vectorImage]
  have hl : FiniteRankModel.PreservesDim φ := fun ι _ A => by rw [hφ]; exact (j.pushforward2.trans c).rank_split_eq ι A
  have e x : FiniteRankModel.mapFiltration φ (hl Unit) x = c.toFiltration3 (j.toFiltration3 x) := Filtration2.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [hVSpec.of_equiv2, hVSpec.eval_pairing_cancels _]

set_option linter.unusedVariables false in
theorem EquivariantFamilyData.gram_shifted_vertex_products_le (hM : M.mass2 = 1) (hc : HasUniversalOppositesForFixedPoints a) {X : EquivariantFiltrationPair a} {ε ε' : ℝ} (Φ : EquivariantFamilyData X ε)
    (hΦ : Φ.BoundedTensorSublattice ε) (Ψ : EquivariantFamilyData X.dualValuation ε') :
    pairing2 Φ.shiftedVertexProduct (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) ≤ ε * norm2 Ψ.shiftedVertexProduct := by
  have hw := Ψ.shiftedVertexProduct_invariant
  calc pairing2 Φ.shiftedVertexProduct (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct)
      ≤ pairing2 Φ.shiftedVertexProduct (vertexProduct fun n => a.toFiltration3 (swapCoords p 0 n) Ψ.shiftedVertexProduct) := gram_le_vertexProduct_of_fixed hw Φ.action_shiftedVertexProduct_eq
    _ ≤ ε * norm2 (vertexProduct fun n => a.toFiltration3 (swapCoords p 0 n) Ψ.shiftedVertexProduct) :=
        Φ.gram_shiftedVertexProduct_fixed_le hc hΦ (vertexProduct_swapOrbit_invariant hw)
    _ ≤ ε * norm2 Ψ.shiftedVertexProduct :=
        mul_le_mul_of_nonneg_left ((isSwapSymmetric_swapOrbit hw).norm_limit_le2.trans (norm_mapFiltration _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end AuxiliaryTheory.PrimeCoordinates
