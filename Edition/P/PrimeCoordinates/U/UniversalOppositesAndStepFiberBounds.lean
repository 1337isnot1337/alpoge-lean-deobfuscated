/- Reading edition
Lifts compatible families to a model with universal opposites for fixed points. At mass one,
a universal pairing bound ε controls the swapped pairing by ε times the dual product norm.
-/

module

public import P.PrimeCoordinates.E.EquivariantStepFiberTransport
public import P.PrimeCoordinates.C.ConjugationLimitExtensions
import P.PrimeCoordinates.E.EquivariantSystemsGeneratedByBasicSteps
import P.PrimeCoordinates.M.MinimalEquivariantDimensionMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem exists_universal_opposites_transfer (O : AdmissibleData K (finitaryGL p)) {ι : Type} (𝒢 : ι → EquivariantFiltrationPair O.a)
    (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ O_lift : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O₁.a) (j :
        EquivariantEmbedding O_lift.a O₁.a) (liftedFamily : ι → EquivariantFiltrationPair O_lift.a),
      HasUniversalOppositesForFixedPoints O_lift.a ∧ ∀ i, d.MapsBasePair (𝒢 i) ((liftedFamily i).transfer3 j) := by
  obtain ⟨O₁, d, hMapOpp, min⟩ := exists_minimal_opposite_preserving_map O (fun i => (𝒢 i).f 0) (fun i =>
      (𝒢 i).h 0) fun i => (𝒢 i).isOpposite_base
  let mappedFamily : ι → EquivariantFiltrationPair O₁.a := fun i => (𝒢 i).map d (hMapOpp i)
  have h₁ : ∀ i k, Compatible3 (mappedFamily i) (mappedFamily k) := fun i k =>
    ((mapsBasePair_of_preservesOpposite d (hMapOpp i)).realizations_compatible (mapsBasePair_of_preservesOpposite d
        (hMapOpp k)) (h i k)).1
  obtain ⟨O_lift, j, liftedFamily, eqv, cl, gen⟩ := exists_generated_equivariant_lift O₁ mappedFamily
  refine ⟨O₁, O_lift, d, j, liftedFamily, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.toFiltration3 g (j.toFiltration3 u) = j.toFiltration3 u := fun g => by rw [← j.toFiltration_equivariant, hu]
  obtain ⟨O₂, c, V', hAsymptoticCompat, -⟩ := exists_fixed_asymptotic_ext O₁ (j.toFiltration3 u) fix
  have hMinOpposite := min O₂ c fun i => (opposite_cancels_map hAsymptoticCompat (hMapOpp i) fun t =>
    cell_split_of_fixed_in_approx_closure (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (Filtration2.step · t) (fix g)).1
  let 𝒰 : Set (O_lift.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.inducedMap Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.split_top Unit).trans j.hom.app_top.symm⟩
  have hSetEqUniv : ∀ κ [Fintype κ], O_lift.M.approxClosure 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (FiniteRankModel.generated_closure_mono ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := exists_hom_of_span_dim_eq (j.pushforward2.trans c).toDimensionPreservingMap top hSetEqUniv fun m n t A hA => by
    choose B hB using hA
    have e := congrFun hMinOpposite ⟨m, n, t, B⟩
    simp only [mappedSpanDimension, EquivariantDimensionMap.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.size2, FiniteRankModel.app_iSup_finite]
    simp only [SubmoduleModel.Hom.app_vectorImage]
    exact e
  have size2 : ∀ κ [Fintype κ] (A : O_lift.M.Sub κ), FiniteRankModel.relativeDimension (M := O₂.M) (φ.app κ A) = FiniteRankModel.relativeDimension A :=
    fun κ _ A => by rw [hφ, FiniteRankModel.DimensionPreservingMap.rank_split_eq]
  have toFiltration3 : ∀ x, FiniteRankModel.mapFiltration φ (size2 Unit) x = c.toFiltration3 (j.toFiltration3 x) :=
      fun x => Filtration2.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, size2, V', toFiltration3 u ▸ hAsymptoticCompat.isOpposite, fun x =>
      toFiltration3 u ▸ toFiltration3 x ▸ hAsymptoticCompat.eval_pairing_cancels _⟩
set_option linter.unusedVariables false in
theorem EquivariantFamilyData.gram_shifted_vertex_products_le (hM : M.mass2 = 1) (hc :
    HasUniversalOppositesForFixedPoints a) {X : EquivariantFiltrationPair a} {ε ε' : ℝ} (Φ : EquivariantFamilyData X ε)
    (hΦ : Φ.HasUniversalPairingLowerBound ε)
    (Ψ : EquivariantFamilyData X.dual ε') : pairing2 Φ.shiftedVertexProduct (a.toFiltration3
        (swapCoords p 0 1) Ψ.shiftedVertexProduct) ≤ ε * norm2 Ψ.shiftedVertexProduct := by
  have hw := Ψ.shiftedVertexProduct_invariant
  refine (gram_le_vertexProduct_of_fixed hw Φ.action_shiftedVertexProduct_eq).trans
      ((Φ.gram_shiftedVertexProduct_fixed_le hc hΦ (vertexProduct_swapOrbit_invariant hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((isSwapSymmetric_swapOrbit hw).norm_limit_le2.trans_eq (norm_mapFiltration _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end AuxiliaryTheory.PrimeCoordinates
