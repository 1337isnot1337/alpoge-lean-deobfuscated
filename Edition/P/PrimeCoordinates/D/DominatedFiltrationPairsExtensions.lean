/- Reading edition
Introduces filtration pairs dominated by a bounded profile and multiple of the base pair,
showing domination persists under pushforward and duality, and builds extensions realizing
rounded profiles with compatibility guarantees.
-/

module

public import P.PrimeCoordinates.E.ExtensionStepsAtRegularRoundingLevels
public import P.PrimeCoordinates.D.DenseScaleApproximationExistence
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing
import P.PrimeCoordinates.C.CoordinateTwoVanishingPositivity
import P.PrimeCoordinates.O.OppositeCandidateSharedIntervalData
import P.PrimeCoordinates.F.FilteredVectorTransportAndFixedForms
import P.PrimeCoordinates.O.OverExtensionsAndDirectLimits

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
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
def IsDominated (G : EquivariantFiltrationPair σ.S.src.a) : Prop :=
  ∃ (γ : GaloisWeightFamily (p := p)) (C : ℝ≥0), σ.Has2 G γ ∧ Le G (C • σ.X)
theorem isDominated_base : σ.IsDominated σ.X := by
  have h := σ.smul_const_weight 1
  rw [EquivariantFiltrationPair.one_smul3] at h
  exact ⟨_, 1, h, by rw [EquivariantFiltrationPair.one_smul3]; exact Le.refl2 _⟩
theorem IsDominated.push {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) {T} (E : Ext σ.S T) :
    (σ.push E).IsDominated (G.transfer3 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, transfer_smul3 E.i C σ.X ▸ hC.transfer3 E.i⟩
theorem IsDominated.dualValuation {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) : σ.dualValuation.IsDominated G.dualValuation := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.dualValuation, dual_smul C σ.X ▸ hC.dualValuation⟩
omit [IsAlgClosed K] in
private theorem IsDominated.compatible2 {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) : Compatible3 σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem exists_step_fiber {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (Φ : EquivariantFamilyData (l • σ.X.transfer3 E.i) 0), Φ.Good E.i ∧
      T.d.toFiltration3 Φ.shiftedVertexProduct = (σ.push E).B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0 ∧
      ∀ G, σ.IsDominated G → Φ.HasDefectBound (G.transfer3 E.i) 0 := by
  obtain ⟨T, E, Φ, good, level2⟩ := σ.exists_regular_rounding_step_fiber hl
  have admissibleMultiplicityFamilies : ∀ G, σ.IsDominated G → Φ.HasDefectBound (G.transfer3 E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.has_defect_bound_of_regular_rounding hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [transfer_smul3]
  exact fun Φ good level2 admissibleMultiplicityFamilies => ⟨Φ, good, level2, admissibleMultiplicityFamilies⟩
private theorem gram_to_filtration {O O' : AdmissibleData K (finitaryGL p)} (i : EquivariantEmbedding O.a O'.a) (x y : O.M.F) :
    pairing2 (i.toFiltration3 x) (i.toFiltration3 y) = pairing2 x y :=
  gram_mapFiltration _ _ x y
private theorem cancelsAt_of_dual_transfer {O O' : AdmissibleData K (finitaryGL p)} (G : EquivariantFiltrationPair O.a)
    (i : EquivariantEmbedding (O.a.comp (tau2 p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.dualValuation.transfer3 i).cancelsAt j z) :
    (G.transfer3 i.twistTransfer).cancelsAt j z :=
  ((congrArg₂ (Filtration2.CancelsOnSteps · · z) (congrArg i.toFiltration3 (dual_f G j))
    (congrArg i.toFiltration3 (dual_h G j))).mp h).symm
theorem exists_fixed_correction2 {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.toFiltration3 u = (σ.push E).B.level2 (GaloisWeightFamily.const l).extendedProfile3 (GaloisWeightFamily.const l).roundingDeficit 0 ∧
      (∀ g, T.src.a.toFiltration3 (reindexHom p succEmbedding g) u = u) ∧ (σ.X.transfer3 E.i).cancelsAt 0 u ∧
      (∀ G, σ.IsDominated G → (G.transfer3 E.i).cancelsAt 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordForm2 p 2 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ pairing2 (Filtration2.indicator2 (E.i.hom.app Unit A)) u := by
  have hl' : IsRegularRoundingLevel p σ.dualValuation.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, level2⟩ := σ.dualValuation.exists_regular_rounding_step_fiber hl'
  have key : ∀ G, σ.IsDominated G → (G.dualValuation.transfer3 E.i).cancelsAt 0 Φ.shiftedVertexProduct ∧ (G.dualValuation.transfer3 E.i).cancelsAt 1 Φ.shiftedVertexProduct :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.dualValuation
      have hc : Compatible3 ((l • σ.dualValuation.X).transfer3 E.i) (G.dualValuation.transfer3 E.i) :=
        (transfer_compatible_iff E.i).2 (by simpa only [EquivariantFiltrationPair.one_smul3] using hG.compat.smul l 1)
      have hk := σ.dualValuation.has_defect_bound_of_regular_rounding hl' hG hC E.i Φ good
      exact ⟨(WeightedCopies.isOpposite_f_h _ 0).compatible_box (EquivariantFamilyData.HasDefectBound.hasDefectBound_b_cancels Φ hk).1
        ((WeightedCopies.isOpposite_f_h _ 0).compatible_smul hc.2.1 _), (Φ.levels_succ_of_defect_nonpos hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.upper_companion (tau2 p), E.twistTransfer, Φ.shiftedVertexProduct, ?_, fun g => ?_,
    cancelsAt_of_dual_transfer σ.X E.i 0 (key _ σ.isDominated_base).1,
    fun G hG => cancelsAt_of_dual_transfer G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine level2.trans ?_
    simp only [ProfileRealization.level2, ProfileRealization.map_realize, ProfileRealization.dual_realize]
    rw [box_comm]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.toFiltration3 (dual_h _ 0)) (congrArg E.i'.toFiltration3 (dual_f _ 0))
  · change T.src.a.toFiltration3 (tau2 p (reindexHom p succEmbedding g)) Φ.shiftedVertexProduct = Φ.shiftedVertexProduct
    rw [tau_reindexHom]
    exact Φ.action_shiftedVertexProduct_eq _
  · have h := PushLemmas.gram_shifted_vertex_nonneg Φ good (z := Filtration2.indicator2 A) (by
      show pairing2 _ (E.i.toFiltration3 (l • σ.X.dualValuation.h 0)) = 0
      rw [gram_to_filtration, inner_smul_right2, dual_h]
      exact mul_eq_zero_of_right _ (PushLemmas.gram_indicator_zero_of_cell_split σ.X hA (e_ne_zero2 0) (by simp)).1)
      fun v hWitness h₂ => by
        show pairing2 _ (E.i.toFiltration3 (l • σ.X.dualValuation.F v)) = 0
        rw [gram_to_filtration, inner_smul_right2]
        exact mul_eq_zero_of_right _ (PushLemmas.gram_indicator_zero_of_cell_split σ.X hA hWitness h₂).2
    rwa [EquivariantEmbedding.toFiltration3, mapFiltration_indicator] at h
private theorem hasDefectBound_of_eqv {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {Q : VectorFiltrationSystem a} {G G' : EquivariantFiltrationPair a}
    (h : Q.HasDefectBound G) (e : G'.Eqv G) : Q.HasDefectBound G' := by
  obtain ⟨e₁, e₂⟩ := e
  show Filtration2.CancelsOnSteps (G'.f 0) (G'.h 0) _ ∧ Filtration2.CancelsOnSteps (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem exists_rounded_family {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (Q : VectorFiltrationSystem T.src.a),
      (∀ v ≠ 0, T.d.toFiltration3 (Q.F v) = ((σ.push E).B.weight3 (GaloisWeightFamily.const l).roundedProfile).F v) ∧
      (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
      (∀ G, σ.IsDominated G → Q.HasDefectBound (G.transfer3 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordForm2 p 1 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ pairing2 (Filtration2.indicator2 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨extensionData⟩⟩ := exists_shift_weighted_dist_le succEmbedding σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, hCorrection, hpu⟩ := (σ.push extensionData.E).exists_fixed_correction2 (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, hStepFiber⟩ := ((σ.push extensionData.E).push E₁).exists_step_fiber (by simpa using hl)
  have link : PushLemmas.WeightedStepFiberCompatibility (((σ.push extensionData.E).push E₁).push E₂) l Φ (E₂.i.toFiltration3 u) :=
    { level_mem := by simpa using hl
      shiftedVertexProduct := hbl
      comm_eq := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [ProfileRealization.level2, ProfileRealization.map_realize]
        exact isoTransfer_add _ _ _ _
      fixed := fun g => by rw [← EquivariantEmbedding.toFiltration_equivariant, hfix]
      admissibleMultiplicityFamilies := (mapFiltration_cancelsOnSteps_iff _ _).2 hku }
  obtain ⟨T, E, Q, hF, hFEq11, hK, hpos⟩ := link.exists_rounded_family
  refine ⟨T, extensionData.E'.trans ((E₁.upper_companion (reindexHom p succEmbedding)).trans ((E₂.upper_companion (reindexHom p succEmbedding)).trans E)), Q,
    fun v hWitness => ?_, hFEq11, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v hWitness]
    simp only [ProfileRealization.map_realize]
    exact congrArg (fun x => E.i'.toFiltration3 (E₂.i'.toFiltration3 (E₁.i'.toFiltration3 x))) ((extensionData.tgt_transport_eqv _).F hWitness).symm
  · have hG₁ := (hG.push extensionData.E).push E₁
    exact hasDefectBound_of_eqv (hK _ ((transfer_compatible_iff E₂.i).2 hG₁.compatible2) (hStepFiber _ hG₁)
      ((mapFiltration_cancelsOnSteps_iff _ _).2 (hCorrection _ (hG.push extensionData.E))))
      ⟨congrArg (fun x => E.i.toFiltration3 (E₂.i.toFiltration3 (E₁.i.toFiltration3 x))) (extensionData.torsion_eq_iff_mod_eq G).1,
        congrArg (fun x => E.i.toFiltration3 (E₂.i.toFiltration3 (E₁.i.toFiltration3 x))) (extensionData.torsion_eq_iff_mod_eq G).2⟩
  · have hA₀ := extensionData.cellSplit_transport σ.X 1 A hA
    have z₀ := (σ.X.transfer3 extensionData.E.i).gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm 2)) hA₀ (v := e p 0)
      (ψ := coordForm2 p 0) (by simp) (admissible_coordForm 0) (by simp)
    have h₀ : pairing2 (E₂.i.toFiltration3 (E₁.i.toFiltration3 (Filtration2.indicator2 (extensionData.E'.i.hom.app Unit A))))
        (l • E₂.i.toFiltration3 (E₁.i.toFiltration3 ((σ.X.transfer3 extensionData.E.i).H (coordForm2 p 0)))) = 0 := by
      rw [inner_smul_right2, gram_to_filtration, gram_to_filtration, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, coordForm2 p 2 v = 0 → pairing2 (E₂.i.toFiltration3 (E₁.i.toFiltration3 (Filtration2.indicator2 (extensionData.E'.i.hom.app Unit A))))
        (l • E₂.i.toFiltration3 (E₁.i.toFiltration3 ((σ.X.transfer3 extensionData.E.i).F v))) = 0 := fun v hWitness h₂ => by
      rw [inner_smul_right2, gram_to_filtration, gram_to_filtration, (PushLemmas.gram_indicator_zero_of_cell_split _ hA₀ hWitness h₂).1, mul_zero]
    have h := hpos _ (hz _ (e_ne_zero2 0) (by simp)) h₀ (PushLemmas.gram_basis_dual_nonneg_of_ne_one Φ good h₀ hz zero_ne_one)
      (PushLemmas.gram_shifted_vertex_nonneg Φ good h₀ hz)
      (by rw [gram_to_filtration]; simpa only [EquivariantEmbedding.toFiltration3, mapFiltration_indicator] using hpu _ hA₀)
    simp only [EquivariantEmbedding.toFiltration3, mapFiltration_indicator] at h
    exact h
theorem exists_compatible_profile {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (P : EquivariantFiltrationPair T.src.a),
      (σ.push E).Has2 P (GaloisWeightFamily.const l).roundedProfile ∧
      IsExtremalWitness (l • σ.X.transfer3 E.i) P ∧ ∀ G, σ.IsDominated G → Compatible3 (G.transfer3 E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.dualValuation.exists_rounded_family (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, hFEq11, hK, hpos⟩ := (σ.push E₁.twistTransfer).exists_rounded_family (by simpa using hl)
  obtain ⟨Q'', hTransfer⟩ := PushLemmas.exists_transfer_vector_system Q' E₂.i.twistTransfer
  have down : ∀ v ≠ 0, T₂.d.toFiltration3 (Q''.F v) =
      E₂.i'.toFiltration3 (E₁.i'.toFiltration3 ((σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).dualValuation.F v)) := fun v hWitness => by
    rw [hTransfer]
    refine (E₂.comm _).trans (congrArg E₂.i'.toFiltration3 ((hF' v hWitness).trans ?_))
    simp only [ProfileRealization.map_realize, ProfileRealization.dual_realize]
    rfl
  have up : T₂.d.toFiltration3 (Q.F (e p 0)) =
      E₂.i'.toFiltration3 (E₁.i'.toFiltration3 ((σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).F (e p 0))) := by
    rw [hF _ (e_ne_zero2 0)]
    simp only [ProfileRealization.map_realize]
    rfl
  have hFirstFamily : Filtration2.IsOpposite (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine opposite_of_toFiltration_opposite T₂.d.toDimensionPreservingMap ?_
    show Filtration2.IsOpposite (T₂.d.toFiltration3 _) (T₂.d.toFiltration3 _)
    rw [up, down _ (e_ne_zero2 0)]
    have o := WeightedCopies.isOpposite_f_h (σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile) 0
    rw [← dual_f] at o
    exact (isoTransfer_equiv _ _).2 ((isoTransfer_equiv E₁.i'.hom (E₁.i'.size2 Unit)).2 o)
  have hCrossZero : pairing2 (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((gram_le_gram_toFiltration T₂.d.toDimensionPreservingMap _ _).trans (le_of_eq ?_)) ?_
    · show pairing2 (T₂.d.toFiltration3 _) (T₂.d.toFiltration3 _) = 0
      rw [up, down _ (e_ne_zero2 1),
        show (σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).dualValuation.F (e p 1) = _ from dual_f _ 1, gram_to_filtration, gram_to_filtration]
      exact (σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile).gram_F_H_eq_zero
    · rw [inner_comm]
      refine PushLemmas.gram_nonneg_of_step_gram_nonneg Q.mean fun t => ?_
      have hk := cancelsAt_of_dual_transfer σ.X E₁.i 0 (hK' _ σ.dualValuation.isDominated_base).2
      rw [hTransfer, EquivariantEmbedding.toFiltration3, FiniteRankModel.isoTransfer_step]
      exact hpos _ fun v ψ hWitness hψ h' =>
        PushLemmas.cancels_of_stabilizer_fixed _ (fun g hg => PushLemmas.dual_action_fixes_basis_filtration Q' g hg) hk hWitness hψ h' t
  obtain ⟨P, hPairSpec, hPointMem⟩ := exists_pair_of_opposite_families Q Q'' hFirstFamily hCrossZero
  have hPairValues : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [EquivariantFiltrationPair.h, hPointMem _ (admissible_coordForm i), formToVector_coordForm]
  have compat : ∀ G, σ.IsDominated G → Compatible3 (G.transfer3 (E₁.twistTransfer.trans E₂).i) P := fun G hG =>
    ((EquivariantFiltrationPair.compatible_of_component_families (Q' := Q'') (fun i => hPairSpec _) hPairValues (hK _ (hG.push E₁.twistTransfer))
      (hasDefectBound_of_eqv (show Q''.HasDefectBound ((G.dualValuation.transfer3 E₁.i).transfer3 E₂.i.twistTransfer) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.dualValuation
          show _ ∧ _
          rw [hTransfer, hTransfer]
          exact ⟨(mapFiltration_cancelsOnSteps_iff _ _).2 k₀, (mapFiltration_cancelsOnSteps_iff _ _).2 k₁⟩)
        ⟨rfl, (dual_h ((G.transfer3 E₁.twistTransfer.i).transfer3 E₂.i) 0).trans
          (congrArg (fun x => E₂.i.toFiltration3 (E₁.i.toFiltration3 x)) (dual_h G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.isDominated_base
  have hPairBound : T₂.d.AffineCompatible P ((σ.push (E₁.twistTransfer.trans E₂)).B.weight3 (GaloisWeightFamily.const l).roundedProfile) := by
    show _ ∧ _
    rw [ProfileRealization.map_realize]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.toFiltration3 (hPairSpec _)).trans up).symm
    · show _ = T₂.d.toFiltration3 (P.H (coordForm2 p 0))
      rw [hPointMem _ (admissible_coordForm 0), formToVector_coordForm, down _ (e_ne_zero2 0)]
      exact congrArg (fun x => E₂.i'.toFiltration3 (E₁.i'.toFiltration3 x)) (dual_f _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, hPairBound⟩, PushLemmas.extremal_witness_of_weight_witness ((σ.push _).smul_const_weight l) ⟨X₀, hPairBound⟩
    (by simpa only [EquivariantFiltrationPair.one_smul3] using X₀.smul l 1) (EquivariantFiltrationPair.extremal_of_vectorStarNorm_sq_ge T₂.src.one (by
      show (p ^ 2 + 1) * norm2 (P.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => P.F (projectiveVector s)) ^ 2
      simp only [hPairSpec]
      exact hFEq11))
    ((σ.push _).B.rounded_profile_extremal_witness T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem IsDominated.over {σ τ : AffineWeightedSystem K p} {E : Ext σ.S τ.S} (o : PushLemmas.Over σ τ E) {G}
    (h : σ.IsDominated G) : τ.IsDominated (G.transfer3 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.has_transfer hG, ?_⟩
  rw [o.X]
  exact transfer_smul3 E.i C σ.X ▸ hC.transfer3 E.i
theorem exists_extension_with_limit :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T), Nonempty (DenseScaleApproximation (σ.X.transfer3 E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := PushLemmas.exists_dense_regular_rounding_levels (p := p) σ.B.m
  choose T E P hP using fun (τ : AffineWeightedSystem K p) n (h : IsRegularRoundingLevel p τ.B.m (l n)) => τ.exists_compatible_profile h
  let s : ℕ → {τ : AffineWeightedSystem K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : AffineWeightedSystem K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (ProfileRealization.map_measure _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, IsRegularRoundingLevel p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, hLimitSpec⟩ := PushLemmas.exists_common_chain_extension (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => PushLemmas.over_push _ _
  let Q : ℕ → EquivariantFiltrationPair Ω.S.src.a := fun n => (P _ n (hs n)).transfer3 (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : EquivariantFiltrationPair (s n).1.S.src.a, (s n).1.IsDominated Y ∧
      Y.transfer3 (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [EquivariantFiltrationPair.smul_smul2] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.transfer3 (E _ n (hs n)).i, IsDominated.over (PushLemmas.over_push _ _) hY, (hLimitSpec n Y).trans e⟩
  have all : ∀ m n, Compatible3 (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → Compatible3 (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, compatible_refl _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (transfer_compatible_iff (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [hLimitSpec, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.Has2 (Q (Function.invFun l t)) (GaloisWeightFamily.const t).roundedProfile ∧
      IsExtremalWitness (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.of_affine_compatible (T _ _ _).src.one (affine_compatible_transfer (L (k + 1)).i _)
      (affine_compatible_transfer (L (k + 1)).i _)
    erw [transfer_smul3, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).has_transfer (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (PushLemmas.extremal_witness_of_weight_witness (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.hPreservesExtremal2 (Ω.B.rounded_const_extremal_witness Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
