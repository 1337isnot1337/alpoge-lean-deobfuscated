/- Reading edition
Defines profile dominated families and, for regular rounding levels, builds extensions
carrying compatible profiles, iterates them into a tower and passes to a limit extension
with the required limiting object.
-/

module

public import P.PrimeCoordinates.R.RegularRoundingStepFibers
public import P.PrimeCoordinates.D.DenseScaleProfileRealization
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.PrimeCoordinates.C.CoordinateHyperplaneGramPositivity
import P.PrimeCoordinates.S.SharedIntervalFiltrationExtension
import P.PrimeCoordinates.S.StabilizerTransportAndStepCancellation
import P.PrimeCoordinates.W.WeightedSystemChainExtensions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
def IsDominated (G : EquivariantFiltrationPair σ.S.src.a) : Prop := ∃ (γ : BoundedProfile (p := p)) (C : ℝ≥0), σ.Has2 G γ ∧ Le G (C • σ.X)
theorem isDominated_base : σ.IsDominated σ.X :=
  ⟨.const 1, 1, by simpa only [EquivariantFiltrationPair.one_smul3] using σ.has_const_smul 1, by rw [EquivariantFiltrationPair.one_smul3]; exact Le.refl2 _⟩
theorem IsDominated.push {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) {T} (E : Ext σ.S T) : (σ.push E).IsDominated (G.transfer3 E.i) :=
  let ⟨γ, C, has_transfer, le⟩ := h
  ⟨γ, C, has_transfer.push E, transfer_smul3 E.i C σ.X ▸ le.transfer3 E.i⟩
theorem IsDominated.dualValuation {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) : σ.dualValuation.IsDominated G.dualValuation :=
  let ⟨γ, C, has_transfer, le⟩ := h
  ⟨γ, C, has_transfer.dualValuation, dual_smul C σ.X ▸ le.dualValuation⟩
omit [IsAlgClosed K] in
private theorem IsDominated.realizations_compatible {σ : AffineWeightedSystem K p} {G} (h : σ.IsDominated G) : Compatible3 σ.X G :=
  let ⟨_, _, has_transfer, _⟩ := h
  has_transfer.compat
private theorem exists_step_fiber {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (Φ : StepFiber (l • σ.X.transfer3 E.i) 0), Φ.Good E.i ∧
      T.d.toFiltration3 Φ.shiftedVertexProduct = (σ.push E).B.level2 (BoundedProfile.const l).roundingDeficit (BoundedProfile.const l).roundingExcess 0 ∧
      ∀ G, σ.IsDominated G → Φ.HasDefectBound (G.transfer3 E.i) 0 := by
  obtain ⟨T, E, Φ, good, level2⟩ := σ.exists_regular_rounding_step_fiber hl
  refine ⟨T, E, ?_⟩
  rw [← transfer_smul3]
  exact ⟨Φ, good, level2, fun G ⟨_, _, has_transfer, le⟩ => σ.has_defect_bound_of_regular_rounding hl has_transfer le E.i Φ good⟩
theorem exists_fixed_correction2 {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.toFiltration3 u = (σ.push E).B.level2 (BoundedProfile.const l).roundingExcess (BoundedProfile.const l).roundingDeficit 0 ∧
      (∀ g, T.src.a.toFiltration3 (reindexHom p succEmbedding g) u = u) ∧ (σ.X.transfer3 E.i).cancelsAt 0 u ∧
      (∀ G, σ.IsDominated G → (G.transfer3 E.i).cancelsAt 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordForm2 p 2 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ pairing2 (Filtration2.indicator2 (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, level2, admissibleMultiplicityFamilies⟩ := σ.dualValuation.exists_step_fiber (l := l) (by rwa [ProfileRealization.dual_measure])
  have f_eq : ∀ (G : EquivariantFiltrationPair σ.S.src.a) i, (G.dualValuation.transfer3 E.i).f i = (G.transfer3 E.twistTransfer.i).h i :=
    fun G i => congrArg E.i.toFiltration3 (G.dual_f i)
  have h_eq : ∀ (G : EquivariantFiltrationPair σ.S.src.a) i, (G.dualValuation.transfer3 E.i).h i = (G.transfer3 E.twistTransfer.i).f i :=
    fun G i => congrArg E.i.toFiltration3 (G.dual_h i)
  refine ⟨T.upper_companion (tau2 p), E.twistTransfer, Φ.shiftedVertexProduct, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine level2.trans ((box_comm _ _).trans ?_)
    simp only [ProfileRealization.level2, ProfileRealization.map_realize, ProfileRealization.dual_realize]
    exact congrArg₂ _ (congrArg E.i'.toFiltration3 (dual_h _ 0)) (congrArg E.i'.toFiltration3 (dual_f _ 0))
  · exact (congrArg (T.src.a.toFiltration3 · Φ.shiftedVertexProduct) (tau_reindexHom succEmbedding g)).trans (Φ.action_shiftedVertexProduct_eq _)
  · have o := ResidualDecomposition.isOpposite_f_h (σ.X.dualValuation.transfer3 E.i) 0
    have h := o.compatible_box (StepFiber.HasDefectBound.hasDefectBound_b_cancels Φ (admissibleMultiplicityFamilies _ σ.isDominated_base.dualValuation)).1
      (o.compatible_smul (o.compatible_smul o.compatible_right l) (((p : ℝ≥0) + 1) / 2))
    rw [cancelsAt, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : Compatible3 (l • σ.X.dualValuation.transfer3 E.i) (G.dualValuation.transfer3 E.i) := by
      simpa only [EquivariantFiltrationPair.one_smul3] using ((transfer_compatible_iff E.i).2 hG.dualValuation.realizations_compatible).smul l 1
    rw [cancelsAt, ← f_eq, ← h_eq]
    exact (Φ.levels_succ_of_defect_nonpos hc (admissibleMultiplicityFamilies _ hG.dualValuation 2 le_rfl) 0).2.symm
  · have h := WeightedExtensions.gram_shifted_vertex_nonneg Φ good (z := Filtration2.indicator2 A) ?_ fun v hWitness h₂ => ?_
    · rwa [EquivariantEmbedding.toFiltration3, mapFiltration_indicator] at h
    · rw [EquivariantFiltrationPair.h, smul_H, inner_smul_right2, transfer_H, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, gram_mapFiltration, ← EquivariantFiltrationPair.h, dual_h,
        (WeightedExtensions.gram_indicator_zero_of_cell_split σ.X hA (e_ne_zero2 0) (by simp)).1, mul_zero]
    · rw [smul_F, inner_smul_right2, transfer_F, EquivariantEmbedding.toFiltration3, EquivariantEmbedding.toFiltration3, gram_mapFiltration, dual_F, (WeightedExtensions.gram_indicator_zero_of_cell_split σ.X hA hWitness h₂).2,
        mul_zero]
theorem exists_rounded_family {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (Q : VectorFiltrationSystem T.src.a),
      (∀ v ≠ 0, T.d.toFiltration3 (Q.F v) = ((σ.push E).B.weight3 (BoundedProfile.const l).roundedProfile).F v) ∧
      (p ^ 2 + 1) * norm2 (Q.F (e p 0)) ^ 2 ≤ projectiveStarNorm (fun s => Q.F (projectiveVector s)) ^ 2 ∧
      (∀ G, σ.IsDominated G → Q.HasDefectBound (G.transfer3 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordForm2 p 1 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ pairing2 (Filtration2.indicator2 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := exists_shift_weighted_dist_le succEmbedding σ.S
  obtain ⟨T₁, E₁, u, hFiltrationEq2, fixed, kX, hCompat2, pos⟩ := (σ.push sh.E).exists_fixed_correction2 (l := l) (by rwa [ProfileRealization.map_measure])
  obtain ⟨T₂, E₂, Φ, good, shiftedVertexProduct, admissibleMultiplicityFamilies⟩ := ((σ.push sh.E).push E₁).exists_step_fiber (l := l)
    (by rwa [ProfileRealization.map_measure, ProfileRealization.map_measure])
  have link : WeightedExtensions.SharedIntervalData (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.toFiltration3 u) := by
    refine ⟨by rwa [ProfileRealization.map_measure, ProfileRealization.map_measure, ProfileRealization.map_measure], shiftedVertexProduct, ?_, fun g => ?_,
      (mapFiltration_cancelsOnSteps_iff _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ hFiltrationEq2).trans ((isoTransfer_add _ _ _ _).trans ?_))
      simp only [ProfileRealization.level2, ProfileRealization.map_realize]
      rfl
    · exact (E₂.i.toFiltration_equivariant _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.exists_rounded_family
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).upper_companion _)).trans E₃, Q, fun v hWitness => ?_, star, fun G hExtension4 => ?_,
    fun A hA => ?_⟩
  · rw [line v hWitness]
    simp only [ProfileRealization.map_realize]
    exact congrArg (fun x => E₃.i'.toFiltration3 (E₂.i'.toFiltration3 (E₁.i'.toFiltration3 x))) ((sh.tgt_transport_eqv _).F hWitness).symm
  · have hPush2 := (hExtension4.push sh.E).push E₁
    have h := hG _ (hPush2.push E₂).realizations_compatible (admissibleMultiplicityFamilies _ hPush2) ((mapFiltration_cancelsOnSteps_iff _ _).2 (hCompat2 _ (hExtension4.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.toFiltration3 (E₂.i.toFiltration3 (E₁.i.toFiltration3 x))
    have move (z) : Filtration2.CancelsOnSteps (j ((G.transfer3 sh.E'.i).f 0)) (j ((G.transfer3 sh.E'.i).h 0)) z =
        Filtration2.CancelsOnSteps (j (((G.transfer3 sh.E.i).upper_companion succEmbedding).f 0)) (j (((G.transfer3 sh.E.i).upper_companion succEmbedding).h 0)) z := by
      rw [(sh.torsion_eq_iff_mod_eq G).1, (sh.torsion_eq_iff_mod_eq G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.cellSplit_transport σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v hWitness h₂ => WeightedExtensions.gram_indicator_zero_of_cell_split (σ.X.transfer3 sh.E.i) hA₀ (v := v) hWitness h₂
    have hF : ∀ v ≠ 0, coordForm2 p 2 v = 0 → pairing2 (E₂.i.toFiltration3 (E₁.i.toFiltration3 (Filtration2.indicator2 A₀)))
        ((l • ((σ.X.transfer3 sh.E.i).transfer3 E₁.i).transfer3 E₂.i).F v) = 0 := fun v hWitness h₂ => by
      rw [smul_F, inner_smul_right2, transfer_F, transfer_F]
      simp only [EquivariantEmbedding.toFiltration3, gram_mapFiltration]
      rw [(zero v hWitness h₂).1, mul_zero]
    have hH : pairing2 (E₂.i.toFiltration3 (E₁.i.toFiltration3 (Filtration2.indicator2 A₀))) ((l • ((σ.X.transfer3 sh.E.i).transfer3 E₁.i).transfer3 E₂.i).h 0) = 0 := by
      rw [EquivariantFiltrationPair.h, smul_H, inner_smul_right2, transfer_H, transfer_H]
      simp only [EquivariantEmbedding.toFiltration3, gram_mapFiltration]
      rw [← vectorToForm_e, (zero _ (e_ne_zero2 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (e_ne_zero2 0) (by simp)) hH (WeightedExtensions.gram_basis_dual_nonneg_of_ne_one Φ good hH hF zero_ne_one) (WeightedExtensions.gram_shifted_vertex_nonneg Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((gram_mapFiltration _ _ _ _).trans (congrArg (pairing2 · u) (mapFiltration_indicator _ _ A₀))).symm)
    simp only [EquivariantEmbedding.toFiltration3, mapFiltration_indicator] at h
    exact h
theorem exists_compatible_profile {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (P : EquivariantFiltrationPair T.src.a), (σ.push E).Has2 P (BoundedProfile.const l).roundedProfile ∧
      IsExtremalWitness (l • σ.X.transfer3 E.i) P ∧ ∀ G, σ.IsDominated G → Compatible3 (G.transfer3 E.i) P := by
  set c : BoundedProfile (p := p) := (BoundedProfile.const l).roundedProfile
  obtain ⟨T₁, E₁, R, hT1Spec, -, hR1Spec, -⟩ := σ.dualValuation.exists_rounded_family (l := l) (by rwa [ProfileRealization.dual_measure])
  obtain ⟨T, E₂, Q, hTSpec4, star, hQSpec2, pos⟩ := (σ.push E₁.twistTransfer).exists_rounded_family (l := l) (by rwa [ProfileRealization.map_measure])
  obtain ⟨Q', hQ'⟩ := WeightedExtensions.exists_transfer_vector_system R E₂.i.twistTransfer
  set τ := σ.push (E₁.twistTransfer.trans E₂)
  have weight3 : τ.B.weight3 c = ((σ.B.weight3 c).transfer3 E₁.twistTransfer.i').transfer3 E₂.i' := (WeightedExtensions.over_push σ _).weight3 c
  have hFiltZero : T.d.toFiltration3 (Q.F (e p 0)) = (τ.B.weight3 c).f 0 := by
    rw [hTSpec4 _ (e_ne_zero2 0), weight3]
    simp only [ProfileRealization.map_realize]
    rfl
  have hFiltEq : ∀ i, T.d.toFiltration3 (Q'.F (e p i)) = (τ.B.weight3 c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (hT1Spec _ (e_ne_zero2 i))).trans ?_))
    simp only [weight3, ProfileRealization.map_realize, ProfileRealization.dual_realize]
    exact congrArg (fun x => E₂.i'.toFiltration3 (E₁.i'.toFiltration3 x)) (dual_f _ i)
  have hCompatR : ∀ G, σ.IsDominated G → ∀ i ≤ 1, (G.transfer3 E₁.twistTransfer.i).cancelsAt 0 (R.F (e p i)) := fun G hG i hi => by
    have h := hR1Spec _ hG.dualValuation
    rw [VectorFiltrationSystem.HasDefectBound, cancelsAt, cancelsAt, f, EquivariantFiltrationPair.h, transfer_F, transfer_H, ← f, ← EquivariantFiltrationPair.h, dual_f, dual_h] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have of_equiv2 : Filtration2.IsOpposite (Q.F (e p 0)) (Q'.F (e p 0)) :=
    opposite_of_toFiltration_opposite T.d.toDimensionPreservingMap (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ Filtration2.IsOpposite hFiltZero (hFiltEq 0)).mpr (τ.B.weight3 c).of_equiv2)
  have trace_zero_on_real_span : pairing2 (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((gram_le_gram_toFiltration T.d.toDimensionPreservingMap _ _).trans_eq ?_) ?_
    · exact (congrArg₂ pairing2 hFiltZero (hFiltEq 1)).trans (τ.B.weight3 c).hFirstInner
    · rw [inner_comm, hQ']
      exact WeightedExtensions.gram_nonneg_of_step_gram_nonneg Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ hWitness hψ h =>
        WeightedExtensions.cancels_of_stabilizer_fixed _ (WeightedExtensions.dual_action_fixes_basis_filtration R) (hCompatR _ σ.isDominated_base 1 le_rfl) hWitness hψ h t
  obtain ⟨P, hF, hH⟩ := exists_pair_of_opposite_families Q Q' of_equiv2 trace_zero_on_real_span
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [EquivariantFiltrationPair.h, hH _ (admissible_coordForm i), formToVector_coordForm]
  have compat : ∀ G, σ.IsDominated G → Compatible3 (G.transfer3 (E₁.twistTransfer.trans E₂).i) P := fun G hG => by
    refine (compatible_of_component_families (fun i => hF _) hh (hQSpec2 _ (hG.push E₁.twistTransfer)) ?_).symm
    rw [VectorFiltrationSystem.HasDefectBound, cancelsAt, cancelsAt, dual_f, dual_h, hQ', hQ']
    exact ⟨((mapFiltration_cancelsOnSteps_iff _ _).2 (hCompatR G hG 0 zero_le_one)).symm, ((mapFiltration_cancelsOnSteps_iff _ _).2 (hCompatR G hG 1 le_rfl)).symm⟩
  have has_transfer : τ.Has2 P c := ⟨compat _ σ.isDominated_base, by rw [← hFiltZero, f, hF], by rw [← hFiltEq, hh]⟩
  refine ⟨T, E₁.twistTransfer.trans E₂, P, has_transfer, WeightedExtensions.extremal_witness_of_weight_witness (τ.has_const_smul l) has_transfer ?_ ?_ (τ.B.rounded_profile_extremal_witness T.tgt.one _), compat⟩
  · simpa only [EquivariantFiltrationPair.one_smul3] using has_transfer.compat.smul l 1
  · refine extremal_of_vectorStarNorm_sq_ge T.src.one ?_
    simpa only [doubleLowerThreshold, vectorStarAtInfinity, f, hF, projectiveStarNorm] using star
omit [IsAlgClosed K] in
private theorem IsDominated.over {σ τ : AffineWeightedSystem K p} {E : Ext σ.S τ.S} (o : WeightedExtensions.Over σ τ E) {G} (h : σ.IsDominated G) :
    τ.IsDominated (G.transfer3 E.i) :=
  let ⟨γ, C, has_transfer, le⟩ := h
  ⟨γ, C, o.has_transfer has_transfer, o.X ▸ transfer_smul3 E.i C σ.X ▸ le.transfer3 E.i⟩
private theorem exists_tower (l : ℕ → ℝ≥0) (hl : ∀ n, IsRegularRoundingLevel p σ.B.m (l n)) :
    ∃ (s : ℕ → AffineWeightedSystem K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, EquivariantFiltrationPair (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, WeightedExtensions.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).Has2 (P n) (BoundedProfile.const (l n)).roundedProfile ∧
        IsExtremalWitness (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).IsDominated G → Compatible3 (G.transfer3 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : AffineWeightedSystem K p // τ.B.m = σ.B.m}) => τ.1.exists_compatible_profile (τ.2 ▸ hl n)
  let s : ℕ → {τ : AffineWeightedSystem K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.map_measure τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨WeightedExtensions.over_push _ _, hP n (s n)⟩⟩
private theorem exists_limit_tower (l : ℕ → ℝ≥0) (hl : ∀ n, IsRegularRoundingLevel p σ.B.m (l n)) :
    ∃ (Ω : AffineWeightedSystem K p) (E : Ext σ.S Ω.S) (P : ℕ → EquivariantFiltrationPair Ω.S.src.a), WeightedExtensions.Over σ Ω E ∧
      (∀ n, Ω.Has2 (P n) (BoundedProfile.const (l n)).roundedProfile ∧ IsExtremalWitness (l n • Ω.X) (P n)) ∧ ∀ m n, Compatible3 (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.exists_tower l hl
  obtain ⟨Ω, L, lim, comm⟩ := WeightedExtensions.exists_common_chain_extension s E fun n => (h n).1
  have hExtension4 : ∀ m n, m + 1 ≤ n → ∃ G, (s n).IsDominated G ∧ G.transfer3 (L n).i = (P m).transfer3 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        EquivariantFiltrationPair.smul_smul2 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have hChain3 : ∀ m n, m < n → Compatible3 ((P m).transfer3 (L (m + 1)).i) ((P n).transfer3 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := hExtension4 m n hn
    rw [← e, ← comm]
    exact (transfer_compatible_iff _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).transfer3 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).has_transfer (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← transfer_smul3]
    exact (h n).2.2.1.of_affine_compatible (s (n + 1)).S.src.one (affine_compatible_transfer _ _) (affine_compatible_transfer _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [hChain3 m n hn, compatible_refl _, (hChain3 n m hn).symm]
theorem exists_extension_with_limit : ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T), Nonempty (DenseScaleApproximation (σ.X.transfer3 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := WeightedExtensions.exists_dense_regular_rounding_levels (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exists_limit_tower l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (WeightedExtensions.extremal_witness_of_weight_witness (h _).1 (h _).1 (compat _ _) (h _).2.compat6 ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.rounded_const_extremal_witness Ω.S.tgt.one h₀ h₁ h₂
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
