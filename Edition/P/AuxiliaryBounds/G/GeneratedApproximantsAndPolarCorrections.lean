/- Reading edition
Proves additive maps commute with finite box sums, closed bounded sublattices are stable
under step functions of sums, and constructs disjointly supported generated approximants
and bounded polar corrections.
-/

module
public import P.AuxiliaryBounds.F.FixedSubspaceAtomicDecomposition
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.N.NearIdentityLinearSystems
public import P.AuxiliaryBounds.L.LatticeGeneratedStepValues
public import P.AuxiliaryBounds.B.BoundedFiltrationClosure
public import P.AuxiliaryBounds.I.IndicatorGramFirstMoment
public import P.AuxiliaryBounds.H.HeightFromScoreBound
public import P.Auxiliary.R.RenamingsAndPartitionEntropy
public import P.PrimeCoordinates.A.AgreementSetoidsAndGeneratedSupport
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.C.ClosedBoundedSublattices
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.D.DimensionPreservingHomTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace GeneratedApproximation
open AuxiliaryTheory

theorem generated_mono2 {R : Type} [CommRing R] {M : SubmoduleModel R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleModel.Generated U ι S) : SubmoduleModel.Generated V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem generated_app_of_maps_generators {R : Type} [CommRing R] {M N : SubmoduleModel R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleModel.Generated U ι S) : SubmoduleModel.Generated V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.mapComm]; exact .map t ha
  | comap t _ hb => rw [φ.comapComm]; exact .comap t hb

theorem exists_disjoint_finite_renamings (I : Finset CoordSlot) : ∀ (k : ℕ) (I₀ : Finset CoordSlot),
    ∃ (g : Fin k → finiteRenamingGroup CoordSlot) (J : Fin k → Finset CoordSlot),
      (∀ j, ∃ I', I ⊆ I' ∧ (agreeOn I').move (g j).1 = agreeOn (J j) ∧ (agreeOff I').move (g j).1 = agreeOff (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := exists_disjoint_finite_renamings I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      AuxiliaryTheory.PartitionRenaming.exists_disjoint_support_renaming (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have hJDisjoint : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => finiteRenamingGroup CoordSlot) g g', Fin.snoc (α := fun _ => Finset CoordSlot) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (hJDisjoint j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using hJDisjoint i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem additive_map_finsetBoxSum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (f : X → ℝ) (h0 : f 0 = 0)
    (hAddRelation : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (coneSum s u) = ∑ i ∈ s, f (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, hAddRelation, ih]

theorem boolIndicator_step_mem {L' : Type} [CompleteValuedLattice L'] {D : Set L'} (hD : IsClosedBoundedSublattice D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (Filtration2.indicator2 S).step t ∈ D := by
  rw [Filtration2.step_indicator]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem finsetBoxSum_step_mem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : IsClosedBoundedSublattice D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (coneSum Finset.univ u).step t ∈ D := by
  have hc : IsBoxCone {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.zero_step t, fun c y hy => hD.smul_step_of_ne_zero c hy, fun x hx y hy => hD.box_step_eq_iSup_int hx hy⟩
  exact (hc.coneSum (fun j _ => hu j)) t

end GeneratedApproximation

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_disjoint_generated_approx {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedAtomicDecomposition k A) :
    ∃ supportedSet : ℝ, ∀ I₀ : Finset CoordSlot, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset CoordSlot),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F (J j)) Unit (T j) ∧
        ValuedLattice.dist2 (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.normalizedDegreeScore (T j) ≤ supportedSet := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose densePoint hDenseMem hPlaceBound10 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => exists_finite_support_generated (W := h.W) (hDenseMem j)
  refine ⟨∑ j, |h.normalizedDegreeScore (densePoint j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := GeneratedApproximation.exists_disjoint_finite_renamings (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (densePoint j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', hIndexSpec, hf, ho⟩ := hm j
    refine GeneratedApproximation.generated_app_of_maps_generators _ (fun S hS => move_mem_supported_steps hf ho hS) ?_
    exact GeneratedApproximation.generated_mono2
      (supported_steps_mono ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans hIndexSpec)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc ValuedLattice.dist2 ((h.W.act.hom (g j)).app Unit (densePoint j)) (A j)
        = ValuedLattice.dist2 ((h.W.act.hom (g j)).app Unit (densePoint j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ ValuedLattice.dist2 (densePoint j) (A j) :=
          ValuedLattice.valDist_map_le (OrderHomClass.mono _)
            (fun a => by rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]; exact h.W.hActDim _ _ _) _ _
      _ = ValuedLattice.dist2 (A j) (densePoint j) := ValuedLattice.valDist_comm _ _
      _ ≤ _ := (hPlaceBound10 j).le
  · have hScoreInvariant : h.normalizedDegreeScore ((h.W.act.hom (g j)).app Unit (densePoint j)) = h.normalizedDegreeScore (densePoint j) := by
      simp only [Ext.normalizedDegreeScore]
      rw [h.naturality2, h.deg.act _ _ (h.generated_e _ (hDenseMem j))]
    rw [hScoreInvariant]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.normalizedDegreeScore (densePoint i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem exists_polar_correction : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset CoordSlot), x.mean2 = 0 →
    ∃ (φ : h.W.M.F) (J : Finset CoordSlot), h.isFiniteBasic φ ∧ φ.mean2 = 0 ∧ SupportedOn J φ ∧ Disjoint J I₀ ∧
      IsBoundedBy φ (8 * (Fintype.card h.D : ℝ) ^ 2 * norm2 (fixedProj x)) ∧ InFixedPolar (x ⊞₂ φ) ∧
      h.negativeDegreeIntegral φ ≤ c * norm2 (fixedProj x) := by
  classical
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at hOneLeCardD ⊢
  have hDPos : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.exists_fixed_atomic_decomposition
  have hKLeD : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨supportedSet, hT⟩ := h.exists_disjoint_generated_approx hA
  obtain ⟨T, J, -, -, hTBound⟩ := hT ∅
  rw [hd] at hTBound
  set evalSet := Finset.univ.biUnion J with hEvalSetEq
  have hSupport : supportedSteps PartitionPath.IsFinitelyAdapted h.W.F evalSet ⊆ h.W.basicSubs := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have hGeneratedBySupport : ∀ j, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F evalSet) Unit (T j) := fun j =>
    GeneratedApproximation.generated_mono2 (supported_steps_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (hTBound j).1
  have hTGenerated : ∀ j, h.W.Generated (T j) := fun j => GeneratedApproximation.generated_mono2 hSupport (hGeneratedBySupport j)
  obtain ⟨F, hFSpec, hF⟩ := StepValues.exists_finset_generated_indicator_sum_steps h T hTGenerated
  set c' : ℝ := ∑ U ∈ F, |h.normalizedDegreeScore U| with hc'
  have hScoreSumNonneg : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hNegScoreLeSum : ∀ U ∈ F, -h.normalizedDegreeScore U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.normalizedDegreeScore U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := norm2 (fixedProj x) with hθ
  have hThetaNonneg : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [FiniteRankModel.val_eq_dim, ← hd]; exact h.inv_card_le_dim_of_fixed_ne_bot _ (hA.fixed i) (hA.ne_bot i)
  have hValAPos : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have hOneLeValAMulD : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ hDPos).1 (hlg i)
  have hAbsGramLeTheta : ∀ i, |pairing2 x (Filtration2.indicator2 (A i))| ≤ θ := fun i => (h.fixed_atom_gram_identities hA x x).2.2 i
  have hb : ∀ i, |pairing2 x (Filtration2.indicator2 (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (hValAPos i), div_le_iff₀ (hValAPos i)]
    calc |pairing2 x (Filtration2.indicator2 (A i))| ≤ θ * 1 := by rw [mul_one]; exact hAbsGramLeTheta i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (hOneLeValAMulD i) hThetaNonneg
      _ = d * θ * val (A i) := by ring
  have hEntryErrorLe : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      ValuedLattice.dist2 (T j) (A j) / val (A i) := by
    intro i j
    have hl := hValAPos i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := ValuedLattice.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ ValuedLattice.dist2 (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := ValuedLattice.strict.monotone le_sup_right
        unfold ValuedLattice.dist2; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (CompleteValuedLattice.val_nonneg _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.hDisjoint7 i j hij, inf_bot_eq]
      have hValSupAddInf := ValuedLattice.val_sup_add_val_inf2 (T j ⊓ A i) (A j)
      rw [hbot, CompleteValuedLattice.val_bot] at hValSupAddInf
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        ValuedLattice.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := ValuedLattice.strict.monotone inf_le_right
      unfold ValuedLattice.dist2; linarith
  have hRowErrorSumLe : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have hRowEntryErrorLe : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (hEntryErrorLe i j).trans ?_
      rw [div_le_iff₀ (hValAPos i)]
      calc ValuedLattice.dist2 (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (hTBound j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (hOneLeValAMulD i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => hRowEntryErrorLe j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right hKLeD (by positivity)
      _ = 1 / 10 := by
          have := hDPos.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, hCoeffSystem, hc⟩ := NearIdentityMatrix.exists_jacobian_solution _ hRowErrorSumLe
    (fun i => pairing2 x (Filtration2.indicator2 (A i)) / val (A i)) (mul_nonneg hDPos.le hThetaNonneg) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have hCoeffCast : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set weightedSum : h.W.M.F := coneSum Finset.univ fun j => cc j • Filtration2.indicator2 (T j) with hMapR
  have hGramZeroLeft : ∀ z : h.W.M.F, pairing2 (0 : h.W.M.F) z = 0 := fun z => by
    simp [MetricCone.pairing2, MetricCone.norm2, dist_comm]
  have hWeightedGramEq : ∀ i, pairing2 weightedSum (Filtration2.indicator2 (A i)) = -pairing2 x (Filtration2.indicator2 (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [hMapR, GeneratedApproximation.additive_map_finsetBoxSum (fun y => pairing2 y (Filtration2.indicator2 (A i))) (hGramZeroLeft _)
      (fun y z => (h.fixed_atom_gram_identities hA y z).2.1 i)]
    have hi := hCoeffSystem i
    beta_reduce at hi
    simp only [inner_smul_left2, Filtration2.inner_indicator_indicator, hCoeffCast]
    have hl := (hValAPos i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have hSumValA : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [FiniteRankModel.val_eq_dim]
    rw [this, hm1]
  have hμ : weightedSum.mean2 = 2 * (d * θ) := by
    rw [← IndicatorPairings.sum_gram_bool_indicator_eq_first_moment h hA weightedSum]
    simp only [hWeightedGramEq, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hSumValA,
      IndicatorPairings.sum_gram_bool_indicator_eq_first_moment h hA x, hx]
    ring
  have hCoeffSumLe : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right hKLeD (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := BoundedFiltrations.boundedFiltration_finsetSum h T cc
  have hWeightedSumFiniteBasic : h.isFiniteBasic weightedSum := by
    unfold Ext.isFiniteBasic
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => hFSpec _ (hF cc a)⟩
  have hCenteredEq : weightedSum.center2 = ((1 : ℝ≥0) • weightedSum).translate2 (-weightedSum.mean2) := by rw [one_smul]; rfl
  have hCenteredFiniteBasic : h.isFiniteBasic weightedSum.center2 := by rw [hCenteredEq]; exact h.isFiniteBasic_smul_translate 1 _ hWeightedSumFiniteBasic
  have hMassOne : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have hCenteredStep : ∀ t, weightedSum.center2.step t = weightedSum.step (t + 2 * (d * θ)) := fun t => by
    rw [hCenteredEq, one_smul, Filtration2.step_translate, hμ, sub_neg_eq_add]
  have hD := unit_submodule_family_top (W := h.W) (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F evalSet)
  have hCenteredSupport : SupportedOn evalSet weightedSum.center2 := by
    apply supported_of_steps_in_approx_closure
    intro t
    rw [hCenteredStep]
    rw [hMapR]
    exact GeneratedApproximation.finsetBoxSum_step_mem h hD _ (fun j t => hD.smul_step_of_ne_zero (cc j)
      (GeneratedApproximation.boolIndicator_step_mem hD
        (FiniteRankModel.generated_mem_approxClosure2 (M := h.W.M) (𝒰 := supportedSteps PartitionPath.IsFinitelyAdapted h.W.F evalSet) (hGeneratedBySupport j))) t) _
  obtain ⟨g, I', hSwap, hDisjoint⟩ := exists_involutive_swap_disjoint evalSet I₀
  refine ⟨g • weightedSum.center2, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EquivariantModel.smul_eq_actOn]; exact h.isFiniteBasic_modularAction g hCenteredFiniteBasic
  · rw [EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn]; exact Filtration2.degree_truncation hMassOne weightedSum
  · have := SupportedOn.swap_action (I := ∅) (by simpa using hCenteredSupport) hDisjoint (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right hSwap
  · unfold IsBoundedBy
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg hDPos.le hThetaNonneg, mul_nonneg (mul_nonneg hDPos.le hThetaNonneg) h4]
      rw [smul_step, hCenteredStep, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [hCoeffSumLe, ha, mul_nonneg (sq_nonneg d) hThetaNonneg, mul_nonneg hDPos.le hThetaNonneg]
      rw [smul_step, hCenteredStep, hr1 _ hlt, map_bot]
  · refine (h.fixed_atom_gram_identities hA (x ⊞₂ g • weightedSum.center2) x).1.2 fun i => ?_
    have hfix : g • Filtration2.indicator2 (A i) = Filtration2.indicator2 (A i) := by
      refine Filtration2.ext (funext fun t => ?_)
      rw [smul_step, Filtration2.step_indicator]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have hGramSwapInvariant : pairing2 (g • weightedSum.center2) (Filtration2.indicator2 (A i)) = pairing2 weightedSum.center2 (Filtration2.indicator2 (A i)) := by
      conv_lhs => rw [← hfix]
      rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, EquivariantModel.inner_actOn]
    rw [(h.fixed_atom_gram_identities hA x (g • weightedSum.center2)).2.1 i, hGramSwapInvariant, Filtration2.center2, Filtration2.inner_translate_left, Filtration2.degree_indicator, hWeightedGramEq, hμ]
    ring
  · rw [EquivariantModel.smul_eq_actOn, h.height_modularAction g hCenteredFiniteBasic, hCenteredEq, h.height_smul_translate, NNReal.coe_one, one_mul]
    have hCoeffSumNonneg : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : IsBoundedBy weightedSum (∑ j, (cc j : ℝ)) := by
      unfold IsBoundedBy
      exact ⟨hr0 _ (neg_nonpos.2 hCoeffSumNonneg), fun a ha => hr1 a ha⟩
    refine (HeightScoreBound.height_le_of_bounded_score h weightedSum hWeightedSumFiniteBasic hCoeffSumNonneg hScoreSumNonneg hR fun a => hNegScoreLeSum _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hCoeffSumLe hScoreSumNonneg, mul_nonneg (mul_nonneg (sq_nonneg d) hThetaNonneg) hScoreSumNonneg]

end Ext

end ZeroEstimates.Field
