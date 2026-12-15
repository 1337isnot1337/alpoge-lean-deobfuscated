/- Reading edition
Collects profile lemmas, scaling of block minimum Grams, and splitting of relative tangent
pairings to compute the Gram pairing involving the translated graded representation.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.R.RelativeTangentOpposition
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace RepGram

theorem shifted_coords_nondegenerate3 : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := by
  have h := coord_forms_nondegenerate (p := p) (m := m) (ι := ι) (1 : LinearGroup p m) (r + 1)
  simpa [basisCoordForms, PrimeCoordinates.survives] using h

theorem scaled_profile_eq_weighted2 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [windowProfileFamily2, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem step_profile_truncated2 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsTruncatedAntitone n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem scaled_profile_decreasing2 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable n (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) := by
  rw [scaled_profile_eq_weighted2 k n U]
  exact RenamingEquivariance.isDecreasingTable_restrict (step_profile_truncated2 _ _) hU hUI

theorem block_min_gram_nsmul_left (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    ZeroEstimates.Cone.blockMinGram p n (k • a) b = (k : ℝ) * ZeroEstimates.Cone.blockMinGram p n a b := by
  unfold ZeroEstimates.Cone.blockMinGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold logInner
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroEstimates.cut2, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem relative_tangent_pairing_split (n : ℕ) (γ : ℝ → ℝ≥0) (a : ProfileFamily r) :
    tableGram p n (constantProfileFamily r n γ) a = tableGram p n (descendingProfileFamily r n γ) a + tableGramRev p n (descendingProfileFamily r n γ) a := by
  unfold tableGramRev tableGram
  rw [← Equiv.sum_comp Fin.revPerm (fun i => ZeroEstimates.Cone.blockMinGram p n (descendingProfileFamily r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, descendingProfileFamily, constantProfileFamily, block_min_gram_nsmul_left]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end RepGram

open RepGram in
theorem gram_rep_translated (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    (hfc : isModuliDominated p (windowProfileFamily2 c U)) :
    pairing2 (indexTwistedGrading hφ (X := X) r).up (combinedCoordPoint (U := U) (m := m) S ι c) =
      -tableGram p (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
  classical
  set Z : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => basisCoordForms (p := p) (m := m) ι r α ω with blockMatrix
  have hZNondeg : Uniform2 Z := shifted_coords_nondegenerate3 ι
  have hUMeasurable : MeasurableSet U := hU.measurableSet
  have ha : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := RenamingEquivariance.isDecreasingTable_restrict hc hUMeasurable hUI
  have hUT : IsDecreasingTable (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) :=
    scaled_profile_decreasing2 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) hUMeasurable hUI
  have hTransformedCondition : IsDecreasingTable (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) :=
    scaled_profile_decreasing2 (fun _ : Fin (r + 1) => r) (m + 1) hUMeasurable hUI
  have hfU : isModuliDominated p (descendingProfileFamily r (m + 1) (indicatorWeight U)) := by
    intro i j μ _
    simp only [descendingProfileFamily, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have hBase := RepGram.relative_tangent_opposite_rep S ι hφ (r := r) hU hUI ok hX
  have hk := shells_cancel_on_steps S ι hφ hU hUI ok hX hc
  have hOpposite := twisted_grading_down_eq S ι hφ (r := r) hU hUI ok hX
  have hcan := hBase.box_opposite_cancel hk.2
  rw [hOpposite] at hcan
  have hOppositeLeft := (hBase.compatible_iff_inner_add_eq_zero (combinedCoordPoint (U := U) (m := m) S ι c)).1 hk.1
  have hUpInnerBoxLeft := inner_box_left_of_compatible (combinedCoordPoint (U := U) (m := m) S ι c) (indexTwistedGrading hφ (X := X) r).up
    (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) Z 0)
  rw [hOpposite] at hUpInnerBoxLeft
  have hInnerBoxLeft := inner_box_left_of_compatible (combinedCoordPoint (U := U) (m := m) S ι c) (finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) Z 0)
    (FiniteRankModel.mapFiltration φ (hφ Unit) (X.leftComponent (-((r : ℤ) • onesWeightVector r))).up)
  rw [hcan] at hInnerBoxLeft
  have hGramFirstEq : pairing2 (finiteShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) Z 0) (combinedCoordPoint (U := U) (m := m) S ι c) =
      tableGramRev p (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
    have h := gram_nodeShellPoint_distinct S hUT ha hfU hfc hZNondeg (u := some 1) (v := some 0)
      (by simp [IntegralProjectivePoint.weightLevelSet])
    simpa [nodeShellPoint, combinedCoordPoint] using h
  have hGramSecondEq : pairing2 (finiteShellPoint S (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) Z 0) (combinedCoordPoint (U := U) (m := m) S ι c) =
      tableGram p (m + 1) (constantProfileFamily r (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
    have h0 := nodeShellPoint_of_constant_rows S hTransformedCondition (fun _ => rfl) hZNondeg (some 0)
    have h1 := nodeShellPoint_of_constant_rows S hTransformedCondition (fun _ => rfl) hZNondeg (some 1)
    have h := gram_nodeShellPoint_same S hTransformedCondition ha hZNondeg (some 1)
    simp only [nodeShellPoint] at h0 h1 h
    rw [h0, ← h1]
    simpa [combinedCoordPoint] using h
  have hgr := relative_tangent_pairing_split (p := p) (m + 1) (indicatorWeight U) (windowProfileFamily2 c U)
  rw [inner_comm] at hGramFirstEq hGramSecondEq
  rw [inner_comm]
  linarith

end ZetaTheory.ProjectiveLineShells.ReversedGram
