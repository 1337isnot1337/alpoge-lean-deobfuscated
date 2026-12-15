/- Reading edition
Rewrites index-weighted window tables as scaled coefficient tables, shows they are
admissible and increasing, and uses them to bound sections satisfying the specification.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.T.TranslatedFrameCombProperties
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.R.RepresentationGramComputation
public import P.Zeta.I.IndexProfilePairingDifference
public import P.Zeta.B.BoundedTranslatedCover
public import P.Zeta.R.ReversedConeGramPairing
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem combined_coords_nondegenerate : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := by
  have h := coord_forms_nondegenerate (p := p) (m := m) (ι := ι) (1 : LinearGroup p m) (r + 1)
  simpa [basisCoordForms, PrimeCoordinates.survives] using h

private theorem const_mul_window_eq_scaled_table (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [windowProfileFamily2, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem step_coeffs_admissible (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsTruncatedAntitone n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem index_mul_window_increasing (n : ℕ) (U : Set ℝ) :
    isRowIncreasing p (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem section_bound_from_index_ramp (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) (hfc : isModuliDominated p (windowProfileFamily2 c U)) :
    η.degree4 ≤ rhoWeightedEnergy p (m + 1) (windowProfileFamily2 c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * tableGram p (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (x • infinityShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω)) η) ∧
    (∀ y, IsTruncatedAntitone (m + 1) y → isModuliDominated p (windowProfileFamily2 y U) → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤ ProjectiveFiltration.localPairing OnePoint.infty (infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω)) η) ∧
    ∀ y, IsTruncatedAntitone (m + 1) y → isModuliDominated p (windowProfileFamily2 y U) → ∀ v : IntegralProjectivePoint,
      pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) v)) η = tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
  classical
  have hIndeterminateValuesNondeg : Uniform2 (fun ω α => basisCoordForms (p := p) (m := m) ι r α ω) := combined_coords_nondegenerate ι
  have hUMeasurable : MeasurableSet U := hU.measurableSet
  have ha : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := RenamingEquivariance.isDecreasingTable_restrict hc hUMeasurable hUI
  have hConeShift : IsDecreasingTable (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) := by
    rw [const_mul_window_eq_scaled_table (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact RenamingEquivariance.isDecreasingTable_restrict (step_coeffs_admissible _ _) hUMeasurable hUI
  have hdn : pairing2 (indexTwistedGrading hφ (X := X) r).down2 (combinedCoordPoint (U := U) (m := m) S ι c) =
      tableGram p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
    rw [(twisted_grading_up_eq S ι hφ hU hUI ok hX).1, combinedCoordPoint, ← finiteShellPoint_eq_zero_of_increasing S hConeShift (index_mul_window_increasing (m + 1) U) hIndeterminateValuesNondeg 1]
    exact gram_nodeShellPoint_same S hConeShift ha hIndeterminateValuesNondeg (some 1)
  have hFamilyEstimate := ReversedGram.gram_rep_translated S ι hφ hU hUI ok hX hc hfc
  have hMeasEstimate := ReversedGram.index_pairing_difference_eq (r := r) hUMeasurable hUI hc
  refine ⟨?_, ?_, ReversedGram.exists_bounded_translated_cover S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : ProjectiveFiltration.localPairing OnePoint.infty (infinityShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U))
        (fun ω α => basisCoordForms (m := m) ι r α ω)) η = tableGram p (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
      rw [← (twisted_grading_up_eq S ι hφ hU hUI ok hX).2, hη.hLocalRelation, hFamilyEstimate, neg_neg]
    have h1 := ProjectiveFiltration.local_pairing_concave η OnePoint.infty 0 (infinityShellPoint S (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U))
      (fun ω α => basisCoordForms (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [ProjectiveFiltration.local_pairing_zero_left, AuxiliaryTheory.MetricCone.MetricCone2.geodesic_zero_left _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : PrimeFieldClosure p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : PrimeFieldClosure p) →
        pairing2 (nodeShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) v) (η.eval2 (t : OnePoint (PrimeFieldClosure p))) =
          tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
      intro t hTNeZero hTFiberCond htv
      have hf := hη.fib (Units.mk0 t hTNeZero) (by simpa using hTFiberCond)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact ReversedGram.gram_reversed_eq_of_dominated (Z := basisCoordForms (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy hIndeterminateValuesNondeg _
      | some k =>
        simp only [Option.getD_some] at htv
        refine gram_translated_eq_reversed_pairing (Z := basisCoordForms (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy hIndeterminateValuesNondeg ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (PrimeFieldClosure p))).coeff 0 = t - (k : PrimeFieldClosure p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (PrimeFieldClosure p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
        (((v.getD 0 : ℤ) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p))).Finite := by
      simp
    have hGramEventuallyEq : ∀ᶠ s in cofinite,
        pairing2 (nodeShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) v) (η.eval2 s) =
          tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ (nodeShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) v)) η
    simp only [ProjectiveFiltration.genericFiber_constantLift] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hGramEventuallyEq.mono fun s h => h.symm))

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
