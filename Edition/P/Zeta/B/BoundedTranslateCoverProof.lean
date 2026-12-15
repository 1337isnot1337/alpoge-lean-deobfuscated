/- Reading edition
Gathers helper facts for bounded translate covers. These are nondegenerate shifted
coordinates, cofinite eventuality from units other than one, step profiles written as
weighted profiles, and additivity of the profile pairing.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.Zeta.N.NegativeIndexCancellation
public import P.Zeta.P.PascalShiftShellGram
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.ZeroEstimates.P.ProjectiveProfileGramEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.BoundedTranslateCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem shifted_coords_nondegenerate2 : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

omit [NeZero p] in
private theorem eventually_cofinite_of_units_ne_one3 {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

private theorem scaled_profile_eq_weighted (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) =
      windowProfileFamily2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [windowProfileFamily2, ZeroEstimates.Cone.prefixProfile, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem step_profile_truncated (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsTruncatedAntitone n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem index_scaled_profile_ordered (n : ℕ) (U : Set ℝ) :
    isRowIncreasing p (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem profile_pairing_add_left {n : ℕ} {a b b' : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b)
    (hb' : IsDecreasingTable n b') : tableGram p n (b + b') a = tableGram p n b a + tableGram p n b' a := by
  unfold tableGram
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ZeroEstimates.block_min_gram_add_left (hb i) (hb' i) (ha i)

theorem of_admissible_frame_combination (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, IsTruncatedAntitone (m + 1) y → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤
        ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have hIndeterminateNondeg : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := shifted_coords_nondegenerate2 ι
  have hUMeasurable : MeasurableSet U := hU.measurableSet
  have hk : IsTruncatedAntitone (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := step_profile_truncated (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have hSmulConeEq : (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) = windowProfileFamily2 (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := scaled_profile_eq_weighted (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : IsTruncatedAntitone (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : windowProfileFamily2 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) := by
    rw [hSmulConeEq]
    funext i j μ
    simp only [windowProfileFamily2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have hYFamily : IsDecreasingTable (m + 1) (windowProfileFamily2 y U) := RenamingEquivariance.isDecreasingTable_restrict hy hUMeasurable hUI
  have hCFamily : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := RenamingEquivariance.isDecreasingTable_restrict hc hUMeasurable hUI
  have hTi : IsDecreasingTable (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) := by
    rw [hSmulConeEq]
    exact RenamingEquivariance.isDecreasingTable_restrict hk hUMeasurable hUI
  have hTs : IsDecreasingTable (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) := by
    rw [← hsum]
    exact RenamingEquivariance.isDecreasingTable_restrict hy2 hUMeasurable hUI
  have hShiftedCone : isRowIncreasing p (windowProfileFamily2 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have hShiftedFamily : isRowIncreasing p (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) := by
    rw [← hsum]
    exact hShiftedCone
  have hShiftEval : finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 =
      finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 ⊞₂ finiteShellPoint S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 :=
    nodeShellPoint_add S hYFamily hTi hIndeterminateNondeg (some 0)
  have hBaseComponent := (twisted_grading_up_eq S ι hφ (r := r) hU hUI ok hX).1
  have hYConstruction := NegIndexCancellation.rep_cancels_translated_cone S ι hφ hU hUI ok hX hy
  have hShiftedSum : (indexTwistedGrading hφ (X := X) r).up ⊞₂ finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 =
      finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) 0 := by
    have hcan := (indexTwistedGrading hφ (X := X) r).of_equiv2.symm.box_opposite_cancel hYConstruction.symm
    rw [hShiftEval, ← hBaseComponent, box_comm]
    exact hcan
  have hNonOne : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
      pairing2 (finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) (η.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
        tableGram p (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (windowProfileFamily2 c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact ShellGramIdentity.gram_shellPoint_pascalShift_eq S hU hUI ok hξ hc hy2 hShiftedCone hIndeterminateNondeg
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ (finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0)) η
  simp only [ProjectiveFiltration.genericFiber_constantLift] at hlim
  have hGramEventually : ∀ᶠ t in Filter.cofinite,
      pairing2 (finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0) (η.eval2 t) = tableGram p (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (windowProfileFamily2 c U) :=
    eventually_cofinite_of_units_ne_one3 hNonOne
  have hFiltrationGram : pairing2 (ProjectiveFiltration.constantLift _ (finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0)) η = tableGram p (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (windowProfileFamily2 c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hGramEventually.mono fun s h => h.symm))
  have hdn : pairing2 (indexTwistedGrading hφ (X := X) r).down2 (combinedCoordPoint (U := U) (m := m) S ι c) = tableGram p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) (windowProfileFamily2 c U) := by
    rw [hBaseComponent, combinedCoordPoint, ← finiteShellPoint_eq_zero_of_increasing S hTi (index_scaled_profile_ordered (m + 1) U) hIndeterminateNondeg 1]
    exact gram_nodeShellPoint_same S hTi hCFamily hIndeterminateNondeg (some 1)
  have hPrimeAux := profile_pairing_add_left (p := p) hCFamily hYFamily hTi
  have hLocalPairingLimitLe := ProjectiveFiltration.local_pairing_add_limit_le η ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (indexTwistedGrading hφ (X := X) r).up
    (finiteShellPoint S (m + 1) (windowProfileFamily2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))) (fun ω α => basisCoordForms (m := m) ι r α ω) 0)
  rw [hShiftedSum, hη.of_admissible_frame_combination, hFiltrationGram, hdn, hPrimeAux] at hLocalPairingLimitLe
  linarith

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.BoundedTranslateCover
