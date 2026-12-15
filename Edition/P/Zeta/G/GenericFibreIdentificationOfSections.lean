/- Reading edition
Identifies generic fibres of a section with prescribed points via a norm and local pairing
criterion, together with scaling, binomial shift and renaming identities for table points.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.C.CofiniteFibreAgreementForSections
public import P.Zeta.S.SectionBoundsFromIndexRamp
public import P.Zeta.S.SectionDominatedProperty
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.Auxiliary.P.ProjectiveFiltrationLocalPairing
public import P.PrimeCoordinates.T.TaggedLimitSymmetrySplitting
public import P.Auxiliary.M.MetricConeGramBasics
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.CoordinateModels.R.RestrictedCoordinateForms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

namespace SectionFibreFormula

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

omit [W.IsDense] in
theorem point_to_model_some (v : ℤ) : IntegralProjectivePoint.point2 p (some v) = ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  show ((algebraMap (ZMod p) (PrimeFieldClosure p) (v : ZMod p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem point_to_model_none : IntegralProjectivePoint.point2 p none = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := rfl

omit [W.IsDense] in
theorem translation_smul_coe2 [DecidableEq (PrimeFieldClosure p)] (v s : PrimeFieldClosure p) :
    translationMatrix v • (s : OnePoint (PrimeFieldClosure p)) = ((s + v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [translationMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem binomial_matrix_zero_comp {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : binomialMatrix (0 : R) (binomialMatrix v y) = binomialMatrix v y := by
  simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, zero_add]

variable {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem tangent_point_binomial_shift (a : ProfileFamily r) (v : ℤ) :
    finiteShellPoint S n a (fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω)) 0 = finiteShellPoint S n a Z v := by
  unfold finiteShellPoint
  congr 1
  funext ω
  rw [Int.cast_zero, binomial_matrix_zero_comp]

theorem tangent_point_smul {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (t : ℝ≥0) (v : ℤ) :
    finiteShellPoint S n (t • a) Z v = t • finiteShellPoint S n a Z v := by
  unfold finiteShellPoint
  exact ZeroEstimates.Cone.cone_sum_smul S ha t (Rational2.nondegenerate_binomialMatrix_map hDataZ _)

theorem rev_point_smul {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (t : ℝ≥0) :
    infinityShellPoint S n (t • a) Z = t • infinityShellPoint S n a Z := by
  unfold infinityShellPoint
  exact ZeroEstimates.Cone.cone_sum_smul S (fun i => ha (Fin.rev i)) t hDataZ

theorem smul_tangent_point_rename2 {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (g : RenamingGroup) (v : ℤ) :
    g • finiteShellPoint S n a Z v = finiteShellPoint S n a (rename2 g Z) v := by
  unfold finiteShellPoint
  rw [(ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hDataZ _)]
  rfl

omit [W.IsDense] in
theorem hom_generic_fiber_smul2 (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p)) :
    (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η).eval2 s = g • η.eval2 s := by
  rw [ProjectiveFiltration.generic_fiber_hom]
  rfl

omit [W.IsDense] in
theorem local_pairing_hom_smul2 (g : RenamingGroup) (η : FrobeniusProjectiveFiltration p W.M) (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) :
    ProjectiveFiltration.localPairing s (g • z) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η) = ProjectiveFiltration.localPairing s z η :=
  ProjectiveFiltration.local_pairing_hom η s z (W.act.hom g) (W.hActDim g Unit)

omit [W.IsDense] in
theorem generic_fiber_eq_of_local_pairing_ge {η : FrobeniusProjectiveFiltration p W.M} {s : OnePoint (PrimeFieldClosure p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : norm2 z ^ 2 = norm2 η ^ 2) (h : (t : ℝ) * norm2 z ^ 2 ≤ ProjectiveFiltration.localPairing s (t • z) η) : η.eval2 s = z := by
  have h2 := ProjectiveFiltration.local_pairing_le_fiber_gram η s (t • z)
  rw [inner_smul_left2] at h2
  have h3 : norm2 z ^ 2 ≤ pairing2 z (η.eval2 s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply MetricCone.MetricCone2.eq_of_norm_le_and_sq_le_gram
  rw [ProjectiveFiltration.normFromZero_genericFiber, ← hz, inner_comm]
  linarith

end SectionFibreFormula

open SectionFibreFormula

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem section_generic_fiber_eq (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) (hic : isInterlaced p (windowProfileFamily2 c U)) :
    (∀ v : IntegralProjectivePoint, η.eval2 (IntegralProjectivePoint.point2 p v) = nodeShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, IsTruncatedAntitone (m + 1) y → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤
        ProjectiveFiltration.localPairing (IntegralProjectivePoint.point2 p (some v)) (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨hZeroCase2, -, hWitnessSpec, -, -, -⟩ := section_fibre_eventually S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, hInftyCase, -⟩ := section_bound_from_index_ramp S ι hφ hU hUI ok hξ hX hc hη hic.1
  have hDataZ : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
    have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
        fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [basisCoordForms]
      rw [NatPrimes.unit_generator_basis_vector]
    rwa [e] at h
  set Z : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => basisCoordForms (m := m) ι r α ω with blockMatrix
  have hT : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := RenamingEquivariance.isDecreasingTable_restrict hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have hOneAddCNeZero : (1 + C) ≠ 0 := by positivity
  have hTPos : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 hOneAddCNeZero)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ hOneAddCNeZero
  have hScaledC : IsTruncatedAntitone (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have hSmulComm : windowProfileFamily2 (t • c) U = t • windowProfileFamily2 c U := by
    funext i j
    simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul, smul_smul]
  have hScaledConjugate : isGapBounded p (indicatorWeight U) (windowProfileFamily2 (t • c) U) := by
    intro i j μ _
    simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * indicatorWeight U μ ≤ 1 * indicatorWeight U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = indicatorWeight U μ := one_mul _
      _ ≤ t * c i.succ j * indicatorWeight U μ + indicatorWeight U μ := le_add_self
  have hScaledCardSpec : IsDecreasingTable (m + 1) (t • windowProfileFamily2 c U) := hSmulComm ▸ RenamingEquivariance.isDecreasingTable_restrict hScaledC hU.measurableSet hUI
  have hEtaAtZero : η.eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) Z 0 := by
    have hnz : norm2 (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) Z 0) ^ 2 = norm2 η ^ 2 := by
      rw [hWitnessSpec, ← inner_self]
      exact gram_nodeShellPoint_same S hT hT hDataZ (some 0)
    refine generic_fiber_eq_of_local_pairing_ge hTPos hnz ?_
    have h := hZeroCase2 (t • c) hScaledC hScaledConjugate
    have e : pairing2 (finiteShellPoint S (m + 1) (t • windowProfileFamily2 c U) Z 0) (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) Z 0) =
        tableGram p (m + 1) (t • windowProfileFamily2 c U) (windowProfileFamily2 c U) := gram_nodeShellPoint_same S hScaledCardSpec hT hDataZ (some 0)
    rw [hSmulComm, ← e, tangent_point_smul S hT hDataZ, inner_smul_left2, inner_self] at h
    exact h
  have hFiberInfty : η.eval2 OnePoint.infty = infinityShellPoint S (m + 1) (windowProfileFamily2 c U) Z := by
    have hnz : norm2 (infinityShellPoint S (m + 1) (windowProfileFamily2 c U) Z) ^ 2 = norm2 η ^ 2 := by
      rw [hWitnessSpec, ← inner_self]
      exact gram_nodeShellPoint_same S hT hT hDataZ none
    refine generic_fiber_eq_of_local_pairing_ge hTPos hnz ?_
    have hf : isModuliDominated p (windowProfileFamily2 (t • c) U) := by
      rw [hSmulComm]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := hInftyCase (t • c) hScaledC hf hScaledConjugate
    have e : pairing2 (infinityShellPoint S (m + 1) (t • windowProfileFamily2 c U) Z) (infinityShellPoint S (m + 1) (windowProfileFamily2 c U) Z) =
        tableGram p (m + 1) (t • windowProfileFamily2 c U) (windowProfileFamily2 c U) := gram_nodeShellPoint_same S hScaledCardSpec hT hDataZ none
    rw [hSmulComm, ← e, rev_point_smul S hT hDataZ, inner_smul_left2, inner_self] at h
    exact h
  have hShiftExists : ∀ v : ℤ, ∃ g : RenamingGroup, rename2 g Z = fun ω => binomialMatrix (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => DigitPartitions.exists_renaming_of_fiberCount_eq hDataZ (Rational2.nondegenerate_binomialMatrix_map hDataZ _)
  have hFiberInt : ∀ v : ℤ, η.eval2 ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = finiteShellPoint S (m + 1) (windowProfileFamily2 c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := hShiftExists v
    have hFiberEstimate4 := section_property_of_dominated S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.eval2 ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
        (ProjectiveFiltration.changeCoordinates (translationMatrix (v : PrimeFieldClosure p)) η).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
      rw [ProjectiveFiltration.generic_fiber_change_coordinates, translation_smul_coe2, zero_add]
    rw [e1, ← hFiberEstimate4, hom_generic_fiber_smul2, hEtaAtZero, smul_tangent_point_rename2 S hT hDataZ, hg, tangent_point_binomial_shift]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [point_to_model_none]; exact hFiberInfty
    | some v => rw [point_to_model_some]; exact hFiberInt v
  · obtain ⟨g, hg⟩ := hShiftExists v
    have hFiberEstimate4 := section_property_of_dominated S ι hφ hic hU hUI ok hξ hX hc hη hg
    have hCardYSpec : IsDecreasingTable (m + 1) (windowProfileFamily2 y U) := RenamingEquivariance.isDecreasingTable_restrict hy hU.measurableSet hUI
    have hValueSmulZero : finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z v = g • finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z 0 := by
      rw [smul_tangent_point_rename2 S hCardYSpec hDataZ, hg, tangent_point_binomial_shift]
    have e2 : ProjectiveFiltration.localPairing ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (g • finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z 0) η =
        ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (g • finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z 0)
          (ProjectiveFiltration.changeCoordinates (translationMatrix (v : PrimeFieldClosure p)) η) := by
      rw [(ProjectiveFiltration.change_coordinates_pairing_formulas (ξ := η) (η := η) (s := ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (z := g • finiteShellPoint S (m + 1) (windowProfileFamily2 y U) Z 0) (translationMatrix (v : PrimeFieldClosure p))).2.2, translation_smul_coe2, zero_add]
    rw [point_to_model_some, hValueSmulZero, e2, ← hFiberEstimate4, local_pairing_hom_smul2]
    exact hZeroCase2 y hy hgy

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
