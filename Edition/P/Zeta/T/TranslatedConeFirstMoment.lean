/- Reading edition
Bounds the indicator weight on the admissible interval by p and shows that the translated
cone sum of a truncated weighted profile has vanishing first moment.
-/

module
public import P.Zeta.T.TorusTwistApproximation
public import P.Zeta.S.ShellFiltrationPredicate
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.CoordinateModels.R.RestrictedCoordinateForms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem indicator_weight_le_prime (hUI : U ⊆ admissibleWindow p) (μ : ℝ) : indicatorWeight U μ ≤ (p : ℝ≥0) := by
  unfold indicatorWeight
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem is_decreasing_profile_smul10 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) : ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem shifted_coords_nondegenerate : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

theorem shifted_rep_matches_cone (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) :
    (indexTwistedGrading hφ (X := X) r).up.mean2 = 0 ∧ (indexTwistedGrading hφ (X := X) r).down2.mean2 = 0 := by
  have hT : IsDecreasingTable (m + 1) (descendingProfileFamily r (m + 1) (indicatorWeight U)) := by
    intro i
    have hb : ZeroEstimates.IsDecreasingProfile (m + 1) (ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U)) :=
      ZeroEstimates.Cone.isDecreasingProfile_truncatedRamp (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, indicator_weight_le_prime hUI⟩ le_rfl
    show ZeroEstimates.IsDecreasingProfile (m + 1) ((r - (i : ℕ)) • ZeroEstimates.Cone.prefixProfile (m + 1) (indicatorWeight U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact is_decreasing_profile_smul10 hb _
  have hd : (indexTwistedGrading hφ (X := X) r).down2.mean2 = 0 := by
    rw [(twisted_grading_up_eq S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun i => hT (Fin.rev i))).outputNode _ (shifted_coords_nondegenerate ι)).mean2
  refine ⟨?_, hd⟩
  have h := (indexTwistedGrading hφ (X := X) r).of_equiv2.degree_add_eq_zero
  linarith

theorem translated_cone_first_moment_zero (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hc : IsTruncatedAntitone (m + 1) c) :
    (finiteShellPoint S (m + 1) (windowProfileFamily2 c U) (fun ω α => basisCoordForms ι r α ω) 1).mean2 = 0 := by
  have hT : IsDecreasingTable (m + 1) (windowProfileFamily2 c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • indicatorWeight U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (indicator_weight_le_prime hUI μ)
    · show c i (k + 1) • indicatorWeight U μ ≤ c i k • indicatorWeight U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • indicatorWeight U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((ZeroEstimates.Cone.cone_sum_equivariant_polar S hT).outputNode _ (Rational2.nondegenerate_binomialMatrix_map (shifted_coords_nondegenerate ι) _)).mean2

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslatedMoments

end
