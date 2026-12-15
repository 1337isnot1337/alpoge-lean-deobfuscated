/- Reading edition
Shows coordinate changes by translation matrices preserve constant lifts, norms and
degrees, shift labels, and transport section data at label zero to label v0 via binomial
shifts.
-/

module

public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.L.ListSumsOfRestrictedTables
public import P.ZeroEstimates.P.PartitionedFiltrationConstructionAndDegree

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslationEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.ProjectiveLineShells

section InfiniteField
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K} [DecidableEq K]

theorem constant_lift_change_coords (γ : GL (Fin 2) K) (z : M.F) : (ProjectiveFiltration.constantLift Λ z).changeCoordinates γ = ProjectiveFiltration.constantLift Λ z := by
  apply Filtration2.ext
  funext a
  simp only [ProjectiveFiltration.changeCoordinates, ProjectiveFiltration.constantLift, Filtration2.step_map]
  exact ApproximableFamily.ext fun s => rfl

theorem gram_constant_lift_change_coords (γ : GL (Fin 2) K) (z : M.F) (ξ : ProjectiveFiltration Λ M) :
    pairing2 (ProjectiveFiltration.constantLift Λ z) (ξ.changeCoordinates γ) = pairing2 (ProjectiveFiltration.constantLift Λ z) ξ := by
  have h := (ProjectiveFiltration.change_coordinates_pairing_formulas (ProjectiveFiltration.constantLift Λ z) ξ OnePoint.infty z γ).1
  rwa [constant_lift_change_coords] at h

theorem norm_sq_change_coords (γ : GL (Fin 2) K) (ξ : ProjectiveFiltration Λ M) : norm2 (ξ.changeCoordinates γ) ^ 2 = norm2 ξ ^ 2 := by
  rw [← MetricCone.inner_self, ← MetricCone.inner_self]
  exact (ProjectiveFiltration.change_coordinates_pairing_formulas ξ ξ OnePoint.infty 0 γ).1

theorem extended_degree_change_coords (γ : GL (Fin 2) K) (ξ : ProjectiveFiltration Λ M) : (ξ.changeCoordinates γ).extendedDegree = ξ.extendedDegree :=
  (ProjectiveFiltration.change_coordinates_pairing_formulas ξ ξ OnePoint.infty 0 γ).2.1

theorem local_pairing_change_coordinates (γ : GL (Fin 2) K) (ξ : ProjectiveFiltration Λ M) (s : OnePoint K) (z : M.F) :
    ProjectiveFiltration.localPairing s z (ξ.changeCoordinates γ) = ProjectiveFiltration.localPairing (γ • s) z ξ :=
  (ProjectiveFiltration.change_coordinates_pairing_formulas ξ ξ s z γ).2.2

end InfiniteField

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

theorem point_to_model_some (w : ℤ) : IntegralProjectivePoint.point2 p (some w) = ((w : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [IntegralProjectivePoint.point2, IntegralProjectivePoint.weightLevelSet, embed2]

theorem point_to_model_none : IntegralProjectivePoint.point2 p none = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := by
  simp [IntegralProjectivePoint.point2, IntegralProjectivePoint.weightLevelSet, embed2]

theorem translation_matrix_coe (v : PrimeFieldClosure p) :
    ((translationMatrix v : GL (Fin 2) (PrimeFieldClosure p)) : Matrix (Fin 2) (Fin 2) (PrimeFieldClosure p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem translation_smul_infty (v : PrimeFieldClosure p) : translationMatrix v • (OnePoint.infty : OnePoint (PrimeFieldClosure p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, translation_matrix_coe]
  simp

open Classical in
theorem translation_smul_point_some (v₀ w : ℤ) :
    translationMatrix (-(v₀ : PrimeFieldClosure p)) • IntegralProjectivePoint.point2 p (some w) = IntegralProjectivePoint.point2 p (some (w - v₀)) := by
  rw [point_to_model_some, point_to_model_some, OnePoint.smul_some_eq_ite, translation_matrix_coe]
  simp [sub_eq_add_neg]

open Classical in
theorem translation_smul_point_map (v₀ : ℤ) (v : IntegralProjectivePoint) :
    translationMatrix (-(v₀ : PrimeFieldClosure p)) • IntegralProjectivePoint.point2 p v = IntegralProjectivePoint.point2 p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [point_to_model_none]; exact translation_smul_infty _
  | some w => exact translation_smul_point_some v₀ w

theorem tangent_point_binomial_shift_sub (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    finiteShellPoint S n a (fun ω => binomialMatrix (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = finiteShellPoint S n a Z w := by
  unfold finiteShellPoint
  congr 1
  funext ω
  simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul]
  congr 2
  push_cast
  ring

theorem rev_point_binomial_invariant {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hTableCondition : isModuliDominated p a) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (s : ZMod (p ^ n)) : infinityShellPoint S n a (fun ω => binomialMatrix s (Z ω)) = infinityShellPoint S n a Z := by
  unfold infinityShellPoint
  exact cone_invariant_upper_triangular S (fun i => ha (Fin.rev i)) (Rational2.rev_increasing_of_dominated hTableCondition) (pascalShiftMatrix_upper_unitriangular r s).1
    (fun i => by rw [(pascalShiftMatrix_upper_unitriangular r s).2 i]; exact isUnit_one) hDataZ

theorem point_binomial_shift {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hTableCondition : isModuliDominated p a) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) (v₀ : ℤ) (v : IntegralProjectivePoint) :
    nodeShellPoint S n a Z v = nodeShellPoint S n a (fun ω => binomialMatrix (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (rev_point_binomial_invariant S ha hTableCondition hDataZ _).symm
  | some w => exact (tangent_point_binomial_shift_sub S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem is_decreasing_profile_nsmul2 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (k : ℕ) : ZeroEstimates.IsDecreasingProfile n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem decreasing_profiles_descending_family (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U)) := fun _ =>
  is_decreasing_profile_nsmul2 (ZeroEstimates.Cone.ProjectiveApproximation.isDecreasingProfile_of_subwindow hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem descending_profile_family_antitone (γ : ℝ → ℝ≥0) : isModuliDominated p (descendingProfileFamily r n γ) := by
  intro i j μ _
  simp only [descendingProfileFamily, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.TranslationEquivariance

namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

open Classical in
theorem section_data_translate (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone n c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : IsShellFiltration S n U (fun ω => binomialMatrix (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    IsShellFiltration S n U Z v₀ c (ProjectiveFiltration.changeCoordinates (translationMatrix (-(v₀ : PrimeFieldClosure p))) η) := by
  have hPropOnU : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, IsTruncatedAntitone n y → IsDecreasingTable n (windowProfileFamily2 y U) := fun y hy => RenamingEquivariance.isDecreasingTable_restrict hy hU.measurableSet hUI
  have hUT : IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U)) := TranslationEquivariance.decreasing_profiles_descending_family hW hU hUI
  refine
    { hasFiniteDegree := ?_, fix := ?_, pos := ?_, neg := ?_, norm_sq_eq_weighted_step_sum := ?_, con := ?_, fib := ?_, dg := ?_,
      contract3 := ?_, hLocalRelation := ?_, gen := ?_, hFiberEq := ?_, hConjCompat := ?_ }
  · unfold ProjectiveFiltration.HasFiniteDegree2
    rw [TranslationEquivariance.extended_degree_change_coords]
    exact hη.hasFiniteDegree
  · intro s g hg
    rw [ProjectiveFiltration.generic_fiber_change_coordinates]
    refine hη.fix _ g ?_
    change (fun ω => binomialMatrix (v₀ : ZMod (p ^ n)) (rename2 g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [TranslationEquivariance.gram_constant_lift_change_coords]
    exact hη.pos u hu
  · intro B
    rw [TranslationEquivariance.gram_constant_lift_change_coords]
    exact hη.neg B
  · rw [TranslationEquivariance.norm_sq_change_coords]
    exact hη.norm_sq_eq_weighted_step_sum
  · intro y hy hg
    rw [TranslationEquivariance.local_pairing_change_coordinates, TranslationEquivariance.translation_smul_point_some, ← TranslationEquivariance.tangent_point_binomial_shift_sub S (windowProfileFamily2 y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [ProjectiveFiltration.generic_fiber_change_coordinates, TranslationEquivariance.translation_smul_point_some, ← TranslationEquivariance.tangent_point_binomial_shift_sub S (windowProfileFamily2 c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold ProjectiveFiltration.degree4
    rw [TranslationEquivariance.extended_degree_change_coords]
    exact hη.dg hf
  · intro hf x hx
    rw [TranslationEquivariance.local_pairing_change_coordinates, TranslationEquivariance.translation_smul_infty,
      ← TranslationEquivariance.rev_point_binomial_invariant S hUT (TranslationEquivariance.descending_profile_family_antitone _) hDataZ (v₀ : ZMod (p ^ n))]
    exact hη.contract3 hf x hx
  · intro hf y hy hfy hg
    rw [TranslationEquivariance.local_pairing_change_coordinates, TranslationEquivariance.translation_smul_infty,
      ← TranslationEquivariance.rev_point_binomial_invariant S (hPropOnU y hy) hfy hDataZ (v₀ : ZMod (p ^ n))]
    exact hη.hLocalRelation hf y hy hfy hg
  · intro hf y hy hfy v
    rw [TranslationEquivariance.gram_constant_lift_change_coords, TranslationEquivariance.point_binomial_shift S (hPropOnU y hy) hfy hDataZ v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [ProjectiveFiltration.generic_fiber_change_coordinates, TranslationEquivariance.translation_smul_point_map, TranslationEquivariance.point_binomial_shift S (hPropOnU c hc) hi.1 hDataZ v₀ v]
    exact hη.hFiberEq hi _
  · intro hi w y hy hg
    rw [TranslationEquivariance.local_pairing_change_coordinates, TranslationEquivariance.translation_smul_point_some, ← TranslationEquivariance.tangent_point_binomial_shift_sub S (windowProfileFamily2 y U) Z v₀ w]
    exact hη.hConjCompat hi _ y hy hg

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
