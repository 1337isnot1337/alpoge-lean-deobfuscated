/- Reading edition
Derives a further property of any section meeting the specification when the coefficient
table is dominated on the window, under the standard hypotheses.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.T.TranslatedFrameCombProperties
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.CoordinateModels.R.RestrictedCoordinateForms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

namespace SectionDominatedCase

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem nondegenerate_basis_coord_forms3 : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

omit [NeZero p] in
theorem is_frame_binomial_matrix (x : WittRing2 p) : HasIndependentResidueRows (pascalShiftMatrix r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (pascalShiftMatrix r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_binomial_matrix, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem binomial_matrix_map_int_cast (v : ℤ) : (pascalShiftMatrix r v).map (Int.cast : ℤ → WittRing2 p) = pascalShiftMatrix r (v : WittRing2 p) := by
  ext i l
  simp [pascalShiftMatrix, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem binomial_matrix_int_cast_apply {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    binomialMatrix (v : ZMod (p ^ n)) Z α = ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]

omit [NeZero p] in
theorem teichmuller_add_int_cast_coeff_zero (s : PrimeFieldClosure p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : WittRing2 p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : PrimeFieldClosure p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) v

omit [NeZero p] in
theorem translation_smul_coe [DecidableEq (PrimeFieldClosure p)] (v s : PrimeFieldClosure p) :
    translationMatrix v • (s : OnePoint (PrimeFieldClosure p)) = ((s + v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [translationMatrix, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end SectionDominatedCase

open SectionDominatedCase

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem section_property_of_dominated (hic : isInterlaced p (windowProfileFamily2 c U)) (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) {g : RenamingGroup} {v : ℤ}
    (hg : rename2 g (fun ω α => basisCoordForms (m := m) ι r α ω) = fun ω => binomialMatrix (v : ZMod (p ^ (m + 1))) ((fun ω α => basisCoordForms (m := m) ι r α ω) ω)) :
    ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η = ProjectiveFiltration.changeCoordinates (translationMatrix (v : PrimeFieldClosure p)) η := by
  have hunif := nondegenerate_basis_coord_forms3 (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * basisCoordForms (m := m) ι r β ω) =
      fun ω => binomialMatrix (v : ZMod (p ^ (m + 1))) (fun α => basisCoordForms (m := m) ι r α ω) := by
    funext ω α
    rw [binomial_matrix_int_cast_apply]
  have hSumNondegenerate : Uniform2 fun ω α => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * basisCoordForms (m := m) ι r β ω := by
    rw [e]
    exact Rational2.nondegenerate_binomialMatrix_map hunif _
  have hL : (fun α => rename2 g (basisCoordForms (m := m) ι r α)) =
      fun α ω => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * basisCoordForms (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → s + (v : PrimeFieldClosure p) ≠ 0 → s + (v : PrimeFieldClosure p) ≠ 1 →
      (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η).eval2 (s : OnePoint (PrimeFieldClosure p)) =
        (ProjectiveFiltration.changeCoordinates (translationMatrix (v : PrimeFieldClosure p)) η).eval2 (s : OnePoint (PrimeFieldClosure p)) := by
    intro s h0 h1 hSAux hSCond
    rw [ProjectiveFiltration.generic_fiber_hom, ProjectiveFiltration.generic_fiber_change_coordinates, translation_smul_coe]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : PrimeFieldClosure p)) hSAux) hSCond
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p s)) (shiftIncrement (m + 1) c) = _
    rw [hξ.2.hEquivariant _ _ _ _ hunif (is_frame_binomial_matrix _), hL,
      hξ.2.pull (basisCoordForms ι r) (pascalShiftMatrix r v) (pascalShiftMatrix r (WittVector.teichmuller p s)) _ hunif hSumNondegenerate (is_frame_binomial_matrix _),
      binomial_matrix_map_int_cast, pascalShiftMatrix_mul]
    exact frame_comb_depends_on_coeff_zero S hU hUI ok hξ hc hic hunif (teichmuller_add_int_cast_coeff_zero s v)
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  set inducedHom := ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η with hXi4
  set changedCoords := ProjectiveFiltration.changeCoordinates (translationMatrix (v : PrimeFieldClosure p)) η with hXiSpec3
  have hEventuallyFiberEq : ∀ᶠ s in Filter.cofinite, inducedHom.eval2 s = changedCoords.eval2 s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ((-(v : PrimeFieldClosure p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 - (v : PrimeFieldClosure p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
        Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, hFirstExclusion, hSecondExclusion⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => hFirstExclusion ?_) (fun h => hSecondExclusion ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have hGramEqLeftSelf : pairing2 inducedHom changedCoords = pairing2 inducedHom inducedHom :=
    tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber (ξ := inducedHom) (η := changedCoords))
      ((ProjectiveFiltration.tendsto_gram_genericFiber (ξ := inducedHom) (η := inducedHom)).congr' (hEventuallyFiberEq.mono fun s hs => by
        show pairing2 (inducedHom.eval2 s) (inducedHom.eval2 s) = pairing2 (inducedHom.eval2 s) (changedCoords.eval2 s)
        rw [hs]))
  have hGramEqRightSelf : pairing2 inducedHom changedCoords = pairing2 changedCoords changedCoords :=
    tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber (ξ := inducedHom) (η := changedCoords))
      ((ProjectiveFiltration.tendsto_gram_genericFiber (ξ := changedCoords) (η := changedCoords)).congr' (hEventuallyFiberEq.mono fun s hs => by
        show pairing2 (changedCoords.eval2 s) (changedCoords.eval2 s) = pairing2 (inducedHom.eval2 s) (changedCoords.eval2 s)
        rw [hs]))
  have hd : dist inducedHom changedCoords ^ 2 = 0 := by
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
