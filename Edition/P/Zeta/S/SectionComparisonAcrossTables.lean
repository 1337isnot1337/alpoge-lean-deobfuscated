/- Reading edition
Proves binomial matrices give frames, records Teichmüller and translation identities, and
compares sections satisfying the specification for two admissible coefficient tables.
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

namespace SectionComparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem nondegenerate_basis_coord_forms : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

omit [NeZero p] in
theorem binomial_matrix_is_frame (x : WittRing2 p) : HasIndependentResidueRows (pascalShiftMatrix r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (pascalShiftMatrix r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_binomial_matrix, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem binomial_matrix_int_cast (v : ℤ) : (pascalShiftMatrix r v).map (Int.cast : ℤ → WittRing2 p) = pascalShiftMatrix r (v : WittRing2 p) := by
  ext i l
  simp [pascalShiftMatrix, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem binomial_matrix_apply_sum {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    binomialMatrix (v : ZMod (p ^ n)) Z α = ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]

omit [NeZero p] in
theorem teichmuller_add_int_coeff_zero (s : PrimeFieldClosure p) (v : ℤ) :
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

end SectionComparison

open SectionComparison

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem section_comparison_of_tables (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : IsTruncatedAntitone (m + 1) a) (ha' : IsTruncatedAntitone (m + 1) a') (hAprimeCond : isInterlaced p (windowProfileFamily2 a' U))
    {η η' : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ a η)
    (eta_le_one_div_fifty : SectionSpec S ι hφ (X := X) (U := U) ξ a' η')
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1))} (hDataZ : Uniform2 Z) {g g' : RenamingGroup} {v₀ shift7 : ℤ}
    (hg : rename2 g (fun ω α => basisCoordForms (m := m) ι r α ω) = fun ω => binomialMatrix (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : rename2 g' (fun ω α => basisCoordForms (m := m) ι r α ω) = fun ω => binomialMatrix (shift7 : ZMod (p ^ (m + 1))) (Z ω)) :
    pairing2 (ProjectiveFiltration.changeCoordinates (translationMatrix (-(v₀ : PrimeFieldClosure p))) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η))
             (ProjectiveFiltration.changeCoordinates (translationMatrix (-(shift7 : PrimeFieldClosure p))) (ProjectiveFiltration.hom (W.act.hom g') (W.hActDim g' Unit) η')) =
      tableGram p (m + 1) (windowProfileFamily2 a U) (windowProfileFamily2 a' U) := by
  have hunif := SectionComparison.nondegenerate_basis_coord_forms (p := p) (m := m) (r := r) ι
  have hZ' : Uniform2 fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := hDataZ
  have hNondegCombo : ∀ v : ℤ, Uniform2 fun ω α => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => binomialMatrix (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (SectionComparison.binomial_matrix_apply_sum v (Z ω) α).symm
    rw [e]
    exact Rational2.nondegenerate_binomialMatrix_map hDataZ _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : FrobeniusProjectiveFiltration p W.M}, SectionSpec S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : RenamingGroup} {v : ℤ}, rename2 k (fun ω α => basisCoordForms (m := m) ι r α ω) =
        (fun ω => binomialMatrix (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : PrimeFieldClosure p, t + -(v : PrimeFieldClosure p) ≠ 0 → t + -(v : PrimeFieldClosure p) ≠ 1 →
      (ProjectiveFiltration.changeCoordinates (translationMatrix (-(v : PrimeFieldClosure p))) (ProjectiveFiltration.hom (W.act.hom k) (W.hActDim k Unit) ζ)).eval2 (t : OnePoint (PrimeFieldClosure p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (pascalShiftMatrix r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)) + ((v : ℤ) : WittRing2 p))) (shiftIncrement (m + 1) b) := by
    intro b ζ hζ k v hk t hNeZero hne1
    have hL : (fun α => rename2 k (basisCoordForms (m := m) ι r α)) =
        fun α ω => ∑ β, ((pascalShiftMatrix r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (SectionComparison.binomial_matrix_apply_sum v (Z ω) α)
    rw [ProjectiveFiltration.generic_fiber_change_coordinates, SectionComparison.translation_smul_coe, ProjectiveFiltration.generic_fiber_hom]
    have e1 := hζ.fib (Units.mk0 (t + -(v : PrimeFieldClosure p)) hNeZero) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (basisCoordForms ι r) (pascalShiftMatrix r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)))) (shiftIncrement (m + 1) b) = _
    rw [hξ.2.hEquivariant _ _ _ _ hunif (SectionComparison.binomial_matrix_is_frame _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (pascalShiftMatrix r v)
        (pascalShiftMatrix r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)))) _ hZ' (hNondegCombo v) (SectionComparison.binomial_matrix_is_frame _),
      SectionComparison.binomial_matrix_int_cast, pascalShiftMatrix_mul]
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hGramCofinite : ∀ᶠ s in Filter.cofinite,
      pairing2 ((ProjectiveFiltration.changeCoordinates (translationMatrix (-(v₀ : PrimeFieldClosure p))) (ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η)).eval2 s)
        ((ProjectiveFiltration.changeCoordinates (translationMatrix (-(shift7 : PrimeFieldClosure p))) (ProjectiveFiltration.hom (W.act.hom g') (W.hActDim g' Unit) η')).eval2 s) =
      tableGram p (m + 1) (windowProfileFamily2 a U) (windowProfileFamily2 a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      (((v₀ : PrimeFieldClosure p) + 1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((shift7 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      (((shift7 : PrimeFieldClosure p) + 1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, hTNeShift, hTNeShiftSucc⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : PrimeFieldClosure p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : PrimeFieldClosure p) by linear_combination h])
      have a1 : t + -(v₀ : PrimeFieldClosure p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : PrimeFieldClosure p) + 1 by linear_combination h])
      have hSubNeZero : t + -(shift7 : PrimeFieldClosure p) ≠ 0 := fun h => hTNeShift (by rw [show t = (shift7 : PrimeFieldClosure p) by linear_combination h])
      have hSubNeOne : t + -(shift7 : PrimeFieldClosure p) ≠ 1 := fun h => hTNeShiftSucc (by rw [show t = (shift7 : PrimeFieldClosure p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(shift7 : PrimeFieldClosure p)) + ((shift7 : ℤ) : WittRing2 p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : PrimeFieldClosure p)) + ((v₀ : ℤ) : WittRing2 p)).coeff 0 := by
        rw [SectionComparison.teichmuller_add_int_coeff_zero, SectionComparison.teichmuller_add_int_coeff_zero, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key eta_le_one_div_fifty hg' t hSubNeZero hSubNeOne, frame_comb_depends_on_coeff_zero S hU hUI ok hξ ha' hAprimeCond hZ' hx]
      exact gram_translated_frame_comb S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber _ _) ?_
  exact tendsto_const_nhds.congr' (hGramCofinite.mono fun s hs => hs.symm)

end ZetaTheory.ProjectiveLineShells.SectionConstruction2
