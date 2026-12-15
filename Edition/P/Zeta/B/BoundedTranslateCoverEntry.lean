/- Reading edition
Records that the shifted basis coordinate family is nondegenerate and states existence of
bounded translate covers for frame combination data under window and compatibility
hypotheses.
-/

module

public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.T.TranslatedFrameCombProperties
import P.PrimeCoordinates.D.DigitReductionAndAdaptedBases
import P.CoordinateModels.R.RestrictedCoordinateForms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SectionConstruction2.BoundedTranslateCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

namespace Coords

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem nondegenerate_basis_coord_forms2 : Uniform2 fun ω (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω := by
  have h := coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (1 : LinearGroup p m) l) ω) =
      fun ω α => basisCoordForms (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [basisCoordForms]
    rw [NatPrimes.unit_generator_basis_vector]
  rwa [e] at h

end Coords

open Coords

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem perm_apply_eq_of_fixes_torsion (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, Invariant2 (fun (ω : SampleDomain) (α : Fin (r + 1)) => basisCoordForms (p := p) (m := m) ι r α ω) (η.eval2 s) := by
  intro s g hg
  have hunif := nondegenerate_basis_coord_forms2 (p := p) (m := m) (r := r) ι
  set η' := ProjectiveFiltration.hom (W.act.hom g) (W.hActDim g Unit) η with eta_le_one_div_fifty
  have hFiberSmul : ∀ t, η'.eval2 t = g • η.eval2 t := fun t => by
    rw [eta_le_one_div_fifty, ProjectiveFiltration.generic_fiber_hom]
    rfl
  have key : ∀ u : PrimeFieldClosure p, u ≠ 0 → u ≠ 1 →
      η'.eval2 (u : OnePoint (PrimeFieldClosure p)) = η.eval2 (u : OnePoint (PrimeFieldClosure p)) := by
    intro u h0 h1
    rw [hFiberSmul]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact translated_fixed_by_stabilizer S (Z := basisCoordForms (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hFiberEventuallyEq : ∀ᶠ t in Filter.cofinite, η'.eval2 t = η.eval2 t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have hGramEqPrimeSelf : pairing2 η' η = pairing2 η' η' :=
    tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber (ξ := η') (η := η))
      ((ProjectiveFiltration.tendsto_gram_genericFiber (ξ := η') (η := η')).congr' (hFiberEventuallyEq.mono fun t ht => by
        show pairing2 (η'.eval2 t) (η'.eval2 t) = pairing2 (η'.eval2 t) (η.eval2 t)
        rw [ht]))
  have hGramEqSelf : pairing2 η' η = pairing2 η η :=
    tendsto_nhds_unique (ProjectiveFiltration.tendsto_gram_genericFiber (ξ := η') (η := η))
      ((ProjectiveFiltration.tendsto_gram_genericFiber (ξ := η) (η := η)).congr' (hFiberEventuallyEq.mono fun t ht => by
        show pairing2 (η.eval2 t) (η.eval2 t) = pairing2 (η'.eval2 t) (η.eval2 t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := ProjectiveFiltration.dist_genericFiber_le (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← hFiberSmul]
  exact dist_le_zero.1 hs

end ZetaTheory.ProjectiveLineShells.SectionConstruction2.BoundedTranslateCover
