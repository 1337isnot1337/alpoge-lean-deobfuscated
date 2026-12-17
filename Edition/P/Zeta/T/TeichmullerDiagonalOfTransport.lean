/- Reading edition
Defines `partialTeichmullerDiagonal s t`: the diagonal matrix with entry `WittVector.teichmuller
p (t α)` on `s` and `1` off `s`. Proves `teichmuller_diagonal_base_of_transport`, of type
`TeichmullerDiagonalBaseOfTransport`: `ξ E (partialTeichmullerDiagonal s t) a = ζ E a` for every
finset `s`, by finset induction. Assumed inputs: `lim : ControlledLimitLaws`, a package `hR`
supplying `hR.base` and `hR.limit_spec`, and a hypothesis `hE` on `E` from the imported
statement. The insert step uses `partial_teichmuller_diagonal_insert` and
`eq_of_torus_geometric_approximation`: if `N.CancelsOnSteps y` and `IsControlledLimit p (fun D
=> unitAction2 (N.tor p D (s D)) • y) z`, then `z = y`, because the action fixes `y` at every
step.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerDiagonalBaseOfTransport

variable {p : ℕ} [Fact p.Prime]

def partialTeichmullerDiagonal {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) : Matrix σ σ (WittRing2 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) else 1

theorem partial_teichmuller_diagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal ∅ t = 1 := by
  simp [partialTeichmullerDiagonal]

theorem partial_teichmuller_diagonal_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) := by
  simp [partialTeichmullerDiagonal]

theorem partial_teichmuller_diagonal_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) : partialTeichmullerDiagonal (insert β s) t = scaleTeichmullerColumn β (t β) (partialTeichmullerDiagonal s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [partialTeichmullerDiagonal, scaleTeichmullerColumn, hβ]
    · simp [partialTeichmullerDiagonal, scaleTeichmullerColumn, Matrix.diagonal_apply_ne _ hα]
  · simp [partialTeichmullerDiagonal, scaleTeichmullerColumn, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem is_frame_partial_teichmuller_diagonal [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    HasIndependentResidueRows (partialTeichmullerDiagonal s t) := by
  let u : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (partialTeichmullerDiagonal s t α l).coeff 0) = u • fun α => Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [partialTeichmullerDiagonal, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [partialTeichmullerDiagonal, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold HasIndependentResidueRows
  rw [e]
  exact (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent.units_smul u

theorem eq_of_torus_geometric_approximation (lim : ControlledLimitLaws) {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)} (N : GradingRep M) {y z : M.F} (hy : N.CancelsOnSteps y)
    (s : ℕ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) (h : IsControlledLimit p (fun D => unitAction2 (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => unitAction2 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (hy a) _
  rw [fix] at h
  have const : IsControlledLimit p (fun _ => y) y := ⟨0, .of_forall fun _ => ControlledApprox.refl2 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end TeichmullerDiagonalBaseOfTransport

open TeichmullerDiagonalBaseOfTransport in
theorem teichmuller_diagonal_base_of_transport : TeichmullerDiagonalBaseOfTransport := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (partialTeichmullerDiagonal s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [partial_teichmuller_diagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, hNSpec, hTorsion⟩ := hR.limit_spec E β hE
      have h := hTorsion (partialTeichmullerDiagonal s t) a (t β) (is_frame_partial_teichmuller_diagonal s t)
      beta_reduce at h hNSpec
      rw [ih, ← partial_teichmuller_diagonal_insert hβ] at h
      exact eq_of_torus_geometric_approximation lim N (hNSpec a) _ h
  simpa [partial_teichmuller_diagonal_univ] using key Finset.univ

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
