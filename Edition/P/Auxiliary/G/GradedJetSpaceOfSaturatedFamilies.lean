/- Reading edition
Builds graded jet subspaces of saturated families from a nondegenerate 2×2 matrix and step
data, proving dimension, monotonicity, invariance under coordinate changes and a uniform
distance bound of four times a complementary dimension.
-/

module
public import P.Auxiliary.L.LocalPairingProperties
import P.Auxiliary.O.OppositePairJetPullback
import P.Auxiliary.L.LocalPairingPushforwardComparison
import P.Auxiliary.G.GradedJetSpaceDistanceUnderComplement

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def IsSplitAlong (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedFamily
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)
include hg
theorem dim_gradedJetSpace : FiniteRankModel.size2 (𝔟.gradedJetSpace g c) = 𝔟.growthRate := GradedJet.dim_gradedJetSpace hg 𝔟 c
omit hg in
theorem gradedJetSpace_mono {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily4) : 𝔟.gradedJetSpace g c ≤ otherFamily4.gradedJetSpace g c :=
  GradedJet.gradedJetSpace_mono h g c
theorem gradedJetSpace_const (S : M.Sub Unit) : (const S).gradedJetSpace g c = c.cellClosure Unit S :=
  GradedJet.gradedJetSpace_const hg c S
theorem gradedJetSpace_cancels : Filtration2.IsCellSplit c.z c.z' (𝔟.gradedJetSpace g c) := GradedJet.gradedJetSpace_cancels 𝔟 g c
theorem gradedJetSpace_slice_eq_leading (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.gradedJetSpace g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.leadingCoefficientSpace g c.z c.R j := by
  have h := GradedJet.gradedJetSpace_slice_eq_leading 𝔟 g c ⟨j, by omega⟩
  simp only [GradedJet.intStep, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem gradedJetSpace_translate {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : CellDecomposition M)
    (m : ℤ) (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m)) :
    𝔟.gradedJetSpace g' c' = 𝔟.gradedJetSpace g c :=
  (GradedJet.gradedJetSpace_of_row_proportional hg hg' h 𝔟 c').trans (GradedJet.gradedJetSpace_shift_invariant hz hz' hg 𝔟)
theorem gradedJetSpace_of_zero (hz : c.z = 0) : 𝔟.gradedJetSpace g c = 𝔟.eval2 (kernelVector g) :=
  GradedJet.gradedJetSpace_of_zero hg 𝔟 hz
theorem gradedJetSpace_changeCoordinates (γ : GL (Fin 2) K) : (𝔟.changeCoordinates γ).gradedJetSpace (g * γ) c = 𝔟.gradedJetSpace g c := by
  simp only [SaturatedFamily.gradedJetSpace, SaturatedFamily.leadingCoefficientSpace, jets_change_coordinates]
theorem gradedJetSpace_map {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetSpace g c' = φ.app Unit (𝔟.gradedJetSpace g c) :=
  GradedJet.gradedJetSpace_map φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem gradedJetSpace_pull (Λ : FrobeniusData K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetSpace (chartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetSpace (chartMatrix (Λ.up 1 s)) c :=
  GradedJet.gradedJetSpace_pull 𝔟 c Λ s
theorem localPairing_sub_le_inner_gradedJet (y : M.F) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') :=
  GradedJet.localPairing_sub_le_inner_gradedJet hg 𝔟 c y
theorem gradedJetSpace_dist_le_four_dim (c' : CellDecomposition M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitAlong A B (c.z.step a) ∧ IsSplitAlong A B (c.z'.step a) ∧ IsSplitAlong A B (c'.z.step a) ∧
      IsSplitAlong A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ValuedLattice.dist2 (𝔟.gradedJetSpace g c) (𝔟.gradedJetSpace g c') ≤ 4 * FiniteRankModel.size2 B := by
  refine GradedJet.gradedJetSpace_dist_le_four_dim hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end SaturatedFamily

theorem SaturatedFiltration.isFiltration_gradedJetSpace (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : CellDecomposition M) :
    IsFiltration fun a => (b.step a).gradedJetSpace g c :=
  b.map_steps_form_filtration (fun 𝔟 => 𝔟.gradedJetSpace g c) (fun _ _ h => GradedJet.gradedJetSpace_mono h g c)
    ((GradedJet.gradedJetSpace_const hg c ⊤).trans (c.cellClosure_top Unit))
    ((GradedJet.gradedJetSpace_const hg c ⊥).trans (c.cellClosure_bot Unit))
def SaturatedFiltration.gradedJetSpace (b : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : CellDecomposition M) : M.F :=
  (b.isFiltration_gradedJetSpace hg c).toFiltration3
end LocalModels
end AuxiliaryTheory
