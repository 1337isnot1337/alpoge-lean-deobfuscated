/- Reading edition
Defines filtrations valued in approximable families, with evaluation at points of the
projective line, constant lifts, local pairings and extended degree, and transport along
homomorphisms, coordinate changes, Frobenius iteration and dimension-preserving maps.
-/

module
public import P.Auxiliary.A.ApproximableFamilyTransport

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

abbrev ProjectiveFiltration (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) := Filtration2 (ApproximableFamily Λ M)

namespace ProjectiveFiltration
def eval2 (ξ : ProjectiveFiltration Λ M) (s : OnePoint K) : M.F := Filtration2.map2 (ApproximableFamily.ev s) (ApproximableFamily.val_apply2 s) (ApproximableFamily.top_apply2 s) ξ
theorem val_constantLift (S : M.Sub Unit) : val (ApproximableFamily.constantLift Λ S) = val S :=
  (ApproximableFamily.val_apply2 OnePoint.infty (ApproximableFamily.constantLift Λ S)).symm
def constantLift (Λ : FrobeniusData K) (z : M.F) : ProjectiveFiltration Λ M :=
  Filtration2.map2 (⟨ApproximableFamily.constantLift Λ, OrderHomClass.mono (ApproximableFamily.constHom Λ M)⟩ : M.Sub Unit →o ApproximableFamily Λ M) val_constantLift ApproximableFamily.const_top z
def localPairing (s : OnePoint K) (z : M.F) (ξ : ProjectiveFiltration Λ M) : ℝ := Filtration2.integratedDegree (ApproximableFamily.localPairing s z) ξ
def extendedDegree (ξ : ProjectiveFiltration Λ M) : ℝ≥0∞ := ∫⁻ a, ApproximableFamily.degree4 (ξ.step a)
def HasFiniteDegree2 (ξ : ProjectiveFiltration Λ M) : Prop := ξ.extendedDegree ≠ ∞
def degree4 (ξ : ProjectiveFiltration Λ M) : ℝ := ξ.extendedDegree.toReal
def filtrationScore (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : ProjectiveFiltration Λ M) : ℝ := ∑ v ∈ N, localPairing v (z v) ξ - ξ.degree4
def hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ N :=
  Filtration2.map2 (ApproximableFamily.hom φ hφ) (ApproximableFamily.val_hom φ hφ) (ApproximableFamily.hom_top φ hφ) ξ
def changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ M :=
  Filtration2.map2 (ApproximableFamily.changeCoordinates γ).toOrderEmbedding.toOrderHom (ApproximableFamily.val_change_coordinates γ) (ApproximableFamily.changeCoordinates γ).map_top ξ
def iterateFrobenius2 (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ M := Filtration2.map2 ApproximableFamily.iterateFrobenius2.toOrderEmbedding.toOrderHom ApproximableFamily.val_iterate_frobenius ApproximableFamily.iterateFrobenius2.map_top ξ
def pushforward2 {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ N :=
  Filtration2.map2 (ApproximableFamily.pushforward2 d) (ApproximableFamily.val_pushforward d) (ApproximableFamily.pushforward_top d) ξ
end ProjectiveFiltration
theorem SaturatedFiltration.generated_steps_form_filtration (c : SaturatedFiltration M) (Λ : FrobeniusData K) (f : ℕ) : IsFiltration fun a => ApproximableFamily.gen Λ f (c.step a) (c.deg a) := by
  have constantLift : ∀ S (h : (SaturatedFamily.const S : SaturatedFamily M).HasFiniteDegree), ApproximableFamily.gen Λ f _ h = ApproximableFamily.constantLift Λ S := fun S _ =>
    ApproximableFamily.ext fun _ => SaturatedFamily.eval_const2 S _
  let F : SaturatedFamily M → ApproximableFamily Λ M := fun x => ⨆ (y : SaturatedFamily M) (hy : y.HasFiniteDegree) (_ : y ≤ x), ApproximableFamily.gen Λ f y hy
  have hF : ∀ x hx, F x = ApproximableFamily.gen Λ f x hx := fun x hx => le_antisymm
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun h s => SaturatedFamily.eval_mono h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.map_steps_form_filtration F
    (fun x y hxy => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (SaturatedFamily.const ⊤) (c.low.choose_spec ▸ c.deg _), constantLift, ApproximableFamily.const_top])
    (by rw [hF (SaturatedFamily.const ⊥) (c.high.choose_spec ▸ c.deg _), constantLift, ApproximableFamily.const_bot]) using 2 with a
  exact (hF _ (c.deg a)).symm
def SaturatedFiltration.generatedFiltration (c : SaturatedFiltration M) (Λ : FrobeniusData K) (f : ℕ) : ProjectiveFiltration Λ M := (c.generated_steps_form_filtration Λ f).toFiltration3

end LocalModels
end AuxiliaryTheory
