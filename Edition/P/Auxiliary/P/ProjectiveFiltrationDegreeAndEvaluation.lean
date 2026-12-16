/- Reading edition
Defines ProjectiveFiltration with point evaluation, constant lifts, local
pairings, integrated degree, filtrationScore, and morphism, GL(2, K), and
Frobenius maps, and lifts a SaturatedFiltration at level f to generatedFiltration.
-/

module

public import P.Auxiliary.S.SupportMapsAndFrobeniusDegree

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
theorem val_constantLift (S : M.Sub Unit) : val (ApproximableFamily.constantLift Λ S) = val S := rfl
def constantLift (Λ : FrobeniusData K) (z : M.F) : ProjectiveFiltration Λ M :=
  Filtration2.map2 (⟨ApproximableFamily.constantLift Λ, OrderHomClass.mono (ApproximableFamily.constHom Λ M)⟩ : M.Sub Unit →o ApproximableFamily Λ M) val_constantLift ApproximableFamily.const_top z
def localPairing (s : OnePoint K) (z : M.F) (ξ : ProjectiveFiltration Λ M) : ℝ := Filtration2.integratedDegree (ApproximableFamily.localPairing s z) ξ
def extendedDegree (ξ : ProjectiveFiltration Λ M) : ℝ≥0∞ := ∫⁻ a, ApproximableFamily.degree4 (ξ.step a)
def HasFiniteDegree2 (ξ : ProjectiveFiltration Λ M) : Prop := ξ.extendedDegree ≠ ∞
def degree4 (ξ : ProjectiveFiltration Λ M) : ℝ := ξ.extendedDegree.toReal
def filtrationScore (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : ProjectiveFiltration Λ M) : ℝ := ∑ v ∈ N, localPairing v (z v) ξ - ξ.degree4
def hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ N :=
  Filtration2.map2 (ApproximableFamily.hom φ hφ) (ApproximableFamily.val_hom φ hφ) (ApproximableFamily.hom_top φ hφ) ξ
def changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ M :=
  Filtration2.map2 (ApproximableFamily.changeCoordinates γ).toOrderEmbedding.toOrderHom (ApproximableFamily.val_change_coordinates γ) (ApproximableFamily.changeCoordinates γ).map_top ξ
def iterateFrobenius2 (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ M := Filtration2.map2 ApproximableFamily.iterateFrobenius2.toOrderEmbedding.toOrderHom ApproximableFamily.val_iterate_frobenius ApproximableFamily.iterateFrobenius2.map_top ξ
def pushforward2 {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (ξ : ProjectiveFiltration Λ M) : ProjectiveFiltration Λ N :=
  Filtration2.map2 (ApproximableFamily.pushforward2 d) (ApproximableFamily.val_pushforward d) (ApproximableFamily.pushforward_top d) ξ
end ProjectiveFiltration
theorem SaturatedFiltration.generated_steps_form_filtration (c : SaturatedFiltration M) (Λ : FrobeniusData K) (f : ℕ) : IsFiltration fun a => ApproximableFamily.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = SaturatedFamily.const S → ApproximableFamily.gen Λ f (c.step a) (c.deg a) = ApproximableFamily.constantLift Λ S := fun a S h =>
    ApproximableFamily.ext fun s => (congrArg (fun 𝔟 => SaturatedFamily.at 𝔟 Λ f s) h).trans (SaturatedFamily.eval_const2 S _)
  refine IsFiltration.of_left_const_of_bounded (fun a b h s => SaturatedFamily.eval_mono (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans ApproximableFamily.const_top) (c.high.imp fun a h => (const a _ h).trans ApproximableFamily.const_bot)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => ApproximableFamily.ext fun s => congrArg (fun 𝔟 => SaturatedFamily.at 𝔟 Λ f s) (h b hb)⟩
def SaturatedFiltration.generatedFiltration (c : SaturatedFiltration M) (Λ : FrobeniusData K) (f : ℕ) : ProjectiveFiltration Λ M := (c.generated_steps_form_filtration Λ f).toFiltration3

end LocalModels
end AuxiliaryTheory
